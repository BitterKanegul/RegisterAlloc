#lang racket

(provide (all-defined-out))

;; =============================================================================
;; 1. DATA STRUCTURES
;; =============================================================================

;; --- Operands ---
(struct var (name) #:transparent)       ; Virtual Register (e.g., 'x.1)
(struct reg (name) #:transparent)       ; Physical Register (e.g., 'rax)
(struct stack (idx) #:transparent)      ; Stack Slot (Spill)
(struct imm (val)  #:transparent)       ; Immediate value
(struct label (name) #:transparent)     ; Label / Block ID

;; --- Instruction ---
;; op: symbol (e.g., 'add, 'mov, 'call)
;; args: list of operands (inputs)
;; ret: operand or #f (output/definition)
;; succs: list of labels (control flow targets)
(struct instr (op args ret succs) #:transparent)

;; --- Annotated Instruction ---
;; Wraps an instruction with its linear timeline index
(struct numbered-instr (ix ins) #:transparent)

;; --- Block ---
;; id: label
;; instrs: list of instr
(struct block (id instrs) #:transparent)

;; --- Function / Program ---
;; blocks: hash of label -> block
;; entry: label
(struct func (blocks entry) #:transparent)

;; =============================================================================
;; 2. NUMBERING & CFG LINEARIZATION
;; =============================================================================

;; Computes Reverse Post-Order (RPO) to flatten the CFG.
;; Returns: List of Blocks
(define (get-rpo f)
  (define visited (mutable-set)) ;; Keep local mutability for graph search only
  (define order '())

  (define (visit lbl)
    (unless (set-member? visited lbl)
      (set-add! visited lbl)
      (define blk (hash-ref (func-blocks f) lbl))
      ;; Visit successors of the last instruction in the block
      (define successors (instr-succs (last (block-instrs blk))))
      (for-each visit successors)
      (set! order (cons blk order))))

  (visit (func-entry f))
  order)

;; Assigns a linear index to every instruction.
;; Returns: Hash<Label, List<NumberedInstr>>
(define (number-program blocks)
  (define-values (_ mapping)
    (for/fold ([idx 0] [acc (hash)]) ([b blocks])
      (define-values (end-idx nums)
        (for/fold ([i idx] [is '()]) ([ins (block-instrs b)])
          (values (+ i 2) (cons (numbered-instr i ins) is))))
      (values end-idx (hash-set acc (block-id b) (reverse nums)))))
  mapping)

;; =============================================================================
;; 3. LIVENESS ANALYSIS (Functional Fixed-Point)
;; =============================================================================

;; Returns: Hash<Label, Set<Var>> (Live-In sets for each block)
(define (analyze-liveness blocks-list numbered-map)
  ;; Precompute local Gen/Kill sets for each block
  (define local-info
    (for/hash ([b blocks-list])
      (define nis (hash-ref numbered-map (block-id b)))
      (define-values (gen kill) (compute-local-liveness nis))
      (values (block-id b) (cons gen kill))))

  ;; Fixed-point iteration
  (let loop ([live-in (hash)])
    (println live-in)
    (define new-live-in
      (for/fold ([acc live-in]) ([b (reverse blocks-list)]) ;; Reverse RPO = Post-Order
        (define lbl (block-id b))
        (define successors (instr-succs (last (block-instrs b))))

        ;; Live-Out = Union of successors' Live-In
        (define live-out
          (for/fold ([s (set)]) ([succ successors])
            (set-union s (hash-ref acc succ (set)))))

        ;; Live-In = (Live-Out - Kill) U Gen
        (match-define (cons gen kill) (hash-ref local-info lbl))
        (define my-live-in (set-union gen (set-subtract live-out kill)))

        (hash-set acc lbl my-live-in)))

    (if (equal? live-in new-live-in)
        live-in
        (loop new-live-in))))

;; Helper: Compute Gen/Kill for a single block
(define (compute-local-liveness nis)
  (for/fold ([gen (set)] [kill (set)]) ([ni (reverse nis)])
    (match-define (instr _ args ret _) (numbered-instr-ins ni))
    ;; If ret defines a var, add to Kill, remove from Gen
    (define kill-next (if (var? ret) (set-add kill ret) kill))
    (define gen-next  (if (var? ret) (set-remove gen ret) gen))
    ;; Add args to Gen
    (define gen-final
      (for/fold ([g gen-next]) ([a args])
        (if (var? a) (set-add g a) g)))
    (values gen-final kill-next)))

;; =============================================================================
;; 4. INTERVAL CONSTRUCTION
;; =============================================================================

(struct interval (var start end) #:transparent)

(define (build-intervals blocks-list numbered-map live-in-map)
  ;; Map<Var, Interval>
  (define intervals (hash))

  (define (update-range ivs v pos)
    (define old (hash-ref ivs v (interval v pos pos)))
    (hash-set ivs v (interval v (min (interval-start old) pos)
                                (max (interval-end old) pos))))

  ;; Walk blocks in reverse order (bottom-up)
  (for/fold ([ivs intervals]) ([b (reverse blocks-list)])
    (define lbl (block-id b))
    (define nis (hash-ref numbered-map lbl))
    (define blk-end (numbered-instr-ix (last nis)))

    ;; 1. Handle Live-Out variables (they extend to end of block)
    (define successors (instr-succs (last (block-instrs b))))
    (define live-out
      (for/fold ([s (set)]) ([succ successors])
        (set-union s (hash-ref live-in-map succ (set)))))

    (define ivs-after-out
      (for/fold ([acc ivs]) ([v (in-set live-out)])
        (update-range acc v blk-end)))

    ;; 2. Process instructions in reverse
    (for/fold ([acc ivs-after-out]) ([ni (reverse nis)])
      (match-define (numbered-instr ix (instr _ args ret _)) ni)

      ;; Definition sets the start
      (define acc-def
        (if (var? ret)
            (let ([i (hash-ref acc ret (interval ret ix ix))])
              (hash-set acc ret (interval ret ix (interval-end i))))
            acc))

      ;; Uses extend the range
      (for/fold ([in-acc acc-def]) ([a args])
        (if (var? a) (update-range in-acc a ix) in-acc)))))

;; =============================================================================
;; 5. LINEAR SCAN ALLOCATION
;; =============================================================================

(struct alloc-state (active       ; Listof Interval (sorted by end)
                     free-regs    ; Setof Reg (pool)
                     assignments  ; Hash: Var -> Reg|Stack
                     stack-count) ; Integer
  #:transparent)


;; Selects the best available register.
;; 1. Checks if the variable has a preference (from a move/add).
;; 2. If the preferred register is free, take it.
;; 3. Otherwise, pick the lowest/alphabetical free register (deterministic).
(define (pick-register var free-regs assignments preferences)
  ;; Get the set of variables/registers this var is connected to
  (define preds (hash-ref preferences var (set)))
  ;; Try to find a preference that is currently free
  (define biased-choice
    (for/or ([p (in-set preds)])
      (cond
        ;; Preference is a specific Physical Register (e.g., rax for a return val)
        [(and (reg? p) (set-member? free-regs p)) p]
        ;; Preference is a Virtual Register (e.g., v1 = mov v0)
        ;; Check if v0 is already assigned to a register, and if that register is free.
        [(and (var? p) (hash-has-key? assignments p))
         (define assigned-loc (hash-ref assignments p))
         (if (and (reg? assigned-loc) (set-member? free-regs assigned-loc))
             assigned-loc
             #f)]
        [else #f])))

  ;; Return the biased choice, or fallback to standard sort
  (or biased-choice
      (first (sort (set->list free-regs) string<?
                   #:key (compose symbol->string reg-name)))))

(define (linear-scan intervals-map registers preferences)
  ;; 1. Sort by start position
  (define sorted-ivs
    (sort (hash-values intervals-map) < #:key interval-start))

  ;; 2. Initial State
  (define init-state
    (alloc-state '() (list->set registers) (hash) 0))

  ;; 3. Scan
  (for/fold ([state init-state]) ([current sorted-ivs])
    (allocate-one current state preferences)))

;; Allocate-one heuristic to reuse registers when mov and add accumulators allow it
(define (allocate-one current state preferences)
  (match-define (alloc-state active free assigns spills) state)
  (define start (interval-start current))

  ;; 1. Expire Old Intervals
  ;; (Remove intervals that end before the current one starts)
  (define-values (still-active expired)
    (partition (λ (i) (> (interval-end i) start)) active))

  ;; Recover registers from expired intervals
  (define recovered-regs
    (for/fold ([regs free]) ([i expired])
      (define loc (hash-ref assigns (interval-var i)))
      (if (reg? loc) (set-add regs loc) regs)))

  ;; 2. Allocate or Spill
  (cond
    ;; CASE A: At least one register is available
    [(not (set-empty? recovered-regs))
     ;; --- NEW: Use the smart picker ---
     (define chosen-reg
       (pick-register (interval-var current) recovered-regs assigns preferences))

     (define new-assigns (hash-set assigns (interval-var current) chosen-reg))
     (define new-active (insert-sorted still-active current))

     (alloc-state new-active
                  (set-remove recovered-regs chosen-reg)
                  new-assigns
                  spills)]

    ;; CASE B: Must Spill (No registers free)
    [else
     ;; Heuristic: Spill the interval that ends furthest in the future.
     ;; (This minimizes the "register pressure" over the longest period)
     (define spill-candidate (last (cons current still-active)))
     (define spill-loc (stack spills))

     (cond
       ;; Subcase: The current variable is the worst one. Spill it immediately.
       [(equal? spill-candidate current)
        (alloc-state still-active
                     recovered-regs
                     (hash-set assigns (interval-var current) spill-loc)
                     (+ spills 1))]

       ;; Subcase: An already active variable is worse. Spill it to make room.
       [else
        (define var-to-spill (interval-var spill-candidate))
        (define reg-to-steal (hash-ref assigns var-to-spill))

        ;; 1. Move the active var to stack
        (define assigns-1 (hash-set assigns var-to-spill spill-loc))
        ;; 2. Give the stolen register to current
        (define assigns-2 (hash-set assigns-1 (interval-var current) reg-to-steal))

        ;; Update active list (remove spill, add current)
        (define active-popped (remove spill-candidate still-active))
        (define new-active (insert-sorted active-popped current))

        (alloc-state new-active
                     recovered-regs
                     assigns-2
                     (+ spills 1))]
       )]))
;; Helper: Insert into list sorted by interval-end
(define (insert-sorted lst iv)
  (cond
    [(empty? lst) (list iv)]
    [(< (interval-end iv) (interval-end (first lst))) (cons iv lst)]
    [else (cons (first lst) (insert-sorted (rest lst) iv))]))

;; =============================================================================
;; 6. REWRITING (Substitution)
;; =============================================================================

(define (rewrite-program f assignments)
  (define (map-op op)
    (if (var? op) (hash-ref assignments op op) op))

  (define new-blocks
    (for/hash ([(lbl blk) (in-hash (func-blocks f))])
      (define new-instrs
        (for/list ([i (block-instrs blk)])
          (match-define (instr op args ret succs) i)
          (instr op
                 (map map-op args)
                 (if ret (map-op ret) #f)
                 succs)))
      (values lbl (block (block-id blk) new-instrs))))

  (func new-blocks (func-entry f)))

;; =============================================================================
;; MAIN DRIVER
;; =============================================================================

(define (allocate-registers f reg-pool)
  ;; 1. Linearize and Number
  (define block-order (get-rpo f))
  (define numbered-map (number-program block-order))

  ;; 2. Liveness
  (define live-in (analyze-liveness block-order numbered-map))

  ;; 3. Intervals
  (define intervals (build-intervals block-order numbered-map live-in))

  ;; 4. Allocation
  (match-define (alloc-state _ _ assignments stack-slots)
    (linear-scan intervals reg-pool))

  ;; 5. Rewrite
  (define new-func (rewrite-program f assignments))

  (values new-func stack-slots))
;; ============================================================
;; 4. LOWERING (IR + Assignments -> S-Exprs)
;; ============================================================

(define (lower-to-sexpr original-func assignments)
  (define blocks-hash (func-blocks original-func))

  ;; Sort labels for deterministic output order
  (define sorted-labels
    (sort (hash-keys blocks-hash) string<?
          #:key (lambda (l) (symbol->string (label-name l)))))

  (for/hash ([lbl-key sorted-labels])
    (define blk (hash-ref blocks-hash lbl-key))
    (define lowered-code (lower-instrs (block-instrs blk) assignments))
    (values (label-name lbl-key) lowered-code)))

(define (lower-instrs instrs assignments)
   (for/list ([i instrs])
     (lower-instr i assignments)))

(define (lower-instr i assign-map)
  (match i
    ;; --- Operations ---
    [(instr 'add (list a b) ret _)
     `(set! ,(lower-op ret assign-map) (+ ,(lower-op a assign-map) ,(lower-op b assign-map)))]

    [(instr 'sub (list a b) ret _)
     `(set! ,(lower-op ret assign-map) (- ,(lower-op a assign-map) ,(lower-op b assign-map)))]

    [(instr 'mul (list a b) ret _)
     `(set! ,(lower-op ret assign-map) (* ,(lower-op a assign-map) ,(lower-op b assign-map)))]

    [(instr 'mod (list a b) ret _)
     `(set! ,(lower-op ret assign-map) (mod ,(lower-op a assign-map) ,(lower-op b assign-map)))]

    ;; --- Moves ---
    [(instr 'mov (list val) ret _)
     `(set! ,(lower-op ret assign-map) ,(lower-op val assign-map))]

    ;; --- Calls ---
    [(instr 'call (list (label fname)) ret _)
     `(set! ,(lower-op ret assign-map) (,fname))]

    ;; --- Comparisons ---
    [(instr 'cmp (list a b) #f _)
     `(cmp ,(lower-op a assign-map) ,(lower-op b assign-map))]

    ;; --- Control Flow ---
    ;; Reconstruct (jmp-if L1) (jmp L2) from 'branch
    [(instr 'branch _ _ (list (label L1) (label L2)))
     `((jmp-if ,L1) (jmp ,L2))]

    ;; Unconditional Jump
    [(instr 'jump _ _ (list (label L1)))
     `(jmp ,L1)]

    ;; Return
    [(instr 'ret (list val) _ _)
     `(return ,(lower-op val assign-map))]

    [_ (error "Cannot lower instruction" i)]))

(define (lower-op op assign-map)
  (cond
    ;; If it's a variable, check the assignment
    [(var? op)
     (define allocated (hash-ref assign-map op op))
     (match allocated
       ;; If assigned to a register, format as (reg name)
       [(reg name) `(reg ,name)]
       ;; If spilled to stack (or unassigned), KEEP ORIGINAL NAME
       [(stack _)  (var-name op)]
       [(var name) name]
       [_ (error "Unknown assignment" allocated)])]

    ;; Immediates / Labels / Physical Regs
    [(imm? op) (imm-val op)]
    [(reg? op) `(reg ,(reg-name op))]
    [(label? op) (label-name op)]
    [else (error "Cannot lower op" op)]))


