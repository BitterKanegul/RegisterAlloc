#lang racket
(require "regalloc2.rkt")
(provide to-x86 run-and-lower)

;; Input: List of 3-address S-Exprs (e.g., (set! (reg rax) (+ (reg rax) (reg rbx))))
;; Output: List of 2-address x86 S-Exprs
(define (to-x86 instrs)
  (map select-instr instrs))

(define (select-instr i)
  (match i
    ;; ------------------------------------------------------------
    ;; 1. ADDITION: dst = src1 + src2
    ;; ------------------------------------------------------------
    [`(set! ,dst (+ ,src1 ,src2))
     (cond
       ;; Case A: dst == src1 -> addq src2, dst
       [(equal? dst src1) `(addq ,src2 ,dst)]

       ;; Case B: dst == src2 -> addq src1, dst (Commutative)
       [(equal? dst src2) `(addq ,src1 ,dst)]

       ;; Case C: dst != src -> movq src1, dst; addq src2, dst
       [else `((movq ,src1 ,dst)
               (addq ,src2 ,dst))])]

    ;; ------------------------------------------------------------
    ;; 2. SUBTRACTION: dst = src1 - src2
    ;; ------------------------------------------------------------
    [`(set! ,dst (- ,src1 ,src2))
     (cond
       ;; Case A: dst == src1 -> subq src2, dst
       [(equal? dst src1) `(subq ,src2 ,dst)]

       ;; Case B: dst == src2 -> dst = src1 - dst
       ;; x86 'subq A, B' does B = B - A.
       ;; We want B = A - B. Use 'negq' and 'addq'.
       [(equal? dst src2) `((negq ,dst)
                            (addq ,src1 ,dst))]

       ;; Case C: dst != src
       [else `((movq ,src1 ,dst)
               (subq ,src2 ,dst))])]

    ;; ------------------------------------------------------------
    ;; 3. MULTIPLICATION: dst = src1 * src2
    ;; ------------------------------------------------------------
    [`(set! ,dst (* ,src1 ,src2))
     (cond
       [(equal? dst src1) `(imulq ,src2 ,dst)]
       [(equal? dst src2) `(imulq ,src1 ,dst)]
       [else `((movq ,src1 ,dst)
               (imulq ,src2 ,dst))])]

    ;; ------------------------------------------------------------
    ;; 4. MOVES: dst = src
    ;; ------------------------------------------------------------
    [`(set! ,dst ,src)
     (cond
       ;; Optimization: Redundant Move Elimination
       [(equal? dst src) '()]

       ;; Standard Move
       [else `(movq ,src ,dst)])]

    ;; ------------------------------------------------------------
    ;; 5. OTHERS (Control Flow, Returns) - Pass through
    ;; ------------------------------------------------------------
    [`(jmp ,target)        `(jmp ,target)]
    [`((jmp-if ,target)(jmp ,target2))     `((je ,target) (jmp ,target2))] ;; Assuming 'cmp' set 'equal' flag for this example
    [`(cmp ,a ,b)          `(cmpq ,b ,a)] ;; TODO: CMP is sub(a,b) but syntax is cmp src, dst
    [`(return ,val)
     ;; If val is not already RAX, move it there (assuming RAX is return reg)
     (if (equal? val `(reg rax))
         `(retq)
         `((movq ,val (reg rax)) (retq)))]

    ;; ------------------------------------------------------------
    ;; 6. Stack/Mem ops
    ;; ------------------------------------------------------------
    ;; Handle cases like (set! (reg rax) (mod ...)) which need special sequences
    ;; For mod, x86 requires 'cqto' and 'idivq'.
    [`(set! ,dst (mod ,src1 ,src2))
     ;; This is complex because idivq is hardcoded to RAX/RDX
     ;; Simplified example assuming we can clobber RAX/RDX:
     `((movq ,src1 (reg rax))
       (cqto)                 ; Sign extend RAX into RDX
       (idivq ,src2)          ; Divide RDX:RAX by src2
       (movq (reg rdx) ,dst))]; Remainder is in RDX

    [else (error "Unknown IR instruction" i)]))




; ==============================================================================
; RAISE AND LOWER THE EXPR
; ==============================================================================

;; Returns: Hash<Var, Set<Var|Reg>>
(define (build-preferences f)
  (for/fold ([prefs (hash)]) ([blk (in-hash-values (func-blocks f))])
    (for/fold ([p prefs]) ([i (block-instrs blk)])
      (match i
        ;; Mov: dst prefers src
        [(instr 'mov (list src) dst _)
         (add-pref p dst src)]

        ;; Add/Sub/Mul: dst prefers src1 AND src2 (for 2-addr optimization)
        [(instr (or 'add 'sub 'mul 'and 'or 'xor) (list s1 s2) dst _)
         (add-pref (add-pref p dst s1) dst s2)]

        [_ p]))))

(define (add-pref prefs v1 v2)
  (if (and (or (var? v1) (reg? v1))
           (or (var? v2) (reg? v2)))
      (hash-update prefs v1 (lambda (s) (set-add s v2)) (set))
      prefs))

(define (run-and-lower blocks-hash entry-lbl regs)
  ;; 1. Build IR
  (define func-ir (build-cfg blocks-hash entry-lbl))

  ;; 2. Run Pipeline Steps
  (define rpo (get-rpo func-ir))
  (define nums (number-program rpo))
  (define live (analyze-liveness rpo nums))
  (define ivs  (build-intervals rpo nums live))
  (define preferences (build-preferences func-ir))

  ;; 3. Linear Scan
  ;; returns state struct with 'assignments'
  (match-define (alloc-state _ _ assignments stack-count)
    (linear-scan ivs regs preferences))

  ;; 4. Lower back to S-Exprs
  (define final-sexprs (lower-to-sexpr func-ir assignments))

  (values final-sexprs stack-count))



;; ============================================================
;; 1. THE ADAPTER (S-Exp -> IR)
;; ============================================================
;; (instr, block, func) expected by regalloc.rkt

(define (build-cfg blocks-hash entry-lbl)
  (define new-blocks
    (for/hash ([(lbl-sym code-seq) (in-hash blocks-hash)])
      (define my-label (label lbl-sym))
      (define instrs (lift-sequence code-seq))
      (values my-label (block my-label instrs))))
  (func new-blocks (label entry-lbl)))

(define (lift-sequence seq)
  (match seq
    ;; Branch: (instrs...) (jmp-if L1) (jmp L2)
    [(list body ... `(jmp-if ,L1) `(jmp ,L2))
     (append (map lift-body-instr body)
             (list (instr 'branch '() #f (list (label L1) (label L2)))))]
    ;; Jump: (instrs...) (jmp L1)
    [(list body ... `(jmp ,L1))
     (append (map lift-body-instr body)
             (list (instr 'jump '() #f (list (label L1)))))]
    ;; Return: (instrs...) (return val)
    [(list body ... `(return ,val))
     (append (map lift-body-instr body)
             (list (instr 'ret (list (lift-op val)) #f '())))]
    [_ (error "Unknown terminator" seq)]))

(define (lift-body-instr s-exp)
  (match s-exp
    [`(set! ,v (+ ,a ,b))     (instr 'add (list (lift-op a) (lift-op b)) (lift-op v) '())]
    [`(set! ,v (* ,a ,b))     (instr 'mul (list (lift-op a) (lift-op b)) (lift-op v) '())]
    [`(set! ,v (mod ,a ,b))   (instr 'mod (list (lift-op a) (lift-op b)) (lift-op v) '())]
    [`(set! ,v (read))        (instr 'call (list (label 'read)) (lift-op v) '())]
    [`(set! ,v ,val)          (instr 'mov (list (lift-op val)) (lift-op v) '())]
    [`(cmp ,a ,b)             (instr 'cmp (list (lift-op a) (lift-op b)) #f '())]
    [_ (error "Unknown instr" s-exp)]))

(define (lift-op x)
  (cond [(symbol? x) (var x)] [(integer? x) (imm x)] [else (error "Bad op" x)]))
