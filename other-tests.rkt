#lang racket
(require "regalloc2.rkt")
(require "util.rkt")

;; Helper to run a test and print results
(define (run-test name blocks entry pool)
  (printf "\n===================================================\n")
  (printf "TEST: ~a\n" name)
  (printf "===================================================\n")

  ;; 1. Run Allocation & Lowering
  (define-values (ir-sexprs spills)
    (run-and-lower blocks entry pool))

  (printf "Registers Available: ~a\n" (map reg-name pool))
  (printf "Stack Slots Used:    ~a\n\n" spills)

  ;; 2. Convert to x86 (Instruction Selection)
  (printf "--- x86 Assembly (Abstract) ---\n")
  (define x86-code
    (for/hash ([(lbl code) (in-hash ir-sexprs)])
      (values lbl (to-x86 code))))

  ;; 3. Pretty Print
  (define sorted-labels
    (sort (hash-keys x86-code) string<? #:key symbol->string))

  (for ([lbl sorted-labels])
    (printf "~a:\n" lbl)
    (for ([ins (hash-ref x86-code lbl)])
      (printf "  ~a\n" ins))))

;; Define a Register Pool (Simulating x86 subset)
(define RAX (reg 'rax))
(define RBX (reg 'rbx))
(define RCX (reg 'rcx))
(define pool-3 (list RAX RBX RCX))
(define pool-2 (list RAX RBX))

;; ============================================================
;; EXAMPLE 1: Move Biasing Optimization
;; Goal: 'y' should use the same register as 'x' to eliminate the move.
;; ============================================================
(define (test-biasing)
  (define b (make-hash))
  (hash-set! b 'entry
    '((set! x 100)
      (set! y x)      ; Copy: y prefers x's register
      (set! z (+ y 5)); z prefers y's register
      (return z)))

  (run-test "Move Biasing / Coalescing" b 'entry pool-3))

;; ============================================================
;; EXAMPLE 2: Heavy Spilling
;; Goal: Force variables to stack because we only have 2 regs.
;; ============================================================
(define (test-spilling)
  (define b (make-hash))
  ;; Calculate: a + b + c + d + e using only 2 registers
  (hash-set! b 'entry
    '((set! a 1)
      (set! b 2)
      (set! c 3)
      (set! d 4)
      (set! e 5)
      ;; All 5 live here.
      (set! sum (+ a b))
      (set! sum (+ sum c))
      (set! sum (+ sum d))
      (set! sum (+ sum e))
      (return sum)))

  (run-test "Forced Spilling" b 'entry pool-2))

;; ============================================================
;; EXAMPLE 3: Control Flow (Factorial)
;; Goal: Verify liveness works across loops.
;; ============================================================
(define (test-factorial)
  (define b (make-hash))

  ;; entry: res = 1, i = 1
  (hash-set! b 'entry
    '((set! res 1)
      (set! i 1)
      (jmp loop_header)))

  ;; header: if i > 5 goto exit
  (hash-set! b 'loop_header
    '((cmp i 5)
      (jmp-if loop_exit) ; Actually 'jump if greater' logic depends on cmp implementation
      (jmp loop_body)))  ; Fallthrough -> continue

  ;; body: res = res * i; i++
  (hash-set! b 'loop_body
    '((set! res (* res i))
      (set! i (+ i 1))
      (jmp loop_header)))

  ;; exit: return res
  (hash-set! b 'loop_exit
    '((return res)))

  (run-test "Factorial Loop" b 'entry pool-3))

;; ============================================================
;; EXAMPLE 4: The Diamond (Phi Resolution)
;; Goal: Check if variables merging from different paths work.
;; ============================================================
(define (test-diamond)
  (define b (make-hash))

  (hash-set! b 'entry
    '((set! x (read))
      (cmp x 10)
      (jmp-if branch_true)
      (jmp branch_false)))

  (hash-set! b 'branch_true
    '((set! y 100)
      (jmp merge)))

  (hash-set! b 'branch_false
    '((set! y 200)
      (jmp merge)))

  ;; Here 'y' comes from two different definitions.
  ;; The allocator must handle the disjoint ranges or merge them.
  (hash-set! b 'merge
    '((set! result (+ y 1))
      (return result)))

  (run-test "Diamond Control Flow" b 'entry pool-3))

;; ============================================================
;; RUN ALL
;; ============================================================
(module+ main
  (test-biasing)
  (test-spilling)
  (test-factorial)
  (test-diamond))
