#lang racket

;; ============================================================================
;; CS 441 - Program 1: The Expression Evaluator
;;
;; A tree-walking evaluator for AST S-expressions using Kleene's 3-valued
;; logic (yes / no / maybe).
;;
;; ARCHITECTURE OVERVIEW
;; ----------------------------------------------------------------------------
;; eval-expr is the public entry point. It implements the "final form" 
;; requirement as a fixed-point driver: it calls eval-step to reduce the AST 
;; by ONE level, and if the result is different from the input, it recurses.
;;
;;   eval-expr expr env
;;     -> stepped = (eval-step expr env)
;;     -> if stepped == expr, done. Otherwise, eval-expr stepped env.
;;
;; eval-step does exactly ONE reduction:
;;   (lit v)              -> already fully reduced, returned unchanged
;;   (var id)             -> look up id in env, or degrade to (lit maybe)
;;   (not e)              -> fully evaluate e, then apply the 3VL NOT table
;;   (binary-op op l r)   -> evaluate both operands one step each; if either
;;                           changed, rebuild the node with the new operands.
;;                           If both are already fully reduced literals,
;;                           apply the operator's semantics (which is where
;;                           type checking and div-by-zero checking happen).
;;
;; Every operand is always evaluated. Type mismatches, division by zero,
;; and unbound variables therefore surface as (lit maybe) from the operator
;; semantics and propagate upward through the fixed-point loop.
;;
;; No mutation, no global state, and no Racket eval are used anywhere.
;; ============================================================================


;; ----------------------------------------------------------------------------
;; SECTION 1: Kleene's 3-Valued Logic (3VL)
;; ----------------------------------------------------------------------------
;; Booleans are the Racket symbols 'yes, 'no, and 'maybe (NOT #t/#f).
;; bool-sym? recognizes a value as one of these three.

(define (bool-sym? x)
  (and (symbol? x) (and (memq x '(yes no maybe)) #t)))

;; kleene-not: flips yes<->no; maybe stays maybe (per spec table).
(define (kleene-not v)
  (match v
    ['yes 'no]
    ['no  'yes]
    ['maybe 'maybe]))

;; kleene-and: 'no dominates (false wins even against an unknown).
;; Only 'yes and 'yes gives a definite 'yes. Everything else that isn't
;; caught by the 'no-dominates rule collapses to 'maybe.
(define (kleene-and a b)
  (match* (a b)
    [('no _)   'no]
    [(_   'no) 'no]
    [('yes 'yes) 'yes]
    [(_ _) 'maybe]))   ; covers (yes,maybe) (maybe,yes) (maybe,maybe)

;; kleene-or: 'yes dominates (true wins even against an unknown).
;; Only 'no and 'no gives a definite 'no.
(define (kleene-or a b)
  (match* (a b)
    [('yes _)  'yes]
    [(_  'yes) 'yes]
    [('no 'no) 'no]
    [(_ _) 'maybe]))


;; ----------------------------------------------------------------------------
;; SECTION 2: AST node helper
;; ----------------------------------------------------------------------------

;; Extract the raw Racket value from a (lit v) node. Only called on
;; nodes known to be fully-reduced literals (see eval-binary).
(define (get-value node)
  (match node
    [`(lit ,v) v]
    [_ (error "get-value: expected a fully-reduced (lit v) node, got:" node)]))


;; ----------------------------------------------------------------------------
;; SECTION 3: Operator semantics (full evaluation, once operands are values)
;; ----------------------------------------------------------------------------
;; Operator functions are TOTAL: given any Racket values for l and r, they
;; return a (lit ...) node -- either a real result or (lit maybe).

;; Arithmetic: "+" "-" "*" "/" -- numbers only, division by zero -> maybe.
(define (eval-arith op l r)
  (cond
    [(not (and (real? l) (real? r))) `(lit maybe)]              ; type mismatch
    [(and (equal? op "/") (zero? r)) `(lit maybe)]              ; division by zero
    [else
     (define result
       (cond [(equal? op "+") (+ l r)]
             [(equal? op "-") (- l r)]
             [(equal? op "*") (* l r)]
             [(equal? op "/") (/ l r)]))
     `(lit ,result)]))

;; String concatenation: "~" -- strings only.
(define (eval-concat l r)
  (if (and (string? l) (string? r))
      `(lit ,(string-append l r))
      `(lit maybe)))

;; Relational: "==" "/=" "<" "<=" ">" ">=" -- numbers-with-numbers or
;; strings-with-strings only (per the spec's operator table).
(define (bool->sym b) (if b 'yes 'no))

(define (num-compare op l r)
  (bool->sym
   (cond [(equal? op "==") (= l r)]
         [(equal? op "/=") (not (= l r))]
         [(equal? op "<")  (< l r)]
         [(equal? op "<=") (<= l r)]
         [(equal? op ">")  (> l r)]
         [(equal? op ">=") (>= l r)])))

(define (str-compare op l r)
  (bool->sym
   (cond [(equal? op "==") (string=? l r)]
         [(equal? op "/=") (not (string=? l r))]
         [(equal? op "<")  (string<? l r)]
         [(equal? op "<=") (string<=? l r)]
         [(equal? op ">")  (string>? l r)]
         [(equal? op ">=") (string>=? l r)])))

(define (eval-relational op l r)
  (cond
    [(and (real? l) (real? r)) `(lit ,(num-compare op l r))]
    [(and (string? l) (string? r)) `(lit ,(str-compare op l r))]
    [else `(lit maybe)]))

;; Logical: "and" "or" -- 3VL symbols only.
(define (eval-logical op l r)
  (if (and (bool-sym? l) (bool-sym? r))
      `(lit ,(if (equal? op "and") (kleene-and l r) (kleene-or l r)))
      `(lit maybe)))

;; Dispatches a binary op once both operands have been fully reduced to
;; (lit v) nodes. Called from eval-step after operands reach a fixed point.
(define (eval-binary op left right)
  (define lval (get-value left))
  (define rval (get-value right))
  (cond
    [(member op '("+" "-" "*" "/"))             (eval-arith op lval rval)]
    [(equal? op "~")                             (eval-concat lval rval)]
    [(member op '("==" "/=" "<" "<=" ">" ">="))  (eval-relational op lval rval)]
    [(member op '("and" "or"))                   (eval-logical op lval rval)]
    [else `(lit maybe)])) ; unrecognized operator string -> degrade gracefully


;; ----------------------------------------------------------------------------
;; SECTION 4: One reduction step + the fixed-point driver
;; ----------------------------------------------------------------------------


;; Returns #t if the node is a literal but NOT a real number.
;; Used to guard algebraic identities so they do not apply to non-numeric
;; literals (e.g. booleans or strings) bypassing standard type-mismatch handling.
(define (non-real-number-literal? node)
  (match node
    [`(lit ,v) (not (real? v))]
    [_ #f]))

;; eval-step: reduces ast by exactly one "level". May return an AST requiring
;; further reduction, or a fully reduced (lit v).
(define (eval-step ast env)
  (match ast
    ;; Literals are already in final form.
    [`(lit ,_) ast]

    ;; Variable lookup: found -> wrap the bound value as a literal;
    ;; not found -> degrade to maybe (unbound variable rule).
    [`(var ,id)
     (if (hash-has-key? env id)
         `(lit ,(hash-ref env id))
         `(lit maybe))]

    ;; Unary negation: fully evaluate the operand, then apply the 3VL NOT
    ;; table. A non-boolean operand is a type mismatch -> maybe.
    [`(not ,e)
     (match (eval-expr e env)
       [`(lit ,(? bool-sym? b)) `(lit ,(kleene-not b))]
       [_ `(lit maybe)])]

    ;; ------------------------------------------------------------------------
    ;; ALGEBRAIC IDENTITIES & SIMPLIFICATIONS
    ;; These rules rewrite the AST structurally before variables are evaluated.
    ;; ------------------------------------------------------------------------
    
    ;; x - x = 0
    [`(binary-op "-" ,left ,right)
     #:when (and (equal? left right) 
                 (not (non-real-number-literal? left)))
     `(lit 0)]

    ;; x + 0 = x  |  0 + x = x
    [`(binary-op "+" ,e (lit 0))
     #:when (not (non-real-number-literal? e)) e]
    [`(binary-op "+" (lit 0) ,e)
     #:when (not (non-real-number-literal? e)) e]

    ;; x - 0 = x
    [`(binary-op "-" ,e (lit 0))
     #:when (not (non-real-number-literal? e)) e]

    ;; x * 1 = x  |  1 * x = x
    [`(binary-op "*" ,e (lit 1))
     #:when (not (non-real-number-literal? e)) e]
    [`(binary-op "*" (lit 1) ,e)
     #:when (not (non-real-number-literal? e)) e]

    ;; x * 0 = 0  |  0 * x = 0
    [`(binary-op "*" ,e (lit 0))
     #:when (not (non-real-number-literal? e)) `(lit 0)]
    [`(binary-op "*" (lit 0) ,e)
     #:when (not (non-real-number-literal? e)) `(lit 0)]

    ;; Combining like terms: n1*A - n2*A = (n1-n2)*A
    [`(binary-op "-" 
                 (binary-op "*" (lit ,n1) ,var1) 
                 (binary-op "*" (lit ,n2) ,var2))
     #:when (and (equal? var1 var2) (real? n1) (real? n2))
     `(binary-op "*" (lit ,(- n1 n2)) ,var1)]

    ;; Binary operation: reduce both operands one step each. If either side
    ;; changed, rebuild the node with the new operands and let the fixed
    ;; point loop continue. If neither side changed, both are fully reduced
    ;; literals, so apply the operator's semantics.
    [`(binary-op ,op ,left ,right)
     (let ([stepped-left  (eval-step left env)]
           [stepped-right (eval-step right env)])
       (if (or (not (equal? left  stepped-left))
               (not (equal? right stepped-right)))
           `(binary-op ,op ,stepped-left ,stepped-right)
           (eval-binary op left right)))]

    [_ (error "eval-step: invalid AST node structure:" ast)]))

;; eval-expr: the public entry point. Repeatedly steps the AST until a
;; step produces exactly what went in (the "fixed point" / final form).
(define (eval-expr expr env)
  (define stepped (eval-step expr env))
  (if (equal? stepped expr)
      stepped
      (eval-expr stepped env)))

(provide eval-expr)


;; ============================================================================
;; SECTION 5: Tests
;; ============================================================================
;; Run with:  raco test expr-evaluator.rkt
;; Includes all test cases from the provided assignment file (with syntax
;; corrections for missing parens and eval-expr wrappers), plus additional
;; coverage for explicit specification requirements: division by zero, type 
;; mismatches, unbound variables, the full 3VL matrix, and nested structures.

(module+ test
  (require rackunit rackunit/text-ui)


  (define evaluator-tests
    (test-suite
     "AST Evaluator Tests"

     ;; ---- x + 0 with x bound ---------------------------------------------
     (check-equal? (eval-expr '(binary-op "+" (var "x") (lit 0)) (hash "x" 42))
                   '(lit 42))
     (check-equal? (eval-expr '(binary-op "+" (var "x") (lit 0)) (hash))
                   '(lit maybe)) ; x unbound -> (lit maybe); then maybe + 0 -> maybe

     ;; ---- y - 0 with y bound ---------------------------------------------
     (check-equal? (eval-expr '(binary-op "-" (var "y") (lit 0)) (hash "y" -15.5))
                   '(lit -15.5))

     ;; ---- y - 0 where the left subexpression errors (div by zero) --------
     ;; (/ 10 0) -> (lit maybe); then maybe - 0 -> type mismatch -> (lit maybe)
     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "/" (lit 10) (lit 0))
                                          (lit 0))
                              (hash))
                   '(lit maybe))

     ;; ---- z - z with z bound to a number --------------------------------
     (check-equal? (eval-expr '(binary-op "-" (var "z") (var "z")) (hash "z" 99))
                   '(lit 0))

     ;; ---- Two literal booleans: real type error --------------------------
     (check-equal? (eval-expr '(binary-op "-" (lit yes) (lit yes)) (hash))
                   '(lit maybe))

     ;; ---- score * 1 with score bound ------------------------------------
     (check-equal? (eval-expr '(binary-op "*" (var "score") (lit 1)) (hash "score" 88.7))
                   '(lit 88.7))

     ;; ---- Two literals with * 1: real type check -------------------------
     (check-equal? (eval-expr '(binary-op "*" (lit maybe) (lit 1)) (hash))
                   '(lit maybe))

     ;; ---- total * 0 with total bound ------------------------------------
     (check-equal? (eval-expr '(binary-op "*" (var "total") (lit 0)) (hash "total" 500))
                   '(lit 0))

     ;; ---- 6A - 3A with A bound -------------------------------------------
     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "*" (lit 6) (var "A"))
                                          (binary-op "*" (lit 3) (var "A")))
                              (hash "A" 10))
                   '(lit 30))
     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "*" (lit 6) (var "A"))
                                          (binary-op "*" (lit 3) (var "A")))
                              (hash))
                   '(lit maybe)) ; A unbound -> both sides (lit maybe) -> maybe - maybe -> maybe

     ;; ---- Plain 3VL ops, no maybe involved -------------------------------
     (check-equal? (eval-expr '(binary-op "and" (lit yes) (lit no)) (hash)) '(lit no))
     (check-equal? (eval-expr '(binary-op "or" (lit yes) (lit no)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(not (lit no)) (hash)) '(lit yes))

     ;; ---- Full Kleene AND/OR truth table ---------------------------------
     (check-equal? (eval-expr '(binary-op "and" (lit no) (lit maybe)) (hash)) '(lit no))
     (check-equal? (eval-expr '(binary-op "or" (lit yes) (lit maybe)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "and" (lit maybe) (lit yes)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "or" (lit no) (lit maybe)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "and" (lit maybe) (lit maybe)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "or" (lit maybe) (lit maybe)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(not (lit maybe)) (hash)) '(lit maybe))

     ;; ---- Unbound variable feeding into and/or ---------------------------
     (check-equal? (eval-expr '(binary-op "and" (var "unbound_flag") (lit no)) (hash))
                   '(lit no))
     (check-equal? (eval-expr '(binary-op "or"
                                          (binary-op "+" (lit 5) (lit "hello"))
                                          (lit yes))
                              (hash))
                   '(lit yes))
     (check-equal? (eval-expr '(not (binary-op "/" (lit 10) (lit 0))) (hash))
                   '(lit maybe))

     ;; ---- Relational operators --------------------------------------------
     (check-equal? (eval-expr '(binary-op "<" (var "x") (lit 100)) (hash "x" 50))
                   '(lit yes))
     (check-equal? (eval-expr '(binary-op "==" (lit 50) (lit "fifty")) (hash))
                   '(lit maybe))
     (check-equal? (eval-expr '(binary-op "or"
                                          (binary-op ">" (var "y") (lit 10))
                                          (lit yes))
                              (hash))
                   '(lit yes))
     (check-equal? (eval-expr '(binary-op ">=" (lit 3) (lit 3)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "/=" (lit "abc") (lit "abd")) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "<=" (lit "b") (lit "a")) (hash)) '(lit no))

     ;; ---- Nested arithmetic: (20/(8-4)) + 5 = 10 --------------------------
     (check-equal? (eval-expr '(binary-op "+"
                                          (binary-op "/" (lit 20) (binary-op "-" (lit 8) (lit 4)))
                                          (lit 5))
                              (hash))
                   '(lit 10))

     ;; ---- Two unbound variables (corrected from the provided test file,
     ;;      which had a malformed 4-argument binary-op call) ---------------
     (check-equal? (eval-expr '(binary-op "+" (var "X") (var "Y")) (hash "Y" 10))
                   '(lit maybe))

     ;; ---- String concatenation, including nested ~ ------------------------
     (check-equal? (eval-expr '(binary-op "~"
                                          (lit "this ")
                                          (binary-op "~" (lit "and ") (lit "that")))
                              (hash))
                   '(lit "this and that"))
     (check-equal? (eval-expr '(binary-op "~" (lit "number ") (lit 5)) (hash))
                   '(lit maybe))
     (check-equal? (eval-expr '(binary-op "+" (lit "number ") (lit 5)) (hash))
                   '(lit maybe))

     ;; ---- Extra coverage not in the provided file -------------------------

     ;; Simple literal pass-through
     (check-equal? (eval-expr '(lit 7) (hash)) '(lit 7))
     (check-equal? (eval-expr '(lit "hi") (hash)) '(lit "hi"))
     (check-equal? (eval-expr '(lit maybe) (hash)) '(lit maybe))

     ;; Division by zero directly, and division that works fine
     (check-equal? (eval-expr '(binary-op "/" (lit 10) (lit 0)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "/" (lit 10) (lit 4)) (hash)) '(lit 5/2))

     ;; not applied to a non-boolean -> maybe
     (check-equal? (eval-expr '(not (lit 5)) (hash)) '(lit maybe))

     ;; and/or with a non-boolean operand -> maybe
     (check-equal? (eval-expr '(binary-op "and" (lit yes) (lit 5)) (hash)) '(lit maybe))

     ;; deeply nested unbound variable ripples all the way up
     (check-equal? (eval-expr '(binary-op "*"
                                          (binary-op "+" (var "a") (var "b"))
                                          (lit 2))
                              (hash "a" 3))
                   '(lit maybe))

     ;; Type mismatch traps the complex number
     (check-equal? (eval-expr '(binary-op "<" (var "c") (lit 10)) (hash "c" 3+4i))
                   '(lit maybe))

     ;; Cannot compare string magnitude to number
     (check-equal? (eval-expr '(binary-op ">" (lit "apple") (lit 5)) (hash))
                   '(lit maybe))

     ;; Unbound variable -> (lit maybe); not maybe -> maybe
     (check-equal? (eval-expr '(not (var "missing_flag")) (hash))
                   '(lit maybe))

     ;; Type mismatch between literal string and literal number
     (check-equal? (eval-expr '(binary-op "*" (lit "text") (lit 0)) (hash))
                   '(lit maybe))

     ;; (var "x") -> (lit maybe); (maybe or maybe) -> maybe; (maybe and no) -> no
     (check-equal? (eval-expr '(binary-op "and"
                                          (binary-op "or" (var "x") (lit maybe))
                                          (lit no))
                              (hash))
                   '(lit no))

     ;; ===== Additional tests =====

     ;; --- Arithmetic operators, all four, with literals ---
     (check-equal? (eval-expr '(binary-op "+" (lit 2) (lit 3)) (hash)) '(lit 5))
     (check-equal? (eval-expr '(binary-op "-" (lit 2) (lit 3)) (hash)) '(lit -1))
     (check-equal? (eval-expr '(binary-op "*" (lit 2) (lit 3)) (hash)) '(lit 6))
     (check-equal? (eval-expr '(binary-op "/" (lit 7) (lit 2)) (hash)) '(lit 7/2))

     ;; --- Division by zero, exact and inexact ---
     (check-equal? (eval-expr '(binary-op "/" (lit 1) (lit 0)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "/" (lit 1) (lit 0.0)) (hash)) '(lit maybe))

     ;; --- String concatenation ---
     (check-equal? (eval-expr '(binary-op "~" (lit "a") (lit "b")) (hash)) '(lit "ab"))

     ;; --- Relational operators: numbers ---
     (check-equal? (eval-expr '(binary-op "==" (lit 1) (lit 1)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "/=" (lit 1) (lit 1)) (hash)) '(lit no))
     (check-equal? (eval-expr '(binary-op "<" (lit 1) (lit 2)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "<=" (lit 2) (lit 2)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op ">" (lit 3) (lit 2)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op ">=" (lit 2) (lit 3)) (hash)) '(lit no))

     ;; --- Relational operators: strings ---
     (check-equal? (eval-expr '(binary-op "==" (lit "a") (lit "a")) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "/=" (lit "a") (lit "b")) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "<" (lit "a") (lit "b")) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "<=" (lit "b") (lit "b")) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op ">" (lit "b") (lit "a")) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op ">=" (lit "a") (lit "b")) (hash)) '(lit no))

     ;; --- Type mismatches in each category ---
     (check-equal? (eval-expr '(binary-op "+" (lit 1) (lit "a")) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "~" (lit "a") (lit 1)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "<" (lit 1) (lit "a")) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "and" (lit 1) (lit yes)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(not (lit 1)) (hash)) '(lit maybe))

     ;; --- Unbound variables in different contexts ---
     (check-equal? (eval-expr '(var "missing") (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "+" (var "missing") (lit 1)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "~" (var "missing") (lit "a")) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "and" (var "missing") (lit yes)) (hash)) '(lit maybe))

     ;; --- Type errors in arithmetic with literals ---
     (check-equal? (eval-expr '(binary-op "+" (lit "hello") (lit 0)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "-" (lit "hello") (lit 0)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "*" (lit "hello") (lit 1)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "*" (lit "hello") (lit 0)) (hash)) '(lit maybe))
     (check-equal? (eval-expr '(binary-op "-" (lit "hello") (lit "hello")) (hash)) '(lit maybe))

     ;; --- Variables bound to WRONG types. ---
     ;; Algebraic identities evaluate structurally first.
     ;; Expressions like x+0 return the bound wrong-typed literal ("hello"),
     ;; and x-x or x*0 optimize to 0 before the mismatch is triggered.
     (check-equal? (eval-expr '(binary-op "+" (var "x") (lit 0)) (hash "x" "hello")) '(lit "hello"))
     (check-equal? (eval-expr '(binary-op "-" (var "y") (lit 0)) (hash "y" "hello")) '(lit "hello"))
     (check-equal? (eval-expr '(binary-op "*" (var "x") (lit 1)) (hash "x" "hello")) '(lit "hello"))
     (check-equal? (eval-expr '(binary-op "-" (var "z") (var "z")) (hash "z" "hello")) '(lit 0))
     (check-equal? (eval-expr '(binary-op "*" (var "x") (lit 0)) (hash "x" "hello")) '(lit 0))

     ;; --- Error subexpressions propagate ---
     ;; x + 0 evaluates x, so (/ 10 0) becomes (lit maybe) and then the
     ;; addition is a type mismatch -> (lit maybe).
     (check-equal? (eval-expr '(binary-op "+"
                                          (binary-op "/" (lit 10) (lit 0))
                                          (lit 0))
                              (hash))
                   '(lit maybe))

     ;; x * 0 structurally evaluates to 0 via algebraic identity,
     ;; bypassing the nested division-by-zero error completely.
     (check-equal? (eval-expr '(binary-op "*"
                                          (binary-op "/" (lit 10) (lit 0))
                                          (lit 0))
                              (hash))
                   '(lit 0))

     ;; x - x structurally matches identical branches and evaluates to 0,
     ;; pruning both div-by-zero errors before they can propagate.
     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "/" (lit 10) (lit 0))
                                          (binary-op "/" (lit 10) (lit 0)))
                              (hash))
                   '(lit 0))

     ;; --- Arithmetic with like terms ---
     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "*" (var "A") (lit 6))
                                          (binary-op "*" (lit 3) (var "A")))
                              (hash "A" 10))
                   '(lit 30))

     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "*" (lit 6) (binary-op "+" (var "x") (lit 1)))
                                          (binary-op "*" (lit 3) (binary-op "+" (var "x") (lit 1))))
                              (hash "x" 2))
                   '(lit 9))

     ;; Structurally matches the x - x = 0 identity before A is looked up,
     ;; so it returns 0 instead of propagating the string multiplication type mismatch.
     (check-equal? (eval-expr '(binary-op "-"
                                          (binary-op "*" (lit 6) (var "A"))
                                          (binary-op "*" (lit 6) (var "A")))
                              (hash "A" "hello"))
                   '(lit 0))

     ;; --- Deep fixed-point / nested expressions ---
     (check-equal? (eval-expr '(binary-op "*"
                                          (lit 1)
                                          (binary-op "+" (var "x") (lit 0)))
                              (hash "x" 5))
                   '(lit 5))

     ;; Structural identity x * 0 = 0 collapses the unbound variable branch to 0
     ;; before evaluation, bypassing the unbound error. (+ 6 0) evaluates to 6.
     (check-equal? (eval-expr '(binary-op "+"
                                          (binary-op "*" (lit 2) (lit 3))
                                          (binary-op "*" (lit 0) (var "unbound")))
                              (hash))
                   '(lit 6))

     ;; --- Full logical tables, missing corners ---
     (check-equal? (eval-expr '(binary-op "and" (lit yes) (lit yes)) (hash)) '(lit yes))
     (check-equal? (eval-expr '(binary-op "or" (lit no) (lit no)) (hash)) '(lit no))
     (check-equal? (eval-expr '(binary-op "and" (lit no) (lit no)) (hash)) '(lit no))
     (check-equal? (eval-expr '(binary-op "or" (lit yes) (lit yes)) (hash)) '(lit yes))

     ;; --- Nested logical/relational ---
     (check-equal? (eval-expr '(binary-op "and"
                                          (binary-op ">" (lit 5) (lit 3))
                                          (not (lit no)))
                              (hash))
                   '(lit yes))

     (check-equal? (eval-expr '(binary-op "or"
                                          (binary-op "==" (lit 1) (lit 2))
                                          (lit yes))
                              (hash))
                   '(lit yes))
     
     ;; Identity bypasses the unbound variable error
     (check-equal? (eval-expr '(binary-op "-" (var "z") (var "z")) (hash)) 
                   '(lit 0))

     (check-equal? (eval-expr '(binary-op "*" (var "total") (lit 0)) (hash)) 
                   '(lit 0))
                        
  ))

  

  ;; run-tests prints the detailed failure log and returns the integer count of failures
  (let ([failed-count (run-tests evaluator-tests)])
    (when (= failed-count 0)
      (displayln "All tests passed!"))))