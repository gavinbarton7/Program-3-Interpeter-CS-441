#lang racket
;; ============================================================================
;; CS 441 - Program 3: The Interpreter
;;
;; Combines:
;;   * rd-parser.rkt      (Program 2) : source text -> statement/program AST
;;   * expr-evaluator.rkt (Program 1) : expression AST + env -> (lit value)
;; into a stateful, tree-walking statement interpreter.
;;
;; ARCHITECTURE: TWO ENGINES
;; ----------------------------------------------------------------------------
;;   eval-expr        (Program 1, untouched) -- stateless; reduces an expression
;;                    to a (lit v) node without modifying any environment.
;;   interpret-stmt   (this file)            -- stateful; executes one statement
;;                    and returns a tagged result describing the new state:
;;                      (next env)            normal completion
;;                      (yielded value env)   a `yield` was hit; stop and bubble
;;
;; Only the `evaluate-expression` bridge in Section 2 calls `eval-expr`, and
;; statement handlers never inspect expression internals.
;;
;; ENVIRONMENT MODEL
;; ----------------------------------------------------------------------------
;; An environment is a list of immutable hash frames, ordered from innermost
;; (local) frame to outermost (global) frame. Updating a variable produces a
;; new list with an updated frame; existing frames are never mutated.
;;
;;   Global only:           (list (hash "X" 3))
;;   Inside a routine call: (list (hash "X" "hello") (hash "X" 3))
;;
;; Frames are pushed in three places:
;;   * run-program        -> the global frame
;;   * call-routine       -> one activation frame per routine invocation
;;   * run-scoped-block   -> one frame per choose branch or loop iteration
;;                           (popped when the branch/body completes or yields)
;;
;; Each frame stores two disjoint key types so variables and routines cannot
;; collide:
;;   "name"                 -> variable value (number, string, or 'yes/'no/'maybe)
;;   (list 'routine "name") -> routine-def struct for a routine declared in that block
;; ============================================================================

(require (only-in "rd-parser.rkt" parse-source parse-file)
         (only-in "expr-evaluator.rkt" eval-expr))

(provide interpret-stmt interpret-stmts run-program run-source run-file)

;; ============================================================================
;; SECTION 1: Environment (Scope Frames)
;; ============================================================================

;; Stores a routine's formal parameters and body block in its defining frame.
(struct routine-def (params block))

;; Converts parser identifier symbols to string hash keys (passes strings through).
(define (->key name)
  (if (symbol? name) (symbol->string name) name))

;; Distinct key shape for routines so they never collide with variable names.
(define (routine-key name)
  (list 'routine (->key name)))

;; Returns the index (0 = innermost) of the first frame containing `key`, or #f.
;; Left-to-right scanning implements local-before-global lookup.
(define (find-frame-index env key)
  (for/first ([frame (in-list env)]
              [i (in-naturals)]
              #:when (hash-has-key? frame key))
    i))

;; Implements `=>`. Updates the innermost frame that already binds `name`
;; (allowing routines and nested blocks to mutate outer variables), or creates
;; a new binding in the innermost frame (index 0) if none exists.
(define (assign-var env name value)
  (define key (->key name))
  (define idx (or (find-frame-index env key) 0))
  (list-update env idx (lambda (frame) (hash-set frame key value))))

;; Merges the frame list into a single flat hash for Program 1's `eval-expr`.
;; Folding from global to local ensures inner bindings shadow outer ones.
;; Routine entries (non-string keys) are skipped.
(define (flatten-env env)
  (for*/fold ([flat (hash)])
             ([frame (in-list (reverse env))]
              [(k v) (in-hash frame)]
              #:when (string? k))
    (hash-set flat k v)))

;; Constructs a fresh frame for a block: parameters first, then declared
;; variables initialized to 'maybe, then declared routines. Initializing
;; declared locals to 'maybe establishes the local binding so inner `decl`
;; names shadow outer variables without overwriting same-named parameters.
(define (make-frame params arg-values blk)
  (match-define `(block ,decls ,routines ,_) blk)
  (define with-params
    (for/fold ([f (hash)])
              ([p (in-list params)] [v (in-list arg-values)])
      (hash-set f (->key (first p)) v)))
  (define with-decls
    (for*/fold ([f with-params])
               ([d (in-list decls)] [id (in-list (second d))])
      (if (hash-has-key? f (->key id))
          f
          (hash-set f (->key id) 'maybe))))
  (for/fold ([f with-decls]) ([r (in-list routines)])
    (match r
      [`(routine ,name ,rparams ,_ ,body)
       (hash-set f (routine-key name) (routine-def rparams body))])))

;; Extracts the statement list from a `(block decls routines stmts)` node.
(define (block-stmts blk)
  (match blk [`(block ,_ ,_ ,stmts) stmts]))

;; ============================================================================
;; SECTION 2: Bridge to the Expression Engine (eval-expr)
;; ============================================================================

;; Translates Program 2's parser expression AST into Program 1's evaluator AST:
;;
;;   Parser AST (Program 2)      Evaluator AST (Program 1)
;;   5 / "hi"                    (lit 5) / (lit "hi")
;;   (bool yes)                  (lit yes)
;;   (var x)       [symbol]      (var "x")             [string]
;;   (+ l r)       [symbol op]   (binary-op "+" l r)   [string op]
;;   (not e)                     (not e)
;;
;; Unrecognized nodes degrade to `(lit maybe)`.
;; Note: Program 1 applies structural algebraic identities (e.g., x * 0 = 0,
;; x - x = 0) before variable lookup, so expressions such as `ghost * 0`
;; reduce to 0 even when `ghost` is unbound.

;; Valid binary operator symbols from Program 2's parser. Used below to
;; distinguish binary expressions from 3-element `(call name args)` nodes.
(define binary-op-symbols '(+ - * / ~ == /= < <= > >= and or))

(define (parser-expr->eval-ast expr)
  (match expr
    [(? real? n)   `(lit ,n)]
    [(? string? s) `(lit ,s)]
    [`(bool ,b)    `(lit ,b)]
    [`(var ,x)     `(var ,(symbol->string x))]
    [`(not ,e)     `(not ,(parser-expr->eval-ast e))]
    [`(,(? (lambda (op) (memq op binary-op-symbols)) op) ,l ,r)
     `(binary-op ,(symbol->string op)
                 ,(parser-expr->eval-ast l)
                 ,(parser-expr->eval-ast r))]
    [_ '(lit maybe)]))

;; Evaluates a parser expression in `env` and unwraps the raw value from `(lit v)`.
;; This is the sole entry point from the statement engine into `eval-expr`.
(define (evaluate-expression expr env)
  (match (eval-expr (parser-expr->eval-ast expr) (flatten-env env))
    [`(lit ,v) v]
    [_ 'maybe]))

;; Evaluates a control-flow guard to 'yes, 'no, or 'maybe.
;; Non-boolean results are treated as ambiguous ('maybe) rather than crashing.
(define (evaluate-guard expr env)
  (match (evaluate-expression expr env)
    ['yes 'yes]
    ['no  'no]
    [_    'maybe]))

;; ============================================================================
;; SECTION 3: Execution Signals
;; ============================================================================

;; Every statement returns a tagged list:
;;   (next env)           proceed to the next statement with `env`
;;   (yielded value env)  halt the current routine and bubble `value` upward

(define (signal-next env)        (list 'next env))
(define (signal-yield value env) (list 'yielded value env))

;; ============================================================================
;; SECTION 4: The Statement Runner
;; ============================================================================

;; Executes a list of statements sequentially, threading the environment through.
;; Stops immediately and propagates any `(yielded value env)` signal upward.
(define (interpret-stmts stmts env)
  (let loop ([stmts stmts] [env env])
    (match stmts
      ['() (signal-next env)]
      [(cons stmt more)
       (match (interpret-stmt stmt env)
         [(list 'next env*) (loop more env*)]
         [yielded-signal    yielded-signal])])))

;; Executes a single statement node and returns `(next env)` or `(yielded value env)`.
(define (interpret-stmt stmt env)
  (match stmt
    ;; Empty statement (`;`)
    [`(empty) (signal-next env)]

    ;; Routine call assigned to a target (`invoke f(...) => x`).
    ;; Matched before general assignment so the call is dispatched properly.
    [`(assign (call ,name ,args) ,target)
     (match-define (list value env*) (call-routine name args env))
     (signal-next (assign-var env* target value))]

    ;; Expression assignment (`<expr> => x`).
    ;; Semantic faults evaluate to 'maybe and overwrite the target variable.
    [`(assign ,expr ,target)
     (signal-next (assign-var env target (evaluate-expression expr env)))]

    ;; Bare routine call (`invoke f(...)`), discarding the return value.
    [`(call ,name ,args)
     (match-define (list _ env*) (call-routine name args env))
     (signal-next env*)]

    ;; Conditional selection (`choose [g] match {..} [otherwise {..}]`)
    [`(choose ,guard ,then-stmts)
     (run-choose guard then-stmts '() env)]
    [`(choose ,guard ,then-stmts ,else-stmts)
     (run-choose guard then-stmts else-stmts env)]

    ;; Conditional loop (`loop until [g] do {..}`)
    [`(loop-until ,guard ,body)
     (run-loop guard body env)]

    ;; Yield statement (`yield <expr>`)
    [`(yield ,expr)
     (signal-yield (evaluate-expression expr env) env)]

    [_ (error "interpret-stmt: unknown statement node:" stmt)]))

;; ---- Block Scoping ---------------------------------------------------------

;; Pushes a fresh frame for a `{...}` branch or loop body and pops it via `cdr`
;; upon normal exit or yield. Updates to existing outer bindings persist in the
;; remaining frames, while newly introduced local bindings vanish on exit.
(define (run-scoped-block stmts env)
  (define scoped-env (cons (hash) env))
  (match (interpret-stmts stmts scoped-env)
    [(list 'next env*)      (signal-next (cdr env*))]
    [(list 'yielded v env*) (signal-yield v (cdr env*))]))

;; ---- Selection -------------------------------------------------------------

;; 'yes -> run then-branch; 'no -> run else-branch (no-op if omitted);
;; 'maybe -> skip both branches and continue without changing state.
(define (run-choose guard then-stmts else-stmts env)
  (match (evaluate-guard guard env)
    ['yes   (run-scoped-block then-stmts env)]
    ['no    (run-scoped-block else-stmts env)]
    ['maybe (signal-next env)]))

;; ---- Iteration -------------------------------------------------------------

;; Pre-checks the guard before each iteration (tail-recursive):
;; 'yes -> stop; 'maybe -> halt immediately; 'no -> execute body in a fresh
;; block frame and repeat. A `yield` in the body exits the loop and bubbles up.
(define (run-loop guard body env)
  (let loop ([env env])
    (match (evaluate-guard guard env)
      ['yes   (signal-next env)]
      ['maybe (signal-next env)]
      ['no    (match (run-scoped-block body env)
                [(list 'next env*) (loop env*)]
                [yielded-signal    yielded-signal])])))

;; ============================================================================
;; SECTION 5: Routine Invocation
;; ============================================================================

;; Executes a routine call and returns `(list return-value updated-caller-env)`.
;;
;; Lifecycle:
;;   1. Argument Freeze  : evaluate arguments eagerly in the caller's environment.
;;   2. Lookup           : locate the routine and its defining frame index `idx`.
;;   3. Activation       : push a new frame (params + local decls + nested routines)
;;                         onto the defining chain `(list-tail env idx)` for
;;                         strict lexical scoping.
;;   4. Execution        : run the routine body statements.
;;   5. Yield Intercept  : pop the activation frame `(cdr env*)` and splice the
;;                         updated defining chain back behind `caller-only-frames`
;;                         so outer/global mutations persist while callee locals
;;                         are discarded.
;;
;; Calling an undefined routine, passing the wrong number of arguments, or
;; falling off the end without yielding degrades gracefully to 'maybe.
(define (call-routine name args env)
  ;; 1. Argument freeze (eager evaluation in caller's environment)
  (define arg-values
    (for/list ([a (in-list args)]) (evaluate-expression a env)))

  ;; 2. Fetch routine metadata
  (define key (routine-key name))
  (define idx (find-frame-index env key))
  (define rtn (and idx (hash-ref (list-ref env idx) key)))

  (cond
    [(not (and rtn (= (length arg-values) (length (routine-def-params rtn)))))
     (list 'maybe env)]
    [else
     ;; 3. Activation: anchor on the defining chain (lexical scoping)
     (define defining-chain (list-tail env idx))
     (define frame (make-frame (routine-def-params rtn) arg-values (routine-def-block rtn)))
     (define callee-env (cons frame defining-chain))

     ;; Caller-specific frames above `idx` are hidden from the callee and
     ;; preserved verbatim for splicing on return.
     (define caller-only-frames (take env idx))

     ;; 4. Execute body
     (match (interpret-stmts (block-stmts (routine-def-block rtn)) callee-env)
       ;; 5. Yield intercept: pop activation frame and splice defining chain back
       [(list 'yielded v env*)
        (list v (append caller-only-frames (cdr env*)))]
       ;; Routine ended without a yield
       [(list 'next env*)
        (list 'maybe (append caller-only-frames (cdr env*)))])]))

;; ============================================================================
;; SECTION 6: Program Entry Points
;; ============================================================================

;; Strips internal routine-def entries so returned environments contain only
;; variable bindings.
(define (variables-only env)
  (for/list ([frame (in-list env)])
    (for/hash ([(k v) (in-hash frame)] #:when (string? k))
      (values k v))))

;; Runs a parsed `(program Name (block ...))` AST and returns the final
;; variable-only environment. A top-level `yield` terminates execution early.
(define (run-program ast)
  (match ast
    [`(program ,_ ,blk)
     (define global-env (list (make-frame '() '() blk)))
     (define final-env
       (match (interpret-stmts (block-stmts blk) global-env)
         [(list 'next env)      env]
         [(list 'yielded _ env) env]))
     (variables-only final-env)]))

;; Parses and runs a source string, returning either the final environment
;; or the parser's syntax error message string.
(define (run-source src)
  (define ast (parse-source src))
  (if (string? ast)
      ast
      (run-program ast)))

;; Reads a source file from disk and executes it via `run-source`.
(define (run-file path)
  (run-source (file->string path)))

;; CLI entry point: `racket interpreter.rkt file1.txt file2.txt ...`
(module+ main
  (for ([path (current-command-line-arguments)])
    (printf "=== ~a ===\n" path)
    (define result (run-file path))
    (if (string? result)
        (displayln result)
        (pretty-write result))
    (newline)))

;; ============================================================================
;; SECTION 7: Tests   (raco test interpreter.rkt)
;; ============================================================================

(module+ test
  (require rackunit)

  ;; ---- Assignment & 3VL Integrity ------------------------------------------
  (test-case "Global mutability: x=5, y=7"
    (check-equal?
     (run-source "program T { decl x, y as int; 5 => x; x + 2 => y; }")
     (list (hash "x" 5 "y" 7))))

  (test-case "3VL Integrity Constraint: div by zero overwrites existing value and propagates"
    (check-equal?
     (run-source "program T { decl z, w as int; 5 => z; 10 / 0 => z; z + 1 => w; }")
     (list (hash "z" 'maybe "w" 'maybe))))

  (test-case "3VL Integrity Constraint: type mismatch and unbound ref overwrite target"
    (check-equal?
     (run-source
      "program T {
      decl a, b as int;
      10 => a;
      20 => b;
      5 + `bad` => a;
      missingVar => b;
      }")
     (list (hash "a" 'maybe "b" 'maybe))))

  ;; ---- Standard Types, Operators & Negative Values -------------------------
  (test-case "Standard types and operators: real, string, and bool"
    (check-equal?
     (run-source
      "program T {
      decl r as real;
      decl s as string;
      decl b as bool;
      1.5 + 2.25 => r;
      `hi ` ~ `there` => s;
      (s == `hi there`) and not no => b;
      }")
     (list (hash "r" 3.75 "s" "hi there" "b" 'yes))))

  (test-case "Negative values: arithmetic, comparisons, and loop termination"
    (check-equal?
     (run-source
      "program T {
      decl x, count as int;
      0 - 3 => x;
      0 => count;
      loop until [x >= 0] do {
        x + 1 => x;
        count + 1 => count;
      };
      }")
     (list (hash "x" 0 "count" 3))))

  ;; ---- Selection (choose) --------------------------------------------------
  (test-case "Conditional: yes and no branches"
    (check-equal?
     (run-source "program T { decl r as int; choose [1 < 2] match { 1 => r; } otherwise { 2 => r; }; }")
     (list (hash "r" 1)))
    (check-equal?
     (run-source "program T { decl r as int; choose [1 > 2] match { 1 => r; } otherwise { 2 => r; }; }")
     (list (hash "r" 2))))

  (test-case "Conditional without otherwise: no guard is a no-op"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      5 => r;
      choose [1 > 2] match { 99 => r; };
      }")
     (list (hash "r" 5))))

  (test-case "3VL conditional bypass: maybe guard skips both branches"
    (check-equal?
     (run-source "program T { decl r as int; 0 => r; choose [ghost > 1] match { 1 => r; } otherwise { 2 => r; }; }")
     (list (hash "r" 0))))

  (test-case "Compound 3VL guards: Kleene absorption and ambiguity"
    (check-equal?
     (run-source
      "program T {
      decl a, b, c as int;
      0 => a; 0 => b; 0 => c;
      choose [no and (ghost > 0)] match { 1 => a; } otherwise { 2 => a; };
      choose [yes or (ghost > 0)] match { 1 => b; } otherwise { 2 => b; };
      choose [yes and (ghost > 0)] match { 1 => c; } otherwise { 2 => c; };
      }")
     (list (hash "a" 2 "b" 1 "c" 0))))

  ;; ---- Iteration (loop until) ----------------------------------------------
  (test-case "Loop runs until guard is yes"
    (check-equal?
     (run-source "program T { decl i as int; 0 => i; loop until [i >= 3] do { i + 1 => i; }; }")
     (list (hash "i" 3))))

  (test-case "3VL loop bypass: maybe guard halts the loop immediately"
    (check-equal?
     (run-source "program T { decl n as int; 0 => n; loop until [ghost > 1] do { n + 1 => n; }; }")
     (list (hash "n" 0))))

  (test-case "Loop pre-check (0 iterations) and mid-loop maybe halt"
    (check-equal?
     (run-source
      "program T {
      decl a, b, denom as int;
      0 => a;
      loop until [a == 0] do { a + 1 => a; };
      0 => b;
      2 => denom;
      loop until [(10 / denom) > 100] do {
        b + 1 => b;
        denom - 1 => denom;
      };
      }")
     (list (hash "a" 0 "b" 2 "denom" 0))))

  ;; ---- Scoping, Routines, Lexical Anchor & Yield ---------------------------
  (test-case "Scope isolation: routine's local x does not touch global x"
    (check-equal?
     (run-source
      "program T {
      decl x, r as int;
      routine f() returns int { decl x as int; 99 => x; yield x; }
      3 => x;
      invoke f() => r;
      }")
     (list (hash "x" 3 "r" 99))))

  (test-case "Parameter shadows global of the same name"
    (check-equal?
     (run-source
      "program T {
      decl g, r as int;
      routine bump(g: int) returns int { g + 1 => g; yield g; }
      10 => g;
      invoke bump(5) => r;
      }")
     (list (hash "g" 10 "r" 6))))

  (test-case "Undeclared local variable in routine does not leak to global scope"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine f() returns int {
        42 => secret;
        yield secret;
      }
      invoke f() => r;
      }")
     (list (hash "r" 42))))

  (test-case "Routine without a local decl updates the global; yield stops the routine"
    (check-equal?
     (run-source
      "program T {
      decl g, r as int;
      routine setg() returns int { 42 => g; yield 1; 77 => g; }
      invoke setg() => r;
      }")
     (list (hash "g" 42 "r" 1))))

  (test-case "Eager evaluation: arguments freeze in caller's env before callee runs"
    (check-equal?
     (run-source
      "program T {
      decl g, r as int;
      routine mutateAndReturn(v: int) returns int {
        100 => g;
        yield v;
      }
      10 => g;
      invoke mutateAndReturn(g + 5) => r;
      }")
     (list (hash "g" 100 "r" 15))))

  (test-case "Lexical anchor: callee sees defining (global) scope, not caller's local"
    (check-equal?
     (run-source
      "program T {
      decl x, r as int;
      routine readX() returns int { yield x; }
      routine caller() returns int {
        decl x, tmp as int;
        99 => x;
        invoke readX() => tmp;
        yield tmp;
      }
      10 => x;
      invoke caller() => r;
      }")
     (list (hash "x" 10 "r" 10))))

  (test-case "Nested routine accesses and updates enclosing routine's local frame"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine outer() returns int {
        decl a as int;
        routine bump() returns int { a + 5 => a; yield a; }
        10 => a;
        invoke bump();
        yield a;
      }
      invoke outer() => r;
      }")
     (list (hash "r" 15))))

  (test-case "Recursion: factorial"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine fact(n: int) returns int {
        decl sub as int;
        choose [n <= 1] match { yield 1; }
        otherwise { invoke fact(n - 1) => sub; yield n * sub; };
      }
      invoke fact(5) => r;
      }")
     (list (hash "r" 120))))

  (test-case "Yield bubbles out of a loop and a choose"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine first(limit: int) returns int {
        decl i as int;
        0 => i;
        loop until [i > 100] do {
          choose [i * i > limit] match { yield i; };
          i + 1 => i;
        };
        yield 0 - 1;
      }
      invoke first(50) => r;
      }")
     (list (hash "r" 8))))

  (test-case "Top-level yield halts program before remaining statements"
    (check-equal?
     (run-source
      "program T {
      decl x as int;
      1 => x;
      yield x;
      99 => x;
      }")
     (list (hash "x" 1))))

  (test-case "Bare invoke preserves global side effects"
    (check-equal?
     (run-source
      "program T {
      decl g as int;
      routine inc() returns int { g + 1 => g; yield g; }
      0 => g;
      invoke inc();
      invoke inc();
      }")
     (list (hash "g" 2))))

  (test-case "Graceful routine failures: undefined, wrong arity, and missing yield"
    (check-equal?
     (run-source
      "program T {
      decl a, b, c as int;
      routine oneArg(x: int) returns int { yield x; }
      routine noYield() returns int { decl t as int; 5 => t; }
      1 => a; 2 => b; 3 => c;
      invoke nothing() => a;
      invoke oneArg(1, 2) => b;
      invoke noYield() => c;
      }")
     (list (hash "a" 'maybe "b" 'maybe "c" 'maybe))))

  ;; ---- Block Scoping -------------------------------------------------------
  (test-case "Choose branch is a block scope: new name does not leak, outer update does"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      5 => r;
      choose [yes] match { 99 => newvar; 7 => r; };
      }")
     (list (hash "r" 7))))

  (test-case "Loop iteration is a block scope: fresh frame per pass"
    (check-equal?
     (run-source
      "program T {
      decl n as int;
      0 => n;
      loop until [n >= 3] do {
        5 => temp;
        n + 1 => n;
      };
      }")
     (list (hash "n" 3))))

  (test-case "Yield unwinds nested scope frames cleanly"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine f() returns int {
        decl i as int;
        0 => i;
        loop until [i >= 3] do {
          choose [i == 2] match { yield i; };
          i + 1 => i;
        };
        yield 0 - 1;
      }
      invoke f() => r;
      }")
     (list (hash "r" 2))))

  ;; ---- Boundary Cases & Integration ----------------------------------------
  (test-case "Empty statements and non-boolean guard degradation"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      ;
      5 => r;
      choose [42] match { 1 => r; } otherwise { 2 => r; };
      ;
      }")
     (list (hash "r" 5))))

  (test-case "Keyword-as-identifier execution (match, until)"
    (check-equal?
     (run-source
      "program T {
      decl match, until as int;
      5 => match;
      choose [match == 5] match { match + 1 => until; };
      }")
     (list (hash "match" 5 "until" 6))))

  (test-case "run-program returns clean variable-only frames"
    (define ast
      (parse-source
       "program T {
       decl x as int;
       routine f() returns int { yield 7; }
       invoke f() => x;
       }"))
    (check-equal? (run-program ast) (list (hash "x" 7))))

  (test-case "Program 1 algebraic identity: unbound * 0 reduces structurally to 0"
    (check-equal?
     (run-source "program T { decl r as int; ghost * 0 => r; }")
     (list (hash "r" 0))))

  (test-case "Syntax errors pass through as a string"
    (check-equal?
     (run-source "program T {
decl x as int
5 => x;
}")
     "Syntax error on line 3: expected ';' but found '5'"))

  ;; ---- Additional Edge Cases -----------------------------------------------
  ;; Variables use string keys while routines use `(routine "name")`, so they
  ;; can share an identifier without colliding.
  (test-case "Variable and routine can share the same name without collision"
    (check-equal?
     (run-source
      "program T {
      decl f as int;
      routine f() returns int { yield 42; }
      10 => f;
      invoke f() => f;
      }")
     (list (hash "f" 42))))

  (test-case "Block scope termination: variables assigned inside block are unbound outside"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      choose [yes] match { 99 => hidden; };
      hidden => r;
      }")
     (list (hash "r" 'maybe))))

  (test-case "Assignment updates outer scope frame if variable exists there (deep nesting)"
    (check-equal?
     (run-source
      "program T {
      decl x as int;
      10 => x;
      choose [yes] match {
        choose [yes] match {
          99 => x;
        };
      };
      }")
     (list (hash "x" 99))))

  (test-case "Lexical anchor: callee mutates defining scope, not caller's local"
    (check-equal?
     (run-source
      "program T {
      decl x as int;
      decl r as int;
      routine globalMutator() returns int {
        100 => x;
        yield x;
      }
      routine caller() returns int {
        decl x as int;
        20 => x;
        invoke globalMutator();
        yield x;
      }
      10 => x;
      invoke caller() => r;
      }")
     (list (hash "x" 100 "r" 20))))

  ;; Empty blocks use `;` because the parser requires at least one statement.
  (test-case "Empty program and empty blocks execute gracefully"
    (check-equal?
     (run-source "program T { ; }")
     (list (hash)))
    (check-equal?
     (run-source "program T { decl x as int; choose [yes] match { ; }; }")
     (list (hash "x" 'maybe))))

  (test-case "Routine call with a maybe-degrading argument propagates maybe"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine addOne(x: int) returns int { yield x + 1; }
      invoke addOne(10 / 0) => r;
      }")
     (list (hash "r" 'maybe))))

  (test-case "Yielding a faulty expression returns maybe cleanly"
    (check-equal?
     (run-source
      "program T {
      decl r as int;
      routine bad() returns int { yield 10 / 0; }
      5 => r;
      invoke bad() => r;
      }")
     (list (hash "r" 'maybe)))))