#lang racket
;; =====================================================================
;; CS 441 - Program 2: Recursive Descent Parser
;; =====================================================================
;;
;; Turns source text into an S-expression AST.
;;
;; THE TWIST: keywords are NOT reserved words, so the language is not
;; context-free.  We use "parser-level demotion":
;;
;;   * The lexer is dumb and context-free.  EVERY alphabetic word
;;     (decl, until, match, x, program ...) becomes a generic 'word token.
;;   * The parser decides, at each spot, whether a word is acting as a
;;     keyword or as an identifier -- by checking the token's string value
;;     AND the grammatical position (using 1-3 tokens of lookahead where
;;     needed).
;;
;; AST SHAPES:
;;   (program Name BLOCK)
;;   BLOCK   = (block (DECL ...) (ROUTINE ...) (STMT ...))
;;   DECL    = (decl (x y ...) TYPE)            TYPE = int|real|bool|string
;;   ROUTINE = (routine name ((p TYPE) ...) TYPE BLOCK)
;;   STMT    = (assign EXPR target)
;;           | (choose COND (STMT ...))
;;           | (choose COND (STMT ...) (STMT ...))     ; with otherwise
;;           | (loop-until COND (STMT ...))
;;           | (call name (EXPR ...))                  ; bare invoke
;;           | (yield EXPR)
;;           | (empty)
;;   EXPR    = number | "string" | (bool yes|no|maybe) | (var x)
;;           | (not EXPR) | (OP EXPR EXPR)   
;;           | (call name (EXPR ...))        
;; =====================================================================
(provide parse-source parse-file tokenize)

;; ---------------------------------------------------------------------
;; DATA TYPES
;; ---------------------------------------------------------------------
(struct token (type value line) #:transparent)
(struct parse-error (line message))

;; =====================================================================
;; PART 1: THE LEXER  (context-free; knows nothing about keywords)
;; =====================================================================
(define (letter? c) (or (char<=? #\a c #\z) (char<=? #\A c #\Z)))
(define (digit? c)  (char<=? #\0 c #\9))
(define (alnum? c)  (or (letter? c) (digit? c)))

(define (scan-while src start pred)
  (let loop ([i start])
    (if (and (< i (string-length src)) (pred (string-ref src i)))
        (loop (add1 i))
        i)))

(define (count-newlines s)
  (for/sum ([c (in-string s)]) (if (char=? c #\newline) 1 0)))

(define two-char-symbols '("=>" "==" "/=" "<=" ">="))
(define one-char-symbols (string->list "(){}[],;:+-*/~<>"))

(define (tokenize src)
  (define len (string-length src))
  (let loop ([i 0] [line 1] [acc '()])
    (cond
      [(>= i len) (reverse (cons (token 'eof "" line) acc))]
      [else
       (define c (string-ref src i))
       (cond
         ;; newline: bump the line counter
         [(char=? c #\newline) (loop (add1 i) (add1 line) acc)]
         [(char-whitespace? c) (loop (add1 i) line acc)]
         
         ;; COMMENT: "--" discards everything up to the newline
         [(and (char=? c #\-) (< (add1 i) len)
               (char=? (string-ref src (add1 i)) #\-))
          (loop (scan-while src i (λ (ch) (not (char=? ch #\newline)))) line acc)]
         
         ;; WORD: letter followed by letters/digits.
         [(letter? c)
          (define end (scan-while src i alnum?))
          (loop end line (cons (token 'word (substring src i end) line) acc))]
         
         ;; NUMBER: digits, or digits "." digits
         [(digit? c)
          (define int-end (scan-while src i digit?))
          (if (and (< (add1 int-end) len)
                   (char=? (string-ref src int-end) #\.)
                   (digit? (string-ref src (add1 int-end))))
              (let ([end (scan-while src (add1 int-end) digit?)])
                (loop end line
                      (cons (token 'real (string->number (substring src i end)) line) acc)))
              (loop int-end line
                    (cons (token 'int (string->number (substring src i int-end)) line) acc)))]
         
         ;; STRING: `...` 
         [(char=? c #\`)
          (define close (scan-while src (add1 i) (λ (ch) (not (char=? ch #\`)))))
          (when (>= close len)
            (fail (token 'bad "`" line) "unterminated string literal"))
          (define text (substring src (add1 i) close))
          (loop (add1 close) (+ line (count-newlines text))
                (cons (token 'string text line) acc))]
         
         ;; PUNCTUATION / OPERATORS
         [else
          (define two (and (< (add1 i) len) (substring src i (+ i 2))))
          (cond
            [(and two (member two two-char-symbols))
             (loop (+ i 2) line (cons (token 'sym two line) acc))]
            [(memv c one-char-symbols)
             (loop (add1 i) line (cons (token 'sym (string c) line) acc))]
            [else
             (fail (token 'bad (string c) line)
                   (format "unexpected character '~a'" c))])])])))

;; =====================================================================
;; PART 2: PARSER PLUMBING
;; =====================================================================
;; The parser keeps a cursor into the token list in a mutable variable.
(define tokens-left '())

;; peek: Look n tokens ahead WITHOUT consuming.
(define (peek [n 0])
  (let loop ([ts tokens-left] [k n])
    (cond [(null? (cdr ts)) (car ts)]
          [(zero? k)        (car ts)]
          [else             (loop (cdr ts) (sub1 k))])))

;; advance!: Consume and return the next token.
(define (advance!)
  (define tok (car tokens-left))
  (unless (eq? (token-type tok) 'eof)
    (set! tokens-left (cdr tokens-left)))
  tok)

;; fail: Abort the parse/lex with a line-numbered error.
(define (fail tok message)
  (raise (parse-error (token-line tok) message)))

;; word-is?: Check if a token is a 'word with a specific string value.
(define (word-is? tok str)
  (and (eq? (token-type tok) 'word) (string=? (token-value tok) str)))

;; expect: Consume the next token if it matches type and value, else fail.
(define (expect type str)
  (define tok (peek))
  (if (and (eq? (token-type tok) type) (equal? (token-value tok) str))
      (advance!)
      (fail tok (format "expected '~a' but found ~a" str (describe tok)))))

;; Convenience wrappers for expect
(define (expect-sym!  s) (expect 'sym s))
(define (expect-word! s) (expect 'word s))

(define (sym-is? tok str)
  (and (eq? (token-type tok) 'sym) (string=? (token-value tok) str)))

(define (describe tok)
  (case (token-type tok)
    [(eof)    "end of file"]
    [(string) (format "string `~a`" (token-value tok))]
    [else     (format "'~a'" (token-value tok))]))

(define (parse-while continue? parse-one)
  (let loop ([acc '()])
    (if (continue?)
        (loop (cons (parse-one) acc))
        (reverse acc))))

;; Left-associative binary-operator level.
(define (parse-left-assoc parse-operand operator?)
  (let loop ([left (parse-operand)])
    (if (operator? (peek))
        (let* ([op    (token-value (advance!))]
               [right (parse-operand)])
          (loop `(,(string->symbol op) ,left ,right)))
        left)))

;; =====================================================================
;; PART 3: THE CONTEXT RULES
;; =====================================================================
(define (decl-starts-here?)
  (word-is? (peek) "decl"))

(define (routine-starts-here?)
  (and (word-is? (peek) "routine")
       (eq? (token-type (peek 1)) 'word)
       (sym-is? (peek 2) "(")))

(define (choose-starts-here?)
  (and (word-is? (peek) "choose") (sym-is? (peek 1) "[")))

(define (loop-starts-here?)
  (and (word-is? (peek) "loop") (word-is? (peek 1) "until")))

(define (invoke-starts-here?)
  (and (word-is? (peek) "invoke")
       (eq? (token-type (peek 1)) 'word)
       (sym-is? (peek 2) "(")))

(define (yield-starts-here?)
  (and (word-is? (peek) "yield") (factor-starts? (peek 1))))

(define (factor-starts? tok)
  (case (token-type tok)
    [(int real string) #t]
    [(word) #t]
    [(sym)  (sym-is? tok "(")]
    [else   #f]))

(define (addop? tok)
  (or (and (eq? (token-type tok) 'sym) (member (token-value tok) '("+" "-" "~")) #t)
      (word-is? tok "or")))

(define (mulop? tok)
  (or (and (eq? (token-type tok) 'sym) (member (token-value tok) '("*" "/")) #t)
      (word-is? tok "and")))

(define (relop? tok)
  (and (eq? (token-type tok) 'sym)
       (member (token-value tok) '("==" "/=" "<" "<=" ">" ">="))
       #t))

;; =====================================================================
;; PART 4: THE PARSER
;; =====================================================================
(define (parse-program)
  (define first-tok (peek))
  (unless (word-is? first-tok "program")
    (fail first-tok "a program must begin with the keyword 'program'"))
  (advance!)
  (define name (parse-identifier))
  (expect-sym! "{")
  (define body (parse-block-body))
  (expect-sym! "}")
  (unless (eq? (token-type (peek)) 'eof)
    (fail (peek) "unexpected text after the end of the program"))
  `(program ,name ,body))

(define (parse-block-body)
  (define decls    (parse-while decl-starts-here?    parse-var-declaration))
  (define routines (parse-while routine-starts-here? parse-proc-declaration))
  (define stmts    (parse-statement-list))
  `(block ,decls ,routines ,stmts))

(define (parse-var-declaration)
  (advance!)                                   
  (define ids (parse-identifier-list))
  (expect-word! "as")
  (define type (parse-type))
  (expect-sym! ";")
  `(decl ,ids ,type))

(define (parse-identifier-list)
  (let loop ([acc (list (parse-identifier))])
    (if (sym-is? (peek) ",")
        (begin (advance!) (loop (cons (parse-identifier) acc)))
        (reverse acc))))

(define (parse-proc-declaration)
  (advance!)                                   
  (define name   (parse-identifier))
  (define params (parse-formal-params))
  (expect-word! "returns")                     
  (define type   (parse-type))
  (expect-sym! "{")
  (define body   (parse-block-body))
  (expect-sym! "}")
  `(routine ,name ,params ,type ,body))

(define (parse-formal-params)
  (expect-sym! "(")
  (if (sym-is? (peek) ")")
      (begin (advance!) '())
      (let loop ([acc (list (parse-param))])
        (cond [(sym-is? (peek) ",") (advance!) (loop (cons (parse-param) acc))]
              [else (expect-sym! ")") (reverse acc)]))))

(define (parse-param)
  (define name (parse-identifier))
  (expect-sym! ":")
  `(,name ,(parse-type)))

(define (parse-type)
  (define tok (peek))
  (define v (and (eq? (token-type tok) 'word) (token-value tok)))
  (cond
    [(member v '("int" "real" "bool" "string"))
     (advance!)
     (string->symbol v)]
    [else
     (fail tok
           (format "expected a type (int, real, bool, string) but found ~a"
                   (describe tok)))]))

(define (parse-identifier)
  (define tok (peek))
  (if (eq? (token-type tok) 'word)
      (begin (advance!) (string->symbol (token-value tok)))
      (fail tok (format "expected an identifier but found ~a" (describe tok)))))

(define (parse-statement-list)
  (let loop ([acc '()])
    (define stmt (parse-statement))
    (expect-sym! ";")
    (define acc* (cons stmt acc))
    (if (sym-is? (peek) "}")
        (reverse acc*)
        (loop acc*))))

(define (parse-braced-statements)
  (expect-sym! "{")
  (define stmts (parse-statement-list))
  (expect-sym! "}")
  stmts)

(define (parse-statement)
  (cond
    [(word-is? (peek) "decl")
     (fail (peek) "'decl' is a keyword at the start of a statement")]
    [(sym-is? (peek) ";") '(empty)]
    [(choose-starts-here?) (parse-conditional)]
    [(loop-starts-here?)   (parse-loop)]
    [(invoke-starts-here?) (parse-call-stmt)]
    [(yield-starts-here?)  (parse-return)]
    [else                  (parse-assignment)]))

(define (parse-assignment)
  (define value (parse-expression))
  (expect-sym! "=>")
  `(assign ,value ,(parse-identifier)))

(define (parse-conditional)
  (advance!)                                   
  (expect-sym! "[")
  (define condition (parse-expression))
  (expect-sym! "]")
  (expect-word! "match")        
  (define then-part (parse-braced-statements))
  ;; Lookahead to ensure "otherwise" is followed by "{" 
  ;; so it isn't mistakenly consumed as a keyword if used as a variable.
  (cond [(and (word-is? (peek) "otherwise") (sym-is? (peek 1) "{"))
         (advance!)
         `(choose ,condition ,then-part ,(parse-braced-statements))]
        [else `(choose ,condition ,then-part)]))

(define (parse-loop)
  (advance!)                                   
  (expect-word! "until")                       
  (expect-sym! "[")
  (define condition (parse-expression))
  (expect-sym! "]")
  (expect-word! "do")                          
  `(loop-until ,condition ,(parse-braced-statements)))

(define (parse-call-stmt)
  (advance!)                                   
  (define name (parse-identifier))
  (define args (parse-actual-params))
  (define call `(call ,name ,args))
  (cond [(sym-is? (peek) "=>")
         (advance!)
         `(assign ,call ,(parse-identifier))]
        [else call]))

(define (parse-actual-params)
  (expect-sym! "(")
  (if (sym-is? (peek) ")")
      (begin (advance!) '())
      (let loop ([acc (list (parse-expression))])
        (cond [(sym-is? (peek) ",") (advance!) (loop (cons (parse-expression) acc))]
              [else (expect-sym! ")") (reverse acc)]))))

(define (parse-return)
  (advance!)                                   
  `(yield ,(parse-expression)))

;; ---------------------------------------------------------------------
;; EXPRESSIONS
;; ---------------------------------------------------------------------
(define (parse-expression)
  (define left (parse-simple-expr))
  (if (relop? (peek))
      (let* ([op    (token-value (advance!))]
             [right (parse-simple-expr)])
        `(,(string->symbol op) ,left ,right))
      left))

(define (parse-simple-expr) (parse-left-assoc parse-term addop?))
(define (parse-term) (parse-left-assoc parse-factor mulop?))

(define (parse-factor)
  (define tok (peek))
  (case (token-type tok)
    [(int real string) (advance!) (token-value tok)]
    [(word)
     (let ([v (token-value tok)])
       (cond
         [(member v '("yes" "no" "maybe"))
          (advance!) `(bool ,(string->symbol v))]
         [(and (word-is? tok "not") (factor-starts? (peek 1)))
          (advance!) `(not ,(parse-factor))]
         [else (advance!) `(var ,(string->symbol v))]))]
    [(sym)
     (cond [(sym-is? tok "(")
            (advance!)
            (let ([inner (parse-expression)])
              (expect-sym! ")")
              inner)]
           [else (fail tok (format "unexpected ~a in expression" (describe tok)))])]
    [else (fail tok (format "unexpected ~a in expression" (describe tok)))]))

;; =====================================================================
;; PART 5: ENTRY POINTS
;; =====================================================================
(define (parse-source src)
  (with-handlers ([parse-error?
                   (λ (e) (format "Syntax error on line ~a: ~a"
                                  (parse-error-line e) (parse-error-message e)))])
    (set! tokens-left (tokenize src))
    (parse-program)))

(define (parse-file path) (parse-source (file->string path)))

(module+ main
  (for ([path (current-command-line-arguments)])
    (printf "=== ~a ===\n" path)
    (define result (parse-file path))
    (if (string? result)
        (displayln result)
        (pretty-write result))
    (newline)))

(module+ test
  (require rackunit)

  (test-case "Keyword Demotion and Variable Assignment"
    ;; Verifies 'decl' acts as a keyword first, then as a valid identifier.
    (check-equal?
     (parse-source "program Test { decl decl as int; 5 => decl; }")
     '(program Test (block ((decl (decl) int)) () ((assign 5 decl))))))

  (test-case "Left-Associative Arithmetic"
    ;; Ensures <simple_expr> operations fold to the left (10 - 3 - 2 = 5).
    (check-equal?
     (parse-source "program Math { decl x as int; 10 - 3 - 2 => x; }")
     '(program Math (block ((decl (x) int)) () ((assign (- (- 10 3) 2) x))))))

  (test-case "3-Value Logic and Boolean Operators"
    ;; Validates 'yes', 'no', 'maybe' literals and boolean factor parsing.
    (check-equal?
     (parse-source "program Logic { decl b as bool; (yes and not no) => b; }")
     '(program Logic (block ((decl (b) bool)) () ((assign (and (bool yes) (not (bool no))) b))))))

  (test-case "Conditional Statement and Keyword Match"
    ;; Ensures 'match' is only treated as a keyword immediately following the condition.
    (check-equal?
     (parse-source "program Cond { decl match as int; choose [1] match { 2 => match; }; }")
     '(program Cond (block ((decl (match) int)) () ((choose 1 ((assign 2 match))))))))

  (test-case "Error Handling and Line Number Tracking"
    ;; Verifies that missing semicolons trigger the correct line-numbered error output.
    (check-equal?
     (parse-source "program Error {\n  decl x as int\n  5 => x;\n}")
     "Syntax error on line 3: expected ';' but found '5'"))

  (test-case "Statement-leading decl error"
    ;; Verifies that 'decl' acts as a reserved keyword when placed at the beginning of a statement, appropriately triggering a syntax error.
    (check-equal?
     (parse-source "program Test { decl x as int; 5 => x; decl => x; }")
     "Syntax error on line 1: 'decl' is a keyword at the start of a statement"))

  (test-case "Legal assignment to decl identifier"
    ;; Ensures that 'decl' correctly demotes to a valid variable identifier when acting as an assignment target rather than starting a statement.
    (check-equal?
     (parse-source "program Test { decl decl as int; 5 => decl; }")
     '(program Test (block ((decl (decl) int)) () ((assign 5 decl))))))

  (test-case "Yield with 'and' identifier"
    ;; Confirms that the lookahead correctly demotes the binary operator 'and' to a variable identifier when evaluated as a single expression factor.
    (check-equal?
     (parse-source "program Test { decl and as int; yield and; }")
     '(program Test (block ((decl (and) int)) () ((yield (var and)))))))

  (test-case "Yield with 'or' identifier"
    ;; Confirms that the lookahead correctly demotes the binary operator 'or' to a variable identifier when evaluated as a single expression factor.
    (check-equal?
     (parse-source "program Test { decl or as int; yield or; }")
     '(program Test (block ((decl (or) int)) () ((yield (var or)))))))

  (test-case "Unary not applied to 'and' identifier"
    ;; Validates that the unary 'not' operator can be applied to the demoted keyword 'and' functioning as a variable identifier.
    (check-equal?
     (parse-source "program Test { decl and, x as bool; not and => x; }")
     '(program Test (block ((decl (and x) bool)) () ((assign (not (var and)) x))))))
)