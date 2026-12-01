;;;; literal.lisp -- Nat and String literals (doc/design/literals.md).
;;;;
;;;; Principle (SPECIFICATION.md §4.8, §6.1): a literal is an ABBREVIATION.
;;;;   natLit n  abbreviates  Nat.succ (… (Nat.succ Nat.zero))      (n times)
;;;;   strLit s  abbreviates  String.ofList [Char.ofNat (natLit c₁), …]
;;;;                          (one element for each Unicode code point cᵢ of s)
;;;; T-NATLIT and T-STRLIT give a literal the type of its expansion.  They
;;;; first check the shape of the constants that the expansion uses
;;;; (NAT-SHAPE, STR-SHAPE).  C-NATLIT and C-STRLIT replace a literal by its
;;;; expansion, one step at a time.  Thus every derivation that uses a literal
;;;; becomes a derivation without literals when each literal is replaced by
;;;; its expansion.  These rules add no assumption and no extension ID.
;;;;
;;;; Accelerated operations (R-NATOP) are different.  `Nat.add 2 3 ~> 5`
;;;; computes with Lisp integers.  This is valid only if the environment's
;;;; `Nat.add` computes addition.  The kernel never trusts the name:
;;;;   * NATOP-VALID checks the defining equations of the operation when it is
;;;;     declared, by the core rules, with every acceleration disabled.  Then an
;;;;     induction on the literal shows that the computed result is
;;;;     definitionally equal to the result of the core rules (SPECIFICATION.md
;;;;     §5.3).  A validated operation adds no assumption.
;;;;   * In the mode `assume`, an operation that is not validated also
;;;;     accelerates.  Each use records the extension ID "ext:Nat.<op>" in
;;;;     *EXTENSIONS-USED*.  The constant that is checked inherits it, and the
;;;;     verdict reports it (as an axiom is reported).
;;;;   * In the mode `validated` (the default), an operation that is not
;;;;     validated unfolds by delta, as any definition.
;;;;   * In the mode `off`, no operation accelerates.
;;;;
;;;; Every function here returns NIL ("no rule applies") when a shape check
;;;; fails.  NIL from a reduction leaves the term stuck; NIL from conversion
;;;; is "no derivation found".  Neither can cause an ACCEPTED verdict.

(in-package #:lean4lisp.kernel)

;;; ------------------------------------------------------------------
;;; Names of the constants that the literal rules use

(defparameter +nat+ (name-from-string "Nat"))
(defparameter +nat-zero+ (name-from-string "Nat.zero"))
(defparameter +nat-succ+ (name-from-string "Nat.succ"))
(defparameter +nat-pred+ (name-from-string "Nat.pred"))
(defparameter +bool+ (name-from-string "Bool"))
(defparameter +bool-false+ (name-from-string "Bool.false"))
(defparameter +bool-true+ (name-from-string "Bool.true"))
(defparameter +char+ (name-from-string "Char"))
(defparameter +char-of-nat+ (name-from-string "Char.ofNat"))
(defparameter +list+ (name-from-string "List"))
(defparameter +list-nil+ (name-from-string "List.nil"))
(defparameter +list-cons+ (name-from-string "List.cons"))
(defparameter +string+ (name-from-string "String"))
(defparameter +string-of-list+ (name-from-string "String.ofList"))

(defvar *nat-extension* :validated
  "The trust mode of the accelerated Nat operations: :VALIDATED (default),
:ASSUME or :OFF (doc/design/literals.md §4).  It never changes during a run.")

(defvar *extensions-used* '()
  "The extension IDs (strings) that the current declaration check used.
CHECK-DECLARATION, CHECK-INDUCTIVE and CHECK-QUOT bind it.")

(defun record-extension (id)
  (pushnew id *extensions-used* :test #'string=))

;;; ------------------------------------------------------------------
;;; Shape checks (NAT-SHAPE, BOOL-SHAPE, STR-SHAPE)
;;;
;;; The checks read only checked constants of *ENV*.  The environment is
;;; monotone (ENV-2) and a name is declared once (D-FRESH), so a shape that
;;; holds once holds for the rest of the run.  The checks are cheap and are
;;; repeated at each use; there is no cache.

(defrule-doc nat-shape :kind :declaration
  :judgment "Nat is a checked inductive type, alone in its block, Nat : Sort 1, no universe parameters, no parameters, no indices, constructors exactly Nat.zero : Nat and Nat.succ : Nat → Nat, in this order"
  :spec "SPEC §4.8 NAT-SHAPE")
(defrule-doc bool-shape :kind :declaration
  :judgment "Bool is a checked inductive type, alone in its block, Bool : Sort 1, no universe parameters, no parameters, no indices, constructors exactly Bool.false : Bool and Bool.true : Bool, in this order"
  :spec "SPEC §4.8 BOOL-SHAPE")
(defrule-doc str-shape :kind :declaration
  :judgment "NAT-SHAPE,  Char : Sort 1,  Char.ofNat : Nat → Char,  List.nil.{u} : Π (α : Sort (u+1)), List.{u} α,  List.cons.{u} : Π (α : Sort (u+1)), α → List.{u} α → List.{u} α,  String.ofList : List.{0} Char → String"
  :spec "SPEC §4.8 STR-SHAPE")

(defun %type-1 () (mk-sort (level-of-nat 1)))
(defun %arrow (dom cod) (mk-pi (anonymous-name) dom cod))
(defun %nat-type () (mk-const +nat+ '()))

(defun %info-with-type (name kind type)
  "The CONSTANT-INFO of NAME if it has kind KIND (or any kind if KIND is NIL),
no universe parameters, and a type that is syntactically TYPE."
  (let ((info (env-lookup *env* name)))
    (and info
         (or (null kind) (eq (constant-kind info) kind))
         (null (constant-level-params info))
         (expr-equal (constant-type info) type)
         info)))

(defun %enumeration-shape-p (name ctor-names ctor-types)
  "NAME is a checked inductive type of type Sort 1, alone in its block, with
no universe parameters, parameters or indices, and with exactly the
constructors CTOR-NAMES, in this order, of the types CTOR-TYPES."
  (let* ((info (%info-with-type name :inductive (%type-1)))
         (iv (and info (constant-extra info))))
    (and (inductive-val-p iv)
         (zerop (inductive-val-num-params iv))
         (zerop (inductive-val-num-indices iv))
         (= (length (inductive-val-all iv)) 1)
         (eq (first (inductive-val-all iv)) name)
         (= (length (inductive-val-ctors iv)) (length ctor-names))
         (every #'eq (inductive-val-ctors iv) ctor-names)
         (every (lambda (cn ct) (%info-with-type cn :constructor ct)) ctor-names ctor-types)
         t)))

(defun nat-shape-p ()
  "NAT-SHAPE (SPECIFICATION.md §4.8)."
  (with-rule (nat-shape)
    (%enumeration-shape-p +nat+ (list +nat-zero+ +nat-succ+)
                          (list (%nat-type) (%arrow (%nat-type) (%nat-type))))))

(defun bool-shape-p ()
  "BOOL-SHAPE (SPECIFICATION.md §4.8)."
  (with-rule (bool-shape)
    (let ((b (mk-const +bool+ '())))
      (%enumeration-shape-p +bool+ (list +bool-false+ +bool-true+) (list b b)))))

(defun %list-ctor-shape-p (name type-fn)
  "NAME has exactly one universe parameter u and the type (TYPE-FN u)."
  (let ((info (env-lookup *env* name)))
    (and info
         (= (length (constant-level-params info)) 1)
         (expr-equal (constant-type info)
                     (funcall type-fn (mk-param (first (constant-level-params info))))))))

(defun str-shape-p ()
  "STR-SHAPE (SPECIFICATION.md §4.8).  When it holds, the expansion of every
string literal has the type String by T-CONST and T-APP."
  (with-rule (str-shape)
    (flet ((list-of (u a) (mk-app (mk-const +list+ (list u)) a)))
      (let ((char (mk-const +char+ '())))
        (and (nat-shape-p)
             (%info-with-type +char+ nil (%type-1))
             (%info-with-type +char-of-nat+ nil (%arrow (%nat-type) char))
             (%info-with-type +string-of-list+ nil
                              (%arrow (list-of (level-zero) char) (mk-const +string+ '())))
             ;; List.nil.{u} : Π (α : Sort (u+1)), List.{u} α
             (%list-ctor-shape-p +list-nil+
                                 (lambda (u)
                                   (mk-pi (anonymous-name) (mk-sort (mk-succ u))
                                          (list-of u (mk-bvar 0)))))
             ;; List.cons.{u} : Π (α : Sort (u+1)), α → List.{u} α → List.{u} α
             (%list-ctor-shape-p +list-cons+
                                 (lambda (u)
                                   (mk-pi (anonymous-name) (mk-sort (mk-succ u))
                                          (mk-pi (anonymous-name) (mk-bvar 0)
                                                 (mk-pi (anonymous-name) (list-of u (mk-bvar 1))
                                                        (list-of u (mk-bvar 2)))))))
             t)))))

;;; ------------------------------------------------------------------
;;; Expansion (C-NATLIT, C-STRLIT)

(defrule-doc nat-lit-expand :kind :conversion
  :judgment "natLit 0 ≡ Nat.zero;   natLit (n+1) ≡ Nat.succ (natLit n)   (NAT-SHAPE)"
  :spec "SPEC §6.1 C-NATLIT")
(defrule-doc nat-succ-fold :kind :reduction
  :judgment "Nat.succ a  ~>  natLit (n+1)   if whnf(a) = natLit n or whnf(a) = Nat.zero (n = 0)   (NAT-SHAPE; the inverse of C-NATLIT)"
  :spec "SPEC §6.1 C-NATLIT")
(defrule-doc str-lit-expand :kind :conversion
  :judgment "strLit s ≡ String.ofList (List.cons.{0} Char (Char.ofNat (natLit c₁)) (… (List.nil.{0} Char)))   c₁ … cₖ the code points of s   (STR-SHAPE)"
  :spec "SPEC §6.1 C-STRLIT")

(defun nat-lit-expand (e)
  "C-NATLIT, one step.  E is a Nat literal.  Return Nat.zero or
Nat.succ (natLit (n-1)), or NIL if NAT-SHAPE does not hold."
  (with-rule (nat-lit-expand)
    (when (nat-shape-p)
      (let ((n (nat-lit-value e)))
        (if (zerop n)
            (mk-const +nat-zero+ '())
            (mk-app (mk-const +nat-succ+ '()) (mk-nat-lit (1- n))))))))

(defun str-lit-expand (e)
  "C-STRLIT.  E is a string literal.  Return its expansion, or NIL if
STR-SHAPE does not hold.  The list has one element for each character of
the Lisp string, which is one Unicode code point (SBCL strings hold code
points; the JSON reader rejects lone surrogates)."
  (with-rule (str-lit-expand)
    (when (str-shape-p)
      (let* ((s (str-lit-value e))
             (char (mk-const +char+ '()))
             (l0 (list (level-zero)))
             (cons (mk-app (mk-const +list-cons+ l0) char))
             (of-nat (mk-const +char-of-nat+ '()))
             (acc (mk-app (mk-const +list-nil+ l0) char)))
        (loop for i from (1- (length s)) downto 0
              do (setf acc (mk-app* cons (mk-app of-nat (mk-nat-lit (char-code (char s i)))) acc)))
        (mk-app (mk-const +string-of-list+ '()) acc)))))

(defun whnf-nat-value (e)
  "If whnf(E) is a Nat literal or Nat.zero, return its value, else NIL."
  (let ((w (whnf e)))
    (cond ((nat-lit-p w) (nat-lit-value w))
          ((and (const-p w) (eq (const-name w) +nat-zero+)) 0)
          (t nil))))

(defun %nat-lit-vs-p (lit other)
  "C-NATLIT in conversion.  LIT is a Nat literal, OTHER is in whnf and is not
a literal.  natLit 0 ≡ Nat.zero, and natLit (n+1) ≡ Nat.succ x when
natLit n ≡ x.  The comparison does not build Nat.succ (natLit n) and call
DEFEQ-P on it: NAT-REDUCE would fold it back into natLit (n+1) and loop.
Any other OTHER gives NIL: a whnf of type Nat that is not a constructor
application cannot be a numeral (Nat is not a structure, not a
proposition)."
  (with-rule (nat-lit-expand)
    (when (nat-shape-p)
      (let ((n (nat-lit-value lit))
            (h (get-app-fn other))
            (args (get-app-args other)))
        (and (const-p h)
             (null (const-levels h))
             (if (zerop n)
                 (and (eq (const-name h) +nat-zero+) (null args))
                 (and (eq (const-name h) +nat-succ+) (= (length args) 1)
                      (defeq-p (mk-nat-lit (1- n)) (first args)))))))))

(defun literal-defeq-p (a b)
  "Conversion when A or B is a literal (both in whnf).  C-NATLIT and C-STRLIT.
Two different literals of the same kind give NIL (no derivation; EXPR-EQUAL
found the equal case before).  A string literal is replaced by its expansion,
and the comparison starts again; no rule folds an expansion back into a
string literal, so this cannot loop."
  (cond ((and (nat-lit-p a) (nat-lit-p b)) (= (nat-lit-value a) (nat-lit-value b)))
        ((and (str-lit-p a) (str-lit-p b)) (string= (str-lit-value a) (str-lit-value b)))
        ((nat-lit-p a) (%nat-lit-vs-p a b))
        ((nat-lit-p b) (%nat-lit-vs-p b a))
        ((str-lit-p a) (let ((x (str-lit-expand a))) (and x (defeq-p x b))))
        ((str-lit-p b) (let ((x (str-lit-expand b))) (and x (defeq-p a x))))
        (t (invariant "literal-defeq-p: no literal"))))

(defun expr-literal-constants (e)
  "The constants that the literals of E abbreviate (C-NATLIT, C-STRLIT).
Axiom and extension tracking and the dependency check (V-4) use them as if
they occurred in E, because the expansion contains them."
  (destructuring-bind (consts nat str) (%constant-scan e)
    (declare (ignore consts))
    (append (and (or nat str) (list +nat+ +nat-zero+ +nat-succ+))
            (and str (list +char+ +char-of-nat+ +list-nil+ +list-cons+ +string-of-list+)))))

(defun expr-dependencies (e)
  "EXPR-CONSTANTS of E plus EXPR-LITERAL-CONSTANTS of E."
  (let ((acc (expr-constants e)))
    (dolist (c (expr-literal-constants e) acc)
      (pushnew c acc :test #'eq))))

;;; ------------------------------------------------------------------
;;; Accelerated operations (R-NATOP)

(defstruct (natop (:constructor %make-natop (name fn result guard validation)) (:copier nil))
  (name nil :type name :read-only t)
  (fn nil :type function :read-only t)    ; (a b) -> integer or boolean
  (result nil :type (member :nat :bool) :read-only t)
  ;; The size guard: :LINEAR (result no larger than the operands plus one
  ;; bit), :MUL, :POW, :SHIFT-LEFT or :SHIFT-RIGHT.
  (guard nil :type keyword :read-only t)
  ;; NIL: no validation (the operation stays assumed).  Else a keyword that
  ;; selects the defining equations in NATOP-EQUATIONS.
  (validation nil :read-only t))

(defconstant +nat-max-bits+ (expt 2 22)
  "Size guard of R-NATOP: the largest bit length of an operand or of an
estimated result.  Lisp bignum multiplication is quadratic; at 2^22 bits one
multiplication takes a few seconds.")

;;; The list is the v4.36.0 list: Nat.succ (C-NATLIT) and exactly these 14
;;; binary operations.  Nat.log2, Nat.pred and others are NOT accelerated by
;;; the reference kernel (doc/research/literals-v4.36.md; arena
;;; bugs/nat-log2-not-native-bad).  Lean's conventions: sub truncates at 0,
;;; div x 0 = 0, mod x 0 = x.
(defparameter *natops*
  (flet ((op (s fn result guard &optional validation)
           (%make-natop (name-from-string (concatenate 'string "Nat." s)) fn result guard validation)))
    (list (op "add" #'+ :nat :linear :add)
          (op "sub" (lambda (a b) (max 0 (- a b))) :nat :linear :sub)
          (op "mul" #'* :nat :mul :mul)
          (op "div" (lambda (a b) (if (zerop b) 0 (floor a b))) :nat :linear)
          (op "mod" (lambda (a b) (if (zerop b) a (mod a b))) :nat :linear)
          (op "gcd" #'gcd :nat :linear)
          (op "beq" #'= :bool :linear :beq)
          (op "ble" #'<= :bool :linear :ble)
          (op "land" #'logand :nat :linear)
          (op "lor" #'logior :nat :linear)
          (op "xor" #'logxor :nat :linear)
          (op "shiftLeft" (lambda (a b) (if (zerop a) 0 (ash a b))) :nat :shift-left :shift-left)
          (op "shiftRight" (lambda (a b) (if (>= b (integer-length a)) 0 (ash a (- b))))
              :nat :shift-right)
          (op "pow" #'expt :nat :pow :pow))))

(defun find-natop (name) (find name *natops* :key #'natop-name :test #'eq))

(defun natop-id (op)
  "The extension ID of an operation, for example \"ext:Nat.div\"."
  (concatenate 'string "ext:" (name-to-string (natop-name op))))

(defun %natop-type (op)
  (%arrow (%nat-type) (%arrow (%nat-type) (if (eq (natop-result op) :bool)
                                               (mk-const +bool+ '())
                                               (%nat-type)))))

(defun natop-guard-p (op a b)
  "The size guard of R-NATOP: T when neither the operands nor the result can
exceed +NAT-MAX-BITS+ bits.  It reads only bit lengths, never computes."
  (let ((la (integer-length a)) (lb (integer-length b)) (m +nat-max-bits+))
    (ecase (natop-guard op)
      (:linear (and (<= la m) (<= lb m)))
      (:mul (<= (+ la lb) m))
      ;; 0^b, 1^b and a^0 are small; else a^b has at most la * b bits.
      (:pow (or (<= a 1) (zerop b) (<= (* la b) m)))
      ;; b is a shift count and can be huge: 0 << b = 0; else la + b bits.
      (:shift-left (or (zerop a) (<= (+ la b) m)))
      ;; A count b >= la gives 0 without a Lisp shift.
      (:shift-right (<= la m)))))

(defrule-doc natop-reduce :kind :reduction
  :judgment "Nat.op a b  ~>  natLit (op(m, n))  (or Bool.true / Bool.false)   if whnf(a), whnf(b) are literals m, n,  Nat.op one of the 14 operations,  type(Nat.op) = Nat → Nat → Nat (or → Bool),  NAT-SHAPE (and BOOL-SHAPE),  the size guard holds,  and Nat.op is validated (NATOP-VALID) or the mode is `assume` (then ext:Nat.op is recorded)"
  :spec "SPEC §5.3 R-NATOP")

(defun natop-validated-p (info)
  "INFO is a definition that passed NATOP-VALID when it was declared."
  (eq (constant-extra info) :natop-validated))

(defun %natop-apply (op head args)
  "R-NATOP on HEAD applied to the two ARGS.  Return the reduct or NIL."
  (let* ((info (env-lookup *env* (natop-name op)))
         (validated (and info (natop-validated-p info))))
    (when (and info
               (null (const-levels head))
               (or validated (eq *nat-extension* :assume))
               ;; The reduct must have the type of the redex.
               (%info-with-type (natop-name op) :definition (%natop-type op))
               (nat-shape-p)
               (or (eq (natop-result op) :nat) (bool-shape-p)))
      (let ((a (whnf-nat-value (first args))))
        (when a
          (let ((b (whnf-nat-value (second args))))
            (when b
              (with-rule (natop-reduce)
                (unless (natop-guard-p op a b)
                  (unsupported "~A on literals of ~D and ~D bits exceeds the size guard (~D bits)"
                               (name-to-string (natop-name op)) (integer-length a)
                               (integer-length b) +nat-max-bits+))
                (tick)
                (unless validated (record-extension (natop-id op)))
                (let ((r (funcall (natop-fn op) a b)))
                  (ecase (natop-result op)
                    (:nat (mk-nat-lit r))
                    (:bool (mk-const (if r +bool-true+ +bool-false+) '()))))))))))))

(defun nat-reduce (e)
  "E is in whnf-core.  Apply the succ folding of C-NATLIT or R-NATOP at the
head.  Return the reduct, or NIL.
[PERF] A term with a free variable is never folded, as in the reference
kernel (reduce_nat): the body of a let is checked with the variable as a
local whose value unfolds only when delta needs it, so an expensive bound
value is not evaluated to a literal first (arena perf/let-fold, ADR-022).
Strategy only: without the fold, delta and iota reach the same terms."
  (when (and (app-p e) (not (expr-has-fvar e)))
    (let ((h (get-app-fn e)))
      (when (const-p h)
        (let ((name (const-name h)))
          (cond
            ((eq name +nat-succ+)
             (let ((args (get-app-args e)))
               (when (and (= (length args) 1) (null (const-levels h)) (nat-shape-p))
                 (let ((n (whnf-nat-value (first args))))
                   (when n
                     (with-rule (nat-succ-fold)
                       (tick)
                       (mk-nat-lit (1+ n))))))))
            ((eq *nat-extension* :off) nil)
            (t (let ((op (find-natop name)))
                 (when op
                   (let ((args (get-app-args e)))
                     (when (= (length args) 2)
                       (%natop-apply op h args))))))))))))

;;; ------------------------------------------------------------------
;;; Validation (NATOP-VALID)

(defrule-doc natop-valid :kind :declaration
  :judgment "x, y : Nat fresh;  every defining equation of Nat.op holds by the core rules with every acceleration off;  the operations that the equations use are validated   ⟹   Nat.op is validated"
  :spec "SPEC §7.3 NATOP-VALID")

(defun natop-equations (op x y)
  "The defining equations of OP (pairs of terms), over the fresh variables X
and Y of type Nat, and the list of operation names that must be validated
before them.  Return two values: the equations and the names."
  (let* ((zero (mk-const +nat-zero+ '()))
         (bool-true (mk-const +bool-true+ '()))
         (bool-false (mk-const +bool-false+ '()))
         (self (mk-const (natop-name op) '())))
    (labels ((succ (a) (mk-app (mk-const +nat-succ+ '()) a))
             (f (a b) (mk-app* self a b))
             (opn (s) (name-from-string s))
             (call (s a b) (mk-app* (mk-const (opn s) '()) a b)))
      (ecase (natop-validation op)
        (:add (values (list (list (f x zero) x)
                            (list (f x (succ y)) (succ (f x y))))
                      '()))
        (:sub (let ((pred (lambda (a) (mk-app (mk-const +nat-pred+ '()) a))))
                (values (list (list (funcall pred zero) zero)
                              (list (funcall pred (succ x)) x)
                              (list (f x zero) x)
                              (list (f x (succ y)) (funcall pred (f x y))))
                        '())))
        (:mul (values (list (list (f x zero) zero)
                            (list (f x (succ y)) (call "Nat.add" (f x y) x)))
                      (list (opn "Nat.add"))))
        (:pow (values (list (list (f x zero) (succ zero))
                            (list (f x (succ y)) (call "Nat.mul" (f x y) x)))
                      (list (opn "Nat.mul"))))
        (:shift-left (values (list (list (f x zero) x)
                                   (list (f x (succ y)) (f (call "Nat.mul" (succ (succ zero)) x) y)))
                             (list (opn "Nat.mul"))))
        (:beq (values (list (list (f zero zero) bool-true)
                            (list (f zero (succ y)) bool-false)
                            (list (f (succ x) zero) bool-false)
                            (list (f (succ x) (succ y)) (f x y)))
                      '()))
        (:ble (values (list (list (f zero zero) bool-true)
                            (list (f zero (succ y)) bool-true)
                            (list (f (succ x) zero) bool-false)
                            (list (f (succ x) (succ y)) (f x y)))
                      '()))))))

(defun natop-validate (env info &key (fuel +default-fuel+))
  "NATOP-VALID.  INFO is the checked CONSTANT-INFO of a new definition (not
yet in ENV).  Return T when INFO is one of the validatable operations and its
defining equations hold.  The check stages INFO in an extension of ENV and
uses a new checking context: a new conversion cache, and *NAT-EXTENSION* is
:OFF, so no acceleration (validated or assumed) takes part.  A NIL result
leaves the definition accepted, only not validated."
  (let ((op (find-natop (constant-name info))))
    (when (and op (natop-validation op) (eq (constant-kind info) :definition))
      (let ((ext (%make-extension env)))
        (%env-add ext info)
        (with-checking-context (ext '() :fuel fuel)
          (let ((*nat-extension* :off))
            (with-rule (natop-valid)
              (when (and (nat-shape-p)
                         (%info-with-type (natop-name op) :definition (%natop-type op))
                         (or (eq (natop-result op) :nat) (bool-shape-p))
                         (or (not (eq (natop-validation op) :sub))
                             (%info-with-type +nat-pred+ :definition (%arrow (%nat-type) (%nat-type)))))
                (let ((x (fresh-local (name-from-string "x") (%nat-type)))
                      (y (fresh-local (name-from-string "y") (%nat-type))))
                  (multiple-value-bind (equations needs) (natop-equations op x y)
                    (and (every (lambda (n)
                                  (let ((i (env-lookup ext n)))
                                    (and i (natop-validated-p i))))
                                needs)
                         (every (lambda (eqn) (defeq-p (first eqn) (second eqn))) equations)
                         t)))))))))))
