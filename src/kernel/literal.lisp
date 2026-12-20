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
(defparameter +string-of-byte-array+ (name-from-string "String.ofByteArray"))
(defparameter +array+ (name-from-string "Array"))
(defparameter +array-mk+ (name-from-string "Array.mk"))
(defparameter +uint8+ (name-from-string "UInt8"))
(defparameter +uint8-of-nat+ (name-from-string "UInt8.ofNat"))
(defparameter +bitvec+ (name-from-string "BitVec"))
(defparameter +fin+ (name-from-string "Fin"))
(defparameter +byte-array+ (name-from-string "ByteArray"))
(defparameter +byte-array-mk+ (name-from-string "ByteArray.mk"))
(defparameter +byte-array-size+ (name-from-string "ByteArray.size"))
(defparameter +byte-array-get-as-nat+ (name-from-string "ByteArray.getAsNat!"))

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

(defun %array-of (u a) (mk-app (mk-const +array+ (list u)) a))

(defun byte-array-base-shape-p ()
  "BYTEARRAY-BASE-SHAPE (format 3.2.0): NAT-SHAPE, UInt8 : Sort 1, List.nil /
List.cons / Array.mk (constructor), and structure-like ByteArray with
ByteArray.mk : Array.{0} UInt8 → ByteArray.  Does not yet require UInt8.ofNat."
  (flet ((list-of (u a) (mk-app (mk-const +list+ (list u)) a)))
    (let ((u8 (mk-const +uint8+ '()))
          (arr-mk-info (env-lookup *env* +array-mk+)))
      (and (nat-shape-p)
           (%info-with-type +uint8+ nil (%type-1))
           (%list-ctor-shape-p +list-nil+
                               (lambda (u)
                                 (mk-pi (anonymous-name) (mk-sort (mk-succ u))
                                        (list-of u (mk-bvar 0)))))
           (%list-ctor-shape-p +list-cons+
                               (lambda (u)
                                 (mk-pi (anonymous-name) (mk-sort (mk-succ u))
                                        (mk-pi (anonymous-name) (mk-bvar 0)
                                               (mk-pi (anonymous-name) (list-of u (mk-bvar 1))
                                                      (list-of u (mk-bvar 2)))))))
           (%list-ctor-shape-p +array-mk+
                               (lambda (u)
                                 (mk-pi (anonymous-name) (mk-sort (mk-succ u))
                                        (mk-pi (anonymous-name) (list-of u (mk-bvar 0))
                                               (%array-of u (mk-bvar 1))))))
           arr-mk-info
           (eq (constant-kind arr-mk-info) :constructor)
           (%enumeration-shape-p +byte-array+ (list +byte-array-mk+)
                                 (list (%arrow (%array-of (level-zero) u8)
                                               (mk-const +byte-array+ '()))))
           (and (structure-like-val *env* +byte-array+) t)))))

(defun byte-array-shape-p ()
  "BYTEARRAY-SHAPE (format 3.2.0): BYTEARRAY-BASE-SHAPE and UInt8.ofNat : Nat → UInt8."
  (and (byte-array-base-shape-p)
       (%info-with-type +uint8-of-nat+ nil (%arrow (%nat-type) (mk-const +uint8+ '())))
       t))

(defun str-v32-p (env)
  "True when String is declared in ENV as a format 3.2.0 inductive with IND-FLAGS."
  (let ((info (and env (env-lookup env +string+))))
    (and info
         (inductive-val-p (constant-extra info))
         (not (null (inductive-val-flags (constant-extra info)))))))

(defun str-shape-32-p ()
  "STR-SHAPE-32 (format 3.2.0, Lean PR #16917): BYTEARRAY-SHAPE and String :
Sort 1 is a format 3.2.0 structure-like inductive with constructor
String.ofByteArray : Π (b : ByteArray) (_ : p), String."
  (and (byte-array-shape-p)
       (%info-with-type +string+ nil (%type-1))
       (multiple-value-bind (iv cinfo) (structure-like-val *env* +string+)
         (and iv
              (inductive-val-flags iv)
              (zerop (inductive-val-num-params iv))
              (zerop (inductive-val-num-indices iv))
              (= (length (inductive-val-all iv)) 1)
              (eq (first (inductive-val-all iv)) +string+)
              (= (length (inductive-val-ctors iv)) 1)
              (eq (first (inductive-val-ctors iv)) +string-of-byte-array+)
              (null (constant-level-params cinfo))
              (= (constructor-val-num-fields (constant-extra cinfo)) 2)
              (let ((ct (constant-type cinfo)))
                (and (pi-p ct)
                     (expr-equal (binder-type ct) (mk-const +byte-array+ '()))
                     (pi-p (binder-body ct))
                     (expr-equal (binder-body (binder-body ct)) (mk-const +string+ '()))))))
       t))

(defun str-any-shape-p ()
  "STR-SHAPE-32 when String is a format 3.2.0 inductive, else STR-SHAPE."
  (if (str-v32-p *env*) (str-shape-32-p) (str-shape-p)))

(defun utf8-bytes-of-string (s)
  "Encode the Unicode string S as a fresh (simple-array (unsigned-byte 8) (*))
of UTF-8 octets."
  (let ((out (make-array (length s) :element-type '(unsigned-byte 8)
                                    :adjustable t :fill-pointer 0)))
    (dotimes (i (length s))
      (let ((c (char-code (char s i))))
        (cond
          ((< c #x80)
           (vector-push-extend c out))
          ((< c #x800)
           (vector-push-extend (logior #xC0 (ash c -6)) out)
           (vector-push-extend (logior #x80 (logand c #x3F)) out))
          ((< c #x10000)
           (vector-push-extend (logior #xE0 (ash c -12)) out)
           (vector-push-extend (logior #x80 (logand (ash c -6) #x3F)) out)
           (vector-push-extend (logior #x80 (logand c #x3F)) out))
          (t
           (vector-push-extend (logior #xF0 (ash c -18)) out)
           (vector-push-extend (logior #x80 (logand (ash c -12) #x3F)) out)
           (vector-push-extend (logior #x80 (logand (ash c -6) #x3F)) out)
           (vector-push-extend (logior #x80 (logand c #x3F)) out)))))
    (let ((res (make-array (length out) :element-type '(unsigned-byte 8))))
      (replace res out)
      res)))

(defun byte-array-data-expand (bs)
  "Expand the bytes BS to Array.mk.{0} UInt8 [UInt8.ofNat b0, ...]."
  (let* ((u8 (mk-const +uint8+ '()))
         (l0 (list (level-zero)))
         (cons (mk-app (mk-const +list-cons+ l0) u8))
         (of-nat (mk-const +uint8-of-nat+ '()))
         (acc (mk-app (mk-const +list-nil+ l0) u8)))
    (loop for i from (1- (length bs)) downto 0
          do (setf acc (mk-app* cons (mk-app of-nat (mk-nat-lit (aref bs i))) acc)))
    (mk-app* (mk-const +array-mk+ l0) u8 acc)))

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
            ;; One unit of fuel per 64-bit word of the new literal (R-RES-3).
            (progn (tick-units (bits-words (integer-length n)))
                   (mk-app (mk-const +nat-succ+ '()) (mk-nat-lit (1- n)))))))))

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
                      ;; One unit of fuel per 64-bit word of the new literal (R-RES-3).
                      (progn (tick-units (bits-words (integer-length n)))
                             (defeq-p (mk-nat-lit (1- n)) (first args))))))))))

(defun %octets-equal-p (a b)
  (and (= (length a) (length b))
       (loop for i below (length a) always (= (aref a i) (aref b i)))))

(defun literal-defeq-p (a b)
  "Conversion when A or B is a literal (both in whnf).  C-NATLIT, C-STRLIT,
and format 3.2.0 ByteArrayLit / String literals.  For format 3.2.0 String or
ByteArray literals against a non-literal, return NIL so structural-p falls
through to structure eta."
  (cond ((and (nat-lit-p a) (nat-lit-p b)) (= (nat-lit-value a) (nat-lit-value b)))
        ((and (str-lit-p a) (str-lit-p b)) (string= (str-lit-value a) (str-lit-value b)))
        ((and (byte-array-lit-p a) (byte-array-lit-p b))
         (%octets-equal-p (byte-array-lit-value a) (byte-array-lit-value b)))
        ((or (byte-array-lit-p a) (byte-array-lit-p b)) nil)
        ((nat-lit-p a) (%nat-lit-vs-p a b))
        ((nat-lit-p b) (%nat-lit-vs-p b a))
        ((and (str-lit-p a) (not (str-v32-p *env*)))
         (let ((x (str-lit-expand a))) (and x (defeq-p x b))))
        ((and (str-lit-p b) (not (str-v32-p *env*)))
         (let ((x (str-lit-expand b))) (and x (defeq-p a x))))
        ((or (str-lit-p a) (str-lit-p b)) nil)
        (t (invariant "literal-defeq-p: no literal"))))

(defun expr-literal-constants-in (env e)
  "The constants that the literals of E abbreviate in ENV (C-NATLIT, C-STRLIT,
format 3.2.0 ByteArrayLit / StrLit)."
  (destructuring-bind (consts nat str ba) (%constant-scan e)
    (declare (ignore consts))
    (let ((str32 (and str (str-v32-p env))))
      (append (and (or nat str ba) (list +nat+ +nat-zero+ +nat-succ+))
              (and (and str (not str32))
                   (list +char+ +char-of-nat+ +list-nil+ +list-cons+ +string-of-list+))
              (and (or ba str32)
                   (list +list-nil+ +list-cons+ +array-mk+ +uint8+ +uint8-of-nat+
                         +byte-array+ +byte-array-mk+))))))

(defun expr-dependencies-in (env e)
  "EXPR-CONSTANTS of E plus EXPR-LITERAL-CONSTANTS-IN ENV of E."
  (let ((acc (expr-constants e)))
    (dolist (c (expr-literal-constants-in env e) acc)
      (pushnew c acc :test #'eq))))

(defun expr-literal-constants (e)
  "Conservative literal constants of E without an environment (for input
dependency bookkeeping)."
  (destructuring-bind (consts nat str ba) (%constant-scan e)
    (declare (ignore consts))
    (append (and (or nat str ba) (list +nat+ +nat-zero+ +nat-succ+))
            (and str (list +char+ +char-of-nat+ +list-nil+ +list-cons+ +string-of-list+))
            (and (or ba str)
                 (list +list-nil+ +list-cons+ +array-mk+ +uint8+ +uint8-of-nat+
                       +byte-array+ +byte-array-mk+)))))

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
          (op "div" (lambda (a b) (if (zerop b) 0 (floor a b))) :nat :linear :div)
          (op "mod" (lambda (a b) (if (zerop b) a (mod a b))) :nat :linear :mod)
          (op "gcd" #'gcd :nat :linear :gcd)
          (op "beq" #'= :bool :linear :beq)
          (op "ble" #'<= :bool :linear :ble)
          (op "land" #'logand :nat :linear :bitwise)
          (op "lor" #'logior :nat :linear :bitwise)
          (op "xor" #'logxor :nat :linear :bitwise)
          (op "shiftLeft" (lambda (a b) (if (zerop a) 0 (ash a b))) :nat :shift-left :shift-left)
          (op "shiftRight" (lambda (a b) (if (>= b (integer-length a)) 0 (ash a (- b))))
              :nat :shift-right :shift-right)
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

(defun natop-cost (op a b)
  "The fuel cost of R-NATOP on A and B: one unit per 64-bit word of the
larger of the operands and the result, whose length is estimated from the
bit lengths as in NATOP-GUARD-P (SOUNDNESS.md R-RES-3, ADR-026).  Operands
and results below 2^64 cost 1."
  (let ((la (integer-length a)) (lb (integer-length b)))
    (bits-words
     (ecase (natop-guard op)
       (:linear (max la lb))
       (:mul (+ la lb))
       (:pow (if (or (<= a 1) (zerop b)) 1 (* la b)))
       (:shift-left (if (zerop a) 1 (+ la b)))
       (:shift-right la)))))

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
                (tick-units (natop-cost op a b))
                (unless validated (record-extension (natop-id op)))
                (let ((r (funcall (natop-fn op) a b)))
                  (ecase (natop-result op)
                    (:nat (mk-nat-lit r))
                    (:bool (mk-const (if r +bool-true+ +bool-false+) '()))))))))))))

(defun %byte-array-op-apply (name head args)
  "Format 3.2.0 accelerated ByteArray.size and ByteArray.getAsNat! on
byte-array-lit arguments (Lean PR #16917)."
  (when (null (const-levels head))
    (cond
      ((and (eq name +byte-array-size+) (= (length args) 1))
       (let* ((info (env-lookup *env* +byte-array-size+))
              (validated (and info (natop-validated-p info))))
         (when (and info
                    (or validated (eq *nat-extension* :assume))
                    (%info-with-type +byte-array-size+ :definition
                                     (%arrow (mk-const +byte-array+ '()) (%nat-type)))
                    (byte-array-base-shape-p))
           (let ((w (whnf (first args))))
             (when (byte-array-lit-p w)
               (with-rule (natop-reduce)
                 (tick)
                 (unless validated (record-extension "ext:ByteArray.size"))
                 (mk-nat-lit (length (byte-array-lit-value w)))))))))
      ((and (eq name +byte-array-get-as-nat+) (= (length args) 2))
       (let* ((info (env-lookup *env* +byte-array-get-as-nat+))
              (u8-info (env-lookup *env* +uint8-of-nat+))
              (v-get (and info (natop-validated-p info)))
              (v-u8 (and u8-info (natop-validated-p u8-info))))
         (when (and info u8-info
                    (or (and v-get v-u8) (eq *nat-extension* :assume))
                    (%info-with-type +byte-array-get-as-nat+ :definition
                                     (%arrow (mk-const +byte-array+ '())
                                             (%arrow (%nat-type) (%nat-type))))
                    (byte-array-shape-p))
           (let ((w (whnf (first args))))
             (when (byte-array-lit-p w)
               (let ((idx (whnf-nat-value (second args))))
                 (when idx
                   (with-rule (natop-reduce)
                     (tick)
                     (unless v-get (record-extension "ext:ByteArray.getAsNat!"))
                     (unless v-u8 (record-extension "ext:UInt8.ofNat"))
                     (let ((bs (byte-array-lit-value w)))
                       (mk-nat-lit (if (< idx (length bs)) (aref bs idx) 0))))))))))))))

(defun nat-reduce (e)
  "E is in whnf-core.  Apply the succ folding of C-NATLIT or R-NATOP at the
head.  Return the reduct, or NIL."
  (when (app-p e)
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
                       ;; One unit of fuel per 64-bit word (R-RES-3).
                       (tick-units (bits-words (1+ (integer-length n))))
                       (mk-nat-lit (1+ n))))))))
            ((eq *nat-extension* :off) nil)
            (t (let ((op (find-natop name)))
                 (if op
                     (let ((args (get-app-args e)))
                       (when (= (length args) 2)
                         (%natop-apply op h args)))
                     (%byte-array-op-apply name h (get-app-args e)))))))))))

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
                      '()))
        ((:div :mod) (values (natop-fuel-equations op x y)
                             (list (opn "Nat.ble") (opn "Nat.sub"))))
        (:shift-right (values (natop-fuel-equations op x y)
                              (list (opn "Nat.div"))))
        (:gcd (values (natop-fuel-equations op x y)
                      (list (opn "Nat.beq") (opn "Nat.mod"))))
        (:bitwise (values (natop-fuel-equations op x y)
                          (list (opn "Nat.beq") (opn "Nat.mod") (opn "Nat.div") (opn "Nat.add"))))))))

;;; ------------------------------------------------------------------
;;; Checked terms (NATOP-TERM)
;;;
;;; The equations of div, mod and shiftRight name about twenty constants of
;;; Init.Prelude (dite, Nat.decLe, Nat.div_rec_fuel_lemma, ...).  An exact
;;; type guard for each would be long, and some terms are well typed only up
;;; to conversion (the lemma expects x < x' + 1 where Nat.div.go gives
;;; x < Nat.succ x').  So each term is built by the typing rules, one rule at
;;; a time, and each premise is checked:
;;;   * T-CONST: the declared type of the constant, instantiated;
;;;   * T-APP: the type of the function is a Π (syntactically) and its domain
;;;     is convertible (DEFEQ-P) to the type of the argument;
;;;   * T-LAM, T-VAR (a fresh local whose type is a domain of a checked
;;;     term), T-NATLIT, and T-PROJ for field 0 of a structure.
;;; A typed term is a cons (TERM . TYPE).  A failed premise gives NIL, and
;;; NIL propagates: the operation is then not validated.  DEFEQ-P is only
;;; called on two types that are well formed (domains of checked types, and
;;; types of checked terms), so it never meets an ill-typed term.  Its
;;; resource limits still apply (fuel: UNKNOWN), as for the equations.

(defrule-doc natop-checked-term :kind :declaration
  :judgment "the terms of the equations of div, mod, shiftRight, gcd, land, lor and xor are built by T-CONST, T-APP (domain ≡ argument type, checked by conversion), T-LAM, T-VAR, T-NATLIT, T-PROJ (field 0) and T-APP inversion on the value of a checked declaration (the parts of WellFounded.Nat.fix); a failed premise ⟹ the operation is not validated"
  :spec "SPEC §7.3 NATOP-TERM")

(defun %t-local (name type)
  "T-VAR: a fresh local of TYPE (a domain of a checked term), or NIL."
  (and type (let ((fv (fresh-local (name-from-string name) type))) (cons fv type))))

(defun %t-const (name &optional levels)
  "T-CONST: NAME (a name or a string) at LEVELS with its declared type, or
NIL if NAME is not declared or the number of levels is wrong."
  (let ((info (env-lookup *env* (if (stringp name) (name-from-string name) name))))
    (and info (= (length levels) (length (constant-level-params info)))
         (cons (mk-const (constant-name info) levels)
               (expr-instantiate-levels (constant-type info)
                                        (mapcar #'cons (constant-level-params info) levels))))))

(defun %t-app (f &rest args)
  "T-APP for each argument in turn, or NIL."
  (with-rule (natop-checked-term)
    (when (and f (every #'identity args))
      (let ((term (car f)) (type (cdr f)))
        (dolist (a args (cons term type))
          (unless (and (pi-p type) (defeq-p (binder-type type) (cdr a)))
            (return nil))
          (setf term (mk-app term (car a))
                type (instantiate1 (binder-body type) (car a))))))))

(defun %t-domain (f)
  "The domain of the next argument of the checked term F, or NIL."
  (and f (pi-p (cdr f)) (binder-type (cdr f))))

(defun %pi-domain (type)
  "The domain of the Π type TYPE, or NIL."
  (and type (pi-p type) (binder-type type)))

(defun %t-lam (x body)
  "T-LAM: λ (x : A). BODY for the typed local X, or NIL."
  (and x body
       (cons (mk-lam (fvar-name (car x)) (cdr x) (abstract1 (car body) (car x)))
             (mk-pi (fvar-name (car x)) (cdr x) (abstract1 (cdr body) (car x))))))

(defun %t-proj0 (s)
  "T-PROJ for field 0: proj S 0 s, where the type of S is syntactically
S.{ls} ps, S is structure-like and not a proposition, and the constructor
type, instantiated with ps, is a syntactic Π.  Field 0 depends on no other
field.  (The type of S is well formed, so ps and ls have the right lengths;
a constructor with no field fails the Π test.)"
  (with-rule (natop-checked-term)
    (when s
      (let* ((ty (cdr s)) (head (get-app-fn ty)))
        (when (const-p head)
          (multiple-value-bind (iv cinfo) (structure-like-val *env* (const-name head))
            (when (and iv (not (inductive-prop-p *env* (const-name head) (const-levels head))))
              (let ((r (expr-instantiate-levels (constant-type cinfo)
                                                (mapcar #'cons (constant-level-params cinfo)
                                                        (const-levels head)))))
                (dolist (p (get-app-args ty))
                  (unless (pi-p r) (return-from %t-proj0 nil))
                  (setf r (instantiate1 (binder-body r) p)))
                (and (pi-p r)
                     (cons (mk-proj (const-name head) 0 (car s)) (binder-type r)))))))))))

(defun %decidable-shape-p ()
  "Decidable : Prop → Sort 1 is a checked inductive type (not a family of
propositions)."
  (%info-with-type (name-from-string "Decidable") :inductive
                   (%arrow (mk-sort (level-zero)) (%type-1))))

(defun %t-decidable-ctor ()
  "The constructor of Decidable, found from the type (not by its name), as a
checked constant, if Decidable has the shape above and is structure-like.
Else NIL.  C-ETA-STRUCT, which the soundness argument uses, is about this
constructor."
  (when (%decidable-shape-p)
    (multiple-value-bind (iv cinfo) (structure-like-val *env* (name-from-string "Decidable"))
      (and iv (%t-const (constant-name cinfo))))))

(defun %t-decidable-prop (d)
  "If the type of the checked term D is syntactically Decidable c, and
Decidable : Prop → Sort 1, then c as a typed term of type Prop.  Else NIL."
  (when d
    (let ((ty (cdr d)) (dec (name-from-string "Decidable")))
      (and (app-p ty) (const-p (app-fn ty)) (eq (const-name (app-fn ty)) dec)
           (%decidable-shape-p)
           (cons (app-arg ty) (mk-sort (level-zero)))))))

(defun %t-app-inversion (e head n)
  "Inversion of T-APP (NATOP-TERM, ADR-027).  E is a closed subterm of the
value of a checked declaration, so it is well typed.  If E is HEAD.{ls}
a₁ … aₙ, a constant applied to exactly N arguments, return the typed
arguments aᵢ : Aᵢ[a₁ … aᵢ₋₁], where Π (x₁ : A₁) … (xₙ : Aₙ), B is the
declared type of HEAD at ls: T-APP derived type(aᵢ) ≡ Aᵢ when the value was
checked.  Return ls as the second value.  Else NIL (also for E = NIL, the
value of a declaration that has none)."
  (with-rule (natop-checked-term)
    (let ((fn (get-app-fn e)) (args (get-app-args e)))
      (when (and (const-p fn) (eq (const-name fn) (name-from-string head)) (= (length args) n))
        (let ((c (%t-const head (const-levels fn))) (typed '()))
          (when c
            (let ((type (cdr c)))
              (dolist (a args (values (nreverse typed) (const-levels fn)))
                (unless (pi-p type) (return nil))
                (push (cons a (binder-type type)) typed)
                (setf type (instantiate1 (binder-body type) a))))))))))

(defun %checked-value (info)
  "The value of INFO if it was checked without an assumed extension, else
NIL.  T-APP inversion (%T-APP-INVERSION) needs the typing premises of the
value in the core rules; a check that used an extension (mode assume, its
IDs in CONSTANT-EXTENSIONS, transitive) derived them only modulo that
extension, which a validated flag must not inherit (ADR-027)."
  (and info (null (constant-extensions info)) (constant-value info)))

(defun %fix-parts (name &optional fn)
  "The parts α C h F of WellFounded.Nat.fix.{u,v} α C h F, the value of the
declaration NAME (a string), typed by T-APP inversion, and the levels (u v)
as the second value (ADR-027).  With the typed term FN (bitwise), the value
must be λ (f : A). body with A ≡ the type of FN, and body[FN/f] is read
instead (T-LAM inversion and substitution).  NIL if the shape differs, if
fix does not have exactly the two levels u v (W-FIX and the step build
fix._proof_1/_2 at u), or if the helper was checked with an assumed
extension (%CHECKED-VALUE)."
  (let ((v (%checked-value (env-lookup *env* (name-from-string name)))))
    (when fn
      (setf v (and (lam-p v) (defeq-p (binder-type v) (cdr fn))
                   (instantiate1 (binder-body v) (car fn)))))
    (multiple-value-bind (parts levels) (%t-app-inversion v "WellFounded.Nat.fix" 4)
      (and parts (= (length levels) 2) (values parts levels)))))

;;; ------------------------------------------------------------------
;;; Equations of div, mod and shiftRight (NATOP-DIV, NATOP-MOD, NATOP-SHR)
;;;
;;; Init.Prelude (v4.36.0) defines, with h a proof and fuel a bound:
;;;   Nat.div x y = dite (0 < y) (Nat.decLt 0 y)
;;;                   (λ hy. Nat.div.go y hy (succ x) x (Nat.lt_succ_self x)) (λ _. 0)
;;;   Nat.div.go y hy (succ f) x h = dite (y ≤ x) (Nat.decLe y x)
;;;                   (λ h'. go y hy f (x - y) (Nat.div_rec_fuel_lemma x y f hy h' h) + 1) (λ _. 0)
;;;   Nat.modCore, Nat.modCore.go: the same, the else branches give x and no + 1.
;;;   Nat.mod 0 y = 0;  Nat.mod (succ n) y = ite (y ≤ succ n) (Nat.decLe y (succ n)) (Nat.modCore (succ n) y) (succ n)
;;;   Nat.shiftRight x 0 = x;  Nat.shiftRight x (succ y) = Nat.shiftRight x y / 2
;;; The equations below state these steps for fresh variables, plus the
;;; bridge from Decidable to Nat.ble.  The proof that they determine the
;;; operation on literals is in SPECIFICATION.md §5.3 and
;;; doc/proofs/O-LIT.md §3.  Every constant they name is in the dependency
;;; cone of the operation, so it is declared before the operation.

(defrule-doc natop-valid-div :kind :declaration
  :judgment "BRIDGE ∧ W-DIV: div x y ≡ dite (0<y) (decLt 0 y) (λhy. div.go y hy (succ x) x (lt_succ_self x)) (λ_. zero) ∧ G-DIV: div.go y hy (succ f) x h ≡ dite (y≤x) (decLe y x) (λh'. succ (div.go y hy f (sub x y) (div_rec_fuel_lemma x y f hy h' h))) (λ_. zero);  ble, sub validated"
  :spec "SPEC §7.3 NATOP-DIV")
(defrule-doc natop-valid-mod :kind :declaration
  :judgment "BRIDGE ∧ IT/IF ∧ W-MOD (modCore, else x) ∧ G-MOD (modCore.go, then without succ, else x) ∧ mod zero y ≡ zero ∧ mod (succ x) y ≡ ite (y ≤ succ x) (decLe y (succ x)) (modCore (succ x) y) (succ x);  ble, sub validated"
  :spec "SPEC §7.3 NATOP-MOD")
(defrule-doc natop-valid-shift-right :kind :declaration
  :judgment "shiftRight x zero ≡ x ∧ shiftRight x (succ y) ≡ div (shiftRight x y) (succ (succ zero));  div validated"
  :spec "SPEC §7.3 NATOP-SHR")

;;; gcd, land, lor and xor (ADR-027).  Init (v4.36.0) defines them by
;;; well-founded recursion on the first argument:
;;;   Nat.gcd x y = Nat.gcd._unary ⟨x, y⟩;   Nat.land = Nat.bitwise Bool.and, …
;;;   Nat.gcd._unary = WellFounded.Nat.fix.{1,1} α C h F   (λ fn. … for bitwise)
;;;   WellFounded.Nat.fix α C h F a = go (eager (h a + 1)) a (fix._proof_2 α h a)
;;;   go (succ k) a p = F a (λ b hb. go k b (fix._proof_1 …))   (Nat.rec on k)
;;; α, C, h and F are anonymous terms, read from the value of the unary
;;; helper by T-APP inversion (%T-APP-INVERSION).  They only serve to build
;;; the terms: W-FIX and the step equations are checked by conversion, so a
;;; helper with other parts can only make an equation fail.  The proofs in
;;; the recursive calls are built from public lemmas of the cone (their
;;; types are checked; their values do not matter).  The constants 0, 1 and
;;; 2 are literals, never OfNat.ofNat: a forged instOfNatNat on both sides
;;; would cancel.

(defrule-doc natop-valid-gcd :kind :declaration
  :judgment "B-EQN ∧ B-EQB ∧ D-T ∧ D-F ∧ I-T ∧ E-DEF ∧ W-FIX: gcd x y ≡ go (eager (succ x)) ⟨x,y⟩ (fix._proof_2 α h ⟨x,y⟩) ∧ G-GCD: go (succ f) ⟨x,y⟩ p ≡ dite (x = 0) (Nat.decEq x 0) (λ_. y) (λhn. go f ⟨mod y x, x⟩ (fix._proof_1 α h f ⟨x,y⟩ p ⟨mod y x, x⟩ (mod_lt y x (zero_lt_of_ne_zero x hn))));  α C h F from Nat.gcd._unary;  beq, mod validated"
  :spec "SPEC §7.3 NATOP-GCD")
(defrule-doc natop-valid-bitwise :kind :declaration
  :judgment "op = Nat.bitwise fn;  B-EQN ∧ B-EQB ∧ D-T ∧ D-F ∧ I-T ∧ E-DEF ∧ W-FIX ∧ G-BW (the step of bitwise) ∧ fn i j ≡ op(i,j) for i, j ∈ {false, true};  α C h F from Nat.bitwise._unary fn;  beq, mod, div, add validated"
  :spec "SPEC §7.3 NATOP-BW")

(defun %t-equation (lhs rhs)
  "The pair (LHS RHS) of terms if both are checked and their types are
convertible, else NIL."
  (and lhs rhs (defeq-p (cdr lhs) (cdr rhs)) (list (car lhs) (car rhs))))

(defun natop-fuel-equations (op x y)
  "The equations of div, mod, shiftRight, gcd or a bitwise operation over
the fresh variables X and Y of type Nat, as pairs of terms.  NIL if a term cannot be built (NATOP-TERM):
then the operation is not validated."
  (let* ((one-level (list (level-of-nat 1)))
         ;; NAT-SHAPE holds (NATOP-VALIDATE): Nat : Sort 1, natLit n : Nat.
         (nat (cons (%nat-type) (%type-1)))
         (x (cons x (%nat-type)))
         (y (cons y (%nat-type)))
         (f (%t-local "f" (%nat-type)))
         (zero (%t-const "Nat.zero"))
         (bool-true (%t-const "Bool.true"))
         (bool-false (%t-const "Bool.false"))
         (self (%t-const (name-to-string (natop-name op)))))
    (labels ((lit (n) (cons (mk-nat-lit n) (%nat-type)))
             (succ (a) (%t-app (%t-const "Nat.succ") a))
             (local (name term) (%t-local name (%t-domain term)))
             (eqs (&rest pairs)
               ;; NIL unless every pair is a checked equation.
               (and (every #'identity pairs) pairs))
             (zero-lit ()               ; Z = OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)
               (%t-app (%t-const "OfNat.ofNat" (list (level-zero)))
                       nat (lit 0) (%t-app (%t-const "instOfNatNat") (lit 0))))
             (dite (c d) (%t-app (%t-const "dite" one-level) nat c d))
             ;; λ (n : ¬c). BODY, for a partial dite application DT.
             (else-branch (dt body)
               (%t-lam (%t-local "n" (%pi-domain (%t-domain dt))) body))
             ;; B-LE, B-LT: decLe and decLt decide by Nat.ble.
             (b-le () (%t-equation (%t-proj0 (%t-app (%t-const "Nat.decLe") y x))
                                   (%t-app (%t-const "Nat.ble") y x)))
             (b-lt () (%t-equation (%t-proj0 (%t-app (%t-const "Nat.decLt") (zero-lit) y))
                                   (%t-app (%t-const "Nat.ble") (succ zero) y)))
             ;; D-T, D-F: dite on intro c b p takes the branch of b.
             (decided-dite (b branch)
               (let* ((c (%t-local "c" (mk-sort (level-zero))))
                      (intro (%t-app (%t-decidable-ctor) c b))
                      (p (local "p" intro))
                      (d1 (dite c (%t-app intro p)))
                      (tt (local "t" d1))
                      (d2 (%t-app d1 tt))
                      (ee (local "e" d2)))
                 (%t-equation (%t-app d2 ee) (%t-app (if (eq branch :then) tt ee) p))))
             (d-t () (decided-dite bool-true :then))
             (d-f () (decided-dite bool-false :else))
             ;; I-T, I-F: ite on intro c b p takes the branch of b.
             (decided-ite (b branch)
               (let* ((c (%t-local "c" (mk-sort (level-zero))))
                      (a (%t-local "a" (%nat-type)))
                      (b2 (%t-local "b" (%nat-type)))
                      (intro (%t-app (%t-decidable-ctor) c b))
                      (p (local "p" intro)))
                 (%t-equation (%t-app (%t-const "ite" one-level) nat c (%t-app intro p) a b2)
                              (if (eq branch :then) a b2))))
             (i-t () (decided-ite bool-true :then))
             (i-f () (decided-ite bool-false :else))
             ;; W-DIV, W-MOD: the wrapper, by its definition; ELSE-VAL is zero
             ;; (div) or x (modCore).
             (wrapper (wrap go else-val)
               (let* ((dec (%t-app (%t-const "Nat.decLt") (zero-lit) y))
                      (c (%t-decidable-prop dec))
                      (hy (%t-local "hy" (car c)))
                      (d1 (%t-app (dite c dec)
                                  (%t-lam hy (%t-app go y hy (succ x) x
                                                     (%t-app (%t-const "Nat.lt_succ_self") x))))))
                 (%t-equation (%t-app wrap x y) (%t-app d1 (else-branch d1 else-val)))))
             ;; G-DIV, G-MOD: one step of go on the fuel succ f.  STEP adds
             ;; succ (div) or nothing (mod).
             (go-step (go step else-val)
               (let* ((hy (local "hy" (%t-app go y)))
                      (h (local "h" (%t-app go y hy (succ f) x)))
                      (dec (%t-app (%t-const "Nat.decLe") y x))
                      (c (%t-decidable-prop dec))
                      (h1 (%t-local "h'" (car c)))
                      (rec (%t-app go y hy f (%t-app (%t-const "Nat.sub") x y)
                                   (%t-app (%t-const "Nat.div_rec_fuel_lemma") x y f hy h1 h)))
                      (d1 (%t-app (dite c dec) (%t-lam h1 (funcall step rec)))))
                 (%t-equation (%t-app go y hy (succ f) x h) (%t-app d1 (else-branch d1 else-val)))))
             (w-div () (wrapper self (%t-const "Nat.div.go") zero))
             (g-div () (go-step (%t-const "Nat.div.go") #'succ zero))
             (w-mod () (wrapper (%t-const "Nat.modCore") (%t-const "Nat.modCore.go") x))
             (g-mod () (go-step (%t-const "Nat.modCore.go") #'identity x))
             ;; M-0, M-1: the match of Nat.mod on its first argument.
             (m-0 () (%t-equation (%t-app self zero y) zero))
             (m-1 () (let ((dec (%t-app (%t-const "Nat.decLe") y (succ x))))
                       (%t-equation (%t-app self (succ x) y)
                                    (%t-app (%t-const "ite" one-level) nat (%t-decidable-prop dec) dec
                                            (%t-app (%t-const "Nat.modCore") (succ x) y) (succ x)))))
             ;; S-0, S-1: structural recursion on the count.
             (s-0 () (%t-equation (%t-app self x zero) x))
             (s-1 () (%t-equation (%t-app self x (succ y))
                                  (%t-app (%t-const "Nat.div") (%t-app self x y) (succ (succ zero)))))
             ;; ADR-027.  dite on a decision DEC; THEN, ELSE: functions of
             ;; the typed branch hypothesis to the typed branch.
             (branch (dt body)
               (let ((v (%t-local "v" (%pi-domain (%t-domain dt))))) (%t-lam v (funcall body v))))
             (dite-nat (dec then else)
               (let* ((d1 (dite (%t-decidable-prop dec) dec))
                      (d2 (%t-app d1 (branch d1 then))))
                 (%t-app d2 (branch d2 else))))
             (always (v) (lambda (hyp) (declare (ignore hyp)) v))
             (dec-eq-nat (a) (%t-app (%t-const "Nat.decEq") a (lit 0)))
             (dec-eq-true (b) (%t-app (%t-const "Bool.decEq") b bool-true))
             (t-bool (i) (if (zerop i) bool-false bool-true))
             (pair (a b)
               (%t-app (%t-const "PSigma.mk" (list (level-of-nat 1) (level-of-nat 1)))
                       nat (%t-lam (%t-local "n" (%nat-type)) nat) a b))
             ;; B-EQN, B-EQB: Nat.decEq and Bool.decEq decide by Nat.beq and b.
             (b-eqn () (%t-equation (%t-proj0 (%t-app (%t-const "Nat.decEq") x y))
                                    (%t-app (%t-const "Nat.beq") x y)))
             (b-eqb () (let ((b (%t-local "b" (mk-const +bool+ '()))))
                         (%t-equation (%t-proj0 (dec-eq-true b)) b)))
             ;; E-DEF: the definition of eager (both branches are x).
             (e-def () (let ((dec (dec-eq-true (%t-app (%t-const "Nat.beq") x x))))
                         (%t-equation (%t-app (%t-const "WellFounded.Nat.eager") x)
                                      (%t-app (%t-const "ite" one-level) nat (%t-decidable-prop dec) dec x x))))
             ;; W-FIX: the wrapper with the fuel eager (succ x).
             (w-fix (go parts levels)
               (and go (%t-equation
                        (%t-app self x y)
                        (%t-app go (%t-app (%t-const "WellFounded.Nat.eager") (succ x)) (pair x y)
                                (%t-app (%t-const "WellFounded.Nat.fix._proof_2" (list (first levels)))
                                        (first parts) (third parts) (pair x y))))))
             ;; The step: go (succ f) ⟨x,y⟩ p ≡ BODY, where (BODY rec)
             ;; builds the body from (REC a b lemma), the recursive call on
             ;; ⟨a,b⟩ with lemma : h ⟨a,b⟩ < h ⟨x,y⟩ (InvImage).
             (g-fix (go parts levels body)
               (let ((p (and go (local "p" (%t-app go (succ f) (pair x y))))))
                 (and p (%t-equation
                         (%t-app go (succ f) (pair x y) p)
                         (funcall body (lambda (a b lemma)
                                         (%t-app go f (pair a b)
                                                 (%t-app (%t-const "WellFounded.Nat.fix._proof_1" (list (first levels)))
                                                         (first parts) (third parts) f (pair x y) p (pair a b)
                                                         lemma))))))))
             (g-gcd (rec)
               (dite-nat (dec-eq-nat x) (always y)
                         (lambda (hn) (funcall rec (%t-app (%t-const "Nat.mod") y x) x
                                               (%t-app (%t-const "Nat.mod_lt") y x
                                                       (%t-app (%t-const "Nat.zero_lt_of_ne_zero") x hn))))))
             (g-bw (fn rec)
               (flet ((half (v) (%t-app (%t-const "Nat.div") v (lit 2)))
                      (low-bit (v) (%t-app (%t-const "Nat.beq") (%t-app (%t-const "Nat.mod") v (lit 2)) (lit 1)))
                      (zero-unless (b v) (dite-nat (dec-eq-true b) (always v) (always (lit 0)))))
                 (dite-nat (dec-eq-nat x)
                           (always (zero-unless (%t-app fn bool-false bool-true) y))
                           (lambda (hx)
                             (dite-nat (dec-eq-nat y)
                                       (always (zero-unless (%t-app fn bool-true bool-false) x))
                                       (always
                                        (let* ((r (funcall rec (half x) (half y)
                                                           (%t-app (%t-const "Nat.bitwise_rec_lemma") x hx)))
                                               (rr (%t-app (%t-const "Nat.add") r r)))
                                          (dite-nat (dec-eq-true (%t-app fn (low-bit x) (low-bit y)))
                                                    (always (succ rr)) (always rr)))))))))
             ;; The truth table of fn is the one of the Lisp function.
             (rows (fn)
               (loop for (i j) in '((0 0) (0 1) (1 0) (1 1))
                     collect (%t-equation (%t-app fn (t-bool i) (t-bool j))
                                          (t-bool (funcall (natop-fn op) i j)))))
             (fix-equations (unary fn body)
               (multiple-value-bind (parts levels) (%fix-parts unary fn)
                 (let ((go (and parts (apply #'%t-app (%t-const "WellFounded.Nat.fix.go" levels) parts))))
                   (list (b-eqn) (b-eqb) (d-t) (d-f) (i-t) (e-def)
                         (w-fix go parts levels) (g-fix go parts levels body))))))
      (with-rule (natop-checked-term)
        (ecase (natop-validation op)
          (:gcd (with-rule (natop-valid-gcd)
                  (apply #'eqs (fix-equations "Nat.gcd._unary" nil #'g-gcd))))
          (:bitwise (with-rule (natop-valid-bitwise)
                      (let ((fn (first (%t-app-inversion (%checked-value (env-lookup *env* (natop-name op)))
                                                         "Nat.bitwise" 1))))
                        (apply #'eqs (append (fix-equations "Nat.bitwise._unary" fn
                                                            (lambda (rec) (g-bw fn rec)))
                                             (rows fn))))))
          (:div (with-rule (natop-valid-div)
                  (eqs (b-le) (b-lt) (d-t) (d-f) (w-div) (g-div))))
          (:mod (with-rule (natop-valid-mod)
                  (eqs (b-le) (b-lt) (d-t) (d-f) (i-t) (i-f) (w-mod) (g-mod) (m-0) (m-1))))
          (:shift-right (with-rule (natop-valid-shift-right)
                          (eqs (s-0) (s-1)))))))))

(defun %ba-wrap (lst)
  (mk-app (mk-const +byte-array-mk+ '())
          (mk-app* (mk-const +array-mk+ (list (level-zero)))
                   (mk-const +uint8+ '()) lst)))

(defun %uint8-val-proj (u)
  (mk-proj +fin+ 0 (mk-proj +bitvec+ 0 (mk-proj +uint8+ 0 u))))

(defun %byte-array-op-validate (env info fuel)
  "Validate ByteArray.size, ByteArray.getAsNat!, and UInt8.ofNat under
*NAT-EXTENSION* = :OFF (format 3.2.0, Lean PR #16917)."
  (let ((name (constant-name info)))
    (when (and (eq (constant-kind info) :definition)
               (member name (list +byte-array-size+ +byte-array-get-as-nat+ +uint8-of-nat+)
                       :test #'eq))
      (let ((ext (%make-extension env)))
        (%env-add ext info)
        (with-checking-context (ext '() :fuel fuel)
          (let ((*nat-extension* :off))
            (with-rule (natop-valid)
              (let* ((u8 (mk-const +uint8+ '()))
                     (lu8 (mk-app (mk-const +list+ (list (level-zero))) u8))
                     (nil-u8 (mk-app (mk-const +list-nil+ (list (level-zero))) u8))
                     (cons-u8 (mk-app (mk-const +list-cons+ (list (level-zero))) u8))
                     (zero (mk-const +nat-zero+ '()))
                     (succ (lambda (a) (mk-app (mk-const +nat-succ+ '()) a)))
                     (f (mk-const name '())))
                (cond
                  ((eq name +byte-array-size+)
                   (when (and (byte-array-base-shape-p)
                              (%info-with-type name :definition
                                               (%arrow (mk-const +byte-array+ '()) (%nat-type))))
                     (let ((b (fresh-local (name-from-string "b") u8))
                           (bs (fresh-local (name-from-string "bs") lu8)))
                       (and (defeq-p (mk-app f (%ba-wrap nil-u8)) zero)
                            (defeq-p (mk-app f (%ba-wrap (mk-app* cons-u8 b bs)))
                                     (funcall succ (mk-app f (%ba-wrap bs))))
                            t))))
                  ((eq name +byte-array-get-as-nat+)
                   (when (and (byte-array-base-shape-p)
                              (%info-with-type name :definition
                                               (%arrow (mk-const +byte-array+ '())
                                                       (%arrow (%nat-type) (%nat-type))))
                              (projectable-val ext +uint8+)
                              (projectable-val ext +bitvec+)
                              (projectable-val ext +fin+))
                     (let ((b (fresh-local (name-from-string "b") u8))
                           (bs (fresh-local (name-from-string "bs") lu8))
                           (i (fresh-local (name-from-string "i") (%nat-type))))
                       (and (defeq-p (mk-app* f (%ba-wrap nil-u8) i) zero)
                            (defeq-p (mk-app* f (%ba-wrap (mk-app* cons-u8 b bs)) zero)
                                     (%uint8-val-proj b))
                            (defeq-p (mk-app* f (%ba-wrap (mk-app* cons-u8 b bs)) (funcall succ i))
                                     (mk-app* f (%ba-wrap bs) i))
                            t))))
                  ((eq name +uint8-of-nat+)
                   (let ((mod-info (env-lookup ext (name-from-string "Nat.mod"))))
                     (when (and (nat-shape-p)
                                (%info-with-type name :definition (%arrow (%nat-type) u8))
                                mod-info (natop-validated-p mod-info)
                                (projectable-val ext +uint8+)
                                (projectable-val ext +bitvec+)
                                (projectable-val ext +fin+))
                       (let ((n (fresh-local (name-from-string "n") (%nat-type))))
                         (and (defeq-p (%uint8-val-proj (mk-app f n))
                                       (mk-app* (mk-const (name-from-string "Nat.mod") '())
                                                n (mk-nat-lit 256)))
                              t))))))))))))))

(defun natop-validate (env info &key (fuel +default-fuel+))
  "NATOP-VALID.  INFO is the checked CONSTANT-INFO of a new definition (not
yet in ENV).  Return T when INFO is one of the validatable operations and its
defining equations hold.  The check stages INFO in an extension of ENV and
uses a new checking context: a new conversion cache, and *NAT-EXTENSION* is
:OFF, so no acceleration (validated or assumed) takes part.  A NIL result
leaves the definition accepted, only not validated."
  (let ((op (find-natop (constant-name info))))
    (if (not op)
        (%byte-array-op-validate env info fuel)
        (when (and (natop-validation op) (eq (constant-kind info) :definition))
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
                             ;; NIL: a term could not be built (NATOP-TERM).
                             equations
                             (every (lambda (eqn) (defeq-p (first eqn) (second eqn))) equations)
                             t))))))))))))
