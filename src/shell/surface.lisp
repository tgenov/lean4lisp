;;;; surface.lisp -- a small S-expression syntax for kernel terms.
;;;;
;;;; This syntax exists for tests and examples.  It is not Lean syntax and has
;;;; no elaboration: no implicit arguments, no inference of universe levels.
;;;; It only resolves names to de Bruijn indices.
;;;;
;;;; Expressions:
;;;;   x                       bound variable if x is bound, else constant x.{}
;;;;   Prop | Type             Sort 0 | Sort 1
;;;;   (Sort L)                Sort L
;;;;   (Type L)                Sort (succ L)
;;;;   (const c L...)          constant with explicit universe levels
;;;;   (pi ((x A) ...) B)      dependent function type
;;;;   (-> A B ... Z)          non-dependent function type, right associative
;;;;   (fun ((x A) ...) b)     lambda abstraction  (also: lam)
;;;;   (let x A v b)           let binding
;;;;   (proj S i e)            projection of field i (from 0) of structure S
;;;;   (f a b ...)             application
;;;;   N                       a Nat literal (a non-negative integer)
;;;;   "s"                     a string literal
;;;;   #bvar N                 written (bvar N): a raw de Bruijn index (for
;;;;                           malformed-input tests only)
;;;; Levels:  N | u | (succ L) | (max L L ...) | (imax L L) | (+ L N)
;;;; Declarations:
;;;;   (axiom c (u ...) T)   (def c (u ...) T v)   (theorem c (u ...) T v)
;;;;   (opaque c (u ...) T v)
;;;;   (def c (u ...) T v (hint H))   H is opaque | abbrev | (regular N)
;;;;   (inductive (u ...) P ((I T ((c C) ...)) ...))
;;;;                         an inductive block with P parameters.  The kernel
;;;;                         generates the recursors I.rec; there are no
;;;;                         export claims to compare.  Example:
;;;;     (inductive () 0 ((Nat Type ((Nat.zero Nat) (Nat.succ (-> Nat Nat))))))
;;;;
;;;; The reader preserves case and never evaluates (*READ-EVAL* is NIL).

(in-package #:lean4lisp)

(define-condition surface-error (error)
  ((message :initarg :message :reader surface-error-message))
  (:report (lambda (c s) (format s "surface syntax error: ~A" (surface-error-message c)))))

(defun serr (fmt &rest args)
  (error 'surface-error :message (apply #'format nil fmt args)))

(defpackage #:lean4lisp.surface-symbols (:use))

(defun %surface-readtable ()
  (let ((rt (copy-readtable nil)))
    (setf (readtable-case rt) :preserve)
    rt))

(defun read-surface-forms (source)
  "Read all forms from SOURCE (a string or a stream)."
  (let ((*readtable* (%surface-readtable))
        (*read-eval* nil)
        (*package* (find-package '#:lean4lisp.surface-symbols)))
    (flet ((read-all (stream)
             (loop for form = (read stream nil stream)
                   until (eq form stream) collect form)))
      (handler-case
          (if (stringp source)
              (with-input-from-string (s source) (read-all s))
              (read-all source))
        (reader-error (c) (serr "~A" c))
        (end-of-file () (serr "unexpected end of input"))))))

(defun %sym= (x str) (and (symbolp x) (string= (symbol-name x) str)))

(defun %name (x)
  (unless (and (symbolp x) (not (null x)))
    (serr "expected a name, got ~S" x))
  (name-from-string (symbol-name x)))

(defun parse-level (x)
  (cond ((and (integerp x) (>= x 0)) (level-of-nat x))
        ((symbolp x) (mk-param (%name x)))
        ((and (consp x) (%sym= (first x) "succ") (= (length x) 2))
         (mk-succ (parse-level (second x))))
        ((and (consp x) (%sym= (first x) "max") (>= (length x) 3))
         (reduce #'mk-max (mapcar #'parse-level (rest x)) :from-end t))
        ((and (consp x) (%sym= (first x) "imax") (= (length x) 3))
         (mk-imax (parse-level (second x)) (parse-level (third x))))
        ((and (consp x) (%sym= (first x) "+") (= (length x) 3) (integerp (third x)))
         (let ((l (parse-level (second x))))
           (dotimes (i (third x) l) (setf l (mk-succ l)))))
        (t (serr "bad level ~S" x))))

(defun parse-expr (x &optional (scope '()))
  "Parse X.  SCOPE is a list of bound symbol names, innermost first."
  (labels ((bound-index (sym) (position (symbol-name sym) scope :test #'string=))
           (binders (bs body kind)
             (unless (and (listp bs) bs) (serr "expected a binder list, got ~S" bs))
             (let ((b (first bs)))
               (unless (and (consp b) (= (length b) 2) (symbolp (first b)))
                 (serr "bad binder ~S" b))
               (funcall (if (eq kind :pi) #'mk-pi #'mk-lam) (%name (first b))
                        (parse-expr (second b) scope)
                        (if (rest bs)
                            (parse-expr (list* (if (eq kind :pi) '|pi| '|fun|)
                                               (rest bs) (list body))
                                        (cons (symbol-name (first b)) scope))
                            (parse-expr body (cons (symbol-name (first b)) scope)))))))
    (cond
      ((and (integerp x) (>= x 0)) (mk-nat-lit x))
      ((stringp x) (mk-str-lit x))
      ((%sym= x "Prop") (mk-sort (level-zero)))
      ((%sym= x "Type") (mk-sort (level-of-nat 1)))
      ((and (symbolp x) x)
       (let ((i (bound-index x)))
         (if i (mk-bvar i) (mk-const (%name x) '()))))
      ((not (consp x)) (serr "bad expression ~S" x))
      ((%sym= (first x) "Sort")
       (unless (= (length x) 2) (serr "Sort takes one level: ~S" x))
       (mk-sort (parse-level (second x))))
      ((and (%sym= (first x) "Type") (= (length x) 2))
       (mk-sort (mk-succ (parse-level (second x)))))
      ((%sym= (first x) "const")
       (mk-const (%name (second x)) (mapcar #'parse-level (cddr x))))
      ((%sym= (first x) "bvar")
       (mk-bvar (second x)))
      ((%sym= (first x) "pi")
       (unless (= (length x) 3) (serr "pi takes binders and a body: ~S" x))
       (binders (second x) (third x) :pi))
      ((or (%sym= (first x) "fun") (%sym= (first x) "lam"))
       (unless (= (length x) 3) (serr "fun takes binders and a body: ~S" x))
       (binders (second x) (third x) :fun))
      ((%sym= (first x) "->")
       (when (< (length x) 3) (serr "-> needs at least two types: ~S" x))
       (let ((parts (rest x)))
         (labels ((arrow (ps depth)
                    ;; Each domain is parsed under DEPTH anonymous binders.
                    (if (null (rest ps))
                        (parse-expr (first ps) (append (make-list depth :initial-element " ") scope))
                        (mk-pi (anonymous-name)
                               (parse-expr (first ps)
                                           (append (make-list depth :initial-element " ") scope))
                               (arrow (rest ps) (1+ depth))))))
           (arrow parts 0))))
      ((%sym= (first x) "proj")
       (unless (and (= (length x) 4) (integerp (third x)) (>= (third x) 0))
         (serr "proj takes S i e: ~S" x))
       (mk-proj (%name (second x)) (third x) (parse-expr (fourth x) scope)))
      ((%sym= (first x) "let")
       (unless (= (length x) 5) (serr "let takes x A v b: ~S" x))
       (destructuring-bind (v ty val body) (rest x)
         (mk-let (%name v) (parse-expr ty scope) (parse-expr val scope)
                 (parse-expr body (cons (symbol-name v) scope)))))
      (t (reduce #'mk-app (mapcar (lambda (a) (parse-expr a scope)) (rest x))
                 :initial-value (parse-expr (first x) scope))))))

(defun parse-hint (x)
  "(hint opaque) | (hint abbrev) | (hint regular N).  Other forms are passed
through unchanged as a list, so tests can give the kernel a malformed hint."
  (unless (and (consp x) (%sym= (first x) "hint")) (serr "expected (hint ...), got ~S" x))
  (cond ((and (= (length x) 2) (%sym= (second x) "opaque")) :opaque)
        ((and (= (length x) 2) (%sym= (second x) "abbrev")) :abbrev)
        ((and (= (length x) 3) (%sym= (second x) "regular")) (list :regular (third x)))
        (t (rest x))))

(defun parse-decl (x)
  "Parse one declaration form into a kernel DECL."
  (unless (and (consp x) (symbolp (first x))) (serr "bad declaration ~S" x))
  (let ((kind (symbol-name (first x))))
    (flet ((uparams (ps)
             (unless (listp ps) (serr "expected a universe parameter list, got ~S" ps))
             (mapcar #'%name ps)))
      (cond ((string= kind "axiom")
             (unless (= (length x) 4) (serr "axiom takes c (u...) T: ~S" x))
             (make-axiom-decl (%name (second x)) (uparams (third x)) (parse-expr (fourth x))))
            ((and (string= kind "def") (= (length x) 6))
             (make-definition-decl (%name (second x)) (uparams (third x))
                                   (parse-expr (fourth x)) (parse-expr (fifth x))
                                   :hint (parse-hint (sixth x))))
            ((member kind '("def" "theorem" "opaque") :test #'string=)
             (unless (= (length x) 5) (serr "~A takes c (u...) T v: ~S" kind x))
             (funcall (cond ((string= kind "def") #'make-definition-decl)
                            ((string= kind "theorem") #'make-theorem-decl)
                            (t #'make-opaque-decl))
                      (%name (second x)) (uparams (third x))
                      (parse-expr (fourth x)) (parse-expr (fifth x))))
            ((string= kind "inductive")
             (unless (and (= (length x) 4) (integerp (third x)) (listp (fourth x)))
               (serr "inductive takes (u...) P ((I T ((c C) ...)) ...): ~S" x))
             (make-inductive-decl
              (uparams (second x)) (third x)
              (mapcar (lambda (ty)
                        (unless (and (consp ty) (= (length ty) 3) (listp (third ty)))
                          (serr "bad inductive type entry ~S" ty))
                        (list (%name (first ty)) (parse-expr (second ty))
                              (mapcar (lambda (c)
                                        (unless (and (consp c) (= (length c) 2))
                                          (serr "bad constructor entry ~S" c))
                                        (list (%name (first c)) (parse-expr (second c))))
                                      (third ty))))
                      (fourth x))))
            (t (serr "unknown declaration kind ~A" kind))))))
