;;;; expr.lisp -- expressions, binding and substitution.
;;;;
;;;; Binding representation: locally nameless (ARCHITECTURE.md ADR-002).
;;;;   * Bound variables are de Bruijn indices (BVAR).  Index 0 is the
;;;;     innermost binder.
;;;;   * When the checker goes under a binder it replaces the bound variable
;;;;     with a fresh free variable (FVAR).  The FVAR carries its type (and its
;;;;     value, for a let), so no separate context lookup is needed.
;;;;   * FVARs are created only by the kernel.  Input that contains an FVAR is
;;;;     malformed (decl.lisp checks this).
;;;;
;;;; Cached attributes (invariant E-1, tested in test/test-expr.lisp):
;;;;   LBR       = 1 + the largest loose bound index, or 0 if the term is closed.
;;;;               An exact integer: no bit-width limit (SOUNDNESS.md R-K-1).
;;;;   HAS-FVAR  = T iff some FVAR occurs in the term.
;;;;
;;;; Binder names and binder info have no logical meaning.  EXPR-EQUAL and the
;;;; conversion check ignore them.  Alpha-equivalence is syntactic equality.

(in-package #:lean4lisp.kernel)

(defstruct (expr (:constructor nil) (:copier nil))
  (lbr 0 :type (integer 0) :read-only t)
  (has-fvar nil :type boolean :read-only t))

(defstruct (bvar (:include expr) (:copier nil)
                 (:constructor %mk-bvar (index &aux (lbr (1+ index)))))
  (index 0 :type (integer 0) :read-only t))

(defstruct (fvar (:include expr) (:copier nil)
                 (:constructor %mk-fvar (id name type value &aux (has-fvar t))))
  (id 0 :type (integer 0) :read-only t)
  (name nil :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type (or null expr) :read-only t))

(defstruct (sort (:include expr) (:copier nil) (:constructor %mk-sort (level)))
  (level nil :type level :read-only t))

(defstruct (const (:include expr) (:copier nil) (:constructor %mk-const (name levels)))
  (name nil :type name :read-only t)
  (levels nil :type list :read-only t))

(defstruct (app (:include expr) (:copier nil)
                (:constructor %mk-app (fn arg &aux (lbr (max (expr-lbr fn) (expr-lbr arg)))
                                                   (has-fvar (or (expr-has-fvar fn)
                                                                 (expr-has-fvar arg))))))
  (fn nil :type expr :read-only t)
  (arg nil :type expr :read-only t))

(defstruct (binder (:include expr) (:copier nil) (:constructor nil))
  (name nil :read-only t)
  (info :default :type keyword :read-only t)
  (type nil :type expr :read-only t)
  (body nil :type expr :read-only t))

(defstruct (lam (:include binder) (:copier nil)
                (:constructor %mk-lam (name info type body
                                       &aux (lbr (max (expr-lbr type) (max 0 (1- (expr-lbr body)))))
                                            (has-fvar (or (expr-has-fvar type)
                                                          (expr-has-fvar body)))))))

(defstruct (pi (:include binder) (:copier nil)
               (:constructor %mk-pi (name info type body
                                     &aux (lbr (max (expr-lbr type) (max 0 (1- (expr-lbr body)))))
                                          (has-fvar (or (expr-has-fvar type)
                                                        (expr-has-fvar body)))))))

(defstruct (let-expr (:include expr) (:copier nil) (:conc-name let-)
                     (:constructor %mk-let (name type value body
                                            &aux (lbr (max (expr-lbr type) (expr-lbr value)
                                                           (max 0 (1- (expr-lbr body)))))
                                                 (has-fvar (or (expr-has-fvar type)
                                                               (expr-has-fvar value)
                                                               (expr-has-fvar body))))))
  (name nil :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type expr :read-only t)
  (body nil :type expr :read-only t))

;;; Literals and projections are represented now so that the export reader
;;; can build them.  Inference on them signals UNSUPPORTED until Milestone 2/3.
(defstruct (nat-lit (:include expr) (:copier nil) (:constructor mk-nat-lit (value)))
  (value 0 :type (integer 0) :read-only t))

(defstruct (str-lit (:include expr) (:copier nil) (:constructor mk-str-lit (value)))
  (value "" :type string :read-only t))

(defstruct (proj (:include expr) (:copier nil)
                 (:constructor mk-proj (struct-name index struct
                                        &aux (lbr (expr-lbr struct))
                                             (has-fvar (expr-has-fvar struct)))))
  (struct-name nil :type name :read-only t)
  (index 0 :type (integer 0) :read-only t)
  (struct nil :type expr :read-only t))

;;; ------------------------------------------------------------------
;;; Smart constructors

(defun mk-bvar (i) (%mk-bvar i))
(defun mk-sort (l) (%mk-sort l))
(defun mk-const (name levels)
  (assert (every #'level-p levels))
  (%mk-const name (copy-list levels)))
(defun mk-app (f a) (%mk-app f a))
(defun mk-app* (f &rest args)
  (reduce #'mk-app args :initial-value f))
(defun mk-lam (name type body &optional (info :default)) (%mk-lam name info type body))
(defun mk-pi (name type body &optional (info :default)) (%mk-pi name info type body))
(defun mk-let (name type value body) (%mk-let name type value body))

(defvar *fvar-counter* 0)

(defun mk-fvar (name type &optional value)
  (%mk-fvar (incf *fvar-counter*) name type value))

(defun fresh-local (name type &optional value)
  "A new free variable of type TYPE.  Only the kernel calls this."
  (mk-fvar name type value))

(defun expr-closed-p (e) (zerop (expr-lbr e)))

;;; ------------------------------------------------------------------
;;; Substitution

(defun lift (e k &optional (cutoff 0))
  "Add K to every loose bound index >= CUTOFF."
  (if (or (zerop k) (<= (expr-lbr e) cutoff))
      e
      (labels ((walk (e c)
                 (if (<= (expr-lbr e) c)
                     e
                     (etypecase e
                       (bvar (mk-bvar (+ (bvar-index e) k)))
                       (app (mk-app (walk (app-fn e) c) (walk (app-arg e) c)))
                       (lam (%mk-lam (binder-name e) (binder-info e)
                                     (walk (binder-type e) c) (walk (binder-body e) (1+ c))))
                       (pi (%mk-pi (binder-name e) (binder-info e)
                                   (walk (binder-type e) c) (walk (binder-body e) (1+ c))))
                       (let-expr (mk-let (let-name e) (walk (let-type e) c)
                                         (walk (let-value e) c) (walk (let-body e) (1+ c))))
                       (proj (mk-proj (proj-struct-name e) (proj-index e) (walk (proj-struct e) c)))))))
        (walk e cutoff))))

(defun instantiate (e vals)
  "Substitute VALS for the loose bound variables 0..n-1 of E: index i gets
(nth i VALS).  Loose indices >= n are lowered by n.  Values are lifted under
binders, so the operation is capture-avoiding for open values too."
  (let* ((vec (coerce vals 'simple-vector))
         (n (length vec)))
    (if (or (zerop n) (expr-closed-p e))
        e
        (labels ((walk (e off)
                   (if (<= (expr-lbr e) off)
                       e
                       (etypecase e
                         (bvar (let ((i (bvar-index e)))
                                 (cond ((< i off) e)
                                       ((< (- i off) n) (lift (svref vec (- i off)) off))
                                       (t (mk-bvar (- i n))))))
                         (app (mk-app (walk (app-fn e) off) (walk (app-arg e) off)))
                         (lam (%mk-lam (binder-name e) (binder-info e)
                                       (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                         (pi (%mk-pi (binder-name e) (binder-info e)
                                     (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                         (let-expr (mk-let (let-name e) (walk (let-type e) off)
                                           (walk (let-value e) off) (walk (let-body e) (1+ off))))
                         (proj (mk-proj (proj-struct-name e) (proj-index e)
                                        (walk (proj-struct e) off)))))))
          (walk e 0)))))

(defun instantiate1 (e v) (instantiate e (list v)))

(defun open-binder (body fv)
  "Open the body of a binder with the free variable FV."
  (instantiate1 body fv))

(defun open (body fv) (open-binder body fv))

(defun abstract1 (e fv)
  "Replace the free variable FV by bound index 0 (relative to the top of E)."
  (if (not (expr-has-fvar e))
      e
      (let ((id (fvar-id fv)))
        (labels ((walk (e off)
                   (if (not (expr-has-fvar e))
                       e
                       (etypecase e
                         (fvar (if (= (fvar-id e) id) (mk-bvar off) e))
                         (app (mk-app (walk (app-fn e) off) (walk (app-arg e) off)))
                         (lam (%mk-lam (binder-name e) (binder-info e)
                                       (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                         (pi (%mk-pi (binder-name e) (binder-info e)
                                     (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                         (let-expr (mk-let (let-name e) (walk (let-type e) off)
                                           (walk (let-value e) off) (walk (let-body e) (1+ off))))
                         (proj (mk-proj (proj-struct-name e) (proj-index e)
                                        (walk (proj-struct e) off)))))))
          (walk e 0)))))

(defun expr-instantiate-levels (e subst)
  "Replace universe parameters in E.  SUBST is an alist (NAME . LEVEL)."
  (if (null subst)
      e
      (labels ((walk (e)
                 (etypecase e
                   ((or bvar nat-lit str-lit) e)
                   (fvar (invariant "level instantiation reached a free variable"))
                   (sort (mk-sort (level-instantiate (sort-level e) subst)))
                   (const (mk-const (const-name e)
                                    (mapcar (lambda (l) (level-instantiate l subst))
                                            (const-levels e))))
                   (app (mk-app (walk (app-fn e)) (walk (app-arg e))))
                   (lam (%mk-lam (binder-name e) (binder-info e)
                                 (walk (binder-type e)) (walk (binder-body e))))
                   (pi (%mk-pi (binder-name e) (binder-info e)
                               (walk (binder-type e)) (walk (binder-body e))))
                   (let-expr (mk-let (let-name e) (walk (let-type e))
                                     (walk (let-value e)) (walk (let-body e))))
                   (proj (mk-proj (proj-struct-name e) (proj-index e) (walk (proj-struct e)))))))
        (walk e))))

;;; ------------------------------------------------------------------
;;; Inspection

(defun get-app-fn (e)
  (loop while (app-p e) do (setf e (app-fn e)))
  e)

(defun get-app-args (e)
  (let ((args '()))
    (loop while (app-p e) do (push (app-arg e) args) (setf e (app-fn e)))
    args))

(defun expr-equal (a b)
  "Syntactic equality modulo binder names and binder info (alpha-equivalence).
Levels are compared syntactically.  Free variables are compared by identity."
  (or (eq a b)
      (and (= (expr-lbr a) (expr-lbr b))
           (etypecase a
             (bvar (and (bvar-p b) (= (bvar-index a) (bvar-index b))))
             (fvar (and (fvar-p b) (= (fvar-id a) (fvar-id b))))
             (sort (and (sort-p b) (level-equal (sort-level a) (sort-level b))))
             (const (and (const-p b) (eq (const-name a) (const-name b))
                         (= (length (const-levels a)) (length (const-levels b)))
                         (every #'level-equal (const-levels a) (const-levels b))))
             (app (and (app-p b) (expr-equal (app-fn a) (app-fn b))
                       (expr-equal (app-arg a) (app-arg b))))
             (lam (and (lam-p b) (expr-equal (binder-type a) (binder-type b))
                       (expr-equal (binder-body a) (binder-body b))))
             (pi (and (pi-p b) (expr-equal (binder-type a) (binder-type b))
                      (expr-equal (binder-body a) (binder-body b))))
             (let-expr (and (let-expr-p b) (expr-equal (let-type a) (let-type b))
                            (expr-equal (let-value a) (let-value b))
                            (expr-equal (let-body a) (let-body b))))
             (nat-lit (and (nat-lit-p b) (= (nat-lit-value a) (nat-lit-value b))))
             (str-lit (and (str-lit-p b) (string= (str-lit-value a) (str-lit-value b))))
             (proj (and (proj-p b) (eq (proj-struct-name a) (proj-struct-name b))
                        (= (proj-index a) (proj-index b))
                        (expr-equal (proj-struct a) (proj-struct b))))))))

(defun %fold-expr (fn e acc)
  "Call FN on every subterm of E, threading ACC.  Iterative (explicit stack),
so a deeply nested input cannot overflow the control stack here."
  (let ((stack (list e)))
    (loop while stack
          do (let ((x (pop stack)))
               (setf acc (funcall fn x acc))
               (typecase x
                 (app (push (app-arg x) stack) (push (app-fn x) stack))
                 (binder (push (binder-body x) stack) (push (binder-type x) stack))
                 (let-expr (push (let-body x) stack) (push (let-value x) stack)
                           (push (let-type x) stack))
                 (proj (push (proj-struct x) stack)))))
    acc))

(defun expr-constants (e)
  "Names of the constants that occur in E."
  (%fold-expr (lambda (s acc) (if (const-p s) (adjoin (const-name s) acc :test #'eq) acc))
              e '()))

(defun expr-level-params (e)
  "Names of the universe parameters that occur in E."
  (%fold-expr (lambda (s acc)
                (typecase s
                  (sort (level-params-of (sort-level s) acc))
                  (const (reduce (lambda (a l) (level-params-of l a)) (const-levels s)
                                 :initial-value acc))
                  (t acc)))
              e '()))

(defun expr-size (e)
  (%fold-expr (lambda (s acc) (declare (ignore s)) (1+ acc)) e 0))

(defun expr-to-string (e)
  (with-output-to-string (s)
    (labels ((nm (n) (if (name-p n) (name-to-string n) (princ-to-string n)))
             (out (e)
               (etypecase e
                 (bvar (format s "#~D" (bvar-index e)))
                 (fvar (format s "~A@~D" (nm (fvar-name e)) (fvar-id e)))
                 (sort (format s "(Sort ~A)" (level-to-string (sort-level e))))
                 (const (if (const-levels e)
                            (format s "~A.{~{~A~^,~}}" (nm (const-name e))
                                    (mapcar #'level-to-string (const-levels e)))
                            (format s "~A" (nm (const-name e)))))
                 (app (format s "(") (out (get-app-fn e))
                      (dolist (a (get-app-args e)) (format s " ") (out a))
                      (format s ")"))
                 (lam (format s "(fun (~A : " (nm (binder-name e))) (out (binder-type e))
                      (format s ") => ") (out (binder-body e)) (format s ")"))
                 (pi (format s "((~A : " (nm (binder-name e))) (out (binder-type e))
                     (format s ") -> ") (out (binder-body e)) (format s ")"))
                 (let-expr (format s "(let ~A : " (nm (let-name e))) (out (let-type e))
                           (format s " := ") (out (let-value e)) (format s "; ")
                           (out (let-body e)) (format s ")"))
                 (nat-lit (format s "~D" (nat-lit-value e)))
                 (str-lit (format s "~S" (str-lit-value e)))
                 (proj (format s "(~A.~D " (nm (proj-struct-name e)) (proj-index e))
                       (out (proj-struct e)) (format s ")")))))
      (out e))))
