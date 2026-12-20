;;;; rules.lisp -- a small declarative notation for inference rules.
;;;;
;;;; Purpose (ARCHITECTURE.md ADR-005): each typing rule is one DEFRULE form.
;;;; The form holds
;;;;   * the rule in judgment notation (a string, for the auditor),
;;;;   * a reference to SPECIFICATION.md,
;;;;   * the algorithmic premises, in the order the checker runs them,
;;;;   * the conclusion.
;;;; The macro expands to a plain function: a destructuring of the expression,
;;;; then LET* over the premises.  It adds no search, no backtracking and no
;;;; unification.  MACROEXPAND-1 of any rule gives readable code
;;;; (test/test-tcb.lisp checks the expansion shape).
;;;;
;;;; Premise forms (each is one algorithmic judgment):
;;;;   (infer E => V)            V := the inferred type of E           Γ ⊢ E : V
;;;;   (sort-of E => V)          V := u, where whnf(type of E) = Sort u Γ ⊢ E : Sort V
;;;;   (pi-of E => (N D B))      whnf(type of E) = Π N:D. B            Γ ⊢ E : Π N:D.B
;;;;   (conv E1 E2)              E1 and E2 are definitionally equal    Γ ⊢ E1 ≡ E2
;;;;   (fresh (V T) named N)     V := new local of type T              Γ, V:T
;;;;   (fresh (V T X) named N)   V := new local of type T, value X     Γ, V:T:=X
;;;;   (where V E)               V := E (a computed term, no judgment)
;;;;   (side-condition F "fmt" args...)  F must be true, else REJECT
;;;; Every premise failure signals KERNEL-REJECTION (or a more specific
;;;; condition).  No premise can fail silently.

(in-package #:lean4lisp.kernel)

(defstruct (rule-info (:copier nil))
  (name nil :read-only t)
  (kind nil :read-only t)
  (judgment "" :read-only t)
  (premises nil :read-only t)
  (spec "" :read-only t)
  (doc "" :read-only t)
  (source "" :read-only t))

(defvar *rule-registry* (make-hash-table :test 'eq)
  "Rule name -> RULE-INFO.  Source of the generated traceability table.")

(defun register-rule (&key name kind judgment premises spec doc source)
  (setf (gethash name *rule-registry*)
        (make-rule-info :name name :kind kind :judgment judgment
                        :premises premises :spec spec :doc (or doc "")
                        :source (or source ""))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %source-file ()
    "The file being compiled, for the traceability table."
    (let ((p (or *compile-file-truename* *load-truename*)))
      (if p (file-namestring p) ""))))

(defun list-rules ()
  (let ((rules '()))
    (maphash (lambda (k v) (declare (ignore k)) (push v rules)) *rule-registry*)
    (cl:sort rules #'string< :key (lambda (r) (symbol-name (rule-info-name r))))))

(defmacro with-rule ((name) &body body)
  "Run BODY with NAME on the diagnostic rule stack.  [PERF] The stack is
pushed and popped with UNWIND-PROTECT, not bound with LET: a dynamic binding
uses SBCL's binding stack (1 MiB for each thread), which deep checks would
exhaust long before the 1 GiB control stack (ADR-021).  The value seen by
BODY, and the value after any exit, are those of the LET form."
  (let ((saved (gensym "SAVED")))
    `(let ((,saved *current-rules*))
       (setf *current-rules* (cons ',name ,saved))
       (unwind-protect (progn ,@body)
         (setf *current-rules* ,saved)))))

(defmacro defrule-doc (name &key kind judgment spec doc)
  "Register a rule that is implemented by ordinary code (reduction and
conversion rules).  The implementation uses (WITH-RULE (NAME) ...)."
  `(register-rule :name ',name :kind ,kind :judgment ,judgment
                  :premises nil :spec ,spec :doc ,doc :source ,(%source-file)))

;;; Pattern heads for :FORM.  Each entry: (head type . accessors).
(defparameter *rule-patterns*
  '((sort  sort  sort-level)
    (const const const-name const-levels)
    (fvar  fvar  fvar-name fvar-type)
    (app   app   app-fn app-arg)
    (lam   lam   binder-name binder-type binder-body)
    (pi    pi    binder-name binder-type binder-body)
    (let   let-expr let-name let-type let-value let-body)
    (nat-lit nat-lit nat-lit-value)
    (str-lit str-lit str-lit-value)
    (byte-array-lit byte-array-lit byte-array-lit-value)
    (proj  proj  proj-struct-name proj-index proj-struct)))

(defun %premise-binding (p)
  "Translate one premise form into a list of LET* bindings."
  (flet ((sym (x) (and (symbolp x) (string= (symbol-name x) "=>"))))
    (destructuring-bind (op &rest args) p
      (ecase (intern (symbol-name op) '#:keyword)
        (:infer (destructuring-bind (e arrow v) args
                  (assert (sym arrow)) `((,v (infer-type ,e)))))
        (:sort-of (destructuring-bind (e arrow v) args
                    (assert (sym arrow)) `((,v (ensure-sort (infer-type ,e))))))
        (:pi-of (destructuring-bind (e arrow (n d b)) args
                  (assert (sym arrow))
                  (let ((tmp (gensym "PI")))
                    `((,tmp (ensure-pi (infer-type ,e)))
                      (,n (binder-name ,tmp))
                      (,d (binder-type ,tmp))
                      (,b (binder-body ,tmp))))))
        (:conv (destructuring-bind (a b) args
                 `((,(gensym "CONV") (ensure-defeq ,a ,b)))))
        (:fresh (destructuring-bind ((v ty &optional (val nil val-p)) named n) args
                  (assert (string= (symbol-name named) "NAMED"))
                  (if val-p
                      `((,v (fresh-local ,n ,ty ,val)))
                      `((,v (fresh-local ,n ,ty))))))
        (:where (destructuring-bind (v e) args `((,v ,e))))
        (:side-condition (destructuring-bind (form fmt &rest fargs) args
                           `((,(gensym "SIDE") (unless ,form (reject ,fmt ,@fargs))))))))))

(defmacro defrule (name (&key kind form judgment spec doc) &key premises conclusion)
  "Define an inference rule.  See the file header for the notation."
  (let* ((entry (assoc (first form) *rule-patterns* :test #'string=
                       :key #'symbol-name))
         (vars (rest form))
         (e (gensym "E"))
         (bindings (mapcan #'%premise-binding premises))
         (fn (intern (format nil "RULE/~A" (symbol-name name)))))
    (unless entry (error "DEFRULE ~S: unknown form head ~S" name (first form)))
    (unless (= (length vars) (length (cddr entry)))
      (error "DEFRULE ~S: form ~S needs ~D variables" name form (length (cddr entry))))
    `(progn
       (register-rule :name ',name :kind ,kind :judgment ,judgment
                      :premises ',premises :spec ,spec :doc ,doc :source ,(%source-file))
       (defun ,fn (,e)
         ,(format nil "Inference rule ~A.~%~A" name judgment)
         (with-rule (,name)
           (let ,(mapcar (lambda (v acc) `(,v (,acc ,e))) vars (cddr entry))
             (declare (ignorable ,@vars))
             (let* ,bindings
               (declare (ignorable ,@(mapcar #'first bindings)))
               ,conclusion))))
       ',fn)))
