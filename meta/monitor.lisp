;;;; meta/monitor.lisp -- executable contract monitor weaver for KC programs.
;;;;
;;;; Weaves pre- and post-condition KC predicates into a transformed copy of
;;;; a KC program (never modifying kernel/*.kc).  A violated contract aborts
;;;; with (ContractViolation) and a diagnostic tag "<fn>:pre" or "<fn>:post".

(in-package #:lean4lisp.meta)

(defparameter *contract-fault-data*
  "(data ContractFault (ContractViolation))"
  "Datatype added to contract-monitored KC programs.")

(defun parse-kc-predicate (prog text scope-names)
  "Parse, desugar, and statically check a single KC expression TEXT in PROG
with bound variable names SCOPE-NAMES (list of strings)."
  (let ((forms (lean4lisp.kc::read-source text)))
    (unless (= (length forms) 1)
      (error "Expected a single KC predicate expression, got ~D forms: ~S"
             (length forms) text))
    (let ((scope (mapcar #'lean4lisp.kc:kc-sym scope-names)))
      (lean4lisp.kc::check-expr prog (lean4lisp.kc::desugar (first forms)) scope))))

(defun kc-string-ast (s)
  "Build the KC core AST for string literal S (a Cons/Nil list of char codes)."
  (reduce (lambda (ch acc)
            (list :con (lean4lisp.kc:kc-sym "Cons")
                  (list :int (char-code ch))
                  acc))
          s
          :from-end t
          :initial-value (list :con (lean4lisp.kc:kc-sym "Nil"))))

(defun wrap-with-contract (prog fn-info &key pre post)
  "Return a rewritten KC core AST for FN-INFO's body wrapped with optional
PRE and POST KC predicate strings.  POST may refer to 'result' in addition
to FN-INFO's parameters."
  (let* ((name (fn-info-name fn-info))
         (params (fn-info-params fn-info))
         (body (fn-info-body fn-info))
         (true-sym (lean4lisp.kc:kc-sym "True"))
         (viol-sym (lean4lisp.kc:kc-sym "ContractViolation"))
         (res-sym (lean4lisp.kc:kc-sym "result")))
    ;; Wrap postcondition first around body
    (let ((with-post
            (if post
                (let ((post-ast (parse-kc-predicate prog post (cons "result" params))))
                  (list :let res-sym body
                        (list :match post-ast
                              (list true-sym nil (list :var res-sym))
                              (list :default
                                    (list :abort
                                          (list :con viol-sym)
                                          (kc-string-ast (format nil "~A:post" name)))))))
                body)))
      ;; Wrap precondition outside
      (if pre
          (let ((pre-ast (parse-kc-predicate prog pre params)))
            (list :match pre-ast
                  (list true-sym nil with-post)
                  (list :default
                        (list :abort
                              (list :con viol-sym)
                              (kc-string-ast (format nil "~A:pre" name))))))
          with-post))))

(defun weave-contract-monitors (model monitor-specs
                                &key (kc-paths (lean4lisp:kc-kernel-pathnames)))
  "Produce a standalone KC source string from MODEL with contract monitors
woven into the functions named in MONITOR-SPECS.
Each element of MONITOR-SPECS is (fn-name &key pre post)."
  (let ((prog (meta-model-program model))
        (fns (meta-model-functions model))
        (overrides (make-hash-table :test 'equal)))
    (dolist (spec monitor-specs)
      (destructuring-bind (fn-name &key pre post) spec
        (let ((info (gethash fn-name fns)))
          (unless info
            (error "weave-contract-monitors: unknown KC function ~A" fn-name))
          (setf (gethash fn-name overrides)
                (wrap-with-contract prog info :pre pre :post post)))))
    (kc-program->source model
                        :kc-paths kc-paths
                        :extra-data (list *contract-fault-data*)
                        :body-overrides overrides)))

(defparameter *kernel-invariant-monitors*
  '(("infer"
     :post "(bvars-below? result 0)")
    ("instantiate"
     :pre "(bvars-below? v 0)"))
  "Sample executable invariant monitors for kernel/*.kc (ENC-2).")
