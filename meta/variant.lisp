;;;; meta/variant.lisp -- Phase 5: parametric kernel variant generator.
;;;;
;;;; Expresses type-theory rule toggles or experimental extensions as small
;;;; S-expression overlays on kernel/*.kc, emits standalone variant KC source,
;;;; and compares verdicts differentially against the canonical kernel.

(in-package #:lean4lisp.meta)

(defstruct kernel-variant
  (name "" :type string)
  (doc "" :type string)
  (overrides nil :type list)       ; list of (fn-name kc-expr-string)
  (extra-data nil :type list)      ; list of raw "(data ...)" strings
  (extra-defs nil :type list))     ; list of raw "(define ...)" strings

(defparameter *standard-variants*
  (list
   (make-kernel-variant
    :name "no-proof-irrel"
    :doc "Disable proof irrelevance in defeq (SPEC §6.4 C-PROOF-IRREL)."
    :overrides '(("proof-irrel?" "(False)")))
   (make-kernel-variant
    :name "no-eta"
    :doc "Disable function eta expansion in defeq (SPEC §6.3 C-ETA)."
    :overrides '(("eta?" "(False)")))
   (make-kernel-variant
    :name "no-k-iota"
    :doc "Disable K-like inductive elimination flag (SPEC §7.7 I-K)."
    :overrides '(("k-like?" "(False)")))
   (make-kernel-variant
    :name "no-struct-eta"
    :doc "Disable structure eta in defeq and iota major expansion (SPEC §6.3 C-ETA-STRUCT, §5.1 R-IOTA-ETA)."
    :overrides '(("eta-struct?" "(False)")
                 ("eta-major" "major")))
   (make-kernel-variant
    :name "no-unit-eta"
    :doc "Disable zero-field unit-like structure uniqueness in defeq (SPEC §6.3 C-UNIT)."
    :overrides '(("unit-like?" "(False)")))
   (make-kernel-variant
    :name "no-natop"
    :doc "Disable hardware Nat.* literal reduction, forcing pure unary Nat.rec iota (SPEC §5.3 R-NATOP)."
    :overrides '(("natop-step" "(None)"))))
  "Built-in type-theory variant overlays for differential experimentation and foundational census (OP-7).")

(defun find-standard-variant (name)
  (find name *standard-variants* :key #'kernel-variant-name :test #'string=))

(defun emit-variant-program (model variant &key (kc-paths (lean4lisp:kc-kernel-pathnames)))
  "Apply KERNEL-VARIANT overlay to MODEL and emit a standalone KC source string.
Every override expression is parsed and statically checked in the target
function's parameter scope."
  (let ((prog (meta-model-program model))
        (fns (meta-model-functions model))
        (overrides (make-hash-table :test 'equal)))
    (dolist (ov (kernel-variant-overrides variant))
      (destructuring-bind (fn-name expr-str) ov
        (let ((info (gethash fn-name fns)))
          (unless info
            (error "emit-variant-program (~A): unknown KC function ~A"
                   (kernel-variant-name variant) fn-name))
          (setf (gethash fn-name overrides)
                (parse-kc-predicate prog expr-str (fn-info-params info))))))
    (let ((base (kc-program->source model
                                    :kc-paths kc-paths
                                    :extra-data (kernel-variant-extra-data variant)
                                    :body-overrides overrides)))
      (if (kernel-variant-extra-defs variant)
          (format nil "~A~%~{~A~%~}" base (kernel-variant-extra-defs variant))
          base))))

(defun diff-variant-against-baseline (model variant fn-name args-text
                                      &key (kc-paths (lean4lisp:kc-kernel-pathnames))
                                           (fuel lean4lisp.kc:*default-fuel*))
  "Run both the canonical KC kernel and VARIANT on (FN-NAME ARGS-TEXT).
Returns (values baseline-result variant-result equal-p)."
  (let ((var-src (emit-variant-program model variant :kc-paths kc-paths))
        (base-res (lean4lisp.kc:kc-run-text kc-paths fn-name args-text :fuel fuel)))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string var-src out)
      (finish-output out)
      (let ((var-res (lean4lisp.kc:kc-run-text (list (namestring path))
                                               fn-name args-text :fuel fuel)))
        (values base-res var-res (string= base-res var-res))))))
