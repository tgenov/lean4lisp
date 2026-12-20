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
    :doc "Disable K-like singleton iota reduction on non-constructor major premises (SPEC §5.1 R-IOTA-K)."
    :overrides '(("k-major" "major")))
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
    :overrides '(("natop-step" "(None)")))
   (make-kernel-variant
    :name "no-quot-reduce"
    :doc "Disable computational Quot.lift / Quot.ind beta reduction (SPEC §5.1 R-QUOT)."
    :overrides '(("quot-step" "(None)")))
   (make-kernel-variant
    :name "no-impredicative-prop"
    :doc "Disable impredicative Prop quantification (IMax -> Max) and impredicative Prop inductive fields (Phase 3)."
    :overrides '(("infer-pi"
                  "(let* ((u (ensure-sort s (infer s d)))
                          (k (scope-depth s))
                          (inner (scope-push s (LocalDecl d)))
                          (v (ensure-sort inner (infer inner (open-body b k)))))
                     (Sort (Max u v)))")
                 ("check-kind"
                  "(match kind
                     ((AxiomK) (ensure-sort s (infer s type)))
                     ((DefK) (check-typed-value s type value))
                     ((OpaqueK) (check-typed-value s type value))
                     ((ThmK) (check-typed-value s type value)))")
                 ("ctor-fields"
                  "(match ty
                     ((Pi d b)
                      (match blk
                        ((Block us p names pctx lvl types ctors)
                         (let* ((sl (ensure-sort s (infer s d)))
                                (univ (if (level<= sl lvl)
                                          (True)
                                          (abort (Reject) \"a constructor field is in a universe that is too large\")))
                                (pos (positivity s blk d 0))
                                (k (scope-depth s)))
                           (ctor-fields (scope-push s (LocalDecl d)) blk (open-body b k)
                                        (Cons sl lvls) (Cons pos poss))))))
                     (_ (Fields s ty (reverse lvls) (reverse poss))))")
                 ("?ctor-fields-for"
                  "(match ty
                     ((Pi d b)
                      (match blk
                        ((Block us p names pctx lvl types ctors)
                         (let* ((sl (ensure-sort s (infer s d)))
                                (univ (if (level<= sl lvl)
                                          (True)
                                          (abort (Reject) \"a constructor field is in a universe that is too large\")))
                                (pos (positivity s blk d 0))
                                (k (scope-depth s)))
                           (ctor-fields-for (scope-push s (LocalDecl d)) blk (False) (open-body b k)
                                            (Cons sl lvls) (Cons pos poss))))))
                     (_ (Fields s ty (reverse lvls) (reverse poss))))")))
   (make-kernel-variant
    :name "no-prop-singleton-elim"
    :doc "Disable large elimination from 1-constructor Prop subsingletons (Eq/Acc/True/And) into non-Prop Sort u (Phase 3)."
    :overrides '(("self-check" "(True)")
                 ("infer-const"
                  "(match (env-lookup (scope-env s) c)
                     ((None) (abort (Reject) \"unknown constant\"))
                     ((Some info)
                      (let us (constant-uparams info)
                        (cond
                          ((not (= (length ls) (length us)))
                           (abort (Reject) \"wrong number of universe levels\"))
                          ((not (all? (lambda (l) (well-scoped? s l)) ls))
                           (abort (Reject) \"universe levels use an undeclared parameter\"))
                          (else
                           (let ok-elim
                             (match (constant-kind info)
                               ((RecK induct np ni nmot nmin rules kflag)
                                (match (env-lookup (scope-env s) induct)
                                  ((Some iinfo)
                                   (match (constant-kind iinfo)
                                     ((InductiveK ip ini iall ictors irec irefl ilvl)
                                      (let ius (constant-uparams iinfo)
                                        (match ls
                                          ((Cons lelim lrest)
                                           (if (and (= (length ls) (+ 1 (length ius)))
                                                    (and (match ictors
                                                           ((Cons c0 cmore) (equal cmore (Nil)))
                                                           (_ (False)))
                                                         (and (level-equiv (level-instantiate ilvl (zip-pairs ius lrest)) (Zero))
                                                              (not (level-equiv lelim (Zero))))))
                                               (abort (Reject) \"large elimination from Prop singleton into Type disabled\")
                                               (True)))
                                          (_ (True)))))
                                     (_ (True))))
                                  (_ (True))))
                               (_ (True)))
                             (seq ok-elim (instantiate-levels (constant-type info) (zip-pairs us ls)))))))))")))
   ;; Composite target-assistant kernels for `lean4lisp port-plan` (Product Phase 2 & 3):
   (make-kernel-variant
    :name "profile-hott"
    :doc "Univalent / HoTT / Cubical Agda conversion profile (no R-IOTA-K, no C-PROOF-IRREL)."
    :overrides '(("k-major" "major")
                 ("proof-irrel?" "(False)")))
   (make-kernel-variant
    :name "profile-rocq"
    :doc "Rocq (Coq) conversion profile (no C-PROOF-IRREL, no R-IOTA-K, no C-UNIT, no R-QUOT)."
    :overrides '(("proof-irrel?" "(False)")
                 ("k-major" "major")
                 ("unit-like?" "(False)")
                 ("quot-step" "(None)")))
   (make-kernel-variant
    :name "profile-agda"
    :doc "Predicative Agda conversion profile (no R-IOTA-K, no C-PROOF-IRREL, no impredicative Prop, no R-QUOT)."
    :overrides '(("k-major" "major")
                 ("proof-irrel?" "(False)")
                 ("quot-step" "(None)")
                 ("infer-pi"
                  "(let* ((u (ensure-sort s (infer s d)))
                          (k (scope-depth s))
                          (inner (scope-push s (LocalDecl d)))
                          (v (ensure-sort inner (infer inner (open-body b k)))))
                     (Sort (Max u v)))")
                 ("check-kind"
                  "(match kind
                     ((AxiomK) (ensure-sort s (infer s type)))
                     ((DefK) (check-typed-value s type value))
                     ((OpaqueK) (check-typed-value s type value))
                     ((ThmK) (check-typed-value s type value)))")
                 ("ctor-fields"
                  "(match ty
                     ((Pi d b)
                      (match blk
                        ((Block us p names pctx lvl types ctors)
                         (let* ((sl (ensure-sort s (infer s d)))
                                (univ (if (level<= sl lvl)
                                          (True)
                                          (abort (Reject) \"a constructor field is in a universe that is too large\")))
                                (pos (positivity s blk d 0))
                                (k (scope-depth s)))
                           (ctor-fields (scope-push s (LocalDecl d)) blk (open-body b k)
                                        (Cons sl lvls) (Cons pos poss))))))
                     (_ (Fields s ty (reverse lvls) (reverse poss))))")
                 ("?ctor-fields-for"
                  "(match ty
                     ((Pi d b)
                      (match blk
                        ((Block us p names pctx lvl types ctors)
                         (let* ((sl (ensure-sort s (infer s d)))
                                (univ (if (level<= sl lvl)
                                          (True)
                                          (abort (Reject) \"a constructor field is in a universe that is too large\")))
                                (pos (positivity s blk d 0))
                                (k (scope-depth s)))
                           (ctor-fields-for (scope-push s (LocalDecl d)) blk (False) (open-body b k)
                                            (Cons sl lvls) (Cons pos poss))))))
                     (_ (Fields s ty (reverse lvls) (reverse poss))))")))
   (make-kernel-variant
    :name "profile-pure-mltt"
    :doc "Pure intentional Martin-Lof Type Theory (no proof-irrel, K-iota, fun/struct/unit eta, R-NATOP, or R-QUOT)."
    :overrides '(("proof-irrel?" "(False)")
                 ("k-major" "major")
                 ("eta?" "(False)")
                 ("eta-struct?" "(False)")
                 ("eta-major" "major")
                 ("unit-like?" "(False)")
                 ("natop-step" "(None)")
                 ("quot-step" "(None)"))))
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
      (destructuring-bind (raw-name expr-str) ov
        (let* ((opt-p (and (plusp (length raw-name)) (char= (char raw-name 0) #\?)))
               (fn-name (if opt-p (subseq raw-name 1) raw-name))
               (info (gethash fn-name fns)))
          (cond
            (info
             (setf (gethash fn-name overrides)
                   (parse-kc-predicate prog expr-str (fn-info-params info))))
            ((not opt-p)
             (error "emit-variant-program (~A): unknown KC function ~A"
                    (kernel-variant-name variant) fn-name))))))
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
