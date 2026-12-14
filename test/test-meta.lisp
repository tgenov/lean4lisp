;;;; test-meta.lisp -- tests for lean4lisp/meta (Phase 1 static meta-auditor).

(in-package #:lean4lisp.test)

(deftest meta-loads-kc-kernel ()
  (let* ((model (lean4lisp.meta:load-meta-model))
         (fns (lean4lisp.meta:meta-model-functions model))
         (obs (lean4lisp.meta:meta-model-obligations model)))
    (check (> (hash-table-count fns) 400)
           "expected >400 KC functions, got ~D" (hash-table-count fns))
    (check (>= (length obs) 20)
           "expected >=20 obligations, got ~D" (length obs))
    (let ((inf (gethash "infer" fns)))
      (check (not (null inf)) "infer should be in meta-model")
      (check (string= (lean4lisp.meta:fn-info-file inf) "infer.kc"))
      (check (member "infer-in" (lean4lisp.meta:fn-info-callees inf) :test #'string=))
      (check (member "scope-truncate" (lean4lisp.meta:fn-info-callees inf) :test #'string=))
      (check (member "fvar-bound" (lean4lisp.meta:fn-info-callees inf) :test #'string=)))))

(deftest meta-obligations-valid-dag ()
  (let* ((model (lean4lisp.meta:load-meta-model))
         (report (lean4lisp.meta:audit-meta-model model))
         (errors (lean4lisp.meta:audit-report-obligation-errors report))
         (order (lean4lisp.meta:audit-report-obligation-order report))
         (obs (lean4lisp.meta:meta-model-obligations model)))
    (check (null errors) "unexpected obligation errors: ~S" errors)
    (check (null (lean4lisp.meta:audit-report-cross-obligation-gaps report))
           "unexpected cross-obligation gaps: ~S"
           (lean4lisp.meta:audit-report-cross-obligation-gaps report))
    (check (null (lean4lisp.meta:audit-report-missing-uses report))
           "missing CONTRACT uses: ~S"
           (lean4lisp.meta:audit-report-missing-uses report))
    (check (null (lean4lisp.meta:audit-report-unused-uses report))
           "unused CONTRACT uses: ~S"
           (lean4lisp.meta:audit-report-unused-uses report))
    (check (null (lean4lisp.meta:audit-report-unknown-uses report))
           "unknown CONTRACT uses: ~S"
           (lean4lisp.meta:audit-report-unknown-uses report))
    (check (= (length order) (length obs))
           "order length ~D != obligation count ~D" (length order) (length obs))
    ;; Every dependency must precede every dependent in bottom-up order.
    (dolist (ob obs)
      (let ((pos (position (lean4lisp.meta:obligation-id ob) order :test #'string=)))
        (check (not (null pos)) "~A missing from order" (lean4lisp.meta:obligation-id ob))
        (dolist (dep (lean4lisp.meta:obligation-depends ob))
          (let ((dpos (position dep order :test #'string=)))
            (check (< dpos pos)
                   "dependency ~A (pos ~D) must precede ~A (pos ~D)"
                   dep dpos (lean4lisp.meta:obligation-id ob) pos)))))))

(deftest meta-sccs-find-known-recursion ()
  (let* ((model (lean4lisp.meta:load-meta-model))
         (sccs (lean4lisp.meta:find-sccs (lean4lisp.meta:meta-model-functions model))))
    ;; Mutual recursion: instantiate-at <-> instantiate-at-node
    (check (some (lambda (c)
                   (and (member "instantiate-at" c :test #'string=)
                        (member "instantiate-at-node" c :test #'string=)))
                 sccs)
           "expected instantiate-at / instantiate-at-node SCC")
    ;; Mutual recursion: infer / whnf / defeq core
    (check (some (lambda (c)
                   (and (member "infer" c :test #'string=)
                        (member "whnf" c :test #'string=)
                        (member "defeq" c :test #'string=)))
                 sccs)
           "expected infer/whnf/defeq mutual SCC")
    ;; Self-recursion: tree-lookup
    (check (some (lambda (c) (equal c '("tree-lookup"))) sccs)
           "expected self-recursive SCC for tree-lookup")))

(deftest meta-dag-cycle-detection ()
  (let ((cyclic (list (lean4lisp.meta::make-obligation :id "A" :depends '("B"))
                      (lean4lisp.meta::make-obligation :id "B" :depends '("A")))))
    (multiple-value-bind (order err)
        (lean4lisp.meta:topological-sort-obligations cyclic)
      (declare (ignore order))
      (check (and (stringp err) (search "Cycle" err))
             "expected cycle error, got ~S" err))))

(deftest meta-zero-tcb-isolation ()
  ;; Trusted systems must never depend on lean4lisp/meta.
  (dolist (sys-name '("lean4lisp/kernel" "lean4lisp/kc" "lean4lisp"))
    (let* ((sys (asdf:find-system sys-name))
           (deps (asdf:system-depends-on sys)))
      (check (not (member "lean4lisp/meta" deps :test #'string-equal))
             "trusted system ~A must not depend on lean4lisp/meta" sys-name))))

;;; ------------------------------------------------------------------
;;; Phase 2: AST rewriter, contract monitor weaver, tracer, mutator

(deftest meta-rewrite-roundtrip-kc-kernel ()
  ;; Emitting the full 514-function KC kernel from its parsed core AST must
  ;; reload cleanly through kc-load-program and preserve behaviour.
  (let* ((model (lean4lisp.meta:load-meta-model))
         (src (lean4lisp.meta:kc-program->source model)))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string src out)
      (finish-output out)
      (let ((res (lean4lisp.kc:kc-run-text
                  (list (namestring path))
                  "level<="
                  "(Zero) (Succ (Zero))")))
        (check (string= res "(value (True))")
               "round-tripped kernel level<= gave ~A" res)))))

(deftest meta-contract-monitor-passes-and-catches-violation ()
  (let ((prog-src "(define (dec x) (- x 1))"))
    (uiop:with-temporary-file (:pathname in-path :type "kc" :stream in-out)
      (write-string prog-src in-out)
      (finish-output in-out)
      (let* ((kc-paths (list (namestring in-path)))
             (model (lean4lisp.meta:load-meta-model :kc-paths kc-paths :theory-paths nil))
             (woven (lean4lisp.meta:weave-contract-monitors
                     model
                     '(("dec" :pre "(< 0 x)" :post "(< 0 result)"))
                     :kc-paths kc-paths)))
        (uiop:with-temporary-file (:pathname out-path :type "kc" :stream out-s)
          (write-string woven out-s)
          (finish-output out-s)
          (let ((p (list (namestring out-path))))
            ;; Valid: x=5 -> result=4 (both > 0)
            (check (string= (lean4lisp.kc:kc-run-text p "dec" "5") "(value 4)"))
            ;; Precondition violation: x=0
            (let ((pre-res (lean4lisp.kc:kc-run-text p "dec" "0")))
              (check (search "(abort (ContractViolation)" pre-res)
                     "expected pre ContractViolation, got ~A" pre-res))
            ;; Postcondition violation: x=1 -> result=0 (not > 0)
            (let ((post-res (lean4lisp.kc:kc-run-text p "dec" "1")))
              (check (search "(abort (ContractViolation)" post-res)
                     "expected post ContractViolation, got ~A" post-res)))))))
  ;; Also verify weaving *kernel-invariant-monitors* into the full KC kernel
  ;; produces a statically valid KC program.
  (let* ((model (lean4lisp.meta:load-meta-model))
         (woven (lean4lisp.meta:weave-contract-monitors
                 model lean4lisp.meta:*kernel-invariant-monitors*)))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string woven out)
      (finish-output out)
      (let ((prog (lean4lisp.kc:kc-load-program (list (namestring path)))))
        (check (not (null (gethash (lean4lisp.kc:kc-sym "infer") prog)))
               "woven kernel should load cleanly")))))

(deftest meta-traced-run-counts-and-rules ()
  (let* ((kc-paths (mapcar (lambda (f)
                             (namestring (asdf:system-relative-pathname
                                          "lean4lisp" (format nil "kernel/~A.kc" f))))
                           '("name" "level")))
         (model (lean4lisp.meta:load-meta-model :kc-paths kc-paths :theory-paths nil))
         (traced (lean4lisp.meta:kc-compile-traced kc-paths))
         (args (lean4lisp.kc:kc-parse-values
                (lean4lisp.kc::cprog-table traced)
                "(Zero) (Succ (Zero))")))
    (multiple-value-bind (res fuel report)
        (lean4lisp.meta:kc-traced-run traced "level<=" args
                                      :model model :record-events t)
      (declare (ignore fuel))
      (check (string= (lean4lisp.kc:kc-result-string res) "(value (True))")
             "traced level<= gave ~A" (lean4lisp.kc:kc-result-string res))
      (check (>= (gethash "level<=" (lean4lisp.meta:trace-report-call-counts report) 0) 1)
             "expected level<= call count >= 1")
      (check (plusp (hash-table-count (lean4lisp.meta:trace-report-rule-counts report)))
             "expected non-empty SPEC rule counts")
      (let* ((events (lean4lisp.meta:trace-report-events report))
             (enters (count :enter events :key #'first))
             (exits (count :exit events :key #'first)))
        (check (and (plusp enters) (= enters exits))
               "expected balanced enter/exit events, got ~D/~D" enters exits)))))

(deftest meta-ast-mutator-kills-guard-drop ()
  ;; 1. On the real KC kernel, infer-sort has a well-scoped? guard whose drop
  ;; must be discovered as a :guard-drop mutant.
  (let* ((model (lean4lisp.meta:load-meta-model))
         (muts (lean4lisp.meta:generate-ast-mutants model "infer-sort")))
    (check (some (lambda (m) (eq (lean4lisp.meta:kc-mutant-kind m) :guard-drop)) muts)
           "expected :guard-drop mutant in infer-sort, got ~S"
           (mapcar #'lean4lisp.meta:kc-mutant-kind muts)))
  ;; 2. End-to-end mutant kill test on a small guarded KC function.
  (let ((src "(data Err (Bad)) (define (pos x) (if (< 0 x) x (abort (Bad) x)))"))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string src out)
      (finish-output out)
      (let* ((kc-paths (list (namestring path)))
             (model (lean4lisp.meta:load-meta-model :kc-paths kc-paths :theory-paths nil))
             (muts (lean4lisp.meta:generate-ast-mutants model "pos"))
             (guard-mut (find :guard-drop muts :key #'lean4lisp.meta:kc-mutant-kind)))
        (check (not (null guard-mut)) "expected a :guard-drop mutant")
        (let ((verdict (lean4lisp.meta:test-mutant
                        model guard-mut
                        (lambda (mpath)
                          ;; Oracle: (pos -1) MUST abort with (Bad)
                          (search "(abort (Bad)"
                                  (lean4lisp.kc:kc-run-text (list mpath) "pos" "-1")))
                        :kc-paths kc-paths)))
          (check (eq verdict :killed)
                 "expected guard-drop mutant to be :killed, got ~S" verdict))))))

;;; ------------------------------------------------------------------
;;; Phase 3: KC -> Lean 4 deep-embedding exporter

(deftest meta-lean-ident-mangling ()
  (check (string= (lean4lisp.meta:lean-ident "level<=") "level_lt_eq"))
  (check (string= (lean4lisp.meta:lean-ident "bvars-below?") "bvars_below_p"))
  (check (string= (lean4lisp.meta:lean-ident "def") "kc_def"))
  ;; Every KC kernel function must map to a distinct Lean 4 identifier.
  (let* ((model (lean4lisp.meta:load-meta-model))
         (fns (lean4lisp.meta:meta-model-functions model))
         (seen (make-hash-table :test 'equal)))
    (maphash (lambda (name info)
               (declare (ignore info))
               (let ((lid (lean4lisp.meta:lean-ident name)))
                 (check (null (gethash lid seen))
                        "Lean ident collision: ~A and ~A both map to ~A"
                        (gethash lid seen) name lid)
                 (setf (gethash lid seen) name)))
             fns)))

(deftest meta-export-lean-vertical-slice ()
  (let* ((model (lean4lisp.meta:load-meta-model))
         (lean (lean4lisp.meta:export-model->lean
                model :files '("name.kc" "level.kc" "expr.kc" "subst.kc"))))
    (dolist (needle '("namespace KC"
                      "inductive Expr where"
                      "partial def eval"
                      "inductive Eval (prog : Prog)"
                      "namespace Lean4Lisp.Kernel"
                      "def fn_level_lt_eq : FnDef"
                      "def fn_instantiate : FnDef"
                      "def prog : Prog :="
                      "namespace Lean4Lisp.Obligations"
                      "structure O_LVL_1_Spec : Prop where"
                      "structure O_LVL_2_Spec : Prop where"
                      "structure O_SUB_1_Spec : Prop where"
                      "structure O_SUB_2_Spec : Prop where"
                      "structure O_SUB_3_Spec : Prop where"))
      (check (search needle lean) "missing ~S in Lean 4 export" needle))
    (check (null (search "structure O_DECL_1_Spec" lean))
           "O_DECL_1_Spec should not be in the level/subst slice")))

(deftest meta-export-lean-full-kernel ()
  (let* ((model (lean4lisp.meta:load-meta-model))
         (lean (lean4lisp.meta:export-model->lean model)))
    (check (> (length lean) 50000) "full kernel Lean export unexpectedly short: ~D" (length lean))
    (check (search "structure O_DECL_1_Spec : Prop where" lean))
    (check (search "def fn_check_declaration : FnDef" lean))))

;;; ------------------------------------------------------------------
;;; Phase 4: Untrusted KC AST optimizer

(deftest meta-optimizer-preserves-semantics-and-folds ()
  ;; 1. Small program: verify inlining + constant/match folding + fewer fuel steps.
  (let ((src "(data Box (MkBox val))
              (define (unbox b) (match b ((MkBox x) x)))
              (define (inc n) (+ n 1))
              (define (compute x) (inc (unbox (MkBox (+ 2 3)))))"))
    (uiop:with-temporary-file (:pathname in-path :type "kc" :stream in-out)
      (write-string src in-out)
      (finish-output in-out)
      (let* ((kc-paths (list (namestring in-path)))
             (model (lean4lisp.meta:load-meta-model :kc-paths kc-paths :theory-paths nil)))
        (multiple-value-bind (opt-src stats)
            (lean4lisp.meta:emit-optimized-program model :kc-paths kc-paths)
          (check (> (lean4lisp.meta:opt-stats-inlined-calls stats) 0)
                 "expected at least 1 inlined call")
          (check (> (lean4lisp.meta:opt-stats-folded-nodes stats) 0)
                 "expected at least 1 folded node")
          (uiop:with-temporary-file (:pathname out-path :type "kc" :stream out-s)
            (write-string opt-src out-s)
            (finish-output out-s)
            (let ((base (lean4lisp.kc:kc-run-text kc-paths "compute" "0"))
                  (opt  (lean4lisp.kc:kc-run-text (list (namestring out-path)) "compute" "0")))
              (check (string= base "(value 6)"))
              (check (string= opt "(value 6)")
                     "optimized compute gave ~A" opt)))))))
  ;; 2. Full 514-function KC kernel: optimize, reload, and compare level<=.
  (let ((model (lean4lisp.meta:load-meta-model)))
    (multiple-value-bind (opt-src stats)
        (lean4lisp.meta:emit-optimized-program model :max-inline-size 8 :rounds 1)
      (check (> (lean4lisp.meta:opt-stats-inlined-calls stats) 50)
             "expected >50 inlined calls in kernel, got ~D"
             (lean4lisp.meta:opt-stats-inlined-calls stats))
      (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
        (write-string opt-src out)
        (finish-output out)
        (let ((res (lean4lisp.kc:kc-run-text
                    (list (namestring path))
                    "level<="
                    "(Max (Param (Str (Anon) \"u\")) (Zero)) (Succ (Param (Str (Anon) \"u\")))")))
          (check (string= res "(value (True))")
                 "optimized kernel level<= gave ~A" res))))))

;;; ------------------------------------------------------------------
;;; Phase 5: Parametric kernel variant generator

(deftest meta-variant-emits-and-diffs ()
  (let ((model (lean4lisp.meta:load-meta-model)))
    ;; Every standard variant must emit a statically valid KC kernel.
    (dolist (v lean4lisp.meta:*standard-variants*)
      (let ((src (lean4lisp.meta:emit-variant-program model v)))
        (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
          (write-string src out)
          (finish-output out)
          (let ((prog (lean4lisp.kc:kc-load-program (list (namestring path)))))
            (check (not (null (gethash (lean4lisp.kc:kc-sym "defeq") prog)))
                   "variant ~A failed to load" (lean4lisp.meta:kernel-variant-name v)))))))
  ;; Differential check on a small custom variant.
  (let ((src "(define (allow-eta) (True)) (define (check-eq) (if (allow-eta) 1 0))"))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string src out)
      (finish-output out)
      (let* ((kc-paths (list (namestring path)))
             (model (lean4lisp.meta:load-meta-model :kc-paths kc-paths :theory-paths nil))
             (variant (lean4lisp.meta:make-kernel-variant
                       :name "no-eta-test"
                       :overrides '(("allow-eta" "(False)")))))
        (multiple-value-bind (base var same-p)
            (lean4lisp.meta:diff-variant-against-baseline
             model variant "check-eq" "" :kc-paths kc-paths)
          (check (string= base "(value 1)"))
          (check (string= var "(value 0)"))
          (check (not same-p)))))))
