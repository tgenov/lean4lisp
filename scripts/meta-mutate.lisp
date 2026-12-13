;;;; scripts/meta-mutate.lisp -- list AST-level soundness mutants for KC functions.
;;;; Usage: sbcl --script scripts/meta-mutate.lisp [fn1 fn2 ...]

(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/meta")
  (serious-condition (c)
    (format t "META BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))

(let* ((argv (rest sb-ext:*posix-argv*))
       (targets (or argv '("infer-sort" "infer-const" "ensure-sort" "ensure-pi" "ensure-defeq")))
       (model (uiop:symbol-call :lean4lisp.meta :load-meta-model))
       (muts (uiop:symbol-call :lean4lisp.meta :generate-ast-mutants model targets)))
  (format t "=== KC AST Mutants (~D sites across ~{~A~^, ~}) ===~%"
          (length muts) targets)
  (dolist (m muts)
    (format t "  ~26A  ~12A  ~A~%"
            (uiop:symbol-call :lean4lisp.meta :kc-mutant-id m)
            (uiop:symbol-call :lean4lisp.meta :kc-mutant-kind m)
            (uiop:symbol-call :lean4lisp.meta :kc-mutant-description m))))
(sb-ext:exit :code 0)
