;;;; scripts/meta-trace.lisp -- profile KC function calls and SPEC rule coverage.
;;;; Usage: sbcl --script scripts/meta-trace.lisp [FN [ARGS]]

(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/meta")
  (serious-condition (c)
    (format t "META BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))

(let* ((argv (rest sb-ext:*posix-argv*))
       (fn-name (or (first argv) "level<="))
       (args-text (or (second argv)
                      "(IMax (Param (Str (Anon) \"u\")) (Param (Str (Anon) \"v\"))) (Max (Param (Str (Anon) \"u\")) (Param (Str (Anon) \"v\")))"))
       (paths (lean4lisp:kc-kernel-pathnames))
       (model (uiop:symbol-call :lean4lisp.meta :load-meta-model))
       (traced (uiop:symbol-call :lean4lisp.meta :kc-compile-traced paths))
       (args (lean4lisp.kc:kc-parse-values (lean4lisp.kc::cprog-table traced) args-text)))
  (multiple-value-bind (res fuel report)
      (uiop:symbol-call :lean4lisp.meta :kc-traced-run traced fn-name args :model model)
    (format t "Call:   (~A ~A)~%" fn-name args-text)
    (format t "Result: ~A  (fuel: ~D)~%~%" (lean4lisp.kc:kc-result-string res) fuel)
    (uiop:symbol-call :lean4lisp.meta :print-trace-report report)))
(sb-ext:exit :code 0)
