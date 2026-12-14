;;;; scripts/meta-audit.lisp -- run the Phase 1 KC meta-theory auditor.
;;;; Usage: sbcl --script scripts/meta-audit.lisp

(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/meta")
  (serious-condition (c)
    (format t "META BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))

(let* ((model (uiop:symbol-call :lean4lisp.meta :load-meta-model))
       (report (uiop:symbol-call :lean4lisp.meta :audit-meta-model model))
       (errors (uiop:symbol-call :lean4lisp.meta :audit-report-obligation-errors report))
       (gaps (uiop:symbol-call :lean4lisp.meta :audit-report-cross-obligation-gaps report))
       (missing (uiop:symbol-call :lean4lisp.meta :audit-report-missing-uses report))
       (unused (uiop:symbol-call :lean4lisp.meta :audit-report-unused-uses report))
       (unknown (uiop:symbol-call :lean4lisp.meta :audit-report-unknown-uses report)))
  (uiop:symbol-call :lean4lisp.meta :print-audit-report report)
  (sb-ext:exit :code (if (and (null errors) (null gaps) (null missing) (null unused) (null unknown))
                         0 1)))
