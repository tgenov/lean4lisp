;;;; scripts/test.lisp -- build and run the test suite.  Exit 0 iff all pass.
;;;; Usage: sbcl --script scripts/test.lisp
(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/test")
  (serious-condition (c)
    (format t "BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))
(sb-ext:exit :code (if (uiop:symbol-call :lean4lisp :call-with-large-stack
                                          (lambda () (uiop:symbol-call :lean4lisp.test :run-all-tests)))
                       0 1))
