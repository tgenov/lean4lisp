;;;; scripts/build-exe.lisp -- build the standalone executable build/lean4lisp.
(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp")
(ensure-directories-exist "build/")
(sb-ext:save-lisp-and-die "build/lean4lisp"
                          :executable t
                          :toplevel (lambda () (uiop:symbol-call :lean4lisp :toplevel))
                          :save-runtime-options t)
