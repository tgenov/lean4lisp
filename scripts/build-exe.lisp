;;;; scripts/build-exe.lisp -- build the standalone executable build/lean4lisp.
(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp")
;; Load and compile the KC kernel (kernel/*.kc) now, so the image contains it
;; and a run does not depend on the working directory.
(uiop:symbol-call :lean4lisp :kc-prepare-kernel)
(ensure-directories-exist "build/")
(sb-ext:save-lisp-and-die "build/lean4lisp"
                          :executable t
                          :toplevel (lambda () (uiop:symbol-call :lean4lisp :toplevel))
                          :save-runtime-options t)
