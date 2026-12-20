;;;; lean4lisp.asd -- An independent Lean 4 kernel in Common Lisp.
;;;;
;;;; Systems:
;;;;   lean4lisp/kernel  -- the trusted logical core (TCB).
;;;;   lean4lisp         -- kernel + imperative shell (surface reader, JSON and
;;;;                        export readers, KC bridge, verdicts, CLI).  It loads
;;;;                        lean4lisp/kc, so the CLI can run the KC kernel.
;;;;   lean4lisp/kc      -- KC: reference interpreter (kc/ref/interp.lisp) and
;;;;                        the accelerated compiler (kc/compile.lisp and
;;;;                        kc/strategy.lisp, not trusted).
;;;;   lean4lisp/test    -- test suite (not trusted; it is the feedback loop).
;;;;
;;;; No third-party dependencies.  See SOUNDNESS.md, "Trusted computing base".

(defun lean4lisp-safe-compile (thunk)
  "Compile THUNK with a policy floor of SAFETY 1.
A violated type declaration under (SAFETY 0) is undefined behaviour in SBCL,
which can turn into silent false acceptance.  See SOUNDNESS.md, R-CL-1."
  (sb-ext:restrict-compiler-policy 'safety 1)
  (funcall thunk))

(defsystem "lean4lisp/kernel"
  :description "Trusted logical core of the lean4lisp checker."
  :license "Apache-2.0"
  :version "0.1.0"
  :around-compile lean4lisp-safe-compile
  :serial t
  :pathname "src/kernel/"
  :components ((:file "package")
               (:file "conditions")
               (:file "name")
               (:file "level")
               (:file "expr")
               (:file "env")
               (:file "rules")
               (:file "reduce")
               (:file "defeq")
               (:file "literal")
               (:file "infer")
               (:file "decl")
               (:file "inductive")
               (:file "nested")
               (:file "quot")
               (:file "input")))

(defsystem "lean4lisp"
  :description "Independent Lean 4 proof checker: kernel and shell."
  :license "Apache-2.0"
  :version "0.1.0"
  :around-compile lean4lisp-safe-compile
  :depends-on ("lean4lisp/kernel" "lean4lisp/kc")
  :serial t
  :pathname "src/shell/"
  :components ((:file "package")
               (:file "surface")
               (:file "json")
               (:file "export")
               (:file "kc-driver")
               (:file "kc-bridge")
               (:file "verdict")
               (:file "shelf")
               (:file "show")
               (:file "cli"))
  :in-order-to ((test-op (test-op "lean4lisp/test"))))

(defsystem "lean4lisp/kc"
  :description "KC kernel calculus: reference interpreter and SBCL compiler."
  :license "Apache-2.0"
  :version "0.1.0"
  :around-compile lean4lisp-safe-compile
  :serial t
  :pathname "kc/"
  :components ((:file "ref/interp")
               (:file "strategy")
               (:file "compile")))

(defsystem "lean4lisp/meta"
  :description "Untrusted meta-theory and KC AST meta-programming layer (doc/design/meta.md)."
  :license "Apache-2.0"
  :version "0.1.0"
  :around-compile lean4lisp-safe-compile
  :depends-on ("lean4lisp" "lean4lisp/kc")
  :serial t
  :pathname "meta/"
  :components ((:file "package")
               (:file "ast")
               (:file "theory")
               (:file "audit")
               (:file "rewrite")
               (:file "monitor")
               (:file "trace")
               (:file "mutate")
               (:file "export-lean")
               (:file "optimize")
               (:file "variant")))

(defsystem "lean4lisp/test"
  :description "Test suite for lean4lisp."
  :depends-on ("lean4lisp" "lean4lisp/kc" "lean4lisp/meta")
  :serial t
  :pathname "test/"
  :components ((:file "framework")
               (:file "prng")
               (:file "gen")
               (:file "test-name")
               (:file "test-level")
               (:file "test-expr")
               (:file "test-typing")
               (:file "test-decl")
               (:file "test-verdict")
               (:file "test-show")
               (:file "test-json")
               (:file "test-export")
               (:file "test-inductive")
               (:file "test-nested")
               (:file "test-structure")
               (:file "test-quot")
               (:file "test-literal")
               (:file "test-properties")
               (:file "test-kc")
               (:file "test-kc-kernel")
               (:file "test-kc-reader")
               (:file "test-meta")
               (:file "test-tcb"))
  :perform (test-op (o c)
             (unless (uiop:symbol-call :lean4lisp.test :run-all-tests)
               (error "lean4lisp tests failed"))))
