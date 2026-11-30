;;;; package.lisp -- the imperative shell.
;;;;
;;;; The shell is NOT part of the trusted computing base for the meaning of
;;;; ACCEPTED, with one exception: verdict.lisp, which maps kernel outcomes to
;;;; verdicts.  It is small and is listed in SOUNDNESS.md §2 (TCB).
;;;; The surface reader (surface.lisp) is a test convenience; a bug in it can
;;;; make a test check the wrong term, but it cannot make the kernel accept an
;;;; ill-typed term.

(defpackage #:lean4lisp
  (:use #:common-lisp #:lean4lisp.kernel)
  (:shadowing-import-from #:lean4lisp.kernel #:open #:sort #:pi)
  (:export
   ;; surface syntax
   #:read-surface-forms #:parse-expr #:parse-level #:parse-decl #:surface-error
   ;; verdicts
   #:verdict #:verdict-p #:verdict-status #:verdict-category #:verdict-name
   #:verdict-message #:verdict-axioms #:check-one #:check-all #:aggregate-status
   #:axiom-policy #:make-axiom-policy #:*image-tainted*
   #:status-exit-code
   ;; cli
   #:main #:call-with-large-stack))
