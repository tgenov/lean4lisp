;;;; package.lisp -- the imperative shell.
;;;;
;;;; The shell is NOT part of the trusted computing base for the meaning of
;;;; ACCEPTED, with these exceptions, listed in SOUNDNESS.md §2 (TCB):
;;;;   verdict.lisp            maps kernel outcomes to verdicts;
;;;;   kc-bridge.lisp          translates reader output into KC values for the
;;;;                           KC kernel (input translation, calculus.md §9);
;;;;   json.lisp, export.lisp  read the export format.  A bug here can make
;;;;                           the kernel check a term that is not the term in
;;;;                           the file (R-READ-1).
;;;; The surface reader (surface.lisp) is a test convenience; a bug in it can
;;;; make a test check the wrong term, but it cannot make the kernel accept an
;;;; ill-typed term.

(defpackage #:lean4lisp
  (:use #:common-lisp #:lean4lisp.kernel)
  (:shadowing-import-from #:lean4lisp.kernel #:open #:sort #:pi)
  (:export
   ;; surface syntax
   #:read-surface-forms #:parse-expr #:parse-level #:parse-decl #:surface-error
   ;; JSON and export format 3.1.0
   #:json-parse #:json-error #:json-object-p #:read-export #:read-export-octets
   #:pending-item #:pending-item-p #:pending-item-kind #:pending-item-names
   #:pending-item-reason #:pending-item-data #:pending-item-unsafe
   ;; verdicts
   #:verdict #:verdict-p #:verdict-status #:verdict-category #:verdict-name
   #:verdict-message #:verdict-axioms #:verdict-extensions #:check-one #:check-all #:check-input
   #:aggregate-status
   #:axiom-policy #:make-axiom-policy #:*image-tainted*
   #:status-exit-code
   ;; KC engines
   #:kc-prepare-kernel #:certify-report #:*kc-kernel-files* #:kc-kernel-pathnames
   #:kc-read-export #:kc-item #:kc-item-p #:kc-item-value #:kc-item-kc-name #:kc-item-name
   #:kc-item-names #:kc-item-constants
   ;; show / statement inspection (CP-1 / IP-1)
   #:sanitize-display-string #:name-hygiene-issues #:canonical-name-string
   #:sha256-octets #:sha256-utf8-hex #:canonical-constant-string
   #:collect-type-closure #:show-declaration
   ;; in-run theorem-body shelving (IP-7)
   #:pack-expr-dag #:unpack-expr-dag #:shelve-theorem-expr #:with-theorem-shelving
   #:*shelf-shelved-count* #:*shelf-shelved-bytes* #:*shelf-unshelved-count*
   #:*shelf-verify-roundtrip*
   ;; cli
   #:main #:check-file #:call-with-large-stack))
