;;;; kc-bridge.lisp -- the input translation from the CL reader to the KC
;;;; kernel, and the two KC engines.
;;;;
;;;; Trust: this file is part of the input translation of the certified path
;;;; (doc/design/calculus.md §9, item 6).  A bug here can make the KC kernel
;;;; check a term that is not the term that the reader built.  It cannot make
;;;; the kernel accept an ill-typed term.  Until the reader is ported to KC
;;;; (kernel/export.kc), this file, json.lisp and export.lisp are CL
;;;; dependencies of the trust chain (SOUNDNESS.md).
;;;;
;;;; Encoding (kernel/encoding.md):
;;;;   NAME    anonymous -> (Anon);  STR(p,s) -> (Str p cs), cs = code points
;;;;           of s;  NUM(p,n) -> (Num p n)
;;;;   LEVEL   zero, succ, max, imax, param -> (Zero) (Succ l) (Max a b)
;;;;           (IMax a b) (Param name)
;;;;   EXPR    bvar i -> (BVar i);  fvar -> (FVar id) (input never has one;
;;;;           D-CLOSED rejects it);  sort, const, app -> (Sort l)
;;;;           (Const n ls) (App f a);  lam, pi -> (Lam d b) (Pi d b): binder
;;;;           names and binder info are dropped (they have no logical
;;;;           meaning, SPEC §2.4);  let -> (Let t v b);  nat-lit, str-lit,
;;;;           proj -> (NatLit n) (StrLit cs) (Proj n i e)
;;;;   DECL    (Declaration kind name uparams type value hint), kind in
;;;;           (AxiomK) (DefK) (ThmK) (OpaqueK); value (None) | (Some e);
;;;;           hint NIL, :OPAQUE, :ABBREV, (:REGULAR n) -> (NoHint)
;;;;           (HintOpaque) (HintAbbrev) (HintRegular n); any other hint ->
;;;;           (HintInvalid).  A universe parameter that is not a NAME is
;;;;           encoded as the integer -1, which is not a name, so the kernel
;;;;           rejects it as malformed.  The translation never repairs input.
;;;;   INDUCTIVE-DECL  (InductiveDecl uparams num-params types claims):
;;;;           types -> (IndType name type ctors), ctors -> (IndCtor name
;;;;           type), in input order; claims NIL -> (NoClaims), else
;;;;           (Claims type-claims ctor-claims rec-claims) with one
;;;;           (TypeClaim ...), (CtorClaim ...), (RecClaim ...) per record
;;;;           entry and (RuleClaim ctor nfields rhs) per rule, every field
;;;;           of the record (kernel/encoding.md §6).  A claim field of the
;;;;           wrong CL type (not a name, list, integer, T/NIL or EXPR) is
;;;;           encoded as -1, which equals no derived datum.
;;;;   QUOT-DECL  (QuotDecl name uparams type kind), kind :type :ctor :lift
;;;;           :ind -> (QType) (QCtor) (QLift) (QInd).
;;;; Sharing: each translated CL node is stored in an EQ table, so a node
;;;; that occurs at many positions gives one KC value.  KC values have no
;;;; identity (calculus.md §1), so sharing cannot change a result.
;;;;
;;;; Engines (lean4lisp check --engine):
;;;;   :kc      the KC kernel compiled to CL by kc/compile.lisp (not trusted)
;;;;   :kc-ref  the KC kernel on the reference interpreter kc/ref/interp.lisp
;;;; A KC run returns (:value (Ok env')) or (:abort tag payload).  This file
;;;; does not interpret the tag: verdict.lisp maps it (calculus.md §5).  The
;;;; one exception is (NeedExtension) in the mode assume: the session runs
;;;; the check again with the extension ID allowed (see "Sessions").
;;;;   MODE    *NAT-EXTENSION* :validated :assume :off -> (NatValidated)
;;;;           (NatAssume allowed) (NatOff), the second field of (Env tree
;;;;           mode).  ASSUMPTIONS of a constant: CL names, and (Ext op) ->
;;;;           the extension ID "ext:<op>".

(in-package #:lean4lisp)

(defparameter *kc-kernel-files*
  '("level" "name" "expr" "subst" "context" "env" "reduce" "defeq" "infer" "decl"
    "literal" "inductive" "nested" "quot")
  "The KC kernel, kernel/<name>.kc.  This is the only list of kernel files.")

(defparameter *kc-fuel-per-cl-tick* 100
  "KC fuel counts KC calls (calculus.md §4).  The CL fuel unit of --fuel is
one kernel step.  A KC run gets this many KC steps per CL unit, so the
default CL fuel 10^7 gives the default KC fuel 10^9 (C-9).")

(defvar *kc-reference-program* nil "The checked KC kernel program (reference interpreter).")
(defvar *kc-compiled-program* nil "The compiled KC kernel program.")

(defun kc-kernel-pathnames ()
  (mapcar (lambda (f) (namestring (asdf:system-relative-pathname
                                   "lean4lisp" (format nil "kernel/~A.kc" f))))
          *kc-kernel-files*))

(defun kc-reference-program ()
  (or *kc-reference-program*
      (setf *kc-reference-program* (lean4lisp.kc:kc-load-program (kc-kernel-pathnames)))))

(defun kc-compiled-program ()
  (or *kc-compiled-program*
      (setf *kc-compiled-program* (lean4lisp.kc:kc-compile-program (kc-kernel-pathnames)))))

(defun kc-prepare-kernel ()
  "Load and compile the KC kernel now (for example before an image is saved)."
  (kc-reference-program)
  (kc-compiled-program)
  t)

;;; ------------------------------------------------------------------
;;; Values

(defun kc-value (ctor &rest fields)
  (coerce (cons (lean4lisp.kc:kc-sym ctor) fields) 'simple-vector))

(defun kc-ctor-name (v)
  "The constructor name of a constructed KC value, or NIL."
  (and (simple-vector-p v) (plusp (length v)) (symbol-name (svref v 0))))

(defun kc-codepoints (string) (lean4lisp.kc:kc-list (map 'list #'char-code string)))

(defvar *kc-name-table* (make-hash-table :test 'eq)
  "CL names are interned, so one table serves the whole run.")

(defun kc-encode-name (n)
  (or (gethash n *kc-name-table*)
      (setf (gethash n *kc-name-table*)
            (cond ((eq n (anonymous-name)) (kc-value "Anon"))
                  ((stringp (name-component n))
                   (kc-value "Str" (kc-encode-name (name-prefix n)) (kc-codepoints (name-component n))))
                  (t (kc-value "Num" (kc-encode-name (name-prefix n)) (name-component n)))))))

(defun kc-encode-level (l memo)
  (or (gethash l memo)
      (setf (gethash l memo)
            (cond ((level-zero-p l) (kc-value "Zero"))
                  ((level-succ-p l) (kc-value "Succ" (kc-encode-level (level-succ-of l) memo)))
                  ((level-max-p l) (kc-value "Max" (kc-encode-level (level-lhs l) memo)
                                             (kc-encode-level (level-rhs l) memo)))
                  ((level-imax-p l) (kc-value "IMax" (kc-encode-level (level-lhs l) memo)
                                              (kc-encode-level (level-rhs l) memo)))
                  (t (kc-value "Param" (kc-encode-name (level-param-name l))))))))

(defun kc-encode-expr (e memo)
  "The KC value of E.  MEMO is an EQ table from CL nodes to KC values.
Recursion depth is the nesting depth of E; the checker thread has a large
control stack (cli.lisp)."
  (or (gethash e memo)
      (setf (gethash e memo)
            (flet ((enc (x) (kc-encode-expr x memo)))
              (etypecase e
                (bvar (kc-value "BVar" (bvar-index e)))
                (fvar (kc-value "FVar" (fvar-id e)))
                (sort (kc-value "Sort" (kc-encode-level (sort-level e) memo)))
                (const (kc-value "Const" (kc-encode-name (const-name e))
                                 (lean4lisp.kc:kc-list (mapcar (lambda (l) (kc-encode-level l memo))
                                                               (const-levels e)))))
                (app (kc-value "App" (enc (app-fn e)) (enc (app-arg e))))
                (lam (kc-value "Lam" (enc (binder-type e)) (enc (binder-body e))))
                (pi (kc-value "Pi" (enc (binder-type e)) (enc (binder-body e))))
                (let-expr (kc-value "Let" (enc (let-type e)) (enc (let-value e)) (enc (let-body e))))
                (nat-lit (kc-value "NatLit" (nat-lit-value e)))
                (str-lit (kc-value "StrLit" (kc-codepoints (str-lit-value e))))
                (proj (kc-value "Proj" (kc-encode-name (proj-struct-name e)) (proj-index e)
                                (enc (proj-struct e)))))))))

(defun kc-encode-hint (hint)
  (cond ((null hint) (kc-value "NoHint"))
        ((eq hint :opaque) (kc-value "HintOpaque"))
        ((eq hint :abbrev) (kc-value "HintAbbrev"))
        ((and (consp hint) (eq (first hint) :regular) (consp (rest hint))
              (integerp (second hint)) (null (cddr hint)))
         (kc-value "HintRegular" (second hint)))
        (t (kc-value "HintInvalid"))))

(defun kc-encode-decl (decl memo)
  "The KC value of an input item: a DECL, an INDUCTIVE-DECL or a QUOT-DECL."
  (etypecase decl
    (decl (kc-encode-plain-decl decl memo))
    (inductive-decl (kc-encode-inductive decl memo))
    (quot-decl (kc-encode-quot decl memo))))

;;; Claim fields (inductive claims) have no fixed CL type: the export reader
;;; validates them, but a direct caller can pass anything.  Each encoder
;;; maps a value of the expected type to its KC value and any other value to
;;; the integer -1.  -1 is not a name, a Bool, a list, a natural number or an
;;; expression, so the kernel never takes it for a valid claim.
(defun kc-encode-names (xs)
  (if (listp xs)
      (lean4lisp.kc:kc-list (mapcar (lambda (u) (if (name-p u) (kc-encode-name u) -1)) xs))
      -1))

(defun kc-encode-claim-name (n) (if (name-p n) (kc-encode-name n) -1))
(defun kc-encode-nat (n) (if (integerp n) n -1))
(defun kc-encode-bool (b) (cond ((eq b t) (kc-value "True")) ((null b) (kc-value "False")) (t -1)))
(defun kc-encode-claim-expr (e memo) (if (expr-p e) (kc-encode-expr e memo) -1))

(defun kc-encode-inductive (d memo)
  "(InductiveDecl uparams num-params types claims), kernel/encoding.md §6."
  (flet ((enc (e) (kc-encode-expr e memo))
         (k (&rest xs) (apply #'kc-value xs)))
    (k "InductiveDecl"
       (kc-encode-names (inductive-decl-level-params d))
       (kc-encode-nat (inductive-decl-num-params d))
       (lean4lisp.kc:kc-list
        (mapcar (lambda (ty)
                  (k "IndType" (kc-encode-name (lean4lisp.kernel::ind-type-spec-name ty))
                     (enc (lean4lisp.kernel::ind-type-spec-type ty))
                     (lean4lisp.kc:kc-list
                      (mapcar (lambda (c)
                                (k "IndCtor" (kc-encode-name (lean4lisp.kernel::ind-ctor-spec-name c))
                                   (enc (lean4lisp.kernel::ind-ctor-spec-type c))))
                              (lean4lisp.kernel::ind-type-spec-ctors ty)))))
                (inductive-decl-types d)))
       (let ((cl (inductive-decl-claims d)))
         (if (null cl)
             (k "NoClaims")
             (kc-encode-claims cl memo))))))

(defun kc-encode-claims (cl memo)
  "(Claims types ctors recs): every redundant datum of the export record."
  (flet ((cexpr (e) (kc-encode-claim-expr e memo))
         (k (&rest xs) (apply #'kc-value xs))
         (lst (f xs) (if (listp xs) (lean4lisp.kc:kc-list (mapcar f xs)) -1)))
    (k "Claims"
       (lst (lambda (tc)
              (k "TypeClaim"
                 (kc-encode-claim-name (lean4lisp.kernel::type-claim-name tc))
                 (kc-encode-names (lean4lisp.kernel::type-claim-level-params tc))
                 (cexpr (lean4lisp.kernel::type-claim-type tc))
                 (kc-encode-nat (lean4lisp.kernel::type-claim-num-params tc))
                 (kc-encode-nat (lean4lisp.kernel::type-claim-num-indices tc))
                 (kc-encode-names (lean4lisp.kernel::type-claim-all tc))
                 (kc-encode-names (lean4lisp.kernel::type-claim-ctors tc))
                 (kc-encode-nat (lean4lisp.kernel::type-claim-num-nested tc))
                 (kc-encode-bool (lean4lisp.kernel::type-claim-is-rec tc))
                 (kc-encode-bool (lean4lisp.kernel::type-claim-is-reflexive tc))))
            (lean4lisp.kernel::inductive-claims-types cl))
       (lst (lambda (cc)
              (k "CtorClaim"
                 (kc-encode-claim-name (lean4lisp.kernel::ctor-claim-name cc))
                 (kc-encode-names (lean4lisp.kernel::ctor-claim-level-params cc))
                 (cexpr (lean4lisp.kernel::ctor-claim-type cc))
                 (kc-encode-claim-name (lean4lisp.kernel::ctor-claim-induct cc))
                 (kc-encode-nat (lean4lisp.kernel::ctor-claim-cidx cc))
                 (kc-encode-nat (lean4lisp.kernel::ctor-claim-num-params cc))
                 (kc-encode-nat (lean4lisp.kernel::ctor-claim-num-fields cc))))
            (lean4lisp.kernel::inductive-claims-ctors cl))
       (lst (lambda (rc)
              (k "RecClaim"
                 (kc-encode-claim-name (lean4lisp.kernel::rec-claim-name rc))
                 (kc-encode-names (lean4lisp.kernel::rec-claim-level-params rc))
                 (cexpr (lean4lisp.kernel::rec-claim-type rc))
                 (kc-encode-names (lean4lisp.kernel::rec-claim-all rc))
                 (kc-encode-nat (lean4lisp.kernel::rec-claim-num-params rc))
                 (kc-encode-nat (lean4lisp.kernel::rec-claim-num-indices rc))
                 (kc-encode-nat (lean4lisp.kernel::rec-claim-num-motives rc))
                 (kc-encode-nat (lean4lisp.kernel::rec-claim-num-minors rc))
                 (lst (lambda (r)
                        (if (and (listp r) (= (length r) 3))
                            (k "RuleClaim" (kc-encode-claim-name (first r)) (kc-encode-nat (second r))
                               (cexpr (third r)))
                            -1))
                      (lean4lisp.kernel::rec-claim-rules rc))
                 (kc-encode-bool (lean4lisp.kernel::rec-claim-k rc))))
            (lean4lisp.kernel::inductive-claims-recs cl)))))

(defun kc-encode-quot (d memo)
  "(QuotDecl name uparams type quot-kind)."
  (kc-value "QuotDecl"
            (kc-encode-name (quot-decl-name d))
            (kc-encode-names (lean4lisp.kernel::quot-decl-level-params d))
            (kc-encode-expr (lean4lisp.kernel::quot-decl-type d) memo)
            (kc-value (ecase (quot-decl-kind d)
                        (:type "QType") (:ctor "QCtor") (:lift "QLift") (:ind "QInd")))))

(defun kc-encode-plain-decl (decl memo)
  (kc-value "Declaration"
            (kc-value (ecase (decl-kind decl)
                        (:axiom "AxiomK") (:definition "DefK") (:theorem "ThmK") (:opaque "OpaqueK")))
            (kc-encode-name (decl-name decl))
            (lean4lisp.kc:kc-list (mapcar (lambda (u) (if (name-p u) (kc-encode-name u) -1))
                                          (decl-level-params decl)))
            (kc-encode-expr (decl-type decl) memo)
            (if (decl-value decl)
                (kc-value "Some" (kc-encode-expr (decl-value decl) memo))
                (kc-value "None"))
            (kc-encode-hint (decl-hint decl))))

;;; ------------------------------------------------------------------
;;; Decoding results

(defun kc-list-items (v)
  "The elements of a KC list value."
  (loop while (equal (kc-ctor-name v) "Cons") collect (svref v 1) do (setf v (svref v 2))))

(defun kc-decode-name (v)
  (let ((c (kc-ctor-name v)))
    (cond ((equal c "Anon") (anonymous-name))
          ((equal c "Str") (name-str (kc-decode-name (svref v 1))
                                     (map 'string #'code-char (kc-list-items (svref v 2)))))
          ((equal c "Num") (name-num (kc-decode-name (svref v 1)) (svref v 2)))
          (t (error "KC result: not a name: ~S" v)))))

(defun kc-payload-message (payload)
  "A short text for an abort payload: a code point list as a string,
anything else in the printed form of calculus.md §11, cut to 300 characters."
  (let ((items (and (member (kc-ctor-name payload) '("Cons" "Nil") :test #'equal)
                    (kc-list-items payload))))
    (if (and items (every (lambda (c) (and (integerp c) (< -1 c char-code-limit))) items))
        (map 'string #'code-char items)
        (let ((s (with-output-to-string (o) (lean4lisp.kc:kc-print-value payload o))))
          (if (> (length s) 300) (concatenate 'string (subseq s 0 300) "...") s)))))

;;; ------------------------------------------------------------------
;;; Sessions: one KC environment threaded through one input
;;;
;;; The KC environment is (Env tree mode) (kernel/encoding.md §5).  The
;;; session keeps the tree.  Before each declaration it builds the
;;; environment with the mode of *NAT-EXTENSION*: (NatValidated), (NatOff),
;;; or (NatAssume allowed).  In the mode assume, the kernel aborts with
;;; (NeedExtension) and payload (Ext op) when R-NATOP needs an unvalidated
;;; operation whose ID is not in allowed.  The session then runs the check
;;; again with the ID added (at most once per operation).  Each run is
;;; deterministic and identical to the previous one up to the abort, so the
;;; final allowed list is the set of IDs that the check uses.  The kernel
;;; records allowed in the assumption set of the new constants, so the
;;; report does not depend on this loop for soundness.

(defstruct (kc-session (:constructor %make-kc-session (engine)))
  (engine :kc :type (member :kc :kc-ref) :read-only t)
  (tree (kc-value "Leaf"))
  (memo (make-hash-table :test 'eq) :read-only t))

(defun make-kc-session (engine)
  "A new session with the empty KC environment.  ENGINE is :KC or :KC-REF."
  (if (eq engine :kc) (kc-compiled-program) (kc-reference-program))
  (%make-kc-session engine))

(defun kc-mode-value (allowed)
  "The KC value of the trust mode *NAT-EXTENSION*.  ALLOWED: the extension
IDs (KC values (Ext op)) that the mode assume may use."
  (ecase *nat-extension*
    (:validated (kc-value "NatValidated"))
    (:off (kc-value "NatOff"))
    (:assume (kc-value "NatAssume" (lean4lisp.kc:kc-list allowed)))))

(defun kc-session-env (session &optional allowed)
  "The KC environment of SESSION with the current trust mode."
  (kc-value "Env" (kc-session-tree session) (kc-mode-value allowed)))

(defun kc-run-check-declaration (session env decl-value fuel)
  "Run (check-declaration env decl) on the session's engine."
  (let ((args (list env decl-value)))
    (if (eq (kc-session-engine session) :kc)
        (lean4lisp.kc:kc-compiled-run (kc-compiled-program) "check-declaration" args :fuel fuel)
        (lean4lisp.kc:kc-run (kc-reference-program) "check-declaration" args :fuel fuel))))

(defun kc-run-with-extensions (session decl-value fuel)
  "Run the check; in the mode assume, run it again for each (NeedExtension)
abort with a new ID (see the section header)."
  (loop with allowed = '()
        for r = (kc-run-check-declaration session (kc-session-env session allowed) decl-value fuel)
        do (if (and (eq *nat-extension* :assume)
                    (eq (first r) :abort)
                    (equal (kc-ctor-name (second r)) "NeedExtension")
                    (equal (kc-ctor-name (third r)) "Ext")
                    (not (member (third r) allowed :test #'lean4lisp.kc::kc-equal)))
               (push (third r) allowed)
               (return r))))

(defun kc-decode-assumptions (v)
  "The axioms (CL names) and the extension IDs (strings \"ext:Nat.div\", ...)
of the KC assumption list V (kernel/encoding.md §5)."
  (let ((axioms '()) (extensions '()))
    (dolist (item (kc-list-items v))
      (if (equal (kc-ctor-name item) "Ext")
          (push (concatenate 'string "ext:" (name-to-string (kc-decode-name (svref item 1)))) extensions)
          (push (kc-decode-name item) axioms)))
    (values (nreverse axioms) (cl:sort extensions #'string<))))

(defun kc-session-check (session decl fuel)
  "Check DECL (an input item: DECL, INDUCTIVE-DECL or QUOT-DECL) with the KC kernel.  FUEL is in CL units.
On (Ok env'): store the tree of env' in SESSION and return :OK, the axiom
set of the new constant (a list of CL names) and its extension IDs (a list
of strings).  On an abort: return :ABORT, the tag name (a string, for
example \"Reject\") and a message.  The verdict layer maps the tag
(verdict.lisp)."
  (let* ((kc-fuel (* fuel *kc-fuel-per-cl-tick*))
         (r (kc-run-with-extensions session (kc-encode-decl decl (kc-session-memo session)) kc-fuel)))
    (if (and (eq (first r) :value) (equal (kc-ctor-name (second r)) "Ok")
             (equal (kc-ctor-name (svref (second r) 1)) "Env"))
        (let* ((env (svref (second r) 1))
               (constant (kc-env-lookup session env (input-name decl))))
          (setf (kc-session-tree session) (svref env 1))
          (multiple-value-bind (axioms extensions) (kc-decode-assumptions (svref constant 8))
            (values :ok axioms extensions)))
        (values :abort
                (if (eq (first r) :abort) (or (kc-ctor-name (second r)) "?") "BadResult")
                (if (eq (first r) :abort) (kc-payload-message (third r)) "the kernel returned no (Ok env)")))))

(defun kc-env-lookup (session env name)
  "The constant for NAME in the KC environment ENV, read with the kernel's
own env-lookup on the session's engine.  Used only to report the axiom set
of the constant just added."
  (let* ((args (list env (kc-encode-name name)))
         (r (if (eq (kc-session-engine session) :kc)
                (lean4lisp.kc:kc-compiled-run (kc-compiled-program) "env-lookup" args)
                (lean4lisp.kc:kc-run (kc-reference-program) "env-lookup" args))))
    (if (and (eq (first r) :value) (equal (kc-ctor-name (second r)) "Some"))
        (svref (second r) 1)
        (error "KC result: ~A is not in the environment" (name-to-string name)))))
