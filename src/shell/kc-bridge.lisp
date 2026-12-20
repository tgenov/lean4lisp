;;;; kc-bridge.lisp -- the translation of the CL reader's structures (and of
;;;; the surface reader's) to KC values.
;;;;
;;;; Trust: since ADR-024 this file is NOT part of the certified path.  With
;;;; --reader kc and in the reference run of --certify, kernel/export.kc
;;;; builds the KC values from the file (doc/design/calculus.md §9, item 6b).
;;;; This file serves --reader cl (the default engine run), the sexp surface
;;;; input and the tests: there the CL reader and this translation are the
;;;; differential oracle of the KC reader (test/test-kc-reader.lisp).  A bug
;;;; here can make the KC kernel check a term that is not the term that the
;;;; CL reader built; it cannot make the kernel accept an ill-typed term.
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

(in-package #:lean4lisp)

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
                (byte-array-lit
                 (kc-value "ByteArrayLit"
                           (lean4lisp.kc:kc-list (coerce (byte-array-lit-value e) 'list))))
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

(defun kc-encode-ind-flags (fl)
  (kc-value "IndFlags"
            (kc-encode-bool (ind-flags-is-impredicative fl))
            (kc-encode-bool (ind-flags-is-k fl))
            (kc-encode-bool (ind-flags-has-projections fl))
            (kc-encode-bool (ind-flags-has-eta fl))
            (kc-encode-bool (ind-flags-has-large-elim fl))))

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
                 (let ((fl (lean4lisp.kernel::type-claim-flags tc)))
                   (if fl
                       (kc-encode-ind-flags fl)
                       (kc-encode-bool (lean4lisp.kernel::type-claim-is-reflexive tc))))))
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
