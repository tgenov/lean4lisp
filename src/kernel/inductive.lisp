;;;; inductive.lisp -- inductive declarations: checks and recursor generation.
;;;;
;;;; Normative design: doc/design/inductive.md.  Rules: SPECIFICATION.md §7.7.
;;;;
;;;; Governing principle: the input is untrusted.  The kernel derives every
;;;; fact it can from the types and the constructor types of the block.  It
;;;; generates the recursors and their rules itself.  When the input comes from
;;;; an export file, it also carries the exporter's redundant data (CLAIMS).
;;;; The kernel compares the claims with the derived facts (I-EXPORT) and
;;;; rejects any difference.  The environment receives only the generated
;;;; objects, never the claimed ones, so soundness does not depend on the
;;;; claims.
;;;;
;;;; Order of the checks (each one signals a condition on failure):
;;;;   I-FRESH    names fresh and pairwise distinct; D-UPARAMS
;;;;   I-CLOSED   types and constructor types are closed
;;;;   I-TYPE     each type is a type; its telescope has >= p binders
;;;;   I-MUTUAL   the parameters and the result levels agree
;;;;   -- the types enter a staging extension of the environment --
;;;;   I-CTOR     each constructor type is a type; its parameters agree
;;;;   I-UNIV     field universes are <= the result level (unless Prop)
;;;;   I-POS      strict positivity of every field
;;;;   I-RESULT   the result is I_k params idx, with no occurrence in idx
;;;;   I-NESTED   before all checks: a block with nested occurrences is
;;;;              translated to a mutual block (nested.lisp); after I-REC, its
;;;;              recursors are translated back and checked again
;;;;   I-ELIM     the elimination universe
;;;;   I-K        the K flag
;;;;   I-REC      the generated recursors and rules (self-checked: a generated
;;;;              object that does not type-check is a kernel bug, INVARIANT)
;;;;   I-EXPORT   the claims, if any, equal the derived data
;;;;
;;;; Telescopes.  The type of an inductive is opened with whnf at each step
;;;; (it is only required to be convertible to a telescope).  The type of a
;;;; constructor is opened syntactically: its binders must be manifest Pis, and
;;;; its result must be syntactically I_k params idx (arena tutorial 056).
;;;; Field types are reduced with whnf inside the positivity check (055, 119).

(in-package #:lean4lisp.kernel)

;;; ------------------------------------------------------------------
;;; Input

(defstruct (ind-ctor-spec (:constructor %make-ind-ctor-spec (name type)) (:copier nil))
  (name nil :type name :read-only t)
  (type nil :type expr :read-only t))

(defstruct (ind-type-spec (:constructor %make-ind-type-spec (name type ctors)) (:copier nil))
  (name nil :type name :read-only t)
  (type nil :type expr :read-only t)
  (ctors nil :type list :read-only t))     ; IND-CTOR-SPECs, in order

;;; Claims: the redundant data of an export record (design §1, §6).  They are
;;; compared with the derived data and never used for anything else.
(defstruct (type-claim (:constructor make-type-claim
                           (&key name level-params type num-params num-indices all ctors
                                 num-nested is-rec is-reflexive flags))
                       (:copier nil))
  name level-params type num-params num-indices all ctors num-nested is-rec is-reflexive flags)

(defstruct (ctor-claim (:constructor make-ctor-claim
                           (&key name level-params type induct cidx num-params num-fields))
                       (:copier nil))
  name level-params type induct cidx num-params num-fields)

(defstruct (rec-claim (:constructor make-rec-claim
                          (&key name level-params type all num-params num-indices
                                num-motives num-minors rules k))
                      (:copier nil))
  ;; RULES is a list of (CTOR-NAME NFIELDS RHS).
  name level-params type all num-params num-indices num-motives num-minors rules k)

(defstruct (inductive-claims (:constructor make-inductive-claims (&key types ctors recs))
                             (:copier nil))
  (types nil :type list :read-only t)
  (ctors nil :type list :read-only t)
  (recs nil :type list :read-only t))

(defstruct (inductive-decl (:constructor %make-inductive-decl
                               (level-params num-params types claims elim-name))
                           (:copier nil))
  (level-params nil :type list :read-only t)
  (num-params 0 :read-only t)              ; untrusted; checked against every type
  (types nil :type list :read-only t)      ; IND-TYPE-SPECs, in order
  (claims nil :type (or null inductive-claims) :read-only t)
  (elim-name nil :read-only t))            ; NIL: read from the claims, or generated

(defun make-inductive-decl (level-params num-params types &key claims)
  "TYPES is a list of (NAME TYPE ((CTOR-NAME CTOR-TYPE) ...)).  CLAIMS is NIL
(surface input: the recursors are generated without comparison) or an
INDUCTIVE-CLAIMS (export input)."
  (unless (and (listp types)
               (every (lambda (ty)
                        (and (listp ty) (= (length ty) 3) (name-p (first ty))
                             (expr-p (second ty)) (listp (third ty))
                             (every (lambda (c) (and (listp c) (= (length c) 2)
                                                     (name-p (first c)) (expr-p (second c))))
                                    (third ty))))
                      types))
    (malformed "inductive declaration: bad shape of the type list"))
  (%make-inductive-decl
   level-params num-params
   (mapcar (lambda (ty)
             (%make-ind-type-spec (first ty) (second ty)
                                  (mapcar (lambda (c) (%make-ind-ctor-spec (first c) (second c)))
                                          (third ty))))
           types)
   claims nil))

(defun recursor-name (type-name) (name-str type-name "rec"))

(defun inductive-decl-names (d)
  "Every name that D declares or claims to declare: types, constructors,
generated recursors and every name in the claims."
  (let ((acc '()))
    (dolist (ty (inductive-decl-types d))
      (push (ind-type-spec-name ty) acc)
      (dolist (c (ind-type-spec-ctors ty)) (push (ind-ctor-spec-name c) acc))
      (push (recursor-name (ind-type-spec-name ty)) acc))
    (let ((cl (inductive-decl-claims d)))
      (when cl
        (dolist (tc (inductive-claims-types cl))
          (dolist (n (cons (type-claim-name tc) (append (type-claim-all tc) (type-claim-ctors tc))))
            (push n acc)))
        (dolist (cc (inductive-claims-ctors cl)) (push (ctor-claim-name cc) acc))
        (dolist (rc (inductive-claims-recs cl)) (push (rec-claim-name rc) acc))))
    (remove-duplicates (nreverse (remove-if-not #'name-p acc)) :test #'eq :from-end t)))

(defun inductive-decl-constants (d)
  "Names of the constants that the expressions of D (input and claims) use."
  (let ((acc '()))
    (flet ((add (e) (when (expr-p e) (dolist (c (expr-dependencies e)) (pushnew c acc :test #'eq)))))
      (dolist (ty (inductive-decl-types d))
        (add (ind-type-spec-type ty))
        (dolist (c (ind-type-spec-ctors ty)) (add (ind-ctor-spec-type c))))
      (let ((cl (inductive-decl-claims d)))
        (when cl
          (dolist (rc (inductive-claims-recs cl))
            (add (rec-claim-type rc))
            (dolist (r (rec-claim-rules rc)) (when (listp r) (add (third r))))))))
    acc))

;;; ------------------------------------------------------------------
;;; Rules (SPECIFICATION.md §7.7)

(defrule-doc ind-fresh :kind :declaration
  :judgment "names(I_j), names(c), I_j.rec ∉ dom(E), pairwise distinct"
  :spec "SPEC §7.7 I-FRESH")
(defrule-doc ind-closed :kind :declaration
  :judgment "T_j and C have no loose bound variables and no free variables"
  :spec "SPEC §7.7 I-CLOSED")
(defrule-doc ind-type :kind :declaration
  :judgment "us; · ⊢ T_j : Sort s,  T_j ~>* Π (ps : P) (is : X_j), Sort ℓ_j,  |ps| = p"
  :spec "SPEC §7.7 I-TYPE")
(defrule-doc ind-mutual :kind :declaration
  :judgment "P_j ≡ P_1 (same parameter fvars),  ℓ_j == ℓ_1"
  :spec "SPEC §7.7 I-MUTUAL")
(defrule-doc ind-ctor :kind :declaration
  :judgment "E,I ⊢ C : Sort s,  C = Π (ps' : P') (bs : F), R  (manifest Π),  P'ᵢ ≡ Pᵢ"
  :spec "SPEC §7.7 I-CTOR")
(defrule-doc ind-univ :kind :declaration
  :judgment "Fᵢ : Sort sᵢ  ⟹  sᵢ ≤ ℓ  or  ℓ == 0"
  :spec "SPEC §7.7 I-UNIV")
(defrule-doc ind-pos :kind :declaration
  :judgment "pos(F): whnf F has no occurrence, or is Π y:D. E with no occurrence in D and pos(E), or is I_j.{us} ps idx with no occurrence in idx"
  :spec "SPEC §7.7 I-POS")
(defrule-doc ind-result :kind :declaration
  :judgment "R = I_k.{us} ps idx  (syntactic),  no I_j occurs in idx"
  :spec "SPEC §7.7 I-RESULT")
(defrule-doc ind-nested :kind :declaration
  :judgment "a field J.{ls} As idx (J an existing inductive, some I_j in the parameter arguments As, As closed) becomes aux ps idx; the translated mutual block is checked; its recursors are translated back (I_1.rec_k)"
  :spec "SPEC §7.7 I-NESTED")
(defrule-doc ind-elim :kind :declaration
  :judgment "large ⟺ 1 ≤ ℓ, or (one type, and zero ctors or one ctor whose fields are proofs or index arguments)"
  :spec "SPEC §7.7 I-ELIM")
(defrule-doc ind-k :kind :declaration
  :judgment "k ⟺ ℓ == 0, one type, one ctor, zero fields"
  :spec "SPEC §7.7 I-K")
(defrule-doc ind-rec :kind :declaration
  :judgment "I_j.rec.{[u,] us} : Π ps motives minors (is : X_j) (t : I_j ps is), motive_j is t;  rules: c ↦ λ ps motives minors bs, minor_c bs ihs"
  :spec "SPEC §7.7 I-REC")
(defrule-doc ind-export :kind :declaration
  :judgment "each claimed datum = the derived datum (types and rhs: claim well typed, then ≡)"
  :spec "SPEC §7.7 I-EXPORT")

;;; ------------------------------------------------------------------
;;; Helpers

(defun %mk-binders (kind fvars body)
  "Abstract FVARS (outermost first) over BODY with Pi (KIND :PI) or lambda
binders.  The type of each fvar may mention the fvars before it."
  (let ((e body))
    (dolist (x (reverse fvars) e)
      (setf e (if (eq kind :pi)
                  (mk-pi (fvar-name x) (fvar-type x) (abstract1 e x))
                  (mk-lam (fvar-name x) (fvar-type x) (abstract1 e x)))))))

(defun %mk-pis (fvars body) (%mk-binders :pi fvars body))
(defun %mk-lams (fvars body) (%mk-binders :lam fvars body))

(defun %closed-object-p (e) (and (expr-closed-p e) (not (expr-has-fvar e))))

(defun %occurs-p (e names)
  "Some constant in NAMES occurs in E."
  (and (intersection (expr-constants e) names :test #'eq) t))

(defun %level-zero-equiv-p (l) (level-equiv l (level-zero)))

(defun %nm (n) (name-to-string n))

(defun %fresh-param-name (us)
  "The elimination universe name in surface mode: u, or u_1, u_2, ... if
that name is taken (Lean's convention)."
  (let ((u (name-str (anonymous-name) "u")))
    (if (not (member u us :test #'eq))
        u
        (loop for i from 1
              for n = (name-str (anonymous-name) (format nil "u_~D" i))
              unless (member n us :test #'eq) return n))))

;;; Working state of one check.
(defstruct (ind-work (:copier nil) (:conc-name iw-))
  us                 ; level parameter names
  p                  ; number of parameters
  names              ; block type names, in order
  level-args         ; (mk-param u) for u in us
  params             ; parameter fvars
  level              ; common result level ℓ
  allow-higher       ; T iff higher field universes are permitted (I-UNIV)
  types)             ; IND-TYPE-WORKs

(defstruct (ind-type-work (:copier nil) (:conc-name itw-))
  spec indices ctors   ; indices: fvars; ctors: CTOR-WORKs
  is-rec is-reflexive flags)

(defstruct (ctor-work (:copier nil) (:conc-name cw-))
  spec owner          ; owner: block position of the type
  cidx fields         ; fields: fvars
  result-idx          ; index arguments of the result type
  rec-fields)         ; list of (FIELD YS TYPE-POSITION IDX-ARGS) for recursive fields

;;; ------------------------------------------------------------------
;;; I-TYPE, I-MUTUAL

(defun %check-types (w)
  "Open the telescope of every type.  Set the parameters, indices and level."
  (let ((p (iw-p w)) (params '()) (level nil))
    (loop for tw in (iw-types w)
          for j from 0
          do (let* ((spec (itw-spec tw))
                    (tname (%nm (ind-type-spec-name spec)))
                    (ty (ind-type-spec-type spec))
                    (indices '()))
               (with-rule (ind-type)
                 (ensure-sort (infer-type ty)))
               ;; Parameters.
               (dotimes (i p)
                 (let ((wt (whnf ty)))
                   (unless (pi-p wt)
                     (with-rule (ind-type)
                       (reject "inductive type ~A has fewer than ~D parameters" tname p)))
                   (if (= j 0)
                       (let ((x (fresh-local (binder-name wt) (binder-type wt))))
                         (push x params)
                         (setf ty (instantiate1 (binder-body wt) x)))
                       (let ((x (nth i (iw-params w))))
                         (with-rule (ind-mutual)
                           (unless (defeq-p (binder-type wt) (fvar-type x))
                             (reject "parameter ~D of ~A differs from the first type of the block"
                                     i tname)))
                         (setf ty (instantiate1 (binder-body wt) x))))))
               (when (= j 0) (setf (iw-params w) (reverse params)))
               ;; Indices, then the sort.
               (loop
                 (let ((wt (whnf ty)))
                   (cond ((pi-p wt)
                          (let ((x (fresh-local (binder-name wt) (binder-type wt))))
                            (push x indices)
                            (setf ty (instantiate1 (binder-body wt) x))))
                         ((sort-p wt)
                          (let ((l (sort-level wt)))
                            (if (= j 0)
                                (setf level l)
                                (with-rule (ind-mutual)
                                  (unless (level-equiv l level)
                                    (reject "the result universe of ~A differs from the first type of the block"
                                            tname)))))
                          (return))
                         (t (with-rule (ind-type)
                              (reject "the type of ~A is not a telescope that ends in a sort"
                                      tname))))))
               (setf (itw-indices tw) (reverse indices))))
    (setf (iw-level w) level)))

;;; ------------------------------------------------------------------
;;; I-POS, I-RESULT, I-NESTED

(defun %block-app-position (w e)
  "If E is a valid occurrence I_j.{us} params idx of a block type, return the
block position j and the index arguments.  If the head is a block type but
the occurrence is not valid, REJECT.  Else return NIL."
  (let* ((head (get-app-fn e))
         (pos (and (const-p head) (position (const-name head) (iw-names w) :test #'eq))))
    (when pos
      (let* ((args (get-app-args e))
             (tw (nth pos (iw-types w)))
             (p (iw-p w))
             (levels (const-levels head)))
        (unless (and (= (length levels) (length (iw-us w)))
                     (every #'level-equal levels (iw-level-args w)))
          (reject "occurrence of ~A with universe levels other than its parameters"
                  (%nm (const-name head))))
        (unless (= (length args) (+ p (length (itw-indices tw))))
          (reject "occurrence of ~A with ~D arguments, expected ~D"
                  (%nm (const-name head)) (length args) (+ p (length (itw-indices tw)))))
        (unless (every #'expr-equal (subseq args 0 p) (iw-params w))
          (reject "occurrence of ~A whose parameters are not the parameters of the block"
                  (%nm (const-name head))))
        (when (some (lambda (a) (%occurs-p a (iw-names w))) (nthcdr p args))
          (reject "occurrence of a block type in an index of ~A" (%nm (const-name head))))
        (values pos (nthcdr p args))))))

(defun %positivity (w field-type)
  "I-POS.  Return NIL for a non-recursive field, or (YS POSITION IDX-ARGS)
for a recursive field whose whnf telescope is Π (ys : Y), I_pos ps idx."
  (with-rule (ind-pos)
    (let ((ys '()) (ty field-type))
      (loop
        (let ((wt (whnf ty)))
          (cond
            ((not (%occurs-p wt (iw-names w))) (return nil))
            ((pi-p wt)
             (when (%occurs-p (binder-type wt) (iw-names w))
               (reject "non-positive occurrence of a block type in a field"))
             (let ((y (fresh-local (binder-name wt) (binder-type wt))))
               (push y ys)
               (setf ty (instantiate1 (binder-body wt) y))))
            (t
             (multiple-value-bind (pos idx) (%block-app-position w wt)
               (when pos (return (list (reverse ys) pos idx))))
             ;; nested.lisp has replaced every nested occurrence that is
             ;; manifest in the constructor type.  An occurrence in a
             ;; parameter argument of an existing inductive that only whnf
             ;; exposes is not translated (the reference kernel rejects it):
             ;; UNSUPPORTED.  Any other occurrence, for example in an index
             ;; argument of an existing inductive, is not positive.
             (let* ((head (get-app-fn wt))
                    (info (and (const-p head) (env-lookup *env* (const-name head))))
                    (iv (and info (eq (constant-kind info) :inductive) (constant-extra info))))
               (when (and (inductive-val-p iv)
                          (not (member (const-name head) (iw-names w) :test #'eq))
                          (some (lambda (a) (%occurs-p a (iw-names w)))
                                (let ((args (get-app-args wt)))
                                  (subseq args 0 (min (length args) (inductive-val-num-params iv))))))
                 (with-rule (ind-nested)
                   (unsupported "nested occurrence in ~A that only reduction exposes"
                                (%nm (const-name head))))))
             (reject "non-positive occurrence of a block type in a field"))))))))

(defun %check-ctor (w tw cspec cidx owner)
  "I-CTOR, I-UNIV, I-POS, I-RESULT for one constructor."
  (let* ((cname (%nm (ind-ctor-spec-name cspec)))
         (ty (ind-ctor-spec-type cspec))
         (p (iw-p w))
         (fields '()) (rec-fields '()))
    (with-rule (ind-ctor)
      (ensure-sort (infer-type ty))
      ;; Parameters: manifest Pis whose domains are the parameter types.
      (dolist (x (iw-params w))
        (unless (pi-p ty)
          (reject "constructor ~A has fewer than ~D parameters" cname p))
        (unless (defeq-p (binder-type ty) (fvar-type x))
          (reject "a parameter of constructor ~A differs from the parameter of its type" cname))
        (setf ty (instantiate1 (binder-body ty) x))))
    ;; Fields.
    (loop while (pi-p ty)
          do (let* ((dom (binder-type ty))
                    (s (with-rule (ind-ctor) (ensure-sort (infer-type dom)))))
               (with-rule (ind-univ)
                 (unless (or (iw-allow-higher w) (level<= s (iw-level w)))
                   (reject "a field of constructor ~A is in a universe that is too large" cname)))
               (let ((rec (%positivity w dom))
                     (x (fresh-local (binder-name ty) dom)))
                 (push x fields)
                 (when rec (push (cons x rec) rec-fields))
                 (setf ty (instantiate1 (binder-body ty) x)))))
    ;; Result: syntactically I_owner.{us} params idx.
    (with-rule (ind-result)
      (let ((head (get-app-fn ty)))
        (unless (and (const-p head) (eq (const-name head) (ind-type-spec-name (itw-spec tw))))
          (reject "the result type of constructor ~A is not its inductive type" cname))
        (multiple-value-bind (pos idx) (%block-app-position w ty)
          (unless (eql pos owner)
            (invariant "constructor result position mismatch"))
          (make-ctor-work :spec cspec :owner owner :cidx cidx :fields (reverse fields)
                          :result-idx idx :rec-fields (reverse rec-fields)))))))

;;; ------------------------------------------------------------------
;;; I-ELIM, I-K

(defun %large-elim-p (w)
  "I-ELIM.  True when the recursors may eliminate into every universe."
  (with-rule (ind-elim)
    (let ((types (iw-types w)))
      (or (level<= (level-of-nat 1) (iw-level w))
          (and (= (length types) 1)
               (let ((ctors (itw-ctors (first types))))
                 (or (null ctors)
                     (and (null (rest ctors))
                          (let* ((cw (first ctors))
                                 (result-args (append (iw-params w) (cw-result-idx cw))))
                            (every (lambda (x)
                                     (or (%level-zero-equiv-p (ensure-sort (infer-type (fvar-type x))))
                                         (member x result-args :test #'eq)))
                                   (cw-fields cw)))))))))))

(defun %k-target-p (w)
  "I-K.  K-like reduction applies to the recursor."
  (with-rule (ind-k)
    (let ((types (iw-types w)))
      (and (%level-zero-equiv-p (iw-level w))
           (= (length types) 1)
           (= (length (itw-ctors (first types))) 1)
           (null (cw-fields (first (itw-ctors (first types)))))))))

;;; ------------------------------------------------------------------
;;; I-REC: recursor generation

(defstruct (gen-rec (:copier nil) (:conc-name gr-))
  name level-params type val rule-types)

(defun %generate-recursors (w elim-name large k &key (with-rules t))
  "Return a list of GEN-REC, one per block type, in block order."
  (with-rule (ind-rec)
    (let* ((us (iw-us w))
           (params (iw-params w))
           (elim-level (if large (mk-param elim-name) (level-zero)))
           (rec-us (if large (cons elim-name us) us))
           (rec-levels (mapcar #'mk-param rec-us))
           (lv (iw-level-args w))
           (types (iw-types w))
           (all-ctors (loop for tw in types append (itw-ctors tw)))
           (motives
             (loop for tw in types
                   for j from 0
                   collect (let* ((idx (itw-indices tw))
                                  (iname (ind-type-spec-name (itw-spec tw)))
                                  (tt (fresh-local (name-str (anonymous-name) "t")
                                                   (apply #'mk-app* (mk-const iname lv)
                                                          (append params idx)))))
                             (fresh-local (name-str (anonymous-name)
                                                    (if (rest types)
                                                        (format nil "motive_~D" (1+ j))
                                                        "motive"))
                                          (%mk-pis (append idx (list tt)) (mk-sort elim-level))))))
           (minors
             (loop for cw in all-ctors
                   collect
                   (let* ((cname (ind-ctor-spec-name (cw-spec cw)))
                          (ihs (loop for (b ys pos idx) in (cw-rec-fields cw)
                                     collect (fresh-local
                                              (name-str (anonymous-name) "ih")
                                              (%mk-pis ys (mk-app (apply #'mk-app* (nth pos motives) idx)
                                                                  (apply #'mk-app* b ys)))))))
                     (fresh-local (name-str (anonymous-name)
                                            (let ((c (name-component cname)))
                                              (if (stringp c) c "minor")))
                                  (%mk-pis (append (cw-fields cw) ihs)
                                           (mk-app (apply #'mk-app* (nth (cw-owner cw) motives)
                                                          (cw-result-idx cw))
                                                   (apply #'mk-app* (mk-const cname lv)
                                                          (append params (cw-fields cw)))))))))
           (prefix (append params motives minors)))
      (flet ((rec-const (pos)
               (mk-const (recursor-name (ind-type-spec-name (itw-spec (nth pos types)))) rec-levels)))
        (loop for tw in types
              for j from 0
              collect
              (let* ((idx (itw-indices tw))
                     (iname (ind-type-spec-name (itw-spec tw)))
                     (major (fresh-local (name-str (anonymous-name) "t")
                                         (apply #'mk-app* (mk-const iname lv) (append params idx))))
                     (type (%mk-pis (append prefix idx (list major))
                                    (mk-app (apply #'mk-app* (nth j motives) idx) major)))
                     (rules '()) (rule-types '()))
                (when with-rules
                  (dolist (cw (itw-ctors tw))
                    (let* ((cname (ind-ctor-spec-name (cw-spec cw)))
                           (minor (nth (position cw all-ctors) minors))
                           (ih-vals (loop for (b ys pos idx2) in (cw-rec-fields cw)
                                          collect (%mk-lams ys (mk-app (apply #'mk-app* (rec-const pos)
                                                                              (append prefix idx2))
                                                                       (apply #'mk-app* b ys)))))
                           (rhs (%mk-lams (append prefix (cw-fields cw))
                                          (apply #'mk-app* minor (append (cw-fields cw) ih-vals))))
                           (rule-type (%mk-pis (append prefix (cw-fields cw))
                                               (mk-app (apply #'mk-app* (nth j motives) (cw-result-idx cw))
                                                       (apply #'mk-app* (mk-const cname lv)
                                                              (append params (cw-fields cw)))))))
                      (unless (and (%closed-object-p rhs) (%closed-object-p rule-type))
                        (invariant "generated rule for ~A is not closed" (%nm cname)))
                      (push (%make-recursor-rule cname (length (cw-fields cw)) rhs) rules)
                      (push rule-type rule-types))))
                (unless (%closed-object-p type)
                  (invariant "generated recursor type for ~A is not closed" (%nm iname)))
                (make-gen-rec
                 :name (recursor-name iname) :level-params rec-us :type type
                 :rule-types (nreverse rule-types)
                 :val (%make-recursor-val iname (iw-names w) (iw-p w) (length idx)
                                          (length types) (length all-ctors)
                                          (nreverse rules) k))))))))

(defun %self-check-recursors (gens)
  "Defence in depth: each generated recursor type is a type, and each rule
rhs has the type that iota needs.  The checks above imply both, so a failure
is a kernel bug (INVARIANT, verdict UNKNOWN), never a rejection of the input."
  (with-rule (ind-rec)
    (dolist (g gens)
      (let ((*level-params* (gr-level-params g)))
        (unless (sort-p (whnf (infer-type (gr-type g))))
          (invariant "generated recursor type of ~A is not a type" (%nm (gr-name g))))
        (loop for rule in (recursor-val-rules (gr-val g))
              for rt in (gr-rule-types g)
              do (unless (defeq-p (infer-type (recursor-rule-rhs rule)) rt)
                   (invariant "generated rule ~A of ~A is ill typed"
                              (%nm (recursor-rule-ctor rule)) (%nm (gr-name g)))))))))

;;; ------------------------------------------------------------------
;;; I-EXPORT

(defun %claim= (what claimed derived)
  (unless (equal claimed derived)
    (reject "export data mismatch: ~A is ~S, derived ~S" what claimed derived)))

(defun %names= (what claimed derived)
  (unless (and (listp claimed) (= (length claimed) (length derived))
               (every #'eq claimed derived))
    (reject "export data mismatch: ~A is ~{~A~^ ~}, derived ~{~A~^ ~}" what
            (mapcar (lambda (n) (if (name-p n) (%nm n) n)) (if (listp claimed) claimed (list claimed)))
            (mapcar #'%nm derived))))

(defun %claimed-expr= (what claimed generated &key rule-type)
  "CLAIMED must be well typed and definitionally equal to GENERATED.  Syntactic
equality is tried first.  For a rhs, RULE-TYPE is its required type, and the
claim must have that type before the conversion check, so that conversion
never sees an ill-typed term (rec-rule-proof-irrel)."
  (unless (expr-p claimed) (malformed "export data: ~A is not an expression" what))
  (unless (expr-equal claimed generated)
    (unless (%closed-object-p claimed)
      (malformed "export data: ~A is not closed" what))
    (if rule-type
        (unless (defeq-p (infer-type claimed) rule-type)
          (reject "export data mismatch: ~A does not have the type of a recursor rule" what))
        (ensure-sort (infer-type claimed)))
    (unless (defeq-p claimed generated)
      (reject "export data mismatch: ~A is not the generated one" what))))

(defun %elim-name-from-claims (w claims large)
  "The elimination universe name: the first level parameter of the claimed
recursors.  All claimed recursors must agree."
  (with-rule (ind-export)
   (let ((us (iw-us w)) (name nil))
    (dolist (rc (inductive-claims-recs claims) name)
      (let ((lps (rec-claim-level-params rc)))
        (unless (listp lps) (malformed "export data: bad level parameters"))
        (cond
          (large
           (unless (and (= (length lps) (1+ (length us)))
                        (every #'eq (rest lps) us)
                        (name-p (first lps))
                        (not (member (first lps) us :test #'eq)))
             (reject "export data mismatch: the level parameters of ~A are not (u ~{~A~^ ~})"
                     (if (name-p (rec-claim-name rc)) (%nm (rec-claim-name rc)) "?")
                     (mapcar #'%nm us)))
           (when (and name (not (eq name (first lps))))
             (reject "export data mismatch: the recursors use different elimination universes"))
           (setf name (first lps)))
          (t (%names= "the level parameters of a recursor" lps us))))))))

(defun %compare-claims (w claims gens k &key (num-nested 0))
  (with-rule (ind-export)
    (let* ((us (iw-us w)) (p (iw-p w)) (names (iw-names w))
           (types (iw-types w))
           (all-ctors (loop for tw in types append (itw-ctors tw))))
      ;; Types.
      (unless (= (length (inductive-claims-types claims)) (length types))
        (reject "export data mismatch: number of types"))
      (loop for tc in (inductive-claims-types claims)
            for tw in types
            do (let ((n (%nm (ind-type-spec-name (itw-spec tw)))))
                 (unless (eq (type-claim-name tc) (ind-type-spec-name (itw-spec tw)))
                   (reject "export data mismatch: type name ~A" n))
                 (%names= (format nil "levelParams of ~A" n) (type-claim-level-params tc) us)
                 (unless (eq (type-claim-type tc) (ind-type-spec-type (itw-spec tw)))
                   (reject "export data mismatch: type of ~A" n))
                 (%claim= (format nil "numParams of ~A" n) (type-claim-num-params tc) p)
                 (%claim= (format nil "numIndices of ~A" n) (type-claim-num-indices tc)
                          (length (itw-indices tw)))
                 (%names= (format nil "all of ~A" n) (type-claim-all tc) names)
                 (%names= (format nil "ctors of ~A" n) (type-claim-ctors tc)
                          (mapcar (lambda (cw) (ind-ctor-spec-name (cw-spec cw))) (itw-ctors tw)))
                 (%claim= (format nil "numNested of ~A" n) (type-claim-num-nested tc) num-nested)
                 (%claim= (format nil "isRec of ~A" n) (type-claim-is-rec tc) (itw-is-rec tw))
                 (if (itw-flags tw)
                     (let ((cf (type-claim-flags tc)) (df (itw-flags tw)))
                       (unless (and (ind-flags-p cf)
                                    (eq (ind-flags-is-impredicative cf) (ind-flags-is-impredicative df))
                                    (eq (ind-flags-is-k cf) (ind-flags-is-k df))
                                    (eq (ind-flags-has-projections cf) (ind-flags-has-projections df))
                                    (eq (ind-flags-has-eta cf) (ind-flags-has-eta df))
                                    (eq (ind-flags-has-large-elim cf) (ind-flags-has-large-elim df)))
                         (reject "export data mismatch: feature flags of ~A" n)))
                     (%claim= (format nil "isReflexive of ~A" n) (type-claim-is-reflexive tc)
                              (itw-is-reflexive tw)))))
      ;; Constructors: one claim per derived constructor, by name.
      (unless (= (length (inductive-claims-ctors claims)) (length all-ctors))
        (reject "export data mismatch: the record has ~D constructors, the types list ~D"
                (length (inductive-claims-ctors claims)) (length all-ctors)))
      (dolist (cc (inductive-claims-ctors claims))
        (let ((cw (find (ctor-claim-name cc) all-ctors
                        :key (lambda (cw) (ind-ctor-spec-name (cw-spec cw))) :test #'eq)))
          (unless cw
            (reject "export data mismatch: constructor ~A belongs to no type of the block"
                    (if (name-p (ctor-claim-name cc)) (%nm (ctor-claim-name cc)) "?")))
          (let ((n (%nm (ctor-claim-name cc))))
            (%names= (format nil "levelParams of ~A" n) (ctor-claim-level-params cc) us)
            (unless (eq (ctor-claim-type cc) (ind-ctor-spec-type (cw-spec cw)))
              (reject "export data mismatch: type of ~A" n))
            (unless (eq (ctor-claim-induct cc) (nth (cw-owner cw) names))
              (reject "export data mismatch: induct of ~A" n))
            (%claim= (format nil "cidx of ~A" n) (ctor-claim-cidx cc) (cw-cidx cw))
            (%claim= (format nil "numParams of ~A" n) (ctor-claim-num-params cc) p)
            (%claim= (format nil "numFields of ~A" n) (ctor-claim-num-fields cc)
                     (length (cw-fields cw))))))
      (when (/= (length (remove-duplicates (mapcar #'ctor-claim-name (inductive-claims-ctors claims))
                                           :test #'eq))
                (length (inductive-claims-ctors claims)))
        (reject "export data mismatch: a constructor record appears twice"))
      ;; Recursors: exactly one claim named I_j.rec per type.
      (unless (= (length (inductive-claims-recs claims)) (length gens))
        (reject "export data mismatch: the record has ~D recursors, expected ~D"
                (length (inductive-claims-recs claims)) (length gens)))
      (dolist (g gens)
        (let* ((rcs (remove (gr-name g) (inductive-claims-recs claims)
                            :key #'rec-claim-name :test-not #'eq))
               (rc (first rcs))
               (rv (gr-val g))
               (n (%nm (gr-name g))))
          (unless (= (length rcs) 1)
            (reject "export data mismatch: expected exactly one recursor named ~A" n))
          (%names= (format nil "levelParams of ~A" n) (rec-claim-level-params rc) (gr-level-params g))
          (%names= (format nil "all of ~A" n) (rec-claim-all rc) names)
          (%claim= (format nil "numParams of ~A" n) (rec-claim-num-params rc) p)
          (%claim= (format nil "numIndices of ~A" n) (rec-claim-num-indices rc)
                   (recursor-val-num-indices rv))
          (%claim= (format nil "numMotives of ~A" n) (rec-claim-num-motives rc)
                   (recursor-val-num-motives rv))
          (%claim= (format nil "numMinors of ~A" n) (rec-claim-num-minors rc)
                   (recursor-val-num-minors rv))
          (%claim= (format nil "k of ~A" n) (rec-claim-k rc) k)
          (let ((*level-params* (gr-level-params g)))
            (%claimed-expr= (format nil "the type of ~A" n) (rec-claim-type rc) (gr-type g))
            (let ((rules (rec-claim-rules rc)))
              (unless (and (listp rules) (= (length rules) (length (recursor-val-rules rv))))
                (reject "export data mismatch: number of rules of ~A" n))
              (loop for r in rules
                    for gr in (recursor-val-rules rv)
                    for rt in (gr-rule-types g)
                    do (unless (and (listp r) (= (length r) 3))
                         (malformed "export data: bad rule of ~A" n))
                       (destructuring-bind (ctor nfields rhs) r
                         (unless (eq ctor (recursor-rule-ctor gr))
                           (reject "export data mismatch: rule order of ~A" n))
                         (%claim= (format nil "nfields of the rule ~A" (%nm ctor))
                                  nfields (recursor-rule-nfields gr))
                         (%claimed-expr= (format nil "the rhs of the rule ~A" (%nm ctor))
                                         rhs (recursor-rule-rhs gr) :rule-type rt))))))))))

;;; ------------------------------------------------------------------
;;; Entry point

(defun %block-axioms (env exprs block-names)
  (let ((acc '()))
    (dolist (e exprs)
      (dolist (c (expr-dependencies-in env e))
        (unless (member c block-names :test #'eq)
          (let ((info (env-lookup env c)))
            (unless info
              (invariant "axiom tracking: constant ~A not in environment" (%nm c)))
            (dolist (a (constant-axioms info)) (pushnew a acc :test #'eq))))))
    (cl:sort acc #'string< :key #'name-to-string)))

(defun %block-extensions (env exprs block-names used)
  "The extension IDs of the block: USED plus those of the constants that its
types use (as %BLOCK-AXIOMS)."
  (let ((acc (copy-list used)))
    (dolist (e exprs)
      (dolist (c (expr-dependencies-in env e))
        (unless (member c block-names :test #'eq)
          (let ((info (env-lookup env c)))
            (unless info
              (invariant "extension tracking: constant ~A not in environment" (%nm c)))
            (dolist (x (constant-extensions info)) (pushnew x acc :test #'string=))))))
    (cl:sort acc #'string<)))

(defun %stage (ext infos)
  "Add INFOS to the staging extension EXT and start a new conversion cache:
the environment changed, so R-CACHE-1 needs a new table."
  (dolist (i infos) (%env-add ext i))
  (setf *defeq-cache* (make-term-table)
        *infer-cache* (and *infer-cache* (cons *level-params* (make-term-table)))
        *whnf-cache* (and *whnf-cache* (list *level-params* (make-term-table) (make-term-table)))))

(defun check-inductive (env decl &key (fuel +default-fuel+))
  "Check the inductive declaration DECL against ENV.  Return the list of the
new CONSTANT-INFOs (types, constructors, recursors), or signal a condition.
ENV is not modified.  A block with nested occurrences is translated to a
mutual block first (nested.lisp, I-NESTED); the translated block is checked,
and its recursors are translated back."
  (check-type decl inductive-decl)
  (let* ((us (inductive-decl-level-params decl))
         (p (inductive-decl-num-params decl))
         (specs (inductive-decl-types decl))
         (names (mapcar #'ind-type-spec-name specs))
         (claims (inductive-decl-claims decl)))
    ;; I-FRESH and D-UPARAMS.
    (with-rule (ind-fresh)
      (unless specs (reject "an inductive declaration must declare at least one type"))
      (let ((all (append names
                         (loop for s in specs append (mapcar #'ind-ctor-spec-name (ind-type-spec-ctors s)))
                         (mapcar #'recursor-name names))))
        (dolist (n all)
          (when (env-lookup env n) (reject "constant ~A is already declared" (%nm n))))
        (unless (= (length all) (length (remove-duplicates all :test #'eq)))
          (reject "duplicate name in the inductive declaration of ~A" (%nm (first names))))))
    (with-rule (decl-uparams)
      (unless (every #'name-p us) (malformed "universe parameters must be names"))
      (unless (= (length us) (length (remove-duplicates us :test #'eq)))
        (reject "duplicate universe parameter in ~A" (%nm (first names)))))
    (unless (typep p '(integer 0)) (malformed "the number of parameters must be a natural number"))
    ;; I-CLOSED.
    (with-rule (ind-closed)
      (dolist (s specs)
        (dolist (e (cons (ind-type-spec-type s) (mapcar #'ind-ctor-spec-type (ind-type-spec-ctors s))))
          (unless (expr-closed-p e) (malformed "a type in the block has a loose bound variable"))
          (when (expr-has-fvar e) (malformed "a type in the block contains a free variable")))))
    ;; I-NESTED: translate a block with nested occurrences (nested.lisp).
    (let ((ni (nested-translate env decl)))
      (when ni
        (with-rule (ind-fresh)
          (let ((block (append names
                               (loop for s in specs append (mapcar #'ind-ctor-spec-name (ind-type-spec-ctors s)))
                               (mapcar #'recursor-name names))))
            (loop for k from 1 to (length (ni-auxes ni))
                  for n = (nested-rec-name (first names) k)
                  do (when (or (env-lookup env n) (member n block :test #'eq))
                       (reject "constant ~A is already declared" (%nm n)))))))
      (%check-block env decl (if ni (ni-aux-decl ni) decl) ni claims fuel))))

(defun %original-view (w specs)
  "The view of a nested block for I-EXPORT: the first types of the checked
translated block W, with the original specs SPECS."
  (make-ind-work
   :us (iw-us w) :p (iw-p w) :names (mapcar #'ind-type-spec-name specs)
   :level-args (iw-level-args w) :params (iw-params w) :level (iw-level w)
   :allow-higher (iw-allow-higher w)
   :types (loop for tw in (iw-types w)
                for s in specs
                collect (make-ind-type-work
                         :spec s :indices (itw-indices tw)
                         :is-rec (itw-is-rec tw) :is-reflexive (itw-is-reflexive tw)
                         :flags (itw-flags tw)
                         :ctors (loop for cw in (itw-ctors tw)
                                      for cs in (ind-type-spec-ctors s)
                                      collect (make-ctor-work
                                               :spec cs :owner (cw-owner cw) :cidx (cw-cidx cw)
                                               :fields (cw-fields cw)))))))

(defun %extract-block-flags-32 (env orig-count claims ni)
  "When CLAIMS carries format 3.2.0 IND-FLAGS, return one IND-FLAGS per type
of the checked block (original + auxiliary), checking mutual agreement."
  (when (and claims
             (listp (inductive-claims-types claims))
             (inductive-claims-types claims)
             (ind-flags-p (type-claim-flags (first (inductive-claims-types claims)))))
    (let ((tcs (inductive-claims-types claims)))
      (unless (= (length tcs) orig-count)
        (reject "export data mismatch: number of types"))
      (let* ((orig-fls (mapcar (lambda (tc)
                                 (or (and (ind-flags-p (type-claim-flags tc))
                                          (type-claim-flags tc))
                                     (reject "export data mismatch: missing inductive feature flags")))
                               tcs))
             (f0 (first orig-fls))
             (imp0 (ind-flags-is-impredicative f0))
             (large0 (ind-flags-has-large-elim f0)))
        (dolist (f (rest orig-fls))
          (unless (eq (ind-flags-is-impredicative f) imp0)
            (reject "mutual inductive types must agree on isImpredicative"))
          (unless (eq (ind-flags-has-large-elim f) large0)
            (reject "mutual inductive types must agree on hasLargeElim")))
        (if (null ni)
            orig-fls
            (append orig-fls
                    (mapcar (lambda (a)
                              (let* ((jinfo (env-lookup env (na-j-name a)))
                                     (jiv (and jinfo (eq (constant-kind jinfo) :inductive)
                                               (constant-extra jinfo)))
                                     (jfl (and (inductive-val-p jiv) (inductive-val-flags jiv))))
                                (make-ind-flags
                                 :is-impredicative imp0
                                 :is-k (and jfl (ind-flags-is-k jfl))
                                 :has-projections (if jfl
                                                      (ind-flags-has-projections jfl)
                                                      (and (inductive-val-p jiv)
                                                           (zerop (inductive-val-num-indices jiv))
                                                           (= (length (inductive-val-ctors jiv)) 1)))
                                 :has-eta nil
                                 :has-large-elim large0)))
                            (ni-auxes ni))))))))

(defun %validate-flags-32 (w block-rec fls)
  "Validate format 3.2.0 per-inductive feature flags FLS against W."
  (let ((ntypes (length (iw-types w)))
        (lvl (iw-level w)))
    (loop for tw in (iw-types w)
          for f in fls
          do (let ((m (length (itw-ctors tw)))
                   (nidx (length (itw-indices tw)))
                   (imp (ind-flags-is-impredicative f))
                   (ik (ind-flags-is-k f))
                   (proj (ind-flags-has-projections f))
                   (eta (ind-flags-has-eta f))
                   (large (ind-flags-has-large-elim f)))
               (when (and proj (not (and (= m 1) (zerop nidx) (not imp))))
                 (reject "inductive type cannot have projections"))
               (when (and eta (not (and proj (not block-rec))))
                 (reject "inductive type cannot have eta"))
               (when (and ik (not (and (= ntypes 1)
                                       (%level-zero-equiv-p lvl)
                                       (= m 1)
                                       (null (cw-fields (first (itw-ctors tw)))))))
                 (reject "inductive type cannot be marked isK"))
               (when (and large
                          (or imp
                              (and (not (level<= (level-of-nat 1) lvl))
                                   (not (and (= ntypes 1)
                                             (or (zerop m)
                                                 (and (= m 1) (or eta ik))))))))
                 (reject "inductive type cannot have large elimination"))))))

(defun %check-original-ctors (w specs)
  "I-NESTED, I-CTOR.  The original constructor types of a nested block enter
the environment, but the rules checked their translations.  So check that
each original type is a type, and that its parameter types are the
parameter types of the block."
  (with-rule (ind-ctor)
    (dolist (s specs)
      (dolist (cs (ind-type-spec-ctors s))
        (let ((ty (ind-ctor-spec-type cs))
              (cname (%nm (ind-ctor-spec-name cs))))
          (ensure-sort (infer-type ty))
          (dolist (x (iw-params w))
            (unless (pi-p ty)
              (reject "constructor ~A has fewer than ~D parameters" cname (iw-p w)))
            (let ((dom (binder-type ty)))
              (unless (defeq-p dom (fvar-type x))
                (reject "a parameter of constructor ~A differs from the parameter of its type" cname)))
            (setf ty (instantiate1 (binder-body ty) x))))))))

(defun %check-block (env decl core ni claims fuel)
  "Check the block CORE: DECL itself, or its translation NI (nested.lisp).
Return the new CONSTANT-INFOs of DECL."
  (let* ((us (inductive-decl-level-params decl))
         (p (inductive-decl-num-params decl))
         (specs (inductive-decl-types decl))
         (names (mapcar #'ind-type-spec-name specs))
         (core-specs (inductive-decl-types core))
         (core-names (mapcar #'ind-type-spec-name core-specs))
         (spec-exprs (loop for s in specs
                           collect (ind-type-spec-type s)
                           append (mapcar #'ind-ctor-spec-type (ind-type-spec-ctors s))))
         (ext (%make-extension env))
         (w (make-ind-work :us us :p p :names core-names :level-args (mapcar #'mk-param us)
                           :types (mapcar (lambda (s) (make-ind-type-work :spec s)) core-specs)))
         ;; The staged copies of the types carry no axioms.  The final
         ;; constants get the axioms of the block, computed after the
         ;; checks have established that every constant used exists.
         (axioms '())
         (*extensions-used* '()))
    (with-checking-context (ext us :fuel fuel)
      (let ((flags-32 (%extract-block-flags-32 env (length specs) claims ni)))
        ;; I-TYPE, I-MUTUAL.
        (%check-types w)
        (if flags-32
            (let ((imp0 (ind-flags-is-impredicative (first flags-32))))
              (when (and imp0 (not (%level-zero-equiv-p (iw-level w))))
                (reject "an impredicative inductive type must live in Prop"))
              (setf (iw-allow-higher w) imp0))
            (setf (iw-allow-higher w) (%level-zero-equiv-p (iw-level w))))
        (labels ((type-info (tw all)
                   (let ((s (itw-spec tw)))
                     (%make-constant-info (ind-type-spec-name s) :inductive us (ind-type-spec-type s)
                                          nil 0 nil axioms
                                          (%make-inductive-val
                                           p (length (itw-indices tw)) all
                                           (mapcar #'ind-ctor-spec-name (ind-type-spec-ctors s))
                                           (and (itw-is-rec tw) t) (and (itw-is-reflexive tw) t)
                                           (iw-level w) (itw-flags tw)))))
                 (ctor-infos (tws)
                   (loop for tw in tws
                         append (loop for cw in (itw-ctors tw)
                                      collect (%make-constant-info
                                               (ind-ctor-spec-name (cw-spec cw)) :constructor us
                                               (ind-ctor-spec-type (cw-spec cw)) nil 0 nil axioms
                                               (%make-constructor-val
                                                (ind-type-spec-name (itw-spec tw))
                                                (cw-cidx cw) p (length (cw-fields cw)))))))
                 (rec-infos (gens)
                   (mapcar (lambda (g)
                             (%make-constant-info (gr-name g) :recursor (gr-level-params g)
                                                  (gr-type g) nil 0 nil axioms (gr-val g)))
                           gens)))
          (%stage ext (mapcar (lambda (tw) (type-info tw core-names)) (iw-types w)))
          ;; I-CTOR, I-UNIV, I-POS, I-RESULT.
          (loop for tw in (iw-types w)
                for owner from 0
                do (setf (itw-ctors tw)
                         (loop for cs in (ind-type-spec-ctors (itw-spec tw))
                               for cidx from 0
                               collect (%check-ctor w tw cs cidx owner))))
          ;; isRec and isReflexive are properties of the whole block, as in
          ;; the reference kernel: a type of a mutual block is recursive when
          ;; some constructor of the block has a recursive field.  For a nested
          ;; block, this is the translated block (Lean v4.36.0).
          (let* ((all-ctors (loop for tw in (iw-types w) append (itw-ctors tw)))
                 (block-rec (and (some #'cw-rec-fields all-ctors) t))
                 (block-reflexive (and (some (lambda (cw) (some #'second (cw-rec-fields cw))) all-ctors) t)))
            (when flags-32
              (%validate-flags-32 w block-rec flags-32))
            (loop for tw in (iw-types w)
                  for fl in (or flags-32 (make-list (length (iw-types w)) :initial-element nil))
                  do (setf (itw-is-rec tw) block-rec
                           (itw-is-reflexive tw) block-reflexive
                           (itw-flags tw) fl)))
          ;; Final type and constructor constants, in a new extension.
          (setf axioms (%block-axioms env (loop for s in core-specs
                                                collect (ind-type-spec-type s)
                                                append (mapcar #'ind-ctor-spec-type
                                                               (ind-type-spec-ctors s)))
                                      core-names))
          (let* ((type-infos (mapcar (lambda (tw) (type-info tw core-names)) (iw-types w)))
                 (ctor-infos (ctor-infos (iw-types w)))
                 (ext2 (%make-extension env)))
            (setf *env* ext2)
            (%stage ext2 (append type-infos ctor-infos))
            ;; I-ELIM, I-K, I-REC.
            (let* ((large (if flags-32
                              (ind-flags-has-large-elim (first flags-32))
                              (%large-elim-p w)))
                   (k (if flags-32
                          (ind-flags-is-k (first flags-32))
                          (%k-target-p w)))
                   (with-rules (if flags-32 large t))
                   (elim-name (and large
                                   (or (and claims (%elim-name-from-claims w claims large))
                                       (%fresh-param-name us))))
                   (gens (progn (when (and claims (not large)) (%elim-name-from-claims w claims large))
                                (%generate-recursors w elim-name large k :with-rules with-rules)))
                   (rec-infos (rec-infos gens)))
              (%stage ext2 rec-infos)
              (%self-check-recursors gens)
              (when ni
                ;; I-NESTED: translate back.  The original types (with the flags
                ;; of the translated block), the original constructor types and
                ;; the translated-back recursors go into a new extension that
                ;; has no auxiliary constant.  They are checked again there.
                (let ((ext3t (%make-extension env))
                      (ext3 (%make-extension env)))
                  (setf w (%original-view w specs)
                        axioms '()
                        type-infos (mapcar (lambda (tw) (type-info tw names)) (iw-types w))
                        *env* ext3t)
                  ;; I-CTOR checks original constructor types in E, I (without
                  ;; constructors in scope) before %block-axioms reads env.
                  (%stage ext3t type-infos)
                  (%check-original-ctors w specs)
                  (setf axioms (%block-axioms env spec-exprs names)
                        type-infos (mapcar (lambda (tw) (type-info tw names)) (iw-types w))
                        ctor-infos (ctor-infos (iw-types w))
                        *env* ext3)
                  (%stage ext3 (append type-infos ctor-infos))
                  (nested-check-bodies ni)
                  (setf gens (nested-restore-recursors ni gens names)
                        rec-infos (rec-infos gens))
                  (%stage ext3 rec-infos)
                  (%self-check-recursors gens)))
              ;; I-EXPORT.
              (when claims
                (%compare-claims w claims gens k :num-nested (if ni (length (ni-auxes ni)) 0)))
              ;; Extension IDs (SPECIFICATION.md §9.5): known only now, after
              ;; every check of the block.  Every constant of the block gets
              ;; the same set, as for axioms.
              (let ((exts (%block-extensions env spec-exprs names *extensions-used*)))
                (mapcar (lambda (i) (%constant-with-extensions i exts))
                        (append type-infos ctor-infos rec-infos))))))))))

(defun add-inductive (env decl &key (fuel +default-fuel+))
  "Check DECL and add all its constants to ENV.  Return the first new
CONSTANT-INFO (the first type of the block)."
  (let ((infos (check-inductive env decl :fuel fuel)))
    (dolist (i infos) (%env-add env i))
    (first infos)))
