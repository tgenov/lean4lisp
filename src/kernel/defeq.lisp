;;;; defeq.lisp -- definitional equality (conversion).
;;;;
;;;; DEFEQ-P is a semi-decision procedure.  T means "the terms are
;;;; definitionally equal": the answer follows from the rules registered
;;;; below plus reflexivity, symmetry and transitivity of the reduction
;;;; closure.  NIL means "this algorithm found no derivation".  NIL is not a
;;;; proof of non-equality (Lean's conversion is undecidable).
;;;;
;;;; Soundness obligation (SOUNDNESS.md §3): each branch that returns T must
;;;; correspond to one of the conversion rules listed in SPECIFICATION.md §6.
;;;; Precondition: both arguments are well-typed in the current context
;;;; (they were checked, or they are reducts of checked terms).
;;;;
;;;; Two rules call INFER-TYPE inside conversion: C-ETA and C-PROOF-IRREL.
;;;; The precondition is needed only for completeness.  INFER-TYPE always
;;;; checks every premise (there is no infer-only mode, SOUNDNESS.md R-K-4).
;;;; So the premises "Γ ⊢ a : T" of these rules are established, not assumed.
;;;; If the precondition is false, INFER-TYPE signals a rejection: the result
;;;; is a false REJECTED, never a false ACCEPTED (SOUNDNESS.md R-PI-1).
;;;;
;;;; Conversion cache [PERF] (ARCHITECTURE.md ADR-007, SOUNDNESS.md R-CACHE-1).
;;;; DEFEQ-P stores each result in *DEFEQ-CACHE* under the key (a, b).  Keys
;;;; are compared with EXPR-EQUAL (a term table, expr.lisp, ADR-040), so a
;;;; rebuilt copy of a pair finds the entry.  The cache lives for one
;;;; declaration.
;;;;   * Key.  Nodes are immutable, and EXPR-EQUAL nodes are the same term of
;;;;     the calculus (they differ at most in binder names and info).  Each FVAR
;;;;     has a unique id and carries its own type, so the local context is part
;;;;     of the term.  *ENV* and *LEVEL-PARAMS* do not change during one
;;;;     declaration.  So the result is a function of the key.
;;;;   * T results.  A T result was derived once; the derivation stays valid.
;;;;   * NIL results.  No branch below returns T because a sub-call returned
;;;;     NIL (a NIL only makes the algorithm try the next rule or give up).  So
;;;;     a cached NIL can never cause a T, and so never an ACCEPTED.
;;;;   * Resource exhaustion.  Fuel and depth exhaustion signal a condition,
;;;;     which unwinds through DEFEQ-P before the store.  So the cache never
;;;;     records a NIL for a computation that did not finish.

(in-package #:lean4lisp.kernel)

(defrule-doc conv-refl :kind :conversion
  :judgment "e ≡ e   (alpha-equivalent terms)" :spec "SPEC §6 C-REFL")
(defrule-doc conv-sort :kind :conversion
  :judgment "u == v  ⟹  Sort u ≡ Sort v" :spec "SPEC §6 C-SORT")
(defrule-doc conv-const :kind :conversion
  :judgment "|ls|=|ls'|, lsᵢ == ls'ᵢ  ⟹  c.{ls} ≡ c.{ls'}" :spec "SPEC §6 C-CONST")
(defrule-doc conv-binder :kind :conversion
  :judgment "A ≡ A',  Γ,x:A ⊢ b[x] ≡ b'[x]  ⟹  (Πx:A.b) ≡ (Πx:A'.b'), same for λ"
  :spec "SPEC §6 C-PI, C-LAM")
(defrule-doc conv-app :kind :conversion
  :judgment "f ≡ f',  aᵢ ≡ a'ᵢ  ⟹  f a₁…aₙ ≡ f' a'₁…a'ₙ" :spec "SPEC §6 C-APP")
(defrule-doc conv-reduce :kind :conversion
  :judgment "a ~>* a',  b ~>* b',  a' ≡ b'  ⟹  a ≡ b" :spec "SPEC §6 C-RED")
(defrule-doc conv-eta :kind :conversion
  :judgment "Γ ⊢ f : Πx:A.B,  Γ,x:A ⊢ b[x] ≡ f x  ⟹  (λx:A.b) ≡ f" :spec "SPEC §6 C-ETA")
(defrule-doc conv-proj :kind :conversion
  :judgment "e ≡ e'  ⟹  proj S i e ≡ proj S i e'" :spec "SPEC §6 C-PROJ")
(defrule-doc conv-eta-struct :kind :conversion
  :judgment "t = c.{ls} ps b₀…bₙ₋₁ (S structure-like, not a proposition),  type(s) ≡ type(t),  proj S i s ≡ bᵢ  ⟹  s ≡ t"
  :spec "SPEC §6 C-ETA-STRUCT")
(defrule-doc conv-unit :kind :conversion
  :judgment "whnf(type(s)) = S.{ls} ps, S structure-like with a constructor of zero fields,  type(s) ≡ type(t)  ⟹  s ≡ t"
  :spec "SPEC §6 C-UNIT")
(defrule-doc conv-proof-irrel :kind :conversion
  :judgment "Γ ⊢ a : T,  Γ ⊢ T : Prop,  Γ ⊢ b : T',  T ≡ T'  ⟹  a ≡ b"
  :spec "SPEC §6 C-PROOF-IRREL")

(defun binder-defeq-p (a b)
  "A and B are both lambdas or both Pis."
  (with-rule (conv-binder)
    (and (defeq-p (binder-type a) (binder-type b))
         (let ((x (fresh-local (binder-name a) (binder-type a))))
           (defeq-p (open-binder (binder-body a) x) (open-binder (binder-body b) x))))))

(defun levels-equiv-p (ls1 ls2)
  (and (= (length ls1) (length ls2))
       (every #'level-equiv ls1 ls2)))

(defun app-congruence-p (a b)
  "Compare two application spines argument by argument."
  (with-rule (conv-app)
    (let ((args-a (get-app-args a))
          (args-b (get-app-args b)))
      (and (= (length args-a) (length args-b))
           (defeq-p (get-app-fn a) (get-app-fn b))
           (every #'defeq-p args-a args-b)))))

(defun eta-p (lam other)
  "Eta: (λx:A. b) ≡ f when f : Πx:A.B.  OTHER is not a lambda.
OTHER is expanded to λx:A'. f x with the domain A' of its own Pi type.  Binder
congruence then checks A ≡ A' before it compares b[x] with f x, so f x is
well typed when it reaches conversion."
  (with-rule (conv-eta)
    (let ((ty (whnf (infer-type other))))
      (and (pi-p ty)
           (binder-defeq-p lam (mk-lam (binder-name ty) (binder-type ty)
                                       (mk-app (lift other 1) (mk-bvar 0))))))))

(defun proposition-p (type)
  "TYPE is a proposition: the whnf of its type is Sort u with u == 0.
The level test is equivalence, not syntax: Sort (imax 1 0) is Prop too."
  (let ((s (whnf (infer-type type))))
    (and (sort-p s) (level-equiv (sort-level s) (level-zero)))))

(defun proof-irrel-p (a b)
  "C-PROOF-IRREL: two proofs of the same proposition are equal.
INFER-TYPE checks A and B fully, so the premises Γ ⊢ a : T and Γ ⊢ b : T'
are derived here (see the file header)."
  (with-rule (conv-proof-irrel)
    (let ((ta (infer-type a)))
      (and (proposition-p ta)
           (defeq-p ta (infer-type b))))))

(defun eta-rec-p (r other)
  "Format 3.2.0 partial-application recursor eta (Lean PR #15374)."
  (let* ((h (get-app-fn r))
         (info (and (const-p h) (env-lookup *env* (const-name h)))))
    (when (and info (eq (constant-kind info) :recursor))
      (let* ((rv (constant-extra info))
             (ind-info (env-lookup *env* (recursor-val-induct rv)))
             (ind-val (and ind-info (eq (constant-kind ind-info) :inductive)
                           (constant-extra ind-info))))
        (when (and (recursor-val-rules rv)
                   (inductive-val-p ind-val)
                   (inductive-val-flags ind-val)
                   (or (recursor-val-k rv)
                       (structure-like-val *env* (recursor-val-induct rv))))
          (let* ((mi (recursor-major-index rv))
                 (cur (length (get-app-args r))))
            (when (<= cur mi)
              (let ((rem (1+ (- mi cur)))
                    (rty (infer-type r))
                    (oty (infer-type other))
                    (r-app r)
                    (o-app other))
                (dotimes (i rem
                            (let ((rred (iota-reduce r-app)))
                              (and rred
                                   (with-rule (conv-eta)
                                     (defeq-p rred o-app)))))
                  (setf rty (whnf rty) oty (whnf oty))
                  (unless (and (pi-p rty) (pi-p oty)
                               (defeq-p (binder-type rty) (binder-type oty)))
                    (return-from eta-rec-p nil))
                  (let ((fv (fresh-local (binder-name rty) (binder-type rty))))
                    (setf rty (open-binder (binder-body rty) fv)
                          oty (open-binder (binder-body oty) fv)
                          r-app (mk-app r-app fv)
                          o-app (mk-app o-app fv))))))))))))

(defun eta-struct-p (s tm)
  "C-ETA-STRUCT, one direction: TM is a constructor application of a
structure-like type (in 3.1.0: full arity, not a proposition; in 3.2.0:
also partial constructor applications, Lean PR #15373)."
  (let* ((h (get-app-fn tm))
         (info (and (const-p h) (env-lookup *env* (const-name h)))))
    (when (and info (eq (constant-kind info) :constructor))
      (let* ((cv (constant-extra info))
             (sname (constructor-val-induct cv))
             (p (constructor-val-num-params cv))
             (nf (constructor-val-num-fields cv))
             (args (get-app-args tm))
             (cur (length args))
             (total (+ p nf)))
        (multiple-value-bind (iv cinfo) (structure-like-val *env* sname)
          (declare (ignore cinfo))
          (when iv
            (if (inductive-val-flags iv)
                (cond
                  ((= cur total)
                   (with-rule (conv-eta-struct)
                     (let ((ty (whnf (infer-type tm))))
                       (and (defeq-p (infer-type s) ty)
                            (loop for i from 0
                                  for b in (nthcdr p args)
                                  always (defeq-p (mk-proj sname i s) b))))))
                  ((< cur total)
                   (with-rule (conv-eta-struct)
                     (let ((ty (infer-type tm)))
                       (when (defeq-p (infer-type s) ty)
                         (let ((s-app s) (t-app tm))
                           (dotimes (i (- total cur)
                                       (loop for j from 0
                                             for b in (nthcdr p (get-app-args t-app))
                                             always (defeq-p (mk-proj sname j s-app) b)))
                             (setf ty (whnf ty))
                             (unless (pi-p ty) (return-from eta-struct-p nil))
                             (let ((fv (fresh-local (binder-name ty) (binder-type ty))))
                               (setf ty (open-binder (binder-body ty) fv)
                                     s-app (mk-app s-app fv)
                                     t-app (mk-app t-app fv))))))))))
                (when (= cur total)
                  (with-rule (conv-eta-struct)
                    (let ((ty (whnf (infer-type tm))))
                      (and (not (struct-instance-prop-p ty))
                           (defeq-p (infer-type s) ty)
                           (loop for i from 0
                                 for b in (nthcdr p args)
                                 always (defeq-p (mk-proj sname i s) b)))))))))))))

(defun %unit-like-type-p (ty &optional peeled)
  "True when TY is unit-like: in format 3.1.0, a zero-field structure-like
type (not peeled); in format 3.2.0, a Π into a unit-like type or a hasEta
structure whose fields are all propositions or unit-like (Lean PR #15372/#16896)."
  (let ((w (whnf ty)))
    (if (pi-p w)
        (let ((fv (fresh-local (binder-name w) (binder-type w))))
          (%unit-like-type-p (open-binder (binder-body w) fv) t))
        (let ((h (get-app-fn w)))
          (when (const-p h)
            (multiple-value-bind (iv cinfo) (structure-like-val *env* (const-name h))
              (when iv
                (let ((nf (constructor-val-num-fields (constant-extra cinfo))))
                  (if (inductive-val-flags iv)
                      (or (zerop nf)
                          (let ((args (get-app-args w))
                                (ls (const-levels h))
                                (p (inductive-val-num-params iv)))
                            (when (and (= (length args) p)
                                       (= (length ls) (length (constant-level-params cinfo))))
                              (let ((r (expr-instantiate-levels
                                        (constant-type cinfo)
                                        (mapcar #'cons (constant-level-params cinfo) ls))))
                                (dolist (a args)
                                  (setf r (whnf r))
                                  (unless (pi-p r) (return-from %unit-like-type-p nil))
                                  (setf r (instantiate1 (binder-body r) a)))
                                (dotimes (i nf t)
                                  (setf r (whnf r))
                                  (unless (pi-p r) (return-from %unit-like-type-p nil))
                                  (let ((dom (binder-type r)))
                                    (unless (or (proposition-p dom) (%unit-like-type-p dom nil))
                                      (return-from %unit-like-type-p nil))
                                    (let ((fv (fresh-local (binder-name r) dom)))
                                      (setf r (open-binder (binder-body r) fv)))))))))
                      (and (not peeled) (zerop nf)))))))))))

(defun unit-like-p (a b)
  "C-UNIT: A and B have the same unit-like type."
  (with-rule (conv-unit)
    (let ((type-a (infer-type a)))
      (and (%unit-like-type-p type-a nil)
           (defeq-p type-a (infer-type b))))))

(defun same-head-const-p (a b)
  (let ((ha (get-app-fn a)) (hb (get-app-fn b)))
    (and (const-p ha) (const-p hb) (eq (const-name ha) (const-name hb)))))

(defun %cache-get (a b)
  "The cached result for (A, B): :EQUAL, :UNEQUAL or NIL (no entry).
The entry of A is an alist (B . result), or, after 16 entries, a term
table from B to the result [PERF].  Keys are compared with EXPR-EQUAL
(MAKE-TERM-TABLE, ADR-040)."
  (and *defeq-cache*
       (let ((entry (gethash a *defeq-cache*)))
         (if (hash-table-p entry)
             (values (gethash b entry))
             (cdr (assoc b entry :test #'expr-equal))))))

(defun %cache-put (a b result)
  (when *defeq-cache*
    (let ((entry (gethash a *defeq-cache*)))
      (cond ((hash-table-p entry) (setf (gethash b entry) result))
            ((< (length entry) 16) (push (cons b result) (gethash a *defeq-cache*)))
            (t (let ((table (make-term-table)))
                 ;; Older entries first, so the newest one wins, as in the alist.
                 (dolist (pair (reverse entry)) (setf (gethash (car pair) table) (cdr pair)))
                 (setf (gethash b table) result
                       (gethash a *defeq-cache*) table)))))))

(defun defeq-p (a b)
  "T if A and B are definitionally equal (see the file header)."
  (let ((cached (%cache-get a b)))
    (if cached
        (progn (tick) (eq cached :equal))   ; a hit costs one unit of fuel
        (progn
          (tick)
          (let ((result (with-depth (%defeq-p a b))))
            ;; Reached only on a normal return (see the file header).
            (%cache-put a b (if result :equal :unequal))
            (and result t))))))

(defun beta-zeta (e)
  "Head R-BETA, R-ZETA and R-ZETA-FVAR reduction only (no R-PROJ, R-IOTA or R-DELTA)."
  (loop
    (let ((fn (get-app-fn e)) (args (get-app-args e)))
      (cond
        ((and (lam-p fn) args)
         (tick)
         (with-rule (beta)
           (setf e (apply #'mk-app* (instantiate1 (binder-body fn) (first args)) (rest args)))))
        ((let-expr-p fn)
         (tick)
         (with-rule (zeta)
           (setf e (apply #'mk-app* (instantiate1 (let-body fn) (let-value fn)) args))))
        ((and (fvar-p fn) (fvar-value fn))
         (tick)
         (with-rule (zeta-fvar)
           (setf e (apply #'mk-app* (fvar-value fn) args))))
        (t (return e))))))

(defun proj-struct-eq-p (x y)
  "Lazy delta comparison of projected structures X and Y without forcing
full WHNF of constructors/recursors (OP-8, ADR-031)."
  (with-rule (conv-reduce)
    (loop
      (tick)
      (when (expr-equal x y) (return (with-rule (conv-refl) t)))
      (let ((dx (delta-info x)) (dy (delta-info y)))
        (cond
          ((and (null dx) (null dy))
           (return (proj-congr-p x y)))
          ((null dx)
           (if (constructor-app-p x)
               (return nil)
               (setf y (beta-zeta (unfold y dy)))))
          ((null dy)
           (if (constructor-app-p y)
               (return nil)
               (setf x (beta-zeta (unfold x dx)))))
          ((and (const-p x) (const-p y) (eq (const-name x) (const-name y))
                (with-rule (conv-const) (levels-equiv-p (const-levels x) (const-levels y))))
           (return t))
          ((and (app-p x) (app-p y) (same-head-const-p x y)
                (or (not *use-hints*) (= (delta-class dx) 1))
                (levels-equiv-p (const-levels (get-app-fn x)) (const-levels (get-app-fn y)))
                (app-congruence-p x y))
           (return t))
          (t (case (delta-order dx dy)
               (:a (setf x (beta-zeta (unfold x dx))))
               (:b (setf y (beta-zeta (unfold y dy))))
               (t (setf x (beta-zeta (unfold x dx))
                        y (beta-zeta (unfold y dy)))))))))))

(defun proj-congr-p (a b)
  "Compare projection-headed spines (Proj S i xa) x1..xk and (Proj S i xb) y1..yk
via lazy structure comparison before WHNF-CORE forces full R-PROJ (OP-8)."
  (let ((ha (get-app-fn a)) (hb (get-app-fn b)))
    (and (proj-p ha) (proj-p hb)
         (eq (proj-struct-name ha) (proj-struct-name hb))
         (= (proj-index ha) (proj-index hb))
         (let ((xs (get-app-args a)) (ys (get-app-args b)))
           (and (= (length xs) (length ys))
                (with-rule (conv-proj)
                  (proj-struct-eq-p (beta-zeta (proj-struct ha))
                                    (beta-zeta (proj-struct hb))))
                (with-rule (conv-app) (every #'defeq-p xs ys)))))))

(defun %defeq-p (a b)
  (cond
    ;; Quick checks, no reduction.
    ((expr-equal a b) (with-rule (conv-refl) t))
    ((and (sort-p a) (sort-p b))
     (with-rule (conv-sort) (level-equiv (sort-level a) (sort-level b))))
    ((or (and (lam-p a) (lam-p b)) (and (pi-p a) (pi-p b)))
     (binder-defeq-p a b))
    ((proj-congr-p (beta-zeta a) (beta-zeta b)) t)
    (t
     (let ((a1 (whnf-core a)) (b1 (whnf-core b)))
       (cond
         ((or (not (eq a1 a)) (not (eq b1 b)))
          (with-rule (conv-reduce) (defeq-p a1 b1)))
         ;; C-PROOF-IRREL comes after whnf-core and before lazy delta.
         ;; After whnf-core: beta and zeta are cheap and can make the terms
         ;; syntactically equal, which is cheaper than two inferences.
         ;; Before lazy delta: unfolding is the expensive step and can
         ;; diverge.  Theorem and opaque constants never unfold, so this rule
         ;; is the only way to equate two different proofs.  This order is
         ;; also the reference kernel's order [SRC-K].  The order changes
         ;; only cost and completeness: each branch returns T only through
         ;; its own rule.
         ((proof-irrel-p a1 b1) t)
         (t (lazy-delta-p a1 b1)))))))

(defun %nat-fold-now-p (side other)
  "[PERF] (ADR-028) Lazy delta tries NAT-REDUCE on SIDE now: SIDE has no
free variable, or OTHER cannot unfold by delta.
NAT-REDUCE puts the arguments of SIDE in whnf to find literals.  On an open
term that whnf can be long and find none: iota expands a large literal one
Nat.succ at a time (2^16, 2^32, 2^64 in Init.Data.Range.Polymorphic.SInt,
where the two sides differ only in 16 against Nat.succ 15 under
BitVec.toNat).  While OTHER can unfold, delta and congruence go first, as
in the reference kernel, which folds no open term in lazy delta outside
eagerReduce.  When OTHER is stuck, the open side still folds (ADR-022: the
omega certificates of Init need it).  The choice changes only cost and
completeness: NAT-REDUCE and delta both apply rules."
  (or (not (expr-has-fvar side)) (null (delta-info other))))

(defun lazy-delta-p (a b)
  "A and B are in whnf-core.  Unfold definitions lazily, largest height first.
Unfolding order affects only performance, never the answer's soundness.
Before each delta step, R-NATOP and the succ folding of C-NATLIT
(NAT-REDUCE, literal.lisp) are tried on both sides, as in the reference
kernel; otherwise delta would unfold Nat.add on two literals.  A side with
a free variable waits while the other side can unfold (%NAT-FOLD-NOW-P).

[PERF] The steps run in a loop, as in the reference kernel (ADR-017): each
iteration replaces A or B (or both) by a reduct, so A ≡ A₀ and B ≡ B₀ by
C-RED hold for the current pair at every iteration.  A long unfolding chain
uses one nesting level, not one level per delta step."
  (with-rule (conv-reduce)
    (loop
      (let ((ra (and (%nat-fold-now-p a b) (nat-reduce a)))
            (rb (and (%nat-fold-now-p b a) (nat-reduce b))))
        (when (or ra rb)
          (return (defeq-p (or ra a) (or rb b)))))
      (let ((step (lazy-delta-step a b)))
        (case step
          (:equal (return t))
          (:stuck (return (structural-p a b)))
          (t (setf a (car step) b (cdr step)))))
      ;; Quick checks on the new pair, before full whnf-core forces R-PROJ:
      (when (expr-equal a b) (return (with-rule (conv-refl) t)))
      (when (proj-congr-p a b) (return t))
      (setf a (whnf-core a) b (whnf-core b))
      (when (expr-equal a b) (return (with-rule (conv-refl) t)))
      (let ((cached (%cache-get a b)))
        (when cached (return (eq cached :equal)))))))

(defun lazy-delta-step (a b)
  "One step of lazy delta on A and B (both in whnf-core).  Return :EQUAL if
a rule shows A ≡ B, :STUCK if neither side can unfold, or a cons (A' . B') of
the next pair, where each side is the side itself or the beta-zeta reduct of
its one-step unfolding."
  (let ((da (delta-info a)) (db (delta-info b)))
    (flet ((next-a () (beta-zeta (unfold a da)))
           (next-b () (beta-zeta (unfold b db))))
      (cond
        ((and (null da) (null db)) :stuck)
        ;; The same constant on both sides, with no arguments: C-CONST.
        ;; Without this branch the congruence branch below compared the same
        ;; pair again (a spine with no arguments is its own head), and the
        ;; recursion ended only at the depth limit (arena-corpus.md,
        ;; Init.Data.Nat.Gcd, Nat.gcd._unary.eq_def: two PSigma.casesOn with
        ;; equivalent but syntactically different levels).
        ((and (const-p a) (const-p b) (eq (const-name b) (const-name a))
              (with-rule (conv-const) (levels-equiv-p (const-levels a) (const-levels b))))
         :equal)
        ;; Same constant head on both sides, regular class: try congruence
        ;; before unfolding (the reference kernel does this only for a
        ;; regular hint; an abbreviation unfolds at once).
        ((and da db (app-p a) (app-p b) (same-head-const-p a b)
              (or (not *use-hints*) (= (delta-class da) 1))
              (levels-equiv-p (const-levels (get-app-fn a)) (const-levels (get-app-fn b)))
              (app-congruence-p a b))
         :equal)
        (t (case (delta-order da db)
             (:a (cons (next-a) b))
             (:b (cons a (next-b)))
             (t (cons (next-a) (next-b)))))))))

(defun delta-class (info)
  "The unfolding class of a constant that delta may unfold [PERF]: 2 for a
definition with the hint :ABBREV, 0 for a theorem or a definition with the
hint :OPAQUE, 1 for every other definition (ARCHITECTURE.md ADR-019).  The
class orders unfolding only; DELTA-INFO alone decides what can unfold."
  (cond ((not (eq (constant-kind info) :definition)) 0)
        ((eq (constant-hint info) :abbrev) 2)
        ((eq (constant-hint info) :opaque) 0)
        (t 1)))

(defun delta-order (da db)
  "Which side lazy delta unfolds: :A, :B or :BOTH.  DA or DB is NIL when that
side cannot unfold.  The order of the reference kernel: an abbreviation
first, an opaque-class constant last, else the larger height first, and
both sides at equal height."
  (cond ((null db) :a)
        ((null da) :b)
        (t (let ((ca (if *use-hints* (delta-class da) 1))
                 (cb (if *use-hints* (delta-class db) 1)))
             (cond ((> ca cb) :a)
                   ((< ca cb) :b)
                   ((/= ca 1) :both)
                   ((> (constant-height da) (constant-height db)) :a)
                   ((< (constant-height da) (constant-height db)) :b)
                   (t :both))))))

(defun structural-p (a b)
  "A and B are in whnf.  Compare their head structure."
  (cond
    ((and (sort-p a) (sort-p b))
     (with-rule (conv-sort) (level-equiv (sort-level a) (sort-level b))))
    ((or (and (lam-p a) (lam-p b)) (and (pi-p a) (pi-p b)))
     (binder-defeq-p a b))
    ((and (fvar-p a) (fvar-p b) (= (fvar-id a) (fvar-id b))) t)
    ((and (const-p a) (const-p b) (eq (const-name a) (const-name b))
          (with-rule (conv-const) (levels-equiv-p (const-levels a) (const-levels b))))
     t)
    ((and (proj-p a) (proj-p b) (eq (proj-struct-name a) (proj-struct-name b))
          (= (proj-index a) (proj-index b))
          (with-rule (conv-proj) (defeq-p (proj-struct a) (proj-struct b))))
     t)
    ((and (app-p a) (app-p b) (app-congruence-p a b)) t)
    ((and (lam-p a) (not (lam-p b))) (eta-p a b))
    ((and (lam-p b) (not (lam-p a))) (eta-p b a))
    ;; C-NATLIT, C-STRLIT, format 3.2.0 ByteArrayLit / String (literal.lisp).
    ;; When literal-defeq-p returns NIL (e.g. ByteArrayLit or 3.2.0 StrLit
    ;; against a constructor), fall through to structure eta below.
    ((and (or (nat-lit-p a) (nat-lit-p b) (str-lit-p a) (str-lit-p b)
              (byte-array-lit-p a) (byte-array-lit-p b))
          (literal-defeq-p a b))
     t)
    ((eta-rec-p a b) t)
    ((eta-rec-p b a) t)
    ((eta-struct-p a b) t)
    ((eta-struct-p b a) t)
    ((unit-like-p a b) t)
    (t nil)))

(defun ensure-defeq (a b)
  "Signal KERNEL-REJECTION unless A ≡ B."
  (unless (defeq-p a b)
    (reject "type mismatch:~%  ~A~%is not definitionally equal to~%  ~A"
            (expr-to-string a) (expr-to-string b)))
  t)
