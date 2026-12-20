;;;; reduce.lisp -- weak-head reduction.
;;;;
;;;; Reduction relation (SPECIFICATION.md §5):
;;;;   beta        (λx:A. b) a            ~>  b[a/x]
;;;;   zeta        let x:A := v; b        ~>  b[v/x]
;;;;   zeta-fvar   x  (a local with value v) ~> v
;;;;   delta       c.{ls}                 ~>  value(c)[ls/params]
;;;;               (definitions and theorems; not axioms, not opaque constants)
;;;;   iota        I.rec ... (c ps bs) ... ~> rhs_c ...   (SPEC §5.1 R-IOTA)
;;;;   iota-k      K-like I.rec on a major premise whose type fixes c ps
;;;;   iota-eta    structure eta on the major premise of a structure recursor
;;;;   proj        proj S i (c ps bs) ~> b_i                (SPEC §5.1 R-PROJ)
;;;;   quot        Quot.lift/Quot.ind on Quot.mk            (SPEC §5.1 R-QUOT)
;;;; WHNF-CORE applies beta, zeta and iota at the head.  Iota reduces the major
;;;; premise with WHNF (so with delta), as the reference kernel does.  WHNF
;;;; adds delta at the head.
;;;;
;;;; Termination is not guaranteed in Lean's type theory (Abel-Coquand
;;;; counterexample, SOUNDNESS.md R-T-1).  Every step consumes one unit of
;;;; *FUEL*.  When fuel runs out the kernel signals RESOURCE-EXHAUSTED, which
;;;; gives the verdict UNKNOWN.  It never answers "not equal" because of fuel.

(in-package #:lean4lisp.kernel)

(declaim (special +byte-array+ +string+))

(defconstant +default-fuel+ 100000000 "Per declaration, 10^8 (ADR-034).")

(defvar *fuel* +default-fuel+
  "Remaining reduction and conversion steps for the current declaration.")

(defvar *env* nil "The environment of the current check.")

(defvar *level-params* '()
  "The universe parameter names of the declaration being checked.")

(defmacro with-fuel ((n) &body body)
  `(let ((*fuel* ,n)) ,@body))

(defvar *defeq-cache* nil
  "NIL, or the conversion cache of the current declaration (defeq.lisp).
WITH-CHECKING-CONTEXT binds a new, empty cache for each check.")

(defvar *infer-cache* nil
  "NIL, or the inference cache of the current declaration (infer.lisp): a
cons (LEVEL-PARAMS . TABLE).  INFER-TYPE uses TABLE only while
*LEVEL-PARAMS* is EQ to LEVEL-PARAMS.  WITH-CHECKING-CONTEXT binds a new,
empty cache for each check.")

(defvar *whnf-cache* nil
  "NIL, or the reduction cache of the current declaration: a list
(LEVEL-PARAMS CORE-TABLE WHNF-TABLE) of term tables (MAKE-TERM-TABLE) from a term to its
WHNF-CORE and its WHNF.  Used only while *LEVEL-PARAMS* is LEVEL-PARAMS.")

(defvar *use-whnf-cache* t
  "When NIL, WITH-CHECKING-CONTEXT binds no reduction cache (lean4lisp check
--no-whnf-cache, for the transparency comparison).")

(defvar *use-defeq-cache* t
  "When NIL, WITH-CHECKING-CONTEXT binds no conversion cache (lean4lisp check
--plain / --no-defeq-cache, IP-4).")

(defvar *use-infer-cache* t
  "When NIL, WITH-CHECKING-CONTEXT binds no inference cache.  For the
transparency comparison on real input (lean4lisp check --no-infer-cache).")

(defvar *use-hints* t
  "When NIL, lazy delta ignores the reducibility hints and orders by the
computed height only (the order before ADR-019).  For the transparency
comparison (lean4lisp check --no-hints).")

(defmacro with-checking-context ((env level-params &key (fuel '+default-fuel+)) &body body)
  `(let* ((*env* ,env) (*level-params* ,level-params) (*fuel* ,fuel)
          (*defeq-cache* (and *use-defeq-cache* (make-term-table)))
          (*infer-cache* (and *use-infer-cache*
                              (cons *level-params* (make-term-table))))
          (*whnf-cache* (and *use-whnf-cache*
                             (list *level-params* (make-term-table) (make-term-table)))))
     (%start-heap-budget)
     ,@body))

(defvar *max-depth* 20000
  "Maximum nesting of INFER-TYPE, WHNF, WHNF-CORE and DEFEQ-P calls.  The shell
raises it to the size of the checking thread's stack (ADR-021).  Exceeding it
signals RESOURCE-EXHAUSTED (verdict UNKNOWN) before the Lisp control stack
can overflow (SOUNDNESS.md R-RES-1).")

(defvar *depth* 0)

(defmacro with-depth (&body body)
  "Run BODY one nesting level deeper; signal RESOURCE-EXHAUSTED at the limit.
[PERF] *DEPTH* is incremented and restored with UNWIND-PROTECT, not bound
with LET, so deep checks do not exhaust SBCL's binding stack (ADR-021)."
  (let ((saved (gensym "SAVED")))
    `(let ((,saved *depth*))
       (when (>= ,saved *max-depth*)
         (error 'resource-exhausted :rule (first *current-rules*)
                                    :message "recursion depth limit reached"))
       (setf *depth* (1+ ,saved))
       (unwind-protect (progn ,@body)
         (setf *depth* ,saved)))))

(defvar *heap-limit* nil
  "NIL, or a list (GROWTH CAP) of byte counts.  A declaration may raise the
live heap by GROWTH over its value at the start of the check, and never above
CAP.  The shell installs NOTE-HEAP-AFTER-GC as a hook that runs after each
garbage collection; when the live heap is above the ceiling, the hook sets
*HEAP-EXCEEDED*, and the next fuel tick signals RESOURCE-EXHAUSTED (UNKNOWN)
before a fatal heap exhaustion (SOUNDNESS.md R-RES-2, ADR-021).  The kernel
default is NIL (no limit).")

(defvar *heap-live* nil "The dynamic space in use after the last collection.")
(defvar *heap-ceiling* nil "The heap ceiling of the current declaration.")
(defvar *heap-exceeded* nil
  "Set by NOTE-HEAP-AFTER-GC.  TICK clears it when it signals.")
(defvar *heap-soft-ceiling* nil
  "Half of the growth budget of the current declaration: above it, the
reduction cache is emptied (%WITH-REDUCTION-CACHE).")
(defvar *heap-pressure* nil "Set by NOTE-HEAP-AFTER-GC above the soft ceiling.")

(defun note-heap-after-gc ()
  "For SB-EXT:*AFTER-GC-HOOKS* (it may run in another thread, so it reads and
sets only global values): record the live heap and compare it with the
ceiling."
  (let ((used (sb-kernel:dynamic-usage)))
    (setf *heap-live* used)
    (when (and *heap-soft-ceiling* (> used *heap-soft-ceiling*))
      (setf *heap-pressure* t))
    (when (and *heap-ceiling* (> used *heap-ceiling*))
      (setf *heap-exceeded* t))))

(defun %start-heap-budget ()
  "Called when a check starts (WITH-CHECKING-CONTEXT)."
  (when *heap-limit*
    (destructuring-bind (growth cap) *heap-limit*
      (setf *heap-exceeded* nil
            *heap-pressure* nil
            *heap-ceiling* (min cap (+ (or *heap-live* 0) growth))
            *heap-soft-ceiling* (min cap (+ (or *heap-live* 0) (floor growth 2)))))))

(defun %confirm-heap-exceeded ()
  "The after-GC hook found the heap above the ceiling, but a young
collection leaves garbage in the older generations.  Collect everything; if
the live heap is still above the ceiling, signal RESOURCE-EXHAUSTED.  The
ceiling is well below the heap size, so the full collection has room."
  (sb-ext:gc :full t)
  (let ((used (sb-kernel:dynamic-usage)))
    (setf *heap-live* used)
    (when (and *heap-ceiling* (> used *heap-ceiling*))
      (error 'resource-exhausted :rule (first *current-rules*)
                                 :message "heap limit reached"))
    ;; The live heap is now measured exactly: move the ceilings up to it, so
    ;; that garbage in the older generations does not cause a full
    ;; collection after every young one.  The cap still bounds them.
    (when *heap-limit*
      (destructuring-bind (growth cap) *heap-limit*
        (setf *heap-ceiling* (max *heap-ceiling* (min cap (+ used growth)))
              *heap-soft-ceiling* (max (or *heap-soft-ceiling* 0)
                                       (min cap (+ used (floor growth 2)))))))))

(declaim (inline tick))
(defun tick ()
  (let ((f (decf *fuel*)))
    (when (<= f 0)
      (error 'resource-exhausted :rule (first *current-rules*)
                                 :message "reduction fuel exhausted"))
    (when *heap-exceeded*
      (setf *heap-exceeded* nil)
      (%confirm-heap-exceeded))))

(defun bits-words (bits)
  "The fuel cost of a literal step on numbers of at most BITS bits: the
number of 64-bit words, at least 1.  BITS <= 64 costs 1, as one TICK."
  (max 1 (ceiling bits 64)))

(defun tick-units (units)
  "Consume UNITS (at least 1) units of fuel, with the checks of TICK.  The
literal steps charge the size of their numbers (BITS-WORDS), so that the work
and the allocation of one unit of fuel are bounded by a constant
(SPEC §5.1 Termination, SOUNDNESS.md R-RES-3, ADR-026)."
  (decf *fuel* (1- units))
  (tick))

(defrule-doc beta :kind :reduction
  :judgment "(λx:A. b) a  ~>  b[a/x]" :spec "SPEC §5.1 R-BETA")
(defrule-doc zeta :kind :reduction
  :judgment "let x:A := v; b  ~>  b[v/x]" :spec "SPEC §5.1 R-ZETA")
(defrule-doc zeta-fvar :kind :reduction
  :judgment "x  ~>  v   if (x : A := v) ∈ Γ" :spec "SPEC §5.1 R-ZETA-FVAR")
(defrule-doc delta :kind :reduction
  :judgment "c.{ls}  ~>  v[ls/us]   if (def c.{us} : T := v) ∈ E or (theorem c.{us} : T := v) ∈ E"
  :spec "SPEC §5.1 R-DELTA")
(defrule-doc iota :kind :reduction
  :judgment "I.rec.{ls} ps ms fs is m extra  ~>  rhs_c[ls/us] ps ms fs bs extra   if whnf(m) = c ps' bs, c a ctor of I, |bs| = nfields(c)"
  :spec "SPEC §5.1 R-IOTA")
(defrule-doc iota-k :kind :reduction
  :judgment "K-like I.rec: m ~> c.{ls'} ps'   if whnf(type(m)) = I.{ls'} ps' is  and  type(c.{ls'} ps') ≡ type(m)"
  :spec "SPEC §5.1 R-IOTA-K")

(defun %k-major (rv major)
  "R-IOTA-K.  For a K-like recursor, replace MAJOR by the constructor
application c ps that its type determines, if the two types are convertible.
[MATH] The index check (conversion of the types) is required.  Without it, a
hypothesis h : Eq a b with a ≢ b would reduce as Eq.refl a (SOUNDNESS.md
R-K-5).  INFER-TYPE checks fully (no infer-only mode, R-PI-1)."
  (with-rule (iota-k)
    (let* ((mtype (whnf (infer-type major)))
           (head (get-app-fn mtype)))
      (if (not (and (const-p head) (eq (const-name head) (recursor-val-induct rv))))
          major
          (let ((ind (constant-extra (env-lookup *env* (const-name head))))
                (args (get-app-args mtype))
                (p (recursor-val-num-params rv)))
            (if (or (not (inductive-val-p ind)) (< (length args) p)
                    (/= (length (inductive-val-ctors ind)) 1))
                major
                (let ((k (apply #'mk-app* (mk-const (first (inductive-val-ctors ind))
                                                    (const-levels head))
                                (subseq args 0 p))))
                  (if (defeq-p (infer-type k) mtype) k major))))))))

(defrule-doc iota-eta :kind :reduction
  :judgment "I.rec … m …: m ~> c.{ls} ps (proj I 0 m) … (proj I (n-1) m)   if I is structure-like, whnf(type(m)) = I.{ls} ps, I.{ls} ps is not a proposition, m is not a constructor application"
  :spec "SPEC §5.1 R-IOTA-ETA")
(defrule-doc proj-reduce :kind :reduction
  :judgment "proj S i e  ~>  bᵢ   if whnf(e) = c ps b₀ … bₙ₋₁ with c the constructor of S"
  :spec "SPEC §5.1 R-PROJ")

(defun struct-instance-prop-p (type)
  "TYPE is S.{ls} ps with S structure-like.  True when it is a proposition
by its declared result level or by inference (either one suffices; the
test is conservative)."
  (let ((head (get-app-fn type)))
    (or (inductive-prop-p *env* (const-name head) (const-levels head))
        (proposition-p type))))

(defun expand-eta-struct (type e)
  "TYPE = S.{ls} ps, with S structure-like.  Return c.{ls} ps (proj S 0 e)
… (proj S (n-1) e)."
  (let* ((head (get-app-fn type))
         (s (const-name head)))
    (multiple-value-bind (iv cinfo) (structure-like-val *env* s)
      (let ((p (inductive-val-num-params iv))
            (nf (constructor-val-num-fields (constant-extra cinfo))))
        (apply #'mk-app* (mk-const (constant-name cinfo) (const-levels head))
               (append (subseq (get-app-args type) 0 p)
                       (loop for i below nf collect (mk-proj s i e))))))))

(defun %struct-eta-prop-major (rv major)
  "Format 3.2.0 R-IOTA-ETA before WHNF on a proposition major premise
(Lean PR #15371): avoids diverging on non-normalizing proofs."
  (when (not (constructor-app-p major))
    (let ((s (recursor-val-induct rv)))
      (multiple-value-bind (iv cinfo) (structure-like-val *env* s)
        (declare (ignore cinfo))
        (when (and iv (inductive-val-flags iv))
          (let* ((mtype (whnf (infer-type major)))
                 (head (get-app-fn mtype)))
            (when (and (const-p head) (eq (const-name head) s)
                       (= (length (get-app-args mtype)) (inductive-val-num-params iv))
                       (struct-instance-prop-p mtype))
              (with-rule (iota-eta)
                (expand-eta-struct mtype major)))))))))

(defun %struct-eta-major (rv major)
  "R-IOTA-ETA.  If MAJOR is not a constructor application, its type is a
structure-like I.{ls} ps (and in format 3.1.0, not a proposition), return
its eta expansion.  [MATH] Not for propositions in 3.1.0 (R-PROP-1)."
  (with-rule (iota-eta)
    (let ((s (recursor-val-induct rv)))
      (multiple-value-bind (iv cinfo) (structure-like-val *env* s)
        (declare (ignore cinfo))
        (if (not iv)
            major
            (let* ((mtype (whnf (infer-type major)))
                   (head (get-app-fn mtype)))
              (if (and (const-p head) (eq (const-name head) s)
                       (= (length (get-app-args mtype)) (inductive-val-num-params iv))
                       (or (inductive-val-flags iv)
                           (not (struct-instance-prop-p mtype))))
                  (expand-eta-struct mtype major)
                  major)))))))

(defun constructor-app-p (e)
  "The head of E is a constructor constant."
  (let ((h (get-app-fn e)))
    (and (const-p h)
         (let ((info (env-lookup *env* (const-name h))))
           (and info (eq (constant-kind info) :constructor))))))

(defun proj-reduce (e)
  "R-PROJ.  Return the reduct of the projection E, or NIL."
  (with-rule (proj-reduce)
    (let ((c (whnf (proj-struct e))))
      (cond
        ;; Format 3.2.0 ByteArray.0 (byteArrayLit bs) ~> Array.mk.{0} UInt8 [...]
        ((and (byte-array-lit-p c)
              (eq (proj-struct-name e) +byte-array+)
              (zerop (proj-index e))
              (byte-array-shape-p))
         (tick)
         (byte-array-data-expand (byte-array-lit-value c)))
        ;; Format 3.2.0 String.0 (strLit s) ~> byteArrayLit (utf8 s)
        ((and (str-lit-p c)
              (str-v32-p *env*)
              (eq (proj-struct-name e) +string+)
              (zerop (proj-index e))
              (str-shape-32-p))
         (tick)
         (mk-byte-array-lit (utf8-bytes-of-string (str-lit-value c))))
        (t
         ;; C-STRLIT (format 3.1.0): a string literal is its expansion (literal.lisp).
         (when (and (str-lit-p c) (not (str-v32-p *env*)))
           (let ((x (str-lit-expand c)))
             (when x (setf c (whnf x)))))
         (let* ((h (get-app-fn c))
                (info (and (const-p h) (env-lookup *env* (const-name h)))))
           (when (and info (eq (constant-kind info) :constructor))
             (let* ((cv (constant-extra info))
                    (args (get-app-args c))
                    (p (constructor-val-num-params cv)))
               (when (and (eq (constructor-val-induct cv) (proj-struct-name e))
                          (= (length args) (+ p (constructor-val-num-fields cv)))
                          (< (proj-index e) (constructor-val-num-fields cv)))
                 (tick)
                 (nth (+ p (proj-index e)) args))))))))))

(defrule-doc quot-reduce :kind :reduction
  :judgment "Quot.lift α r β f h (Quot.mk α' r' a) extra ~> f a extra;   Quot.ind α r β h (Quot.mk α' r' a) extra ~> h a extra"
  :spec "SPEC §5.1 R-QUOT")

(defun quot-reduce (e)
  "R-QUOT.  E is an application whose head is a constant.  Return the
reduct, or NIL.  Only the quotient constants that quot.lisp added (kind
:QUOT) take part."
  (let* ((h (get-app-fn e))
         (info (env-lookup *env* (const-name h))))
    (when (and info (eq (constant-kind info) :quot) (member (constant-extra info) '(:lift :ind)))
      (let ((args (get-app-args e))
            (mk-pos (if (eq (constant-extra info) :lift) 5 4)))
        (when (> (length args) mk-pos)
          (with-rule (quot-reduce)
            (let* ((mk (whnf (nth mk-pos args)))
                   (mh (get-app-fn mk))
                   (minfo (and (const-p mh) (env-lookup *env* (const-name mh)))))
              (when (and minfo (eq (constant-kind minfo) :quot) (eq (constant-extra minfo) :ctor)
                         (= (length (get-app-args mk)) 3))
                (tick)
                (apply #'mk-app* (mk-app (nth 3 args) (app-arg mk)) (nthcdr (1+ mk-pos) args))))))))))

(defun iota-reduce (e)
  "R-IOTA.  E is an application whose head is a constant.  Return the
reduct, or NIL if no iota step applies."
  (let* ((h (get-app-fn e))
         (info (env-lookup *env* (const-name h))))
    (when (and info (eq (constant-kind info) :recursor))
      (let* ((rv (constant-extra info))
             (args (get-app-args e))
             (mi (recursor-major-index rv)))
        (when (> (length args) mi)
          (with-rule (iota)
            (let ((major (nth mi args)))
              ;; R-IOTA-K first, on the major premise as it is, as the
              ;; reference kernel does (inductive.h: to_cnstr_when_K, then
              ;; whnf).  The whnf of a proof of a K-like type can be a long
              ;; computation that K makes unnecessary (ADR-032).
              (when (recursor-val-k rv)
                (setf major (%k-major rv major)))
              (let ((eta-prop (and (not (recursor-val-k rv))
                                   (%struct-eta-prop-major rv major))))
                (if eta-prop
                    (setf major eta-prop)
                    (progn
                      (setf major (whnf major))
                      ;; C-NATLIT, C-STRLIT: a literal major premise is its
                      ;; expansion (literal.lisp).  NIL (no shape) leaves it stuck.
                      (cond ((nat-lit-p major)
                             (setf major (or (nat-lit-expand major) major)))
                            ((and (str-lit-p major) (not (str-v32-p *env*)))
                             (let ((x (str-lit-expand major)))
                               (when x (setf major (whnf x))))))
                      (unless (constructor-app-p major)
                        (setf major (%struct-eta-major rv major))))))
              ;; The fields start after the parameters of the CONSTRUCTOR.
              ;; For the recursor of an auxiliary type of a nested block
              ;; (I.rec_k), the constructor belongs to the nested inductive
              ;; J, whose parameter count is not the recursor's (nested.lisp).
              (let* ((mh (get-app-fn major))
                     (margs (get-app-args major))
                     (rule (and (const-p mh)
                                (find (const-name mh) (recursor-val-rules rv)
                                      :key #'recursor-rule-ctor :test #'eq)))
                     (cinfo (and rule (env-lookup *env* (const-name mh))))
                     (p (and cinfo (eq (constant-kind cinfo) :constructor)
                             (constructor-val-num-params (constant-extra cinfo)))))
                (when (and rule p (= (length margs) (+ p (recursor-rule-nfields rule))))
                  (let ((ls (const-levels h))
                        (ps (constant-level-params info)))
                    (unless (= (length ls) (length ps))
                      (invariant "iota: recursor ~A has ~D levels, expects ~D"
                                 (name-to-string (const-name h)) (length ls) (length ps)))
                    (apply #'mk-app*
                           (expr-instantiate-levels (recursor-rule-rhs rule) (mapcar #'cons ps ls))
                           (append (subseq args 0 (+ (recursor-val-num-params rv)
                                                     (recursor-val-num-motives rv)
                                                     (recursor-val-num-minors rv)))
                                   (nthcdr p margs)
                                   (nthcdr (1+ mi) args)))))))))))))

(defun whnf-core-step (e)
  "One head step of WHNF-CORE: the reduct of E by beta, zeta, zeta-fvar,
iota, quot or proj at the head, or NIL if E is in whnf-core.  The head of an
application is first put in whnf-core (a nested call)."
  (typecase e
    (app (let* ((fn (get-app-fn e))
                (f (whnf-core fn)))
           (cond
             ((lam-p f)
              ;; Beta: substitute as many arguments as there are lambdas.
              (with-rule (beta)
                (let ((args (get-app-args e)) (body f) (used '()))
                  (loop while (and (lam-p body) args)
                        do (push (pop args) used)
                           (setf body (binder-body body)))
                  (apply #'mk-app* (instantiate body used) args))))
             ;; The head reduced (let, local, projection): continue with the
             ;; new head.
             ((not (eq f fn)) (apply #'mk-app* f (get-app-args e)))
             (t (and (const-p f) (or (iota-reduce e) (quot-reduce e)))))))
    (proj (proj-reduce e))
    (let-expr (with-rule (zeta) (instantiate1 (let-body e) (let-value e))))
    (fvar (and (fvar-value e) (with-rule (zeta-fvar) (fvar-value e))))
    (t nil)))

(defun %empty-caches ()
  "Empty the reduction, inference and conversion caches of the current
declaration (memory pressure, ADR-021).  An empty cache gives the same
results as a full one (R-CACHE-1..3)."
  (setf *heap-pressure* nil)
  (when *whnf-cache*
    (clrhash (second *whnf-cache*))
    (clrhash (third *whnf-cache*)))
  (when *infer-cache* (clrhash (cdr *infer-cache*)))
  (when *defeq-cache* (clrhash *defeq-cache*)))

(defmacro %with-reduction-cache ((accessor e) &body body)
  "Return the stored result for E in the table (ACCESSOR *WHNF-CACHE*), or
evaluate BODY and store its value.  [PERF] (ARCHITECTURE.md ADR-020,
SOUNDNESS.md R-CACHE-3).  The value of BODY is a reduct of E: E ~>* value by
the rules of SPEC §5.1.  That is a fact about the term E (nodes are
immutable, a fvar carries its type and value; the table compares keys with
EXPR-EQUAL, which identifies only copies of the same term, ADR-040), about the environment, which
only grows while the table lives (ENV-2: a reduction step in E is a step in
each extension), and about the trust mode of the Nat operations, which does
not change during a check.  Only a normal return is stored."
  (let ((cache (gensym "CACHE")) (table (gensym "TABLE")) (hit (gensym "HIT"))
        (val (gensym "VAL")))
    `(let ((,cache *whnf-cache*))
       (if (and ,cache (eq (first ,cache) *level-params*))
           (let ((,table (,accessor ,cache)))
             (multiple-value-bind (,val ,hit) (gethash ,e ,table)
               (if ,hit
                   ;; A hit costs one unit of fuel, so fuel still bounds the
                   ;; work of a declaration (ADR-008).
                   (progn (tick) ,val)
                   (let ((,val (progn ,@body)))
                     ;; [PERF] Under memory pressure (half of the heap budget
                     ;; of the declaration, ADR-021) the caches of the
                     ;; declaration are emptied: they hold every reduced term
                     ;; alive.  Forgetting entries cannot change a result.
                     (when *heap-pressure*
                       (%empty-caches))
                     (setf (gethash ,e ,table) ,val)))))
           (progn ,@body)))))

(defun whnf-core (e)
  "Weak-head normal form under beta, zeta and iota (no delta at the head).
[PERF] A loop over WHNF-CORE-STEP, so a long chain of head steps uses one
nesting level, not one level per step (ARCHITECTURE.md ADR-017).  The steps
and their order are those of the recursive form: each iteration applies one
rule of SPEC §5.1 to the current term."
  (typecase e
    ((or sort pi lam const nat-lit str-lit byte-array-lit bvar) e)
    (fvar (if (fvar-value e) (%whnf-core e) e))
    (t (%with-reduction-cache (second e) (%whnf-core e)))))

(defun %whnf-core (e)
  (with-depth
    (loop
      (tick)
      (let ((next (whnf-core-step e)))
        (if next (setf e next) (return e))))))

(defun delta-info (e)
  "If the head of E is a constant that delta may unfold, return its
CONSTANT-INFO.  Definitions and theorems unfold.  Axioms, opaque constants
and inductive constants do not (SPECIFICATION.md §5.1, D-OPAQUE, Q-3).  The
reducibility hint of a definition is not read here: a hint changes only the
unfolding order (DELTA-ORDER, defeq.lisp), never which constants unfold
(SPECIFICATION.md §7.3)."
  (let ((h (get-app-fn e)))
    (when (const-p h)
      (let ((info (env-lookup *env* (const-name h))))
        (when (and info (member (constant-kind info) '(:definition :theorem)))
          info)))))

(defun unfold (e info)
  "Replace the head constant of E by its value."
  (with-rule (delta)
    (tick)
    (let* ((h (get-app-fn e))
           (ls (const-levels h))
           (ps (constant-level-params info)))
      (unless (= (length ls) (length ps))
        (invariant "delta: constant ~A has ~D levels, expects ~D"
                   (name-to-string (const-name h)) (length ls) (length ps)))
      (apply #'mk-app* (expr-instantiate-levels (constant-value info) (mapcar #'cons ps ls))
             (get-app-args e)))))

(defun whnf (e)
  "Weak-head normal form under beta, zeta, delta, and the literal rules of
literal.lisp (the succ folding of C-NATLIT, and R-NATOP before delta).
[PERF] The result is stored in the reduction cache (%WITH-REDUCTION-CACHE)."
  (typecase e
    ((or sort pi lam nat-lit str-lit byte-array-lit bvar) e)
    (t (%with-reduction-cache (third e) (with-depth (%whnf e))))))

(defun %whnf (e)
  (loop
    (let* ((e1 (whnf-core e))
           (r (nat-reduce e1)))
      (if r
          (setf e r)
          (let ((info (delta-info e1)))
            (if info
                (setf e (unfold e1 info))
                (return e1)))))))
