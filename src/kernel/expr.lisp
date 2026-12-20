;;;; expr.lisp -- expressions, binding and substitution.
;;;;
;;;; Binding representation: locally nameless (ARCHITECTURE.md ADR-002).
;;;;   * Bound variables are de Bruijn indices (BVAR).  Index 0 is the
;;;;     innermost binder.
;;;;   * When the checker goes under a binder it replaces the bound variable
;;;;     with a fresh free variable (FVAR).  The FVAR carries its type (and its
;;;;     value, for a let), so no separate context lookup is needed.
;;;;   * FVARs are created only by the kernel.  Input that contains an FVAR is
;;;;     malformed (decl.lisp checks this).
;;;;
;;;; Cached attributes (invariant E-1, tested in test/test-expr.lisp):
;;;;   LBR       = 1 + the largest loose bound index, or 0 if the term is closed.
;;;;               An exact integer: no bit-width limit (SOUNDNESS.md R-K-1).
;;;;   HAS-FVAR  = T iff some FVAR occurs in the term.
;;;;   HASH      = a structural hash (invariant E-2): EXPR-EQUAL terms have
;;;;               equal hashes.  It ignores binder names, binder info and
;;;;               levels.  EXPR-EQUAL uses it only as a quick negative test,
;;;;               so a wrong hash can only make it answer NIL (ADR-020).
;;;;
;;;; Binder names and binder info have no logical meaning.  EXPR-EQUAL and the
;;;; conversion check ignore them.  Alpha-equivalence is syntactic equality.

(in-package #:lean4lisp.kernel)

(defstruct (expr (:constructor nil) (:copier nil))
  (lbr 0 :type (integer 0) :read-only t)
  (has-fvar nil :type boolean :read-only t)
  ;; [PERF] Structural hash (invariant E-2): EXPR-EQUAL terms have equal
  ;; hashes.  It ignores binder names, binder info and universe levels,
  ;; exactly the data that EXPR-EQUAL ignores or may compare differently.
  (hash 0 :type fixnum :read-only t))

(declaim (inline %mix))
(defun %mix (tag a &optional (b 0) (c 0))
  "Combine a tag and up to three fixnum hashes into a fixnum."
  (flet ((step1 (h x) (logand (+ (* (logand h #xFFFFFFFFFFF) 1000003) x) most-positive-fixnum)))
    (step1 (step1 (step1 tag a) b) c)))

(defstruct (bvar (:include expr) (:copier nil)
                 (:constructor %mk-bvar (index &aux (lbr (1+ index))
                                                    (hash (%mix 1 (logand index most-positive-fixnum))))))
  (index 0 :type (integer 0) :read-only t))

(defstruct (fvar (:include expr) (:copier nil)
                 (:constructor %mk-fvar (id name type value &aux (has-fvar t)
                                                         (hash (%mix 2 (logand id most-positive-fixnum))))))
  (id 0 :type (integer 0) :read-only t)
  (name nil :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type (or null expr) :read-only t))

(defstruct (sort (:include expr) (:copier nil) (:constructor %mk-sort (level &aux (hash 3))))
  (level nil :type level :read-only t))

(defstruct (const (:include expr) (:copier nil) (:constructor %mk-const (name levels &aux (hash (%mix 4 (name-hash name))))))
  (name nil :type name :read-only t)
  (levels nil :type list :read-only t))

(defstruct (app (:include expr) (:copier nil)
                (:constructor %mk-app (fn arg &aux (lbr (max (expr-lbr fn) (expr-lbr arg)))
                                                   (has-fvar (or (expr-has-fvar fn)
                                                                 (expr-has-fvar arg)))
                                                   (hash (%mix 5 (expr-hash fn) (expr-hash arg))))))
  (fn nil :type expr :read-only t)
  (arg nil :type expr :read-only t))

(defstruct (binder (:include expr) (:copier nil) (:constructor nil))
  (name nil :read-only t)
  (info :default :type keyword :read-only t)
  (type nil :type expr :read-only t)
  (body nil :type expr :read-only t))

(defstruct (lam (:include binder) (:copier nil)
                (:constructor %mk-lam (name info type body
                                       &aux (lbr (max (expr-lbr type) (max 0 (1- (expr-lbr body)))))
                                            (has-fvar (or (expr-has-fvar type)
                                                          (expr-has-fvar body)))
                                            (hash (%mix 6 (expr-hash type) (expr-hash body)))))))

(defstruct (pi (:include binder) (:copier nil)
               (:constructor %mk-pi (name info type body
                                     &aux (lbr (max (expr-lbr type) (max 0 (1- (expr-lbr body)))))
                                          (has-fvar (or (expr-has-fvar type)
                                                        (expr-has-fvar body)))
                                          (hash (%mix 7 (expr-hash type) (expr-hash body)))))))

(defstruct (let-expr (:include expr) (:copier nil) (:conc-name let-)
                     (:constructor %mk-let (name type value body
                                            &aux (lbr (max (expr-lbr type) (expr-lbr value)
                                                           (max 0 (1- (expr-lbr body)))))
                                                 (has-fvar (or (expr-has-fvar type)
                                                               (expr-has-fvar value)
                                                               (expr-has-fvar body)))
                                                 (hash (%mix 8 (expr-hash type) (expr-hash value)
                                                             (expr-hash body))))))
  (name nil :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type expr :read-only t)
  (body nil :type expr :read-only t))

;;; Literals and projections are represented now so that the export reader
;;; can build them.  Inference on them signals UNSUPPORTED until Milestone 2/3.
(defstruct (nat-lit (:include expr) (:copier nil) (:constructor mk-nat-lit (value &aux (hash (%mix 9 (sxhash value))))))
  (value 0 :type (integer 0) :read-only t))

(defstruct (str-lit (:include expr) (:copier nil) (:constructor mk-str-lit (value &aux (hash (%mix 10 (sxhash value))))))
  (value "" :type string :read-only t))

(defun %hash-octets (octets)
  (declare (type (simple-array (unsigned-byte 8) (*)) octets))
  (let ((h (length octets)))
    (loop for b across octets
          do (setf h (%mix 12 h b)))
    h))

(defstruct (byte-array-lit (:include expr) (:copier nil)
                           (:constructor %mk-byte-array-lit
                               (value &aux (hash (%mix 12 (%hash-octets value))))))
  (value #.(make-array 0 :element-type '(unsigned-byte 8))
   :type (simple-array (unsigned-byte 8) (*)) :read-only t))

(defun mk-byte-array-lit (octets)
  (let* ((n (length octets))
         (v (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n (%mk-byte-array-lit v))
      (setf (aref v i) (elt octets i)))))

(defstruct (proj (:include expr) (:copier nil)
                 (:constructor mk-proj (struct-name index struct
                                        &aux (lbr (expr-lbr struct))
                                             (has-fvar (expr-has-fvar struct))
                                             (hash (%mix 11 (name-hash struct-name)
                                                         (logand index most-positive-fixnum)
                                                         (expr-hash struct))))))
  (struct-name nil :type name :read-only t)
  (index 0 :type (integer 0) :read-only t)
  (struct nil :type expr :read-only t))

;;; ------------------------------------------------------------------
;;; Smart constructors

(defun mk-bvar (i) (%mk-bvar i))
(defun mk-sort (l) (%mk-sort l))
(defun mk-const (name levels)
  (assert (every #'level-p levels))
  (%mk-const name (copy-list levels)))
(defun mk-app (f a) (%mk-app f a))
(defun mk-app* (f &rest args)
  (reduce #'mk-app args :initial-value f))
(defun mk-lam (name type body &optional (info :default)) (%mk-lam name info type body))
(defun mk-pi (name type body &optional (info :default)) (%mk-pi name info type body))
(defun mk-let (name type value body) (%mk-let name type value body))

(defvar *fvar-counter* 0)

(defun mk-fvar (name type &optional value)
  (%mk-fvar (incf *fvar-counter*) name type value))

(defun fresh-local (name type &optional value)
  "A new free variable of type TYPE.  Only the kernel calls this."
  (mk-fvar name type value))

(defun expr-closed-p (e) (zerop (expr-lbr e)))

;;; ------------------------------------------------------------------
;;; DAG memoisation [PERF] (ARCHITECTURE.md ADR-010)
;;;
;;; Terms are DAGs: one node object can occur at many positions (the export
;;; reader keeps the sharing of the file, and substitution shares the
;;; substituted value).  A plain tree walk visits a shared node once per
;;; occurrence, which can take exponential time.  The walkers below store the
;;; result for each visited node, so each node is processed once per offset.
;;;
;;; Why this does not change any result: during one call, the result of a
;;; walker at a node is a pure function of the node and the binder offset.
;;; Nodes are immutable (all slots are read-only), so EQ nodes are equal
;;; terms.  The memo key is (node, offset); a node at two different binder
;;; depths has two entries.  The table lives for one call only.
;;; Test: expr-dag-walkers-are-transparent, expr-dag-memo-respects-offset.

(defconstant +memo-threshold+ 64
  "Number of node results that a walker computes before it creates its memo
table.  [PERF] Most walks are small; for them the table costs more than the
walk.  A walk that computes more results than this starts to memoise, so the
DAG bound of the walkers stays (at most this many extra node results).")

(defmacro %memo ((table node key) form)
  "Return the value stored for (NODE, KEY) in TABLE.  If there is none,
evaluate FORM, store its value and return it.  TABLE is a variable that holds
NIL or a count of computed results until the count reaches +MEMO-THRESHOLD+;
then it holds an EQ hash table from a node to an alist ((key . value) ...).
Before the table exists, nothing is stored and FORM is always evaluated: that
gives the same value, because FORM is a pure function of NODE and KEY during
one walk."
  (let ((hit (gensym "HIT")) (val (gensym "VAL")))
    `(let ((,hit (and (hash-table-p ,table) (assoc ,key (gethash ,node ,table) :test #'eql))))
       (if ,hit
           (cdr ,hit)
           (let ((,val ,form))
             (cond ((hash-table-p ,table) (push (cons ,key ,val) (gethash ,node ,table)))
                   ((< (setf ,table (1+ (or ,table 0))) +memo-threshold+))
                   (t (setf ,table (make-hash-table :test 'eq))
                      (push (cons ,key ,val) (gethash ,node ,table))))
             ,val)))))

;;; ------------------------------------------------------------------
;;; Substitution

(defun lift (e k &optional (cutoff 0))
  "Add K to every loose bound index >= CUTOFF."
  (if (or (zerop k) (<= (expr-lbr e) cutoff))
      e
      (let ((memo nil))
        (labels ((walk (e c)
                   (cond
                     ((<= (expr-lbr e) c) e)
                     ((bvar-p e) (mk-bvar (+ (bvar-index e) k)))
                     (t (%memo (memo e c) (walk-node e c)))))
                 (walk-node (e c)
                   (etypecase e
                     (app (mk-app (walk (app-fn e) c) (walk (app-arg e) c)))
                     (lam (%mk-lam (binder-name e) (binder-info e)
                                   (walk (binder-type e) c) (walk (binder-body e) (1+ c))))
                     (pi (%mk-pi (binder-name e) (binder-info e)
                                 (walk (binder-type e) c) (walk (binder-body e) (1+ c))))
                     (let-expr (mk-let (let-name e) (walk (let-type e) c)
                                       (walk (let-value e) c) (walk (let-body e) (1+ c))))
                     (proj (mk-proj (proj-struct-name e) (proj-index e) (walk (proj-struct e) c))))))
          (walk e cutoff)))))

(defun instantiate (e vals)
  "Substitute VALS for the loose bound variables 0..n-1 of E: index i gets
(nth i VALS).  Loose indices >= n are lowered by n.  Values are lifted under
binders, so the operation is capture-avoiding for open values too."
  (let* ((vec (coerce vals 'simple-vector))
         (n (length vec))
         (memo nil))
    (if (or (zerop n) (expr-closed-p e))
        e
        (labels ((walk (e off)
                   (cond
                     ((<= (expr-lbr e) off) e)
                     ((bvar-p e)
                      (let ((i (bvar-index e)))
                        (cond ((< i off) e)
                              ((< (- i off) n) (lift (svref vec (- i off)) off))
                              (t (mk-bvar (- i n))))))
                     (t (%memo (memo e off) (walk-node e off)))))
                 (walk-node (e off)
                   (etypecase e
                     (app (mk-app (walk (app-fn e) off) (walk (app-arg e) off)))
                     (lam (%mk-lam (binder-name e) (binder-info e)
                                   (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                     (pi (%mk-pi (binder-name e) (binder-info e)
                                 (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                     (let-expr (mk-let (let-name e) (walk (let-type e) off)
                                       (walk (let-value e) off) (walk (let-body e) (1+ off))))
                     (proj (mk-proj (proj-struct-name e) (proj-index e)
                                    (walk (proj-struct e) off))))))
          (walk e 0)))))

(defun instantiate1 (e v) (instantiate e (list v)))

(defun open-binder (body fv)
  "Open the body of a binder with the free variable FV."
  (instantiate1 body fv))

(defun open (body fv) (open-binder body fv))

(defun abstract1 (e fv)
  "Replace the free variable FV by bound index 0 (relative to the top of E)."
  (if (not (expr-has-fvar e))
      e
      (let ((id (fvar-id fv))
            (memo nil))
        (labels ((walk (e off)
                   (cond
                     ((not (expr-has-fvar e)) e)
                     ((fvar-p e) (if (= (fvar-id e) id) (mk-bvar off) e))
                     (t (%memo (memo e off) (walk-node e off)))))
                 (walk-node (e off)
                   (etypecase e
                     (app (mk-app (walk (app-fn e) off) (walk (app-arg e) off)))
                     (lam (%mk-lam (binder-name e) (binder-info e)
                                   (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                     (pi (%mk-pi (binder-name e) (binder-info e)
                                 (walk (binder-type e) off) (walk (binder-body e) (1+ off))))
                     (let-expr (mk-let (let-name e) (walk (let-type e) off)
                                       (walk (let-value e) off) (walk (let-body e) (1+ off))))
                     (proj (mk-proj (proj-struct-name e) (proj-index e)
                                    (walk (proj-struct e) off))))))
          (walk e 0)))))

(defun expr-instantiate-levels (e subst)
  "Replace universe parameters in E.  SUBST is an alist (NAME . LEVEL)."
  (if (null subst)
      e
      (let ((memo nil))
        (labels ((walk (e)
                   (typecase e
                     ((or bvar nat-lit str-lit byte-array-lit) e)
                     (t (%memo (memo e 0) (walk-node e)))))
                 (walk-node (e)
                   (etypecase e
                     (fvar (invariant "level instantiation reached a free variable"))
                     (sort (mk-sort (level-instantiate (sort-level e) subst)))
                     (const (mk-const (const-name e)
                                      (mapcar (lambda (l) (level-instantiate l subst))
                                              (const-levels e))))
                     (app (mk-app (walk (app-fn e)) (walk (app-arg e))))
                     (lam (%mk-lam (binder-name e) (binder-info e)
                                   (walk (binder-type e)) (walk (binder-body e))))
                     (pi (%mk-pi (binder-name e) (binder-info e)
                                 (walk (binder-type e)) (walk (binder-body e))))
                     (let-expr (mk-let (let-name e) (walk (let-type e))
                                       (walk (let-value e)) (walk (let-body e))))
                     (proj (mk-proj (proj-struct-name e) (proj-index e) (walk (proj-struct e)))))))
          (walk e)))))

;;; ------------------------------------------------------------------
;;; Inspection

(defun get-app-fn (e)
  (loop while (app-p e) do (setf e (app-fn e)))
  e)

(defun get-app-args (e)
  (let ((args '()))
    (loop while (app-p e) do (push (app-arg e) args) (setf e (app-fn e)))
    args))

(defun expr-equal (a b)
  "Syntactic equality modulo binder names and binder info (alpha-equivalence).
Levels are compared syntactically.  Free variables are compared by identity.
[PERF] The walk stores each pair of compound nodes that it found equal, so a
shared pair is compared once.  It stores only true results; a false result
ends the whole comparison."
  (let ((memo nil))                     ; NIL, a count, or EQ table: node a -> list of nodes b
    (labels ((eqv (a b)
               (or (eq a b)
                   (and (= (expr-hash a) (expr-hash b))     ; E-2: a quick negative test
                        (= (expr-lbr a) (expr-lbr b))
                        (typecase a
                          ((or app binder let-expr proj)
                           (or (and (hash-table-p memo) (member b (gethash a memo) :test #'eq))
                               (when (node-eqv a b)
                                 ;; [PERF] The table exists only after
                                 ;; +MEMO-THRESHOLD+ equal pairs (see %MEMO).
                                 (cond ((hash-table-p memo) (push b (gethash a memo)))
                                       ((< (setf memo (1+ (or memo 0))) +memo-threshold+))
                                       (t (setf memo (make-hash-table :test 'eq))
                                          (push b (gethash a memo))))
                                 t)))
                          (t (node-eqv a b))))))
             (node-eqv (a b)
               (etypecase a
                 (bvar (and (bvar-p b) (= (bvar-index a) (bvar-index b))))
                 (fvar (and (fvar-p b) (= (fvar-id a) (fvar-id b))))
                 (sort (and (sort-p b) (level-equal (sort-level a) (sort-level b))))
                 (const (and (const-p b) (eq (const-name a) (const-name b))
                             (= (length (const-levels a)) (length (const-levels b)))
                             (every #'level-equal (const-levels a) (const-levels b))))
                 (app (and (app-p b) (eqv (app-fn a) (app-fn b))
                           (eqv (app-arg a) (app-arg b))))
                 (lam (and (lam-p b) (eqv (binder-type a) (binder-type b))
                           (eqv (binder-body a) (binder-body b))))
                 (pi (and (pi-p b) (eqv (binder-type a) (binder-type b))
                          (eqv (binder-body a) (binder-body b))))
                 (let-expr (and (let-expr-p b) (eqv (let-type a) (let-type b))
                                (eqv (let-value a) (let-value b))
                                (eqv (let-body a) (let-body b))))
                 (nat-lit (and (nat-lit-p b) (= (nat-lit-value a) (nat-lit-value b))))
                 (str-lit (and (str-lit-p b) (string= (str-lit-value a) (str-lit-value b))))
                 (byte-array-lit
                  (and (byte-array-lit-p b)
                       (let ((va (byte-array-lit-value a)) (vb (byte-array-lit-value b)))
                         (and (= (length va) (length vb))
                              (loop for i below (length va)
                                    always (= (aref va i) (aref vb i)))))))
                 (proj (and (proj-p b) (eq (proj-struct-name a) (proj-struct-name b))
                            (= (proj-index a) (proj-index b))
                            (eqv (proj-struct a) (proj-struct b)))))))
      (eqv a b))))

;;; Term tables [PERF] (ARCHITECTURE.md ADR-040, SOUNDNESS.md R-CACHE-1..3).
;;; The conversion, inference and reduction caches are hash tables whose keys
;;; are compared with EXPR-EQUAL, as the reference kernel compares the keys of
;;; its caches structurally (expr_map, expr_pair_set).  A cache keyed by EQ
;;; identity misses every rebuilt copy of a term: delta, beta and level
;;; instantiation build new nodes for the same term again and again.
;;;   * Equality.  Two keys are the same key iff EXPR-EQUAL holds: the same
;;;     node kinds, de Bruijn indices, fvar ids, constant names, levels
;;;     (syntactically) and literals.  They may differ only in binder names
;;;     and binder info, which no rule of the kernel reads; de Bruijn terms
;;;     that differ only there are the same term of the calculus.  Fvar ids
;;;     are unique (MK-FVAR is the only constructor, and the input has no
;;;     fvar), so equal ids are the same local with the same type and value.
;;;   * Hash.  EXPR-HASH (E-2) only chooses the bucket.  The table compares a
;;;     candidate with EXPR-EQUAL, never by the hash alone (the hash ignores
;;;     levels, so c.{0} and c.{1} share a bucket).  A wrong hash can only
;;;     cause a miss.
(sb-ext:define-hash-table-test expr-equal expr-hash)

(defun make-term-table ()
  "A new hash table whose keys are terms compared with EXPR-EQUAL."
  (make-hash-table :test 'expr-equal))

(defun %fold-expr (fn e acc)
  "Call FN once on every distinct subterm (DAG node, by EQ identity) of E,
threading ACC.  Iterative (explicit stack), so a deeply nested input cannot
overflow the control stack here.  [PERF] A node that occurs at many
positions is visited once, so FN must not count occurrences."
  (let ((stack (list e))
        (seen (make-hash-table :test 'eq)))
    (loop while stack
          do (let ((x (pop stack)))
               (unless (gethash x seen)
                 (setf (gethash x seen) t)
                 (setf acc (funcall fn x acc))
                 (typecase x
                   (app (push (app-arg x) stack) (push (app-fn x) stack))
                   (binder (push (binder-body x) stack) (push (binder-type x) stack))
                   (let-expr (push (let-body x) stack) (push (let-value x) stack)
                             (push (let-type x) stack))
                   (proj (push (proj-struct x) stack))))))
    acc))

(defvar *constant-scan-recent* (make-array 8 :initial-element nil)
  "[PERF] The last results of %CONSTANT-SCAN, entries (E . RESULT).  One
declaration asks for the constants of its type and value several times (the
dependency check, axioms, extensions, height).  The result is a pure function
of the node E, and nodes are immutable, so a stored result is the result.")

(defvar *constant-scan-next* 0)

(defun %constant-scan (e)
  "One walk of E.  Return a list (CONSTANTS HAS-NAT-LIT HAS-STR-LIT HAS-BYTE-ARRAY-LIT):
the names of the constants that occur in E (no duplicates), and whether a Nat,
string, or ByteArray literal occurs in E."
  (let ((hit (find e *constant-scan-recent* :key #'car :test #'eq)))
    (if hit
        (cdr hit)
        (let* ((names (make-hash-table :test 'eq)) (nat nil) (str nil) (ba nil)
               (result (progn
                         (%fold-expr (lambda (s acc)
                                       (typecase s
                                         (const (setf (gethash (const-name s) names) t))
                                         (nat-lit (setf nat t))
                                         (str-lit (setf str t))
                                         (byte-array-lit (setf ba t)))
                                       acc)
                                     e nil)
                         (list (loop for n being the hash-keys of names collect n) nat str ba))))
          (setf (aref *constant-scan-recent* *constant-scan-next*) (cons e result)
                *constant-scan-next* (mod (1+ *constant-scan-next*)
                                          (length *constant-scan-recent*)))
          result))))

(defun expr-constants (e)
  "Names of the constants that occur in E."
  (copy-list (first (%constant-scan e))))

(defun expr-level-params (e)
  "Names of the universe parameters that occur in E."
  (%fold-expr (lambda (s acc)
                (typecase s
                  (sort (level-params-of (sort-level s) acc))
                  (const (reduce (lambda (a l) (level-params-of l a)) (const-levels s)
                                 :initial-value acc))
                  (t acc)))
              e '()))

(defun expr-size (e)
  "The number of distinct nodes of E (its DAG size, not its tree size)."
  (%fold-expr (lambda (s acc) (declare (ignore s)) (1+ acc)) e 0))

(defun expr-to-string (e)
  (with-output-to-string (s)
    (labels ((nm (n) (if (name-p n) (name-to-string n) (princ-to-string n)))
             (out (e)
               (etypecase e
                 (bvar (format s "#~D" (bvar-index e)))
                 (fvar (format s "~A@~D" (nm (fvar-name e)) (fvar-id e)))
                 (sort (format s "(Sort ~A)" (level-to-string (sort-level e))))
                 (const (if (const-levels e)
                            (format s "~A.{~{~A~^,~}}" (nm (const-name e))
                                    (mapcar #'level-to-string (const-levels e)))
                            (format s "~A" (nm (const-name e)))))
                 (app (format s "(") (out (get-app-fn e))
                      (dolist (a (get-app-args e)) (format s " ") (out a))
                      (format s ")"))
                 (lam (format s "(fun (~A : " (nm (binder-name e))) (out (binder-type e))
                      (format s ") => ") (out (binder-body e)) (format s ")"))
                 (pi (format s "((~A : " (nm (binder-name e))) (out (binder-type e))
                     (format s ") -> ") (out (binder-body e)) (format s ")"))
                 (let-expr (format s "(let ~A : " (nm (let-name e))) (out (let-type e))
                           (format s " := ") (out (let-value e)) (format s "; ")
                           (out (let-body e)) (format s ")"))
                 (nat-lit (format s "~D" (nat-lit-value e)))
                 (str-lit (format s "~S" (str-lit-value e)))
                 (byte-array-lit
                  (format s "b\"~{~(~2,'0X~)~}\"" (coerce (byte-array-lit-value e) 'list)))
                 (proj (format s "(~A.~D " (nm (proj-struct-name e)) (proj-index e))
                       (out (proj-struct e)) (format s ")")))))
      (out e))))
