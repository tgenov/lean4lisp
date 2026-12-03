;;;; kc/strategy.lisp -- S-1 and S-2 of the compiled path (ADR-030).
;;;;
;;;; This file is NOT trusted (doc/design/calculus.md §8, §9).  Only
;;;; kc/compile.lisp uses it.  It implements the strategies of ADR-016 and
;;;; calculus.md C-13 with the same observable behaviour as part (g) of
;;;; kc/ref/interp.lisp, so the fuel of a run is the same on all paths:
;;;;   - a define-memo call whose arguments have no closure is a hit iff an
;;;;     entry for the same function and structurally equal arguments was
;;;;     stored since the memo was last emptied;
;;;;   - a miss stores the value of the body when the body returns (never an
;;;;     abort); one counter for all functions counts the stores; the memo is
;;;;     emptied at the start of each run and before a store when the counter
;;;;     has reached *MEMO-LIMIT* (the variable of interp.lisp).
;;;; Hash values, table layout and hash-consing are not observable: hash-
;;;; consing is best effort, and every equality test falls back to a
;;;; structural comparison when two nodes are not EQ.
;;;;
;;;; Internal value representation (only inside a compiled run):
;;;;   integer -> integer; closure -> struct CFN (kc/compile.lisp);
;;;;   <C v1..vk> -> simple vector #(C v1..vk INFO TWIN), where
;;;;   INFO = 2 * hash + closure-bit (a fixnum; the hash is structural) and
;;;;   TWIN is NIL or the exported vector #(C w1..wk) of the node.
;;;; The fields keep their indices 1..k, so the compiled pattern matching
;;;; and the driver's accessors read the same positions.  KC-COMPILED-RUN
;;;; imports its arguments (IMPORT-VALUES) and exports its result
;;;; (EXPORT-VALUE): outside a run every value has the representation of
;;;; interp.lisp.  Both directions keep sharing and cost O(new nodes): an
;;;; exported node keeps its twin, and the import map finds the node of a
;;;; twin near the root of an earlier result (the KC environment that the
;;;; driver passes to the next run).

(in-package #:lean4lisp.kc)

(declaim (inline node-info val-info has-closure-p twin))

(defun node-info (v) (the fixnum (svref v (- (length v) 2))))
(defun twin (v) (svref v (1- (length v))))
(defun val-info (x)
  "INFO of a value: 2 * hash + closure-bit."
  (cond ((simple-vector-p x) (node-info x))
        ((typep x 'fixnum) (ash (logand x #x0FFFFFFFFFFFFFFF) 1))
        ((integerp x) (ash (logand (sxhash x) #x0FFFFFFFFFFFFFFF) 1))
        (t 15)))                                       ; a closure: hash 7, closure-bit 1
(defun has-closure-p (x) (logbitp 0 (val-info x)))

(declaim (inline hmix))
(defun hmix (h x)
  "Combine hash H with hash X (both 60-bit)."
  (declare (type (unsigned-byte 60) h x) (optimize (speed 3) (safety 1)))
  (let ((m (logand (* (logxor h x) #x9E3779B97F4A7C1) #xFFFFFFFFFFFFFFFF)))
    (declare (type (unsigned-byte 64) m))
    (logand (logxor m (ash m -29)) #x0FFFFFFFFFFFFFFF)))

;;; Open addressing hash tables: linear probing, at most half full.  Slot
;;; I is the three elements 3I (hash, NIL if empty), 3I+1 (key), 3I+2
;;; (value) of one vector, so a probe reads one cache line.
(defstruct (otab (:constructor %make-otab (slots mask)))
  (count 0 :type fixnum) (mask 0 :type fixnum) (slots #() :type simple-vector))
(defun make-otab (&optional (size 64))
  (%make-otab (make-array (* 3 size) :initial-element nil) (1- size)))

(defmacro probe ((tab h i) &key match empty)
  "Probe TAB from the slot of hash H.  I is the index in the slot vector of
the hash of the current slot.  At an empty slot run EMPTY; at a slot with
hash H run MATCH, which ends the probe if it is true."
  (let ((sl (gensym "SLOTS")) (mask (gensym "MASK")) (x (gensym "X")) (r (gensym "R")) (j (gensym "J")))
    `(let ((,sl (otab-slots ,tab)) (,mask (otab-mask ,tab)))
       (declare (simple-vector ,sl) (type fixnum ,mask) (ignorable ,sl))
       (do ((,j (logand ,h ,mask) (logand (1+ ,j) ,mask))) (nil)
         (declare (type fixnum ,j))
         (let* ((,i (* 3 ,j)) (,x (svref (otab-slots ,tab) ,i)))
           (declare (type fixnum ,i))
           (cond ((null ,x) (return ,empty))
                 ((eql ,x ,h) (let ((,r ,match)) (when ,r (return ,r))))))))))

(defun otab-resize (tab size)
  "Give TAB SIZE slots (a power of 2) with its entries."
  (let ((old (otab-slots tab)))
    (setf (otab-slots tab) (make-array (* 3 size) :initial-element nil) (otab-mask tab) (1- size))
    (loop for j from 0 below (length old) by 3
          do (let ((h (svref old j)))
               (when h
                 (probe (tab h i) :empty (setf (svref (otab-slots tab) i) h
                                               (svref (otab-slots tab) (+ i 1)) (svref old (+ j 1))
                                               (svref (otab-slots tab) (+ i 2)) (svref old (+ j 2)))))))))

(defun otab-clear (tab)
  "Empty TAB.  It gets a new slot vector (MEMO-PUT relies on this), with room
for its old entries and at least half its old size (at least 64 slots)."
  (unless (zerop (otab-count tab))
    (let ((size (max 64 (ash 1 (integer-length (* 2 (otab-count tab)))) (ash (1+ (otab-mask tab)) -1))))
      (setf (otab-slots tab) (make-array (* 3 size) :initial-element nil) (otab-mask tab) (1- size)
            (otab-count tab) 0))))

(defmacro otab-insert (tab h i key val)
  "Fill the empty slot at I of TAB; grow TAB when it is half full."
  `(let ((sl (otab-slots ,tab)))
     (setf (svref sl ,i) ,h (svref sl (+ ,i 1)) ,key (svref sl (+ ,i 2)) ,val)
     (when (> (* 2 (incf (otab-count ,tab))) (1+ (otab-mask ,tab)))
       (otab-resize ,tab (* 2 (1+ (otab-mask ,tab)))))))

;;; S-1: hash-consing (best effort).  *NODES* holds canonical nodes, one
;;; per constructor and EQL fields; it is emptied at *NODE-LIMIT* entries.
(declaim (inline node-same))
(defun node-same (a b)
  (declare (simple-vector a b) (optimize (speed 3) (safety 1)))
  (let ((n (- (length a) 2)))
    (and (= n (- (length b) 2))
         (loop for i of-type fixnum from 0 below n always (eql (svref a i) (svref b i))))))
(defparameter *node-limit* 1000000 "S-1 memory bound; it does not change fuel.")
(defvar *nodes* (make-otab))

(defun finish-node (v)
  "V is #(C f1..fk 0 NIL) with its fields set.  Store its INFO; return the canonical node."
  (declare (simple-vector v) (optimize (speed 3) (safety 1)))
  (let* ((n (- (length v) 2)) (h (logand (sxhash (svref v 0)) #x0FFFFFFFFFFFFFFF)) (c 0) (tab *nodes*))
    (declare (type (unsigned-byte 60) h) (type fixnum c))
    (loop for i from 1 below n
          do (let ((fi (val-info (svref v i))))
               (declare (type (unsigned-byte 61) fi))
               (setf h (hmix h (ash fi -1)) c (logior c (logand fi 1)))))
    (setf (svref v n) (logior (ash h 1) c))
    (probe (tab h i)
           :match (let ((k (svref (otab-slots tab) (1+ i)))) (and (node-same k v) k))
           :empty (if (>= (otab-count tab) *node-limit*)
                      (progn (otab-clear tab) (finish-node v))
                      (progn (otab-insert tab h i v nil) v)))))

(defmacro define-cnode (k)
  "Define CNODE-K: the canonical node <C a1..aK>.  It looks the node up
before it allocates one, so a hit makes no garbage."
  (let ((as (loop for i from 1 to k collect (intern (format nil "A~D" i) "LEAN4LISP.KC"))))
    `(defun ,(intern (format nil "CNODE-~D" k) "LEAN4LISP.KC") (c ,@as)
       (declare (optimize (speed 3) (safety 1)))
       (let ((h (logand (sxhash c) #x0FFFFFFFFFFFFFFF)) (cl 0) (tab *nodes*))
         (declare (type (unsigned-byte 60) h) (type fixnum cl))
         ,@(loop for a in as
                 collect `(let ((fi (val-info ,a)))
                            (declare (type (unsigned-byte 61) fi))
                            (setf h (hmix h (ash fi -1)) cl (logior cl (logand fi 1)))))
         (probe (tab h i)
                :match (let ((n (svref (otab-slots tab) (1+ i))))
                         (declare (simple-vector n))
                         (and (= (length n) ,(+ k 3)) (eq (svref n 0) c)
                              ,@(loop for a in as for j from 1 collect `(eql (svref n ,j) ,a))
                              n))
                :empty (let ((v (vector c ,@as (logior (ash h 1) cl) nil)))
                         (if (>= (otab-count tab) *node-limit*)
                             (progn (otab-clear tab) (finish-node v))
                             (progn (otab-insert tab h i v nil) v))))))))
(macrolet ((all () `(progn ,@(loop for k from 0 to 12 collect `(define-cnode ,k)))))
  (all))

(defmacro cnode (ctor &rest fields)
  "The canonical node <CTOR fields>."
  (if (<= (length fields) 12)
      `(,(intern (format nil "CNODE-~D" (length fields)) "LEAN4LISP.KC") ,ctor ,@fields)
      `(finish-node (vector ,ctor ,@fields 0 nil))))

;;; Structural equality of closure-free values.  EQ nodes are equal; nodes
;;; with different INFO are not; otherwise compare the fields with a work
;;; list.  After 256 pairs a table of compared pairs keeps it linear on DAGs.
(defun cequal (a b)
  (or (eql a b)
      (and (simple-vector-p a) (simple-vector-p b) (= (node-info a) (node-info b))
           (cequal-nodes a b))))
(defun cequal-nodes (a b)
  (let ((todo (list a b)) (steps 0) (seen nil))
    (declare (type fixnum steps))
    (loop while todo
          do (let ((x (pop todo)) (y (pop todo)))
               (cond ((eql x y))
                     ((not (and (simple-vector-p x) (simple-vector-p y) (= (node-info x) (node-info y))
                                (= (length x) (length y)) (eq (svref x 0) (svref y 0))))
                      (return-from cequal-nodes nil))
                     ((and seen (member y (gethash x seen) :test #'eq)))
                     (t (when (> (incf steps) 256)
                          (push y (gethash x (or seen (setf seen (make-hash-table :test 'eq))))))
                        (loop for i from (- (length x) 3) downto 1
                              do (push (svref y i) todo) (push (svref x i) todo))))))
    t))

;;; S-2: memoisation.  One table per define-memo function (index I); a key
;;; is the argument for one parameter, else the list of the arguments (a
;;; KC value is never a list).  The counter is shared, as in interp.lisp.
(defun memo-key-hash (k)
  (declare (optimize (speed 3) (safety 1)))
  (if (listp k)
      (let ((h 3)) (declare (type (unsigned-byte 60) h))
        (dolist (x k h) (setf h (hmix h (ash (the (unsigned-byte 61) (val-info x)) -1)))))
      (ash (the (unsigned-byte 61) (val-info k)) -1)))
(defun memo-key-same (a b)
  (if (listp a)
      (and (listp b) (loop for x in a for y in b always (cequal x y)))
      (and (not (listp b)) (cequal a b))))

(defstruct (mstate (:constructor make-mstate (tables))) (count 0 :type fixnum) (tables #() :type simple-vector))

(defun mstate-clear (ms)
  "Empty every memo table of MS."
  (let ((tabs (mstate-tables ms)))
    (dotimes (i (length tabs)) (otab-clear (svref tabs i)))
    (setf (mstate-count ms) 0)))

(defun memo-get (ms i key h)
  "The value stored for KEY (hash H) in table I of MS; second value: found.
On a miss, the third and fourth values are the slot vector of the table and
the index of the empty slot where KEY belongs, for MEMO-PUT."
  (declare (type fixnum h) (optimize (speed 3) (safety 1)))
  (let ((tab (svref (mstate-tables ms) i)) (slot -1))
    (declare (type fixnum slot))
    (let ((empty (probe (tab h j)
                        :match (when (memo-key-same (svref (otab-slots tab) (+ j 1)) key) (setf slot j) t)
                        :empty j)))
      (if (>= slot 0)
          (values (svref (otab-slots tab) (+ slot 2)) t)
          (values nil nil (otab-slots tab) empty)))))

(defun memo-put (ms i key h v slots empty)
  "Store V for KEY (hash H) in table I of MS (C-13: empty all tables first at
the bound).  SLOTS and EMPTY are from the MEMO-GET of KEY: if the table still
has the slot vector SLOTS (no clear or resize since) and that slot is still
empty, it is where KEY belongs (linear probing without deletion)."
  (declare (type fixnum h) (optimize (speed 3) (safety 1)))
  (when (>= (mstate-count ms) (the fixnum *memo-limit*)) (mstate-clear ms))
  (incf (mstate-count ms))
  (let ((tab (svref (mstate-tables ms) i)))
    (if (and (eq slots (otab-slots tab)) (null (svref (otab-slots tab) empty)))
        (otab-insert tab h empty key v)
        (probe (tab h j)
               :match (when (memo-key-same (svref (otab-slots tab) (+ j 1)) key)
                        (setf (svref (otab-slots tab) (+ j 2)) v) t)
               :empty (otab-insert tab h j key v)))
    v))

;;; Import and export (see the header).  The import map holds the twins
;;; near the root of recent results; it has two generations of at most
;;; *IMPORT-LIMIT* entries.
(defparameter *import-limit* 50000)
(defparameter *export-depth* 2)
(defvar *import-map* (make-hash-table :test 'eq))
(defvar *import-map-old* (make-hash-table :test 'eq))

(defun imported (p)
  (or (gethash p *import-map*) (gethash p *import-map-old*)))

(defun import-values (vals)
  "VALS (values of interp.lisp) in the internal representation."
  (let ((done (make-hash-table :test 'eq)))
    (flet ((known (f) (if (simple-vector-p f) (or (gethash f done) (imported f)) f)))
      (mapcar (lambda (x)
                (let ((todo (list x)))
                  (loop while todo
                        do (let* ((p (car todo))
                                  (new (and (not (known p))
                                            (loop for i from 1 below (length p)
                                                  for f = (svref p i)
                                                  when (and (simple-vector-p f) (not (known f))) collect f))))
                             (cond ((known p) (pop todo))
                                   (new (setf todo (append new todo)))
                                   (t (pop todo)
                                      (let ((v (make-array (+ (length p) 2) :initial-element nil)))
                                        (setf (svref v 0) (svref p 0))
                                        (loop for i from 1 below (length p) do (setf (svref v i) (known (svref p i))))
                                        (setf (svref v (length p)) 0
                                              (gethash p done) (finish-node v)))))))
                  (known x)))
              vals))))

(defun export-value (x)
  "X in the representation of interp.lisp.  The exported nodes near the root are entered in the import map."
  (when (simple-vector-p x)
    (let ((todo (list x)))
      (loop while todo
            do (let* ((n (car todo))
                      (new (and (null (twin n))
                                (loop for i from 1 below (- (length n) 2)
                                      for f = (svref n i)
                                      when (and (simple-vector-p f) (null (twin f))) collect f))))
                 (cond ((twin n) (pop todo))
                       (new (setf todo (append new todo)))
                       (t (pop todo)
                          (let* ((k (- (length n) 2)) (p (make-array k)))
                            (setf (svref p 0) (svref n 0))
                            (loop for i from 1 below k
                                  do (setf (svref p i) (let ((f (svref n i))) (if (simple-vector-p f) (twin f) f))))
                            (setf (svref n (1- (length n))) p)))))))
    (labels ((enter (n d)
               (when (>= (hash-table-count *import-map*) *import-limit*)
                 (setf *import-map-old* *import-map* *import-map* (make-hash-table :test 'eq)))
               (setf (gethash (twin n) *import-map*) n)
               (when (< d *export-depth*)
                 (loop for i from 1 below (- (length n) 2)
                       for f = (svref n i)
                       when (simple-vector-p f) do (enter f (1+ d))))))
      (enter x 0)))
  (if (simple-vector-p x) (twin x) x))

(defun export-result (r)
  "A run result (:value v) or (:abort t p) in the representation of interp.lisp."
  (cons (car r) (mapcar #'export-value (cdr r))))

(defun internal-constant (plain)
  "The internal node of the constant PLAIN, exported once now, so that a
constant in compiled code is never modified later."
  (let ((v (first (import-values (list plain))))) (export-value v) v))
