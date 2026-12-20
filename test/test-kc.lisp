;;;; test-kc.lisp -- KC: the reference interpreter, the compiled path, and the
;;;; KC port of the level decision procedure (kernel/level.kc).
;;;;
;;;; The full differential test against the Python interpreter is
;;;; `make kc-diff` (kc/test/diff.py).  These tests use Lisp only.

(in-package #:lean4lisp.test)

(defun kc-path (rel) (namestring (asdf:system-relative-pathname "lean4lisp" rel)))

(defun kc-both (files fn args &key (fuel 1000000))
  "The §11 results of the reference and the compiled path, as two values."
  (let ((paths (mapcar #'kc-path files)))
    (values (lean4lisp.kc:kc-run-text paths fn args :fuel fuel)
            (lean4lisp.kc:kc-compiled-run-text paths fn args :fuel fuel))))

(deftest kc-programs-agree ()
  ;; A sample of the differential cases, on the two Lisp paths.
  (dolist (c '(("kc/test/programs/arith.kc" "divmod" "-7 2" "(value (Cons -4 (Cons 1 (Nil))))")
               ("kc/test/programs/arith.kc" "divmod" "7 0" "(abort (TypeError) (Cons 7 (Cons 0 (Nil))))")
               ("kc/test/programs/arith.kc" "mod0" "7" "(abort (TypeError) (Cons 7 (Cons 0 (Nil))))")
               ("kc/test/programs/closures.kc" "wrong-arity" "" "(abort (TypeError) #<closure 2>)")
               ("kc/test/programs/match.kc" "partial" "3" "(abort (MatchFailure) 3)")
               ("kc/test/programs/equal.kc" "eq-closure-second" ""
                "(abort (TypeError) (Cons 1 (Cons #<closure 0> (Nil))))")
               ("kc/test/programs/deep.kc" "count" "100000" "(value 100000)")
               ("kc/test/programs/fuel.kc" "omega" "" "(abort (OutOfFuel) 0)")
               ("kc/test/reject/global-as-value.kc" "main" "" "(static-error)")))
    (multiple-value-bind (ref comp) (kc-both (list (first c)) (second c) (third c))
      (check (string= ref (fourth c)) "~A ~A: reference ~A, want ~A" (first c) (second c) ref (fourth c))
      (check (string= comp (fourth c)) "~A ~A: compiled ~A, want ~A" (first c) (second c) comp (fourth c)))))

(deftest kc-compiled-frames-are-per-function ()
  ;; WP-KC-INIT: the compiled path gives each global function its own frame
  ;; size.  With every global in one LABELS form (one SBCL component), every
  ;; function had the frame of the largest one: about 3.9 KB per call in
  ;; the kernel.  Here a small non-tail recursion (rec) shares the program
  ;; with a function that keeps 200 values live across calls (big); the
  ;; leaf calls a host closure that records the stack pointer.  The bytes
  ;; per level of rec must stay small (measured 2026-12-03, SBCL 2.6.11:
  ;; 40 bytes; 1616 bytes with one LABELS form).
  (let* ((n 200)
         (src (format nil "(define (id x) x)~%(define (rec n f) (if (= n 0) (call f 0) (+ 1 (rec (- n 1) f))))~%(define (big) ~{(let x~D (id ~:*~D) ~}(list~{ x~D~})~A)~%"
                      (loop for i below n collect i) (loop for i below n collect i)
                      (make-string n :initial-element #\))))
         (sp 0)
         (probe (lean4lisp.kc::make-cfn :params '(x)
                                        :fn (lambda (x) (declare (ignore x))
                                              (setf sp (sb-sys:sap-int (sb-vm::current-sp))) 0))))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string src out)
      (finish-output out)
      (let* ((comp (lean4lisp.kc:kc-compile-program (list (namestring path))))
             (depth (lambda (k)
                      (check (equal (lean4lisp.kc:kc-compiled-run comp "rec" (list k probe)) (list :value k)))
                      sp))
             (bytes (/ (abs (- (funcall depth 0) (funcall depth 1000))) 1000.0)))
        (check (eq (first (lean4lisp.kc:kc-compiled-run comp "big" '())) :value))
        (check (< 0 bytes 512) "~,1F bytes of control stack per call" bytes)))))

(deftest default-fuel-agrees-across-engines ()
  ;; ADR-034: the default per-declaration fuel is the same on every path.
  ;; CL kernel 10^8 steps; a KC engine gets *KC-FUEL-PER-CL-TICK* KC steps
  ;; per CL step, so the KC machine default (C-9) is the product, in the
  ;; reference interpreter kc/ref/interp.lisp, the compiled path (its &key
  ;; default is that variable), kc/ref/interp.py and kc/test/diff.py
  ;; (`make kc-diff` compares fuel exactly).
  (check (= +default-fuel+ (expt 10 8)) "CL default ~D" +default-fuel+)
  (check (= (* +default-fuel+ lean4lisp::*kc-fuel-per-cl-tick*) lean4lisp.kc:*default-fuel*)
         "CL ~D * ~D /= KC ~D" +default-fuel+ lean4lisp::*kc-fuel-per-cl-tick* lean4lisp.kc:*default-fuel*)
  (require :sb-introspect)
  (let ((ll (funcall (find-symbol "FUNCTION-LAMBDA-LIST" "SB-INTROSPECT") #'lean4lisp.kc:kc-compiled-run)))
    (check (member '(lean4lisp.kc::fuel lean4lisp.kc:*default-fuel*) (member '&key ll) :test #'equal)
           "compiled default ~S" ll))
  (dolist (rel '("kc/ref/interp.py" "kc/test/diff.py"))
    (let ((value (with-open-file (in (kc-path rel))
                   (loop for line = (read-line in nil) while line
                         when (and (> (length line) 15) (string= "DEFAULT_FUEL = " line :end2 15))
                           return (parse-integer line :start 15 :junk-allowed t)))))
      (check (eql value lean4lisp.kc:*default-fuel*) "~A: DEFAULT_FUEL ~A" rel value))))

(deftest kc-fuel-boundary ()
  ;; C-9: (loop 10) needs exactly 11 units on both paths.
  (dolist (fuel '(10 11))
    (multiple-value-bind (ref comp) (kc-both '("kc/test/programs/fuel.kc") "loop" "10" :fuel fuel)
      (check (string= ref comp) "fuel ~D: ~A vs ~A" fuel ref comp)
      (check (string= ref (if (= fuel 11) "(value 0)" "(abort (OutOfFuel) 0)"))))))

;;; ------------------------------------------------------------------
;;; S-1 and S-2 of the compiled path (kc/strategy.lisp, ADR-030).

(deftest kc-compiled-memo-agrees ()
  ;; C-13: the compiled path has its own hash-consing and memo tables, with
  ;; the observable behaviour of interp.lisp part (g).  For random calls of
  ;; kc/test/programs/memo.kc, small memo bounds (the memo is emptied many
  ;; times in a run; fib then makes exponentially many calls, so its
  ;; argument is small) and tiny hash-consing bounds on both paths (equal
  ;; arguments are then often not EQ), the fuel F that the compiled run
  ;; reports is exact on both paths: the result at F is the same, and at
  ;; F-1 both paths give OutOfFuel.
  (let* ((files (list (kc-path "kc/test/programs/memo.kc")))
         (ref (lean4lisp.kc:kc-load-program files))
         (comp (lean4lisp.kc:kc-compile-program files))
         (oof "(abort (OutOfFuel) 0)"))
    (flet ((show (r) (lean4lisp.kc:kc-result-string r)))
      (for-all (g :cases 60)
        (let* ((call (rand-elt g '(("fib" 15) ("sizes" 5) ("closures" 6) ("closure-pairs" 6)
                                   ("closure-twice" 6) ("twice" 9) ("second-differs" 9)
                                   ("zeros" nil) ("lists" 12))))
               (args (and (second call) (list (rand-below g (1+ (second call))))))
               (lean4lisp.kc::*memo-limit* (rand-elt g '(1 2 3 5 8 40 2000000)))
               (lean4lisp.kc::*node-limit* (rand-elt g '(1 4 4000000)))
               (lean4lisp.kc::*info-limit* (rand-elt g '(10 2000000))))
          (multiple-value-bind (r fuel) (lean4lisp.kc:kc-compiled-run comp (first call) args :fuel 100000000)
            (let ((want (show r)) (where (format nil "~A ~A memo bound ~D node bound ~D info bound ~D"
                                                 (first call) args lean4lisp.kc::*memo-limit*
                                                 lean4lisp.kc::*node-limit* lean4lisp.kc::*info-limit*)))
              (check (string= (show (lean4lisp.kc:kc-run ref (first call) args :fuel fuel)) want)
                     "~A: reference at fuel ~D" where fuel)
              (check (string= (show (lean4lisp.kc:kc-compiled-run comp (first call) args :fuel fuel)) want)
                     "~A: compiled at fuel ~D" where fuel)
              (check (string= (show (lean4lisp.kc:kc-run ref (first call) args :fuel (1- fuel))) oof)
                     "~A: reference at fuel ~D" where (1- fuel))
              (check (string= (show (lean4lisp.kc:kc-compiled-run comp (first call) args :fuel (1- fuel))) oof)
                     "~A: compiled at fuel ~D" where (1- fuel)))))))))

;;; ------------------------------------------------------------------
;;; S-1 of the reference interpreter (interp.lisp part (g), WP-CERTIFY).

(deftest kc-ref-s1-run-values-are-kept ()
  ;; The value of a reference run keeps its INFO in *KEPT*.  After the
  ;; S-1 tables are emptied (their bound), a later run that gets the value
  ;; neither walks it (INFO adds no entry) nor copies it (HC-VALUE returns
  ;; it), and the INFO is the INFO of an equal fresh value.
  (let* ((ref (lean4lisp.kc:kc-load-program (list (kc-path "kc/test/programs/memo.kc"))))
         (v (second (lean4lisp.kc:kc-run ref "range" '(3000))))
         (fresh (lean4lisp.kc:kc-list (loop for i from 3000 downto 1 collect i))))
    (check (loop for x = v then (svref x 2) while (= (length x) 3) always (gethash x lean4lisp.kc::*kept*))
           "a node of the run value is not kept")
    (clrhash lean4lisp.kc::*info*) (clrhash lean4lisp.kc::*hc*)
    (check (eq (lean4lisp.kc::hc-value v) v) "HC-VALUE copied a kept value")
    (let ((i (lean4lisp.kc::info v)))
      (check (zerop (hash-table-count lean4lisp.kc::*info*)) "INFO walked a kept value")
      (check (eql i (lean4lisp.kc::info fresh)) "a kept INFO differs from a fresh one"))
    (check (equal (lean4lisp.kc:kc-run ref "count-down" (list v)) '(:value 3000)) "count-down of the kept list")))

(deftest kc-ref-kept-values-transparent ()
  ;; Cache transparency of *KEPT* (S-1): runs that get the values of earlier
  ;; runs (lists, trees, pairs with closures dropped) give the same result
  ;; and the same exact fuel as the compiled path, whatever the S-1 and S-2
  ;; bounds and whether the tables were emptied between the runs.
  (let* ((files (list (kc-path "kc/test/programs/memo.kc")))
         (ref (lean4lisp.kc:kc-load-program files))
         (comp (lean4lisp.kc:kc-compile-program files))
         (oof "(abort (OutOfFuel) 0)"))
    (flet ((show (r) (lean4lisp.kc:kc-result-string r)))
      (for-all (g :cases 40)
        (let* ((lean4lisp.kc::*info-limit* (rand-elt g '(1 3 10 2000000)))
               (lean4lisp.kc::*memo-limit* (rand-elt g '(1 3 40 2000000)))
               (n (1+ (rand-below g 40)))
               (make (rand-elt g '(("range" "count-down") ("full" "size"))))
               (arg (second (lean4lisp.kc:kc-run ref (first make) (list (if (equal (first make) "full") (min n 8) n)))))
               (use (lambda () (when (rand-bool g) (clrhash lean4lisp.kc::*info*) (clrhash lean4lisp.kc::*hc*))
                      (list arg))))
          (multiple-value-bind (r fuel) (lean4lisp.kc:kc-compiled-run comp (second make) (list arg) :fuel 100000000)
            (let ((where (format nil "~A of ~A ~D, info bound ~D memo bound ~D" (second make) (first make) n
                                 lean4lisp.kc::*info-limit* lean4lisp.kc::*memo-limit*)))
              (dotimes (i 2)              ; the second run gets the value again
                (check (string= (show (lean4lisp.kc:kc-run ref (second make) (funcall use) :fuel fuel)) (show r))
                       "~A: reference at fuel ~D" where fuel)
                (check (string= (show (lean4lisp.kc:kc-run ref (second make) (funcall use) :fuel (1- fuel))) oof)
                       "~A: reference at fuel ~D" where (1- fuel))))))))))

(deftest kc-ref-hc-collision-keeps-node ()
  ;; S-1 keeps one node per hash.  A new node whose hash is taken by a
  ;; different node (same constructor, other fields) stays itself: HC
  ;; compares every field, not the hash or the constructor only.
  (let* ((k (lambda (name &rest xs) (coerce (cons (lean4lisp.kc:kc-sym name) xs) 'simple-vector)))
         (a (funcall k "C" 1 2)) (b (funcall k "C" 1 3)) (b2 (funcall k "C" 1 3)))
    (setf (gethash (lean4lisp.kc::code b) lean4lisp.kc::*hc*) a)        ; a collision
    (check (eq (lean4lisp.kc::hc b) b) "HC returned another node for a collision")
    (check (eq (lean4lisp.kc::hc b2) b) "HC did not share an equal node")))

(deftest kc-compiled-memo-store-after-clear ()
  ;; kc/strategy.lisp: a miss keeps the probe position for the store of the
  ;; same key; if the tables were emptied in between (the body filled the
  ;; memo to its bound), the store must probe again.  Keys 5 and 69 collide
  ;; in a table of 64 slots (the hash of a fixnum key is the fixnum).
  (let ((ms (lean4lisp.kc::make-mstate (vector (lean4lisp.kc::make-otab)))))
    (flet ((mget (k) (lean4lisp.kc::memo-get ms 0 k (lean4lisp.kc::memo-key-hash k)))
           (mput (k v slots empty) (lean4lisp.kc::memo-put ms 0 k (lean4lisp.kc::memo-key-hash k) v slots empty)))
      (multiple-value-bind (v hit slots empty) (mget 5)
        (declare (ignore v hit))
        (mput 5 :five slots empty))
      (multiple-value-bind (v hit slots empty) (mget 69)
        (declare (ignore v))
        (check (not hit))
        (lean4lisp.kc::mstate-clear ms)
        (mput 69 :sixty-nine slots empty))
      (check (equal (multiple-value-list (mget 69)) '(:sixty-nine t)) "a key stored after a clear is found")
      (check (not (nth-value 1 (mget 5))) "the clear removed the other key"))))

(deftest kc-compiled-memo-args-compare-every-argument ()
  ;; kc/strategy.lisp MEMO-GET-ARGS-K (WP-KC-STEP) reads the arguments, not
  ;; a key list, and must find exactly the entry that MEMO-GET finds for the
  ;; key.  Fixnums that differ by 2^60 have the same hash, so the argument
  ;; tuples below collide in every position: only a comparison of each
  ;; argument tells them apart.
  (let ((ms (lean4lisp.kc::make-mstate (vector (lean4lisp.kc::make-otab))))
        (big (expt 2 60)))
    (flet ((mput (k v)
             (multiple-value-bind (old hit slots empty)
                 (lean4lisp.kc::memo-get ms 0 k (lean4lisp.kc::memo-key-hash k))
               (declare (ignore old hit))
               (lean4lisp.kc::memo-put ms 0 k (lean4lisp.kc::memo-key-hash k) v slots empty)))
           (mget (a b c)
             (multiple-value-list
              (lean4lisp.kc::memo-get-args-3 ms 0 (lean4lisp.kc::memo-key-hash (list a b c)) a b c))))
      (mput (list 1 2 3) :stored)
      (check (equal (subseq (mget 1 2 3) 0 2) '(:stored t)) "the stored tuple is found")
      (check (= (lean4lisp.kc::memo-key-hash (list 1 2 3)) (lean4lisp.kc::memo-key-hash (list 1 2 (+ 3 big))))
             "the hashes collide")
      (dolist (args (list (list (+ 1 big) 2 3) (list 1 (+ 2 big) 3) (list 1 2 (+ 3 big))))
        (check (not (second (apply #'mget args))) "~S is not the stored tuple" args)))))

(deftest kc-compiled-does-not-redefine-reference ()
  ;; kc/strategy.lisp and kc/compile.lisp are in the package of
  ;; kc/ref/interp.lisp.  A definition there with the name of one in
  ;; interp.lisp would silently replace the trusted one in the image (a
  ;; draft of ADR-030 redefined MIX, the hash function of part (g)).
  (flet ((names (rel)
           (let ((out '()))
             (dolist (l (file-lines (asdf:system-relative-pathname "lean4lisp" rel)) out)
               (dolist (d '("(defun " "(defmacro " "(defvar " "(defparameter " "(defstruct ("))
                 (when (eql 0 (search d l))
                   (push (subseq l (length d) (position-if (lambda (c) (find c " ()")) l :start (length d)))
                         out)))))))
    (let ((ref (names "kc/ref/interp.lisp")))
      (check (member "mix" ref :test #'string-equal))
      (dolist (f '("kc/strategy.lisp" "kc/compile.lisp"))
        (dolist (n (names f))
          (check (not (member n ref :test #'string-equal)) "~A redefines ~A of interp.lisp" f n))))))

(deftest kc-compiled-values-cross-the-boundary ()
  ;; ADR-030: inside a compiled run a node carries two more slots; the run
  ;; boundary converts.  A result has the layout of interp.lisp, keeps its
  ;; sharing, and the same result given back is found again (import map),
  ;; also inside a new node, as the driver does with the KC environment.
  (let* ((comp (lean4lisp.kc:kc-compile-program (list (kc-path "kc/test/programs/memo.kc"))))
         (r (lean4lisp.kc:kc-compiled-run comp "full" (list 3)))
         (tree (second r)))
    (check (eq (first r) :value))
    (check (string= (with-output-to-string (s) (lean4lisp.kc:kc-print-value tree s))
                    "(Node (Node (Node (Leaf) (Leaf)) (Node (Leaf) (Leaf))) (Node (Node (Leaf) (Leaf)) (Node (Leaf) (Leaf))))"))
    (check (= (length tree) 3))
    (check (eq (svref tree 1) (svref tree 2)) "sharing is kept")
    (let ((wrapped (kc-con "Node" tree (kc-con "Leaf"))))
      (multiple-value-bind (r2 fuel) (lean4lisp.kc:kc-compiled-run comp "size" (list wrapped))
        (check (equal (second r2) 17))
        (check (= fuel 9) "size of a shared tree: ~D steps" fuel)
        (check (eq (second (lean4lisp.kc:kc-compiled-run comp "size" (list tree))) 15))))))

(deftest kc-compiled-node-generations-transparent ()
  ;; Transparency of the S-1 generations and the kept table (ADR-035): a
  ;; session of runs in which earlier runs export constructed values (trees
  ;; and lists of kc/test/programs/memo.kc, so the kept table fills) and
  ;; later runs build equal values again or receive the exported ones back,
  ;; under tiny S-1 bounds (a switch every few nodes).  The fuel F of each
  ;; compiled run is exact against the reference: the same result at F on
  ;; both paths, OutOfFuel at F-1 on both.
  (let* ((files (list (kc-path "kc/test/programs/memo.kc")))
         (ref (lean4lisp.kc:kc-load-program files))
         (comp (lean4lisp.kc:kc-compile-program files))
         (oof "(abort (OutOfFuel) 0)"))
    (flet ((show (r) (lean4lisp.kc:kc-result-string r)))
      (for-all (g :cases 30)
        (let ((lean4lisp.kc::*nodes* (lean4lisp.kc::make-otab))
              (lean4lisp.kc::*nodes-old* nil)
              (lean4lisp.kc::*nodes-kept* (lean4lisp.kc::make-ktab))
              (lean4lisp.kc::*node-limit* (rand-elt g '(1 2 4 1000000)))
              (lean4lisp.kc::*memo-limit* (rand-elt g '(3 40 2000000)))
              (exported '()))
          (dotimes (k 8)
            (let* ((call (case (rand-below g 5)
                           (0 (list "full" (rand-below g 5)))
                           (1 (list "range" (rand-below g 8)))
                           (2 (list "sizes" (rand-below g 5)))
                           (3 (list "lists" (rand-below g 8)))
                           (t (if exported
                                  (list "size-or-count" (rand-elt g exported))
                                  (list "full" 3)))))
                   (fn (first call)) (arg (second call)))
              ;; An exported tree goes back to "size", an exported list to "count-down".
              (when (equal fn "size-or-count")
                (setf fn (if (equal (lean4lisp::kc-ctor-name arg) "Cons") "count-down"
                             (if (member (lean4lisp::kc-ctor-name arg) '("Node" "Leaf") :test #'equal) "size" "fib"))))
              (multiple-value-bind (r fuel) (lean4lisp.kc:kc-compiled-run comp fn (list arg) :fuel 100000000)
                (let ((want (show r)) (where (format nil "~A, node bound ~D, memo bound ~D" fn
                                                     lean4lisp.kc::*node-limit* lean4lisp.kc::*memo-limit*)))
                  (when (and (eq (first r) :value) (simple-vector-p (second r)))
                    (push (second r) exported))
                  (check (string= (show (lean4lisp.kc:kc-run ref fn (list arg) :fuel fuel)) want)
                         "~A: reference at fuel ~D" where fuel)
                  (check (string= (show (lean4lisp.kc:kc-compiled-run comp fn (list arg) :fuel fuel)) want)
                         "~A: compiled again at fuel ~D" where fuel)
                  (check (string= (show (lean4lisp.kc:kc-run ref fn (list arg) :fuel (1- fuel))) oof)
                         "~A: reference at fuel ~D" where (1- fuel))
                  (check (string= (show (lean4lisp.kc:kc-compiled-run comp fn (list arg) :fuel (1- fuel))) oof)
                         "~A: compiled at fuel ~D" where (1- fuel)))))))))))

(deftest kc-compiled-node-generations ()
  ;; S-1 of the compiled path (kc/strategy.lisp, WP-KC-STEP): at the bound
  ;; the node table starts a new generation that keeps the exported nodes,
  ;; and a node of the previous generation is moved into the new one.  S-1
  ;; is best effort, so the property that matters for results is that every
  ;; node returned has the requested constructor and fields; the two others
  ;; are the speed-up (a term of the KC environment built again in a later
  ;; run, and a node built again just after a switch, are the same node).
  (let ((lean4lisp.kc::*nodes* (lean4lisp.kc::make-otab))
        (lean4lisp.kc::*nodes-old* nil)
        (lean4lisp.kc::*nodes-kept* (lean4lisp.kc::make-ktab))
        (pair (lean4lisp.kc:kc-sym "P")) (node (lean4lisp.kc:kc-sym "Node")) (leaf (lean4lisp.kc:kc-sym "Leaf")))
    (let* ((comp (lean4lisp.kc:kc-compile-program (list (kc-path "kc/test/programs/memo.kc"))))
           (tree (second (lean4lisp.kc:kc-compiled-run comp "full" (list 4))))
           (internal (lean4lisp.kc::imported tree))
           (lean4lisp.kc::*node-limit* 3)
           (generations 0))
      (labels ((fresh (i)
                 (let ((n (lean4lisp.kc::cnode-2 pair i (- i))))
                   (check (and (eq (svref n 0) pair) (eql (svref n 1) i) (eql (svref n 2) (- i)))
                          "node for (P ~D ~D): ~S" i (- i) n)
                   n))
               (switch ()
                 ;; fresh nodes until the next generation starts
                 (let ((before lean4lisp.kc::*nodes*))
                   (loop for i from (* 1000 (incf generations)) until (not (eq before lean4lisp.kc::*nodes*))
                         do (fresh i))))
               (build (d)
                 (if (= d 0)
                     (lean4lisp.kc::cnode-0 leaf)
                     (let ((sub (build (1- d)))) (lean4lisp.kc::cnode-2 node sub sub)))))
        (check internal "the exported tree has an internal node")
        (dotimes (k 5) (switch))
        (check (eq (build 4) internal) "an exported term built again after 5 generations is the same node")
        (let ((a (fresh 7)))
          (switch)
          (check (eq (fresh 7) a) "a node built again after one switch is the same node")
          (switch) (switch)
          (fresh 7))
        ;; Fixnums that differ by 2^60 have the same hash, so these two
        ;; nodes collide: the old generation must compare the fields.
        (let ((x (lean4lisp.kc::cnode-2 pair 1 2)) (big (+ 1 (expt 2 60))))
          (switch)
          (let ((y (lean4lisp.kc::cnode-2 pair big 2)))
            (check (= (lean4lisp.kc::node-info x) (lean4lisp.kc::node-info y)) "the hashes collide")
            (check (and (not (eq x y)) (eql (svref y 1) big)) "a colliding node of the old generation is not taken")))
        ;; The same for an exported node, which is in the kept table.
        (let* ((list (lean4lisp.kc::imported (second (lean4lisp.kc:kc-compiled-run comp "range" (list 3)))))
               (cons-sym (svref list 0))
               (big (+ 3 (expt 2 60))))
          (switch)
          (check (eq (lean4lisp.kc::cnode-2 cons-sym 3 (svref list 2)) list) "the exported list is found")
          (let ((y (lean4lisp.kc::cnode-2 cons-sym big (svref list 2))))
            (check (= (lean4lisp.kc::node-info list) (lean4lisp.kc::node-info y)) "the hashes collide")
            (check (and (not (eq y list)) (eql (svref y 1) big)) "a colliding kept node is not taken")))
        (check (>= (lean4lisp.kc::ktab-count lean4lisp.kc::*nodes-kept*) 5) "kept ~D exported nodes"
               (lean4lisp.kc::ktab-count lean4lisp.kc::*nodes-kept*))))))

;;; ------------------------------------------------------------------
;;; Level port: CL level structs -> KC values (calculus.md §6 names).

(defun kc-con (name &rest fields) (coerce (cons (lean4lisp.kc:kc-sym name) fields) 'simple-vector))

(defun name->kc (n)
  (cond ((eq n (anonymous-name)) (kc-con "Anon"))
        ((stringp (name-component n))
         (kc-con "Str" (name->kc (name-prefix n))
                 (lean4lisp.kc:kc-list (map 'list #'char-code (name-component n)))))
        (t (kc-con "Num" (name->kc (name-prefix n)) (name-component n)))))

(defun level->kc (l)
  (cond ((level-zero-p l) (kc-con "Zero"))
        ((level-succ-p l) (kc-con "Succ" (level->kc (level-succ-of l))))
        ((level-max-p l) (kc-con "Max" (level->kc (level-lhs l)) (level->kc (level-rhs l))))
        ((level-imax-p l) (kc-con "IMax" (level->kc (level-lhs l)) (level->kc (level-rhs l))))
        (t (kc-con "Param" (name->kc (level-param-name l))))))

(defvar *kc-level-ref* nil)
(defvar *kc-level-compiled* nil)

(defun kc-level-programs ()
  (unless *kc-level-ref*
    (let ((files (list (kc-path "kernel/level.kc"))))
      (setf *kc-level-ref* (lean4lisp.kc:kc-load-program files)
            *kc-level-compiled* (lean4lisp.kc:kc-compile-program files))))
  (values *kc-level-ref* *kc-level-compiled*))

(defun kc-bool-result (r)
  "T or NIL for a result (:value (True|False)); :ERROR for anything else."
  (if (and (eq (first r) :value) (simple-vector-p (second r)))
      (let ((c (symbol-name (svref (second r) 0))))
        (cond ((string= c "True") t) ((string= c "False") nil) (t :error)))
      :error))

(defun kc-level<= (a b)
  "level<= of kernel/level.kc on both KC paths, as two values."
  (multiple-value-bind (ref comp) (kc-level-programs)
    (let ((args (list (level->kc a) (level->kc b))))
      (values (kc-bool-result (lean4lisp.kc:kc-run ref "level<=" args))
              (kc-bool-result (lean4lisp.kc:kc-compiled-run comp "level<=" args))))))

(deftest kc-level-known-cases ()
  (dolist (c '(("u" "(max u v)" t) ("1" "u" nil) ("(imax u v)" "(max u v)" t)
               ("(max u v)" "(imax u v)" nil) ("u" "(imax u v)" nil) ("u" "(imax u (succ v))" t)))
    (multiple-value-bind (ref comp) (kc-level<= (lv (first c)) (lv (second c)))
      (check (eq ref (third c)) "KC reference level<= ~A ~A = ~A" (first c) (second c) ref)
      (check (eq comp (third c)) "KC compiled level<= ~A ~A = ~A" (first c) (second c) comp))))

(deftest kc-level-agrees-with-cl-kernel ()
  ;; Property: the KC port (reference and compiled) gives the same answer as
  ;; the CL kernel's LEVEL<= on random level pairs.  Precondition: none.
  (for-all (g)
    (let* ((a (gen-level g 4)) (b (gen-level g 4)) (want (level<= a b)))
      (multiple-value-bind (ref comp) (kc-level<= a b)
        (check (and (eq ref want) (eq comp want))
               "level<= ~A ~A: CL ~A, KC reference ~A, KC compiled ~A"
               (level-to-string a) (level-to-string b) want ref comp)))))

(defun kc-names (names)
  "A CL list of names as a KC list."
  (reduce (lambda (n acc) (kc-con "Cons" (name->kc n) acc)) names
          :from-end t :initial-value (kc-con "Nil")))

(deftest kc-level-split-set-agrees-with-cl-kernel ()
  ;; ADR-037: the KC split set (imax-rhs-params) is the CL split set, in the
  ;; same order, and level<= agrees with the CL kernel, on levels with
  ;; max of a parameter and a successor inside imax right arguments.
  (multiple-value-bind (ref comp) (kc-level-programs)
    (for-all (g)
      (let* ((a (gen-level-zero-mix g 4)) (b (gen-level-zero-mix g 4)) (want (level<= a b))
             (ps (lean4lisp.kernel::%imax-rhs-params b (lean4lisp.kernel::%imax-rhs-params a '())))
             (args (list (level->kc b)
                         (second (lean4lisp.kc:kc-run ref "imax-rhs-params"
                                                      (list (level->kc a) (kc-con "Nil")))))))
        (check (lean4lisp.kc::kc-equal (second (lean4lisp.kc:kc-run ref "imax-rhs-params" args))
                                       (kc-names ps))
               "split set of ~A, ~A" (level-to-string a) (level-to-string b))
        (check (lean4lisp.kc::kc-equal (second (lean4lisp.kc:kc-compiled-run comp "imax-rhs-params" args))
                                       (kc-names ps))
               "compiled split set of ~A, ~A" (level-to-string a) (level-to-string b))
        (multiple-value-bind (r c) (kc-level<= a b)
          (check (and (eq r want) (eq c want))
                 "level<= ~A ~A: CL ~A, KC reference ~A, KC compiled ~A"
                 (level-to-string a) (level-to-string b) want r c))))))

(deftest kc-level-undecided-imax-aborts ()
  ;; Fail closed: normal-form of an IMax whose right argument has status
  ;; (StUnknown) aborts (an internal error), as the CL kernel signals
  ;; KERNEL-INVARIANT-VIOLATION; it never guesses zero or positive.
  (check-signals kernel-invariant-violation (level-normal-form (lv "(imax u v)")))
  (check-signals kernel-invariant-violation (level-normal-form (lv "(imax u (max (succ w) (imax v x)))")))
  (multiple-value-bind (ref comp) (kc-level-programs)
    (dolist (s '("(imax u v)" "(imax u (max (succ w) (imax v x)))"))
      (dolist (r (list (lean4lisp.kc:kc-run ref "normal-form" (list (level->kc (lv s))))
                       (lean4lisp.kc:kc-compiled-run comp "normal-form" (list (level->kc (lv s))))))
        (check (eq (first r) :abort) "normal-form ~A: ~S" s (first r))))))

(deftest kc-level-zero-status-known-cases ()
  ;; The zero status, both orders of max, on both KC paths.
  (multiple-value-bind (ref comp) (kc-level-programs)
    (dolist (c '(("0" "StZero") ("(succ u)" "StPos") ("u" "StUnknown")
                 ("(max u (succ v))" "StPos") ("(max (succ v) u)" "StPos")
                 ("(max 0 u)" "StUnknown") ("(max u 0)" "StUnknown") ("(max 0 0)" "StZero")
                 ("(imax (succ u) v)" "StUnknown") ("(imax u 1)" "StPos") ("(imax 1 0)" "StZero")))
      (dolist (r (list (lean4lisp.kc:kc-run ref "zero-status" (list (level->kc (lv (first c)))))
                       (lean4lisp.kc:kc-compiled-run comp "zero-status" (list (level->kc (lv (first c)))))))
        (check (lean4lisp.kc::kc-equal (second r) (kc-con (second c)))
               "zero-status ~A: ~S, want ~A" (first c) r (second c))))))

(deftest kc-c-structured-name-identity ()
  ;; Regression test (Finding 4): structured Lean names (Str (Anon) "A.B") and
  ;; (Str (Str (Anon) "A") "B") are distinct despite having the same dot-joined
  ;; printed form.  An unsafe declaration under the first name must not poison
  ;; a valid declaration under the second name in kc/ref/interp.c FailSet or
  ;; disagree under --certify-c.
  (let* ((bin (merge-pathnames "build/kc-interp" (asdf:system-source-directory "lean4lisp")))
         (ndjson (format nil "~{~A~%~}"
                         '("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"
                           "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A.B\"}}"
                           "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"A\"}}"
                           "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"B\"}}"
                           "{\"il\":1,\"succ\":0}"
                           "{\"ie\":0,\"sort\":1}"
                           "{\"ie\":1,\"sort\":0}"
                           "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":true}}"
                           "{\"def\":{\"name\":3,\"levelParams\":[],\"type\":0,\"value\":1,\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[3]}}"))))
    (when (probe-file bin)
      (uiop:with-temporary-file (:pathname path :type "ndjson")
        (with-open-file (out path :direction :output :if-exists :supersede)
          (write-string ndjson out))
        (let ((out (with-output-to-string (s)
                     (let ((code (lean4lisp:check-file
                                  (namestring path) :engine :cl :certify-c t :stream s)))
                       ;; First decl is unsafe (UNKNOWN), second is ACCEPTED -> overall exit 2,
                       ;; NOT exit 1 (false rejection) and NOT exit 3 (certification failure).
                       (check (= code 2) "structured-name certify-c exit code ~D, want 2" code)))))
          (check (search "CERTIFIED (C KC reference interpreter, 2 declarations re-checked)" out)
                 "expected C certification agreement, got:~%~A" out))))))

(deftest kc-rt-certify-export-agreement ()
  ;; When build/kc-interp-rt is built (Rattle-verified x86-64 certifier),
  ;; verify `--certify-rt` agreement on structured names + poly-id.ndjson.
  (let* ((root (asdf:system-source-directory "lean4lisp"))
         (bin (merge-pathnames "build/kc-interp-rt" root))
         (poly (merge-pathnames "test/data/export/poly-id.ndjson" root))
         (ndjson (format nil "~{~A~%~}"
                         '("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"
                           "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A.B\"}}"
                           "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"A\"}}"
                           "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"B\"}}"
                           "{\"il\":1,\"succ\":0}"
                           "{\"ie\":0,\"sort\":1}"
                           "{\"ie\":1,\"sort\":0}"
                           "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":true}}"
                           "{\"def\":{\"name\":3,\"levelParams\":[],\"type\":0,\"value\":1,\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[3]}}"))))
    (when (probe-file bin)
      (let ((out (with-output-to-string (s)
                   (let ((code (lean4lisp:check-file
                                (namestring poly) :engine :kc :certify-rt t :stream s)))
                     (check (= code 0) "poly-id certify-rt exit code ~D, want 0" code)))))
        (check (search "CERTIFIED (Rattle KC reference certifier," out)
               "expected Rattle certification agreement on poly-id, got:~%~A" out))
      (uiop:with-temporary-file (:pathname path :type "ndjson")
        (with-open-file (out path :direction :output :if-exists :supersede)
          (write-string ndjson out))
        (let ((out (with-output-to-string (s)
                     (let ((code (lean4lisp:check-file
                                  (namestring path) :engine :cl :certify-rt t :stream s)))
                       (check (= code 2) "structured-name certify-rt exit code ~D, want 2" code)))))
          (check (search "CERTIFIED (Rattle KC reference certifier, 2 declarations re-checked)" out)
                 "expected Rattle certification agreement on structured names, got:~%~A" out))))))
