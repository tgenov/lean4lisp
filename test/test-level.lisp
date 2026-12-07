;;;; test-level.lisp -- universe levels.

(in-package #:lean4lisp.test)

(defun lv (x) (parse-level (first (read-surface-forms x))))

(deftest level-basic-equivalences ()
  (check (level-equiv (lv "(max u v)") (lv "(max v u)")))
  (check (level-equiv (lv "(succ (max u v))") (lv "(max (succ u) (succ v))")))
  (check (level-equiv (lv "(max u u)") (lv "u")))
  (check (level-equiv (lv "(max u 0)") (lv "u")))
  (check (level-equiv (lv "(imax u 0)") (lv "0")))
  (check (level-equiv (lv "(imax u (succ v))") (lv "(max u (succ v))")))
  (check (level-equiv (lv "(imax 0 u)") (lv "u")))
  (check (level-equiv (lv "(imax u u)") (lv "u")))
  (check (level-equiv (lv "(max 1 (succ u))") (lv "(succ u)")))
  (check (level-equiv (lv "(imax u (imax v w))") (lv "(max (imax u w) (imax v w))")))
  (check (level-equiv (lv "(imax u (max v w))") (lv "(max (imax u v) (imax u w))"))))

(deftest level-non-equivalences ()
  (check (not (level-equiv (lv "u") (lv "v"))))
  (check (not (level-equiv (lv "(succ u)") (lv "u"))))
  (check (not (level-equiv (lv "(imax u v)") (lv "(max u v)"))))   ; differ at v = 0
  (check (not (level-equiv (lv "0") (lv "1"))))
  (check (not (level-equiv (lv "(max u 1)") (lv "(succ u)")))))    ; differ at u >= 1? no: at u=1, 1 vs 2

(deftest level-leq ()
  (check (level<= (lv "u") (lv "(max u v)")))
  (check (level<= (lv "0") (lv "u")))
  (check (not (level<= (lv "1") (lv "u"))))
  (check (level<= (lv "1") (lv "(succ u)")))
  (check (level<= (lv "(imax u v)") (lv "(max u v)")))
  (check (not (level<= (lv "(max u v)") (lv "(imax u v)"))))
  (check (level<= (lv "u") (lv "(imax u (succ v))")))
  ;; Arena tests level-imax-leq / level-imax-normalization: u <= imax u v is false (v = 0).
  (check (not (level<= (lv "u") (lv "(imax u v)")))))

(deftest level-split-limit ()
  ;; Too many case splits must give RESOURCE-EXHAUSTED, never an answer.
  (let ((*level-split-limit* 1))
    (check-signals resource-exhausted
                   (level<= (lv "(imax u v)") (lv "(imax w (max u v))")))))

(deftest level-instantiate ()
  (let ((l (lv "(max u (succ v))")))
    (check (level-equiv (level-instantiate l (list (cons (nm "u") (lv "2"))
                                                   (cons (nm "v") (lv "0"))))
                        (lv "2")))))

(deftest level-oracle-agreement ()
  ;; Property: LEVEL<= agrees with brute-force evaluation.
  ;; Precondition: none (all levels over params u, v, w).
  (for-all (g)
    (let ((a (gen-level g 4)) (b (gen-level g 4)))
      (check (eq (level<= a b) (oracle-level<= a b))
             "level<= ~A ~A: procedure ~A, oracle ~A"
             (level-to-string a) (level-to-string b) (level<= a b) (oracle-level<= a b)))))

(deftest level-equiv-is-equivalence ()
  (for-all (g)
    (let ((a (gen-level g 3)) (b (gen-level g 3)) (c (gen-level g 3)))
      (check (level-equiv a a))
      (check (eq (level-equiv a b) (level-equiv b a)))
      (when (and (level-equiv a b) (level-equiv b c))
        (check (level-equiv a c))))))

(deftest level-leq-stable-under-substitution ()
  ;; Property: a <= b implies a[σ] <= b[σ] for any substitution σ.
  (for-all (g)
    (let* ((a (gen-level g 3)) (b (gen-level g 3))
           (sigma (mapcar (lambda (p) (cons p (gen-level g 2))) *level-param-names*)))
      (when (level<= a b)
        (check (level<= (level-instantiate a sigma) (level-instantiate b sigma))
               "~A <= ~A but not after substitution" (level-to-string a) (level-to-string b))))))

;;; R-LVL-1: the split set.  Mathlib v4.36.0 (CategoryTheory) states levels
;;; of the form imax a1 (imax a2 ... (imax an 0)), the level of a proposition
;;; with n binders.  Every parameter occurs in a right argument of an imax,
;;; but none can make one of them zero or positive.  Splitting on every
;;; parameter needed 18 to 24 splits (UNKNOWN [resource]); the zero-relevant
;;; split set (ADR-037) is empty.  Lean's mk_imax folds imax u 0 to 0.
(defparameter *r-lvl-1-mathlib-chains*
  (list
   ;; CategoryTheory.Limits.CatCospanTransformMorphism.whiskerLeft._proof_2, 18 parameters
   "(imax (+ u_1 2) (imax (+ u_6 2) (imax (+ u_10 2) (imax (+ u_16 2) (imax (+ u_17 2) (imax (+ u_18 2) (imax (+ u_11 2) (imax (+ u_3 2) (imax (+ u_12 2) (imax (+ (max u_1 (+ u_4 1)) 1) (imax (+ (max u_6 (+ u_5 1)) 1) (imax (+ (max u_10 (+ u_7 1)) 1) (imax (+ (max u_4 (max u_5 (max u_1 u_6))) 1) (imax (+ (max u_7 (max u_5 (max u_10 u_6))) 1) (imax (+ (max u_16 (+ u_13 1)) 1) (imax (+ (max u_17 (+ u_14 1)) 1) (imax (+ (max u_18 (+ u_15 1)) 1) (imax (+ (max u_13 (max u_14 (max u_16 u_17))) 1) (imax (+ (max u_15 (max u_14 (max u_18 u_17))) 1) (imax (+ (max u_11 (+ u_8 1)) 1) (imax (+ (max u_3 (+ u_2 1)) 1) (imax (+ (max u_12 (+ u_9 1)) 1) (imax (+ (max u_8 (max u_2 (max u_11 u_3))) 1) (imax (+ (max u_9 (max u_2 (max u_12 u_3))) 1) (imax (max (max (max (max (max (max (max (max (max (max (max (+ u_1 1) (+ u_6 1)) (+ u_10 1)) (+ u_16 1)) (+ u_17 1)) (+ u_18 1)) (+ u_4 1)) (+ u_5 1)) (+ u_7 1)) (+ u_13 1)) (+ u_14 1)) (+ u_15 1)) (imax (max (max (max (max (max (max (max (max (max (max (max (+ u_16 1) (+ u_17 1)) (+ u_18 1)) (+ u_11 1)) (+ u_3 1)) (+ u_12 1)) (+ u_13 1)) (+ u_14 1)) (+ u_15 1)) (+ u_8 1)) (+ u_2 1)) (+ u_9 1)) (imax (max (max (max (max (max (max (max (max (max (max (max (+ u_16 1) (+ u_17 1)) (+ u_18 1)) (+ u_11 1)) (+ u_3 1)) (+ u_12 1)) (+ u_13 1)) (+ u_14 1)) (+ u_15 1)) (+ u_8 1)) (+ u_2 1)) (+ u_9 1)) (imax (+ (max (max (max (max (max u_16 u_17) u_18) u_8) u_2) u_9) 1) 0))))))))))))))))))))))))))))"
   ;; CategoryTheory.Limits.CatCospanTransform.associator._proof_2, 24 parameters
   "(imax (+ u_1 2) (imax (+ u_6 2) (imax (+ u_10 2) (imax (+ u_22 2) (imax (+ u_23 2) (imax (+ u_24 2) (imax (+ u_16 2) (imax (+ u_17 2) (imax (+ u_18 2) (imax (+ (max u_1 (+ u_4 1)) 1) (imax (+ (max u_6 (+ u_5 1)) 1) (imax (+ (max u_10 (+ u_7 1)) 1) (imax (+ (max u_4 (max u_5 (max u_1 u_6))) 1) (imax (+ (max u_7 (max u_5 (max u_10 u_6))) 1) (imax (+ (max u_22 (+ u_19 1)) 1) (imax (+ (max u_23 (+ u_20 1)) 1) (imax (+ (max u_24 (+ u_21 1)) 1) (imax (+ (max u_19 (max u_20 (max u_22 u_23))) 1) (imax (+ (max u_21 (max u_20 (max u_24 u_23))) 1) (imax (+ (max u_16 (+ u_13 1)) 1) (imax (+ (max u_17 (+ u_14 1)) 1) (imax (+ (max u_18 (+ u_15 1)) 1) (imax (+ (max u_13 (max u_14 (max u_16 u_17))) 1) (imax (+ (max u_15 (max u_14 (max u_18 u_17))) 1) (imax (+ u_11 2) (imax (+ u_3 2) (imax (+ u_12 2) (imax (+ (max u_11 (+ u_8 1)) 1) (imax (+ (max u_3 (+ u_2 1)) 1) (imax (+ (max u_12 (+ u_9 1)) 1) (imax (+ (max u_8 (max u_2 (max u_11 u_3))) 1) (imax (+ (max u_9 (max u_2 (max u_12 u_3))) 1) (imax (max (max (max (max (max (max (max (max (max (max (max (+ u_1 1) (+ u_6 1)) (+ u_10 1)) (+ u_22 1)) (+ u_23 1)) (+ u_24 1)) (+ u_4 1)) (+ u_5 1)) (+ u_7 1)) (+ u_19 1)) (+ u_20 1)) (+ u_21 1)) (imax (max (max (max (max (max (max (max (max (max (max (max (+ u_22 1) (+ u_23 1)) (+ u_24 1)) (+ u_16 1)) (+ u_17 1)) (+ u_18 1)) (+ u_19 1)) (+ u_20 1)) (+ u_21 1)) (+ u_13 1)) (+ u_14 1)) (+ u_15 1)) (imax (max (max (max (max (max (max (max (max (max (max (max (+ u_16 1) (+ u_17 1)) (+ u_18 1)) (+ u_11 1)) (+ u_3 1)) (+ u_12 1)) (+ u_13 1)) (+ u_14 1)) (+ u_15 1)) (+ u_8 1)) (+ u_2 1)) (+ u_9 1)) 0)))))))))))))))))))))))))))))))))))"))

;; CategoryTheory.Functor.whiskeringLeft₄ObjObjObjObj, 18 parameters: an imax
;; chain that ends in a successor, so it is positive.  Mathlib compares it
;; with 0 (false); the answer is decided without a case split.
(defparameter *r-lvl-1-mathlib-positive-chain*
  "(imax (+ (max (max (max (max (max (max (max (max (max (max (max (max u_9 u_8) v_9) v_8) u_7) (max u_8 v_9)) v_7) u_6) (max (max u_7 u_8) v_9)) v_6) u_5) (max (max (max u_6 u_7) u_8) v_9)) v_5) 2) (imax (+ (max (max (max (max (max (max (max (max (max (max (max (max (max u_9 u_8) v_9) v_8) u_7) (max u_8 v_9)) v_7) u_6) (max (max u_7 u_8) v_9)) v_6) u_5) (max (max (max u_6 u_7) u_8) v_9)) v_5) (+ (max (max (max (max u_5 u_6) u_7) u_8) v_9) 1)) 1) (imax (+ (max (max (max (max (max (max (max (max (max (max (max (max u_9 u_4) v_9) v_4) u_3) (max u_4 v_9)) v_3) u_2) (max (max u_3 u_4) v_9)) v_2) u_1) (max (max (max u_2 u_3) u_4) v_9)) v_1) 2) (imax (+ (max (max (max (max (max (max (max (max (max (max (max (max (max u_9 u_4) v_9) v_4) u_3) (max u_4 v_9)) v_3) u_2) (max (max u_3 u_4) v_9)) v_2) u_1) (max (max (max u_2 u_3) u_4) v_9)) v_1) (+ (max (max (max (max u_1 u_2) u_3) u_4) v_9) 1)) 1) (+ (max (max (max (max (max u_5 u_6) u_7) u_8) v_9) (max (max (max (max (max u_1 u_2) u_3) u_4) v_9) (max (max (max (max (max (max (max (max (max (max (max (max (max u_9 u_8) v_9) v_8) u_7) (max u_8 v_9)) v_7) u_6) (max (max u_7 u_8) v_9)) v_6) u_5) (max (max (max u_6 u_7) u_8) v_9)) v_5) (max (max (max (max (max (max (max (max (max (max (max (max u_9 u_4) v_9) v_4) u_3) (max u_4 v_9)) v_3) u_2) (max (max u_3 u_4) v_9)) v_2) u_1) (max (max (max u_2 u_3) u_4) v_9)) v_1)))) 2)))))")

(deftest r-lvl-1-imax-zero-chains-need-no-split ()
  ;; The Mathlib levels compare with 0 without a single case split.
  (let ((*level-split-limit* 0))
    (dolist (s *r-lvl-1-mathlib-chains*)
      (let ((l (lv s)))
        (check (level<= l (lv "0")))
        (check (level-equiv l (lv "0")))
        (check (not (level<= (lv "1") l)))))
    (let ((l (lv *r-lvl-1-mathlib-positive-chain*)))
      (check (not (level<= l (lv "0"))))
      (check (level<= (lv "1") l)))))

(deftest r-lvl-1-split-set-is-zero-relevant ()
  ;; A parameter outside the positions that decide zero or positive is not
  ;; split; a parameter in a nested imax under a positive argument is.
  (let ((*level-split-limit* 0))
    (check (level-equiv (lv "(imax u (imax v 0))") (lv "0")))
    (check (level-equiv (lv "(imax u (max v (succ w)))") (lv "(max u v (succ w))")))
    (check (level-equiv (lv "(imax u (max (succ w) v))") (lv "(max u (succ w) v)")))
    (check (level-equiv (lv "(imax u (imax v (succ w)))") (lv "(max u v (succ w))")))
    (check (not (level<= (lv "(max u v (succ w))") (lv "(imax u (succ w))"))))
    (check-signals resource-exhausted
                   (level<= (lv "(imax u (max (succ w) (imax v x)))") (lv "(max u (succ w))"))))
  (let ((*level-split-limit* 1))
    ;; [imax u (max (succ w) (imax v x))] = max(u, w+1, imax v x): x is split.
    (check (level-equiv (lv "(imax u (max (succ w) (imax v x)))")
                        (lv "(max u (succ w) (imax v x))")))
    (check (not (level<= (lv "(imax u (max (succ w) (imax v x)))") (lv "(max u (succ w))"))))))

(deftest level-zero-status-sound ()
  ;; Property: :ZERO means [l] = 0 and :POS means [l] >= 1 for every
  ;; valuation (lemma L-ZERO), checked over values 0..3.
  (for-all (g)
    (let* ((l (gen-level-zero-mix g 4))
           (st (lean4lisp.kernel::%zero-status l)))
      (loop for u from 0 to 3 do
        (loop for v from 0 to 3 do
          (loop for w from 0 to 3 do
            (let ((x (level-eval l (lambda (n) (cond ((eq n (first *level-param-names*)) u)
                                                     ((eq n (second *level-param-names*)) v)
                                                     (t w))))))
              (check (case st (:zero (= x 0)) (:pos (>= x 1)) (t t))
                     "~A has status ~A but value ~D" (level-to-string l) st x))))))))

(defun %full-split-level<= (a b)
  "The decision procedure before ADR-037: split on every parameter of every
imax right argument.  Test oracle for the smaller split set."
  (labels ((rhs-params (l acc)
             (cond ((level-succ-p l) (rhs-params (level-succ-of l) acc))
                   ((level-max-p l) (rhs-params (level-rhs l) (rhs-params (level-lhs l) acc)))
                   ((level-imax-p l) (rhs-params (level-lhs l) (level-params-of (level-rhs l) acc)))
                   (t acc)))
           (split (ps a b)
             (if (null ps)
                 (lean4lisp.kernel::%nf<= (level-normal-form a) (level-normal-form b))
                 (let ((p (first ps)))
                   (and (split (rest ps) (level-instantiate a (list (cons p (level-zero))))
                               (level-instantiate b (list (cons p (level-zero)))))
                        (split (rest ps) (level-instantiate a (list (cons p (mk-succ (mk-param p)))))
                               (level-instantiate b (list (cons p (mk-succ (mk-param p)))))))))))
    (split (rhs-params b (rhs-params a '())) a b)))

(deftest level-split-set-agrees-with-full-split ()
  ;; Property: the zero-relevant split set gives the same answer as the
  ;; full split and as the brute-force oracle, on levels with max of a
  ;; parameter and a successor (both orders) inside imax right arguments.
  (for-all (g)
    (let ((a (gen-level-zero-mix g 3)) (b (gen-level-zero-mix g 3)))
      (let ((new (level<= a b)) (old (%full-split-level<= a b)) (oracle (oracle-level<= a b)))
        (check (and (eq new old) (eq new oracle))
               "~A <= ~A: procedure ~A, full split ~A, oracle ~A"
               (level-to-string a) (level-to-string b) new old oracle)))))
