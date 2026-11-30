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
                   (level<= (lv "(imax u v)") (lv "(imax w (imax u v))")))))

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
