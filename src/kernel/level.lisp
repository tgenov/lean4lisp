;;;; level.lisp -- universe levels and the level decision procedure.
;;;;
;;;; Syntax:  l ::= zero | succ l | max l l | imax l l | param n
;;;; Semantics: a valuation V maps each parameter to a natural number.
;;;;   [zero] = 0, [succ l] = [l]+1, [max a b] = max([a],[b]),
;;;;   [imax a b] = 0 if [b] = 0, else max([a],[b]),  [param p] = V(p).
;;;; Judgments:  a <= b  iff  [a] <= [b] for every valuation V.
;;;;             a == b  iff  a <= b and b <= a.
;;;;
;;;; The decision procedure is complete for this semantics (SPECIFICATION.md
;;;; §3.2, ARCHITECTURE.md ADR-004).  Lean's reference kernel uses an
;;;; incomplete procedure.  Completeness can only make us accept more valid
;;;; level equations; it cannot accept an invalid one.  SOUNDNESS.md D-1
;;;; records this divergence.

(in-package #:lean4lisp.kernel)

(defstruct (level (:constructor nil) (:copier nil)))

(defstruct (level-zero (:include level) (:constructor %make-level-zero ()) (:copier nil)))
(defstruct (level-succ (:include level) (:constructor %mk-succ (of)) (:copier nil))
  (of nil :type level :read-only t))
(defstruct (level-max (:include level) (:constructor %mk-max (lhs rhs)) (:copier nil))
  (lhs nil :type level :read-only t)
  (rhs nil :type level :read-only t))
(defstruct (level-imax (:include level) (:constructor %mk-imax (lhs rhs)) (:copier nil))
  (lhs nil :type level :read-only t)
  (rhs nil :type level :read-only t))
(defstruct (level-param (:include level) (:constructor %mk-param (name)) (:copier nil))
  (name nil :type name :read-only t))

(defvar *level-zero* (%make-level-zero))
(defun level-zero () *level-zero*)
(defun mk-succ (l) (%mk-succ l))
(defun mk-max (a b) (%mk-max a b))
(defun mk-imax (a b) (%mk-imax a b))
(defun mk-param (n) (%mk-param n))

(defun level-lhs (l)
  (etypecase l (level-max (level-max-lhs l)) (level-imax (level-imax-lhs l))))
(defun level-rhs (l)
  (etypecase l (level-max (level-max-rhs l)) (level-imax (level-imax-rhs l))))

(defun level-of-nat (n)
  (check-type n (integer 0))
  (let ((l (level-zero))) (dotimes (i n l) (setf l (mk-succ l)))))

;;; ------------------------------------------------------------------
;;; Syntactic operations

(defun level-equal (a b)
  "Syntactic equality."
  (or (eq a b)
      (typecase a
        (level-zero (level-zero-p b))
        (level-succ (and (level-succ-p b) (level-equal (level-succ-of a) (level-succ-of b))))
        (level-max (and (level-max-p b)
                        (level-equal (level-max-lhs a) (level-max-lhs b))
                        (level-equal (level-max-rhs a) (level-max-rhs b))))
        (level-imax (and (level-imax-p b)
                         (level-equal (level-imax-lhs a) (level-imax-lhs b))
                         (level-equal (level-imax-rhs a) (level-imax-rhs b))))
        (level-param (and (level-param-p b) (eq (level-param-name a) (level-param-name b)))))))

(defun level-instantiate (l subst)
  "Replace parameters by levels.  SUBST is an alist (NAME . LEVEL)."
  (if (null subst)
      l
      (labels ((walk (l)
                 (etypecase l
                   (level-zero l)
                   (level-succ (mk-succ (walk (level-succ-of l))))
                   (level-max (mk-max (walk (level-max-lhs l)) (walk (level-max-rhs l))))
                   (level-imax (mk-imax (walk (level-imax-lhs l)) (walk (level-imax-rhs l))))
                   (level-param (let ((hit (assoc (level-param-name l) subst :test #'eq)))
                                  (if hit (cdr hit) l))))))
        (walk l))))

(defun level-params-of (l &optional acc)
  "List of parameter names in L (no duplicates), added to ACC."
  (etypecase l
    (level-zero acc)
    (level-succ (level-params-of (level-succ-of l) acc))
    ((or level-max level-imax)
     (level-params-of (level-rhs l) (level-params-of (level-lhs l) acc)))
    (level-param (adjoin (level-param-name l) acc :test #'eq))))

(defun level-eval (l valuation)
  "Evaluate L.  VALUATION is a function from a parameter NAME to a natural.
This is the reference semantics; the test oracle uses it."
  (etypecase l
    (level-zero 0)
    (level-succ (1+ (level-eval (level-succ-of l) valuation)))
    (level-max (max (level-eval (level-max-lhs l) valuation)
                    (level-eval (level-max-rhs l) valuation)))
    (level-imax (let ((b (level-eval (level-imax-rhs l) valuation)))
                  (if (zerop b) 0 (max (level-eval (level-imax-lhs l) valuation) b))))
    (level-param (funcall valuation (level-param-name l)))))

(defun level-to-string (l)
  (etypecase l
    (level-zero "0")
    (level-succ (let ((k 0))
                  (loop while (level-succ-p l) do (incf k) (setf l (level-succ-of l)))
                  (if (level-zero-p l)
                      (princ-to-string k)
                      (format nil "~A+~D" (level-to-string l) k))))
    (level-max (format nil "(max ~A ~A)" (level-to-string (level-max-lhs l))
                       (level-to-string (level-max-rhs l))))
    (level-imax (format nil "(imax ~A ~A)" (level-to-string (level-imax-lhs l))
                        (level-to-string (level-imax-rhs l))))
    (level-param (name-to-string (level-param-name l)))))

;;; ------------------------------------------------------------------
;;; Decision procedure
;;;
;;; Step 1 (case split).  Let P be the set of parameters that occur inside the
;;; right argument of some imax in either side.  For each p in P, the
;;; valuations split into V(p) = 0 and V(p) >= 1.  In the second case we
;;; write V(p) = V'(p) + 1 and substitute (succ p) for p.  This is a bijection
;;; of valuations, so the inequality holds iff it holds in both branches.
;;; After all of P is replaced (by zero or by succ p), each right argument of
;;; an imax is "definitely zero" or "definitely positive" by syntax (lemma
;;; L-ZERO in SPECIFICATION.md §3.2), so imax can be removed.
;;;
;;; Step 2 (normal form).  An imax-free level denotes
;;;    max(c, p1+k1, ..., pn+kn)
;;; with constant c and one offset per parameter.  We represent it as
;;; (c . alist).
;;;
;;; Step 3 (comparison).  max(c, pi+ki) <= max(d, qj+mj) for all valuations iff
;;;   (a) c <= max(d, m1, ..., mm)   [the all-zero valuation is the worst case]
;;;   (b) for each pi+ki there is qj = pi with mj >= ki  [else let V(pi) grow].

(defun %definitely-zero-p (l)
  "For a level whose parameters all occur under succ: return T if [l] = 0 for
every valuation, NIL if [l] >= 1 for every valuation."
  (etypecase l
    (level-zero t)
    (level-succ nil)
    (level-max (and (%definitely-zero-p (level-max-lhs l))
                    (%definitely-zero-p (level-max-rhs l))))
    (level-imax (%definitely-zero-p (level-imax-rhs l)))
    (level-param (invariant "level parameter ~A not eliminated before zero test"
                            (name-to-string (level-param-name l))))))

(defun %imax-rhs-params (l acc)
  (etypecase l
    (level-zero acc)
    (level-succ (%imax-rhs-params (level-succ-of l) acc))
    (level-max (%imax-rhs-params (level-max-rhs l) (%imax-rhs-params (level-max-lhs l) acc)))
    (level-imax (%imax-rhs-params (level-imax-lhs l)
                                  (level-params-of (level-imax-rhs l) acc)))
    (level-param acc)))

(defun %nf-shift (nf k)
  (cons (+ (car nf) k) (mapcar (lambda (e) (cons (car e) (+ (cdr e) k))) (cdr nf))))

(defun %nf-max (a b)
  (let ((alist (copy-alist (cdr a))))
    (dolist (e (cdr b))
      (let ((hit (assoc (car e) alist :test #'eq)))
        (if hit (setf (cdr hit) (max (cdr hit) (cdr e))) (push (cons (car e) (cdr e)) alist))))
    (cons (max (car a) (car b)) alist)))

(defun %normal-form (l split-params)
  "Normal form of L.  Every parameter in SPLIT-PARAMS must already be
substituted away."
  (etypecase l
    (level-zero (cons 0 nil))
    (level-succ (%nf-shift (%normal-form (level-succ-of l) split-params) 1))
    (level-max (%nf-max (%normal-form (level-max-lhs l) split-params)
                        (%normal-form (level-max-rhs l) split-params)))
    (level-imax (if (%definitely-zero-p (level-imax-rhs l))
                    (cons 0 nil)
                    (%nf-max (%normal-form (level-imax-lhs l) split-params)
                             (%normal-form (level-imax-rhs l) split-params))))
    (level-param (cons 0 (list (cons (level-param-name l) 0))))))

(defun %nf<= (a b)
  (and (<= (car a) (reduce #'max (cdr b) :key #'cdr :initial-value (car b)))
       (every (lambda (e)
                (let ((hit (assoc (car e) (cdr b) :test #'eq)))
                  (and hit (>= (cdr hit) (cdr e)))))
              (cdr a))))

(defparameter *level-split-limit* 16
  "Maximum number of parameters to case-split on.  Above this the procedure
signals RESOURCE-EXHAUSTED (verdict UNKNOWN), never a guess.")

(defun level<= (a b)
  "Decide [a] <= [b] for every valuation."
  (let ((ps (%imax-rhs-params b (%imax-rhs-params a '()))))
    (when (> (length ps) *level-split-limit*)
      (error 'resource-exhausted :message
             (format nil "level comparison needs ~D case splits" (length ps))))
    (labels ((split (ps a b)
               (if (null ps)
                   (%nf<= (%normal-form a '()) (%normal-form b '()))
                   (let* ((p (first ps))
                          (zero (list (cons p (level-zero))))
                          (succ (list (cons p (mk-succ (mk-param p))))))
                     (and (split (rest ps) (level-instantiate a zero) (level-instantiate b zero))
                          (split (rest ps) (level-instantiate a succ) (level-instantiate b succ)))))))
      (split ps a b))))

(defun level-equiv (a b)
  "Decide [a] = [b] for every valuation."
  (or (level-equal a b)
      (and (level<= a b) (level<= b a))))

(defun level-normal-form (l)
  "Normal form (c . alist) of an imax-free level.  For diagnostics and tests."
  (%normal-form l '()))
