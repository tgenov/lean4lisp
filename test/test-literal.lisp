;;;; test-literal.lisp -- Nat and String literals (SPECIFICATION.md §4.8,
;;;; §5.3, §6.1, §7.3 NATOP-VALID, §9.5; doc/design/literals.md §5).
;;;;
;;;; The preludes below are small, in surface syntax.  The operations are
;;;; written with Nat.rec; their defining equations hold by iota, so
;;;; NATOP-VALID validates them.  Fake operations have the right type and a
;;;; wrong body.

(in-package #:lean4lisp.test)

(defparameter *lit-nat-bool-eq*
  "(inductive () 0 ((Nat Type ((Nat.zero Nat) (Nat.succ (-> Nat Nat))))))
   (inductive () 0 ((Bool Type ((Bool.false Bool) (Bool.true Bool)))))
   (inductive (u) 2 ((Eq (pi ((a (Sort u)) (x a)) (-> a Prop))
     ((Eq.refl (pi ((a (Sort u)) (x a)) ((const Eq u) a x x)))))))")

(defparameter *lit-add*
  "(def Nat.add () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) Nat) x (fun ((n Nat) (ih Nat)) (Nat.succ ih)) y)))")

(defparameter *lit-ops*
  "(def Nat.pred () (-> Nat Nat)
     (fun ((x Nat)) ((const Nat.rec 1) (fun ((n Nat)) Nat) Nat.zero (fun ((n Nat) (ih Nat)) n) x)))
   (def Nat.sub () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) Nat) x (fun ((n Nat) (ih Nat)) (Nat.pred ih)) y)))
   (def Nat.mul () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) Nat) Nat.zero (fun ((n Nat) (ih Nat)) (Nat.add ih x)) y)))
   (def Nat.pow () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) Nat) (Nat.succ Nat.zero)
                          (fun ((n Nat) (ih Nat)) (Nat.mul ih x)) y)))
   (def Nat.shiftLeft () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) (-> Nat Nat)) (fun ((a Nat)) a)
                          (fun ((n Nat) (ih (-> Nat Nat))) (fun ((a Nat)) (ih (Nat.mul 2 a)))) y x)))
   (def Nat.beq () (-> Nat Nat Bool)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) (-> Nat Bool))
          (fun ((m Nat)) ((const Nat.rec 1) (fun ((k Nat)) Bool) Bool.true
                                            (fun ((k Nat) (ih Bool)) Bool.false) m))
          (fun ((n Nat) (ih (-> Nat Bool)))
            (fun ((m Nat)) ((const Nat.rec 1) (fun ((k Nat)) Bool) Bool.false
                                              (fun ((k Nat) (ih2 Bool)) (ih k)) m)))
          x y)))
   (def Nat.ble () (-> Nat Nat Bool)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) (-> Nat Bool))
          (fun ((m Nat)) Bool.true)
          (fun ((n Nat) (ih (-> Nat Bool)))
            (fun ((m Nat)) ((const Nat.rec 1) (fun ((k Nat)) Bool) Bool.false
                                              (fun ((k Nat) (ih2 Bool)) (ih k)) m)))
          x y)))
   (def Nat.div () (-> Nat Nat Nat) (fun ((x Nat) (y Nat)) x))
   (def Nat.shiftRight () (-> Nat Nat Nat) (fun ((x Nat) (y Nat)) x))
   (def Nat.log2 () (-> Nat Nat) (fun ((n Nat)) n))")

;;; A fake Nat.add with the right type: it computes x * y by repeated
;;; addition.  Then a Nat.mul with the correct equations, over the fake add.
(defparameter *lit-fake-add*
  "(def Nat.add () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) Nat) Nat.zero
          (fun ((n Nat) (ih Nat))
            ((const Nat.rec 1) (fun ((k Nat)) Nat) ih (fun ((k Nat) (ih2 Nat)) (Nat.succ ih2)) x))
          y)))
   (def Nat.mul () (-> Nat Nat Nat)
     (fun ((x Nat) (y Nat))
       ((const Nat.rec 1) (fun ((n Nat)) Nat) Nat.zero (fun ((n Nat) (ih Nat)) (Nat.add ih x)) y)))")

(defparameter *lit-string*
  "(inductive (u) 1 ((List (-> (Sort (succ u)) (Sort (succ u)))
     ((List.nil (pi ((a (Sort (succ u)))) ((const List u) a)))
      (List.cons (pi ((a (Sort (succ u))) (x a) (xs ((const List u) a))) ((const List u) a)))))))
   (inductive () 0 ((Char Type ((Char.mk (-> Nat Char))))))
   (def Char.ofNat () (-> Nat Char) (fun ((n Nat)) (Char.mk n)))
   (inductive () 0 ((String Type ((String.mk (-> ((const List 0) Char) String))))))
   (def String.ofList () (-> ((const List 0) Char) String)
     (fun ((l ((const List 0) Char))) (String.mk l)))")

(defun lit-env (&rest sources) (apply #'ind-env sources))

(defun lit-verdicts (env src &key (mode :validated) (policy (make-axiom-policy)) (fuel +default-fuel+))
  (check-all (decls src) :env env :nat-extension mode :policy policy :fuel fuel))

(defun lit-verdict (env src &rest keys)
  (car (last (apply #'lit-verdicts env src keys))))

(defun lit-status (env src &rest keys)
  (verdict-status (apply #'lit-verdict env src keys)))

(defvar *thm-counter* 0)

(defun thm-name (name)
  "NAME with a new numeric suffix: the tests check many theorems in one
environment, and an accepted theorem stays in it."
  (format nil "~A_~D" name (incf *thm-counter*)))

(defun eq-thm (name lhs rhs &optional (proof rhs))
  "A theorem NAME_k : Eq Nat LHS RHS := Eq.refl Nat PROOF."
  (format nil "(theorem ~A () ((const Eq 1) Nat ~A ~A) ((const Eq.refl 1) Nat ~A))"
          (thm-name name) lhs rhs proof))

(defun bool-thm (name lhs rhs)
  (format nil "(theorem ~A () ((const Eq 1) Bool ~A ~A) ((const Eq.refl 1) Bool ~A))"
          (thm-name name) lhs rhs rhs))

;;; ------------------------------------------------------------------
;;; T-NATLIT, NAT-SHAPE

(deftest r-lit-2-literal-typing-needs-shape ()
  ;; No Nat: REJECTED (Q-11).
  (let ((v (lit-verdict (make-empty-environment) "(axiom n () Prop) (def k () n 5)")))
    (check (eq (verdict-status v) :rejected))
    (check (search "NAT-SHAPE" (verdict-message v))))
  ;; The real shape: accepted.
  (check (eq :accepted (lit-status (lit-env *lit-nat-bool-eq*) "(def k () Nat 5)")))
  (check (eq :accepted (lit-status (lit-env *lit-nat-bool-eq*)
                                   "(def k () Nat 123456789012345678901234567890)")))
  ;; Wrong shapes.  An empty Nat would make natLit 0 an inhabitant of an
  ;; empty type: the literal must be REJECTED.
  (dolist (nat '("(inductive () 0 ((Nat Type ())))"
                 "(inductive () 0 ((Nat Type ((Nat.succ (-> Nat Nat)) (Nat.zero Nat)))))"
                 "(inductive () 0 ((Nat Type ((Nat.zero Nat) (Nat.succ (-> Nat Nat)) (Nat.two Nat)))))"
                 "(inductive () 0 ((Nat Prop ((Nat.zero Nat) (Nat.succ (-> Nat Nat))))))"
                 "(inductive () 0 ((Nat Type ((Nat.zero Nat) (Nat.succ (-> Nat Nat Nat))))))"
                 "(inductive () 0 ((Nat Type ((Nat.zero Nat) (Nat.succ (-> Nat Nat)))) (Odd Type ())))"
                 "(axiom Nat () Type)"))
    (let ((v (lit-verdict (lit-env nat) "(def k () Nat 0)")))
      (check (eq (verdict-status v) :rejected) "~A: ~A ~A" nat (verdict-status v) (verdict-message v)))))

;;; ------------------------------------------------------------------
;;; C-NATLIT

(deftest literal-nat-conversion ()
  (let ((env (lit-env *lit-nat-bool-eq*)))
    (check (eq :accepted (lit-status env (eq-thm "t3" "3" "(Nat.succ (Nat.succ (Nat.succ Nat.zero)))"))))
    (check (eq :accepted (lit-status env (eq-thm "t3r" "(Nat.succ (Nat.succ (Nat.succ Nat.zero)))" "3"))))
    (check (eq :accepted (lit-status env (eq-thm "t0" "0" "Nat.zero"))))
    (check (eq :accepted (lit-status env (eq-thm "ts" "(Nat.succ 41)" "42"))))
    (check (eq :rejected (lit-status env (eq-thm "t23" "2" "3"))))
    (check (eq :rejected (lit-status env (eq-thm "t2s" "2" "(Nat.succ (Nat.succ (Nat.succ Nat.zero)))"))))
    (check (eq :rejected (lit-status env (eq-thm "t0s" "0" "(Nat.succ Nat.zero)"))))
    (with-checking-context (env '())
      ;; The succ folding of C-NATLIT.
      (let ((w (whnf (ex "(Nat.succ (Nat.succ 5))"))))
        (check (and (nat-lit-p w) (= (nat-lit-value w) 7))))
      ;; natLit (n+1) against Nat.succ x compares natLit n with x.
      (let ((x (fresh-local (nm "x") (ex "Nat"))))
        (check (not (defeq-p (mk-nat-lit 3) (mk-app (ex "Nat.succ") x))))
        (check (not (defeq-p (mk-nat-lit 0) x)))
        (check (defeq-p (mk-app (ex "Nat.succ") (mk-nat-lit 4)) (mk-nat-lit 5)))))))

(deftest literal-nat-conversion-property ()
  ;; For random n < 1000: natLit n ≡ succⁿ zero, and natLit n ≢ natLit m
  ;; for m ≠ n (ROADMAP M2 deliverable).
  (let ((env (lit-env *lit-nat-bool-eq*)))
    (for-all (g :cases 50)
      (let ((n (rand-below g 1000))
            (d (1+ (rand-below g 5))))
       (with-checking-context (env '())
        (let ((unary (mk-const (nm "Nat.zero") '())))
          (dotimes (i n) (setf unary (mk-app (mk-const (nm "Nat.succ") '()) unary)))
          (check (defeq-p (mk-nat-lit n) unary))
          (check (defeq-p unary (mk-nat-lit n)))
          (check (not (defeq-p (mk-nat-lit (+ n d)) unary)))
          (check (not (defeq-p (mk-nat-lit n) (mk-nat-lit (+ n d)))))))))))

;;; ------------------------------------------------------------------
;;; T-STRLIT, STR-SHAPE, C-STRLIT

(deftest literal-string-typing-and-expansion ()
  (let ((env (lit-env *lit-nat-bool-eq* *lit-string*)))
    (check (eq :accepted (lit-status env "(def s () String \"ab\")")))
    ;; Code points, not UTF-8 bytes (arena bugs/str-lit-utf8).
    (check (eq :accepted
               (lit-status env "(theorem t () ((const Eq 1) String \"é€😀\"
                                  (String.ofList ((const List.cons 0) Char (Char.ofNat 233)
                                                  ((const List.cons 0) Char (Char.ofNat 8364)
                                                   ((const List.cons 0) Char (Char.ofNat 128512)
                                                    ((const List.nil 0) Char))))))
                                 ((const Eq.refl 1) String \"é€😀\"))")))
    ;; Regression for arena bugs/str-lit-utf8-bad: the UTF-8 bytes of "é"
    ;; are not its expansion.
    (check (eq :rejected
               (lit-status env "(theorem bad () ((const Eq 1) String \"é\"
                                  (String.ofList ((const List.cons 0) Char (Char.ofNat 195)
                                                  ((const List.cons 0) Char (Char.ofNat 169)
                                                   ((const List.nil 0) Char)))))
                                 ((const Eq.refl 1) String \"é\"))")))
    (check (eq :rejected (lit-status env "(theorem bad2 () ((const Eq 1) String \"a\" \"b\")
                                            ((const Eq.refl 1) String \"a\"))")))
    (check (eq :accepted (lit-status env "(theorem e () ((const Eq 1) String \"\"
                                            (String.ofList ((const List.nil 0) Char)))
                                            ((const Eq.refl 1) String \"\"))")))
    ;; R-PROJ and R-IOTA on a string literal use the expansion.
    (check (eq :accepted
               (lit-status env "(theorem p () ((const Eq 1) ((const List 0) Char) (proj String 0 \"a\")
                                  ((const List.cons 0) Char (Char.ofNat 97) ((const List.nil 0) Char)))
                                 ((const Eq.refl 1) ((const List 0) Char) (proj String 0 \"a\")))")))
    (check (eq :accepted
               (lit-status env "(theorem r () ((const Eq 1) Nat
                                  ((const String.rec 1) (fun ((s String)) Nat)
                                     (fun ((l ((const List 0) Char))) 7) \"xyz\") 7)
                                 ((const Eq.refl 1) Nat 7))"))))
  ;; Without String.ofList (STR-SHAPE fails): REJECTED.
  (let ((v (lit-verdict (lit-env *lit-nat-bool-eq*) "(axiom String () Type) (def s () String \"ab\")")))
    (check (eq (verdict-status v) :rejected))
    (check (search "STR-SHAPE" (verdict-message v))))
  ;; Wrong type of Char.ofNat: REJECTED.
  (let ((v (lit-verdict (lit-env *lit-nat-bool-eq*)
                        "(inductive (u) 1 ((List (-> (Sort (succ u)) (Sort (succ u)))
                           ((List.nil (pi ((a (Sort (succ u)))) ((const List u) a)))
                            (List.cons (pi ((a (Sort (succ u))) (x a) (xs ((const List u) a))) ((const List u) a)))))))
                         (axiom Char () Type) (axiom String () Type)
                         (axiom Char.ofNat () (-> Char Char))
                         (axiom String.ofList () (-> ((const List 0) Char) String))
                         (def s () String \"ab\")")))
    (check (eq (verdict-status v) :rejected))))

(deftest r-lit-3-expansion-axioms-are-tracked ()
  ;; The constants of the expansion count for axiom tracking (SPEC §4.8).
  ;; With an empty String and an axiom String.ofList, "x" inhabits String
  ;; only through the axiom, which the verdict must report.
  (let* ((env (lit-env *lit-nat-bool-eq*
                       "(inductive (u) 1 ((List (-> (Sort (succ u)) (Sort (succ u)))
                          ((List.nil (pi ((a (Sort (succ u)))) ((const List u) a)))
                           (List.cons (pi ((a (Sort (succ u))) (x a) (xs ((const List u) a))) ((const List u) a)))))))
                        (inductive () 0 ((Char Type ((Char.mk (-> Nat Char))))))
                        (def Char.ofNat () (-> Nat Char) (fun ((n Nat)) (Char.mk n)))
                        (inductive () 0 ((String Type ())))"))
         (vs (lit-verdicts env "(axiom String.ofList () (-> ((const List 0) Char) String))
                                (def s () String \"x\")"))
         (v (second vs)))
    (check (eq (verdict-status v) :accepted))
    (check (member (nm "String.ofList") (verdict-axioms v)))
    (check (eq :rejected (verdict-status
                          (lit-verdict env "(def t () String \"y\")"
                                       :policy (make-axiom-policy :allowed '())))))))

;;; ------------------------------------------------------------------
;;; NATOP-VALID and R-NATOP

(defun natop-env () (lit-env *lit-nat-bool-eq* *lit-add* *lit-ops*))

(deftest literal-natop-validated-acceleration ()
  (let ((env (natop-env)))
    ;; The validatable operations are validated; the others are not.
    (dolist (n '("Nat.add" "Nat.sub" "Nat.mul" "Nat.pow" "Nat.shiftLeft" "Nat.beq" "Nat.ble"))
      (check (natop-validated-p (env-lookup env (nm n))) "~A is not validated" n))
    (dolist (n '("Nat.div" "Nat.shiftRight" "Nat.log2" "Nat.pred"))
      (check (not (natop-validated-p (env-lookup env (nm n)))) "~A is validated" n))
    ;; Arena other/nat-lit-add, other/nat-lit-sub, other/nat-lit-ble: the
    ;; numbers are too large for unfolding; validated acceleration needs no
    ;; assumption.
    (dolist (src (list (eq-thm "a" "(Nat.add 123456789 987654321)" "1111111110")
                       (eq-thm "s" "(Nat.sub 1000000 1000001)" "0")
                       (eq-thm "s2" "(Nat.sub 1000001 1000000)" "1")
                       (eq-thm "m" "(Nat.mul 123456789 987654321)" "121932631112635269")
                       (eq-thm "p" "(Nat.pow 3 100)" "515377520732011331036461129765621272702107522001")
                       (eq-thm "l" "(Nat.shiftLeft 3 70)" "3541774862152233910272")
                       (eq-thm "l0" "(Nat.shiftLeft 0 18446744073709551616)" "0")
                       (bool-thm "b" "(Nat.ble 1000000 1000001)" "Bool.true")
                       (bool-thm "b2" "(Nat.ble 1000001 1000000)" "Bool.false")
                       (bool-thm "e" "(Nat.beq 1000000 1000000)" "Bool.true")
                       (bool-thm "e2" "(Nat.beq 1000000 1000001)" "Bool.false")
                       (eq-thm "z" "(Nat.add Nat.zero 5)" "5")))
      (let ((v (lit-verdict env src)))
        (check (eq (verdict-status v) :accepted) "~A: ~A ~A" src (verdict-status v) (verdict-message v))
        (check (null (verdict-extensions v)) "~A reports ~S" src (verdict-extensions v))))
    ;; Wrong results are REJECTED (arena other/nat-lit-add-bad).
    (dolist (src (list (eq-thm "a" "(Nat.add 123456789 987654321)" "1111111111" "(Nat.add 123456789 987654321)")
                       (bool-thm "b" "(Nat.ble 1000001 1000000)" "Bool.true")))
      (check (eq :rejected (lit-status env src)) "~A" src))
    ;; In mode off, nothing accelerates: small cases still work by unfolding.
    (check (eq :accepted (lit-status env (eq-thm "a" "(Nat.add 2 3)" "5") :mode :off)))
    (check (eq :unknown (lit-status env (eq-thm "a" "(Nat.add 123456789 987654321)" "1111111110")
                                    :mode :off :fuel 100000)))))

(deftest r-lit-1-fake-nat-add-is-not-trusted ()
  ;; doc/design/literals.md §5: a fake Nat.add (it computes x * y) is not
  ;; validated, and its use never reduces by big-number addition in mode
  ;; validated.  Regression test for the trust-by-name hazard (R-LIT-1).
  (let ((env (lit-env *lit-nat-bool-eq* *lit-fake-add*)))
    (check (not (natop-validated-p (env-lookup env (nm "Nat.add")))))
    ;; Nat.mul has correct equations, but over a fake add: not validated.
    (check (not (natop-validated-p (env-lookup env (nm "Nat.mul")))))
    (check (eq :rejected (lit-status env (eq-thm "bad" "(Nat.add 6 3)" "9" "(Nat.add 6 3)"))))
    (check (eq :accepted (lit-status env (eq-thm "ok" "(Nat.add 6 3)" "18" "(Nat.add 6 3)"))))
    (check (eq :rejected (lit-status env (eq-thm "badm" "(Nat.mul 3 4)" "12" "(Nat.mul 3 4)"))))
    (check (eq :accepted (lit-status env (eq-thm "okm" "(Nat.mul 3 4)" "0" "(Nat.mul 3 4)"))))
    ;; Mode assume: the operation is assumed, and the verdict reports it.
    (let ((v (lit-verdict env (eq-thm "assumed" "(Nat.add 6 3)" "9" "(Nat.add 6 3)") :mode :assume)))
      (check (eq (verdict-status v) :accepted))
      (check (equal (verdict-extensions v) '("ext:Nat.add"))))))

(deftest r-lit-4-log2-is-not-accelerated ()
  ;; Arena bugs/nat-log2-not-native(-bad): Nat.log2 is not accelerated, in
  ;; any mode.
  (let ((env (natop-env)))
    (dolist (mode '(:validated :assume :off))
      (check (eq :accepted (lit-status env (eq-thm "t" "(Nat.log2 8)" "8") :mode mode)))
      (check (eq :rejected (lit-status env (eq-thm "t" "(Nat.log2 8)" "3" "(Nat.log2 8)") :mode mode))))))

(deftest literal-natop-assume-reports-extension ()
  ;; Nat.div is not validatable.  Here it is fake (div x y = x).
  (let ((env (natop-env)))
   (flet ((src () (eq-thm "d" "(Nat.div 7 2)" "3" "(Nat.div 7 2)")))
    ;; validated: unfolds, 7 ≠ 3.
    (check (eq :rejected (lit-status env (src))))
    (check (eq :rejected (lit-status env (src) :mode :off)))
    ;; assume: accelerates and reports.
    (let ((v (lit-verdict env (src) :mode :assume)))
      (check (eq (verdict-status v) :accepted))
      (check (equal (verdict-extensions v) '("ext:Nat.div"))))
    ;; Lean's conventions: x / 0 = 0, sub truncates.
    (check (eq :accepted (lit-status env (eq-thm "d0" "(Nat.div 7 0)" "0" "(Nat.div 7 0)") :mode :assume)))
    ;; A validated operation is not reported in mode assume.
    (let ((v (lit-verdict env (eq-thm "a" "(Nat.add 2 3)" "5") :mode :assume)))
      (check (eq (verdict-status v) :accepted))
      (check (null (verdict-extensions v))))
    ;; Arena bugs/nat-shift-huge: shiftRight 42 (2^64) = 0 without a huge shift.
    (let ((v (lit-verdict env (eq-thm "r" "(Nat.shiftRight 42 18446744073709551616)" "0"
                                      "(Nat.shiftRight 42 18446744073709551616)")
                          :mode :assume)))
      (check (eq (verdict-status v) :accepted))
      (check (equal (verdict-extensions v) '("ext:Nat.shiftRight")))))))

(deftest literal-extension-policy ()
  (let ((env (natop-env)))
   (flet ((src () (eq-thm "d" "(Nat.div 7 2)" "3" "(Nat.div 7 2)")))
    (let ((v (lit-verdict env (src) :mode :assume :policy (make-axiom-policy :extensions '()))))
      (check (eq (verdict-status v) :rejected))
      (check (eq (verdict-category v) :axiom-policy)))
    (check (eq :accepted (lit-status env (src) :mode :assume
                                     :policy (make-axiom-policy :extensions '("ext:Nat.div")))))
    ;; --no-axioms does not restrict extensions (SPEC §9.5).
    (check (eq :accepted (lit-status env (src) :mode :assume
                                     :policy (make-axiom-policy :allowed '())))))))

(deftest literal-extensions-are-transitive ()
  ;; t2 does not reduce Nat.div itself, but it uses t1, whose check did.
  (let* ((env (natop-env))
         (vs (lit-verdicts env "(theorem t1 () ((const Eq 1) Nat (Nat.div 7 2) 3)
                                   ((const Eq.refl 1) Nat (Nat.div 7 2)))
                                (theorem t2 () ((const Eq 1) Nat (Nat.div 7 2) 3) t1)"
                           :mode :assume)))
    (check (equal (mapcar #'verdict-status vs) '(:accepted :accepted)))
    (check (equal (verdict-extensions (second vs)) '("ext:Nat.div")))
    (check (equal (constant-extensions (env-lookup env (nm "t2"))) '("ext:Nat.div")))))

(deftest r-lit-5-natop-size-guard ()
  ;; doc/design/literals.md §5: Nat.pow 2 (2^30) gives UNKNOWN, never a hang.
  ;; The right side forces the reduction of the left side.
  (let ((env (natop-env)))
    (dolist (n '(1073741824 16777217))
      (let ((v (lit-verdict env (eq-thm "g" (format nil "(Nat.pow 2 ~D)" n)
                                        (format nil "(Nat.add (Nat.pow 2 ~D) 0)" n)
                                        (format nil "(Nat.pow 2 ~D)" n)))))
        (check (eq (verdict-status v) :unknown) "pow 2 ~D: ~A" n (verdict-status v))
        (check (eq (verdict-category v) :unsupported))))
    (check (eq :unknown (lit-status env (eq-thm "g" "(Nat.shiftLeft 1 18446744073709551616)"
                                                "(Nat.add (Nat.shiftLeft 1 18446744073709551616) 0)"
                                                "(Nat.shiftLeft 1 18446744073709551616)"))))
    ;; Small cases of the guarded operations still compute.
    (check (eq :accepted (lit-status env (eq-thm "g" "(Nat.pow 1 18446744073709551616)" "1"))))
    (check (eq :accepted (lit-status env (eq-thm "g" "(Nat.pow 0 18446744073709551616)" "0"))))))

(deftest r-lit-6-natop-needs-exact-type ()
  ;; R-NATOP needs type(Nat.op) = Nat → Nat → Nat (→ Bool for beq, ble), in
  ;; every mode, so that the reduct has the type of the redex.  This Nat.gcd
  ;; returns a Bool: it is never accelerated, only unfolded.
  (let ((env (lit-env *lit-nat-bool-eq*
                      "(def Nat.gcd () (-> Nat Nat Bool) (fun ((x Nat) (y Nat)) Bool.true))")))
    (dolist (mode '(:validated :assume))
      (let ((v (lit-verdict env (bool-thm "g" "(Nat.gcd 6 4)" "Bool.true") :mode mode)))
        (check (eq (verdict-status v) :accepted) "~A: ~A ~A" mode (verdict-status v) (verdict-message v))
        (check (null (verdict-extensions v)))))))

(deftest literal-no-fold-with-free-variables ()
  ;; ADR-022: NAT-REDUCE does not fold a term with a free variable, even when
  ;; the variable is a local with a literal value; WHNF still reaches the
  ;; numeral through zeta and delta, and conversion still decides it.
  (let ((env (natop-env)))
    (with-checking-context (env '())
      (let* ((x (fresh-local (nm "x") (ex "Nat") (mk-nat-lit 2)))
             (e (mk-app (mk-app (ex "Nat.add") x) (mk-nat-lit 3))))
        (check (null (lean4lisp.kernel::nat-reduce e)))
        (check (lean4lisp.kernel::nat-reduce (ex "(Nat.add 2 3)")))
        (check (defeq-p e (mk-nat-lit 5)))
        (check (not (defeq-p e (mk-nat-lit 6))))))))
