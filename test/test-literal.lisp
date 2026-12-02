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

;;; ------------------------------------------------------------------
;;; R-RES-3: a literal step costs one unit of fuel per 64-bit word
;;;
;;; Each test checks one step on a literal X of about 1000 words.  At the
;;; default fuel it is decided; at a small fuel it is UNKNOWN [resource],
;;; while the same input on a small literal is still decided at that fuel.
;;; With a charge of one unit per step (scripts/mutants.py res-3-*), the
;;; large input is also decided at the small fuel.

(defparameter *res-3-x* (expt 2 64000) "A literal of 1001 words.")
(defparameter *res-3-fuel* 600 "Enough for the small inputs, not for X.")

(defun res-3-check (env make-src expected)
  "MAKE-SRC maps a literal to an input.  Check that it ends with EXPECTED
for 5 at the small fuel and for X at the default fuel, and with UNKNOWN
[resource] for X at the small fuel."
  (let ((x *res-3-x*))
    (flet ((run (n fuel) (lit-verdict env (funcall make-src n) :fuel fuel)))
      (let ((small (run 5 *res-3-fuel*))
            (big (run x +default-fuel+))
            (big-low (run x *res-3-fuel*)))
        (check (eq (verdict-status small) expected) "small: ~A ~A"
               (verdict-status small) (verdict-message small))
        (check (eq (verdict-status big) expected) "big: ~A ~A"
               (verdict-status big) (verdict-message big))
        (check (and (eq (verdict-status big-low) :unknown)
                    (eq (verdict-category big-low) :resource))
               "big at fuel ~D: ~A ~A ~A" *res-3-fuel* (verdict-status big-low)
               (verdict-category big-low) (verdict-message big-low))))))

(deftest r-res-3-natop-charges-literal-size ()
  ;; R-NATOP: Nat.add X 1.
  (res-3-check (natop-env)
               (lambda (n) (eq-thm "r" (format nil "(Nat.add ~D 1)" n) (format nil "~D" (1+ n))))
               :accepted))

(deftest r-res-3-iota-expansion-charges-literal-size ()
  ;; C-NATLIT in R-IOTA: Nat.pred X (Nat.rec on a literal major premise).
  (res-3-check (natop-env)
               (lambda (n) (eq-thm "r" (format nil "(Nat.pred ~D)" n) (format nil "~D" (1- n))))
               :accepted))

(deftest r-res-3-conversion-expansion-charges-literal-size ()
  ;; C-NATLIT in conversion: X ≡ Nat.succ a, for an axiom a.  Not
  ;; convertible, so REJECTED when decided.
  (res-3-check (lit-env *lit-nat-bool-eq* "(axiom a () Nat)")
               (lambda (n) (eq-thm "r" (format nil "~D" n) "(Nat.succ a)" (format nil "~D" n)))
               :rejected))

(deftest r-res-3-succ-folding-charges-literal-size ()
  ;; The succ folding of C-NATLIT: Nat.succ X.
  (res-3-check (natop-env)
               (lambda (n) (eq-thm "r" (format nil "(Nat.succ ~D)" n) (format nil "~D" (1+ n))))
               :accepted))

;;; ------------------------------------------------------------------
;;; NATOP-VALID for div, mod and shiftRight (NATOP-DIV, NATOP-MOD, NATOP-SHR)
;;;
;;; The fixture is the dependency cone of Nat.div, Nat.mod and Nat.shiftRight
;;; in a real v4.36.0 export (arena perf/gf3-matrix-product, sliced; 152
;;; declarations in export order).  Forgeries replace one declaration by a
;;; definition of the same type and a wrong value; the declarations after it
;;; refer to it by name, as in a real file.

(defparameter *natop-prelude-path* "test/data/export/natop/prelude-div-mod.ndjson")

(defun natop-prelude-items ()
  (with-open-file (in (asdf:system-relative-pathname "lean4lisp" *natop-prelude-path*)
                      :external-format :utf-8)
    (read-export in)))

(defun item-position (items name)
  (or (position-if (lambda (i) (and (input-item-p i) (member (nm name) (input-names i))))
                   items)
      (error "no item ~A" name)))

(defun forge-items (items name value &key before)
  "ITEMS with the definition NAME replaced by a definition of the same type
and the value VALUE (surface syntax).  BEFORE: surface declarations inserted
before it."
  (let* ((k (item-position items name))
         (old (nth k items)))
    (append (subseq items 0 k)
            (and before (decls before))
            (list (make-definition-decl (decl-name old) (decl-level-params old) (decl-type old)
                                        (ex value)))
            (nthcdr (1+ k) items))))

(defun natop-prelude-env (items &key (mode :validated))
  "Check ITEMS; every declaration must be accepted.  Return the environment."
  (multiple-value-bind (vs env) (check-all items :nat-extension mode)
    (dolist (v vs env)
      (check (eq (verdict-status v) :accepted) "setup: ~A ~A: ~A"
             (and (verdict-name v) (name-to-string (verdict-name v)))
             (verdict-status v) (verdict-message v)))))

(defun validated-p (env name)
  (natop-validated-p (env-lookup env (nm name))))

(defun natop-thm-status (env lhs rhs &key (mode :validated) (fuel +default-fuel+))
  "The verdict of the theorem LHS = RHS (Nat), proved by Eq.refl."
  (let ((v (car (last (check-all (decls (eq-thm "t" lhs rhs lhs)) :env env :nat-extension mode
                                                                    :fuel fuel)))))
    (values (verdict-status v) (verdict-extensions v))))

(defvar *natop-prelude-env* nil)
(defun natop-prelude () (or *natop-prelude-env*
                            (setf *natop-prelude-env* (natop-prelude-env (natop-prelude-items)))))

(deftest literal-natop-div-mod-shiftright-validated ()
  ;; The real operations, read in export order, are validated.  The helpers
  ;; (go, modCore) have no flag: their equations are checked with the
  ;; operation.
  (let ((env (natop-prelude)))
    (dolist (n '("Nat.ble" "Nat.sub" "Nat.div" "Nat.mod" "Nat.shiftRight"))
      (check (validated-p env n) "~A is not validated" n))
    (dolist (n '("Nat.div.go" "Nat.modCore" "Nat.modCore.go"))
      (check (not (validated-p env n)) "~A has the flag" n))
    ;; Big operands: unfolding cannot do these; validated acceleration needs
    ;; no assumption.  x / 0 = 0, x % 0 = x, divisor > dividend.
    (dolist (c '(("(Nat.div 18446744073709551615 7)" "2635249153387078802")
                 ("(Nat.mod 18446744073709551615 7)" "1")
                 ("(Nat.div 18446744073709551615 0)" "0")
                 ("(Nat.mod 18446744073709551615 0)" "18446744073709551615")
                 ("(Nat.div 7 18446744073709551615)" "0")
                 ("(Nat.mod 7 18446744073709551615)" "7")
                 ("(Nat.mod 0 0)" "0")
                 ("(Nat.shiftRight 18446744073709551615 60)" "15")
                 ("(Nat.shiftRight 42 18446744073709551616)" "0")))
      (multiple-value-bind (status exts) (natop-thm-status env (first c) (second c))
        (check (eq status :accepted) "~A = ~A: ~A" (first c) (second c) status)
        (check (null exts) "~A reports ~S" (first c) exts)))
    (dolist (c '(("(Nat.div 18446744073709551615 7)" "2635249153387078803")
                 ("(Nat.mod 18446744073709551615 0)" "0")
                 ("(Nat.shiftRight 42 18446744073709551616)" "42")))
      (check (eq :rejected (natop-thm-status env (first c) (second c))) "~A = ~A" (first c) (second c)))))

(deftest literal-natop-fuel-equations-are-well-typed ()
  ;; NATOP-TERM: every side of every equation has a type, and the two types
  ;; agree (INFER-TYPE checks every premise, independently of the builder).
  (let ((env (natop-prelude)))
    (dolist (n '("Nat.div" "Nat.mod" "Nat.shiftRight"))
      (with-checking-context (env '())
        (let* ((*nat-extension* :off)
               (eqs (natop-fuel-equations (find-natop (nm n))
                                          (fresh-local (nm "x") (mk-const (nm "Nat") '()))
                                          (fresh-local (nm "y") (mk-const (nm "Nat") '())))))
          (check (= (length eqs) (cdr (assoc n '(("Nat.div" . 6) ("Nat.mod" . 10) ("Nat.shiftRight" . 2))
                                             :test #'string=)))
                 "~A: ~D equations" n (length eqs))
          (dolist (e eqs)
            (check (defeq-p (infer-type (first e)) (infer-type (second e))))
            (check (defeq-p (first e) (second e)))))))))

(deftest r-lit-7-forged-div-go-is-not-validated ()
  ;; Nat.div.go with the body of Nat.modCore.go (the same type): Nat.div
  ;; then computes x % y.  It is accepted, not validated, and unfolds.
  (let* ((items (natop-prelude-items))
         (k (item-position items "Nat.modCore.go"))
         (env (natop-prelude-env
               (let ((j (item-position items "Nat.div.go")))
                 (append (subseq items 0 j)
                         (list (make-definition-decl (nm "Nat.div.go") '()
                                                     (decl-type (nth j items))
                                                     (decl-value (nth k items))))
                         (nthcdr (1+ j) items))))))
    (check (not (validated-p env "Nat.div")))
    (check (validated-p env "Nat.mod"))
    ;; Not validated, so the computation is by unfolding: 7 / 2 gives 7 % 2.
    (check (eq :accepted (natop-thm-status env "(Nat.div 7 2)" "1")))
    (check (eq :rejected (natop-thm-status env "(Nat.div 7 2)" "3")))
    ;; shiftRight needs div validated.
    (check (not (validated-p env "Nat.shiftRight")))))

(deftest r-lit-7-forged-mod-parts-are-not-validated ()
  ;; Nat.modCore that returns x; and Nat.mod whose test is off by one
  ;; (y ≤ n instead of y ≤ n + 1, for the argument n + 1).
  (let ((env (natop-prelude-env (forge-items (natop-prelude-items) "Nat.modCore"
                                             "(fun ((x Nat) (y Nat)) x)"))))
    (check (not (validated-p env "Nat.mod")))
    (check (validated-p env "Nat.div"))
    (check (eq :accepted (natop-thm-status env "(Nat.mod 7 2)" "7")))
    (check (eq :rejected (natop-thm-status env "(Nat.mod 7 2)" "1"))))
  (let ((env (natop-prelude-env
              (forge-items (natop-prelude-items) "Nat.mod"
                           "(fun ((x Nat) (y Nat))
                              ((const Nat.rec 1) (fun ((k Nat)) Nat) Nat.zero
                                (fun ((n Nat) (ih Nat))
                                  ((const ite 1) Nat ((const LE.le 0) Nat instLENat y n) (Nat.decLe y n)
                                     (Nat.modCore (Nat.succ n) y) (Nat.succ n)))
                                x))"))))
    (check (not (validated-p env "Nat.mod")))
    (check (eq :accepted (natop-thm-status env "(Nat.mod 3 3)" "3")))
    (check (eq :rejected (natop-thm-status env "(Nat.mod 3 3)" "0")))))

(deftest r-lit-7-forged-decidable-bridge-is-not-validated ()
  ;; Nat.decLe that decides n + 1 ≤ m, and dite that always takes the else
  ;; branch.  Both have the right type; their proofs come from axioms.  The
  ;; operations are accepted, not validated, and unfold.
  (let ((env (natop-prelude-env
              (forge-items (natop-prelude-items) "Nat.decLe"
                           "(fun ((n Nat) (m Nat))
                              (Decidable.intro ((const LE.le 0) Nat instLENat n m)
                                               (Nat.ble (Nat.succ n) m) (fakeReflects (Nat.ble (Nat.succ n) m)
                                                                                      ((const LE.le 0) Nat instLENat n m))))"
                           :before "(axiom fakeReflects () (pi ((b Bool) (p Prop)) (Bool.Reflects b p)))"))))
    (dolist (n '("Nat.div" "Nat.mod" "Nat.shiftRight"))
      (check (not (validated-p env n)) "~A is validated" n))
    ;; 4 / 2: the forged test 3 ≤ 4, then 3 ≤ 2 fails: 1, not 2.
    (check (eq :accepted (natop-thm-status env "(Nat.div 4 2)" "1"))))
  (let ((env (natop-prelude-env
              (forge-items (natop-prelude-items) "dite"
                           "(fun ((a (Sort u)) (c Prop) (h (Decidable c)) (t (-> c a)) (e (-> (Not c) a)))
                              (e (nope c)))"
                           :before "(axiom nope () (pi ((c Prop)) (Not c)))"))))
    (dolist (n '("Nat.div" "Nat.mod" "Nat.shiftRight"))
      (check (not (validated-p env n)) "~A is validated" n))
    (check (eq :accepted (natop-thm-status env "(Nat.div 4 2)" "0")))))

(deftest r-lit-7-forged-shiftright-is-not-validated ()
  (let ((env (natop-prelude-env (forge-items (natop-prelude-items) "Nat.shiftRight"
                                             "(fun ((x Nat) (y Nat)) (Nat.div x (Nat.succ y)))"))))
    (check (validated-p env "Nat.div"))
    (check (not (validated-p env "Nat.shiftRight")))
    (check (eq :accepted (natop-thm-status env "(Nat.shiftRight 12 1)" "6")))
    (check (eq :rejected (natop-thm-status env "(Nat.shiftRight 12 2)" "3")))))

(defparameter *natop-zero-src* "((const OfNat.ofNat 0) Nat 0 (instOfNatNat 0))")

(deftest r-lit-7-ill-typed-lemma-gives-not-validated ()
  ;; NATOP-TERM.  Nat.div_rec_fuel_lemma becomes an axiom whose premise is
  ;; x ≤ y instead of y ≤ x, and Nat.div.go (constant 0) does not use it.
  ;; The term of G-DIV cannot be built: the operation is accepted, not
  ;; validated, and nothing is signalled.  Control: with the lemma as an
  ;; axiom of the right type, div and mod are validated; the equations do not
  ;; depend on the body of the lemma.
  (let* ((items (natop-prelude-items))
         (k (item-position items "Nat.div_rec_fuel_lemma"))
         (lemma (nth k items)))
    (let ((env (natop-prelude-env (append (subseq items 0 k)
                                          (list (make-axiom-decl (decl-name lemma) '() (decl-type lemma)))
                                          (nthcdr (1+ k) items)))))
      (check (validated-p env "Nat.div"))
      (check (validated-p env "Nat.mod")))
    (let* ((env (natop-prelude-env (subseq items 0 k)))
           (vs (check-all
                (append
                 (decls (format nil "(axiom Nat.div_rec_fuel_lemma ()
                     (pi ((x Nat) (y Nat) (fuel Nat)
                          (hy ((const LT.lt 0) Nat instLTNat ~A y))
                          (hle ((const LE.le 0) Nat instLENat x y))
                          (hfuel ((const LT.lt 0) Nat instLTNat x (Nat.succ fuel))))
                       ((const LT.lt 0) Nat instLTNat (Nat.sub x y) fuel)))
                   (def Nat.div.go ()
                     (pi ((y Nat) (hy ((const LT.lt 0) Nat instLTNat ~A y)) (fuel Nat) (x Nat)
                          (hfuel ((const LT.lt 0) Nat instLTNat x fuel)))
                       Nat)
                     (fun ((y Nat) (hy ((const LT.lt 0) Nat instLTNat ~A y)) (fuel Nat) (x Nat)
                           (hfuel ((const LT.lt 0) Nat instLTNat x fuel)))
                       Nat.zero))"
                                *natop-zero-src* *natop-zero-src* *natop-zero-src*))
                 ;; The declarations between the lemma and Nat.div, without
                 ;; those that use the lemma.
                 (remove-if (lambda (i)
                              (intersection (input-names i)
                                            (mapcar #'nm '("Nat.modCore.go._f" "Nat.modCore.go" "Nat.modCore" "Nat.mod"
                                                            "Nat.div.go._f" "Nat.div.go"))))
                            (subseq items (1+ k) (1+ (item-position items "Nat.div")))))
                :env env)))
      (check (every (lambda (v) (eq (verdict-status v) :accepted)) vs)
             "~S" (mapcar #'verdict-status vs))
      (check (not (validated-p env "Nat.div")))
      (with-checking-context (env '())
        (let ((*nat-extension* :off))
          (check (null (natop-fuel-equations (find-natop (nm "Nat.div"))
                                             (fresh-local (nm "x") (mk-const (nm "Nat") '()))
                                             (fresh-local (nm "y") (mk-const (nm "Nat") '()))))))))))

(deftest r-lit-7-fuel-ops-need-validated-dependencies ()
  ;; The declarations before the operation are checked in the mode off, so
  ;; nothing is validated; then the operation alone in the mode validated.
  ;; Without validated ble and sub, div and mod are not validated; without a
  ;; validated div, shiftRight is not.  The control: the same split with the
  ;; dependencies validated.
  (let ((items (natop-prelude-items)))
    (dolist (n '("Nat.div" "Nat.mod" "Nat.shiftRight"))
      (let* ((k (item-position items n))
             (env (natop-prelude-env (subseq items 0 k) :mode :off)))
        (check (eq :accepted (verdict-status (first (check-all (list (nth k items)) :env env)))))
        (check (not (validated-p env n)) "~A validated without its dependencies" n)))
    (let* ((k (item-position items "Nat.div"))
           (env (natop-prelude-env (subseq items 0 k))))
      (check-all (list (nth k items)) :env env)
      (check (validated-p env "Nat.div")))))

;;; Forgeries that only one equation detects.  Each test below fails if that
;;; equation is dropped (scripts/mutants.py natop-fuel-*): the operation is
;;; then validated, and acceleration gives the true result where the forged
;;; definition unfolds to another one.

(defun le-src (a b) (format nil "((const LE.le 0) Nat instLENat ~A ~A)" a b))
(defun lt-src (a b) (format nil "((const LT.lt 0) Nat instLTNat ~A ~A)" a b))

(defparameter *fake-reflects* "(axiom fakeReflects () (pi ((b Bool) (p Prop)) (Bool.Reflects b p)))")

(defun forged-env (name value &optional before)
  (natop-prelude-env (forge-items (natop-prelude-items) name value :before before)))

(defun check-forgery (env not-validated accepted &optional rejected)
  "NOT-VALIDATED: operation names.  ACCEPTED, REJECTED: (lhs rhs) theorems."
  (dolist (n not-validated)
    (check (not (validated-p env n)) "~A is validated" n))
  (dolist (c accepted)
    (check (eq :accepted (natop-thm-status env (first c) (second c))) "~A = ~A" (first c) (second c)))
  (dolist (c rejected)
    (check (eq :rejected (natop-thm-status env (first c) (second c))) "~A = ~A" (first c) (second c))))

(deftest r-lit-7-forgeries-each-equation-detects ()
  ;; B-LE: decLe tests n + 1 ≤ m for n ≥ 2 (n = 1 is right, so B-LT holds).
  (check-forgery
   (forged-env "Nat.decLe"
               (format nil "(fun ((n Nat) (m Nat))
                  ((const Nat.rec 1) (fun ((k Nat)) (Decidable ~A))
                     (Decidable.intro ~A (Nat.ble Nat.zero m) (fakeReflects (Nat.ble Nat.zero m) ~A))
                     (fun ((k Nat) (ih (Decidable ~A)))
                       ((const Nat.rec 1) (fun ((j Nat)) (Decidable ~A))
                          (Decidable.intro ~A (Nat.ble (Nat.succ Nat.zero) m)
                                           (fakeReflects (Nat.ble (Nat.succ Nat.zero) m) ~A))
                          (fun ((j Nat) (ih2 (Decidable ~A)))
                            (Decidable.intro ~A (Nat.ble (Nat.succ (Nat.succ (Nat.succ j))) m)
                                             (fakeReflects (Nat.ble (Nat.succ (Nat.succ (Nat.succ j))) m) ~A)))
                          k))
                     n))"
                       (le-src "k" "m") (le-src "Nat.zero" "m") (le-src "Nat.zero" "m") (le-src "k" "m")
                       (le-src "(Nat.succ j)" "m") (le-src "(Nat.succ Nat.zero)" "m") (le-src "(Nat.succ Nat.zero)" "m")
                       (le-src "(Nat.succ j)" "m") (le-src "(Nat.succ (Nat.succ j))" "m")
                       (le-src "(Nat.succ (Nat.succ j))" "m"))
               *fake-reflects*)
   '("Nat.div" "Nat.mod")
   '(("(Nat.div 6 2)" "2") ("(Nat.mod 6 2)" "2")))
  ;; B-LT: decLt n m decides n + 2 ≤ m.
  (check-forgery
   (forged-env "Nat.decLt"
               (format nil "(fun ((n Nat) (m Nat))
                  (Decidable.intro ~A (Nat.ble (Nat.succ (Nat.succ n)) m)
                                   (fakeReflects (Nat.ble (Nat.succ (Nat.succ n)) m) ~A)))"
                       (lt-src "n" "m") (lt-src "n" "m"))
               *fake-reflects*)
   '("Nat.div" "Nat.mod")
   '(("(Nat.div 3 1)" "0") ("(Nat.mod 3 1)" "3")))
  ;; D-F: dite always takes the then branch (D-T holds by proof irrelevance).
  ;; 4 / 5 then runs out of fuel in Nat.div.go and is stuck: not 0.
  (check-forgery
   (forged-env "dite" "(fun ((a (Sort u)) (c Prop) (h (Decidable c)) (t (-> c a)) (e (-> (Not c) a))) (t (yes c)))"
               "(axiom yes () (pi ((c Prop)) c))")
   '("Nat.div" "Nat.mod") '() '(("(Nat.div 4 5)" "0")))
  ;; I-T: ite always takes the else branch.
  (check-forgery
   (forged-env "ite" "(fun ((a (Sort u)) (c Prop) (h (Decidable c)) (x a) (y a)) y)")
   '("Nat.mod") '(("(Nat.mod 7 2)" "7")))
  ;; I-F: the else branch is an axiom.  (An ite that takes the then branch
  ;; there would not do: modCore (m+1) n is m + 1 when n > m + 1.)
  (check-forgery
   (forged-env "ite" "(fun ((a (Sort u)) (c Prop) (h (Decidable c)) (x a) (y a))
                         ((const dite u) a c h (fun ((hc c)) x) (fun ((hn (Not c))) ((const junk u) a))))"
               "(axiom junk (u) (pi ((a (Sort u))) a))")
   '("Nat.mod") '(("(Nat.mod 3 5)" "((const junk 1) Nat)")))
  ;; W-DIV: x / 0 = 1.
  (check-forgery
   (forged-env "Nat.div"
               (format nil "(fun ((x Nat) (y Nat))
                  ((const dite 1) Nat ~A (Nat.decLt ~A y)
                     (fun ((hy ~A)) (Nat.div.go y hy (Nat.succ x) x (Nat.lt_succ_self x)))
                     (fun ((n (Not ~A))) (Nat.succ Nat.zero))))"
                       (lt-src *natop-zero-src* "y") *natop-zero-src* (lt-src *natop-zero-src* "y")
                       (lt-src *natop-zero-src* "y")))
   '("Nat.div") '(("(Nat.div 5 0)" "1")))
  ;; G-MOD: modCore.go returns x.
  (check-forgery
   (forged-env "Nat.modCore.go"
               (format nil "(fun ((y Nat) (hy ~A) (f Nat) (x Nat) (h ~A)) x)"
                       (lt-src *natop-zero-src* "y") (lt-src "x" "f")))
   '("Nat.mod") '(("(Nat.mod 7 2)" "7")))
  ;; M-0: mod 0 y = 1.
  (check-forgery
   (forged-env "Nat.mod"
               (format nil "(fun ((x Nat) (y Nat))
                  ((const Nat.rec 1) (fun ((k Nat)) Nat) (Nat.succ Nat.zero)
                    (fun ((n Nat) (ih Nat))
                      ((const ite 1) Nat ~A (Nat.decLe y (Nat.succ n)) (Nat.modCore (Nat.succ n) y) (Nat.succ n)))
                    x))"
                       (le-src "y" "(Nat.succ n)")))
   '("Nat.mod") '(("(Nat.mod 0 5)" "1")))
  ;; S-0 and S-1, one at a time.
  (check-forgery
   (forged-env "Nat.shiftRight"
               "(fun ((x Nat) (y Nat)) ((const Nat.rec 1) (fun ((k Nat)) Nat) Nat.zero (fun ((k Nat) (ih Nat)) (Nat.div ih 2)) y))")
   '("Nat.shiftRight") '(("(Nat.shiftRight 12 0)" "0")))
  (check-forgery
   (forged-env "Nat.shiftRight"
               "(fun ((x Nat) (y Nat)) ((const Nat.rec 1) (fun ((k Nat)) Nat) x (fun ((k Nat) (ih Nat)) (Nat.div ih 3)) y))")
   '("Nat.shiftRight") '(("(Nat.shiftRight 12 1)" "4"))))

(deftest r-lit-7-fuel-ops-need-ble-and-sub ()
  ;; One dependency not validated (checked in the mode off), the other one
  ;; validated: div and mod are not validated.
  (let ((items (natop-prelude-items)))
    (dolist (dep '("Nat.ble" "Nat.sub"))
      (let* ((k (item-position items dep))
             (env (natop-prelude-env (subseq items 0 k))))
        (natop-prelude-env-into env (list (nth k items)) :off)
        (natop-prelude-env-into env (nthcdr (1+ k) items) :validated)
        (check (not (validated-p env dep)))
        (check (validated-p env (if (string= dep "Nat.ble") "Nat.sub" "Nat.ble")))
        (dolist (n '("Nat.div" "Nat.mod"))
          (check (not (validated-p env n)) "~A validated without ~A" n dep))))))

(defun natop-prelude-env-into (env items mode)
  (dolist (v (check-all items :env env :nat-extension mode) env)
    (check (eq (verdict-status v) :accepted) "setup: ~A ~A: ~A"
           (and (verdict-name v) (name-to-string (verdict-name v)))
           (verdict-status v) (verdict-message v))))

(deftest literal-natop-checked-term-premises ()
  ;; NATOP-TERM: each premise of the checked-term builder.
  (let ((env (natop-prelude)))
    (with-checking-context (env '())
      (let* ((*nat-extension* :off)
             (zero (lean4lisp.kernel::%t-const "Nat.zero"))
             (true (lean4lisp.kernel::%t-const "Bool.true"))
             (succ (lean4lisp.kernel::%t-const "Nat.succ"))
             (p (lean4lisp.kernel::%t-local "p" (mk-sort (level-zero))))
             (q (lean4lisp.kernel::%t-local "q" (mk-sort (level-zero)))))
        ;; T-CONST: the number of levels.
        (check (null (lean4lisp.kernel::%t-const "Nat.succ" (list (level-zero)))))
        (check (lean4lisp.kernel::%t-const "dite" (list (level-of-nat 1))))
        (check (null (lean4lisp.kernel::%t-const "dite")))
        (check (null (lean4lisp.kernel::%t-const "No.such.constant")))
        ;; T-APP: the domain, and a function type.
        (check (lean4lisp.kernel::%t-app succ zero))
        (check (null (lean4lisp.kernel::%t-app succ true)))
        (check (null (lean4lisp.kernel::%t-app zero zero)))
        (check (null (lean4lisp.kernel::%t-app succ nil)))
        ;; An equation needs convertible types.
        (check (lean4lisp.kernel::%t-equation zero zero))
        (check (null (lean4lisp.kernel::%t-equation zero true)))
        ;; T-PROJ: field 0 of Decidable is Bool; not of Nat (not a
        ;; structure), not of And (a proposition).
        (let ((d (lean4lisp.kernel::%t-proj0
                  (lean4lisp.kernel::%t-app (lean4lisp.kernel::%t-const "Nat.decLe") zero zero))))
          (check (and d (expr-equal (cdr d) (mk-const (nm "Bool") '())))))
        (check (null (lean4lisp.kernel::%t-proj0 zero)))
        (check (null (lean4lisp.kernel::%t-proj0
                      (lean4lisp.kernel::%t-local
                       "a" (car (lean4lisp.kernel::%t-app (lean4lisp.kernel::%t-const "And") p q))))))
        ;; The constructor of Decidable is found from the type.
        (check (eq (const-name (car (lean4lisp.kernel::%t-decidable-ctor))) (nm "Decidable.intro"))))))
  ;; Decidable with another type: no proposition and no constructor.
  (let ((env (lit-env *lit-nat-bool-eq*
                      "(inductive () 1 ((Decidable (-> Type Type) ((Decidable.mk (pi ((a Type)) (Decidable a)))))))")))
    (with-checking-context (env '())
      (let ((d (lean4lisp.kernel::%t-local "d" (ex "(Decidable Nat)"))))
        (check (null (lean4lisp.kernel::%t-decidable-prop d)))
        (check (null (lean4lisp.kernel::%t-decidable-ctor)))))))
