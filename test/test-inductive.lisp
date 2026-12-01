;;;; test-inductive.lisp -- inductive declarations (SPECIFICATION.md §7.7).
;;;;
;;;; Surface declarations use the syntax of src/shell/surface.lisp.  The
;;;; expected recursor types are Lean's printed forms (Lean v4.36.0), written in
;;;; the surface syntax.  test/data/export/inductive/lean-core.ndjson holds
;;;; Lean's own recursors for the same types; the test
;;;; inductive-export-matches-lean-syntactically compares with them.

(in-package #:lean4lisp.test)

;;; A small prelude of inductive types, in surface syntax.
(defparameter *ind-nat*
  "(inductive () 0 ((Nat Type ((Nat.zero Nat) (Nat.succ (-> Nat Nat))))))")
(defparameter *ind-list*
  "(inductive (u) 1 ((List (-> (Sort (succ u)) (Sort (succ u)))
     ((List.nil (pi ((a (Sort (succ u)))) ((const List u) a)))
      (List.cons (pi ((a (Sort (succ u))) (x a) (xs ((const List u) a))) ((const List u) a)))))))")
(defparameter *ind-eq*
  "(inductive (u) 2 ((Eq (pi ((a (Sort u)) (x a)) (-> a Prop))
     ((Eq.refl (pi ((a (Sort u)) (x a)) ((const Eq u) a x x)))))))")
(defparameter *ind-acc*
  "(inductive (u) 2 ((Acc (pi ((a (Sort u)) (r (-> a a Prop))) (-> a Prop))
     ((Acc.intro (pi ((a (Sort u)) (r (-> a a Prop)) (x a)
                      (h (pi ((y a)) (-> (r y x) ((const Acc u) a r y)))))
                  ((const Acc u) a r x)))))))")
(defparameter *ind-misc*
  "(inductive () 0 ((False Prop ())))
   (inductive () 0 ((True Prop ((True.intro True)))))
   (inductive (u) 0 ((PUnit (Sort u) ((PUnit.unit (const PUnit u))))))
   (inductive () 2 ((And (-> Prop Prop Prop)
     ((And.intro (pi ((a Prop) (b Prop) (left a) (right b)) (And a b)))))))
   (inductive () 2 ((Or (-> Prop Prop Prop)
     ((Or.inl (pi ((a Prop) (b Prop) (h a)) (Or a b)))
      (Or.inr (pi ((a Prop) (b Prop) (h b)) (Or a b)))))))
   (inductive (u) 2 ((Exists (pi ((a (Sort u)) (p (-> a Prop))) Prop)
     ((Exists.intro (pi ((a (Sort u)) (p (-> a Prop)) (w a) (h (p w))) ((const Exists u) a p)))))))")
(defparameter *ind-vec*
  "(inductive (u) 1 ((Vec (-> (Sort (succ u)) Nat (Sort (succ u)))
     ((Vec.nil (pi ((a (Sort (succ u)))) ((const Vec u) a Nat.zero)))
      (Vec.cons (pi ((a (Sort (succ u))) (n Nat) (x a) (xs ((const Vec u) a n)))
                  ((const Vec u) a (Nat.succ n))))))))")
(defparameter *ind-even-odd*
  "(inductive () 0 ((Even (-> Nat Prop)
                     ((Even.zero (Even Nat.zero))
                      (Even.succ (pi ((n Nat)) (-> (Odd n) (Even (Nat.succ n)))))))
                    (Odd (-> Nat Prop)
                     ((Odd.succ (pi ((n Nat)) (-> (Even n) (Odd (Nat.succ n)))))))))")

(defun ind-env (&rest sources)
  "A fresh environment with the declarations of SOURCES.  Every one must be
accepted."
  (let ((env (make-empty-environment)))
    (dolist (src sources env)
      (dolist (v (check-all (decls src) :env env))
        (check (eq (verdict-status v) :accepted) "setup: ~A ~A: ~A"
               (and (verdict-name v) (name-to-string (verdict-name v)))
               (verdict-status v) (verdict-message v))))))

(defun ind-verdict (env src)
  "The verdict of the last declaration of SRC, checked in ENV."
  (car (last (check-all (decls src) :env env))))

(defmacro ind-rejects (env src rule)
  "SRC is rejected by the rule whose name RULE (a string) is in the message."
  `(let ((v (ind-verdict ,env ,src)))
     (check (and (eq (verdict-status v) :rejected) (search ,rule (verdict-message v)))
            "expected REJECTED by ~A for ~A~%    got ~A ~A: ~A" ,rule ,src
            (verdict-status v) (verdict-category v) (verdict-message v))))

(defun rec-info (env name) (env-lookup env (nm name)))

(defun rec-type-is (env name expected-src)
  (let ((info (rec-info env name)))
    (check (and info (expr-equal (constant-type info) (ex expected-src)))
           "~A: generated type~%  ~A~%expected~%  ~A" name
           (and info (expr-to-string (constant-type info))) (expr-to-string (ex expected-src)))))

(defun rec-levels (env name)
  (mapcar #'name-to-string (constant-level-params (rec-info env name))))

;;; ------------------------------------------------------------------
;;; Accepted declarations (design §11)

(deftest inductive-accepts ()
  (let ((env (ind-env *ind-nat* *ind-list* *ind-eq* *ind-acc* *ind-misc* *ind-vec* *ind-even-odd*)))
    (dolist (n '("Nat" "List" "Eq" "Acc" "False" "True" "PUnit" "And" "Or" "Exists" "Vec" "Even" "Odd"))
      (check (eq (constant-kind (env-lookup env (nm n))) :inductive) "~A is an inductive" n)
      (check (eq (constant-kind (rec-info env (format nil "~A.rec" n))) :recursor) "~A.rec" n))
    (check (eq (constant-kind (env-lookup env (nm "Nat.succ"))) :constructor))
    ;; Derived data.
    (let ((nat (constant-extra (env-lookup env (nm "Nat"))))
          (vec (constant-extra (env-lookup env (nm "Vec"))))
          (acc (constant-extra (env-lookup env (nm "Acc"))))
          (succ (constant-extra (env-lookup env (nm "Nat.succ")))))
      (check (inductive-val-is-rec nat))
      (check (not (inductive-val-is-reflexive nat)))
      (check (inductive-val-is-reflexive acc))
      (check (= (inductive-val-num-indices vec) 1))
      (check (= (inductive-val-num-params vec) 1))
      (check (= (constructor-val-cidx succ) 1))
      (check (= (constructor-val-num-fields succ) 1)))
    (let ((ev (constant-extra (rec-info env "Even.rec"))))
      (check (= (recursor-val-num-motives ev) 2))
      (check (= (recursor-val-num-minors ev) 3))
      ;; Each recursor has the rules of its own type only.
      (check (equal (mapcar (lambda (r) (name-to-string (recursor-rule-ctor r))) (recursor-val-rules ev))
                    '("Even.zero" "Even.succ"))))))

;;; ------------------------------------------------------------------
;;; Generated recursors: Lean's printed forms

(deftest inductive-generated-recursors ()
  (let ((env (ind-env *ind-nat* *ind-eq* *ind-acc* *ind-misc* *ind-vec*)))
    (rec-type-is env "Nat.rec"
                 "(pi ((motive (-> Nat (Sort u))) (zero (motive Nat.zero))
                       (succ (pi ((n Nat)) (-> (motive n) (motive (Nat.succ n))))) (t Nat))
                    (motive t))")
    (rec-type-is env "Eq.rec"
                 "(pi ((a (Sort u)) (x a) (motive (pi ((y a)) (-> ((const Eq u) a x y) (Sort u_1))))
                       (refl (motive x ((const Eq.refl u) a x))) (y a) (t ((const Eq u) a x y)))
                    (motive y t))")
    (rec-type-is env "Or.rec"
                 "(pi ((a Prop) (b Prop) (motive (-> (Or a b) Prop))
                       (inl (pi ((h a)) (motive (Or.inl a b h))))
                       (inr (pi ((h b)) (motive (Or.inr a b h)))) (t (Or a b)))
                    (motive t))")
    (rec-type-is env "Acc.rec"
                 "(pi ((a (Sort u)) (r (-> a a Prop))
                       (motive (pi ((x a)) (-> ((const Acc u) a r x) (Sort u_1))))
                       (intro (pi ((x a) (h (pi ((y a)) (-> (r y x) ((const Acc u) a r y)))))
                                (-> (pi ((y a) (hy (r y x))) (motive y (h y hy)))
                                    (motive x ((const Acc.intro u) a r x h)))))
                       (x a) (t ((const Acc u) a r x)))
                    (motive x t))")
    (rec-type-is env "Vec.rec"
                 "(pi ((a (Sort (succ u))) (motive (pi ((n Nat)) (-> ((const Vec u) a n) (Sort u_1))))
                       (nil (motive Nat.zero ((const Vec.nil u) a)))
                       (cons (pi ((n Nat) (x a) (xs ((const Vec u) a n)))
                               (-> (motive n xs) (motive (Nat.succ n) ((const Vec.cons u) a n x xs)))))
                       (n Nat) (t ((const Vec u) a n)))
                    (motive n t))")
    ;; Rules: Nat.rec on succ applies the minor to the field and the IH.
    (let ((rules (recursor-val-rules (constant-extra (rec-info env "Nat.rec")))))
      (check (= (length rules) 2))
      (check (= (recursor-rule-nfields (second rules)) 1))
      (check (expr-equal (recursor-rule-rhs (second rules))
                         (ex "(fun ((motive (-> Nat (Sort u))) (zero (motive Nat.zero))
                                    (succ (pi ((n Nat)) (-> (motive n) (motive (Nat.succ n)))))
                                    (n Nat))
                                (succ n ((const Nat.rec u) motive zero succ n)))"))))
    ;; Acc.rec: the IH of the reflexive field is a function.
    (let ((rule (first (recursor-val-rules (constant-extra (rec-info env "Acc.rec"))))))
      (check (expr-equal (recursor-rule-rhs rule)
                         (ex "(fun ((a (Sort u)) (r (-> a a Prop))
                                    (motive (pi ((x a)) (-> ((const Acc u) a r x) (Sort u_1))))
                                    (intro (pi ((x a) (h (pi ((y a)) (-> (r y x) ((const Acc u) a r y)))))
                                             (-> (pi ((y a) (hy (r y x))) (motive y (h y hy)))
                                                 (motive x ((const Acc.intro u) a r x h)))))
                                    (x a) (h (pi ((y a)) (-> (r y x) ((const Acc u) a r y)))))
                                (intro x h (fun ((y a) (hy (r y x)))
                                             ((const Acc.rec u_1 u) a r motive intro y (h y hy)))))"))))))

;;; ------------------------------------------------------------------
;;; I-ELIM and I-K

(deftest inductive-large-elimination ()
  (let ((env (ind-env *ind-nat* *ind-eq* *ind-misc*
                      ;; One ctor whose data field is an index argument (076).
                      "(inductive () 0 ((IsNat (-> Nat Prop) ((IsNat.mk (pi ((n Nat)) (IsNat n)))))))"
                      ;; Two ctors in Prop: Prop only.
                      "(inductive () 0 ((Two Prop ((Two.a Two) (Two.b Two)))))")))
    ;; Prop only: the recursor has no extra universe parameter.
    (check (equal (rec-levels env "Or.rec") '()))
    (check (equal (rec-levels env "Exists.rec") '("u")))
    (check (equal (rec-levels env "Two.rec") '()))
    ;; Large elimination.
    (check (equal (rec-levels env "Eq.rec") '("u_1" "u")))
    (check (equal (rec-levels env "And.rec") '("u")))
    (check (equal (rec-levels env "True.rec") '("u")))
    (check (equal (rec-levels env "False.rec") '("u")))
    (check (equal (rec-levels env "IsNat.rec") '("u")))
    (check (equal (rec-levels env "Nat.rec") '("u")))
    (check (equal (rec-levels env "PUnit.rec") '("u_1" "u")))))

(deftest inductive-k-flag ()
  (let ((env (ind-env *ind-nat* *ind-eq* *ind-misc*)))
    (flet ((k (n) (recursor-val-k (constant-extra (rec-info env n)))))
      (check (k "Eq.rec"))
      (check (k "True.rec"))
      (check (not (k "And.rec")))      ; fields
      (check (not (k "False.rec")))    ; no constructor
      (check (not (k "Nat.rec")))      ; not Prop
      (check (not (k "PUnit.rec"))))))  ; Sort u, not Prop

;;; ------------------------------------------------------------------
;;; Rejected declarations (design §11)

(deftest inductive-rejects ()
  (let ((env (ind-env *ind-nat*
                      "(def idT (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))")))
    ;; Non-positive occurrence: (I -> Nat) -> I.
    (ind-rejects env "(inductive () 0 ((Bad Type ((Bad.mk (-> (-> Bad Nat) Bad))))))" "IND-POS")
    ;; Behind a further arrow on the left (117).
    (ind-rejects env "(inductive () 0 ((Bad Type ((Bad.mk (-> (-> Nat (-> Bad Nat)) Bad))))))" "IND-POS")
    ;; A field in a universe that is too large.
    (ind-rejects env "(inductive () 0 ((Big Type ((Big.mk (-> Type Big))))))" "IND-UNIV")
    ;; A non-uniform parameter in a recursive occurrence.
    (ind-rejects env "(inductive () 1 ((L (-> Type Type) ((L.mk (pi ((a Type)) (-> (L Nat) (L a))))))))"
                 "IND-POS")
    ;; Swapped parameters in the result (051).
    (ind-rejects env "(inductive () 2 ((S2 (-> Type Type Type) ((S2.mk (pi ((a Type) (b Type)) (S2 b a)))))))"
                 "IND-RESULT")
    ;; The result is not the inductive type.
    (ind-rejects env "(inductive () 0 ((W1 Type ((W1.mk Nat)))))" "IND-RESULT")
    ;; The constructor type is not a manifest telescope (056).
    (ind-rejects env "(inductive () 0 ((W2 Type ((W2.mk ((const idT 2) Type W2))))))" "IND-RESULT")
    ;; The index mentions the type.
    (ind-rejects env "(inductive () 0 ((I1 (-> Type Type) ((I1.mk (I1 (I1 Nat)))))))" "IND-RESULT")
    ;; Duplicate names.
    (ind-rejects env "(inductive () 0 ((D Type ((D.mk D) (D.mk D)))))" "IND-FRESH")
    (ind-rejects env "(inductive () 0 ((D Type ((D.rec D)))))" "IND-FRESH")
    (ind-rejects env "(inductive () 0 ((Nat Type ())))" "IND-FRESH")
    (ind-rejects env "(inductive () 0 ((D Type ((Nat.zero D)))))" "IND-FRESH")
    (ind-rejects env "(inductive (u u) 0 ((D Type ())))" "DECL-UPARAMS")
    ;; Too few parameters (049), and a type that is not a telescope ending in a sort.
    (ind-rejects env "(inductive () 1 ((Z Type ())))" "IND-TYPE")
    (ind-rejects env "(inductive () 0 ((Z Nat ())))" "IND-TYPE")
    ;; Mutual blocks: the result levels and the parameters must agree.
    (ind-rejects env "(inductive () 0 ((M1 Type ()) (M2 Prop ())))" "IND-MUTUAL")
    (ind-rejects env "(inductive () 1 ((M1 (-> Type Type) ()) (M2 (-> Nat Type) ())))" "IND-MUTUAL")
    ;; Universe levels of a recursive occurrence must be the parameters (052).
    (ind-rejects env "(inductive (u) 0 ((U1 (Sort (succ u)) ((U1.mk (-> (const U1 0) (const U1 u)))))))"
                 "IND-POS")
    ;; A constructor parameter must match the parameter of the type (050).
    (ind-rejects env "(inductive () 1 ((P1 (-> Type Type) ((P1.mk (pi ((a (Sort 2))) (P1 Nat)))))))"
                 "IND-CTOR")))

(deftest inductive-block-wide-recursion-flags ()
  ;; isRec and isReflexive are block-wide, as in Lean v4.36.0 (fixture
  ;; lean-m3.ndjson, blocks MA/MB and MC/MD): MB has no recursive field and
  ;; MD has no reflexive field, but the flags hold for the whole block.
  (let ((env (ind-env *ind-nat* "(inductive () 0 ((MA Type ((MA.leaf (-> Nat MA)) (MA.node (-> MB MA))))
                                         (MB Type ((MB.base (-> Nat MB))))))"
                      "(inductive () 0 ((MC Type ((MC.mk (-> (-> Nat MC) MC))))
                                         (MD Type ((MD.mk (-> Nat MD))))))")))
    (flet ((iv (n) (constant-extra (env-lookup env (nm n)))))
      (check (inductive-val-is-rec (iv "MB")))
      (check (not (inductive-val-is-reflexive (iv "MB"))))
      (check (inductive-val-is-rec (iv "MD")))
      (check (inductive-val-is-reflexive (iv "MD"))))))

(deftest inductive-mutual-and-imax-levels ()
  ;; I-MUTUAL compares levels by equivalence: Sort (imax 1 0) is Prop
  ;; (arena bugs/proj-of-imax-prop declares such a block).
  (let ((env (ind-env "(inductive () 0 ((Q1 Prop ((Q1.mk Q1))) (Q2 (Sort (imax 1 0)) ((Q2.mk Q2)))))")))
    (check (equal (rec-levels env "Q2.rec") '()) "a mutual Prop block eliminates into Prop")))

(deftest inductive-staging-leaves-env-unchanged ()
  ;; ENV-1: a rejected block adds nothing, although its types were staged.
  (let ((env (ind-env *ind-nat*)))
    (ind-rejects env "(inductive () 0 ((Bad Type ((Bad.mk (-> (-> Bad Nat) Bad))))))" "IND-POS")
    (check (null (env-lookup env (nm "Bad"))))
    (check (null (env-lookup env (nm "Bad.mk"))))
    (check (null (env-lookup env (nm "Bad.rec"))))))

;;; ------------------------------------------------------------------
;;; I-EXPORT (SOUNDNESS.md R-IND-1)

(defun inductive-items (file)
  (remove-if-not #'inductive-decl-p (read-export-file file)))

(deftest inductive-export-matches-lean-syntactically ()
  ;; The recursors that the kernel generates are syntactically equal to
  ;; Lean's (up to binder names): no claim needs the conversion fallback.
  (dolist (file '("inductive/lean-core.ndjson" "inductive/lean-m3.ndjson" "inductive/lean-nested.ndjson"))
    (let ((env (make-empty-environment)) (count 0))
      (dolist (item (read-export-file file))
        (let ((v (check-one env item)))
          (when (inductive-decl-p item)
            (check (eq (verdict-status v) :accepted) "~A: ~A" (verdict-name v) (verdict-message v))
            (dolist (rc (remove-if (lambda (rc)
                                     ;; Known divergence: Lean removes outParam
                                     ;; annotations (SPECIFICATION.md §7.7).
                                     (member (nm "outParam")
                                             (expr-constants
                                              (constant-type
                                               (env-lookup env (lean4lisp.kernel::rec-claim-name rc))))))
                                   (lean4lisp.kernel::inductive-claims-recs (inductive-decl-claims item))))
              (let ((info (env-lookup env (lean4lisp.kernel::rec-claim-name rc))))
                (incf count)
                (check (expr-equal (lean4lisp.kernel::rec-claim-type rc) (constant-type info))
                       "~A: type differs syntactically" (name-to-string (constant-name info)))
                (loop for (ctor nil rhs) in (lean4lisp.kernel::rec-claim-rules rc)
                      for rule in (recursor-val-rules (constant-extra info))
                      do (check (expr-equal rhs (recursor-rule-rhs rule))
                                "~A: rule ~A differs syntactically"
                                (name-to-string (constant-name info)) (name-to-string ctor))))))))
      (check (> count 10) "~A: only ~D recursors" file count))))

(deftest inductive-export-arena-forgeries ()
  ;; Arena bad tests: the inductive declaration itself is rejected, by the
  ;; rule in the third column.
  (dolist (row '(("arena/nat-rec-rules.ndjson" "False" "IND-EXPORT")
                 ("arena/rec-k-lie.ndjson" "MyBool" "IND-EXPORT")
                 ("arena/nat-rec-k-lie.ndjson" "Nat" "IND-EXPORT")
                 ("arena/inductive-forged-all.ndjson" "Fake" "IND-RESULT")
                 ("arena/inductive-split-all.ndjson" "A" "IND-POS")
                 ("arena/orphan-rec.ndjson" "False" "IND-EXPORT")
                 ("arena/extra-rec.ndjson" "False" "IND-EXPORT")
                 ("arena/orphan-ctor.ndjson" "False" "IND-EXPORT")
                 ("arena/unit-rec-rule.ndjson" "PUnit" "IND-EXPORT")
                 ("arena/rec-rule-proof-irrel.ndjson" "J" "type mismatch")
                 ("arena/rec-type-proof-irrel.ndjson" "Q" "")
                 ("arena/large-elim-param.ndjson" "MyBool" "IND-EXPORT")
                 ("arena/073_BogusRecursor.ndjson" "BogusRecursor" "IND-EXPORT")
                 ("arena/136_misnamed_rec_user.ndjson" "misnamed_rec" "IND-EXPORT")
                 ("arena/054_indNeg.ndjson" "indNeg" "IND-POS")
                 ("arena/061_typeWithTooHighTypeField.mk.ndjson" "typeWithTooHighTypeField" "IND-UNIV")
                 ("arena/056_reduceCtorType.mk.ndjson" "reduceCtorType" "IND-RESULT")
                 ("arena/052_inductWrongCtorResLevel.ndjson" "inductWrongCtorResLevel" "IND-RESULT")
                 ("arena/138_dup_ctor_rec.ndjson" "dup_ctor_rec" "IND-FRESH")
                 ("arena/rec-rule-wrong-arg.ndjson" "W" "IND-EXPORT")
                 ("arena/ctor-num-fields.ndjson" "_private.Test.0.S" "IND-EXPORT")
                 ("arena/large-elim-prop-bool.ndjson" "NewBool" "IND-EXPORT")
                 ;; Nested inductives (I-NESTED, nested.lisp).
                 ("arena/nested-name-capture.ndjson" "Shadow" "unknown constant")
                 ("arena/nested-rec-hijack.ndjson" "Tree" "IND-FRESH")
                 ("arena/nested-rec-rule-nfields.ndjson" "T" "IND-EXPORT")
                 ("arena/nested-unused-param.ndjson" "E" "INFER-PROJ")
                 ("arena/rec-rule-proof-irrel-nested.ndjson" "N" "type mismatch")
                 ;; Projections (SPECIFICATION.md §4.9).
                 ("arena/proj-of-imax-prop.ndjson" "imaxProjBool" "not a proof")
                 ("arena/proj-of-param-prop.ndjson" "obs" "not a proof")
                 ("arena/proj-non-structure.ndjson" "bad" "not a structure-like")))
    (destructuring-bind (file name rule) row
      (let ((v (find name (file-verdicts file)
                     :key (lambda (v) (and (verdict-name v) (name-to-string (verdict-name v))))
                     :test #'equal)))
        (check (and v (eq (verdict-status v) :rejected) (search rule (verdict-message v)))
               "~A: expected ~A REJECTED by ~A, got ~A ~A" file name rule
               (and v (verdict-status v)) (and v (verdict-message v)))))))

;;; Forged claims, built from Lean's own Nat record.

(defun nat-item ()
  (find "Nat" (inductive-items "inductive/lean-core.ndjson")
        :key (lambda (d) (name-to-string (input-name d))) :test #'equal))

(defun with-forged-rec (item fn)
  "A copy of the inductive ITEM whose first rec claim is replaced by the
result of FN, called with the plist of the claim's fields."
  (let* ((cl (inductive-decl-claims item))
         (rc (first (lean4lisp.kernel::inductive-claims-recs cl)))
         (plist (list :name (lean4lisp.kernel::rec-claim-name rc)
                      :level-params (lean4lisp.kernel::rec-claim-level-params rc)
                      :type (lean4lisp.kernel::rec-claim-type rc)
                      :all (lean4lisp.kernel::rec-claim-all rc)
                      :num-params (lean4lisp.kernel::rec-claim-num-params rc)
                      :num-indices (lean4lisp.kernel::rec-claim-num-indices rc)
                      :num-motives (lean4lisp.kernel::rec-claim-num-motives rc)
                      :num-minors (lean4lisp.kernel::rec-claim-num-minors rc)
                      :rules (lean4lisp.kernel::rec-claim-rules rc)
                      :k (lean4lisp.kernel::rec-claim-k rc))))
    (lean4lisp.kernel::%make-inductive-decl
     (inductive-decl-level-params item) (inductive-decl-num-params item)
     (inductive-decl-types item)
     (make-inductive-claims :types (lean4lisp.kernel::inductive-claims-types cl)
                            :ctors (lean4lisp.kernel::inductive-claims-ctors cl)
                            :recs (cons (apply #'make-rec-claim (funcall fn plist))
                                        (rest (lean4lisp.kernel::inductive-claims-recs cl))))
     nil)))

(defun forged-verdict (fn)
  (check-one (make-empty-environment) (with-forged-rec (nat-item) fn)))

(deftest r-ind-1-forged-recursor-claims ()
  ;; SOUNDNESS.md R-IND-1: every claimed datum of a recursor is checked.
  (check (eq (verdict-status (forged-verdict #'identity)) :accepted) "the unforged record")
  (flet ((rejected (fn what)
           (let ((v (forged-verdict fn)))
             (check (and (eq (verdict-status v) :rejected) (search "IND-EXPORT" (verdict-message v)))
                    "~A: got ~A ~A" what (verdict-status v) (verdict-message v))))
         (rule-rhs (plist n) (third (nth n (getf plist :rules))))
         (set-rule (plist n new)
           (let ((rules (copy-list (getf plist :rules))))
             (setf (nth n rules) new)
             (list* :rules rules plist))))
    (rejected (lambda (p) (list* :k t p)) "k")
    (rejected (lambda (p) (list* :num-minors 3 p)) "numMinors")
    (rejected (lambda (p) (list* :num-motives 2 p)) "numMotives")
    (rejected (lambda (p) (list* :num-indices 1 p)) "numIndices")
    (rejected (lambda (p) (list* :num-params 1 p)) "numParams")
    (rejected (lambda (p) (list* :all '() p)) "all")
    (rejected (lambda (p) (list* :level-params (list (nm "u") (nm "v")) p)) "levelParams")
    (rejected (lambda (p) (list* :level-params '() p)) "levelParams")
    (rejected (lambda (p) (list* :rules (reverse (getf p :rules)) p)) "rule order")
    (rejected (lambda (p) (list* :rules (list (first (getf p :rules))) p)) "rule count")
    (rejected (lambda (p) (set-rule p 1 (list (nm "Nat.succ") 0 (rule-rhs p 1)))) "nfields")
    ;; The succ rule with the zero rule's rhs (nat-rec-rules): well typed? No:
    ;; the zero rhs has one binder fewer, so its type is not the rule type.
    (rejected (lambda (p) (set-rule p 1 (list (nm "Nat.succ") 1 (rule-rhs p 0)))) "succ rhs := zero rhs")
    ;; The recursor type of another recursor.
    (rejected (lambda (p) (list* :type (rule-rhs p 0) p)) "type")))

(deftest r-ind-1-claim-is-type-checked-before-conversion ()
  ;; I-EXPORT: a claimed rhs that is convertible to the generated one but is
  ;; ill typed is rejected.  Here the claim is (fun x => rhs) junk, where junk
  ;; is ill typed (Nat.succ applied to a sort); beta discards junk, so
  ;; conversion alone would succeed.
  (let ((v (forged-verdict
            (lambda (p)
              (let* ((rules (copy-list (getf p :rules)))
                     (rhs (third (first rules)))
                     (junk (mk-app (mk-const (nm "Nat.succ") '()) (mk-sort (level-zero)))))
                (setf (first rules)
                      (list (nm "Nat.zero") 0 (mk-app (mk-lam (nm "x") (mk-sort (level-zero)) (lift rhs 1))
                                                      junk)))
                (list* :rules rules p))))))
    (check (eq (verdict-status v) :rejected) "~A ~A" (verdict-status v) (verdict-message v)))
  ;; The same construction with a well-typed discarded argument is accepted:
  ;; a convertible, well-typed claim is allowed.
  (let ((v (forged-verdict
            (lambda (p)
              (let* ((rules (copy-list (getf p :rules)))
                     (rhs (third (first rules))))
                (setf (first rules)
                      (list (nm "Nat.zero") 0 (mk-app (mk-lam (nm "x") (mk-sort (mk-succ (level-zero)))
                                                              (lift rhs 1))
                                                      (mk-sort (level-zero)))))
                (list* :rules rules p))))))
    (check (eq (verdict-status v) :accepted) "~A ~A" (verdict-status v) (verdict-message v))))

(deftest r-ind-1-forged-type-and-ctor-claims ()
  (let ((item (nat-item)))
    (flet ((forge-type (fn what)
             (let* ((cl (inductive-decl-claims item))
                    (tc (first (lean4lisp.kernel::inductive-claims-types cl)))
                    (plist (list :name (lean4lisp.kernel::type-claim-name tc)
                                 :level-params (lean4lisp.kernel::type-claim-level-params tc)
                                 :type (lean4lisp.kernel::type-claim-type tc)
                                 :num-params (lean4lisp.kernel::type-claim-num-params tc)
                                 :num-indices (lean4lisp.kernel::type-claim-num-indices tc)
                                 :all (lean4lisp.kernel::type-claim-all tc)
                                 :ctors (lean4lisp.kernel::type-claim-ctors tc)
                                 :num-nested (lean4lisp.kernel::type-claim-num-nested tc)
                                 :is-rec (lean4lisp.kernel::type-claim-is-rec tc)
                                 :is-reflexive (lean4lisp.kernel::type-claim-is-reflexive tc)))
                    (forged (lean4lisp.kernel::%make-inductive-decl
                             (inductive-decl-level-params item) (inductive-decl-num-params item)
                             (inductive-decl-types item)
                             (make-inductive-claims
                              :types (list (apply #'make-type-claim (funcall fn plist)))
                              :ctors (lean4lisp.kernel::inductive-claims-ctors cl)
                              :recs (lean4lisp.kernel::inductive-claims-recs cl))
                             nil))
                    (v (check-one (make-empty-environment) forged)))
               (check (and (eq (verdict-status v) :rejected) (search "IND-EXPORT" (verdict-message v)))
                      "~A: got ~A ~A" what (verdict-status v) (verdict-message v))))
           (forge-ctor (fn what)
             (let* ((cl (inductive-decl-claims item))
                    (ccs (lean4lisp.kernel::inductive-claims-ctors cl))
                    (cc (second ccs))
                    (plist (list :name (lean4lisp.kernel::ctor-claim-name cc)
                                 :level-params (lean4lisp.kernel::ctor-claim-level-params cc)
                                 :type (lean4lisp.kernel::ctor-claim-type cc)
                                 :induct (lean4lisp.kernel::ctor-claim-induct cc)
                                 :cidx (lean4lisp.kernel::ctor-claim-cidx cc)
                                 :num-params (lean4lisp.kernel::ctor-claim-num-params cc)
                                 :num-fields (lean4lisp.kernel::ctor-claim-num-fields cc)))
                    (forged (lean4lisp.kernel::%make-inductive-decl
                             (inductive-decl-level-params item) (inductive-decl-num-params item)
                             (inductive-decl-types item)
                             (make-inductive-claims
                              :types (lean4lisp.kernel::inductive-claims-types cl)
                              :ctors (list (first ccs) (apply #'make-ctor-claim (funcall fn plist)))
                              :recs (lean4lisp.kernel::inductive-claims-recs cl))
                             nil))
                    (v (check-one (make-empty-environment) forged)))
               (check (and (eq (verdict-status v) :rejected) (search "IND-EXPORT" (verdict-message v)))
                      "~A: got ~A ~A" what (verdict-status v) (verdict-message v)))))
      (forge-type (lambda (p) (list* :is-rec nil p)) "isRec")
      (forge-type (lambda (p) (list* :is-reflexive t p)) "isReflexive")
      (forge-type (lambda (p) (list* :num-nested 1 p)) "numNested")
      (forge-type (lambda (p) (list* :num-indices 1 p)) "numIndices")
      (forge-type (lambda (p) (list* :num-params 1 p)) "numParams")
      (forge-type (lambda (p) (list* :all (list (nm "Nat") (nm "Nat")) p)) "all")
      (forge-type (lambda (p) (list* :ctors (reverse (getf p :ctors)) p)) "ctors")
      (forge-type (lambda (p) (list* :level-params (list (nm "u")) p)) "levelParams")
      ;; ctor-num-fields: a constructor that claims zero fields.
      (forge-ctor (lambda (p) (list* :num-fields 0 p)) "numFields")
      (forge-ctor (lambda (p) (list* :cidx 0 p)) "cidx")
      (forge-ctor (lambda (p) (list* :num-params 1 p)) "numParams")
      (forge-ctor (lambda (p) (list* :induct (nm "Bool") p)) "induct")
      (forge-ctor (lambda (p) (list* :level-params (list (nm "u")) p)) "levelParams"))
    ;; A record that omits a constructor record.
    (let* ((cl (inductive-decl-claims item))
           (forged (lean4lisp.kernel::%make-inductive-decl
                    (inductive-decl-level-params item) (inductive-decl-num-params item)
                    (inductive-decl-types item)
                    (make-inductive-claims
                     :types (lean4lisp.kernel::inductive-claims-types cl)
                     :ctors (list (first (lean4lisp.kernel::inductive-claims-ctors cl)))
                     :recs (lean4lisp.kernel::inductive-claims-recs cl))
                    nil))
           (v (check-one (make-empty-environment) forged)))
      (check (and (eq (verdict-status v) :rejected) (search "IND-EXPORT" (verdict-message v)))
             "missing ctor record: got ~A ~A" (verdict-status v) (verdict-message v)))))

;;; ------------------------------------------------------------------
;;; Iota reduction (SPECIFICATION.md §5.1 R-IOTA, R-IOTA-K)

(defparameter *nat-defs*
  "(def two () Nat (Nat.succ (Nat.succ Nat.zero)))
   (def four () Nat (Nat.succ (Nat.succ two)))
   (def double () (-> Nat Nat)
     (fun ((n Nat))
       ((const Nat.rec 1) (fun ((x Nat)) Nat) Nat.zero
                          (fun ((x Nat) (ih Nat)) (Nat.succ (Nat.succ ih))) n)))")

(defun iota-env ()
  (ind-env *ind-nat* *ind-eq* *ind-list* *ind-acc* *ind-misc* *nat-defs*))

(deftest iota-nat-rec ()
  (let ((env (iota-env)))
    ;; Nat.rec on succ (succ zero): double 2 = 4.
    (check (eq :accepted (verdict-status
                          (ind-verdict env "(theorem t () ((const Eq 1) Nat (double two) four)
                                              ((const Eq.refl 1) Nat four))"))))
    (ind-rejects env "(theorem bad () ((const Eq 1) Nat (double two) two) ((const Eq.refl 1) Nat two))"
                 "type mismatch")
    ;; whnf reduces the recursor application to a constructor application,
    ;; and the succ folding of C-NATLIT turns the numeral into a literal.
    (with-checking-context (env '())
      (let ((w (whnf (ex "(double two)"))))
        (check (and (nat-lit-p w) (= (nat-lit-value w) 4)))))
    ;; No reduction on a variable major premise (not K-like).
    (with-checking-context (env '())
      (let* ((x (fresh-local (nm "x") (ex "Nat")))
             (e (mk-app (ex "double") x))
             (w (whnf e)))
        (check (eq (const-name (get-app-fn w)) (nm "Nat.rec")))))))

(deftest iota-extra-arguments-and-list-rec ()
  (let ((env (iota-env)))
    ;; List.rec computing the length, then applied to an extra argument
    ;; through a motive of function type.
    (check (eq :accepted
               (verdict-status
                (ind-verdict env "(def len () (-> ((const List 0) Nat) Nat)
                                    (fun ((l ((const List 0) Nat)))
                                      ((const List.rec 1 0) Nat (fun ((x ((const List 0) Nat))) Nat) Nat.zero
                                        (fun ((h Nat) (tl ((const List 0) Nat)) (ih Nat)) (Nat.succ ih)) l)))
                                  (theorem t () ((const Eq 1) Nat (len ((const List.cons 0) Nat Nat.zero ((const List.cons 0) Nat two ((const List.nil 0) Nat)))) two)
                                    ((const Eq.refl 1) Nat two))"))))
    (check (eq :accepted
               (verdict-status
                (ind-verdict env "(def k () (-> Nat Nat Nat)
                                    (fun ((n Nat))
                                      ((const Nat.rec 1) (fun ((x Nat)) (-> Nat Nat)) (fun ((m Nat)) m)
                                        (fun ((x Nat) (ih (-> Nat Nat)) (m Nat)) (Nat.succ (ih m))) n)))
                                  (theorem t2 () ((const Eq 1) Nat (k two two) four) ((const Eq.refl 1) Nat four))"))))))

(deftest r-k-5-k-iota-checks-indices ()
  ;; SOUNDNESS.md R-K-5.  K-like iota replaces a major premise by Eq.refl
  ;; only when the types agree, indices included.
  (let ((env (iota-env)))
    ;; Matching indices: h : Eq Nat two two.  Eq.rec reduces without a
    ;; constructor (arena tutorial/099_ruleK).
    (check (eq :accepted
               (verdict-status
                (ind-verdict env "(theorem t () (pi ((h ((const Eq 1) Nat two two)))
                                                  ((const Eq 1) Nat
                                                     ((const Eq.rec 1 1) Nat two (fun ((y Nat) (e ((const Eq 1) Nat two y))) Nat) four two h)
                                                     four))
                                    (fun ((h ((const Eq 1) Nat two two))) ((const Eq.refl 1) Nat four)))"))))
    ;; Non-matching indices: h : Eq Nat two four is a hypothesis.  Eq.rec must
    ;; not reduce (arena tutorial/100_ruleKbad).
    (ind-rejects env "(theorem bad () (pi ((h ((const Eq 1) Nat two four)))
                                        ((const Eq 1) Nat
                                           ((const Eq.rec 1 1) Nat two (fun ((y Nat) (e ((const Eq 1) Nat two y))) Nat) four four h)
                                           four))
                        (fun ((h ((const Eq 1) Nat two four))) ((const Eq.refl 1) Nat four)))"
                 "type mismatch")
    ;; White box: whnf leaves the stuck application unchanged.
    (with-checking-context (env '())
      (let* ((h (fresh-local (nm "h") (ex "((const Eq 1) Nat two four)")))
             (e (mk-app (ex "((const Eq.rec 1 1) Nat two (fun ((y Nat) (e ((const Eq 1) Nat two y))) Nat) four four)") h)))
        (check (eq (const-name (get-app-fn (whnf e))) (nm "Eq.rec")))))
    ;; K does not apply to Acc (arena tutorial/101_ruleKAcc): Acc.rec on a
    ;; variable does not reduce.
    (with-checking-context (env '())
      (check (not (recursor-val-k (constant-extra (env-lookup env (nm "Acc.rec")))))))))

(deftest iota-literal-major ()
  ;; SPEC §5.1 R-IOTA with C-NATLIT: a literal major premise is expanded one
  ;; step (since M2-LIT; before, the verdict was UNKNOWN).
  (let ((env (iota-env)))
    (with-checking-context (env '())
      (let ((w (whnf (mk-app (ex "double") (mk-nat-lit 2)))))
        (check (and (nat-lit-p w) (= (nat-lit-value w) 4)))))
    (check (eq :accepted (verdict-status
                          (ind-verdict env "(theorem t () ((const Eq 1) Nat (double 21) 42)
                                              ((const Eq.refl 1) Nat 42))"))))))

(deftest decl-theorems-unfold ()
  ;; Q-3 (SPECIFICATION.md §10), revisited in M3: theorems unfold.  Iota on
  ;; Acc.rec needs its major premise, a theorem, to reduce to Acc.intro.
  ;; Lean's kernel accepts the export version of this test
  ;; (test/data/export/inductive/lean-m3.ndjson, theorem accVal_eq).
  (let ((env (iota-env)))
    (dolist (src '("(def R () (-> Nat Nat Prop) (fun ((x Nat) (y Nat)) False))"
                   "(theorem acc0 () ((const Acc 1) Nat R Nat.zero)
                      ((const Acc.intro 1) Nat R Nat.zero
                         (fun ((y Nat) (h (R y Nat.zero)))
                           ((const False.rec 0) (fun ((f False)) ((const Acc 1) Nat R y)) h))))"
                   "(def accVal () Nat
                      ((const Acc.rec 1 1) Nat R (fun ((x Nat) (a ((const Acc 1) Nat R x))) Nat)
                         (fun ((x Nat) (h (pi ((y Nat)) (-> (R y x) ((const Acc 1) Nat R y))))
                               (ih (pi ((y Nat)) (-> (R y x) Nat))))
                           Nat.zero)
                         Nat.zero acc0))"
                   "(theorem accVal_eq () ((const Eq 1) Nat accVal Nat.zero) ((const Eq.refl 1) Nat Nat.zero))"))
      (let ((v (ind-verdict env src)))
        (check (eq (verdict-status v) :accepted) "~A: ~A ~A" (verdict-name v) (verdict-status v)
               (verdict-message v))))
    ;; White box: whnf unfolds the theorem.
    (with-checking-context (env '())
      (check (not (const-p (whnf (ex "acc0")))))))
  ;; Proof irrelevance still equates a theorem with another proof.
  (accepts "(theorem t () (P a0) (pa a0))
            (axiom Q () (-> (P a0) Prop)) (axiom q () (Q (pa a0)))
            (theorem t2 () (Q t) q)"))
