;;;; test-nested.lisp -- nested inductive types (SPECIFICATION.md §7.7 I-NESTED,
;;;; doc/design/inductive.md §9, src/kernel/nested.lisp).
;;;;
;;;; The reference data is Lean v4.36.0: test/data/export/inductive/lean-nested.ndjson
;;;; (source: lean-nested.lean).  The test inductive-export-matches-lean-syntactically
;;;; (test-inductive.lisp) compares every generated recursor of that file
;;;; with Lean's, syntactically.  The tests below use the surface syntax.

(in-package #:lean4lisp.test)

(defparameter *ind-array*
  "(inductive (u) 1 ((Array (-> (Sort (succ u)) (Sort (succ u)))
     ((Array.mk (pi ((a (Sort (succ u))) (xs ((const List u) a))) ((const Array u) a)))))))")
(defparameter *ind-option*
  "(inductive (u) 1 ((Option (-> (Sort (succ u)) (Sort (succ u)))
     ((Option.none (pi ((a (Sort (succ u)))) ((const Option u) a)))
      (Option.some (pi ((a (Sort (succ u))) (x a)) ((const Option u) a)))))))")
(defparameter *ind-tree*
  "(inductive () 0 ((Tree Type ((Tree.leaf Tree) (Tree.node (-> ((const List 0) Tree) Tree))))))")

(defun nested-env (&rest more)
  (apply #'ind-env *ind-nat* *ind-eq* *ind-list* *ind-array* *ind-option* more))

(defun rec-val (env name) (constant-extra (rec-info env name)))

(defun rule-ctors (env name)
  (mapcar (lambda (r) (name-to-string (recursor-rule-ctor r))) (recursor-val-rules (rec-val env name))))

(deftest nested-list-tree ()
  (let* ((env (nested-env *ind-tree*))
         (tree (constant-extra (env-lookup env (nm "Tree")))))
    ;; The environment has the original types and constructors, the recursor
    ;; and one auxiliary recursor; no auxiliary type.
    (check (inductive-val-is-rec tree))
    (check (equal (mapcar #'name-to-string (inductive-val-all tree)) '("Tree")))
    (check (expr-equal (constant-type (env-lookup env (nm "Tree.node")))
                       (ex "(-> ((const List 0) Tree) Tree)")))
    (check (null (find-if (lambda (c) (search "aux_" (name-to-string (constant-name c))))
                          (env-constants env)))
           "an auxiliary constant entered the environment")
    (check (null (rec-info env "Tree.rec_2")))
    (dolist (r '("Tree.rec" "Tree.rec_1"))
      (let ((rv (rec-val env r)))
        (check (= (recursor-val-num-motives rv) 2) "~A motives" r)
        (check (= (recursor-val-num-minors rv) 4) "~A minors" r)
        (check (equal (mapcar #'name-to-string (recursor-val-all rv)) '("Tree")) "~A all" r)
        (check (equal (rec-levels env r) '("u")) "~A levels" r)))
    (check (eq (recursor-val-induct (rec-val env "Tree.rec_1")) (nm "List")))
    (check (equal (rule-ctors env "Tree.rec") '("Tree.leaf" "Tree.node")))
    (check (equal (rule-ctors env "Tree.rec_1") '("List.nil" "List.cons")))
    ;; Lean's printed form (as in lean-nested.ndjson, with a leaf).
    (rec-type-is env "Tree.rec_1"
                 "(pi ((motive_1 (-> Tree (Sort u)))
                       (motive_2 (-> ((const List 0) Tree) (Sort u)))
                       (leaf (motive_1 Tree.leaf))
                       (node (pi ((a ((const List 0) Tree)) (ih (motive_2 a))) (motive_1 (Tree.node a))))
                       (nil (motive_2 ((const List.nil 0) Tree)))
                       (cons (pi ((head Tree) (tail ((const List 0) Tree))
                                  (head_ih (motive_1 head)) (tail_ih (motive_2 tail)))
                               (motive_2 ((const List.cons 0) Tree head tail))))
                       (t ((const List 0) Tree)))
                    (motive_2 t))")))

(defparameter *tree-size*
  ;; size: leaf = 1, node l = size of l, nil = 0, cons h t = h + t (by Nat.rec).
  "(def add () (-> Nat Nat Nat)
     (fun ((m Nat) (n Nat)) ((const Nat.rec 1) (fun ((x Nat)) Nat) m (fun ((x Nat) (ih Nat)) (Nat.succ ih)) n)))
   (def size () (-> Tree Nat)
     (fun ((t Tree))
       ((const Tree.rec 1) (fun ((x Tree)) Nat) (fun ((x ((const List 0) Tree))) Nat)
         (Nat.succ Nat.zero) (fun ((a ((const List 0) Tree)) (ih Nat)) ih) Nat.zero
         (fun ((h Tree) (tl ((const List 0) Tree)) (ih1 Nat) (ih2 Nat)) (add ih1 ih2)) t)))")

(deftest nested-iota-on-auxiliary-recursor ()
  ;; R-IOTA on Tree.rec_1: the major premise is List.cons Tree h t, whose
  ;; constructor has 1 parameter, while the recursor has 0 (nested.lisp).
  (let ((env (nested-env *ind-tree* *tree-size*)))
    (check (eq :accepted
               (verdict-status
                (ind-verdict env "(theorem t () ((const Eq 1) Nat
                                     (size (Tree.node ((const List.cons 0) Tree Tree.leaf
                                                       ((const List.cons 0) Tree Tree.leaf ((const List.nil 0) Tree)))))
                                     (Nat.succ (Nat.succ Nat.zero)))
                                    ((const Eq.refl 1) Nat (Nat.succ (Nat.succ Nat.zero))))"))))
    (ind-rejects env "(theorem bad () ((const Eq 1) Nat
                        (size (Tree.node ((const List.cons 0) Tree Tree.leaf ((const List.nil 0) Tree))))
                        (Nat.succ (Nat.succ Nat.zero)))
                       ((const Eq.refl 1) Nat (Nat.succ (Nat.succ Nat.zero))))"
                 "type mismatch")))

(deftest nested-array-of-tree ()
  ;; Array (ATree a) is auxiliary type 1; List (ATree a), from Array.mk, is 2.
  (let ((env (nested-env "(inductive (u) 1 ((ATree (-> (Sort (succ u)) (Sort (succ u)))
                            ((ATree.leaf (pi ((a (Sort (succ u))) (x a)) ((const ATree u) a)))
                             (ATree.node (pi ((a (Sort (succ u))) (xs ((const Array u) ((const ATree u) a))))
                                           ((const ATree u) a)))))))")))
    (check (eq (recursor-val-induct (rec-val env "ATree.rec_1")) (nm "Array")))
    (check (eq (recursor-val-induct (rec-val env "ATree.rec_2")) (nm "List")))
    (check (equal (rule-ctors env "ATree.rec_1") '("Array.mk")))
    (check (= (recursor-val-num-motives (rec-val env "ATree.rec")) 3))
    (check (= (recursor-val-num-minors (rec-val env "ATree.rec")) 5))
    (check (equal (rec-levels env "ATree.rec_2") '("u_1" "u")))))

(deftest nested-in-mutual-block ()
  ;; MT.mk : List MU -> MT and MU.mk : Option MT -> MU.  The auxiliary
  ;; recursors are named after the FIRST type of the block: MT.rec_1, MT.rec_2.
  (let ((env (nested-env "(inductive () 0 ((MT Type ((MT.mk (-> ((const List 0) MU) MT))))
                                          (MU Type ((MU.mk (-> ((const Option 0) MT) MU))))))")))
    (check (eq (recursor-val-induct (rec-val env "MT.rec_1")) (nm "List")))
    (check (eq (recursor-val-induct (rec-val env "MT.rec_2")) (nm "Option")))
    (check (null (rec-info env "MU.rec_1")))
    (check (= (recursor-val-num-motives (rec-val env "MU.rec")) 4))
    (check (equal (mapcar #'name-to-string (recursor-val-all (rec-val env "MT.rec_2"))) '("MT" "MU")))))

(deftest nested-two-levels ()
  ;; List (List LL) is auxiliary type 1, List LL is 2.
  (let ((env (nested-env "(inductive () 0 ((LL Type ((LL.mk (-> ((const List 0) ((const List 0) LL)) LL))))))")))
    (rec-type-is env "LL.rec_2"
                 "(pi ((motive_1 (-> LL (Sort u)))
                       (motive_2 (-> ((const List 0) ((const List 0) LL)) (Sort u)))
                       (motive_3 (-> ((const List 0) LL) (Sort u)))
                       (mk (pi ((a ((const List 0) ((const List 0) LL))) (ih (motive_2 a))) (motive_1 (LL.mk a))))
                       (nil (motive_2 ((const List.nil 0) ((const List 0) LL))))
                       (cons (pi ((head ((const List 0) LL)) (tail ((const List 0) ((const List 0) LL)))
                                  (head_ih (motive_3 head)) (tail_ih (motive_2 tail)))
                               (motive_2 ((const List.cons 0) ((const List 0) LL) head tail))))
                       (nil2 (motive_3 ((const List.nil 0) LL)))
                       (cons2 (pi ((head LL) (tail ((const List 0) LL))
                                   (head_ih (motive_1 head)) (tail_ih (motive_3 tail)))
                                (motive_3 ((const List.cons 0) LL head tail))))
                       (t ((const List 0) LL)))
                    (motive_3 t))")))

(deftest nested-prop-block-eliminates-into-prop ()
  ;; The translated block has two types, so a Prop block eliminates only into
  ;; Prop (I-ELIM on the translated block; arena rec-rule-proof-irrel-nested).
  (let ((env (ind-env *ind-misc*
                      "(inductive () 0 ((N Prop ((N.n1 N) (N.n2 (-> (And N N) N))))))")))
    (check (equal (rec-levels env "N.rec") '()))
    (check (equal (rec-levels env "N.rec_1") '()))
    (check (eq (recursor-val-induct (rec-val env "N.rec_1")) (nm "And")))))

(deftest nested-rejects ()
  (let ((env (nested-env "(inductive () 0 ((Fin (-> Nat Type) ((Fin.mk (pi ((n Nat)) (Fin n)))))))
                          (inductive () 0 ((Idx (-> Type Type) ((Idx.mk (Idx Nat))))))")))
    ;; A parameter argument of the nested occurrence mentions a field
    ;; (Lean: "nested inductive datatypes parameters cannot contain local
    ;; variables").
    (ind-rejects env "(inductive () 0 ((OT (-> Nat Type)
                        ((OT.leaf (OT Nat.zero))
                         (OT.node (pi ((n Nat) (xs ((const List 0) (OT n)))) (OT (Nat.succ n))))))))"
                 "IND-NESTED")
    ;; The block type in an index argument of an existing inductive: not a
    ;; nested occurrence, and not positive.
    (ind-rejects env "(inductive () 0 ((B1 Type ((B1.mk (-> (Idx B1) B1))))))" "IND-POS")
    ;; A nested occurrence in a negative position.
    (ind-rejects env "(inductive () 0 ((B2 Type ((B2.mk (-> (-> ((const List 0) B2) Nat) B2))))))" "IND-POS")
    ;; A nested occurrence with a wrong number of universe levels.
    (ind-rejects env "(inductive () 0 ((B4 Type ((B4.mk (-> ((const List) B4) B4))))))" "IND-NESTED")
    ;; Universe too large in the translated block: List.{1} B3 lives in Type 1.
    (ind-rejects env "(inductive () 0 ((B3 Type ((B3.mk (-> ((const List 1) B3) B3))))))" "")
    (check (null (env-lookup env (nm "B3"))))))

(deftest nested-auxiliary-names-avoid-the-block ()
  ;; The internal auxiliary names are fresh: a constructor named like the
  ;; first candidate (T.aux_1) does not clash.
  (let ((env (nested-env "(inductive () 0 ((T Type ((T.aux_1 T) (T.mk (-> ((const List 0) T) T))))))")))
    (check (eq (constant-kind (env-lookup env (nm "T.aux_1"))) :constructor))
    (check (eq (recursor-val-induct (rec-val env "T.rec_1")) (nm "List")))))

(deftest nested-dropped-param-sibling-ctor-rejected ()
  ;; RED-TEAM.md §1.4: a nested inductive whose constructor mentions a sibling
  ;; constructor inside a dropped parameter must be REJECTED (I-CTOR in E, I),
  ;; never UNKNOWN [internal].
  (let ((items (decls "(inductive () 2
                         ((Phantom (pi ((a Type) (x a)) Type)
                           ((Phantom.mk (pi ((a Type) (x a)) (Phantom a x)))))))
                       (inductive () 0
                         ((Bad Type
                           ((Bad.c1 (-> (Phantom Bad Bad.c2) Bad))
                            (Bad.c2 Bad)))))")))
    (dolist (engine '(:cl :kc :kc-ref))
      (let ((vs (check-all items :engine engine)))
        (check (eq (verdict-status (first vs)) :accepted) "~A rejected Phantom" engine)
        (check (eq (verdict-status (second vs)) :rejected)
               "~A gave ~A [~A] instead of REJECTED on Bad"
               engine (verdict-status (second vs)) (verdict-category (second vs)))
        (check (eq (verdict-category (second vs)) :kernel-rule)
               "~A gave category ~A instead of :KERNEL-RULE" engine (verdict-category (second vs)))))))

(deftest nested-occurrence-behind-a-definition-is-unknown ()
  ;; The translation is syntactic (as in the reference kernel).  A nested
  ;; occurrence that only whnf exposes is not translated: UNKNOWN, never
  ;; ACCEPTED.
  (let* ((env (nested-env "(def MyList () (-> Type Type) (fun ((a Type)) ((const List 0) a)))"))
         (v (ind-verdict env "(inductive () 0 ((B Type ((B.mk (-> (MyList B) B))))))")))
    (check (and (eq (verdict-status v) :unknown) (eq (verdict-category v) :unsupported))
           "~A ~A" (verdict-status v) (verdict-message v))))

(deftest r-nest-1-ill-typed-parameter-argument ()
  ;; SOUNDNESS.md R-NEST-1.  The parameter argument of a nested occurrence
  ;; can vanish in the translation (Phantom does not use its parameter), so
  ;; the checks of the translated block never see it.  The original
  ;; constructor type must be checked too (arena nested-unused-param).
  (let ((env (nested-env "(inductive () 1 ((Phantom (-> Type Type)
                            ((Phantom.mk (pi ((a Type)) (Phantom a)))))))")))
    (ind-rejects env "(inductive () 0 ((B Type ((B.mk (-> (Phantom (Nat.succ B)) B))))))" "")
    (check (null (env-lookup env (nm "B"))))
    ;; The translation replaces the constructor's parameter binders by the
    ;; type's, so a wrong parameter type of the original constructor is not
    ;; in the translated block nor in the recursors.  Only the check of the
    ;; original constructor sees it.
    (ind-rejects env "(inductive () 1 ((C (-> Type Type)
                        ((C.mk (pi ((a Nat)) (-> ((const List 0) (C a)) (C a))))))))"
                 "type mismatch")
    (check (null (env-lookup env (nm "C"))))
    ;; The same declaration with a well-typed argument is accepted.
    (check (eq :accepted (verdict-status
                          (ind-verdict env "(inductive () 0 ((B Type ((B.mk (-> (Phantom ((const List 0) B)) B))))))"))))))

;;; ------------------------------------------------------------------
;;; Export claims of a nested block (I-EXPORT)

(defun nested-fixture-item (type-name)
  (find type-name (inductive-items "inductive/lean-nested.ndjson")
        :key (lambda (d) (name-to-string (input-name d))) :test #'equal))

(defun nested-fixture-env (type-name)
  "The environment of lean-nested.ndjson up to (not including) TYPE-NAME."
  (let ((env (make-empty-environment)))
    (dolist (item (read-export-file "inductive/lean-nested.ndjson") env)
      (when (equal (name-to-string (input-name item)) type-name) (return env))
      (check (eq :accepted (verdict-status (check-one env item)))))))

(defun forge-nested (item &key types recs)
  "A copy of ITEM with its type claims mapped by TYPES and its rec claims
replaced by RECS (a function of the claim list)."
  (let ((cl (inductive-decl-claims item)))
    (lean4lisp.kernel::%make-inductive-decl
     (inductive-decl-level-params item) (inductive-decl-num-params item)
     (inductive-decl-types item)
     (make-inductive-claims
      :types (if types (mapcar types (lean4lisp.kernel::inductive-claims-types cl))
                 (lean4lisp.kernel::inductive-claims-types cl))
      :ctors (lean4lisp.kernel::inductive-claims-ctors cl)
      :recs (if recs (funcall recs (lean4lisp.kernel::inductive-claims-recs cl))
                (lean4lisp.kernel::inductive-claims-recs cl)))
     nil)))

(defun copy-type-claim (tc &rest changes)
  (apply #'make-type-claim
         (append changes
                 (list :name (lean4lisp.kernel::type-claim-name tc)
                       :level-params (lean4lisp.kernel::type-claim-level-params tc)
                       :type (lean4lisp.kernel::type-claim-type tc)
                       :num-params (lean4lisp.kernel::type-claim-num-params tc)
                       :num-indices (lean4lisp.kernel::type-claim-num-indices tc)
                       :all (lean4lisp.kernel::type-claim-all tc)
                       :ctors (lean4lisp.kernel::type-claim-ctors tc)
                       :num-nested (lean4lisp.kernel::type-claim-num-nested tc)
                       :is-rec (lean4lisp.kernel::type-claim-is-rec tc)
                       :is-reflexive (lean4lisp.kernel::type-claim-is-reflexive tc)))))

(defun copy-rec-claim (rc &rest changes)
  (apply #'make-rec-claim
         (append changes
                 (list :name (lean4lisp.kernel::rec-claim-name rc)
                       :level-params (lean4lisp.kernel::rec-claim-level-params rc)
                       :type (lean4lisp.kernel::rec-claim-type rc)
                       :all (lean4lisp.kernel::rec-claim-all rc)
                       :num-params (lean4lisp.kernel::rec-claim-num-params rc)
                       :num-indices (lean4lisp.kernel::rec-claim-num-indices rc)
                       :num-motives (lean4lisp.kernel::rec-claim-num-motives rc)
                       :num-minors (lean4lisp.kernel::rec-claim-num-minors rc)
                       :rules (lean4lisp.kernel::rec-claim-rules rc)
                       :k (lean4lisp.kernel::rec-claim-k rc)))))

(defmacro nested-forgery-rejected (type-name form rule)
  `(let* ((env (nested-fixture-env ,type-name))
          (item (nested-fixture-item ,type-name))
          (v (check-one env ,form)))
     (declare (ignorable item))
     (check (and (eq (verdict-status v) :rejected) (search ,rule (verdict-message v)))
            "~A: expected REJECTED by ~A, got ~A: ~A" ,type-name ,rule (verdict-status v) (verdict-message v))))

(defun rec-claim-named (recs name)
  (find name recs :key (lambda (rc) (name-to-string (lean4lisp.kernel::rec-claim-name rc))) :test #'equal))

(deftest nested-export-forgeries ()
  ;; The unchanged record is accepted.
  (let ((env (nested-fixture-env "ATree")))
    (check (eq :accepted (verdict-status (check-one env (nested-fixture-item "ATree"))))))
  ;; numNested is compared.
  (nested-forgery-rejected "ATree"
    (forge-nested item :types (lambda (tc) (copy-type-claim tc :num-nested 1)))
    "numNested")
  ;; A missing auxiliary recursor.
  (nested-forgery-rejected "ATree"
    (forge-nested item :recs (lambda (recs) (remove (rec-claim-named recs "ATree.rec_2") recs)))
    "IND-EXPORT")
  ;; The auxiliary recursors swapped: ATree.rec_1 claims the type of rec_2.
  (nested-forgery-rejected "ATree"
    (forge-nested item :recs
                  (lambda (recs)
                    (let ((r1 (rec-claim-named recs "ATree.rec_1"))
                          (r2 (rec-claim-named recs "ATree.rec_2")))
                      (substitute (copy-rec-claim r1 :type (lean4lisp.kernel::rec-claim-type r2)) r1 recs))))
    "IND-EXPORT")
  ;; A rule of an auxiliary recursor with another rhs (that of List.nil
  ;; for List.cons).
  (nested-forgery-rejected "Tree"
    (forge-nested item :recs
                  (lambda (recs)
                    (let* ((r1 (rec-claim-named recs "Tree.rec_1"))
                           (rules (lean4lisp.kernel::rec-claim-rules r1)))
                      (substitute (copy-rec-claim r1 :rules (list (first rules)
                                                                  (list (first (second rules)) 2
                                                                        (third (first rules)))))
                                  r1 recs))))
    "IND-EXPORT")
  ;; The `all` field of an auxiliary recursor names an auxiliary type.
  (nested-forgery-rejected "Tree"
    (forge-nested item :recs
                  (lambda (recs)
                    (let ((r1 (rec-claim-named recs "Tree.rec_1")))
                      (substitute (copy-rec-claim r1 :all (list (nm "Tree") (nm "List"))) r1 recs))))
    "IND-EXPORT"))
