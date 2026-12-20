;;;; test-structure.lisp -- projections, structure eta and unit eta
;;;; (SPECIFICATION.md §4.9 T-PROJ, §5.1 R-PROJ and R-IOTA-ETA, §6 C-PROJ,
;;;; C-ETA-STRUCT, C-UNIT).  Uses the prelude of test-inductive.lisp.

(in-package #:lean4lisp.test)

(defparameter *ind-structs*
  "(inductive () 0 ((Pt Type ((Pt.mk (pi ((x Nat) (y Nat)) Pt))))))
   (inductive () 0 ((IsNat (-> Nat Prop) ((IsNat.mk (pi ((n Nat)) (IsNat n)))))))
   (inductive () 0 ((Sg Type ((Sg.mk (pi ((n Nat) (v ((const Vec 0) Nat n))) Sg))))))
   (inductive () 0 ((Box Type ((Box.mk (pi ((n Nat) (h (IsNat n))) Box))))))
   (inductive () 0 ((Two Type ((Two.a Two) (Two.b Two)))))
   (inductive () 1 ((Wrap (-> Type Type) ((Wrap.mk (pi ((a Type) (x a)) (Wrap a)))))))
   (inductive () 0 ((Inf Type ((Inf.mk (-> Inf Inf))))))
   (inductive () 0 ((SA Type ((SA.mk (-> Nat Nat SA)))) (SB Type ((SB.mk (-> Nat SB))))))
   (inductive () 0 ((RA Type ((RA.mk (-> Nat RB RA)))) (RB Type ((RB.mk (-> Nat RB))))))
   (inductive () 0 ((IUnit (-> Nat Type) ((IUnit.mk (IUnit Nat.zero))))))
   (inductive () 0 ((ISing (-> Nat Type) ((ISing.mk (pi ((h True)) (ISing Nat.zero)))))))
   (inductive () 0 ((NT Type ((NT.mk (-> Nat (Wrap NT) NT))))))")

;;; Propositions with data fields (arena tutorial/089 .. 097, bugs/proj-of-*).
(defparameter *ind-prop-structs*
  "(inductive () 0 ((PD Prop ((PD.mk (pi ((n Nat)) PD))))))
   (inductive () 0 ((PF Prop ((PF.mk (pi ((h True) (n Nat)) PF))))))
   (inductive () 0 ((PN Prop ((PN.mk (pi ((n Nat) (h True)) PN))))))
   (inductive () 0 ((PDep Prop ((PDep.mk (pi ((n Nat) (h (IsNat n)) (k True)) PDep))))))
   (inductive () 0 ((PImax (Sort (imax 1 0)) ((PImax.mk (pi ((n Nat)) PImax))))))
   (inductive () 1 ((PBox (-> Type Prop) ((PBox.mk (pi ((a Type) (v a)) (PBox a)))))))
   (inductive () 0 ((QD Prop ((QD.mk QD))) (QI (Sort (imax 1 0)) ((QI.mk (-> Nat QI))))))
   (inductive () 0 ((PR Prop ((PR.mk (pi ((n Nat) (r PR)) PR))))))")

(defun struct-env ()
  (ind-env *ind-nat* *ind-eq* *ind-misc* *ind-vec* *ind-acc* *nat-defs* *ind-structs* *ind-prop-structs*))

(defun accepted-in (env src)
  (let ((v (ind-verdict env src)))
    (check (eq (verdict-status v) :accepted) "expected ACCEPTED for ~A~%    got ~A: ~A"
           src (verdict-status v) (verdict-message v))))

;;; ------------------------------------------------------------------
;;; T-PROJ and R-PROJ

(deftest proj-typing ()
  (let ((env (struct-env)))
    (accepted-in env "(def fst () (-> Pt Nat) (fun ((p Pt)) (proj Pt 0 p)))")
    (accepted-in env "(def snd () (-> Pt Nat) (fun ((p Pt)) (proj Pt 1 p)))")
    ;; The type of a later field mentions the earlier projections.
    (accepted-in env "(def sgv () (pi ((s Sg)) ((const Vec 0) Nat (proj Sg 0 s))) (fun ((s Sg)) (proj Sg 1 s)))")
    (ind-rejects env "(def bad () (pi ((s Sg)) ((const Vec 0) Nat Nat.zero)) (fun ((s Sg)) (proj Sg 1 s)))"
                 "type mismatch")
    ;; Out of range (087), not a structure (088, bugs/proj-non-structure),
    ;; an indexed type, the wrong structure name.  A recursive type is
    ;; projectable (ADR-033, r-proj-1-projections-out-of-recursive-structures).
    (ind-rejects env "(def bad () (-> Pt Nat) (fun ((p Pt)) (proj Pt 2 p)))" "only 2 fields")
    (ind-rejects env "(def bad () (-> Two Two) (fun ((p Two)) (proj Two 0 p)))" "not a structure")
    (ind-rejects env "(def bad () (-> Nat Nat) (fun ((p Nat)) (proj Nat 0 p)))" "not a structure")
    ;; A member of a non-recursive mutual block is projectable, as in Lean
    ;; (fixture lean-m3.ndjson, saFst).
    (accepted-in env "(def saFst () (-> SA Nat) (fun ((s SA)) (proj SA 0 s)))")
    (ind-rejects env "(def bad () (-> (ISing Nat.zero) True) (fun ((p (ISing Nat.zero))) (proj ISing 0 p)))"
                 "not a structure")
    (ind-rejects env "(def bad () (-> Pt Nat) (fun ((p Pt)) (proj Sg 0 p)))" "whose type is not")
    ;; The structure argument is checked (other/proj-of-prop).
    (ind-rejects env "(def bad () Nat (proj Pt 0 (Pt.mk Nat.zero True.intro)))" "type mismatch")))

;;; SOUNDNESS.md R-PROJ-1, ADR-033: T-PROJ on a type with one constructor and
;;; no indices whose block is recursive (directly, mutually or nested), as
;;; the reference kernel (infer_proj has no isRec test; Lean, Lake and
;;; Mathlib declare such structures, e.g. Lean.Language.SnapshotTree).  The
;;; Prop restriction still applies, and the eta rules still need a
;;; non-recursive block.
(deftest r-proj-1-projections-out-of-recursive-structures ()
  (let ((env (struct-env)))
    (accepted-in env "(def infFst () (-> Inf Inf) (fun ((p Inf)) (proj Inf 0 p)))")
    (accepted-in env "(def rbFst () (-> RB Nat) (fun ((s RB)) (proj RB 0 s)))")
    (accepted-in env "(def raSnd () (-> RA RB) (fun ((s RA)) (proj RA 1 s)))")
    (ind-rejects env "(def bad () (-> RB Nat) (fun ((s RB)) (proj RB 1 s)))" "only 1 fields")
    ;; Nested: NT.mk : Nat → Wrap NT → NT.
    (accepted-in env "(def ntFst () (-> NT Nat) (fun ((s NT)) (proj NT 0 s)))")
    (accepted-in env "(def ntSnd () (-> NT (Wrap NT)) (fun ((s NT)) (proj NT 1 s)))")
    (ind-rejects env "(def bad () (-> NT NT) (fun ((s NT)) (proj NT 1 s)))" "type mismatch")
    (ind-rejects env "(def bad () (-> NT Nat) (fun ((s NT)) (proj NT 2 s)))" "only 2 fields")
    ;; R-PROJ on a constructor application.
    (accepted-in env "(theorem t () (pi ((r RB)) ((const Eq 1) Nat (proj RA 0 (RA.mk two r)) two))
                        (fun ((r RB)) ((const Eq.refl 1) Nat two)))")
    (accepted-in env "(theorem t2 () (pi ((w (Wrap NT))) ((const Eq 1) (Wrap NT) (proj NT 1 (NT.mk two w)) w))
                        (fun ((w (Wrap NT))) ((const Eq.refl 1) (Wrap NT) w)))")
    (ind-rejects env "(theorem bad () (pi ((r RB)) ((const Eq 1) Nat (proj RA 0 (RA.mk two r)) four))
                        (fun ((r RB)) ((const Eq.refl 1) Nat four)))" "type mismatch")
    ;; No structure eta for a recursive block (C-ETA-STRUCT), as the
    ;; reference kernel (is_non_rec_structure).
    (ind-rejects env "(theorem bad () (pi ((r RA)) ((const Eq 1) RA r (RA.mk (proj RA 0 r) (proj RA 1 r))))
                        (fun ((r RA)) ((const Eq.refl 1) RA r)))" "type mismatch")
    (ind-rejects env "(theorem bad () (pi ((r RB)) ((const Eq 1) RB r (RB.mk (proj RB 0 r))))
                        (fun ((r RB)) ((const Eq.refl 1) RB r)))" "type mismatch")
    (ind-rejects env "(theorem bad () (pi ((r NT)) ((const Eq 1) NT r (NT.mk (proj NT 0 r) (proj NT 1 r))))
                        (fun ((r NT)) ((const Eq.refl 1) NT r)))" "type mismatch")
    ;; Structure eta still holds for a member of a non-recursive mutual block.
    (accepted-in env "(theorem t3 () (pi ((p SA)) ((const Eq 1) SA p (SA.mk (proj SA 0 p) (proj SA 1 p))))
                        (fun ((p SA)) ((const Eq.refl 1) SA p)))")
    ;; The Prop restriction (R-PROP-1) on a recursive proposition: data no,
    ;; proof yes.
    (ind-rejects env "(def bad () (-> PR Nat) (fun ((p PR)) (proj PR 0 p)))" "not a proof")
    (accepted-in env "(theorem prSnd () (-> PR PR) (fun ((p PR)) (proj PR 1 p)))")
    ;; Still not for an indexed type or several constructors.
    (ind-rejects env "(def bad () (-> (ISing Nat.zero) True) (fun ((p (ISing Nat.zero))) (proj ISing 0 p)))"
                 "not a structure")
    (ind-rejects env "(def bad () (-> Two Two) (fun ((p Two)) (proj Two 0 p)))" "not a structure")))

(deftest proj-reduction ()
  (let ((env (struct-env)))
    (accepted-in env "(theorem t () ((const Eq 1) Nat (proj Pt 1 (Pt.mk two four)) four)
                        ((const Eq.refl 1) Nat four))")
    (ind-rejects env "(theorem bad () ((const Eq 1) Nat (proj Pt 1 (Pt.mk two four)) two)
                        ((const Eq.refl 1) Nat two))" "type mismatch")
    ;; Through delta on the structure argument.
    (accepted-in env "(def pp () Pt (Pt.mk two four))
                      (theorem t2 () ((const Eq 1) Nat (proj Pt 0 pp) two) ((const Eq.refl 1) Nat two))")
    ;; A structure with a parameter: the fields come after the parameters.
    (accepted-in env "(theorem tw () ((const Eq 1) Nat (proj Wrap 0 (Wrap.mk Nat two)) two)
                        ((const Eq.refl 1) Nat two))")
    ;; C-PROJ: congruence on stuck projections.
    (accepted-in env "(theorem t4 () (pi ((p Pt)) ((const Eq 1) Nat (proj Pt 0 p) (proj Pt 0 ((fun ((q Pt)) q) p))))
                        (fun ((p Pt)) ((const Eq.refl 1) Nat (proj Pt 0 p))))")
    (accepted-in env "(theorem t3 () (pi ((p Pt)) ((const Eq 1) Nat (proj Pt 0 p) (proj Pt 0 p)))
                        (fun ((p Pt)) ((const Eq.refl 1) Nat (proj Pt 0 p))))")
    (ind-rejects env "(theorem bad () (pi ((p Pt)) ((const Eq 1) Nat (proj Pt 0 p) (proj Pt 1 p)))
                        (fun ((p Pt)) ((const Eq.refl 1) Nat (proj Pt 0 p))))" "type mismatch")))

(deftest r-prop-1-projections-out-of-propositions ()
  ;; SOUNDNESS.md R-PROP-1: a proposition gives only proofs.
  (let ((env (struct-env)))
    ;; A data field (090, 092).
    (ind-rejects env "(def bad () (-> PD Nat) (fun ((p PD)) (proj PD 0 p)))" "not a proof")
    ;; A proof before the data (089).
    (accepted-in env "(theorem t () (-> PF True) (fun ((p PF)) (proj PF 0 p)))")
    ;; A proof after a data field that it does not depend on (091).
    (accepted-in env "(theorem t2 () (-> PN True) (fun ((p PN)) (proj PN 1 p)))")
    ;; A proof after a data field that a later field depends on (093, 094):
    ;; rejected even when the projected field does not use it.
    (ind-rejects env "(def bad () (-> PDep Prop) (fun ((p PDep)) (proj PDep 1 p)))" "earlier data field")
    (ind-rejects env "(theorem bad () (-> PDep True) (fun ((p PDep)) (proj PDep 2 p)))" "earlier data field")
    ;; Prop only up to level equivalence (bugs/proj-of-imax-prop).
    (ind-rejects env "(def bad () (-> PImax Nat) (fun ((p PImax)) (proj PImax 0 p)))" "not a proof")
    ;; The same in a mutual block, as in bugs/proj-of-imax-prop.
    (ind-rejects env "(def bad () (-> QI Nat) (fun ((p QI)) (proj QI 0 p)))" "not a proof")
    ;; A parameterised proposition (bugs/proj-of-param-prop).
    (ind-rejects env "(def bad () (-> (PBox Nat) Nat) (fun ((p (PBox Nat))) (proj PBox 0 p)))" "not a proof")))

;;; ------------------------------------------------------------------
;;; C-ETA-STRUCT, C-UNIT, R-IOTA-ETA

(deftest structure-eta ()
  (let ((env (struct-env)))
    ;; p ≡ Pt.mk (p.0) (p.1), both directions (112).
    (accepted-in env "(theorem t () (pi ((p Pt)) ((const Eq 1) Pt p (Pt.mk (proj Pt 0 p) (proj Pt 1 p))))
                        (fun ((p Pt)) ((const Eq.refl 1) Pt p)))")
    (accepted-in env "(theorem t2 () (pi ((p Pt)) ((const Eq 1) Pt (Pt.mk (proj Pt 0 p) (proj Pt 1 p)) p))
                        (fun ((p Pt)) ((const Eq.refl 1) Pt p)))")
    ;; The constructor application on the inferred side.
    (accepted-in env "(theorem t3 () (pi ((p Pt)) ((const Eq 1) Pt p p))
                        (fun ((p Pt)) ((const Eq.refl 1) Pt (Pt.mk (proj Pt 0 p) (proj Pt 1 p)))))")
    (ind-rejects env "(theorem bad () (pi ((p Pt)) ((const Eq 1) Pt p (Pt.mk (proj Pt 1 p) (proj Pt 0 p))))
                        (fun ((p Pt)) ((const Eq.refl 1) Pt p)))" "type mismatch")
    ;; Not for an indexed type, even when every field is a proof (113).
    (ind-rejects env "(theorem bad () (pi ((p (ISing Nat.zero)) (q (ISing Nat.zero))) ((const Eq 1) (ISing Nat.zero) p q))
                        (fun ((p (ISing Nat.zero)) (q (ISing Nat.zero))) ((const Eq.refl 1) (ISing Nat.zero) p)))"
                 "type mismatch")))

(deftest unit-eta ()
  (let ((env (struct-env)))
    ;; Two elements of PUnit are equal (108, 109).
    (accepted-in env "(theorem t () (pi ((p (const PUnit 1)) (q (const PUnit 1))) ((const Eq 1) (const PUnit 1) p q))
                        (fun ((p (const PUnit 1)) (q (const PUnit 1))) ((const Eq.refl 1) (const PUnit 1) p)))")
    ;; Not for an indexed type (111).
    (ind-rejects env "(theorem bad () (pi ((p (IUnit Nat.zero)) (q (IUnit Nat.zero))) ((const Eq 1) (IUnit Nat.zero) p q))
                        (fun ((p (IUnit Nat.zero)) (q (IUnit Nat.zero))) ((const Eq.refl 1) (IUnit Nat.zero) p)))"
                 "type mismatch")
    ;; Not for a type with fields.
    (ind-rejects env "(theorem bad () (pi ((p Pt) (q Pt)) ((const Eq 1) Pt p q))
                        (fun ((p Pt) (q Pt)) ((const Eq.refl 1) Pt p)))" "type mismatch")))

(deftest iota-structure-eta-on-major ()
  (let ((env (struct-env)))
    ;; Pt.rec on a variable reduces through structure eta (075).
    (accepted-in env "(theorem t () (pi ((p Pt)) ((const Eq 1) Nat ((const Pt.rec 1) (fun ((q Pt)) Nat) (fun ((x Nat) (y Nat)) y) p) (proj Pt 1 p)))
                        (fun ((p Pt)) ((const Eq.refl 1) Nat (proj Pt 1 p))))")
    ;; Not for Acc, a recursive indexed type (125).
    (with-checking-context (env '())
      (let* ((h (fresh-local (nm "h") (ex "((const Acc 1) Nat (fun ((x Nat) (y Nat)) False) Nat.zero)")))
             (e (mk-app (ex "((const Acc.rec 1 1) Nat (fun ((x Nat) (y Nat)) False) (fun ((x Nat) (a ((const Acc 1) Nat (fun ((x Nat) (y Nat)) False) x))) Nat)
                               (fun ((x Nat) (h (pi ((y Nat)) (-> False ((const Acc 1) Nat (fun ((x Nat) (y Nat)) False) y)))) (ih (pi ((y Nat)) (-> False Nat)))) Nat.zero)
                               Nat.zero)") h)))
        (check (eq (const-name (get-app-fn (whnf e))) (nm "Acc.rec")))))))

(deftest r-prop-1-no-structure-eta-for-propositions ()
  ;; SOUNDNESS.md R-PROP-1: structure eta on the major premise is not used
  ;; for a proposition.  And.rec into Nat on a variable proof is stuck.
  (let ((env (struct-env)))
    (with-checking-context (env '())
      (let* ((h (fresh-local (nm "h") (ex "(And True True)")))
             (e (mk-app (ex "((const And.rec 1) True True (fun ((x (And True True))) Nat) (fun ((l True) (r True)) Nat.zero))") h)))
        (check (eq (const-name (get-app-fn (whnf e))) (nm "And.rec")))))
    ;; C-ETA-STRUCT is not used for a proposition either: with p : PD, the
    ;; expansion PD.mk (proj PD 0 p) would project data out of a proof.
    (with-checking-context (env '())
      (let ((p (fresh-local (nm "p") (ex "PD"))))
        (check (not (lean4lisp.kernel::eta-struct-p p (mk-app (ex "PD.mk") (ex "two")))))))))

(deftest proj-spine-congruence ()
  ;; OP-8: lazy structure comparison under bare and applied projections
  ;; (proj-congr-p / proj-congr?), plus structural C-PROJ fallback on axioms.
  (let* ((base-decls
           (append (decls *ind-nat*)
                   (decls *ind-eq*)
                   (decls
                    "(inductive () 0 ((Pt Type ((Pt.mk (-> Nat Nat Pt))))))
                     (inductive () 0 ((FnPair Type ((FnPair.mk (-> (-> Nat Nat) (-> Nat Nat) FnPair))))))
                     (axiom axPt () (-> Pt Pt))
                     (def add1 () (-> Nat Nat) (fun ((x Nat)) (Nat.succ x)))
                     (def idNat () (-> Nat Nat) (fun ((x Nat)) x))
                     (def tower () (-> Nat Nat)
                       (fun ((n Nat))
                         ((const Nat.rec 1) (fun ((k Nat)) Nat) Nat.zero
                                            (fun ((k Nat) (ih Nat)) (Nat.succ (Nat.succ ih))) n)))
                     (def s6 () Nat (tower (tower (tower (tower (Nat.succ (Nat.succ Nat.zero)))))))
                     (def gBase () (-> Nat FnPair)
                       (fun ((n Nat))
                         ((const Nat.rec 1) (fun ((k Nat)) FnPair) (FnPair.mk idNat add1)
                                            (fun ((k Nat) (ih FnPair)) (FnPair.mk add1 idNat)) n)))
                     (def gAlias () (-> Nat FnPair) (fun ((n Nat)) (gBase n)))"))))
    (dolist (eng '(:cl :kc))
      ;; 1. Fast applied projection congruence without evaluating s6 (kills proj-congr-disabled).
      (let* ((vs (check-all (append base-decls
                                    (decls "(theorem ok_app ()
                                              (pi ((x Nat))
                                                ((const Eq 1) Nat
                                                  ((proj FnPair 0 (gBase s6)) x)
                                                  ((proj FnPair 0 (gAlias s6)) x)))
                                              (fun ((x Nat)) ((const Eq.refl 1) Nat ((proj FnPair 0 (gBase s6)) x))))"))
                            :engine eng :fuel (if (eq eng :kc) 100000 120)))
             (v (car (last vs))))
        (check (eq (verdict-status v) :accepted) "~A ok_app: ~A" eng (verdict-message v)))
      ;; 2. Mismatched projection index rejected (kills proj-congr-ignores-index).
      (let* ((vs (check-all (append base-decls
                                    (decls "(theorem bad_idx ()
                                              (pi ((x Nat))
                                                ((const Eq 1) Nat
                                                  ((proj FnPair 0 (gBase Nat.zero)) x)
                                                  ((proj FnPair 1 (gAlias Nat.zero)) x)))
                                              (fun ((x Nat)) ((const Eq.refl 1) Nat ((proj FnPair 0 (gBase Nat.zero)) x))))"))
                            :engine eng))
             (v (car (last vs))))
        (check (eq (verdict-status v) :rejected) "~A bad_idx accepted" eng))
      ;; 3. Mismatched spine argument rejected (kills proj-congr-skips-args).
      (let* ((vs (check-all (append base-decls
                                    (decls "(theorem bad_arg ()
                                              (pi ((x Nat) (y Nat))
                                                ((const Eq 1) Nat
                                                  ((proj FnPair 0 (gBase s6)) x)
                                                  ((proj FnPair 0 (gAlias s6)) y)))
                                              (fun ((x Nat) (y Nat)) ((const Eq.refl 1) Nat ((proj FnPair 0 (gBase s6)) x))))"))
                            :engine eng))
             (v (car (last vs))))
        (check (eq (verdict-status v) :rejected) "~A bad_arg accepted" eng))
      ;; 4. Structural C-PROJ fallback when head is an axiom (delta-info = None, requires C-ETA-STRUCT inside defeq).
      (let* ((vs (check-all (append base-decls
                                    (decls "(theorem ok_struct_cproj ()
                                              (pi ((p Pt))
                                                ((const Eq 1) Nat
                                                  (proj Pt 0 (axPt p))
                                                  (proj Pt 0 (axPt (Pt.mk (proj Pt 0 p) (proj Pt 1 p))))))
                                              (fun ((p Pt)) ((const Eq.refl 1) Nat (proj Pt 0 (axPt p)))))"))
                            :engine eng))
             (v (car (last vs))))
        (check (eq (verdict-status v) :accepted) "~A ok_struct_cproj: ~A" eng (verdict-message v))))))
