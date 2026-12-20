;;;; quot.lisp -- the quotient constants (SPECIFICATION.md §7.6, design §10).
;;;;
;;;; The kernel does not trust a quotient declaration from the input.  The
;;;; four constants Quot, Quot.mk, Quot.lift and Quot.ind have fixed types,
;;;; which this file builds.  An input record must name one of them, with the
;;;; matching kind, and its type must be syntactically equal to the fixed type
;;;; (up to binder names and binder info, with the record's universe parameter
;;;; names).  Q-INIT also requires that Eq and Eq.refl exist with their exact
;;;; shape, because the type of Quot.lift uses Eq.  Quot.sound is an ordinary
;;;; axiom of the library.
;;;;
;;;; R-QUOT (reduce.lisp) fires only on constants of kind :QUOT that this file
;;;; added.

(in-package #:lean4lisp.kernel)

(defstruct (quot-decl (:constructor make-quot-decl (name level-params type kind))
                      (:copier nil))
  (name nil :type name :read-only t)
  (level-params nil :type list :read-only t)
  (type nil :type expr :read-only t)
  (kind nil :type (member :type :ctor :lift :ind) :read-only t))

(defrule-doc quot-init :kind :declaration
  :judgment "Eq, Eq.refl have their fixed shape;  prerequisite Quot/Quot.mk are genuine :quot constants;  name and kind agree;  T = the fixed type of the kind;  us; · ⊢ T : Sort s"
  :spec "SPEC §7.6 Q-INIT")

(defun %n (&rest parts)
  (let ((n (anonymous-name)))
    (dolist (p parts n) (setf n (name-str n p)))))

(defun quot-fixed-name (kind)
  (ecase kind
    (:type (%n "Quot")) (:ctor (%n "Quot" "mk")) (:lift (%n "Quot" "lift")) (:ind (%n "Quot" "ind"))))

(defun %rel-type (alpha)
  "α → α → Prop"
  (mk-pi (anonymous-name) alpha (mk-pi (anonymous-name) (lift alpha 1) (mk-sort (level-zero)))))

(defun quot-fixed-type (kind us &optional v32-p)
  "The fixed type of the quotient constant KIND, with universe parameter
names US (one name; two for :LIFT)."
  (let* ((u (mk-param (first us)))
         (alpha (fresh-local (%n "α") (mk-sort u)))
         (r (fresh-local (%n "r") (%rel-type alpha)))
         (quot (lambda (a rel) (mk-app* (mk-const (%n "Quot") (list u)) a rel))))
    (ecase kind
      (:type (%mk-pis (list alpha r)
                      (mk-sort (if v32-p (mk-max (level-of-nat 1) u) u))))
      (:ctor (let ((a (fresh-local (%n "a") alpha)))
               (%mk-pis (list alpha r a) (funcall quot alpha r))))
      (:lift (let* ((v (mk-param (second us)))
                    (beta (fresh-local (%n "β") (mk-sort v)))
                    (f (fresh-local (%n "f") (mk-pi (%n "a") alpha (lift beta 1))))
                    (a (fresh-local (%n "a") alpha))
                    (b (fresh-local (%n "b") alpha))
                    (h (fresh-local (%n "h")
                                    (%mk-pis (list a b)
                                             (mk-pi (anonymous-name) (mk-app* r a b)
                                                    (lift (mk-app* (mk-const (%n "Eq") (list v)) beta
                                                                   (mk-app f a) (mk-app f b))
                                                          1)))))
                    (q (fresh-local (%n "q") (funcall quot alpha r))))
               (%mk-pis (list alpha r beta f h q) beta)))
      (:ind (let* ((beta (fresh-local (%n "β") (mk-pi (%n "q") (funcall quot alpha r) (mk-sort (level-zero)))))
                   (a (fresh-local (%n "a") alpha))
                   (mk (fresh-local (%n "mk")
                                    (%mk-pis (list a) (mk-app beta (mk-app* (mk-const (%n "Quot" "mk") (list u))
                                                                            alpha r a)))))
                   (q (fresh-local (%n "q") (funcall quot alpha r))))
              (%mk-pis (list alpha r beta mk q) (mk-app beta q)))))))

(defun %check-eq-shape (env)
  "Eq.{w} : Π (α : Sort w) (a b : α), Prop, an inductive with 2 parameters,
1 index and the one constructor Eq.refl.{w} : Π (α : Sort w) (a : α), Eq α a a."
  (let ((eq (env-lookup env (%n "Eq")))
        (refl (env-lookup env (%n "Eq" "refl"))))
    (unless (and eq (eq (constant-kind eq) :inductive) (= (length (constant-level-params eq)) 1)
                 refl (eq (constant-kind refl) :constructor) (= (length (constant-level-params refl)) 1))
      (reject "quotients need Eq and Eq.refl as an inductive type and its constructor"))
    (let* ((iv (constant-extra eq))
           (w (mk-param (first (constant-level-params eq))))
           (alpha (fresh-local (%n "α") (mk-sort w)))
           (a (fresh-local (%n "a") alpha))
           (b (fresh-local (%n "b") alpha))
           (w2 (mk-param (first (constant-level-params refl))))
           (alpha2 (fresh-local (%n "α") (mk-sort w2)))
           (a2 (fresh-local (%n "a") alpha2)))
      (unless (and (= (inductive-val-num-params iv) 2) (= (inductive-val-num-indices iv) 1)
                   (equal (inductive-val-all iv) (list (%n "Eq")))
                   (equal (inductive-val-ctors iv) (list (%n "Eq" "refl")))
                   (expr-equal (constant-type eq) (%mk-pis (list alpha a b) (mk-sort (level-zero))))
                   (expr-equal (constant-type refl)
                               (%mk-pis (list alpha2 a2) (mk-app* (mk-const (%n "Eq") (list w2))
                                                                  alpha2 a2 a2))))
        (reject "Eq or Eq.refl does not have the shape that quotients need")))))

(defun %quot-has-kind-p (env name expected)
  (let ((info (env-lookup env name)))
    (and info (eq (constant-kind info) :quot) (eq (constant-extra info) expected))))

(defun %check-quot-prereqs (env kind)
  "Require genuine :QUOT provenance for prerequisite quotient constants
(R-QUOT-1): Quot (:TYPE) for Quot.mk/Quot.lift/Quot.ind, and Quot.mk (:CTOR)
for Quot.ind.  An ordinary definition named Quot must never satisfy Q-INIT."
  (ecase kind
    (:type t)
    ((:ctor :lift)
     (unless (%quot-has-kind-p env (%n "Quot") :type)
       (reject "quotient constant ~A requires genuine Quot primitive"
               (name-to-string (quot-fixed-name kind)))))
    (:ind
     (unless (and (%quot-has-kind-p env (%n "Quot") :type)
                  (%quot-has-kind-p env (%n "Quot" "mk") :ctor))
       (reject "Quot.ind requires genuine Quot and Quot.mk primitives")))))

(defun check-quot (env decl &key (fuel +default-fuel+))
  "Q-INIT.  Return the CONSTANT-INFO for the quotient constant DECL, or
signal a condition."
  (check-type decl quot-decl)
  (let ((name (quot-decl-name decl)) (us (quot-decl-level-params decl))
        (kind (quot-decl-kind decl))
        (*extensions-used* '()))
    (with-rule (decl-fresh)
      (when (env-lookup env name) (reject "constant ~A is already declared" (name-to-string name))))
    (with-rule (quot-init)
      (unless (eq name (quot-fixed-name kind))
        (reject "a quotient constant of kind ~(~A~) must be named ~A, not ~A"
                kind (name-to-string (quot-fixed-name kind)) (name-to-string name)))
      (unless (and (every #'name-p us)
                   (= (length us) (if (eq kind :lift) 2 1))
                   (= (length us) (length (remove-duplicates us :test #'eq))))
        (reject "wrong universe parameters for ~A" (name-to-string name)))
      (with-checking-context (env us :fuel fuel)
        (%check-eq-shape env)
        (%check-quot-prereqs env kind)
        (let* ((eq (env-lookup env (%n "Eq")))
               (v32-p (and eq (inductive-val-flags (constant-extra eq)))))
          (unless (expr-equal (quot-decl-type decl) (quot-fixed-type kind us v32-p))
            (reject "the type of ~A is not the fixed quotient type" (name-to-string name))))
        ;; The fixed type is well typed when the constants it uses exist
        ;; (Quot before Quot.mk, and so on); this checks that they do.
        (ensure-sort (infer-type (quot-decl-type decl)))))
    (%make-constant-info name :quot us (quot-decl-type decl) nil 0 nil
                         (%axioms-of env (list (quot-decl-type decl)) nil)
                         kind
                         (%extensions-of env (list (quot-decl-type decl)) *extensions-used*))))

(defun add-quot (env decl &key (fuel +default-fuel+))
  (let ((info (check-quot env decl :fuel fuel)))
    (%env-add env info)
    info))
