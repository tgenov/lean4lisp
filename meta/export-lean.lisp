;;;; meta/export-lean.lisp -- Phase 3: export KC semantics, kernel/*.kc AST,
;;;; and meta/theory/obligations.sexp to a deep embedding in Lean 4.
;;;;
;;;; See doc/design/meta.md §3 (Phase 3) and CORRECTNESS.md §6.4.
;;;; Zero TCB impact: this file is part of untrusted lean4lisp/meta.

(in-package #:lean4lisp.meta)

;;; ------------------------------------------------------------------
;;; Lean 4 identifier and string escaping

(defparameter *lean-reserved*
  '("def" "theorem" "lemma" "inductive" "structure" "class" "instance"
    "where" "match" "with" "let" "in" "if" "then" "else" "fun" "do"
    "namespace" "end" "open" "import" "variable" "universe" "axiom"
    "Type" "Prop" "Sort" "by" "sorry" "true" "false" "return" "for"))

(defun lean-ident (name)
  "Mangle a KC identifier or obligation ID into a valid Lean 4 identifier."
  (let ((raw (with-output-to-string (out)
               (loop for c across name
                     do (cond ((or (alpha-char-p c) (digit-char-p c) (char= c #\_))
                               (write-char c out))
                              ((char= c #\-) (write-char #\_ out))
                              ((char= c #\?) (write-string "_p" out))
                              ((char= c #\!) (write-string "_b" out))
                              ((char= c #\<) (write-string "_lt" out))
                              ((char= c #\>) (write-string "_gt" out))
                              ((char= c #\=) (write-string "_eq" out))
                              ((char= c #\+) (write-string "_add" out))
                              ((char= c #\*) (write-string "_mul" out))
                              (t (format out "_x~2,'0X" (char-code c))))))))
    (cond ((zerop (length raw)) "kc_empty")
          ((digit-char-p (char raw 0)) (concatenate 'string "kc_" raw))
          ((member raw *lean-reserved* :test #'string=)
           (concatenate 'string "kc_" raw))
          (t raw))))

(defun lean-string-lit (s)
  "Format Lisp string S as a Lean 4 string literal."
  (with-output-to-string (out)
    (write-char #\" out)
    (loop for c across s
          do (cond ((char= c #\\) (write-string "\\\\" out))
                   ((char= c #\") (write-string "\\\"" out))
                   ((char= c #\Newline) (write-string "\\n" out))
                   ((char= c #\Return) (write-string "\\r" out))
                   ((char= c #\Tab) (write-string "\\t" out))
                   (t (write-char c out))))
    (write-char #\" out)))

(defun lean-string-list (xs)
  (format nil "[~{~A~^, ~}]" (mapcar #'lean-string-lit xs)))

;;; ------------------------------------------------------------------
;;; KC core AST -> Lean 4 KC.Expr

(defun kc-ast->lean (node &optional stream)
  "Emit checked KC core AST NODE as a Lean 4 KC.Expr term."
  (if (null stream)
      (with-output-to-string (out) (kc-ast->lean node out))
      (ecase (car node)
        (:int
         (format stream "(Expr.int (~D))" (second node)))
        (:var
         (format stream "(Expr.var ~A)" (lean-string-lit (symbol-name (second node)))))
        (:con
         (format stream "(Expr.con ~A [" (lean-string-lit (symbol-name (second node))))
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:global
         (format stream "(Expr.global ~A [" (lean-string-lit (symbol-name (second node))))
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:prim
         (format stream "(Expr.prim ~A [" (lean-string-lit (symbol-name (second node))))
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:lam
         (format stream "(Expr.lam ~A "
                 (lean-string-list (mapcar #'symbol-name (second node))))
         (kc-ast->lean (third node) stream)
         (write-char #\) stream))
        (:call
         (write-string "(Expr.call " stream)
         (kc-ast->lean (second node) stream)
         (write-string " [" stream)
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:let
         (format stream "(Expr.letE ~A " (lean-string-lit (symbol-name (second node))))
         (kc-ast->lean (third node) stream)
         (write-char #\Space stream)
         (kc-ast->lean (fourth node) stream)
         (write-char #\) stream))
        (:abort
         (write-string "(Expr.abort " stream)
         (kc-ast->lean (second node) stream)
         (write-char #\Space stream)
         (kc-ast->lean (third node) stream)
         (write-char #\) stream))
        (:match
         (write-string "(Expr.matchE " stream)
         (kc-ast->lean (second node) stream)
         (write-string " [" stream)
         (loop for (cl . rest) on (cddr node)
               do (if (eq (car cl) :default)
                      (progn
                        (write-string "(Clause.default " stream)
                        (kc-ast->lean (second cl) stream)
                        (write-char #\) stream))
                      (progn
                        (format stream "(Clause.con ~A ~A "
                                (lean-string-lit (symbol-name (first cl)))
                                (lean-string-list (mapcar #'symbol-name (second cl))))
                        (kc-ast->lean (third cl) stream)
                        (write-char #\) stream)))
                  (when rest (write-string ", " stream)))
         (write-string "])" stream)))))

;;; ------------------------------------------------------------------
;;; Lean 4 KC big-step semantics preamble (doc/design/calculus.md §1-§4)

(defparameter *lean-kc-preamble*
  "-- Generated by lean4lisp/meta (Phase 3: KC -> Lean 4 deep embedding).
-- Semantics: doc/design/calculus.md §1-§4 (fuel-indexed big-step).
-- UNTRUSTED artifact: used for mechanising CORRECTNESS.md obligations.

namespace KC

mutual
  inductive Expr where
    | int    (n : Int)
    | var    (x : String)
    | con    (tag : String) (args : List Expr)
    | global (name : String) (args : List Expr)
    | prim   (op : String) (args : List Expr)
    | lam    (params : List String) (body : Expr)
    | call   (fn : Expr) (args : List Expr)
    | letE   (x : String) (e1 : Expr) (e2 : Expr)
    | abort  (tag : Expr) (payload : Expr)
    | matchE (scrut : Expr) (clauses : List Clause)
    deriving Repr

  inductive Clause where
    | con     (tag : String) (vars : List String) (body : Expr)
    | default (body : Expr)
    deriving Repr
end

inductive Val where
  | int     (n : Int)
  | con     (tag : String) (args : List Val)
  | closure (params : List String) (body : Expr) (env : List (String × Val))
  deriving Repr, Inhabited

abbrev Env := List (String × Val)

inductive Result where
  | val   (v : Val)
  | abort (tag : Val) (payload : Val)
  deriving Repr, Inhabited

structure FnDef where
  name   : String
  params : List String
  body   : Expr
  memo   : Bool := false
  deriving Repr

abbrev Prog := List FnDef

def lookupEnv (env : Env) (x : String) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupEnv rest x

def lookupProg (prog : Prog) (g : String) : Option FnDef :=
  match prog with
  | [] => none
  | d :: rest => if d.name == g then some d else lookupProg rest g

def boolVal (b : Bool) : Val :=
  Val.con (if b then \"True\" else \"False\") []

def typeError (payload : Val) : Result :=
  Result.abort (Val.con \"TypeError\" []) payload

def hasClosure : Val → Bool
  | Val.int _ => false
  | Val.closure _ _ _ => true
  | Val.con _ args => args.any hasClosure

partial def valEq : Val → Val → Option Bool
  | Val.int a, Val.int b => some (a == b)
  | Val.con t1 a1, Val.con t2 a2 =>
      if t1 != t2 || a1.length != a2.length then some false
      else
        let rec go : List Val → List Val → Option Bool
          | [], [] => some true
          | x :: xs, y :: ys =>
              match valEq x y with
              | some true => go xs ys
              | other => other
          | _, _ => some false
        go a1 a2
  | Val.closure _ _ _, _ => none
  | _, Val.closure _ _ _ => none
  | _, _ => some false

def evalPrim (op : String) (args : List Val) : Result :=
  match op, args with
  | \"+\", [Val.int a, Val.int b] => Result.val (Val.int (a + b))
  | \"-\", [Val.int a, Val.int b] => Result.val (Val.int (a - b))
  | \"*\", [Val.int a, Val.int b] => Result.val (Val.int (a * b))
  | \"div\", [Val.int a, Val.int b] =>
      if b == 0 then typeError (Val.int 0) else Result.val (Val.int (Int.ediv a b))
  | \"mod\", [Val.int a, Val.int b] =>
      if b == 0 then typeError (Val.int 0) else Result.val (Val.int (Int.emod a b))
  | \"<\", [Val.int a, Val.int b] => Result.val (boolVal (a < b))
  | \"=\", [Val.int a, Val.int b] => Result.val (boolVal (a == b))
  | \"int?\", [Val.int _] => Result.val (boolVal true)
  | \"int?\", [_] => Result.val (boolVal false)
  | \"equal\", [a, b] =>
      match valEq a b with
      | some eq => Result.val (boolVal eq)
      | none => typeError a
  | _, _ => typeError (Val.con \"Nil\" [])

/-- Fuel-indexed big-step evaluator (doc/design/calculus.md §4, C-9). -/
partial def eval (prog : Prog) (fuel : Nat) (env : Env) (e : Expr) : Result :=
  let rec evalList (env : Env) : List Expr → Except (Val × Val) (List Val)
    | [] => Except.ok []
    | a :: rest =>
        match eval prog fuel env a with
        | Result.abort t p => Except.error (t, p)
        | Result.val v =>
            match evalList env rest with
            | Except.error e => Except.error e
            | Except.ok vs => Except.ok (v :: vs)
  match e with
  | Expr.int n => Result.val (Val.int n)
  | Expr.var x =>
      match lookupEnv env x with
      | some v => Result.val v
      | none => typeError (Val.int 0)
  | Expr.con tag args =>
      match evalList env args with
      | Except.error (t, p) => Result.abort t p
      | Except.ok vs => Result.val (Val.con tag vs)
  | Expr.lam params body => Result.val (Val.closure params body env)
  | Expr.prim op args =>
      match evalList env args with
      | Except.error (t, p) => Result.abort t p
      | Except.ok vs => evalPrim op vs
  | Expr.global g args =>
      match evalList env args with
      | Except.error (t, p) => Result.abort t p
      | Except.ok vs =>
          match fuel with
          | 0 => Result.abort (Val.con \"OutOfFuel\" []) (Val.int 0)
          | fuel' + 1 =>
              match lookupProg prog g with
              | some d =>
                  if d.params.length == vs.length then
                    eval prog fuel' (List.zip d.params vs) d.body
                  else typeError (Val.int 0)
              | none => typeError (Val.int 0)
  | Expr.call fn args =>
      match eval prog fuel env fn with
      | Result.abort t p => Result.abort t p
      | Result.val fv =>
          match evalList env args with
          | Except.error (t, p) => Result.abort t p
          | Except.ok vs =>
              match fv with
              | Val.closure params body cenv =>
                  if params.length == vs.length then
                    match fuel with
                    | 0 => Result.abort (Val.con \"OutOfFuel\" []) (Val.int 0)
                    | fuel' + 1 => eval prog fuel' (List.zip params vs ++ cenv) body
                  else typeError fv
              | _ => typeError fv
  | Expr.letE x e1 e2 =>
      match eval prog fuel env e1 with
      | Result.abort t p => Result.abort t p
      | Result.val v => eval prog fuel ((x, v) :: env) e2
  | Expr.abort te pe =>
      match eval prog fuel env te with
      | Result.abort t p => Result.abort t p
      | Result.val tv =>
          match eval prog fuel env pe with
          | Result.abort t p => Result.abort t p
          | Result.val pv => Result.abort tv pv
  | Expr.matchE scrut clauses =>
      match eval prog fuel env scrut with
      | Result.abort t p => Result.abort t p
      | Result.val v =>
          let rec tryClauses : List Clause → Result
            | [] => Result.abort (Val.con \"MatchFailure\" []) v
            | Clause.default body :: _ => eval prog fuel env body
            | Clause.con tag vars body :: rest =>
                match v with
                | Val.con vtag vargs =>
                    if vtag == tag && vargs.length == vars.length then
                      eval prog fuel (List.zip vars vargs ++ env) body
                    else tryClauses rest
                | _ => tryClauses rest
          tryClauses clauses

def runGlobal (prog : Prog) (fuel : Nat) (g : String) (args : List Val) : Result :=
  match fuel with
  | 0 => Result.abort (Val.con \"OutOfFuel\" []) (Val.int 0)
  | fuel' + 1 =>
      match lookupProg prog g with
      | some d =>
          if d.params.length == args.length then
            eval prog fuel' (List.zip d.params args) d.body
          else typeError (Val.int 0)
      | none => typeError (Val.int 0)

end KC
")

;;; ------------------------------------------------------------------
;;; Full model -> Lean 4 exporter

(defun export-model->lean (model &key files stream)
  "Export MODEL (KC semantics + KC functions + matching obligations) to Lean 4.
If FILES is non-nil (list of file basenames like '(\"name.kc\" \"level.kc\")),
export only functions from those files and obligations whose functions are
all included.  If STREAM is NIL, returns a string."
  (if (null stream)
      (with-output-to-string (out)
        (export-model->lean model :files files :stream out))
      (let* ((fns (meta-model-functions model))
             (selected '())
             (selected-ht (make-hash-table :test 'equal)))
        (maphash (lambda (name info)
                   (when (or (null files)
                             (member (fn-info-file info) files :test #'string=))
                     (push info selected)
                     (setf (gethash name selected-ht) t)))
                 fns)
        (setf selected (sort selected #'string< :key #'fn-info-name))

        ;; 1. KC semantics preamble
        (write-string *lean-kc-preamble* stream)
        (terpri stream)

        ;; 2. Exported KC function definitions
        (format stream "namespace Lean4Lisp.Kernel~%~%open KC~%~%")
        (dolist (info selected)
          (let ((lid (lean-ident (fn-info-name info))))
            (format stream "/-- ~A (~A) -/~%" (fn-info-name info) (fn-info-file info))
            (format stream "def fn_~A : FnDef :=~%" lid)
            (format stream "  { name := ~A~%" (lean-string-lit (fn-info-name info)))
            (format stream "  , params := ~A~%" (lean-string-list (fn-info-params info)))
            (format stream "  , memo := ~A~%" (if (fn-info-memo-p info) "true" "false"))
            (format stream "  , body := ")
            (kc-ast->lean (fn-info-body info) stream)
            (format stream " }~%~%")))

        ;; 3. Bundled program list
        (format stream "def prog : Prog := [~%")
        (loop for (info . rest) on selected
              do (format stream "  fn_~A~A~%"
                         (lean-ident (fn-info-name info))
                         (if rest "," "")))
        (format stream "]~%~%end Lean4Lisp.Kernel~%~%")

        ;; 4. Exported obligation stubs from meta/theory/obligations.sexp
        (format stream "namespace Lean4Lisp.Obligations~%~%open KC Lean4Lisp.Kernel~%~%")
        (dolist (ob (meta-model-obligations model))
          (when (every (lambda (f) (gethash f selected-ht)) (obligation-functions ob))
            (let ((oid (lean-ident (obligation-id ob))))
              (format stream "/-- Obligation ~A [~A]: ~A~%"
                      (obligation-id ob)
                      (string-downcase (symbol-name (obligation-status ob)))
                      (obligation-doc ob))
              (when (obligation-proof ob)
                (format stream "    Prose proof: ~A~%" (obligation-proof ob)))
              (format stream "    Functions: ~{~A~^, ~}~%" (obligation-functions ob))
              (when (obligation-depends ob)
                (format stream "    Depends: ~{~A~^, ~}~%" (obligation-depends ob)))
              (format stream "-/~%")
              (format stream "structure ~A_Spec : Prop where~%" oid)
              (format stream "  statement : True -- replace with formal postcondition~%~%"))))
        (format stream "end Lean4Lisp.Obligations~%"))))
