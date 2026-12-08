# KC: the Kernel Calculus

Status: normative design, 2026-12-01. It supersedes the "kernel in Common Lisp" approach for the *trusted* path (ARCHITECTURE.md ADR-015).

## 0. Purpose

The canonical Lean4Lisp kernel is a KC program. KC is the smallest calculus we found that keeps the kernel readable.

A reader who wants to trust an ACCEPTED verdict must understand three things:

1. the KC semantics in this document (about two pages of rules);
2. the kernel written in KC;
3. one reference interpreter that implements these rules.

No Common Lisp knowledge is needed for this. The SBCL compiler for KC is an accelerator. Trust never depends on it (§8).

Design criteria, in this order: logical transparency, human auditability, foundational minimality. We do not minimise the primitive count at the cost of readability. For example, we keep closures because they shorten the kernel more than they lengthen the semantics.

## 1. Values

```
v ::= n                      integer (unbounded, mathematical ℤ)
    | ⟨C v₁ … vₖ⟩            constructed value: constructor C applied to k values
    | ⟨λ x₁…xₖ. e, ρ⟩        closure
ρ ::= finite map from variables to values
```

There is no mutation. Every value is immutable, and there is no identity distinct from structure.

## 2. Syntax

```
program  ::= decl*
decl     ::= (data T (C f₁ … fₖ) …)        a datatype; every constructor name is global and unique
           | (define (g x₁ … xₖ) e)         a global function; may be recursive
           | (define-memo (g x₁ … xₖ) e)    the same meaning as define; see §8 and ADR-016
e ::= x                                    variable
    | n                                    integer literal
    | (C e₁ … eₖ)                          construction (arity k checked statically)
    | (g e₁ … eₖ)                          call of a global function or primitive
    | (lambda (x₁ … xₖ) e)                 closure
    | (call e e₁ … eₖ)                     application of a closure
    | (let x e₁ e₂)                        local binding
    | (match e clause₁ … clauseₘ)          case analysis
    | (abort e₁ e₂)                        abnormal end: tag e₁, payload e₂
clause ::= ((C x₁ … xₖ) e)                 pattern: a constructor with distinct variables
         | (_ e)                           default
```

**Built-in data.** These are ordinary `data` declarations that every program includes:

```
(data Bool (False) (True))
(data List (Nil) (Cons head tail))
```

**Derived forms (sugar).** Each is expanded before evaluation, by these rules and nothing else:

```
(if c a b)                 ≡ (match c ((True) a) ((False) b))
(let* ((x e) rest…) b)     ≡ (let x e (let* (rest…) b));  (let* () b) ≡ b
(and a b)                  ≡ (if a b (False))
(or a b)                   ≡ (if a (True) b)
(cond (c₁ e₁) … (else eₙ)) ≡ (if c₁ e₁ (cond …));  (cond (else e)) ≡ e
(list e₁ … eₖ)             ≡ (Cons e₁ (… (Cons eₖ (Nil))))
"text"                     ≡ (list c₁ … cₖ), the Unicode code points of text
```

**Static well-formedness** (checked once, before evaluation):

- every variable is bound;
- a global function name or primitive occurs only in call position `(g …)`. It is never a value. Write `(lambda (x) (g x))` to pass it.
- every constructor and global function exists and is used with its declared arity;
- the pattern variables of a clause are distinct;
- no name is declared twice.

A program that fails these checks does not run.

## 3. Primitives

All primitives are total functions on integers, except where marked. A primitive applied to a non-integer argument *aborts* with tag `(TypeError)`.

| Primitive | Meaning |
|---|---|
| `(+ a b)`, `(- a b)`, `(* a b)` | integer arithmetic in ℤ |
| `(div a b)`, `(mod a b)` | floor division and remainder; b = 0 aborts with `(TypeError)` |
| `(< a b)`, `(= a b)` | comparison; result `(True)` or `(False)` |
| `(equal a b)` | structural equality of two values with no closures inside; a closure aborts with `(TypeError)` |
| `(int? v)` | `(True)` iff v is an integer |

Integers cannot be matched by patterns. Test them with `=` and `<`.

**Kernel obligation (primitive cost).** Fuel counts calls, not primitive work. The cost of `*` on large integers is not bounded by fuel. So the kernel must guard the size of every operand that can grow without limit, before it calls the operation:

- Nat-literal multiplication, power and shift;
- the arena tests `nat-shift-huge` and `pow` exhaustion.

Above the guard the kernel aborts with `(Unsupported)`. The guard is `natop-guard?` in `kernel/literal.kc` (the bounds of SPECIFICATION.md §5.3). It needs the bit length of an operand; `bit-length` computes it with repeated squaring (about 2 log₂ L multiplications and divisions for L bits), never bit by bit.

Bitwise and other Nat-literal operations (land, lor, xor, shifts, gcd, pow) are not primitives. The kernel defines them in KC from the primitives above (`kernel/literal.kc`: `bitwise` by divide and conquer on the high and low halves, `nat-gcd`, `nat-pow` by square and multiply). The accelerator may implement them natively under §8; today it does not.

## 4. Big-step semantics

Judgment: `ρ ⊢ e ⇓ r`, where the result `r ::= v | abort(t, p)`.

Evaluation is strict and left to right. Every rule below has an implicit companion: if a premise yields `abort(t,p)`, the conclusion yields the same `abort(t,p)` and no later premise is evaluated.

```
                                   (VAR)  ρ(x) = v  ⟹  ρ ⊢ x ⇓ v
                                   (INT)  ρ ⊢ n ⇓ n
(CON)   ρ ⊢ eᵢ ⇓ vᵢ (i = 1…k)            ⟹  ρ ⊢ (C e₁…eₖ) ⇓ ⟨C v₁…vₖ⟩
(LAM)                                       ρ ⊢ (lambda (x̄) e) ⇓ ⟨λx̄. e, ρ⟩
(CALL)  ρ ⊢ e ⇓ ⟨λx₁…xₖ. b, ρ'⟩,  ρ ⊢ eᵢ ⇓ vᵢ,  ρ'[xᵢ ↦ vᵢ] ⊢ b ⇓ r
                                         ⟹  ρ ⊢ (call e e₁…eₖ) ⇓ r
(CALLERR) ρ ⊢ e ⇓ v, v is not a closure with exactly k parameters,  ρ ⊢ eᵢ ⇓ vᵢ
                                         ⟹  ρ ⊢ (call e e₁…eₖ) ⇓ abort((TypeError), v)
(GLOBAL) (define (g x₁…xₖ) b) ∈ program,  ρ ⊢ eᵢ ⇓ vᵢ,  [xᵢ ↦ vᵢ] ⊢ b ⇓ r
                                         ⟹  ρ ⊢ (g e₁…eₖ) ⇓ r
(PRIM)  ρ ⊢ eᵢ ⇓ vᵢ,  prim(v₁…vₖ) = r    ⟹  ρ ⊢ (prim e₁…eₖ) ⇓ r
(LET)   ρ ⊢ e₁ ⇓ v,  ρ[x ↦ v] ⊢ e₂ ⇓ r   ⟹  ρ ⊢ (let x e₁ e₂) ⇓ r
(MATCH) ρ ⊢ e ⇓ v,  the first clause that matches v is chosen, and
        ρ[bindings] ⊢ body ⇓ r            ⟹  ρ ⊢ (match e …) ⇓ r
        A clause ((C x₁…xₖ) b) matches ⟨C v₁…vₖ⟩ with bindings xᵢ ↦ vᵢ.
        A clause (_ b) matches every value, with no bindings.
(NOMATCH) no clause matches v              ⟹  ρ ⊢ (match e …) ⇓ abort((MatchFailure), v)
(ABORT) ρ ⊢ e₁ ⇓ t,  ρ ⊢ e₂ ⇓ p           ⟹  ρ ⊢ (abort e₁ e₂) ⇓ abort(t, p)
```

**Properties** (by inspection of the rules):

- **Determinism.** Each expression form has exactly one applicable rule. Clause choice is "first match".
- **No side effects.** No rule changes any state.

**Resource bound.** A run has a fuel n. Each GLOBAL and CALL step consumes one unit. When fuel reaches 0, the result is `abort((OutOfFuel), 0)`. The fuel is the only part of the semantics that does not appear in the rules above.

Justification of "fuel only changes a result into OutOfFuel":

- The fuelled judgment uses the same rules, plus a side condition that the remaining fuel is positive at each GLOBAL or CALL step.
- So a fuelled derivation that does not hit 0 is a derivation of the unfuelled rules, with the same result.
- A derivation that hits 0 has the result `OutOfFuel` by definition.
- Fuel never selects a different rule, because no rule inspects it.

The amount of fuel that a strategy consumes can differ between interpreters (for example, a memo hit costs one unit). So OutOfFuel can occur on one path and not on the other. A *value* result can never differ.

## 5. Kernel interface

The kernel is a KC program with one entry point:

```
(check-declaration env decl)  ⇓  ⟨Ok env'⟩ | abort(tag, payload)
```

- `env` and `decl` are KC values. Their encoding is defined in `kernel/encoding.md` (names, levels, expressions, declarations as constructed values). `env` = `(Env tree mode)` carries the trust mode of the accelerated Nat operations (SPECIFICATION.md §5.3; encoding.md §5). The driver sets the mode for each declaration.
- `tag` is one of `(Reject)`, `(Malformed)`, `(Unsupported)`, `(OutOfFuel)`, `(MatchFailure)`, `(TypeError)`, `(NeedExtension)`.
- `(NeedExtension)` occurs only in the mode `(NatAssume allowed)`: an unvalidated operation is needed and its extension ID (the payload) is not in `allowed`. The driver runs the check again with the ID added (encoding.md §5). It is not a verdict; if it reached the verdict layer, it would map to UNKNOWN [internal].

The driver (the verdict layer) calls the entry point once per declaration and threads env. The verdict mapping:

| Result | Verdict |
|---|---|
| `⟨Ok env'⟩` | ACCEPTED (subject to the axiom policy) |
| `Reject` | REJECTED, category kernel-rule |
| `Malformed` | REJECTED, category malformed |
| `Unsupported` | UNKNOWN, category unsupported |
| `OutOfFuel` | UNKNOWN, category resource |
| `MatchFailure`, `TypeError` | UNKNOWN, category internal (a kernel bug) |

## 6. Encoding obligations of the kernel

The kernel must not rely on host facts that the semantics does not give:

- Fresh local variables are de Bruijn **levels** (the context depth), not counters. This makes the kernel deterministic and pure.
- The environment is a KC data structure: a balanced search tree keyed by name order.
- Names are values `(Anon)`, `(Str prefix codepoints)`, `(Num prefix n)`. Name equality is `equal`.

## 7. Reference interpreter

The reference interpreter is a direct transcription of §2–§4:

- an explicit-stack machine (CEK style: Control, Environment, Kontinuation), so that host recursion depth never limits the kernel;
- environments are association lists;
- one static-check pass that implements the well-formedness conditions.

**Correspondence argument (machine to rules).** Each rule of §4 with premises p₁…pₙ becomes a sequence of machine transitions:

- push a continuation frame "evaluate p₂…pₙ, then conclude";
- evaluate p₁;
- on return, pop the frame and continue.

An abort result discards every frame. That matches the implicit abort companion of each rule. The header of each reference interpreter lists, for each rule, its transition. This is the standard equivalence of big-step semantics and a CEK machine (each derivation tree is a machine trace read in post-order).

**Allowed strategies.** A reference interpreter may also hash-cons values and memoise `define-memo` functions, because both are semantically invisible. Each such strategy must be ≤ 50 lines and documented in its header.

Two independent reference interpreters are planned:

| Interpreter | Purpose |
|---|---|
| `kc/ref/interp.lisp` | in a small subset of Common Lisp (no macros, no CLOS, no conditions except at the top) |
| `kc/ref/interp.py` | in Python 3 with the standard library only; shows that the kernel does not depend on Lisp |

Each must stay small enough to read in one sitting: ≤ 460 lines including comments, and ≤ 50 lines for the strategy part, counted between its start and end marker lines. `test/test-tcb.lisp` enforces both limits and checks that the header of each file states the measured counts.

**Budget history.** The first target was ≤ 400 lines. The M3 port took the files to 491 (Lisp) and 512 (Python) lines. A simplification pass then took them to 430 and 455 lines and kept every check:
- one hand-written reader (Lisp) or one token expression (Python) for C-1;
- one post-order walk for S-1;
- a table for the integer primitives;
- the printer of §11 also prints results.

The strategy part went from 69 and 74 lines to 50 in each file. We cannot reach 400 lines without one of these:
- removing a check;
- removing the header text that §7 requires;
- removing nearly all blank lines between definitions.

Measured lines per part, after the pass:

| Part | interp.lisp | interp.py |
|---|---|---|
| header: correspondence (§7) | 23 | 25 |
| header: strategy text (§7) | 10 | 11 |
| header: other (parts, size, values) | 16 | 14 |
| package or imports, constants, value types | 14 | 29 |
| (a) reader, C-1 | 44 | 33 |
| (b) desugaring | 40 | 40 |
| (c) static check, §2 and §10 | 98 | 94 |
| (d) machine, entry call | 73 | 75 |
| (e) primitives | 31 | 33 |
| (f) printer, run boundary | 29 | 15 |
| (g) strategies, with markers | 52 | 52 |
| (h) command line | (in `src/shell/cli.lisp`) | 34 |
| total | 430 | 455 |

- Python with no blank lines at all would still have 417 lines. Its command line (34 lines) has no equivalent in the Lisp file.
- The Lisp file has 30 blank lines. To reach 400, it must lose nearly all of them, or lose code that the checks need.

So the budget is now 460 lines for each file, and 50 lines for each strategy part.

**JSON step (ADR-024).** Each interpreter also contains the JSON step of C-14, in a part (i) between a start and an end marker line. Part (i) is input translation, not evaluation: it implements no rule of §4. Its size is counted separately, so that it cannot hide inside the evaluator budget:
- the file without part (i) and its two marker lines: at most 460 lines;
- part (i), between its markers: at most 90 lines.

Measured on 2026-12-01: part (i) has 88 lines in interp.lisp (it decodes UTF-8 by hand, so it does not depend on the host decoder) and 55 in interp.py (it uses the strict UTF-8 decoder of the standard library and one token expression). Without part (i) the files have 432 and 460 lines (interp.lisp: 437 since ADR-038, WP-CERTIFY). We did not put the step into a separate file: the Python file must run with `python3 -I`, which does not import modules from its directory. `test/test-tcb.lisp` enforces both limits and the counts in each header.

## 8. Accelerated path and equivalence

`kc/compile.lisp` translates a KC program into Common Lisp. The translation is compositional: one translation rule per syntax form, listed in its header.

Then SBCL compiles the result. The translator may:

- represent constructed values as CL structs or vectors, and hash-cons them;
- implement the bitwise and Nat helper functions natively, if the KC definition is kept next to the native version and a property test checks their agreement;
- memoise a function declared with `define-memo`. This is transparent because KC functions are pure.

**Memo rule (ADR-016).** The memo key is the *complete* argument tuple, compared with structural equality (`equal`), never with host object identity. Context information (for example, the de Bruijn depth) is an argument, so it is always part of the key. This rule excludes, by construction, the arena bug class `open-term-cache-context` for every context that the kernel program passes. Since ADR-036 the kernel program passes to its judgment functions (`infer-in`, `whnf-core-in`, `whnf-in`, `defeq-in`) the context cut to the locals that the term can reach (`scope-truncate`, kernel/encoding.md §6). That cut is part of the kernel program, not of the interpreter, so the memo rule still holds unchanged on all three paths; that the cut keeps every local the judgment reads is the kernel obligation O-STR-1 (CORRECTNESS.md; SOUNDNESS.md R-KC-9).

How we establish equivalence between strategies:

1. **Correspondence by construction.** The translation rules match §4 one to one. The rule table is part of the audit.
2. **Differential testing.** Every test input, generated term and corpus file runs through the reference interpreter and the accelerated path. Results must be identical: the same value, or the same abort tag. A run that ends in `OutOfFuel` on one side is excluded from the comparison and counted.
3. **Certification.** `lean4lisp check --certify` re-runs every ACCEPTED declaration on the reference interpreter. A proof is trusted on the basis of the reference run alone. The accelerated path only finds the answer quickly.

## 9. Transitive trusted computing base

For the certified path, the trust chain is:

1. the mathematical rules (SPECIFICATION.md);
2. the KC kernel source (`kernel/*.kc`);
3. the KC semantics (this document, §1–§4);
4. one reference interpreter;
5. its host: the language runtime's integer arithmetic, recursion and memory, the operating system and the hardware;
6. the input translation:
   - (a) JSON text → KC value: the JSON step of C-14, a fixed mapping that each interpreter implements in its part (i) (assumption A-JSON, CORRECTNESS.md §5);
   - (b) index resolution and record validation, written in KC (`kernel/export.kc`, SPECIFICATION.md §8.7, ADR-024);
   - (c) the driver `src/shell/kc-driver.lisp`, which passes the values between the runs unchanged (read-header, read-lines on chunks of lines, read-items, then one check-declaration per item). It runs the JSON step on the bytes of one chunk of lines at a time; each chunk ends just after a byte 10 or at the end of the file, so the line values of the chunks, in order, are the line values of the file (ADR-038).

   The Common Lisp reader (`src/shell/json.lisp`, `src/shell/export.lisp`) and `src/shell/kc-bridge.lisp` are not in this chain any more. They are the differential oracle of (a) and (b), and the default reader of the engine run (`--reader cl`). SOUNDNESS.md §2.4.

Not trusted: the KC compiler, SBCL's optimiser, the Common Lisp prototype kernel (`src/kernel`, now a differential oracle), and the tests.

`make tcb-size` reports items 2, 4 (with its part (i)) and 6 (c) in lines.

## 10. Clarifications

The first implementation of the two reference interpreters found these gaps in §1–§9. Each decision is the conservative choice: it rejects a program or fixes one result, so that all interpreters agree. Every interpreter must implement them.

**C-1 Lexical syntax.** A KC source file is UTF-8 text. It contains only these tokens:

- `(` and `)`;
- an integer: `-?[0-9]+` (an optional minus sign, then decimal digits);
- a symbol: one or more characters from `A–Z a–z 0–9 _ ! ? * < > = + -`, that does not start with a digit and does not start with `-` or `+` followed by a digit;
- a string: `"`, then characters, then `"`. Inside a string, the only escapes are `\"` and `\\`. A newline is allowed.
- whitespace, and comments from `;` to the end of the line.

Every other character outside strings and comments (for example `.`, `'`, `` ` ``, `,`, `#`, `|`, `:`, `/`, `\`) is a read error. Symbols are case-sensitive. A token that starts like an integer but is not one (for example `1a`, `+5`) is a read error.

**C-2 Built-in fault data.** Every program includes `(data Fault (TypeError) (MatchFailure) (OutOfFuel))`, in addition to `Bool` and `List`. The machine builds these tags. A program can use them like other constructors.

**C-3 One namespace.** Type names, constructor names, global function names, primitive names and the keywords below share one namespace. No name is declared twice in it. Keywords: `data define define-memo lambda call let match abort if let* and or cond else list _`.

**C-4 Variables.** A variable (a parameter of `define` or `lambda`, a `let` variable, a pattern variable) must be a symbol that is not in the namespace of C-3. So `_` is never a variable. The parameters of one `define` or `lambda` must be distinct. A local variable can shadow an outer local variable.

**C-5 Heads.** The head of every compound expression must be a keyword, a constructor, a global function or a primitive. A variable in head position is an error; use `call`. A bare constructor name (for example `Nil` instead of `(Nil)`) is an unbound variable, so it is an error. `()` is not an expression.

**C-6 Sugar arity.** `if` takes 3 arguments, `and` and `or` take exactly 2, `let` takes 3 with a symbol first. `cond` must have at least one clause, and its last clause must be `(else e)`. `else` is not allowed in another position. `list` takes 0 or more arguments. A `match` can have 0 clauses (then it always aborts `MatchFailure`). A clause after a default clause is allowed; it never matches. In `(data T (C f₁…fₖ) …)`, the field names are documentation only. They must be distinct symbols, and a data declaration must have at least one constructor.

**C-7 Payloads.** A primitive aborts with tag `(TypeError)` and payload the list of its argument values, `(list v₁ … vₖ)`. This includes `div` and `mod` with b = 0, and `equal` on a closure.

**C-8 equal.** `(equal a b)` first scans both a and b completely. If either contains a closure at any depth, the result is `abort((TypeError), (list a b))`. Otherwise, the result is `(True)` if a and b are the same value, and `(False)` if not. An integer is never equal to a constructed value.

**C-9 Fuel accounting.** A run with fuel n can do exactly n GLOBAL and CALL steps. The step is charged after all arguments are evaluated (so an abort in an argument comes first) and before the body is entered. When a step is due and the remaining fuel is 0, the result is `abort((OutOfFuel), 0)`. For `call`, the machine first checks the closure and its arity (CALLERR). CALLERR does not consume fuel. The entry call of a run is a GLOBAL step, so it consumes 1 unit. The default fuel is 10 000 000 000 (10^10; 10^9 before ADR-034), the default CL fuel 10^8 times `*kc-fuel-per-cl-tick*` (100).

**C-10 Entry call.** A run calls one global function g with argument values. If g is not a global function (or it is a primitive), or the number of arguments is not its arity, the run is rejected before evaluation, in the same way as a program that fails the static check.

**C-11 Argument syntax.** An argument value is written as a closed expression that contains only integers, constructions, `list` and string literals. It obeys the static checks. The printed form of §11 (without closures) is always valid argument syntax.

**C-12 Depth.** The evaluation machine, the printer, `equal` and the closure scan must not use host recursion whose depth grows with the size of a value or the depth of a KC call. The reader, the desugaring and the static check may recurse on the nesting depth of the source text.

**C-13 define-memo.** `define-memo` has exactly the meaning of `define` (§4). All three paths implement the strategies of ADR-016 with the same observable behaviour, so that their fuel use is the same (the compiled path has its own implementation, `kc/strategy.lisp`, ADR-030):
- S-1 hash-consing: a constructed value gets a canonical node when it is built (best effort; `equal` still compares structurally, but it skips a pair of identical nodes, and the closure scan of C-8 reads a flag stored per node). The hash and the flag of the nodes of a run's value are kept for later runs, so a value that the driver passes on (an environment, a reader state) is not walked again (ADR-035 for the compiled path, ADR-038 for `interp.lisp`);
- S-2 memoisation: a call of a `define-memo` function whose arguments contain no closure looks up the complete argument tuple, compared with `equal`, in a table that lives for one run and is emptied when it holds 2 000 000 entries (a memory bound; 500 000 before ADR-029). A hit consumes the one fuel unit of the GLOBAL step and skips the body. A miss evaluates the body and stores its value; an abort is never stored.

So fuel counts the GLOBAL and CALL steps that the memo table did not skip. Only the S-2 hit or miss of each call decides fuel: that is, which argument tuples were stored since the table was last emptied, with one counter of stores for all functions. S-1, its hash values and its memory bound are not observable. A value result is the same as without the strategies (§4, "fuel only changes a result into OutOfFuel").

**C-14 JSON step (ADR-024).** An interpreter can give a run one more argument: the *line values* of a file of bytes. This is the only input translation of the certified path; it knows nothing of the export format. The line values are defined exactly as follows. Every interpreter must give the same value for the same bytes.

1. *Lines.* The bytes are split at each byte 10 (LF). If the last byte is 10, no empty line follows it. A file of 0 bytes has no line. The result is the KC list of the values of the lines, in order.
2. *UTF-8.* The bytes of a line must be strict UTF-8 (RFC 3629): no overlong form, no encoded surrogate (U+D800 … U+DFFF), no code point above U+10FFFF, no cut sequence. Otherwise the value of the line is `(JBad)`.
3. *Grammar.* The code points of the line must be exactly one JSON value (RFC 8259), with optional whitespace (space, tab, LF, CR) before and after it, and these restrictions:
   - a number is `-?(0|[1-9][0-9]*)` with ASCII digits only: no fraction and no exponent. `-0` is 0;
   - in a string, a code point below U+0020 is not allowed; the escapes are `\" \\ \/ \b \f \n \r \t` and `\uXXXX` (four hex digits, either case). A `\u` escape of a high surrogate (D800 … DBFF) must be followed at once by a `\u` escape of a low surrogate (DC00 … DFFF); the pair gives one code point. Any other surrogate escape is not allowed;
   - a value may have at most 512 enclosing arrays and objects. The value of the line has 0; an element of an array or object with k has k + 1. An empty array or object at 512 is allowed.
   If the line does not satisfy this, its value is `(JBad)`. A BOM is not whitespace, so a line that starts with one is `(JBad)`.
4. *Values.* `null` → `(JNull)`, `true` → `(JTrue)`, `false` → `(JFalse)`, a number → `(JInt n)`, a string → `(JStr cs)` with cs the list of its code points (escapes decoded), an array → `(JArr vs)` with vs the list of the values of its elements, an object → `(JObj fs)` with fs the list of `(JField key value)`, one per member, in file order, key the code points of the key. Two members with equal keys both stay: the step does not compare keys (`kernel/export.kc` rejects them, RD-13).

`kernel/export.kc` declares these constructors (`data Json`, `data JsonField`). The reference interpreter in Lisp provides the step as `kc-json-lines` (and `kc-run-text … :json PATH`); the Python one as the option `--json-file PATH`. `make kc-diff` and `test/test-kc-reader.lisp` compare the two with byte-level cases. Assumption A-JSON (CORRECTNESS.md §5) is that this step is implemented correctly.

## 11. Canonical result format

All interpreters print a result in one textual format, so that results can be compared byte for byte.

```
result  ::= (value V) | (abort V V) | (static-error)
V       ::= n                 decimal integer, "-" before a negative number, no "+", no leading zeros
          | (C)               nullary constructed value
          | (C V₁ … Vₖ)       constructed value
          | #<closure k>      closure with k parameters
```

- C is the constructor name, exactly as in the source.
- One space separates items. There is no other whitespace. The output ends with one newline.
- Lists print as `(Cons V (Cons … (Nil)))`. The printer never uses `list` or string sugar.
- `(static-error)` means that the run did not start: a read error, a desugaring error, a static-check error, or a bad entry call (C-10). The interpreters can print a message on standard error. The message is not part of the result.
