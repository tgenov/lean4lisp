# O-READ-1: soundness of the KC export reader

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_READ_1.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligation O-READ-1 of `CORRECTNESS.md`.
Code: `kernel/export.kc` (all 62 functions), using `tree-insert` and `tree-lookup` from `kernel/env.kc` (O-ENV-1), `distinct?`, `append`, `reverse`, `reverse-onto`, `position`, `position-from` from `kernel/name.kc`, `length`, `member?`, `adjoin` from `kernel/level.kc`, `take`, `drop` from `kernel/expr.kc`, `nth` from `kernel/context.kc`, `nat-pow` from `kernel/literal.kc`, and `rec-name`, `int-digits` from `kernel/inductive.kc`.
Specification: `SPECIFICATION.md §8.7` (RD-1 … RD-13, M-1 … M-7) and `kernel/encoding.md §9`.
Assumptions used: A-JSON (`CORRECTNESS.md §5`, `doc/design/calculus.md §10 C-14`), A-HOST, O-INT-1, and O-ENV-1 (`doc/proofs/O-ENV.md`).

Note on aborts: by `CORRECTNESS.md §1`, claims on returned values hold for terminating non-aborting runs. `OutOfFuel` never returns `(Items …)` and never produces ACCEPTED.

---

## 1. Statement (O-READ-1)

Let `lines` be the list of `Json` values produced by the JSON step (C-14, assumption A-JSON) for the bytes of an export file.

1. **Reader soundness.** If `(read-export lines)` returns `(Items items)`, then:
   - the file satisfies RD-1 … RD-13 (`SPECIFICATION.md §8.7`);
   - `items` is the list of `InputItem` values constructed by M-1 … M-7 for the declaration records of the file, in file order (`SPECIFICATION.md §8.5`).
   - If the file violates RD-1 or RD-3 … RD-13 on its first invalid line `n`, `(read-export lines)` aborts with `(Malformed)` and payload starting with `"line n:"`. If line 1 satisfies RD-1 but violates RD-2, it aborts with `(Unsupported)`.
2. **Chunking equivalence (left fold).** For any lists of `Json` values `xs, ys`, any line number `n ≥ 2`, and any reader state `st`:
   `(read-lines (append xs ys) n st)` evaluates to the same value, or aborts with the same `(tag, payload)`, as `(read-lines ys (+ n (length xs)) (read-lines xs n st))`.
   Hence the chunked execution of `src/shell/kc-driver.lisp` (ADR-024, ADR-038) produces the exact same result or abort as `(read-export lines)`.

---

## 2. Helper lemmas

All helpers below operate on closure-free values (`Json`, `Name`, `Level`, `Expr`, integers, lists), so primitive `equal` is total and decides structural equality.

### Lemma 2.1 (List and arithmetic helpers)
By structural induction on the list argument (or strong induction on `b` / `n`):
- `length xs` (`level.kc:68`): returns `|xs|`.
- `member? x xs` (`level.kc:76`): `(True)` iff `x` occurs in `xs`.
- `adjoin x xs` (`level.kc:86`): `xs` if `x ∈ xs`, else `(Cons x xs)`.
- `distinct? xs` (`name.kc:116`): `(True)` iff no two elements of `xs` are `equal`.
- `append xs ys` (`name.kc:167`): concatenation `xs ++ ys`.
- `reverse-onto xs acc` (`name.kc:184`): `reverse(xs) ++ acc`; hence `reverse xs` (`name.kc:177`) returns `xs` in reverse order.
- `position x xs` (`name.kc:206`): `(Some i)` for the least `i` with `xs[i] = x`, else `(None)`.
- `nth xs i` (`context.kc:96`): for `0 ≤ i < |xs|`, returns `xs[i]`.
- `take n xs`, `drop n xs` (`expr.kc:187-200`): for `0 ≤ n ≤ |xs|`, `take n xs ++ drop n xs = xs`, `|take n xs| = n`, `|drop n xs| = |xs| - n`.
- `nat-pow a b` (`literal.kc:612`): for `a, b ≥ 0`, returns `a^b` (by strong induction on `b`: `b = 0 ↦ 1`; `b = 2q ↦ (a^q)^2`; `b = 2q + 1 ↦ a · (a^q)^2`).
- `rec-name n` (`inductive.kc:144`): returns `(Str n "rec")`.
- `int-digits n` (`inductive.kc:830`): for `n ≥ 0`, returns the decimal ASCII digit list of `n`.

### Lemma 2.2 (Decimal parsing: `digits?`, `digits-small`, `digits-value`)
1. `all-digits? cs` (`export.kc:243`) returns `(True)` iff every element `c` of `cs` satisfies `48 ≤ c ≤ 57` (ASCII `'0'..'9'`). `digits? cs` (`export.kc:235`) returns `(True)` iff `cs` is non-empty and `all-digits? cs`.
2. For a list `cs` of ASCII digits and `acc ≥ 0`, `(digits-small cs acc)` (`export.kc:267`) returns `acc · 10^|cs| + val(cs)`, where `val(cs) = Σ_{j=0}^{|cs|-1} (cs[j] - 48) · 10^{|cs|-1-j}`.
   *Proof:* induction on `cs`. For `(Nil)`: `acc · 1 + 0 = acc`. For `(Cons c rest)`: by IH, `(10·acc + (c - 48)) · 10^|rest| + val(rest) = acc · 10^{|rest|+1} + (c - 48) · 10^|rest| + val(rest) = acc · 10^|cs| + val(cs)`. ∎
3. For a list `cs` of ASCII digits with `k = |cs|`, `(digits-value cs k)` (`export.kc:256`) returns `val(cs)`.
   *Proof:* strong induction on `k`. If `k < 10`, `(digits-small cs 0) = val(cs)` by (2). If `k ≥ 10`, let `h = ⌊k/2⌋` and `lo = k - h`; both `1 ≤ h < k` and `1 ≤ lo < k`. Since `cs = take h cs ++ drop h cs` with `|take h cs| = h` and `|drop h cs| = lo`, by IH and Lemma 2.1 (`nat-pow 10 lo = 10^lo`), `val(take h cs) · 10^lo + val(drop h cs) = val(cs)`. ∎

### Lemma 2.3 (Deduplication: `rd-dedup`, `rd-dedup-onto`)
For closure-free `xs`, `(rd-dedup xs)` (`export.kc:928`) returns the distinct elements of `xs`, each at the position of its first occurrence.

**Proof.** By induction on `xs`, `(rd-dedup-onto xs seen)` returns `reverse(u) ++ seen`, where `u` is the subsequence of elements of `xs` not in `seen`, keeping only the first occurrence of each:
- `xs = (Nil)`: `u = (Nil)`, returns `seen`.
- `xs = (Cons x rest)`: if `x ∈ seen`, `adjoin x seen = seen` and `x` is excluded from `u`; by IH the result is `reverse(u) ++ seen`. If `x ∉ seen`, `adjoin x seen = (Cons x seen)` and `x` is the first element of `u = (Cons x u')` (with `u'` excluding `x` as well as `seen`); by IH the result is `reverse(u') ++ (Cons x seen) = (reverse(u') ++ [x]) ++ seen = reverse(Cons x u') ++ seen`.
Setting `seen = (Nil)` and applying `reverse` gives `reverse(reverse(u)) = u`. ∎

---

## 3. Left-fold theorem (`read-lines`)

**Theorem 3.1.** For all `Json` lists `xs, ys`, integer `n ≥ 2`, and state `st`:
`(read-lines (append xs ys) n st) ≡ (read-lines ys (+ n (length xs)) (read-lines xs n st))`
(meaning both evaluate to the same value, or both abort with the same tag and payload).

**Proof.** By structural induction on `xs` (`export.kc:79-82`).
- **`xs = (Nil)`:** `append (Nil) ys = ys`, `length (Nil) = 0`, `(+ n 0) = n`, and `(read-lines (Nil) n st) = st`. Both sides reduce to `(read-lines ys n st)`.
- **`xs = (Cons v rest)`:** `append (Cons v rest) ys = (Cons v (append rest ys))`. Under call-by-value KC semantics, both sides first evaluate `st₁ = (rd-record n (rd-json n v) st)`.
  - If evaluating `st₁` aborts with `(tag, payload)`, both sides abort with `(tag, payload)`.
  - Otherwise, the LHS evaluates `(read-lines (append rest ys) (+ n 1) st₁)`, and the RHS evaluates `(read-lines ys (+ n (+ 1 (length rest))) (read-lines rest (+ n 1) st₁))`. Since `(+ n (+ 1 (length rest))) = (+ (+ n 1) (length rest))`, the two sides are identical by IH. ∎

---

## 4. Proof of RD-1 … RD-13 and M-1 … M-7

### 4.1 Line-level JSON validation (RD-13)
By A-JSON (`calculus.md §10 C-14`), each element `v` of `lines` is `(JBad)` iff the corresponding line is not valid UTF-8, not exactly one RFC 8259 JSON value, has a fractional/exponential number, has a bad escape or lone surrogate, or exceeds nesting depth 512; otherwise `v` is a `Json` value with every object's fields in file order.

In `rd-json n v` (`export.kc:106-109`):
- `(JBad)` aborts `(Malformed)` via `rd-bad n …` (`"line n: …"`).
- Otherwise, `json-keys-ok? v` (`export.kc:116-140`) holds by mutual structural induction on `Json` / `fields` / `items` iff every `(JObj fields)` at any depth of `v` satisfies `(distinct? (field-keys fields))` (Lemma 2.1), i.e., has no duplicate key. Failure aborts `(Malformed)` via `rd-bad n …`.

Thus every `v` returned by `rd-json n v` satisfies **RD-13** and has pairwise distinct keys in every object.

### 4.2 Header validation (RD-1, RD-2)
- If `lines = (Nil)`, `read-export` (`export.kc:54-57`) aborts `(Malformed)` with line 1 (`rd-bad 1`).
- Otherwise `read-header` (`export.kc:66-68`) runs `rd-header (rd-json 1 first)`:
  - **RD-1:** `rd-header` (`export.kc:163-179`) checks that line 1 is `(JObj (Cons (JField "meta" meta) (Nil)))` (an object with the single key `"meta"`), else `rd-bad 1`. It then extracts `version = (rd-member (rd-member meta "format") "version")`. Because every object has distinct keys (RD-13), `rd-member` returns the unique value of the key if present on an object, else `(JNull)`. `rd-header` requires `version = (JStr cs)`, else `rd-bad 1`.
  - **RD-2:** `rd-split-dot cs` returns, by induction on `cs`, `(Some (MkPair a rest))` iff `cs = a ++ "." ++ rest` with `46 ('.') ∉ a`, else `(None)`. Hence `rd-parse-version cs` returns `(Some (Fmt31))` iff `cs = a ++ "." ++ b ++ "." ++ c` with `a, b, c` non-empty ASCII digit strings (`digits?`, Lemma 2.2), `val(a) = 3`, and `val(b) = 1`; `(Some (Fmt32))` when `val(a) = 3` and `val(b) = 2`; and `(None)` otherwise (causing `rd-header` to abort `(Unsupported)`). No other field of `meta` is inspected.

### 4.3 Reader state invariant and index tables (RD-8, RD-9, RD-10, M-1)
Define the state invariant **ST-OK(`st`)** for `st = (RdState fmt ns ls es items)`:
1. `fmt` is `(Fmt31)` or `(Fmt32)`.
2. `ns`, `ls`, `es` satisfy `AVL` (ENC-5, `O-ENV-1`), with keys of the form `(rd-key i) = (Num (Anon) i)` for natural numbers `i ≥ 0` (every such key is in **D** of `O-ENV-1`).
3. Every value in `ns` is a `Name` satisfying ENC-1; every value in `ls` is a `Level`; every value in `es` is an `Expr`.
4. `items` is the list of `InputItem`s of the declaration records seen so far, in *reverse* file order.

- **Initial state (`read-header`):** `fmt = rd-header (rd-json 1 first)`, `ns = (tree-insert (Leaf) (rd-key 0) (Anon))`, `ls = (tree-insert (Leaf) (rd-key 0) (Zero))`, `es = (Leaf)`, `items = (Nil)`. By `O-ENV-1` Theorem 2.4, **ST-OK** holds, with predefined name index `0 ↦ (Anon)` and level index `0 ↦ (Zero)` (**RD-9**).
- **`rd-index n v` (`export.kc:400-403`):** returns `i ≥ 0` iff `v = (JInt i)` with `i ≥ 0`, else `rd-bad n` (**RD-8**).
- **`rd-define n t index x` (`export.kc:411-415`):** validates `i = (rd-index n index)` (RD-8) and looks up `(rd-key i)` in `t` (`O-ENV-1` Theorem 2.5). If `(Some _)`, aborts `(Malformed)` (rejecting duplicate definitions, including index 0 in `ns` and `ls`, **RD-9**). If `(None)`, returns `(tree-insert t (rd-key i) x)`, which preserves `AVL` and extends the map by `i ↦ x` (`O-ENV-1` Theorem 2.4).
- **`rd-ref n t v` (`export.kc:423-427`):** validates `i = (rd-index n v)` (RD-8) and looks up `(rd-key i)` in `t` (`O-ENV-1` Theorem 2.5). Returns `x` iff `i ↦ x` is already in `t`, else `rd-bad n` (**RD-10**). Because `rd-name-record`, `rd-level-record`, and `rd-expr-record` evaluate the payload against the *pre-insert* state `st` before calling `rd-define`, a reference can only resolve to an index defined on an *earlier* line (RD-10), never the current line.
- **M-1:** Each defined index is inserted once and never overwritten; every `rd-ref` to `i` returns the exact KC value stored at `i`.

### 4.4 Record dispatch and exact field checking (RD-3, RD-4, RD-6, RD-7, RD-11, RD-12)
- **RD-3 (`rd-record`, `export.kc:284-297`):** Each line `n ≥ 2` passes through `rd-json n v` (RD-13) and then `rd-record`, which matches only `(JObj fields)` (else `rd-bad n`).
- **RD-4:**
  - If any of `"ie"`, `"in"`, `"il"` occurs in `fields` (`rd-has?`), `rd-index-record` (`export.kc:365-373`) requires `(= (length fields) 2)` (else `rd-bad n`). Since keys are distinct (RD-13), `rd-other-field` returns the unique other `(JField kind payload)`. If a second table key (`"ie"`, `"in"`, `"il"`) appears as `kind`, it is rejected as an unknown kind in `rd-name-record`/`rd-level-record`/`rd-expr-record`.
  - Otherwise, `rd-record` requires `fields = (Cons (JField kind payload) (Nil))` (exact length 1, else `rd-bad n`) and dispatches to `rd-decl`.
- **RD-6 (`rd-object n v keys`, `export.kc:339-345`):**
  *Claim:* Given `v` with distinct object keys and `keys` a list of distinct strings, `rd-object` returns `fields` iff `v = (JObj fields)` and the key set of `fields` equals the set of `keys`.
  *Proof:* `all-members? keys (field-keys fields)` (`export.kc:352`) holds iff `set(keys) ⊆ set(field-keys fields)`. Since `keys` and `field-keys fields` both have distinct elements and `length(fields) = length(keys)`, `|set(keys)| = |set(field-keys fields)|`, so `set(keys) = set(field-keys fields)`. Every subsequent `(rd-get fields k)` for `k ∈ keys` therefore matches `(Some _)`.
  All 14 call sites of `rd-object` in `export.kc` pass literal lists of pairwise distinct key strings.
- **RD-7:** `rd-nat` (integer ≥ 0), `rd-bool` (`JTrue`/`JFalse`), `rd-string` (`JStr`), `rd-array` (`JArr`), `rd-name-ref`/`rd-level-ref`/`rd-expr-ref` (defined indices in `ns`/`ls`/`es`), `rd-names`/`rd-level-refs` (arrays of defined refs). Any other JSON type aborts via `rd-bad n`.
- **RD-11 (`rd-enum`, `rd-binder-info`, `rd-hints`, `rd-safety`, `rd-quot-kind`, `export.kc:521-535, 740-759`):**
  `rd-enum` checks `v = (JStr cs)`, finds the exact case-sensitive `position` of `cs` in `names` (using `equal` on code-point lists), and returns `(nth values i)` (all 4 call sites have `|names| = |values|`), else `rd-bad n`:
  - `binderInfo`: `"default"`, `"implicit"`, `"strictImplicit"`, `"instImplicit"`.
  - `safety`: `"unsafe" ↦ (False)`, `"safe" ↦ (True)`, `"partial" ↦ (False)`.
  - `hints`: `"opaque" ↦ (HintOpaque)`, `"abbrev" ↦ (HintAbbrev)`, or object with exact field `("regular")` of nat `h ↦ (HintRegular h)`.
  - quotient `kind`: `"type" ↦ (QType)`, `"ctor" ↦ (QCtor)`, `"lift" ↦ (QLift)`, `"ind" ↦ (QInd)`.
- **RD-12 (`rd-nat-string`, `export.kc:543-550`):** requires `v = (JStr cs)`, `(digits? cs)` (non-empty ASCII digits), and `¬(|cs| > 1 ∧ cs[0] = 48)` (no leading zero except `"0"`), and returns `(digits-value cs |cs|)`, which equals the exact natural number denoted by `cs` by Lemma 2.2.

### 4.5 Record kinds and constructions (RD-5, M-2 … M-7)
Comparing each branch of `rd-name-record`, `rd-level-record`, `rd-expr`, and `rd-decl` against `SPECIFICATION.md §8.7` and `kernel/encoding.md §6, §9`:

- **Names (`rd-name-record`, `export.kc:561-569`):**
  - `"str"`: exact `{pre, str}` → `(Str pre s)`.
  - `"num"`: exact `{pre, i}` → `(Num pre i)` with `i ≥ 0`.
  - Other kind → `rd-bad n`. Preserves **ST-OK** (ENC-1).
- **Levels (`rd-level-record`, `rd-level-pair`, `export.kc:577-600`):**
  - `"succ"` → `(Succ l)`; `"max"` / `"imax"` (array of exact length 2 of level refs) → `(Max a b)` / `(IMax a b)`; `"param"` → `(Param name)`.
  - Other kind → `rd-bad n`. Preserves **ST-OK**.
- **Expressions (`rd-expr`, `rd-binder`, `export.kc:622-664`):**
  - `"const"` `{name, us}` → `(Const name us)`; `"app"` `{fn, arg}` → `(App fn arg)`; `"bvar"` nat → `(BVar i)`; `"sort"` level → `(Sort l)`.
  - `"lam"` / `"forallE"` `{name, type, body, binderInfo}`: validates `name` (name ref) and `binderInfo` (RD-11), drops them (**M-3**), returns `(Lam type body)` / `(Pi type body)`.
  - `"letE"` `{name, type, value, body, nondep}`: validates `name` (name ref) and `nondep` (bool), drops them (**M-3**), returns `(Let type value body)`.
  - `"proj"` `{typeName, idx, struct}` → `(Proj typeName idx struct)`.
  - `"natVal"` → `(NatLit (rd-nat-string n v))` (RD-12); `"strVal"` → `(StrLit (rd-string n v))`.
  - `"mdata"` `{expr, data}`: checks `data` is `(JObj _)`, returns `(rd-expr-ref n st expr)` (**M-2**).
  - Other kind (including `"fvar"`, `"mvar"`) → `rd-bad n`. Preserves **ST-OK**.
- **Plain declarations (`rd-decl`, `rd-plain`, `export.kc:676-731`, M-4, M-5, M-7):**
  - `"axiom"` `{name, levelParams, type, isUnsafe}`: if `isUnsafe` → `(Pending (list name) (True))` (**M-5**); else `(Check name (list name) (Declaration (AxiomK) name us type (None) (NoHint)))` (**M-4**).
  - `"def"` `{name, levelParams, type, value, hints, safety, all}`: validates all fields (`all` as name-ref array, then dropped); if `safety = "safe"` → `(Check name (list name) (Declaration (DefK) name us type (Some value) hint))` (**M-4**); else (`"unsafe"` or `"partial"`) → `(Pending (list name) (True))` (**M-5**).
  - `"thm"` `{name, levelParams, type, value, all}`: validates and drops `all` → `(Check name (list name) (Declaration (ThmK) name us type (Some value) (NoHint)))` (**M-4**).
  - `"opaque"` `{name, levelParams, type, value, isUnsafe, all}`: validates and drops `all`; if `isUnsafe` → `(Pending (list name) (True))` (**M-5**); else `(Check name (list name) (Declaration (OpaqueK) name us type (Some value) (NoHint)))` (**M-4**).
  - `"quot"` `{name, levelParams, type, kind}` → `(Check name (list name) (QuotDecl name us type q))` (**M-7**).
- **Inductive declarations (`rd-inductive` … `rd-claim-list-names`, `export.kc:776-1049`, M-5, M-6):**
  - Exact top-level fields `{types, ctors, recs}` (arrays). Each type record has exact 11 fields (`rd-type-records`), each ctor record exact 8 fields (`rd-ctor-records`), each rec record exact 11 fields (`rd-rec-records`) with each rule exact `{ctor, nfields, rhs}` (`rd-rules`). Every field is type-checked by RD-7/RD-10.
  - **M-5:** if any type, ctor, or rec record has `isUnsafe = true` (`rd-any-unsafe?`), returns `(Pending names (True))`; else if `types = (Nil)`, returns `(Pending names (False))`. Here `names = (rd-dedup (rd-pending-names types ctors recs))` lists for each type its `name`, `ctors`, `all`, then each ctor claim `name`, then each rec claim `name`, deduplicated at first occurrence (Lemma 2.3), matching M-5.
  - **M-6:** otherwise `tcs` is non-empty and none is unsafe. `rd-inductive-item` takes `name`, `us` (`levelParams`), and `np` (`numParams`) from the first type claim; `rd-ind-types` builds one `(IndType name ty ctors)` per type claim in record order, where `rd-ind-ctors` collects every `CtorClaim` whose `induct` equals `name` in record order; `claims = (Claims tcs ccs rcs)` preserves every field of every record; and `names = (rd-dedup (rd-ind-names types tcs ccs rcs))` lists for each type its `name`, constructor names, and `(rec-name name) = (Str name "rec")`, then for each type claim its `name`, `all`, `ctors`, then each ctor claim `name`, then each rec claim `name`, deduplicated at first occurrence (Lemma 2.3), matching M-6 and `kernel/encoding.md §9`.
- **Other declaration kind:** `rd-bad n` (RD-5).

### 4.6 File order (`rd-add-item`, `read-items`, `read-export`)
By induction over `read-lines`, **ST-OK** is preserved at every line `n ≥ 2`: index records update `ns`, `ls`, or `es` and leave `items` unchanged; declaration records prepend their `InputItem` onto `items` (`rd-add-item`). When `read-lines` finishes, `items` holds the declaration items in reverse file order, and `read-items` (`export.kc:89-90`) returns `(Items (reverse items))`, which is in exact file order (Lemma 2.1, `SPECIFICATION.md §8.5`).

If any line violates RD-1 or RD-3 … RD-13, evaluation aborts immediately at the *first* such line `n` with `(Malformed)` and `"line n: …"`; if line 1 satisfies RD-1 and violates RD-2, it aborts with `(Unsupported)`. This establishes O-READ-1. ∎

---

## 5. Obligation status

Every function listed under `O-READ-1` in `CORRECTNESS.md` (all 62 functions in `kernel/export.kc`, plus `tree-insert` and `tree-lookup` from `O-ENV-1`) has been proved against its CONTRACT header, `SPECIFICATION.md §8.7`, and `kernel/encoding.md §9`, under A-JSON, A-HOST, O-INT-1, and O-ENV-1. No contract gap or discrepancy was found.
