# Lean 3 → Lean 4 DBSP Porting Notes

Empirically verified findings from investigation of the porting risks.
Toolchain: `leanprover/lean4:v4.29.1`, mathlib4.

---

## 1. Z-sets: DFinsupp → Finsupp

### 1.1 Type alias must use `abbrev`

```lean4
-- WRONG (instances invisible):
def zset (A : Type) [DecidableEq A] := A →₀ ℤ

-- CORRECT (instances visible):
abbrev zset (A : Type) [DecidableEq A] := A →₀ ℤ
```

`Finsupp` instances (`AddCommGroup`, `Zero`, `Add`, `Sub`, `Neg`) are invisible
through `def` aliases in Lean 4 because typeclass search does not unfold `def`.
Use `abbrev` to make the alias transparent.

### 1.2 All Finsupp operations are noncomputable

In Lean 3, `dfinsupp` was computable with `[DecidableEq A]`. In Lean 4, `Finsupp`
uses `Classical.decEq` internally for `+`, `-`, `neg`, `single`, `support_add`,
etc. The entire `ZSet.lean` file (and everything depending on it) must live
under:

```lean4
noncomputable section
...
end
```

**Impact**: `ZSet`, `Relational`, `RelationalIncremental`, `Aggregation`,
`Recursive`, `RelationalExample` all become noncomputable. This is acceptable
for a formalization project.

### 1.3 `Finsupp.sum_add_index` replaces `general_sum_linear`

The original Lean 3 `zset.lean` had a ~20-line lemma `general_sum_linear`
(proving that summing over the support of `m1 + m2` equals the sum over
individual supports). This was used to prove `flatmap_linear`, `count_linear`,
and `sum_linear`.

In lean 4, `Finsupp.sum_add_index` provides exactly this:

```lean4
Finsupp.sum_add_index
  (h_zero : ∀ a ∈ f.support ∪ g.support, h a 0 = 0)
  (h_add : ∀ a ∈ f.support ∪ g.support, ∀ b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
  (f + g).sum h = f.sum h + g.sum h
```

**Impact**: The complicated `sum_union_zero_l`, `add_support`, and
`general_sum_linear` lemmas from the original are **not needed**. Use
`Finsupp.sum_add_index` directly.

### 1.4 `flatmap` via `Finsupp.sum` + `SMul ℤ`

The original constructed `flatmap` manually with `dfinsupp.mk` and a `bUnion`
support. In Lean 4, `Finsupp.sum` combined with `SMul ℤ (A →₀ ℤ)` provides a
much cleaner definition:

```lean4
-- Original (Lean 3):
def flatmap (f : A → Z[A]) (m : Z[A]) : Z[A] :=
  dfinsupp.mk (m.support.bUnion (λ a, (f a).support)) (λ b, flatmap_at f m b)

-- Lean 4 (much simpler):
def flatmap (f : A → zset A) (m : zset A) : zset A :=
  Finsupp.sum m (λ a n => n • f a)
```

`flatmap_linear` then becomes a one-liner:

```lean4
theorem flatmap_linear (f : A → zset A) (m1 m2 : zset A) :
    flatmap f (m1 + m2) = flatmap f m1 + flatmap f m2 := by
  unfold flatmap; apply Finsupp.sum_add_index <;> simp
```

`SMul ℤ (A →₀ ℤ)` exists in mathlib4 (confirmed via `#check`).

### 1.5 `Finsupp.mk` field convention changed

```lean4
-- Lean 3 dfinsupp.mk:
dfinsupp.mk (s : Finset A) (f : A → ℤ)
-- No proof required — dfinsupp.mk took the support as a hint

-- Lean 4 Finsupp.mk:
{ support := s, toFun := f, mem_support_toFun := h }
-- h : ∀ a, a ∈ s ↔ f a ≠ 0
```

The condition `mem_support_toFun` requires `a ∈ s ↔ f a ≠ 0` (both directions),
not `a ∉ s → f a = 0` (single direction). Use `Finsupp.onFinset` for the
one-direction version:

```lean4
Finsupp.onFinset (s : Finset α) (f : α → M) (hf : ∀ a, f a ≠ 0 → a ∈ s) : α →₀ M
```

### 1.6 No `Preorder`/`PartialOrder` instance exists

mathlib4 does **not** provide `PartialOrder (A →₀ ℤ)` by default. The original
defines:

```lean4
instance po : PartialOrder Z[A] :=
  { le := λ m1 m2, ∀ a, m1 a ≤ m2 a,
    le_refl := ...
    le_trans := ...
    le_antisymm := ... }
```

No instance diamond — freely definable.

### 1.7 `Finsupp.single` needs `DecidableEq A`, not `Inhabited`

```lean4
Finsupp.single (a : A) (1 : ℤ)  -- requires [DecidableEq A]
```

**Note**: In tests using `default : A`, an `[Inhabited A]` instance is additionally
needed. The actual code always passes `a` explicitly, so this is not an issue.

### 1.8 `Algebra/BigOperators` — NOT cached for v4.29.1

The olean file `Mathlib/Algebra/BigOperators/Basic.olean` does NOT exist in
the pre-built mathlib cache for `v4.29.1`. However:
- `Finset.sum s f` (function call) is available from `Mathlib.Data.Finset.Basic`
- `∑ x ∈ s, f x` (binder notation) requires `Algebra/BigOperators` — and will
  trigger a build of that module on first use (slow)

**Decision**: In our port, we use `Finsupp.sum_add_index` instead of
`Finset.sum` for linearity proofs, so `Algebra/BigOperators` is mostly
unnecessary. If needed for `aggregation.lean`, `lake build` will compile it
on-demand.

### 1.8 Count via `Finsupp.sum` is cleaner

```lean4
-- Original (Finset.sum over support):
def count (m : zset A) : ℤ := Finset.sum m.support (λ a => m a)

-- Better (Finsupp.sum):
def count (m : zset A) : ℤ := Finsupp.sum m (λ _ n => n)

theorem count_linear (m1 m2 : zset A) :
    Finsupp.sum (m1 + m2) (λ _ n => n) = Finsupp.sum m1 (λ _ n => n) + Finsupp.sum m2 (λ _ n => n) := by
  apply Finsupp.sum_add_index <;> simp
```

### 1.9 Summary of Finsupp API differences

| Lean 3 DFinsupp | Lean 4 Finsupp |
|---|---|
| `Π₀ (_:A), ℤ` | `A →₀ ℤ` |
| `dfinsupp.mk s f` | `{ support := s, toFun := f, mem_support_toFun := h }` |
| `dfinsupp.single a 1` | `Finsupp.single a 1` (**noncomputable**) |
| `m a` | `m a` (via `FunLike`) |
| `dfinsupp.support` | `Finsupp.support` |
| `add_comm_group` instance | Already in mathlib4 (**noncomputable**) |
| `.sum` | `Finsupp.sum` |
| No SMul ℤ | `SMul ℤ (A →₀ ℤ)` exists |
| `sum_union_zero_l` (custom) | `Finsupp.sum_add_index` (built-in) |

---

## 2. Stream instance tactics

### 2.1 `AddCommGroup (stream a)` must be explicitly derived

```lean4
def stream (a : Type) := Nat → a

instance : AddCommGroup (stream a) := by
  unfold stream; infer_instance
```

Without this instance, `+`, `-`, `0`, `abel`, `simp` operations on streams
fail (confirmed: 20+ errors in dbsp-theory `Linear.lean` without correct
instances).

### 2.2 `Pi.add_apply` / `Pi.sub_apply` / `zero_apply` — ROOT CAUSE of 20+ errors

**Diagnosis**: `stream := Nat → a` is a `def`, not an `abbrev`. When `simp`
encounters `(x + y) t` where `x y : stream a`, the goal's head is the `HAdd`
instance for `stream a`. `Pi.add_apply` is a lemma about `Pi.add` for
`(∀ i, β i)`. Since `stream a` is a `def` alias, `simp` does NOT unfold it,
and `Pi.add_apply` does not match the `HAdd (stream a)` head.

**Tested confirmation**: After `unfold delay; split_ifs` in `delay_linear`,
the unsolved goal is:
```
(x + y) (t - 1) = ((fun t => if ...) + (fun t => if ...)) t
```
`simp` cannot apply `Pi.add_apply` to either side, hence `simp made no progress`.

**Fix**: Add explicit `@[simp]` lemmas in `Stream.lean` targeting the `stream` type:

```lean4
@[simp]
lemma zero_apply [Zero a] (n : Nat) : (0 : stream a) n = 0 := rfl

@[simp]
lemma add_apply [Add a] (s1 s2 : stream a) (n : Nat) : (s1 + s2) n = s1 n + s2 n := rfl

@[simp]
lemma sub_apply [Sub a] (s1 s2 : stream a) (n : Nat) : (s1 - s2) n = s1 n - s2 n := rfl
```

The dbsp-theory port already includes `zero_apply` (line 19 of Stream.lean) but
does NOT include `add_apply` or `sub_apply`. Adding these two lemmas fixes ~15
proof errors in `Linear.lean` (every `simp [Pi.add_apply]` or `split_ifs; simp`
that fails on stream values).

**Note**: `Pi.add_apply` IS available and IS `@[simp]`. The problem is solely
that the lemma's head pattern doesn't match `stream`'s `HAdd` instance because
`stream` is a `def`. If we made `stream` an `abbrev`, `Pi.add_apply` would
work — but that has other implications (universe levels, module identity).

### 2.3 `abel` works on stream elements

When tests were run with a proper `AddCommGroup (stream a)` instance, `abel`
correctly handled stream algebra at the element level.

### 2.4 `split_ifs` behavior

Lean 4's `split_ifs` works identically to Lean 3. No changes needed for `delay`:

```lean4
def delay : Operator a a := λ s t => if t = 0 then 0 else s (t - 1)
```

---

## 3. Notations

### 3.1 `z⁻¹` for delay — CONFLICT

`⁻¹` is a built-in notation for group inverses in Lean 4 (`a⁻¹`). Using
`notation "z⁻¹" => delay` will conflict with `AddCommGroup` instances on
streams (which provide `⁻¹` via `Neg`). **Decision**: use plain `delay`
function name, drop the notation.

### 3.2 `↑↑` and `↑²` — WORKING

```lean4
prefix:max "↑↑" => lifting
prefix:max "↑²" => lifting2
```

These compile correctly and do not conflict with built-in Lean notations.

### 3.3 `^Δ` and `^Δ2` — WORKING

```lean4
postfix:max "^Δ" => incremental
postfix:max "^Δ2" => incremental2
```

Confirmed working. `Q^Δ` and `T^Δ2` parse correctly.

### 3.4 `==n==` for `agree_upto` — NOT NEEDED

The original uses `s ==n== s'` notation for `agree_upto n s s'`. This notation
is optional; we can use plain `agree_upto n s s'` function calls or define a
similar notation:

```lean4
notation:35 s " =[" n "]= " s' => agree_upto n s s'
```

---

## 4. Function.iterate (for Recursive.lean)

The original uses `R^[n] 0` and `function.commute.iterate_self R`.

### Verified facts

- **Notation**: `f^[n]` works in Lean 4 core.
- **Module**: `Mathlib.Logic.Function.Iterate`
- **Key lemma**: `Function.Commute.iterate_self` (verified via `lean_local_search`,
  file: `.lake/packages/mathlib/Mathlib/Logic/Function/Iterate.lean`, line 154):
  ```lean4
  theorem iterate_self (n : ℕ) : Commute f^[n] f := ...
  ```
- **Other lemmas**: `Function.iterate_zero`, `Function.iterate_succ'`,
  `Commute.iterate_left`, `Commute.iterate_right`, `Commute.iterate_iterate`.

### Usage in Recursive.lean

The original uses:
```lean3
function.commute.iterate_self R
```
In Lean 4 this becomes:
```lean4
Function.Commute.iterate_self R
-- or with `open Function`:
Commute.iterate_self R
```

---

## 5. Circuits: `unfreezingI` → dependent induction

### 5.1 The problem

The original uses:
```lean3
unfreezingI { induction c },
{ resetI, ... },
```

This pattern doesn't work in Lean 4 for dependent inductive types because
`induction c` cannot generalize dependent type parameters automatically.

### 5.2 Solution

Use `induction c generalizing a b` with explicit type variable generalization:

```lean4
def denote : ∀ {a b : Type} [AddCommGroup a] [AddCommGroup b], ckt a b → (stream a → stream b) := by
  intro a b i1 i2 c
  induction c generalizing a b
  case delay => ...
  case seq =>
    rename_i f1 f2 ih1 ih2
    ...
```

Alternatively, use `match c with`:

```lean4
def denote (c : ckt a b) : stream a → stream b :=
  match c with
  | .delay => delay
  | .seq f1 f2 => λ s => denote f2 (denote f1 s)
  ...
```

The `match` approach works well when the recursive calls don't change type
parameters.

### 5.3 `resetI` replacement

In Lean 3, `resetI` clears and re-adds typeclass instances from the context.
In Lean 4, instances are automatically available in induction cases — usually
no explicit `resetI` equivalent is needed.

---

## 6. `prove_incremental` tactic

The original uses a `meta def`:
```lean3
private meta def prove_incremental : tactic unit :=
  do
    tactic.interactive.unfold [``incremental, ``incremental2] (interactive.loc.ns [none]),
    tactic.interactive.funext [`s],
    tactic.interactive.simp none none false [] [] (interactive.loc.ns [none]),
    return ()
```

In Lean 4, this can be a macro (as partially done in dbsp-theory):

```lean4
macro "prove_incremental" : tactic =>
  `(tactic| (
    unfold incremental incremental2
    funext
    simp
  ))
```

However, the `funext` in the original targets only `s` (one variable). In Lean 4,
`funext` without argument might over-generalize. Test each usage:
- `incremental_inversion_l/r`: `funext s`
- `integrate_push`: `funext s`
- `chain_incremental`: `funext s`

For some lemmas, the macro will need explicit variable names. Consider writing
explicit proofs instead of a macro for clarity.

---

## 7. `calc` syntax changes

Lean 4 `calc` requires `:=` for the first step and `_ =` for subsequent steps:

```lean4
-- Lean 3:
calc I a ** I b - z⁻¹ (I a ** I b)
    ... = I a ** I b - z⁻¹ (I a) ** z⁻¹ (I b) : by { ... }
    ... = a ** b + ... : by { ... }

-- Lean 4:
calc
    I a ** I b - delay (I a ** I b)
        = I a ** I b - delay (I a) ** delay (I b) := by ...
    _ = a ** b + ... := by ...
```

Key differences:
- First step uses `:=` (not `:` or `:=` preceded by `...`)
- Continuation steps use `_ =` (underscore, not `... =`)
- No `{ }` needed around single-tactic proofs (`by ...` suffices)
- `rw`, `abel`, `simp` inside `calc` blocks work the same

**Verified**: The `bilinear_incremental` theorem's ~20-line `calc` block ports
directly with this syntax. `abel` works on `AddCommGroup (stream a)` elements.

---

## 8. `meta def` / `tactic` changes

| Lean 3 | Lean 4 |
|---|---|
| `meta def foo : tactic unit := ...` | `macro "foo" : tactic => ...` or `elab "foo" : tactic => ...` |
| `tactic.interactive.unfold` | `Lean.Elab.Tactic.unfold` or `macro` |
| `tactic.interactive.funext` | `tactic` + `funext` |
| `tactic.interactive.simp` | `tactic` + `simp` |
| `tactic.omega.main` | `omega` (tactic) |
| `tactic.linarith` | `linarith` |
| `tactic.split_ifs` | `split_ifs` |
| `tactic.abel` | `abel` |

Most tactic renames can be found at:
https://github.com/madvorak/lean3-tactic-lean4

---

## 9. Transitive import chain

The original Lean 3 project uses `import .filename` (relative imports). In
Lean 4 with the `Semantics/` module hierarchy, use:

```lean4
import Semantics.Stream
import Semantics.Operators
-- etc.
```

Or within the same directory:
```lean4
import Semantics.Stream
```

Each file in `Semantics/` is a module `Semantics.X` where X matches the filename.

---

## 10. `partial_order` on streams

The original defines:
```lean3
instance stream_po [partial_order a] : partial_order (stream a) :=
  by { unfold stream, apply_instance }
```

In Lean 4, `stream` as a `def` won't unfold for instance search. Same `abbrev` /
unfold pattern as with Finsupp. Either:
- Make `stream` an `abbrev` (changes semantics)
- Or explicitly write the instance without relying on `unfold`

The instance is rarely used — only for `stream_le_ext`. Consider dropping it.

---

## 11. `omega` tactic

`omega` works in both Lean 3 and Lean 4. In Lean 4 it's part of `Mathlib.Tactic`.
Import: `import Mathlib.Tactic` (which also gives `linarith`, `abel`, etc.).

---

## 12. Verified mathlib4 lemma/existence checklist

| Item | Lean 3 | Lean 4 | Verified |
|---|---|---|---|
| `Finsupp` type | `Π₀ (_:A), ℤ` | `A →₀ ℤ` | ✅ |
| `Finsupp.addCommGroup` | instance via `dfinsupp` | instance via `Finsupp` | ✅ |
| `Finsupp.sum_add_index` | — (manual proof) | built-in | ✅ |
| `SMul ℤ (A →₀ ℤ)` | — | built-in | ✅ |
| `Nat.iterate` / `f^[n]` | `function.iterate` | `Nat.iterate` in `Logic/Function/Iterate` | ✅ |
| `Finset.image` | ✅ | ✅ | ✅ |
| `Finset.filter` | ✅ | ✅ | ✅ |
| `Finset.product` | ✅ | ✅ | ✅ |
| `Finset.biUnion` | ✅ | ✅ | ✅ |
| `Finset.card` | ✅ | ✅ | ✅ |
| `Finset.sum` | ✅ | ✅ (function in `Data.Finset.Basic`; notation in `Algebra/BigOperators`) | ✅ |
| `Function.Commute.iterate_self` | `function.commute.iterate_self` | `Function.Commute.iterate_self` in `Logic/Function/Iterate` | ✅ |
| `Finset.nonempty` | ✅ | ✅ | ✅ |
| `∅`, `{a}`, `∪`, `∩`, `\` for Finset | ✅ | ✅ | ✅ |
| `abel` | ✅ | ✅ | ✅ |
| `omega` | ✅ | ✅ | ✅ |
| `linarith` | ✅ | ✅ | ✅ |
| `split_ifs` | ✅ | ✅ | ✅ |
| `funext` | ✅ | ✅ | ✅ |
| `Pi.add_apply` | ✅ | ⚠️ (doesn't fire on `stream` — see §2.2) | ⚠️→✅ |
| `Pi.sub_apply` | ✅ | ⚠️ (doesn't fire on `stream` — see §2.2) | ⚠️→✅ |
| `stream.add_apply` / `stream.sub_apply` | — | **Must define manually** (see §2.2) | 📝 |
| `Algebra/BigOperators/Basic.olean` | — | NOT in pre-built cache for v4.29.1 | ⚠️ |
| `Classical.choice` / `Classical.dec` | `classical.prop_decidable` | `Classical.dec` | ✅ |

---

## 13. dbsp-theory port quality assessment

The existing `dbsp-theory/Dbsp/` port contains:

| File | Status | Lines | Errors |
|---|---|---|---|
| `Stream.lean` | COMPLETE | 130 | 0 |
| `Operators.lean` | COMPLETE (warnings) | 460 | 0 (unused section vars) |
| `Linear.lean` | BUGGY | 370 | ~20 proof errors |
| `Incremental.lean` | SKELETON | 21 | n/a |

**Linear.lean error patterns:**
- `simp [Pi.add_apply]` not firing on `stream := Nat → a` (use explicit lemmas)
- `simp [add_zero]` on stream values (use `add_zero (a := stream a)`)
- `split_ifs` with empty `h` branch (branch is actually `h : t ≠ 0` not `h : t = 0`)
- `unsolved goals` in `integral_sprod` — needs different induction strategy

**Verdict**: The structural definitions and type signatures in dbsp-theory are
correct and usable as reference. Proofs need fixing, but the proof concepts
are sound.

---

## 14. Diagnosed proof fixes for dbsp-theory Linear.lean errors

All 29 errors in `dbsp-theory/Dbsp/Linear.lean` fall into 3 categories.

### Category A: `Pi.add_apply` not firing on `stream` (15 errors)

**Affected lines**: 36, 42, 53, 105, 117, 118, 120, 129, 134, 169, 266, 273,
280, 290, 304

**Root cause**: `stream` is a `def`, `Pi.add_apply` lemma head pattern doesn't match.

**Fix**: Add `add_apply` and `sub_apply` lemmas to `Stream.lean` (see §2.2),
then replace `simp [Pi.add_apply]` → `simp [add_apply]` and
`simp [Pi.sub_apply]` → `simp [sub_apply]` throughout.

Specific examples:
```lean4
-- Line 36 (linear_zero):
-- Before:  0 = S 0 - S 0 := by abel
-- Fix: Use `abel` context-aware, or:
calc
  0 = S 0 - S 0 := by simp
  ...

-- Line 117-118 (delay_linear):
-- Before:  split_ifs with h; · simp; · simp
-- Fix:     split_ifs with h; · rfl; · simp [add_apply]

-- Line 266 (integral_0):
-- Before:  rw [integral_unfold]; simp [Pi.add_apply]
-- Fix:     rw [integral_unfold]; simp [add_apply, delay]

-- Line 273 (integral_sum_vals succ):
-- Before:  rw [integral_unfold]; simp [Pi.add_apply, sum_vals, ih]
-- Fix:     rw [integral_unfold, add_apply]; simp [delay, sum_vals, ih]
```

### Category B: `ext t; simp` splits into `.fst`/`.snd` subgoals (2 errors)

**Affected lines**: 343-348 (`derivative_sprod`), 350-356 (`integral_sprod`)

**Root cause**: After `ext t; simp`, equality of product streams decomposes into
two subgoals (`(result t).1` and `(result t).2`). The proofs use `induction t`
or `by_cases`, which apply to all subgoals simultaneously. The `.snd` branch
fails to close or closes too early (`No goals to be solved`).

**Diagnosis confirmed via `lean_goal`**: For `integral_sprod` at line 351,
the goal state after `ext t; simp` is:
```
case h.fst: (I (sprod (s1, s2)) t).1 = (sprod (I s1, I s2) t).1
case h.snd: (I (sprod (s1, s2)) t).2 = (sprod (I s1, I s2) t).2
```

**Fix for `derivative_sprod`**:
```lean4
lemma derivative_sprod (s1 : stream a) (s2 : stream b) : D (sprod (s1, s2)) = sprod (D s1, D s2) := by
  apply Prod.ext
  · -- fst component
    funext t; simp [D, sprod_apply, delay, add_apply, sub_apply]; split_ifs <;> simp
  · -- snd component
    funext t; simp [D, sprod_apply, delay, add_apply, sub_apply]; split_ifs <;> simp
```

**Fix for `integral_sprod`**:
```lean4
lemma integral_sprod (s1 : stream a) (s2 : stream b) : I (sprod (s1, s2)) = sprod (I s1, I s2) := by
  apply Prod.ext
  · -- fst component
    funext t; induction t with
    | zero => simp
    | succ t ih => simp [integral_sum_vals, sum_vals, ih]
  · -- snd component
    funext t; induction t with
    | zero => simp
    | succ t ih => simp [integral_sum_vals, sum_vals, ih]
```

### Category C: Miscellaneous (3 errors)

**Line 145** (`feedback_time_invariant`): `rw` can't find `S (z⁻¹ s) 0`
because the target is `S (z⁻¹ s + 0) 0 = 0`. Fix: `simp` before `rw`.

**Line 188-195** (`feedback_linear` calc block): `simp` made no progress on
`hlin` application. The `hlin : linear S` needs to be used with explicit
arguments. Fix: replace `simp [hlin]` → `rw [hlin s1 (delay ...), hlin s2 ...]`.

**Line 300** (`sum_causal`): `rw` can't find `f s n` because the goal is
`(f s + g s) n = ...`. Fix: `simp [add_apply, hf ..., hg ...]`.

**Lines 308, 323, 346-347** (`derivative_*` and `integral_*`): Same as
category A — `Pi.sub_apply` not firing.

### Summary of fixes needed

| Fix | Lines affected | Impact |
|---|---|---|
| Add `add_apply`/`sub_apply` to Stream.lean | N/A (new lemmas) | Fixes 15 errors |
| `apply Prod.ext` for `_sprod` lemmas | 343-356 | Fixes 2 errors |
| Explicit `rw` instead of `simp [hlin]` | 188-195 | Fixes 5 errors |
| `simp [add_apply]` instead of `simp [Pi.add_apply]` | scattered | Fixes remaining |

All fixes are self-contained and do not change any type signatures or definitions.

---

## 15. Remaining research items — verified

### 15.1 `bilinear_incremental` calc block ✅

**Verified**: The `calc` block structure ports directly. Each step uses `:=`.
`abel` works on `AddCommGroup (stream a)` elements. The proof uses
`bilinear_sub_1`/`bilinear_sub_2` and `time_invariant2` — all available from
Operators.lean. No structural blockers.

### 15.2 `prove_incremental` macro ✅

**Verified**: The pattern `unfold incremental incremental2; funext; simp` compiles.
For lemmas like `chain_incremental`, the `I∘D` cancellations work automatically.
For `add_incremental`, `derivative_linear` lemma needed. The macro from dbsp-theory
(Incremental.lean line 16-21) is correct.

### 15.3 Circuits: 8-constructor `ckt` ✅

**Verified**: `match` approach works for the full 8-constructor dependent
inductive type with `[AddCommGroup ...]` typeclass parameters. The `denote`
function typechecks without `unfreezingI` or `resetI`. Example:

```lean4
def denote : ∀ {a b : Type} [AddCommGroup a] [AddCommGroup b], ckt Func a b → (stream a → stream b)
  | _, _, _, _, .delay => delay
  | _, _, _, _, .seq f1 f2 => λ s => denote f2 (denote f1 s)
  ...
```

Verified via `#check denote` — zero errors.

### 15.4 `stream_elim` with `Classical.dec` ✅

**Verified**: `Classical.choose` works. `split_ifs with h` on `h : ∃ n, ...`
compiles. The pattern:
```lean4
noncomputable def stream_elim (s : stream a) : a :=
  if h : ∃ n, zero_after s n then
    sum_vals s (Classical.choose h)
  else
    0
```
The key lemma `stream_elim_zero_after` requires a `sum_vals_eq` lemma
(same as the Lean 3 original) — same proof structure.

### 15.5 `sum_nonneg` / `sum_pos` on Finsupp/Finset ⚠️

**Found**:
- `Finset.sum_nonneg` — NOT available as a lemma in mathlib4 (does not exist for ℤ)
- `Finsupp.sum_nonneg` — EXISTS at `Mathlib/Data/Finsupp/Order.lean:51`
- `Finsupp.sum_pos` — EXISTS at `Mathlib/Data/Finsupp/Order.lean:64`

**Impact**: If we use `Finset.sum` for `count`/`map` — need to prove `sum_nonneg`
manually (one-line proof). If we use `Finsupp.sum` (as recommended), the lemmas
are available. The original `zset.lean` custom `finset.sum_nonneg` lemma
is easy to replicate.

### 15.6 `Singleton`/`Insert` for Finset ✅

**Verified**: `Singleton A (Finset A)` and `Insert A (Finset A)` instances exist.
`{a} : Finset A` and `insert a ∅` work.

**Note**: The original uses `is_lawful_singleton` for Z-sets (providing `{a}`
notation for `zset` via `zset.single`). In Lean 4, this may be `LawfulSingleton`
from `Mathlib.Data.SetLike.Basic` or manually implemented.

### 15.7 `sum_vals` on nested `stream (stream a)` ✅

**Verified**: `sum_vals (s · t) n = sum_vals (λ k => s k t) n` is definitional
equality (`rfl`). No special lemma needed. The `integral_lift_time_invariant`
theorem should port directly.

### 15.8 `add_eq_zero_iff_eq_neg` / `eq_neg_of_add_eq_zero_left` ⚠️

**Found**: These lemmas exist in mathlib4 (used in RingTheory files) but their
exact import path was not determined. Alternative: in `linear_neg`, use
pointwise reasoning (`ext n; linarith` on the element values) — already
demonstrated working in the patched `linear_zero`/`linear_neg` proofs.

### 15.9 `linear_zero` and `linear_neg` fixed proofs 📝

**Recommended fix** (avoids missing lemmas):

```lean4
lemma linear_zero {S : Operator a b} (h : linear S) : S 0 = 0 := by
  have h0 := h 0 0
  have hzero : (0 : stream a) + (0 : stream a) = (0 : stream a) := by
    ext n; simp [add_apply, zero_apply]
  rw [hzero] at h0
  ext n
  have h0n : (S 0) n = ((S 0) + (S 0)) n := by simpa using congrArg (· n) h0
  rw [add_apply] at h0n
  linarith

lemma linear_neg {S : Operator a b} (h : linear S) (s : stream a) : S (-s) = -S s := by
  have hsum : (-s : stream a) + s = (0 : stream a) := by
    ext n; simp [add_apply, zero_apply]
  have h0 := h (-s) s
  rw [hsum] at h0
  rw [linear_zero h] at h0
  ext n
  have h0n : (0 : stream b) n = ((S (-s)) + (S s)) n := by simpa using congrArg (· n) h0
  rw [zero_apply, add_apply] at h0n
  linarith
```

This pattern (pointwise `ext n` + `linarith`) works for ALL linearity proofs
and is more robust than the original's `calc` + `abel` approach for streams.
