# DBSP Theory — Lean 3 → Lean 4 Porting Plan

## Source

[`vladimir-vg/database-stream-processing-theory`](https://github.com/vladimir-vg/database-stream-processing-theory) — Lean 3
formalization of DBSP (Database Stream Processing), based on the paper
["A Simple and Efficient Approach to Incremental View Maintenance"](https://arxiv.org/abs/2203.16684).

## Target

`semantics/Semantics/` — Lean 4 (v4.29.1), mathlib4 dependency.

## Project structure (target)

```
semantics/
├── Main.lean                     # Entry point: imports Semantics.DBSP
├── lakefile.toml                 # + mathlib dependency
├── docs/
│   ├── lean3-to-learn4-porting-resources.md
│   └── preliminary-porting-plan.md
└── Semantics/
    ├── DBSP.lean                 # Umbrella import
    ├── Stream.lean               # Phase 1
    ├── Operators.lean            # Phase 1
    ├── Linear.lean               # Phase 1
    ├── Incremental.lean          # Phase 2 (hardest core)
    ├── ZSet.lean                 # Phase 3 (simplified — Finsupp)
    ├── Relational.lean           # Phase 4
    ├── RelationalIncremental.lean # Phase 4
    ├── StreamElim.lean           # Phase 5
    ├── Circuits.lean             # Phase 5
    ├── Aggregation.lean          # Phase 5
    ├── Recursive.lean            # Phase 5
    └── RelationalExample.lean    # Phase 6
```

## Dependency graph

```
         Stream.lean
             │
      Operators.lean ──────────────────────┐
             │                             │
        Linear.lean                        │
             │                             │
     Incremental.lean ─────────┐           │
             │                 │           │
     StreamElim.lean ──────────┤           │
             │                 │           │
        Circuits.lean ─────────┤           │
                               │           │
     ZSet.lean                 │           │
        │                      │           │
    Relational.lean ───────────┤           │
        │                      │           │
 RelationalIncremental.lean ───┘           │
        │                                  │
   Aggregation.lean                        │
        │                                  │
    Recursive.lean                         │
        │                                  │
 RelationalExample.lean────────────────────┘
```

## Key design decisions

1. **`z⁻¹` notation → plain `delay`**. Lean 4's `⁻¹` is built-in for group inverses
   (`a⁻¹`), conflicting with `AddCommGroup` instances on streams. Use the function name
   `delay` directly.

2. **Use `dbsp-theory/Dbsp/` as reference**. Existing partial port of core files (Stream,
   Operators) is correct and well-written. Use as structural guide but rewrite proofs where
   needed (Linear.lean has ~20 fixable proof errors — see §14 of porting notes).

3. **`DFinsupp` → `Finsupp`**. Since all Z-set fibers are `ℤ` (constant type), `A →₀ ℤ`
   (Finsupp) is simpler and has better mathlib4 API support. Equivalent to the original
   `Π₀ (_:A), ℤ` but with cleaner constructors and lemmas. **Massive simplification**:
   `Finsupp.sum_add_index` replaces ~20 lines of custom sum lemmas; `Finsupp.sum` + `SMul ℤ`
   reduces `flatmap` to one line.

4. **`abbrev` for `zset`, not `def`**. Finsupp instances (`AddCommGroup`, `Zero`, etc.) are
   invisible through `def` aliases. Use `abbrev zset A := A →₀ ℤ`.

5. **`noncomputable section` for ZSet and everything downstream**. Finsupp operations
   (`+`, `-`, `single`) are noncomputable in Lean 4 (use `Classical.decEq` internally).
   All files from ZSet.lean onward must be under `noncomputable section`.

---

## Phase 0: Setup

- Add `mathlib` dependency to `lakefile.toml` (match `v4.29.1`):
  ```toml
  [[require]]
  name = "mathlib"
  git = "https://github.com/leanprover-community/mathlib4"
  rev = "v4.29.1"
  ```
- Create `Semantics/` directory
- Verify empty build compiles: `lake build`

## Phase 1: Core Theory

Files: `Stream.lean`, `Operators.lean`, `Linear.lean`

**Overall risk: Low** for Stream + Operators (dbsp-theory ports work).
**Medium** for Linear (proofs need known fixes).

### Stream.lean (~130 lines)
- `stream a := Nat → a`
- `agree_upto`, reflexivity/symmetry/transitivity
- `cutting` namespace: `cut`, `cut_cut`, `agree_upto_cut`
- Key proofs: `agree_everywhere_eq`, `agree_upto_extend`
- **No changes needed** from dbsp-theory reference

### Operators.lean (~460 lines)
- `Operator`, `Operator2`, `lifting` (`↑↑`), `lifting2` (`↑²`)
- `delay` (was `z⁻¹`), `sprod`, `uncurry_op`
- `time_invariant`, `causal`, `strict`
- `nth`, `fix`, `fix_eq`, `fix_unique`
- `fix2`, `causal_nested`, `strict2`, `fix2_eq`
- `feedback_ckt` lemmas, `lifting_delay_strict2`
- **No structural changes needed** (only `z⁻¹` notation dropped)

### Linear.lean (~370 lines) — KNOWN FIXES NEEDED

Reference from dbsp-theory has ~20 proof errors — all fixable with 3 patterns:

**Fix 1: `add_apply`/`sub_apply` lemmas**. DO NOT put in `Stream.lean` (where `Add`/`Sub`
instances don't exist yet). Add right after `AddCommGroup (stream a)` in `Linear.lean`:
```lean4
@[simp] lemma add_apply (s1 s2 : stream a) (n : Nat) : (s1 + s2) n = s1 n + s2 n := rfl
@[simp] lemma sub_apply (s1 s2 : stream a) (n : Nat) : (s1 - s2) n = s1 n - s2 n := rfl
```

**Fix 2: `derivative_sprod` / `integral_sprod`**. After `ext t; simp`, goal splits into
`.fst`/`.snd` subgoals. Old proof treats them as one. Fix:
```lean4
funext t; apply Prod.ext
· -- fst
  ...
· -- snd
  ...
```

**Fix 3: `linear_zero` / `linear_neg`**. Avoid `add_eq_zero_iff_eq_neg` (import uncertain).
Use pointwise `ext n; linarith` pattern instead (see §15.9 of porting notes).

**Fix 4: `feedback_linear` calc block**. `simp [hlin]` doesn't apply `linear` hypothesis.
Use explicit `rw [hlin x y]` for each step.

## Phase 2: Incremental.lean (~580 lines)

**High complexity.** The most involved core file. Only 21 lines exist in dbsp-theory as a
macro skeleton. **Risk downgraded from initial estimate**: `calc` syntax and `abel` confirmed
working (§7 of porting notes); `prove_incremental` macro confirmed viable (§6).

### Key sub-tasks

1. **Definitions**: `incremental` (postfix `^Δ`), `incremental2` (postfix `^Δ2`)
2. **`prove_incremental` tactic**: Verified working as Lean 4 macro. Use when appropriate;
   write explicit `funext; simp` proofs for critical lemmas (see §6 of porting notes).
3. **Bijection**: `incremental_inversion_l`, `incremental_inversion_r`, `incremental_bijection`
4. **Push lemmas**: `integrate_push`, `derivative_push`, `I_push`, `D_push`, `D_push2`
5. **Composition**: `chain_incremental`, `incremental_comp`, `add_incremental`
6. **Cycle/fix**: `cycle_body_strict`, `cycle_body_incremental_strict`, `cycle_incremental` — the
   key theorem that incrementalization commutes with fixpoint cycles
7. **`bilinear_incremental`**: 20+ line `calc` proof — **confirmed porting directly**
   (§15.1 of porting notes). `abel` works on `AddCommGroup (stream a)` elements.
8. **LTI**: `lti_incremental` — if Q is LTI, Q^Δ = Q
9. **Causality**: ~15 lemmas: `causal_incremental`, `causal_incremental2`,
   `causal_nested_incremental`, `causal_lifting2_incremental`, etc.
10. **Convenience**: `lifting2_incremental_comp`, `lifting2_incremental_sum`

## Phase 3: ZSet.lean (~400 lines)

**Risk: MEDIUM** (downgraded from initial "highest"). Key simplifications discovered:
- `Finsupp.sum_add_index` replaces the 20-line `general_sum_linear` lemma (1 call instead)
- `flatmap` via `Finsupp.sum` + `SMul ℤ` — one line instead of manual `dfinsupp.mk`
- No `PartialOrder` instance diamond — mathlib4 doesn't provide one for Finsupp

**Requirements**: `noncomputable section` (all Finsupp ops are noncomputable),
`abbrev zset` (not `def` — instances must be visible).

### Finsupp API mapping (verified)

| Lean 3 DFinsupp | Lean 4 Finsupp | Notes |
|---|---|---|
| `Π₀ (_:A), ℤ` | `A →₀ ℤ` | |
| `dfinsupp.mk s (λ a, f a)` | `⟨s, f, h⟩` where `h : ∀ a, a ∈ s ↔ f a ≠ 0` | Condition changed (both directions) |
| `dfinsupp.mk s f` (one direction) | `Finsupp.onFinset s f (λ a h => ...)` | `h : f a ≠ 0 → a ∈ s` |
| `dfinsupp.single a 1` | `Finsupp.single a 1` | **noncomputable** |
| `m a` (application) | `m a` (via `FunLike`) | same |
| `dfinsupp.support` | `Finsupp.support` | returns `Finset A` |
| `add_comm_group` instance | Provided by mathlib4 | **noncomputable** |
| `general_sum_linear` (custom) | `Finsupp.sum_add_index` | **built-in, 1 call replaces 20 lines** |
| `flatmap` (custom mk+bUnion) | `Finsupp.sum m (λ a n => n • f a)` | uses `SMul ℤ (A →₀ ℤ)` |
| `count` via `Finset.sum` | `Finsupp.sum m (λ _ n => n)` | `Finsupp.sum_add_index` gives `count_linear` |

### Key sub-tasks

1. `zset A := A →₀ ℤ`, notation `Z[A]`
2. Instance `AddCommGroup Z[A]` — already in mathlib4, `abbrev` makes it visible
3. Custom `PartialOrder` — no conflict with mathlib4 (doesn't exist), freely definable
4. `empty` (`∅`), `single` (`{a}`), `insert` — set notation for Z-sets
5. `from_set`, `to_set`, `graph`, `elements`
6. `is_set`, `is_bag`, `fun_positive`, `fun_positive2`
7. `elem_mp`, `not_elem_mp`
8. `distinct` and its properties (`distinct_apply`, `distinct_is_set`, etc.)
9. `flatmap` — **one-liner**: `Finsupp.sum m (λ a n => n • f a)`
10. `map` — special case of `flatmap` with `f a = {f a}`
11. `flatmap_linear`, `count_linear` — **trivial** via `Finsupp.sum_add_index`
12. `map_is_card`, `map_at_nonneg` (use `Finsupp.sum_nonneg` from `Finsupp/Order.lean:51`),
    `map_at_pos` (use `Finsupp.sum_pos` from `Finsupp/Order.lean:64`)

### Eliminated complexity

The following original lemmas are **NOT NEEDED**:
- `general_sum_linear` → `Finsupp.sum_add_index`
- `add_support` → `Finsupp.support_add`
- `sum_union_zero_l` → `Finsupp.sum_add_index`
- `finset.sum_nonneg` (custom) → `Finsupp.sum_nonneg` (built-in)
- `finset.sum_pos` (custom) → `Finsupp.sum_pos` (built-in)

## Phase 4: Relational Operators

**Medium risk.** Depends on ZSet correctness.

### Relational.lean
- `query`, `union`, `map`, `filter`, `product`, `equi_join`, `intersect`, `difference`, `group_by`
- All `_pos` theorems
- All `distinct_comm` / `distinct_dedup` theorems
- `distinct` commuting with operators under `is_bag` condition

### RelationalIncremental.lean
- `distinct_incremental` with `distinct_H` / `distinct_H_at` helper
- `flatmap_incremental`, `map_incremental` — use `lti_incremental`
- `equi_join_incremental` — uses `bilinear_incremental`
- `filter_incremental` — uses `lti_incremental`

## Phase 5: Advanced Features

**Medium-low risk.** Built on solid foundation.

### StreamElim.lean
- `δ0` (Dirac delta stream), `zero_after`, `drop`
- `stream_elim` — **noncomputable**, mark with `noncomputable`
- Uses `Classical.choice` instead of `classical.prop_decidable`

### Circuits.lean (~300 lines)
- Parameterized by `Func` and `Func_denote` (like a functor/signature)
- Inductive `ckt` with constructors: `delay`, `derivative`, `integral`, `incremental`,
  `lifting`, `seq`, `par`, `feedback`
- `denote` — interpreter; `unfreezingI { induction c }` → **`match c with`** (verified on full
  8-constructor type, §15.3 of porting notes). `match` handles dependent typeclass parameters
  without explicit `generalizing`.
- `ckt_causal`, `is_strict` (returns `Subtype` with optional strictness proof)
- `recursive_opt` and `recursive_opt_ok`
- `incrementalize` and `incrementalize_ok`

### Aggregation.lean
- `count`, `count_linear`, `count_ok`
- `zset.sum` (over `ℚ`), `sum_linear`, `sum_ok`
- Uses `Finset.sum` with `Finsupp`

### Recursive.lean
- `recursive_fixpoint`, `approxs` — uses `Nat.iterate` notation `f^[n]`
  (import `Mathlib.Logic.Function.Iterate`)
- Key lemma: `Function.Commute.iterate_self` (file: `Logic/Function/Iterate.lean:154`)
- `seminaive` evaluation
- `seminaive_equiv`, `seminaive_ok`

## Phase 6: Integration

- Create `DBSP.lean` umbrella import:
  ```lean
  import Semantics.Stream
  import Semantics.Operators
  import Semantics.Linear
  import Semantics.Incremental
  import Semantics.ZSet
  import Semantics.Relational
  import Semantics.RelationalIncremental
  import Semantics.StreamElim
  import Semantics.Circuits
  import Semantics.Aggregation
  import Semantics.Recursive
  import Semantics.RelationalExample
  ```
- Verify `Main.lean` compiles
- `RelationalExample.lean` — self-contained optimization example; good integration test

## Verification strategy

- **Incremental builds**: `lake build` after each file to catch errors early
- **LSP diagnostics**: Use `lean-lsp` tools for hover info, goal inspection, diagnostics
- **Local search**: `lean_local_search` to verify mathlib4 lemma names exist
- **State search**: `lean_state_search` or `lean_hammer_premise` for difficult proof goals

## Top 5 risks (updated after investigation)

| # | Risk | Phase | Status | Mitigation |
|---|------|-------|--------|------------|
| 1 | `add_apply`/`sub_apply` placement — Stream.lean doesn't have `Add`/`Sub` instances | 1 | **NEW** | Define in Linear.lean after `AddCommGroup (stream a)` instance |
| 2 | `derivative_sprod`/`integral_sprod` — `ext t; simp` splits into `.fst`/`.snd` subgoals | 1 | **NEW** | Use `funext t; apply Prod.ext` to handle subgoals separately |
| 3 | `Algebra/BigOperators/Basic.olean` not in pre-built mathlib cache for v4.29.1 | 3,5 | **NEW** | Use `Finset.sum` as function call (no `∑` notation); `Finsupp.sum` preferred where possible |
| 4 | `add_eq_zero_iff_eq_neg` import path not determined | 1 | **NEW** | Use pointwise `ext n; linarith` pattern for `linear_zero`/`linear_neg` (see §15.9 of porting notes) |
| 5 | Dependent induction in circuits — `induction c` doesn't generalize type params | 5 | **RESOLVED** | Use `match c with` — verified on 8-constructor `ckt` (see §15.3 of porting notes) |

### Previously listed risks — NOW RESOLVED

| Risk | Resolution |
|------|------------|
| Finsupp API mismatch | `Finsupp.sum_add_index` + `SMul ℤ` massively simplify the port |
| Instance diamond (Finsupp PartialOrder) | mathlib4 doesn't provide one — no conflict |
| `prove_incremental` macro | Compiles, pattern confirmed working |
| `bilinear_incremental` calc/abel | Syntax and `abel` confirmed |
| `unfreezingI` pattern | `match` works, no explicit `generalizing` needed |
