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
    ├── ZSet.lean                 # Phase 3 (riskiest — Finsupp)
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
   Operators, Linear) is correct and well-written. Use as guide but write fresh code.

3. **`DFinsupp` → `Finsupp`**. Since all Z-set fibers are `ℤ` (constant type), `A →₀ ℤ`
   (Finsupp) is simpler and has better mathlib4 API support. Equivalent to the original
   `Π₀ (_:A), ℤ` but with cleaner constructors and lemmas.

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

**Low risk.** Reference from `dbsp-theory/Dbsp/` is solid.

### Stream.lean (~130 lines)
- `stream a := Nat → a`
- `agree_upto`, reflexivity/symmetry/transitivity
- `cutting` namespace: `cut`, `cut_cut`, `agree_upto_cut`
- Key proofs: `agree_everywhere_eq`, `agree_upto_extend`

### Operators.lean (~460 lines)
- `Operator`, `Operator2`, `lifting` (`↑↑`), `lifting2` (`↑²`)
- `delay` (was `z⁻¹`), `sprod`, `uncurry_op`
- `time_invariant`, `causal`, `strict`
- `nth`, `fix`, `fix_eq`, `fix_unique`
- `fix2`, `causal_nested`, `strict2`, `fix2_eq`
- `feedback_ckt` lemmas, `lifting_delay_strict2`

### Linear.lean (~370 lines)
- `linear`, `lti`, `bilinear` properties
- `D` (derivative), `I` (integral via `feedback id`)
- `sum_vals`, `integral_unfold`, `integral_sum_vals`
- `derivative_integral`, `integral_derivative`
- `feedback_causal`, `feedback_lti`
- `lifting_lti`, `integral_lift_comm`

## Phase 2: Incremental.lean (~580 lines)

**High complexity.** The most involved core file. Only 21 lines exist in dbsp-theory as a
macro skeleton.

### Key sub-tasks

1. **Definitions**: `incremental` (postfix `^Δ`), `incremental2` (postfix `^Δ2`)
2. **`prove_incremental` tactic**: Port as a Lean 4 `macro` or write explicit proofs:
   ```lean
   macro "prove_incremental" : tactic =>
     `(tactic| (
       unfold incremental incremental2
       funext
       simp
     ))
   ```
3. **Bijection**: `incremental_inversion_l`, `incremental_inversion_r`, `incremental_bijection`
4. **Push lemmas**: `integrate_push`, `derivative_push`, `I_push`, `D_push`, `D_push2`
5. **Composition**: `chain_incremental`, `incremental_comp`, `add_incremental`
6. **Cycle/fix**: `cycle_body_strict`, `cycle_body_incremental_strict`, `cycle_incremental` — the
   key theorem that incrementalization commutes with fixpoint cycles
7. **`bilinear_incremental`**: 20+ line `calc` proof; verify Lean 4 `calc` syntax
8. **LTI**: `lti_incremental` — if Q is LTI, Q^Δ = Q
9. **Causality**: ~15 lemmas: `causal_incremental`, `causal_incremental2`,
   `causal_nested_incremental`, `causal_lifting2_incremental`, etc.
10. **Convenience**: `lifting2_incremental_comp`, `lifting2_incremental_sum`

### Main risk

The `calc` block in `bilinear_incremental` uses `abel` extensively. Verify Lean 4 `abel` works
on streams.

## Phase 3: ZSet.lean (~400 lines)

**Highest risk.** DFinsupp→Finsupp API change is the biggest API gap.

### Finsupp API mapping

| Lean 3 DFinsupp | Lean 4 Finsupp |
|---|---|
| `Π₀ (_:A), ℤ` | `A →₀ ℤ` |
| `dfinsupp.mk s (λ a, f a)` | `Finsupp.onFinset s f` or `⟨s, f, proof⟩` |
| `dfinsupp.single a 1` | `Finsupp.single a 1` |
| `m a` (application) | `m a` (same) |
| `dfinsupp.support` | `Finsupp.support` (returns `Finset A`) |
| `add_comm_group` instance | Provided by mathlib |
| `.sum` | `.sum` (different interface — takes function of two args) |

### Key sub-tasks

1. `zset A := A →₀ ℤ`, notation `Z[A]`
2. `zset_group` — may already exist; verify no instance diamond
3. `partial_order` instance — check against mathlib's Finsupp partial order
4. `empty` (`∅`), `single` (`{a}`), `insert` — set notation for Z-sets
5. `from_set`, `to_set`, `graph`, `elements`
6. `is_set`, `is_bag`, `fun_positive`, `fun_positive2`
7. `elem_mp`, `not_elem_mp`
8. `distinct` and its properties (`distinct_apply`, `distinct_is_set`, etc.)
9. `flatmap`, `map` with finiteness proofs
10. `sum_linear` / `general_sum_linear` — needs careful Finsupp.sum adaptation
11. `map_is_card`, `map_at_nonneg`, `map_at_pos`

### Main risks

- `Finsupp.sum` takes `f : A → ℤ → G` vs `dfinsupp.sum` which is different
- Instance diamond for `AddCommGroup` and `PartialOrder`
- `finset` vs `Finset` naming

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
- `denote` — interpreter; `unfreezingI { induction c }` → `induction c generalizing a b`
- `ckt_causal`, `is_strict` (returns `Subtype` with optional strictness proof)
- `recursive_opt` and `recursive_opt_ok`
- `incrementalize` and `incrementalize_ok`

### Aggregation.lean
- `count`, `count_linear`, `count_ok`
- `zset.sum` (over `ℚ`), `sum_linear`, `sum_ok`
- Uses `Finset.sum` with `Finsupp`

### Recursive.lean
- `recursive_fixpoint`, `approxs` — uses `Function.iterate` (`R^[n]`)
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

## Top 5 risks (ordered)

| # | Risk | Phase | Mitigation |
|---|------|-------|------------|
| 1 | Finsupp API mismatch — sum/support differ from DFinsupp | 3 | Verify constructors with LSP hover + run isolated tests before writing ZSet.lean |
| 2 | Instance diamond — zset_group/zset_po vs mathlib instances | 3 | Test `AddCommGroup Z[A]` and `PartialOrder Z[A]` in isolation first |
| 3 | `prove_incremental` tactic — macro vs explicit proofs | 2 | Port the existing macro from dbsp-theory, fall back to explicit proofs |
| 4 | `bilinear_incremental` calc block — complex equational reasoning | 2 | Verify `abel` tactic works on streams in Lean 4; may need `simp` workarounds |
| 5 | `unfreezingI` pattern in circuits — dependent induction | 5 | Use `induction c generalizing a b` with explicit motive |
