# Atomic Porting Plan — DBSP Lean 3 → Lean 4 (v3)

**Key principles:**
1. Port **directly from Lean3 source** (`src/*.lean`), NEVER from dbsp-theory
2. Add **ONE definition or tightly-related lemma group** per step
3. `lake build` **after every step** — fix errors before moving on
4. Zero-tolerance for errors at any step

**Lean3 source:** `https://github.com/vladimir-vg/database-stream-processing-theory/tree/main/src`

---

## Phase 0: Setup

### Step 0.1 — Verify empty build

`lake build` → 0 errors with 12 empty modules + umbrella `Semantics.lean`.

---

## Phase 1.1: Stream.lean (8 steps, ~130 lines)

Port from `src/stream.lean`.

### Step 1.1.1 — `stream`, `agree_upto`, `stream_ext`
```
def stream (a : Type u) : Type u := Nat → a
variable {a : Type u}
def agree_upto (n : Nat) (s₁ s₂ : stream a) := ∀ t, t ≤ n → s₁ t = s₂ t
@[ext] theorem stream_ext {s1 s2 : stream a} (h : ∀ n, s1 n = s2 n) : s1 = s2
```
**Adaptation:** `:=`, `Nat`, `∀ t, t ≤ n →`, `funext; apply h`

### Step 1.1.2 — `Zero` instance
```
instance [Zero a] : Zero (stream a) where zero _ := 0
@[simp] lemma zero_apply [Zero a] (n : Nat) : (0 : stream a) n = 0
```
**Adaptation:** Lean4 `Zero` typeclass, `:= rfl`

### Step 1.1.3 — `agree_refl`, `agree_symm`, `agree_trans`
Three fundamental lemmas about `agree_upto`.
**Adaptation:** `omega` for arithmetic, `rw` instead of `rewrite`

### Step 1.1.4 — `agree_everywhere_eq`, `agree_upto_weaken`, `agree_upto_weaken1`
**Adaptation:** `↔` syntax, `funext n`, `omega`

### Step 1.1.5 — `agree_upto_0`, `agree_upto_extend`
**Adaptation:** `cases h with | inl hle' => ... | inr hi => ...`

### Step 1.1.6 — `namespace cutting`, `cut`, `cut_at_0`, `cut_0`
**Adaptation:** `cut s t := λ i => if i < t then s i else 0`, `split_ifs with h`

### Step 1.1.7 — `cut_cut`, `cut_comm`, `cut_idem`
**Adaptation:** `Nat.min_comm`, `simp` for `min t t`

### Step 1.1.8 — `agree_upto_cut`, `cut_agree_succ`, `agree_with_cut`
**Adaptation:** `congrArg (· t) heq`, `cases t with | zero => ... | succ t => ...`

---

## Phase 1.2: Operators.lean (16 steps, ~460 lines)

Port from `src/operators.lean`. **CRITICAL:** use `delay` not `z⁻¹`.

### Step 1.2.1 — `Operator`, `Operator2`, `lifting`+`↑↑`, `lifting_eq`
```
@[reducible] def Operator (a b : Type u) : Type u := stream a → stream b
@[reducible] def Operator2 (a b c : Type u) : Type u := stream a → stream b → stream c
def lifting {a b : Type} (f : a → b) : Operator a b := λ s n => f (s n)
prefix:max "↑↑" => lifting
@[simp] lemma lifting_eq {a b : Type} (f : a → b) (s : stream a) (n : Nat) : (↑↑f) s n = f (s n) := rfl
```
**Adaptation:** `prefix:max`, `:= rfl`

### Step 1.2.2 — `lifting2`+`↑²`, `lifting2_apply`, `lifting_id`
```
def lifting2 {a b c : Type} (f : a → b → c) : Operator2 a b c := λ s1 s2 n => f (s1 n) (s2 n)
prefix:max "↑²" => lifting2
@[simp] lemma lifting2_apply ... := rfl
@[simp] lemma lifting_id {a : Type} : lifting (λ (x:a) => x) = id := rfl
```

### Step 1.2.3 — `sprod`, `CoeTC`, `sprod_apply`, `uncurry_op`, `uncurry_op_intro`
```
def sprod {a b : Type} (s : stream a × stream b) : stream (a × b) := λ n => (s.1 n, s.2 n)
instance : CoeTC (stream a × stream b) (stream (a × b)) := ⟨λ s n => (s.1 n, s.2 n)⟩
def uncurry_op (T : Operator2 a b c) : Operator (a × b) c := λ s => T (↑↑Prod.fst s) (↑↑Prod.snd s)
```
**Adaptation:** `CoeTC` not `has_coe`, `funext t; rfl` not `by { funext t, refl }`

### Step 1.2.4 — `lifting_distributivity`, `lifting_comp`, `lifting2_comp`, `lifting2_comp'`
All `:= rfl` proofs.

### Step 1.2.5 — **`delay`** (NO `z⁻¹` notation)
```
def delay : Operator a a := λ s t => if t = 0 then 0 else s (t - 1)
@[simp] lemma delay_t_0, delay_0, delay_succ, delay_sub_1, delay_eq_at
```
**CRITICAL:** `delay` everywhere, no `notation "z⁻¹"`. In `delay_sub_1`: `rw [if_neg (by omega)]`.

### Step 1.2.6 — `time_invariant`, `time_invariant_comp`, `lifting_time_invariance`, `lifting_time_invariant`
```
def time_invariant (S : Operator a b) := ∀ s, S (delay s) = delay (S s)
lemma time_invariant_comp (S : Operator a b) : time_invariant S ↔ S ∘ delay = delay ∘ S
```
**Adaptation:** `delay` not `z⁻¹`, `simp` for composition

### Step 1.2.7 — `time_invariant_0_0/t/zpp`, `lift/delay_time_invariant`, `lifting2_time_invariant`
```
lemma time_invariant_0_0 (S : Operator a b) (h : time_invariant S) : S 0 0 = 0
lemma time_invariant_t ... : S (delay s) t = delay (S s) t
lemma time_invariant_zpp (S : Operator a b) (h : time_invariant S) : S 0 = 0
```

### Step 1.2.8 — `causal` family
```
def causal (S : Operator a b) := ∀ (s s' : stream a), ∀ t, agree_upto t s s' → S s t = S s' t
@[simp] theorem lifting_causal, delay_causal, causal_comp_causal
lemma causal_respects_agree_upto, causal_to_agree
```
**Adaptation:** `omega` for arithmetic bounds

### Step 1.2.9 — `causal2`, `causal2_agree`, `causal_uncurry_op_fixed`
Two-argument causality.

### Step 1.2.10 — `uncurry_op_lifting`, `lifting_lifting2_comp`, `uncurry_op_lifting2`
**Adaptation:** `funext xy t; simp [uncurry_op]`

### Step 1.2.11 — `strict` family
```
def strict (S : Operator a b) := ∀ (s s' : stream a), ∀ t, (∀ i < t, s i = s' i) → S s t = S s' t
theorem strict_unique_zero, strict_causal_to_causal, delay_strict
theorem causal_strict_strict, strict_causal_strict
```

### Step 1.2.12 — `strict_zpp_zero`, `strict_agree_at_next`, `agree_upto_strict_extend`, `delay_succ_upto`
Helper lemmas for strictness.

### Step 1.2.13 — `private nth`, `fix`
```
private def nth (F : Operator a a) : Nat → stream a
  | 0 => F 0
  | n+1 => F (nth F n)
def fix (F : Operator a a) : stream a := λ t => nth F t t
@[simp] lemma nth_0, nth_succ, fix_0
```

### Step 1.2.14 — Fixpoint theorems
```
private lemma and_wlog2
private lemma nth_fix_agree_aux
theorem fix_eq (F : Operator a a) (hstrict : strict F) : fix F = F (fix F)
theorem fixpoints_unique ... : α = β
theorem fix_unique ... : α = fix F
```
**Key theorem.** Proof uses `agree_everywhere_eq`, `agree_upto_0`, `strict_unique_zero`, `agree_upto_strict_extend`.

### Step 1.2.15 — `fix2` section (14 definitions/lemmas)
```
def fix2 (F : Operator (stream a) (stream a)) : stream (stream a)
def causal_nested, def strict2
theorem strict2_is_causal_nested
lemma strict2_agree_0, strict2_eq_0
def agree_upto2, lemma agree_upto2_symm/trans/0/extend/strict_extend
lemma strict_agree2_at_next
private lemma nth_fix2_agree_aux
theorem fix2_eq, agree2_everywhere_eq, fixpoints2_unique, fix2_unique
```

### Step 1.2.16 — `causal_nested_*`, `feedback_ckt_*`
```
theorem lifting_delay_strict2
theorem causal_nested_const/id/comp/lifting
theorem feedback_ckt_body_strict/unfold/causal
```

---

## Phase 1.3: Linear.lean (22 steps, ~380 lines)

**Port directly from Lean3 `src/linear.lean`**, NOT from dbsp-theory. dbsp-theory proofs for `feedback_time_invariant`, `feedback_linear`, `integral_derivative`, `integral_sprod`, `integral_lift_comm` are **broken**.

### Step 1.3.1 — `AddCommGroup` instance + `add_apply`, `sub_apply`, `neg_apply`
```
instance : AddCommGroup (stream a) := by unfold stream; infer_instance
@[simp] lemma add_apply, sub_apply, neg_apply
```
**⚠️ DO NOT put these in Stream.lean** — `Add`/`Sub`/`Neg` instances don't exist there yet.

### Step 1.3.2 — `linear`, `linear_add`, `linear_zero`
```
def linear (S : Operator a b) := ∀ x y, S (x + y) = S x + S y
lemma linear_add, linear_zero
```
**`linear_zero`**: Lean3 uses `simp at h0, apply h0`. In Lean4: `h0 := h 0 0; simp at h0; apply h0`. The `simp` reduces `0+0=0` and gives `S 0 = S 0 + S 0`. Then the goal `S 0 = 0` follows by `apply add_left_eq_self.mp` or equivalent.

### Step 1.3.3 — `linear_neg`, `linear_sub`, `lifted_linear`
**`linear_neg`**: Lean3 uses `add_eq_zero_iff_eq_neg.mp`. In Lean4 this lemma exists in `Mathlib/Algebra/GroupPower`. Alternative: explicit `calc`.

### Step 1.3.4 — `lti`, `lti_operator_zpp`, `bilinear`, `bilinear_sub_1/2`
```
def lti (S : Operator a b) := linear S ∧ time_invariant S
def bilinear {α β γ : Type u} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ] (f : α → β → γ)
```

### Step 1.3.5 — `lifting_bilinear`, `mul_Z_bilinear`, `mul_ring_bilinear`

### Step 1.3.6 — `feedback`, `feedback_strict`, `feedback_unfold`
```
def feedback (S : Operator a a) : Operator a a := λ s => fix (λ α => S (s + delay α))
```
**`feedback_strict`**: uses `feedback_ckt_body_strict` from Operators.

### Step 1.3.7 — `delay_linear`, `add_linear`, `agree_upto_respects_add/sub`
`delay_linear`: `split_ifs <;> simp`. `add_linear`: `abel`.

### Step 1.3.8 — `feedback_time_invariant` ⚠️ PORT FROM LEAN3
Lean3 proof:
```lean3
  rw feedback_unfold, rw<- delay_linear, rw hti, apply delay_succ_upto,
  have h : s + feedback S (delay s) ==n== s + delay (feedback S s) := by
    apply agree_upto_respects_add, reflexivity, assumption,
  have heq := causal_respects_agree_upto _ hcausal _ _ _ h,
  transitivity, assumption, rw<- (feedback_unfold _ hcausal s),
```
**NOT the dbsp-theory version!** dbsp-theory rewrote this incorrectly with `feedback_unfold`, `delay_succ`, `congrArg`.

### Step 1.3.9 — `feedback_causal`
Standard induction on `n` with `feedback_unfold`, `agree_upto_respects_add`, `delay_succ_upto`.

### Step 1.3.10 — `feedback_linear` ⚠️ PORT FROM LEAN3
Lean3 uses `conv_lhs` + `repeat { rw hlin <|> rw delay_linear }` + `abel`.
```lean3
  symm, apply fix_unique, apply feedback_strict hcausal,
  conv_lhs { rw [feedback_unfold _ hcausal s1, feedback_unfold _ hcausal s2] },
  repeat { rw hlin <|> rw delay_linear }, abel,
```
In Lean4: `symm; apply fix_unique; · apply feedback_strict hcausal; · conv => lhs; ...`.

### Step 1.3.11 — `feedback_lti`
Trivial from steps 1.3.10 + 1.3.8.

### Step 1.3.12 — `D`, derivative properties
```
def D : Operator a a := λ s => s - delay s
lemma derivative_causal, derivative_time_invariant, derivative_linear, derivative_lti
```
**`derivative_linear`**: Lean3 uses `funext s, simp, repeat rw delay_linear, abel, simp, rw add_comm`.

### Step 1.3.13 — `I`, `id_causal/time_invariant/lti`, `integral_causal/lti`
```
def I : Operator a a := feedback id
private lemma id_causal, id_time_invariant, id_lti
lemma integral_causal, integral_lti
```

### Step 1.3.14 — `integral_time_invariant/linear`, `integral_unfold`

### Step 1.3.15 — `sum_vals`, helpers, `integral_0`, `integral_sum_vals`, `integral_zpp`
```
def sum_vals (s : stream a) : Nat → a
  | 0 => 0
  | n+1 => s n + sum_vals s n
```

### Step 1.3.16 — `derivative_0/difference_t/zpp`, `add_causal`, `sum_causal[_nested]`

### Step 1.3.17 — `sum_vals_succ_n`, `derivative_integral`
`sum_vals_succ_n`: induction on `t` using `derivative_difference_t`.
`derivative_integral`: `funext t; rw [integral_sum_vals, sum_vals_succ_n]`.

### Step 1.3.18 — `integral_derivative` ⚠️ PORT FROM LEAN3
Lean3:
```lean3
  calc I s - delay (I s) = s + delay (I s) - delay (I s) : by { congr', apply integral_unfold }
  ... = s : by { rw add_sub_cancel }
```
In Lean4: `unfold D; calc ... := by rw [integral_unfold]; ... := by simp`.
**NOT** the `rw` + `simp [sub_apply, add_apply, delay]` from dbsp-theory.

### Step 1.3.19 — `derivative_integral_inverse`, `i_d_comp`, `d_i_comp`

### Step 1.3.20 — `lifting_linear`, `lifting_lti`

### Step 1.3.21 — `derivative_sprod`, `integral_sprod` ⚠️ PORT FROM LEAN3
**`derivative_sprod`** (Lean3):
```lean3
  funext t, simp,
  by_cases (t = 0), { subst t, simp },
  { repeat { rw derivative_difference_t }; try { omega }, simp }
```
In Lean4: `by_cases h : t = 0; · subst t; simp; · have hpos : 0 < t := by omega; simp [D, sprod_apply, sub_apply, delay, h, hpos.ne.symm]`

**`integral_sprod`** (Lean3):
```lean3
  funext t, simp, repeat { rw integral_sum_vals }, simp,
  induction t, { simp }, { simp, rw t_ih, refl }
```

### Step 1.3.22 — `integral_lift_comm`, `integral_fst/snd_comm` ⚠️ PORT FROM LEAN3
**`integral_lift_comm`** (Lean3):
```lean3
  funext t, simp, repeat { rw integral_sum_vals },
  induction t, { simp }, { simp at t_ih ⊢, rw [hlin, t_ih] }
```

---

## Phase 1.4: Incremental.lean (~580 lines)

Port from `src/incremental.lean`. Each step ≈ one theorem.

### Step 1.4.1 — `incremental`, `incremental2`, notations `^Δ`, `^Δ2`
```
def incremental (Q : Operator a b) : Operator a b := λ s => D (Q (I s))
postfix:max "^Δ" => incremental
def incremental2 (Q : Operator2 a b c) : Operator2 a b c := λ s1 s2 => D (Q (I s1) (I s2))
postfix:max "^Δ2" => incremental2
```

### Step 1.4.2 — `incremental_unfold`, `incremental2_unfold`

### Step 1.4.3 — `prove_incremental` macro
```lean4
macro "prove_incremental" : tactic =>
  `(tactic| (unfold incremental incremental2; funext; simp))
```

### Step 1.4.4 — `incremental_inv`, `incremental_inversion_l/r`, `incremental_bijection`
Bijection between `Q` and `Q^Δ`.

### Step 1.4.5 — `delay_invariance`, `integral_invariance`, `derivative_invariance`
Proved via `prove_incremental` or explicit `simpa`.

### Step 1.4.6 — Push lemmas: `integrate_push`, `derivative_push`, `I_push`, `D_push`, `D_push2`

### Step 1.4.7 — `chain_incremental`, `incremental_comp`, `add_incremental`
`add_incremental` needs `rw derivative_linear` after `prove_incremental`.

### Step 1.4.8 — Cycle strictness: `cycle_body_strict`, `cycle_body_integral_strict`, `cycle_body_incremental_strict`

### Step 1.4.9 — `cycle_incremental`
Key theorem: incrementalization commutes with fixpoint cycles.

### Step 1.4.10 — `incremental_sprod`, `lifting_cycle_body_strict2`

### Step 1.4.11 — Nested stream helpers: `sum_vals_nested`, `integral_lift_time_invariant`, `lift_integral_lift_time_invariant`

### Step 1.4.12 — `lifting_delay_linear`, `integral_causal_nested'`, `integral_causal_nested`, `derivative_causal_nested`

### Step 1.4.13 — `cycle_body_strict2`, `cycle_body_incremental_strict2`

### Step 1.4.14 — `lifting_cycle`, `cycle2_incremental`

### Step 1.4.15 — LTI and causality: `lti_incremental`, `I/D/delay_incremental`, `delay_lti`

### Step 1.4.16 — `sprod_time_invariant`, `time_invariant_map_fst/snd`, `time_invariant2`

### Step 1.4.17 — `causal_incremental`, `causal_incremental2`, `causal_nested_incremental`

### Step 1.4.18 — `causal_nested_lifting2[_incremental]`, `causal_lifting2[_incremental]`

### Step 1.4.19 — `lifting2_sum`, `lifting2_incremental_sum`

### Step 1.4.20 — `lifting2_incremental_comp` family (5 lemmas)

### Step 1.4.21 — `incremental_id`, `incremental_id'`

### Step 1.4.22 — `times_incremental`, `bilinear_incremental` (20-line calc block)
**⚠️ Critical**: `calc` block ports directly with `:=` syntax. `abel` works on `AddCommGroup (stream a)`.

### Step 1.4.23 — `bilinear_incremental_forward_proof`, `bilinear_incremental_short_paper_proof`

### Step 1.4.24 — `attribute [irreducible] incremental incremental2`

---

## Phase 3: ZSet.lean (~350 lines)

Port from `src/zset.lean`. Uses `Finsupp` (simplified from `DFinsupp`).

---

## Phase 4: Relational.lean + RelationalIncremental.lean

---

## Phase 5: StreamElim, Circuits, Aggregation, Recursive

---

## Phase 6: RelationalExample + DBSP.lean + Main.lean

---

## Summary table

| File | Steps | ~Lines | Source | Key risk |
|------|-------|--------|--------|----------|
| Stream.lean | 8 | ~130 | `src/stream.lean` | — |
| Operators.lean | 16 | ~460 | `src/operators.lean` | `delay` not `z⁻¹`; `nth` private |
| Linear.lean | 22 | ~380 | `src/linear.lean` ⚠️ NOT dbsp-theory | `feedback_time_invariant`, `feedback_linear`, `integral_derivative`, `_sprod`, `_lift_comm` proofs |
| Incremental.lean | 24 | ~580 | `src/incremental.lean` | `bilinear_incremental` calc, `cycle_incremental` |
| ZSet.lean | — | ~350 | `src/zset.lean` → Finsupp | `abbrev` vs `def`, noncomputable |
| + 7 more files | — | ~1280 | respective Lean3 sources | — |
| **TOTAL** | **~70+** | **~3180** | **Lean3 direct** | |

## CRITICAL: Lessons from dbsp-theory failure

1. **DO NOT copy dbsp-theory** — it has ~20 proof bugs in Linear.lean
2. **Proofs to port directly from Lean3** (not dbsp-theory):
   - `linear_zero`: `simp at h0, apply h0`
   - `linear_neg`: `add_eq_zero_iff_eq_neg.mp`
   - `feedback_time_invariant`: `agree_upto_respects_add` + `causal_respects_agree_upto` + `delay_linear`
   - `feedback_linear`: `conv_lhs` + `repeat { rw hlin <|> rw delay_linear }` + `abel`
   - `integral_derivative`: `calc ... := by rw [integral_unfold]; ... := by simp`
   - `derivative_sprod`: `by_cases t = 0; subst t; simp; ...`
   - `integral_sprod`: `repeat { rw integral_sum_vals }; simp; induction t`
   - `integral_lift_comm`: `rw [integral_sum_vals, integral_sum_vals]; induction t`
3. `delay` not `z⁻¹` — Lean4 `⁻¹` conflicts with group inverses
4. `add_apply`/`sub_apply`/`neg_apply` in Linear.lean, NOT Stream.lean
5. Build after EVERY step — catch errors immediately
