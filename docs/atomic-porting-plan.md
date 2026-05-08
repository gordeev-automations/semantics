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

## Phase 3: ZSet.lean (~280 lines → simplified from 350 by Finsupp)

Port from `src/zset.lean`. **CRITICAL**: use `Finsupp`, not `DFinsupp`. All operations are
noncomputable.

**Key adaptations from porting notes §1:**
- `abbrev zset A := A →₀ ℤ` (NOT `def` — instances invisible through `def`)
- `noncomputable section` for entire file and all downstream files
- `Finsupp.sum_add_index` replaces `general_sum_linear` (eliminates ~20 lines of custom lemmas)
- `flatmap` via `Finsupp.sum m (λ a n => n • f a)` — one-liner
- No `PartialOrder` instance exists in mathlib4 for `Finsupp ℤ` — define manually

### Step 3.1 — `abbrev zset`, notation `Z[A]`, `noncomputable section`
```
noncomputable section
abbrev zset (A : Type) [DecidableEq A] := A →₀ ℤ
notation "Z[" T "]" => zset T
```
**Adaptation:** `abbrev` not `def`, `A →₀ ℤ` not `Π₀ (_:A), ℤ`.

### Step 3.2 — `add_apply`, `sub_apply`, `neg_apply` simp lemmas
```
namespace zset
@[simp] lemma add_apply, sub_apply, neg_apply
```
**Adaptation:** `Finsupp` provides these but wrapping them for `zset` ensures simp
works on the abbreviation.

### Step 3.3 — `empty`, `single`, `insert` helpers and instances
```
def empty : Z[A] := 0
instance : EmptyCollection Z[A] := ⟨zset.empty⟩
def single (a : A) : Z[A] := Finsupp.single a 1
instance : Singleton A Z[A] := ⟨zset.single⟩
def insert (a : A) (m : Z[A]) : Z[A] := m + {a}
instance : Insert A Z[A] := ⟨zset.insert⟩
@[simp] lemma empty_apply, single_apply, insert_apply
```
**Adaptation:** `Finsupp.single` is noncomputable. `Finsupp.single` needs `DecidableEq A`.

### Step 3.4 — `graph`, `graph_list`, display helpers
```
def graph (m : Z[A]) : Multiset (A × ℤ) := ...
def graph_list [LinearOrder A] (m : Z[A]) : List (A ×ₗ ℤ) := ...
def elements [LinearOrder A] (m : Z[A]) : List A := ...
```
**Adaptation:** Display helpers are low priority. Port if used; can skip initially.

### Step 3.5 — `PartialOrder` instance
```
instance po : PartialOrder Z[A] :=
  { le := λ m1 m2, ∀ a, m1 a ≤ m2 a, ... }
lemma zset_le_ext (m1 m2 : Z[A]) : m1 ≤ m2 = (∀ a, m1 a ≤ m2 a) := rfl
```
**Adaptation:** mathlib4 has no `PartialOrder` for `Finsupp ℤ`. Custom instance — no diamonds.

### Step 3.6 — `from_set`, `to_set`, elem/apply lemmas
```
def from_set (s : Finset A) : Z[A] := ...
def to_set (m : Z[A]) : Finset A := m.support
@[simp] lemma from_set_apply, from_set_support, to_from_set
lemma elem_to_set, elem_from_set
```
**Adaptation:** `from_set` via `Finsupp.onFinset` (avoids `Finsupp.mk` proof obligation).

### Step 3.7 — `is_set`, `is_bag`, `fun_positive`, `fun_positive2`
```
def is_set (m : Z[A]) := ∀ a, a ∈ m → m a = 1
def is_bag (m : Z[A]) := 0 ≤ m
def fun_positive (f : Z[A] → Z[B]) := ∀ m, is_bag m → is_bag (f m)
def fun_positive2 (f : Z[A] → Z[B] → Z[C]) := ∀ m1 m2, is_bag m1 → is_bag m2 → is_bag (f m1 m2)
lemma elem_mp, not_elem_mp
lemma is_set_or, is_set_0, set_is_bag
lemma elem_single, support_single
```
**Adaptation:** `a ∈ m` from `Finsupp` via `a ∈ m.support`. `0 ≤ m` uses `PartialOrder`.

### Step 3.8 — `distinct` and its lemmas (~25 lines)
```
def distinct (m : Z[A]) : Z[A] :=
  Finsupp.onFinset (m.support.filter (λ a, m a > 0)) (λ a, 1) (λ a => ...)
@[simp] lemma distinct_apply (m : Z[A]) (a : A) : distinct m a = if m a > 0 then 1 else 0
```
**Adaptation:** Use `Finsupp.onFinset` instead of `dfinsupp.mk`.

### Step 3.9 — `flatmap` via `Finsupp.sum` + `SMul ℤ` (~10 lines)
```
def flatmap (f : A → Z[B]) (m : Z[A]) : Z[B] :=
  Finsupp.sum m (λ a n => n • f a)
```
**Adaptation:** This is the BIG simplification. Original was 15+ lines with `flatmap_at`,
`dfinsupp.mk`, `bUnion`. Lean4: one line.

### Step 3.10 — `flatmap_linear`, `flatmap_0`
```
theorem flatmap_0 : flatmap f 0 = 0 := rfl
theorem flatmap_linear (m1 m2 : Z[A]) : flatmap f (m1 + m2) = flatmap f m1 + flatmap f m2 := by
  unfold flatmap; apply Finsupp.sum_add_index <;> simp
```
**Adaptation:** `Finsupp.sum_add_index` replaces `general_sum_linear`. One-liner!

### Step 3.11 — `flatmap_from_set_card`, `map_from_set_card`
**Adaptation:** These lemmas use `Finset.filter`/`Finset.card`. Port directly.

### Step 3.12 — `map` and `map_linear`
```
def map (f : A → B) (m : Z[A]) : Z[B] := flatmap (λ a, {f a}) m
theorem map_linear (f : A → B) (m1 m2 : Z[A]) : map f (m1 + m2) = map f m1 + map f m2 :=
  flatmap_linear _
```

### Step 3.13 — `map_apply`, `map_is_card`
```
lemma map_apply (m : Z[A]) (b : B) : map f m b = m.support.sum (λ a, if f a = b then m a else 0)
lemma map_is_card (s : Finset A) (b : B) : map f (from_set s) b = (s.val.map f).count b
```

### Step 3.14 — `finset.sum_nonneg` / `finset.sum_pos` for `ℤ`
**Adaptation:** mathlib4 has `Finsupp.sum_nonneg`/`Finsupp.sum_pos` in
`Mathlib/Data/Finsupp/Order.lean`. If using `Finset.sum`, prove custom lemmas (one-liners).

### Step 3.15 — `map_at_nonneg`, `map_at_pos`
```
lemma map_at_nonneg (f : A → B) (m : Z[A]) (b : B) (hpos : is_bag m) :
    0 ≤ flatmap (λ a, {f a}) m b := ...
lemma map_at_pos (f : A → B) (m : Z[A]) (b : B) (hpos : is_bag m) :
    0 < flatmap (λ a, {f a}) m b ↔ ∃ a, a ∈ m ∧ f a = b := ...
```

### Step 3.16 — `add_comm_group` instance for `zset`
```
instance zset_add_comm_group : AddCommGroup Z[A] := by
  unfold zset; infer_instance
```
**Adaptation:** Since `zset` is `abbrev`, this should be inferrable. Check if needed.

---

## Phase 4.1: Relational.lean (~360 lines, 12 steps)

Port from `src/relational.lean`. Depends on `ZSet` + `Linear`.

All definitions take `[DecidableEq A]` parameters. Under `noncomputable section` (inherited
from ZSet).

### Step 4.1.1 — `distinct` lemmas for sets
```
lemma distinct_is_set (m : Z[A]) : is_set (distinct m)
lemma distinct_is_bag (m : Z[A]) : is_bag (distinct m)
lemma distinct_set_id (m : Z[A]) (h : is_set m) : distinct m = m
@[simp] lemma distinct_0 : distinct (0 : Z[A]) = 0
lemma distinct_elem (m : Z[A]) (hpos : is_bag m) (a : A) : a ∈ distinct m ↔ a ∈ m
lemma distinct_pos : fun_positive (@distinct A _)
```

### Step 4.1.2 — `query` type, `union` with instance
```
def query (A B : Type) := Operator Z[A] Z[B]
def union (m1 m2 : Z[A]) := distinct (m1 + m2)
instance zset_union : HasUnion Z[A] := ⟨union⟩
lemma union_apply, union_eq
theorem union_ok (s1 s2 : Finset A) : to_set (from_set s1 ∪ from_set s2) = s1 ∪ s2
theorem union_pos : fun_positive2 (@union A _)
```

### Step 4.1.3 — `map_ok`, `map_pos`
```
theorem map_ok (f : A → B) (s : Finset A) : (zset.map f (from_set s)).support = s.image f
theorem map_pos (f : A → B) : fun_positive (zset.map f)
```

### Step 4.1.4 — `filter` with lemmas
```
def filter (p : A → Prop) [DecidablePred p] (m : Z[A]) : Z[A] := ...
lemma filter_support, filter_apply
theorem filter_ok (s : Finset A) : to_set (filter p (from_set s)) = s.filter p
theorem filter_linear : ∀ m1 m2, filter p (m1 + m2) = filter p m1 + filter p m2
theorem filter_pos : fun_positive (filter p)
lemma filter_0 : filter p 0 = 0
```
**Adaptation:** Use `Finsupp.onFinset` for `filter`.

### Step 4.1.5 — `product` with lemmas
```
def product (m1 : Z[A]) (m2 : Z[B]) : Z[A × B] :=
  Finsupp.onFinset (Finset.product m1.support m2.support) (λ ab => m1 ab.1 * m2 ab.2) ...
@[simp] lemma product_apply (m1 m2) (ab : A × B) : product m1 m2 ab = m1 ab.1 * m2 ab.2
theorem product_ok (s1 s2) : to_set (product (from_set s1) (from_set s2)) = Finset.product s1 s2
theorem product_bilinear : bilinear (@product A B _ _)
theorem product_pos : fun_positive2 (@product A B _ _)
@[simp] lemma product_0 : product 0 0 = 0
```
**Adaptation:** Use `Finsupp.onFinset` instead of `dfinsupp.mk` for product support.

### Step 4.1.6 — `equi_join` with lemmas
```
def equi_join (π1 : A → C) (π2 : B → C) (m1 : Z[A]) (m2 : Z[B]) : Z[A × B] :=
  filter (λ t, π1 t.1 = π2 t.2) (product m1 m2)
@[simp] lemma equi_join_apply
theorem equi_join_bilinear : bilinear (equi_join π1 π2)
theorem equi_join_pos : fun_positive2 (equi_join π1 π2)
@[simp] lemma equi_join_0_l, equi_join_0_r
```

### Step 4.1.7 — `intersect` with lemmas
```
def intersect (m1 m2 : Z[A]) : Z[A] :=
  Finsupp.onFinset (m1.support ∩ m2.support) (λ a => m1 a * m2 a) ...
instance : HasInter Z[A] := ⟨intersect⟩
@[simp] lemma intersect_apply, intersect_0, intersect_support
theorem intersect_ok (s1 s2) : to_set (from_set s1 ∩ from_set s2) = s1 ∩ s2
theorem intersect_pos : fun_positive2 ((∩) : Z[A] → Z[A] → Z[A])
theorem intersect_bilinear : bilinear ((∩) : Z[A] → Z[A] → Z[A])
```

### Step 4.1.8 — `difference`
```
def difference (m1 m2 : Z[A]) : Z[A] := distinct (m1 - m2)
theorem difference_ok (s1 s2 : Finset A) :
  to_set (difference (from_set s1) (from_set s2)) = s1 \ s2
```

### Step 4.1.9 — `group_by` with lemmas
```
def group_by (p : A → K) : Z[A] → Π₀ (_:K), Z[A] := ...
@[simp] lemma group_by_apply, group_by_support, elem_group_by
lemma group_by_linear (m1 m2 : Z[A]) : group_by p (m1 + m2) = group_by p m1 + group_by p m2
```
**Adaptation:** `group_by` uses `DFinsupp` for the output. This is the ONE place where
DFinsupp is still used. Port as-is with `DFinsupp`.

### Step 4.1.10 — `filter_distinct_comm`, `product_distinct_comm`, `join_distinct_comm`, `intersect_distinct_comm`
(~40 lines of `distinct` commutation lemmas)
```
lemma filter_distinct_comm (p : A → Prop) [DecidablePred p] (i : Z[A]) :
  filter p (distinct i) = distinct (filter p i)
theorem product_distinct_comm (i1 : Z[A]) (i2 : Z[B]) (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
  product (distinct i1) (distinct i2) = distinct (product i1 i2)
theorem join_distinct_comm (π1 π2) (i1 i2) (hpos1 hpos2) : ...
theorem intersect_distinct_comm (i1 i2) (hpos1 hpos2) : ...
```
**Adaptation:** Proofs use `ext a, simp` + `nlinarith`. Works directly.

### Step 4.1.11 — `map_inj_distinct_comm`, `map_distinct_dedup`
(~30 lines)
```
theorem map_inj_distinct_comm (f : A → B) [Function.Injective f] (i : Z[A]) (hpos : is_bag i) :
  distinct (zset.map f i) = zset.map f (distinct i)
theorem map_distinct_dedup (f : A → B) (i : Z[A]) (hpos : is_bag i) :
  distinct (zset.map f (distinct i)) = distinct (zset.map f i)
```

### Step 4.1.12 — `distinct_idem`, `filter_distinct_dedup`, `add_distinct_dedup`, `product_distinct_dedup`, `join_distinct_dedup`, `intersect_distinct_dedup`
(~35 lines)
```
@[simp] lemma distinct_idem (i : Z[A]) : distinct (distinct i) = distinct i
theorem add_distinct_dedup (i1 i2) (hpos1 hpos2) : distinct (distinct i1 + distinct i2) = distinct (i1 + i2)
theorem product_distinct_dedup (i1 i2) (hpos1 hpos2) : ...
theorem join_distinct_dedup (π1 π2 i1 i2) (hpos1 hpos2) : ...
theorem intersect_distinct_dedup (i1 i2) (hpos1 hpos2) : ...
```

---

## Phase 4.2: RelationalIncremental.lean (~85 lines, 5 steps)

Port from `src/relational_incremental.lean`. Depends on `Relational` + `Incremental`.

All under `noncomputable section`.

### Step 4.2.1 — `distinct_H_at`, `distinct_H`, `distinct_H_apply`
```
def distinct_H_at (i d : Z[A]) : A → ℤ :=
  λ x, if 0 < i x ∧ (i + d) x ≤ 0 then -1 else if i x ≤ 0 ∧ 0 < (i + d) x then 1 else 0
def distinct_H (i d : Z[A]) : Z[A] :=
  Finsupp.onFinset (i.support ∪ d.support) (distinct_H_at i d) ...
@[simp] lemma distinct_H_apply (i d : Z[A]) (x : A) : distinct_H i d x = distinct_H_at i d x
```
**Adaptation:** Use `Finsupp.onFinset` instead of `dfinsupp.mk`.

### Step 4.2.2 — `distinct_incremental` / `distinct_incremental_ok`
```
def distinct_incremental : stream Z[A] → stream Z[A] :=
  λ d, (↑²distinct_H) (delay (I d)) d
theorem distinct_incremental_ok : (↑↑distinct)^Δ = @distinct_incremental A _
```
**Adaptation:** Port the `conv_lhs` + `split_ifs` proof directly. Uses `integral_unfold`,
`lifting_time_invariant`, `integral_time_invariant`, `add_comm`.

### Step 4.2.3 — `flatmap_incremental`, `map_incremental`
```
@[simp] lemma flatmap_incremental (f : A → Z[B]) : ↑↑(zset.flatmap f)^Δ = ↑↑(zset.flatmap f) := by
  apply lti_incremental; apply lifting_lti; apply flatmap_linear
@[simp] lemma map_incremental (f : A → B) : ↑↑(zset.map f)^Δ = ↑↑(zset.map f) :=
  flatmap_incremental _
```

### Step 4.2.4 — `equi_join_incremental`
```
theorem equi_join_incremental (π1 : A → C) (π2 : B → C) :
    ↑²(equi_join π1 π2)^Δ2 = times_incremental ↑²(equi_join π1 π2) := by
  rw [bilinear_incremental (↑²(equi_join π1 π2))]; ...
```
**Adaptation:** Uses `bilinear_incremental` from Incremental.lean. Need to prove
`time_invariant (uncurry_op ↑²(equi_join ...))`.

### Step 4.2.5 — `filter_incremental`
```
@[simp] lemma filter_incremental (p : A → Prop) [DecidablePred p] :
    ↑↑(filter p)^Δ = ↑↑(filter p) := by
  apply lti_incremental; apply lifting_lti; apply filter_linear
```

---

## Phase 5.1: StreamElim.lean (~215 lines, 13 steps)

Port from `src/stream_elim.lean`. Depends on `Stream` + `Linear` + `Incremental`.

Not under `noncomputable section` (works on generic `AddCommGroup a`).

### Step 5.1.1 — `δ0`, `δ0_apply`, `δ0_0`
```
section zero
variable {a : Type} [Zero a]
def δ0 (x : a) : stream a := λ t => if t = 0 then x else 0
@[simp] lemma δ0_apply, δ0_0
```

### Step 5.1.2 — `zero_after`, `zero_after_ge`, `δ0_zero_after`
```
def zero_after (s : stream a) (n : Nat) := ∀ t ≥ n, s t = 0
lemma zero_after_ge, δ0_zero_after
```

### Step 5.1.3 — `drop`, `sum_vals_split`
```
def drop (k : Nat) (s : stream a) : stream a := λ n => s (k + n)
lemma sum_vals_split (s : stream a) (n k : Nat) : sum_vals s (n + k) = sum_vals s n + sum_vals (drop n s) k
```

### Step 5.1.4 — `sum_vals_zero_ge`, `sum_vals_eq`
```
lemma sum_vals_zero_ge (s n m) (hz : zero_after s n) (hge : m ≥ n) : sum_vals s n = sum_vals s m
lemma sum_vals_eq (s n1 n2) (hz1 : zero_after s n1) (hz2 : zero_after s n2) : sum_vals s n1 = sum_vals s n2
```

### Step 5.1.5 — `stream_elim` (noncomputable)
```
noncomputable def stream_elim (s : stream a) : a :=
  if h : ∃ n, zero_after s n then sum_vals s (Classical.choose h) else 0
notation "∫ " => stream_elim
lemma stream_elim_zero_after (s n) (pf : zero_after s n) : stream_elim s = sum_vals s n
```
**Adaptation:** `Classical.choose` not `classical.some`. `if h : ...` not
`classical.prop_decidable`.

### Step 5.1.6 — `stream_elim_0`, `stream_elim_delta`
```
@[simp] lemma stream_elim_0 : ∫ (0 : stream a) = 0
theorem stream_elim_delta (x : a) : ∫ (δ0 x) = x
```

### Step 5.1.7 — `delta_linear`, `delta_incremental`
```
theorem delta_linear (x y : a) : δ0 (x + y) = δ0 x + δ0 y
@[simp] lemma delta_incremental : ↑↑(@δ0 a _)^Δ = ↑↑δ0
```

### Step 5.1.8 — `sum_vals_linear`, `sum_zero_after`, `sub_zero_after`
```
lemma sum_vals_linear (s1 s2 : stream a) (n : Nat) : sum_vals (s1 + s2) n = sum_vals s1 n + sum_vals s2 n
lemma sum_zero_after, sub_zero_after
```

### Step 5.1.9 — `stream_elim_linear`
```
theorem stream_elim_linear (s1 s2 n1 pf1 n2 pf2) : ∫ (s1 + s2) = ∫ s1 + ∫ s2
```

### Step 5.1.10 — `stream_elim_time_invariant`
```
lemma stream_elim_time_invariant : time_invariant ↑↑(@stream_elim a _)
```

### Step 5.1.11 — `integral_zero`, `integral_zero'`, `integral_nested_unfold`
**Adaptation:** The commented-out `example` about `↑↑stream_elim^Δ = ↑↑stream_elim` being
unprovable — keep the comment as documentation.

### Step 5.1.12 — `integral_delta`, `integral_delta_apply`
```
lemma integral_delta (x : a) : I (δ0 x) = λ _n => x
@[simp] lemma integral_delta_apply (x : a) (n : Nat) : I (δ0 x) n = x
```

### Step 5.1.13 — `nested_zpp`
```
lemma nested_zpp (Q : Operator a b) (hti : time_invariant Q) : ∫ (Q (δ0 0)) = 0
```

---

## Phase 5.2: Circuits.lean (~240 lines, 9 steps)

Port from `src/circuits.lean`. Depends on `Operators` + `Linear` + `StreamElim` + `Incremental`.

**Key adaptation from porting notes §5:** Use `match` instead of `induction` for the
`denote` function (avoid `unfreezingI`/`resetI`).

### Step 5.2.1 — Inductive `ckt` type (8 constructors)
```
namespace ckt
section ckts
parameter (Func : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type)
parameter (Func_denote : ∀ {a b : Type} [AddCommGroup a] [AddCommGroup b], Func a b → (a → b))

inductive ckt : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type 1
  | delay {a : Type} [AddCommGroup a] : ckt a a
  | derivative {a : Type} [AddCommGroup a] : ckt a a
  | integral {a : Type} [AddCommGroup a] : ckt a a
  | incremental {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : ckt a b) : ckt a b
  | lifting {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : Func a b) : ckt a b
  | seq {a b c : Type} [AddCommGroup a] [AddCommGroup b] [AddCommGroup c] (f1 : ckt a b) (f2 : ckt b c) : ckt a c
  | par {a₁ b₁ a₂ b₂ : Type} [AddCommGroup a₁] [AddCommGroup a₂] [AddCommGroup b₁] [AddCommGroup b₂]
      (f1 : ckt a₁ b₁) (f2 : ckt a₂ b₂) : ckt (a₁ × a₂) (b₁ × b₂)
  | feedback {a b : Type} [AddCommGroup a] [AddCommGroup b] (F : ckt (a × b) b) : ckt a b
```
**Adaptation:** `parameter` → `variable`. Unsure about the scope of `Func` — it needs to
be available in all definitions.

### Step 5.2.2 — `denote` function (via `match`)
```
def denote (c : ckt a b) : (stream a → stream b) :=
  match c with
  | .delay => delay
  | .derivative => D
  | .integral => I
  | .incremental f => (denote f)^Δ
  | .lifting f => ↑↑(Func_denote f)
  | .seq f1 f2 => λ s => denote f2 (denote f1 s)
  | .par f1 f2 => uncurry_op (λ x1 x2, sprod (denote f1 x1, denote f2 x2))
  | .feedback F => λ s => fix (λ α => denote F (sprod (s, delay α)))
```
**Adaptation:** `match` with `.` dot notation for constructors. No `unfreezingI`/`resetI` needed.

### Step 5.2.3 — `equiv`, `equiv_refl/symm/trans`, notation lemmas
```
def equiv (f1 f2 : ckt a b) := denote f1 = denote f2
infix " === " => equiv
@[refl] lemma equiv_refl, @[symm] lemma equiv_symm, @[trans] lemma equiv_trans
```

### Step 5.2.4 — Denotation lemma for each constructor
```
@[simp] lemma denote_delay : denote (.delay : ckt a a) = delay
@[simp] lemma denote_derivative, denote_integral, denote_incremental
@[simp] lemma denote_lifting (f : Func a b) : denote (.lifting f) = ↑↑(Func_denote f)
@[simp] lemma denote_seq (f1 f2) : denote (.seq f1 f2) = λ x => denote f2 (denote f1 x)
@[simp] lemma denote_par, denote_feedback
```

### Step 5.2.5 — `ckt_causal`
```
def ckt_causal (f : ckt a b) : causal (denote f) := by
  induction f with
  | delay => apply delay_causal
  | seq f1 f2 ih1 ih2 => apply causal_comp_causal; assumption
  ...
```
**Adaptation:** Use `induction` with cases (not dependent — this is a Prop proof, so
`induction` works fine). Only `denote` needed `match`.

### Step 5.2.6 — `is_strict`
```
def is_strict (f : ckt a b) : {b : Bool // b → strict (denote f)} := ...
```
**Adaptation:** Returns `Subtype`. `use true`, `use false` for each case.

### Step 5.2.7 — `seq_assoc`
```
theorem seq_assoc (f1 f2 f3) : seq (seq f1 f2) f3 === seq f1 (seq f2 f3) := by
  unfold equiv; simp
```

### Step 5.2.8 — `recursive_opt` + `recursive_opt_ok`
(~40 lines)
```
def recursive_opt (opt : ∀ {a b} [AddCommGroup a] [AddCommGroup b], ckt a b → Option (ckt a b))
    : ckt a b → ckt a b := ...
theorem recursive_opt_ok ...(opt preserves equiv)... : ∀ f, recursive_opt opt f === f
```
**Adaptation:** `Option.get_or_else` (capitalized differently in Lean4). Induction on
circuit structure.

### Step 5.2.9 — `incrementalize` + `incrementalize_ok`
(~40 lines)
```
def incrementalize (is_linear : ...) (c : ckt a b) : ckt a b := ...
theorem incrementalize_ok (f : ckt a b) : denote (incrementalize f) = (denote f)^Δ
```
**Adaptation:** Uses `cycle_incremental`, `incremental_comp`, `causal2`, `ckt_causal`.
Complex proof — port the `unfreezingI { induction f }` structure with `induction f generalizing ...`.

---

## Phase 5.3: Aggregation.lean (~50 lines, 4 steps)

Port from `src/aggregation.lean`. Depends on `Relational`.

Under `noncomputable section`.

### Step 5.3.1 — `count`, `count'`
```
def count (m : Z[A]) : ℤ := Finsupp.sum m (λ _ n => n)
def count' : Z[A] → Z[ℤ] := λ m => {count m}
```
**Adaptation:** `Finsupp.sum` replaces `Finset.sum` over support. Much cleaner.

### Step 5.3.2 — `count_ok`, `count_linear`, `count'_ok`
```
theorem count_ok (s : Finset A) : count (from_set s) = s.card := by
  unfold count from_set; simp
theorem count_linear (m1 m2 : Z[A]) : count (m1 + m2) = count m1 + count m2 := by
  unfold count; apply Finsupp.sum_add_index <;> simp
theorem count'_ok (s : Finset A) : to_set (count' (from_set s)) = {s.card}
```

### Step 5.3.3 — `zset.sum`, `sum'` (for ℚ)
```
def zset.sum (m : Z[ℚ]) : ℚ := Finsupp.sum m (λ a n => a * n)
def sum' : Z[ℚ] → Z[ℚ] := λ m => {zset.sum m}
```
**Adaptation:** `Finsupp.sum` + multiplication. `n` is `ℤ`, needs `↑n : ℚ` cast.

### Step 5.3.4 — `sum_ok`, `sum_linear`, `sum'_ok`
```
theorem sum_ok (s : Finset ℚ) : zset.sum (from_set s) = Finset.sum s (λ a => a)
theorem sum_linear (m1 m2 : Z[ℚ]) : zset.sum (m1 + m2) = zset.sum m1 + zset.sum m2
theorem sum'_ok (s : Finset ℚ) : to_set (sum' (from_set s)) = {Finset.sum s (λ a => a)}
```
**Adaptation:** `sum_linear` uses `general_sum_linear` in original → use `Finsupp.sum_add_index`.

---

## Phase 5.4: Recursive.lean (~105 lines, 8 steps)

Port from `src/recursive.lean`. Depends on `Relational` + `RelationalIncremental` + `StreamElim`.

Under `noncomputable section`. Uses `Function.Commute.iterate_self` (verified in mathlib4).

### Step 5.4.1 — `approxs`, `approxs_unfold`
```
variable (R : Z[A] → Z[A])
private def approxs : stream Z[A] := fix (λ (o : stream Z[A]), ↑↑R (delay o))
lemma approxs_unfold : approxs R = ↑↑R (delay (approxs R)) := by
  unfold approxs; apply fix_eq; apply causal_strict_strict; simp; apply delay_strict
```

### Step 5.4.2 — `recursive_fixpoint`
```
noncomputable def recursive_fixpoint : Z[A] := ∫ (D (approxs R))
```

### Step 5.4.3 — `approxs_apply`, `approxs_unfold_succ`
```
lemma approxs_apply (n : Nat) : approxs R n = (R^[n.succ]) 0 := ...
lemma approxs_unfold_succ (n : Nat) : approxs R n.succ = R (approxs R n) := ...
```
**Adaptation:** `R^[n]` uses `Nat.iterate`. `Function.Commute.iterate_self R` available
at `Mathlib/Logic/Function/Iterate.lean:154`.

### Step 5.4.4 — `eq_succ_is_fixpoint`, `derivative_approx_almost_zero`
```
private lemma eq_succ_is_fixpoint (n) (heqn : R^[n.succ] 0 = R^[n] 0) : ...
lemma derivative_approx_almost_zero (n) (heqn : ...) : zero_after (D (approxs R)) n.succ
```

### Step 5.4.5 — `recursive_fixpoint_ok`
```
theorem recursive_fixpoint_ok (n) (heqn : R^[n.succ] 0 = R^[n] 0) :
    recursive_fixpoint R = (R^[n]) 0
```

### Step 5.4.6 — `naive`, `seminaive`
```
variable (R : Z[B] → Z[A] → Z[A])
noncomputable def naive : Z[B] → Z[A] :=
  λ i => ∫ (D (fix (λ (o : stream Z[A]), ↑²R (I (δ0 i)) (delay o))))
noncomputable def seminaive : Z[B] → Z[A] :=
  λ i => ∫ (fix (λ (o : stream Z[A]), (↑²R)^Δ2 (δ0 i) (delay o)))
```

### Step 5.4.7 — `seminaive_equiv`
```
theorem seminaive_equiv : seminaive R = naive R := by
  ext x; unfold naive seminaive; ...; rw [cycle_incremental]; ...
```
**Adaptation:** `local attribute [reducible] incremental` — use `unfold incremental` instead.

### Step 5.4.8 — `naive_ok`, `seminaive_ok`
```
theorem naive_ok (i) (n) (heqn : (R i)^[n.succ] 0 = ((R i)^[n]) 0) :
    naive R i = ((R i)^[n]) 0
theorem seminaive_ok (i) (n) (heqn : ...) : seminaive R i = ((R i)^[n]) 0 := by
  rw [seminaive_equiv, naive_ok]
```

---

## Phase 6: RelationalExample.lean (~128 lines, 11 steps)

Port from `src/relational_example.lean`. Depends on `Incremental` + `Relational` + `RelationalIncremental`.

Under `noncomputable section`.

### Step 6.1 — `schema` class
```
class schema := (T R : Type) (σT : T → Prop) (σR : R → Prop)
  (T1X T2Y Id : Type) (π1 : T → T1X × Id) (π2 : R → Id × T2Y)
def πxy (S : schema) (t : (S.T1X × S.Id) × (S.Id × S.T2Y)) : S.T1X × S.T2Y := (t.1.1, t.2.2)
class schema_ok (S : schema) :=
  (i1 : DecidableEq S.T) ... (i7 : DecidableEq S.Id)
```
**Adaptation:** `class` not `class`. `decidable_eq` → `DecidableEq`. The `schema_ok`
class provides all `DecidableEq` instances.

### Step 6.2 — `t1`, `t2`, `V` (the example query)
```
def t1 (S : schema) [schema_ok S] : Z[S.T] → Z[S.T1X × S.Id] :=
  λ t => distinct (map S.π1 (distinct (filter S.σT (distinct t))))
def t2 (S : schema) [schema_ok S] : Z[S.R] → Z[S.Id × S.T2Y] := ...
def V (S : schema) [schema_ok S] : Z[S.T] → Z[S.R] → Z[S.T1X × S.T2Y] := ...
```

### Step 6.3 — `pos_equiv`, `pos_equiv2` with notations
```
def pos_equiv {A B} [DecidableEq A] [DecidableEq B] (f1 f2 : Z[A] → Z[B]) :=
  ∀ i, is_bag i → f1 i = f2 i
infix " =≤= " => pos_equiv
def pos_equiv2 ... infix " =≤2= " => pos_equiv2
```

### Step 6.4 — `same` with `===` notation
```
def same {A : Type} (x y : A) := x = y
lemma same_def, same_intro, same_elim
infix " === " => same
@[irreducible] attribute [irreducible] same
```

### Step 6.5 — `sig` structure
```
structure sig (A : Type) (p : A → Prop) := (witness : A) (pf : p witness)
```

### Step 6.6 — `t1_opt_goal`, `t1_opt`, `t1_opt_ok`
(~15 lines)
```
def t1_opt_goal (S : schema) [schema_ok S] : sig ... := by
  econstructor; intros t hpos; ...; rw [filter_distinct_dedup, map_distinct_dedup]; ...
def t1_opt ... def t1_opt_ok ...
```

### Step 6.7 — `t2_opt_goal`, `t2_opt`, `t2_opt_ok`

### Step 6.8 — `v_opt_goal`, `Vopt`, `v_opt_ok`
```
def Vopt (t1 t2) := distinct $ map (πxy S) (equi_join Prod.snd Prod.fst
  (map S.π1 (filter S.σT t1)) (map S.π2 (filter S.σR t2)))
lemma v_opt_ok : V S =≤2= Vopt S
```

### Step 6.9 — `v_lifted`, `VΔ1`, `VΔ1_ok`
```
def VΔ1 (t1 : stream Z[S.T]) (t2 : stream Z[S.R]) := ...
lemma VΔ1_ok : (↑²(Vopt S))^Δ2 = VΔ1 S
```

### Step 6.10 — `VΔ`, `VΔ_ok`
```
def VΔ (t1 t2) := distinct_incremental $ ↑↑(map $ πxy S) $
  times_incremental (↑²(equi_join Prod.snd Prod.fst)) ...
theorem VΔ_ok : (↑²(Vopt S))^Δ2 = VΔ S
```
**Adaptation:** Uses `distinct_incremental_ok` and `equi_join_incremental` from
RelationalIncremental.

---

## Summary table (updated)

| File | Steps | ~Lines | Source | Key risk |
|------|-------|--------|--------|----------|
| Stream.lean | 8 | ~130 | `src/stream.lean` | — |
| Operators.lean | 16 | ~460 | `src/operators.lean` | `delay` not `z⁻¹`; `nth` private |
| Linear.lean | 22 | ~380 | `src/linear.lean` ⚠️ NOT dbsp-theory | `feedback_time_invariant`, `feedback_linear`, `integral_derivative`, `_sprod`, `_lift_comm` proofs |
| Incremental.lean | 24 | ~580 | `src/incremental.lean` | `bilinear_incremental` calc, `cycle_incremental` |
| ZSet.lean | 16 | ~280 | `src/zset.lean` → Finsupp | `abbrev` vs `def`, noncomputable, `Finsupp.onFinset` |
| Relational.lean | 12 | ~360 | `src/relational.lean` | `Finsupp.onFinset` for product/filter/intersect; `DFinsupp` for `group_by` only |
| RelationalIncremental.lean | 5 | ~85 | `src/relational_incremental.lean` | `distinct_incremental_ok` conv_lhs proof |
| StreamElim.lean | 13 | ~215 | `src/stream_elim.lean` | `Classical.choose`, `zero_after` propagation |
| Circuits.lean | 9 | ~240 | `src/circuits.lean` | `match` not induction for `denote`; `incrementalize_ok` proof |
| Aggregation.lean | 4 | ~50 | `src/aggregation.lean` | `Finsupp.sum` for count/sum |
| Recursive.lean | 8 | ~105 | `src/recursive.lean` | `Function.Commute.iterate_self`; `Nat.iterate` notation |
| RelationalExample.lean | 11 | ~128 | `src/relational_example.lean` | `irreducible` attribute; `sig` structure |
| **TOTAL** | **~148** | **~3013** | **Lean3 direct** | |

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

## ZSet/Finsupp critical notes

1. `abbrev zset A := A →₀ ℤ` — **NOT** `def` (instances invisible through `def`)
2. `noncomputable section` for ZSet and ALL downstream files
3. `Finsupp.sum_add_index` replaces `general_sum_linear` (eliminates ~20 lines)
4. `flatmap` via `Finsupp.sum m (λ a n => n • f a)` — one-liner
5. `Finsupp.onFinset` for constructing Z-sets with controlled support
6. `Finsupp.single` is noncomputable — fine for formalization
7. `group_by` still uses `DFinsupp` for output — port as-is
8. No `PartialOrder` for `Finsupp ℤ` in mathlib4 — define manually
9. `Finsupp.sum_nonneg`/`sum_pos` exist in `Mathlib/Data/Finsupp/Order.lean`

## Circuits critical notes

1. `denote` function: use `match c with` not `induction c` (avoids dependent pattern matching)
2. `ckt_causal` and `is_strict`: use `induction f` (Prop-level — works fine)
3. `incrementalize_ok`: use `induction f generalizing a b` (explicit type generalization)
4. `parameter Func / Func_denote` → `variable (Func : ...) (Func_denote : ...)`
5. `Option.get_or_else` → `Option.getOrElse` (check exact API)
