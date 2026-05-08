# Atomic Porting Plan — DBSP Lean 3 → Lean 4

Каждый шаг = один файл. После каждого шага — проверка `lake build` + `lean_diagnostic_messages`.
Нумерация `<фаза>.<шаг>`. Зависимости между шагами указаны явно.

---

## Phase 0: Setup

### Step 0.1 — Create `Semantics/` directory + configure lakefile

**Действие**: создать директорию `semantics/Semantics/`, добавить mathlib в `lakefile.toml`.

**Что записать в `lakefile.toml`**:
```toml
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.29.1"
```

**Верификация**:
- `lake build` — должен скачать/собрать mathlib (долго при первом запуске), затем успешно собраться (предупреждения о неиспользуемом импорте в `Main.lean` допустимы)
- Ожидаемый результат: `Build completed successfully`

### Step 0.2 — Create empty module files

**Действие**: создать пустые `.lean` файлы с заглушками-импортами согласно dependency graph, чтобы проверить что структура модулей корректна.

**Файлы** (все в `semantics/Semantics/`):
1. `Stream.lean` — `import Mathlib.Tactic`
2. `Operators.lean` — `import Semantics.Stream`
3. `Linear.lean` — `import Semantics.Operators; import Mathlib.Algebra.Group.Defs; import Mathlib.Algebra.Ring.Basic`
4. `Incremental.lean` — `import Semantics.Linear`
5. `ZSet.lean` — `import Mathlib.Data.Finsupp.Basic; import Mathlib.Data.Int.Basic`
6. `Relational.lean` — `import Semantics.ZSet; import Semantics.Linear`
7. `RelationalIncremental.lean` — `import Semantics.Relational; import Semantics.Incremental`
8. `StreamElim.lean` — `import Semantics.Stream; import Semantics.Linear; import Semantics.Incremental`
9. `Circuits.lean` — `import Semantics.Operators; import Semantics.Linear; import Semantics.StreamElim; import Semantics.Incremental`
10. `Aggregation.lean` — `import Semantics.Relational`
11. `Recursive.lean` — `import Semantics.Relational; import Semantics.RelationalIncremental; import Semantics.StreamElim; import Mathlib.Logic.Function.Iterate`
12. `RelationalExample.lean` — `import Semantics.Incremental; import Semantics.Relational; import Semantics.RelationalIncremental`

**Верификация**:
- `lake build` — должно быть успешно (все файлы пустые, только импорты)
- Ожидаемый результат: `Build completed successfully`

---

## Phase 1: Core Theory

Базовая структура: stream, operators, linearity, differentiation/integration.

### Step 1.1 — `Stream.lean` (~130 lines)

**Зависимости**: Step 0.2

**Содержание**:
1. `def stream (a : Type u) : Type u := Nat → a`
2. `def agree_upto (n : Nat) (s₁ s₂ : stream a) := ∀ t, t ≤ n → s₁ t = s₂ t`
3. `instance [Zero a] : Zero (stream a)` + `@[simp] lemma zero_apply`
4. `lemma agree_refl`, `agree_symm`, `agree_trans`
5. `theorem agree_everywhere_eq (s s' : stream a) : s = s' ↔ (∀ n, agree_upto n s s')`
6. `lemma agree_upto_weaken`, `agree_upto_weaken1`
7. `lemma agree_upto_0 (s s' : stream a) : agree_upto 0 s s' ↔ s 0 = s' 0`
8. `lemma agree_upto_extend (n : Nat) (s s' : stream a) (heq : agree_upto n s s') (hnext : s n.succ = s' n.succ) : agree_upto n.succ s s'`
9. `namespace cutting`:
   - `def cut`, `lemma cut_at_0`, `lemma cut_0`
   - `theorem cut_cut`, `cut_comm`, `cut_idem`
   - `theorem agree_upto_cut`, `lemma cut_agree_succ`, `theorem agree_with_cut`

**⚠️ НЕ включать**: `add_apply`, `sub_apply` — для них нет `Add`/`Sub` инстансов в этом файле. Они пойдут в `Linear.lean`.

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Stream.lean`

### Step 1.2 — `Operators.lean` (~460 lines)

**Зависимости**: Step 1.1

**Содержание**:
1. `@[reducible] def Operator (a b : Type u) : Type u := stream a → stream b`
2. `@[reducible] def Operator2 (a b c : Type u) : Type u := stream a → stream b → stream c`
3. `def lifting {a b : Type} (f : a → b) : Operator a b := λ s n => f (s n)` + `prefix:max "↑↑" => lifting`
4. `def lifting2 {a b c : Type} (f : a → b → c) : Operator2 a b c := λ s1 s2 n => f (s1 n) (s2 n)` + `prefix:max "↑²" => lifting2`
5. `def sprod`, `instance CoeTC (stream a × stream b) (stream (a × b))`
6. `def uncurry_op`, `lemma uncurry_op_intro`
7. `theorem lifting_distributivity`, `lifting_comp`, `lifting2_comp`, `lifting2_comp'`
8. `def delay : Operator a a := λ s t => if t = 0 then 0 else s (t - 1)` (БЕЗ `z⁻¹` нотации!)
9. `def time_invariant`, `lemma time_invariant_comp`, `theorem lifting_time_invariance`, `lemma lifting_time_invariant`
10. `lemma time_invariant_0_0`, `lemma time_invariant_t`, `lemma time_invariant_zpp`, `lemma lift_time_invariant`, `lemma delay_time_invariant`, `theorem lifting2_time_invariant`
11. `def causal`, `theorem lifting_causal`, `theorem delay_causal`
12. `theorem causal_comp_causal`, `lemma causal_respects_agree_upto`, `lemma causal_to_agree`
13. `lemma causal2`, `lemma causal2_agree`, `lemma causal_uncurry_op_fixed`
14. `theorem uncurry_op_lifting`, `lemma lifting_lifting2_comp`, `lemma uncurry_op_lifting2`
15. `def strict`, `theorem strict_unique_zero`, `theorem strict_causal_to_causal`, `theorem delay_strict`
16. `theorem causal_strict_strict`, `theorem strict_causal_strict`
17. `lemma strict_zpp_zero`, `lemma strict_agree_at_next`, `lemma agree_upto_strict_extend`, `lemma delay_succ_upto`
18. `private def nth`, `def fix`, `lemma nth_0`, `lemma nth_succ`, `lemma fix_0`
19. `private lemma nth_fix_agree_aux`, `theorem fix_eq`, `theorem fixpoints_unique`, `theorem fix_unique`
20. `section fix2`: `def fix2`, `def causal_nested`, `def strict2`, `theorem strict2_is_causal_nested`, `lemma strict2_agree_0`, `lemma strict2_eq_0`, `def agree_upto2`, `lemma agree_upto2_symm`, `agree_upto2_trans`, `agree_upto2_0`, `agree_upto2_extend`, `agree_upto2_strict_extend`, `lemma strict_agree2_at_next`, `private lemma nth_fix2_agree_aux`, `theorem fix2_eq`, `theorem agree2_everywhere_eq`, `theorem fixpoints2_unique`, `theorem fix2_unique`
21. `theorem lifting_delay_strict2`, `theorem causal_nested_const`, `causal_nested_id`, `causal_nested_comp`, `causal_nested_lifting`
22. `theorem feedback_ckt_body_strict`, `lemma feedback_ckt_unfold`, `theorem feedback_ckt_causal`

**Верификация**:
- `lake build` → 0 errors (допустимы unused section variable warnings)
- `lean_diagnostic_messages Semantics/Operators.lean`

### Step 1.3 — `Linear.lean` (~380 lines)

**Зависимости**: Step 1.2

**Содержание**:
1. `set_option linter.unusedSectionVars false`
2. `instance : AddCommGroup (stream a) := by unfold stream; infer_instance`
3. **КРИТИЧНО**: `@[simp] lemma add_apply (s1 s2 : stream a) (n : Nat) : (s1 + s2) n = s1 n + s2 n := rfl`
4. **КРИТИЧНО**: `@[simp] lemma sub_apply (s1 s2 : stream a) (n : Nat) : (s1 - s2) n = s1 n - s2 n := rfl`
5. `def linear (S : Operator a b) := ∀ x y, S (x + y) = S x + S y`
6. `lemma linear_zero`, `lemma linear_neg`, `lemma linear_sub` — **использовать `ext n; linarith` паттерн (§15.9 портинг-ноутс)**
7. `theorem lifted_linear`, `def lti`, `lemma lti_operator_zpp`
8. `def bilinear`, `lemma bilinear_sub_1`, `lemma bilinear_sub_2`
9. `theorem lifting_bilinear`, `theorem mul_Z_bilinear`, `theorem mul_ring_bilinear`
10. `def feedback`, `theorem feedback_strict`, `theorem feedback_unfold`
11. `lemma delay_linear`, `theorem add_linear`
12. `lemma agree_upto_respects_add`, `agree_upto_respects_sub`
13. `theorem feedback_time_invariant`, `theorem feedback_causal`
14. `theorem feedback_linear` — **использовать явные `rw [hlin x y]` в calc (§14 портинг-ноутс)**
15. `theorem feedback_lti`
16. `def D : Operator a a := λ s => s - delay s`
17. `lemma derivative_causal`, `derivative_time_invariant`, `derivative_linear`, `derivative_lti`
18. `def I : Operator a a := feedback id`
19. `lemma integral_causal`, `integral_lti`, `integral_time_invariant`, `integral_linear`
20. `theorem integral_unfold (s : stream a) : I s = s + delay (I s)`
21. `def sum_vals (s : stream a) : Nat → a`, `lemma sum_vals_0`, `sum_vals_1`, `sum_vals_zero`
22. `lemma integral_0`, `theorem integral_sum_vals`, `lemma integral_zpp`
23. `lemma derivative_0`, `theorem derivative_difference_t`, `lemma derivative_zpp`
24. `lemma add_causal`, `sum_causal`, `sum_causal_nested`
25. `lemma sum_vals_succ_n`, `theorem derivative_integral`, `theorem integral_derivative`
26. `theorem derivative_integral_inverse`, `lemma i_d_comp`, `d_i_comp`
27. `theorem lifting_linear`, `lifting_lti`
28. `lemma derivative_sprod` — **`funext t; apply Prod.ext`**
29. `lemma integral_sprod` — **`funext t; apply Prod.ext`**
30. `lemma integral_lift_comm`, `integral_fst_comm`, `integral_snd_comm`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Linear.lean` → ∅
- Отдельно проверить через `lean_goal` на строках `derivative_sprod` и `integral_sprod` что после `funext t; apply Prod.ext` цели корректны

---

## Phase 2: Incremental

### Step 2.1 — `Incremental.lean` (~580 lines)

**Зависимости**: Step 1.3

**Содержание** (по порядку из оригинального `incremental.lean`):
1. `variable {a b c : Type} [AddCommGroup a] [AddCommGroup b] [AddCommGroup c]`
2. `def incremental (Q : Operator a b) : Operator a b := λ s => D (Q (I s))` + `postfix:max "^Δ" => incremental`
3. `def incremental2 (Q : Operator2 a b c) : Operator2 a b c := λ s1 s2 => D (Q (I s1) (I s2))` + `postfix:max "^Δ2" => incremental2`
4. `lemma incremental_unfold`, `lemma incremental2_unfold`
5. `private def incremental_inv`, `theorem incremental_inversion_l`, `incremental_inversion_r`, `incremental_bijection`
6. `theorem delay_invariance`, `integral_invariance`, `derivative_invariance`
7. `theorem integrate_push`, `derivative_push`, `I_push`, `D_push`, `D_push2`
8. `theorem chain_incremental`, `incremental_comp`, `add_incremental`
9. `lemma cycle_body_strict`, `cycle_body_integral_strict`, `cycle_body_incremental_strict`
10. `theorem cycle_incremental`
11. `lemma incremental_sprod`, `theorem lifting_cycle_body_strict2`
12. `lemma sum_vals_nested`, `integral_lift_time_invariant`, `lift_integral_lift_time_invariant`
13. `lemma lifting_delay_linear`, `integral_causal_nested'`, `integral_causal_nested`, `derivative_causal_nested`
14. `lemma cycle_body_strict2`, `cycle_body_incremental_strict2`
15. `theorem lifting_cycle`, `theorem cycle2_incremental`
16. `theorem lti_incremental`, `I_incremental`, `D_incremental`, `delay_lti`, `delay_incremental`
17. `lemma sprod_time_invariant`, `time_invariant_map_fst`, `time_invariant_map_snd`, `theorem time_invariant2`
18. `theorem causal_incremental`, `causal_incremental2`, `causal_nested_incremental`
19. `theorem causal_nested_lifting2`, `causal_nested_lifting2_incremental`
20. `theorem causal_lifting2`, `causal_lifting2_incremental`
21. `lemma lifting2_sum`, `theorem lifting2_incremental_sum`
22. `lemma lifting2_incremental_comp`, `lifting2_incremental_comp_1'`, `lifting2_incremental_comp_1`, `lifting2_incremental_comp_2`
23. `lemma incremental_id`, `incremental_id'`
24. `section bilinear`: `def times_incremental`, `theorem bilinear_incremental` — **20-строчный `calc` блок**
25. `theorem bilinear_incremental_forward_proof`, `theorem bilinear_incremental_short_paper_proof`
26. `attribute [irreducible] incremental incremental2`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Incremental.lean`
- Отдельно проверить `lean_goal` на строке `bilinear_incremental` — каждая ветка `calc` должна закрываться ровно одним тактиком

---

## Phase 3: Z-Sets

### Step 3.1 — `ZSet.lean` (~350 lines, упрощён благодаря Finsupp)

**Зависимости**: None (не зависит от Phase 1-2, зависит только от mathlib)

**Содержание**:
1. `import Mathlib.Data.Finsupp.Basic; import Mathlib.Data.Int.Basic; import Mathlib.Data.Finset.Basic; import Mathlib.Tactic`
2. `noncomputable section`
3. `abbrev zset (A : Type) [DecidableEq A] := A →₀ ℤ` + `notation "Z[" T "]" => zset T`
4. `namespace zset`
5. `instance : AddCommGroup Z[A] := by infer_instance`
6. `instance : FunLike Z[A] A (λ _ => ℤ) := inferInstance`
7. `@[simp] lemma add_apply`, `sub_apply`, `neg_apply` — они уже есть у Finsupp, но можно переопределить для удобства
8. `protected def empty`, `instance : EmptyCollection Z[A]`
9. `protected def single`, `instance : Singleton A Z[A]`
10. `protected def insert`, `instance : Insert A Z[A]`
11. `@[simp] lemma emptyc_apply`, `single_apply`, `insert_apply`
12. `instance : PartialOrder Z[A]` — **определяем сами, конфликта нет (§1.6 портинг-ноутс)**
13. `instance : Membership A Z[A]`, `lemma elem_eq`, `lemma elem_mp`, `lemma not_elem_mp`
14. `protected def from_set`, `@[simp] lemma from_set_0`, `from_set_apply`, `from_set_support`
15. `protected def to_set`, `lemma elem_to_set`, `elem_from_set`, `to_from_set`
16. `def is_set`, `is_bag`, `fun_positive`, `fun_positive2`
17. `lemma is_set_or`, `is_set_0`, `set_is_bag`
18. `lemma elem_single`, `support_single`
19. `def distinct`, `@[simp] lemma distinct_apply`
20. `section sum_linear`: теперь НЕ НУЖЕН — заменён `Finsupp.sum_add_index`. **Пропускаем**.
21. `section flatmap`:
    - `def flatmap (f : A → Z[B]) (m : Z[A]) : Z[B] := Finsupp.sum m (λ a n => n • f a)` — **одна строка!**
    - `lemma flatmap_0`, `theorem flatmap_linear` — **через `Finsupp.sum_add_index` (§1.4 портинг-ноутс)**
    - `lemma flatmap_from_set_card`, `map_from_set_card`
22. `section map`:
    - `protected def map (f : A → B) (m : Z[A]) : Z[B] := flatmap (λ a => {f a}) m`
    - `lemma flatmap_map_at`, `map_apply`, `theorem map_linear`
    - `lemma map_is_card`
    - `namespace finset`: `lemma sum_nonneg`, `sum_pos` — **только если не найдены в mathlib; иначе использовать `Finsupp.sum_nonneg`/`sum_pos` (§15.5 портинг-ноутс)**
    - `lemma map_at_nonneg`, `map_at_pos`
23. `end zset`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/ZSet.lean`
- Отдельно проверить `lean_goal` на `flatmap_linear` — должно быть тривиально через `Finsupp.sum_add_index`

---

## Phase 4: Relational Operators

### Step 4.1 — `Relational.lean` (~350 lines)

**Зависимости**: Step 3.1, Step 1.3

**Содержание**:
1. `import Semantics.ZSet; import Semantics.Linear; open zset`
2. `lemma distinct_is_set`, `distinct_is_bag`, `distinct_set_id`, `distinct_set_simp`, `distinct_bag_simp`, `distinct_elem`, `distinct_pos`, `distinct_0`
3. `def query (A B : Type) := Operator Z[A] Z[B]`
4. `def union`, `instance HasUnion`, `lemma union_eq`, `union_apply`, `theorem union_ok`, `union_pos`
5. `theorem map_ok`, `map_pos`
6. `section filter`: `def filter`, `lemma filter_support`, `filter_apply`, `theorem filter_ok`, `filter_linear`, `filter_pos`, `filter_0`
7. `section product`: `def product`, `product_apply`, `theorem product_ok`, `product_bilinear`, `product_pos`, `product_0`
8. `section equi_join`: `def equi_join`, `equi_join_apply`, `equi_join_bilinear`, `equi_join_pos`, `equi_join_0_l`, `equi_join_0_r`
9. `def intersect`, `instance HasInter`, `intersect_apply`, `intersect_0`, `intersect_support`, `theorem intersect_ok`, `intersect_pos`, `intersect_bilinear`
10. `def difference`, `theorem difference_ok`
11. `section group_by`: `def group_by`, `group_by_apply`, `group_by_support`, `elem_group_by`, `group_by_linear`
12. `lemma filter_distinct_comm`, `theorem product_distinct_comm`, `join_distinct_comm`, `intersect_distinct_comm`
13. `lemma map_at_distinct_none`, `theorem map_inj_distinct_comm`
14. `lemma distinct_idem`, `theorem filter_distinct_dedup`, `map_distinct_dedup`
15. `theorem add_distinct_dedup`, `product_distinct_dedup`, `join_distinct_dedup`, `intersect_distinct_dedup`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Relational.lean`

### Step 4.2 — `RelationalIncremental.lean` (~120 lines)

**Зависимости**: Step 4.1, Step 2.1

**Содержание**:
1. `import Semantics.Relational; import Semantics.Incremental; open zset`
2. `def distinct_H_at`, `def distinct_H`, `lemma distinct_H_apply`
3. `def distinct_incremental`, `theorem distinct_incremental_ok`
4. `lemma flatmap_incremental`, `map_incremental`, `lifting_map_incremental`, `map_incremental_unfolded`
5. `theorem equi_join_incremental` — использует `bilinear_incremental`
6. `lemma filter_incremental`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/RelationalIncremental.lean`

---

## Phase 5: Advanced Features

### Step 5.1 — `StreamElim.lean` (~130 lines)

**Зависимости**: Step 1.3, Step 2.1

**Содержание**:
1. `import Semantics.Stream; import Semantics.Linear; import Semantics.Incremental`
2. `section zero`: `def δ0`, `lemma δ0_apply`, `δ0_0`, `def zero_after`, `lemma zero_after_ge`, `def δ0_zero_after`
3. `def drop (k : ℕ) (s : stream a) : stream a := λ n => s (k + n)`, `lemma sum_vals_split`
4. `lemma sum_vals_zero_ge`, `sum_vals_eq_helper`, `sum_vals_eq`
5. `noncomputable def stream_elim (s : stream a) : a := if h : ∃ n, zero_after s n then sum_vals s (Classical.choose h) else 0`
6. `notation "∫ " => stream_elim`
7. `lemma stream_elim_zero_after (s : stream a) (n : ℕ) (pf : zero_after s n) : ∫ s = sum_vals s n`
8. `@[simp] lemma stream_elim_0`, `theorem stream_elim_delta`, `theorem delta_linear`
9. `@[simp] lemma delta_incremental`
10. `lemma sum_vals_linear`, `sum_zero_after`, `sub_zero_after`, `theorem stream_elim_linear`
11. `lemma stream_elim_time_invariant`
12. `lemma integral_zero`, `integral_nested_unfold`, `integral_zero'`
13. `example {a: Type} [add_comm_group a] : true` — блок с незавершённым `stream_elim_incremental` — **пропускаем** (в оригинале не доказано)
14. `lemma integral_delta`, `@[simp] lemma integral_delta_apply`
15. `lemma nested_zpp`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/StreamElim.lean`

### Step 5.2 — `Circuits.lean` (~300 lines)

**Зависимости**: Step 1.2, Step 1.3, Step 5.1, Step 2.1

**Содержание**:
1. `import Semantics.Operators; import Semantics.Linear; import Semantics.StreamElim; import Semantics.Incremental`
2. `namespace ckt`, `section ckts`
3. `parameter (Func : ...)`, `parameter (Func_denote : ...)`
4. `inductive ckt : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type 1` — 8 конструкторов
5. `def denote` — **через `match c with`** (не `induction`!) (§15.3 портинг-ноутс)
6. `def equiv (f1 f2 : ckt a b) := denote f1 = denote f2`, `infix " === " => equiv`
7. `lemma equiv_refl`, `equiv_symm`, `equiv_trans`
8. `@[simp] lemma denote_seq`, `denote_par`, `denote_delay`, `denote_derivative`, `denote_incremental`, `denote_integral`, `denote_lifting`, `denote_feedback`
9. `def ckt_causal` — **induction по ckt**
10. `def is_strict` — возвращает `{b : bool // b → strict (denote f)}` (или `Subtype`)
11. `section recursive_opt`: `def recursive_opt`, `lemma recursive_opt_seq`, `recursive_opt_par`, `recursive_opt_feedback`, `recursive_opt_incremental`, `lemma opt_or_else_ok`, `theorem recursive_opt_ok`
12. `section incrementalize`: `parameters (is_linear ...) (is_linear_ok ...)`, `def incrementalize`, `@[simp] lemma incrementalize_*`, `theorem incrementalize_ok`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Circuits.lean`
- Отдельно проверить `lean_goal` на `denote` — все 8 cases должны typecheck
- Отдельно проверить `ckt_causal` — induction должен работать без `unfreezingI`

### Step 5.3 — `Aggregation.lean` (~70 lines)

**Зависимости**: Step 4.1

**Содержание**:
1. `import Semantics.Relational; open zset`
2. `section count`: `def count (m : Z[a]) : ℤ := Finsupp.sum m (λ _ n => n)`, `def count' : Z[a] → Z[ℤ] := λ m => {count m}`
3. `theorem count_ok`, `theorem count_linear` — **через `Finsupp.sum_add_index`**
4. `theorem count'_ok`
5. `namespace zset`:
   - `protected def sum (m : Z[ℚ]) : ℚ := Finset.sum m.support (λ a => a * m a)`
   - `def sum' : Z[ℚ] → Z[ℚ] := λ m => {zset.sum m}`
   - `theorem sum_ok`, `sum_linear`
   - `theorem sum'_ok`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Aggregation.lean`

### Step 5.4 — `Recursive.lean` (~100 lines)

**Зависимости**: Step 4.1, Step 4.2, Step 5.1

**Содержание**:
1. `import Semantics.Relational; import Semantics.RelationalIncremental; import Semantics.StreamElim; import Mathlib.Logic.Function.Iterate; open zset`
2. `section recursion`:
   - `private def approxs : stream Z[a] := fix (λ (o : stream Z[a]), ↑↑R (delay o))`
   - `lemma approxs_unfold`, `lemma approxs_apply` — **использует `Function.Commute.iterate_self` (§4 портинг-ноутс)**
   - `lemma approxs_unfold_succ`
   - `private lemma eq_succ_is_fixpoint`
   - `lemma derivative_approx_almost_zero`
   - `noncomputable def recursive_fixpoint : Z[a] := ∫ (D (approxs R))`
   - `theorem recursive_fixpoint_ok`
3. `section seminaive`:
   - `noncomputable def naive : Z[b] → Z[a] := λ i => ∫ (D (fix (λ (o : stream Z[a]), ↑²R (I (δ0 i)) (delay o))))`
   - `noncomputable def seminaive : Z[b] → Z[a] := λ i => ∫ (fix (λ (o : stream Z[a]), ↑²R^Δ2 (δ0 i) (delay o)))`
   - `local attribute [reducible] incremental`
   - `theorem seminaive_equiv`, `theorem naive_ok`, `theorem seminaive_ok`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/Recursive.lean`

---

## Phase 6: Integration

### Step 6.1 — `RelationalExample.lean` (~200 lines)

**Зависимости**: Step 2.1, Step 4.1, Step 4.2

**Содержание**:
1. `import Semantics.Incremental; import Semantics.Relational; import Semantics.RelationalIncremental; open zset`
2. `class schema`, `class schema_ok`
3. `section instances`: `attribute [instance] i1 i2 ...`
4. `def t1`, `def t2`, `def V`
5. `def pos_equiv`, `def pos_equiv2`, `infix " =≤= " => pos_equiv`, `infix " =≤2= " => pos_equiv2`
6. `def same`, `lemma same_def`, `local attribute [irreducible] same`
7. `lemma same_intro`, `lemma same_elim`, `infix " === " => same`
8. `structure sig (A : Type) (p : A → Prop) := (witness : A) (pf : p witness)`
9. `def t1_opt_goal`, `def t1_opt`, `def t1_opt_ok`
10. `def t2_opt_goal`, `def t2_opt := ...`, `def t2_opt_ok := ...`
11. `def v_opt_goal`, `def Vopt`, `lemma v_opt_ok : V S =≤2= Vopt S`
12. `lemma v_lifted`
13. `def VΔ1`, `lemma VΔ1_ok`
14. `def VΔ`, `theorem VΔ_ok`

**Верификация**:
- `lake build` → 0 errors
- `lean_diagnostic_messages Semantics/RelationalExample.lean`

### Step 6.2 — `DBSP.lean` umbrella import

**Действие**: создать `Semantics/DBSP.lean` с импортами всех модулей:
```lean4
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

**Верификация**:
- `lake build` → 0 errors (все файлы должны перекомпилироваться без ошибок)

### Step 6.3 — Final integration test

**Действие**: обновить `Main.lean`:
```lean4
import Semantics.DBSP

def main : IO Unit :=
  IO.println "DBSP theory ported successfully"
```

**Верификация**:
- `lake build` → 0 errors
- `lake exec semantics` — должен напечатать сообщение

---

## Сводная таблица шагов

| Step | File | ~Lines | Depends on | Ключевой риск |
|------|------|--------|------------|---------------|
| 0.1 | lakefile.toml | — | — | mathlib download |
| 0.2 | 12 empty files | — | 0.1 | import paths correct |
| 1.1 | Stream.lean | ~130 | 0.2 | — |
| 1.2 | Operators.lean | ~460 | 1.1 | unused section vars warnings |
| 1.3 | Linear.lean | ~380 | 1.2 | add_apply placement, sprod proofs, feedback_linear calc |
| 2.1 | Incremental.lean | ~580 | 1.3 | bilinear_incremental calc block, cycle_incremental |
| 3.1 | ZSet.lean | ~350 | — | abbrev vs def, noncomputable, SMul ℤ, PartialOrder |
| 4.1 | Relational.lean | ~350 | 3.1, 1.3 | flatmap_linear, map_linear |
| 4.2 | RelationalIncremental.lean | ~120 | 4.1, 2.1 | equi_join_incremental |
| 5.1 | StreamElim.lean | ~130 | 1.3, 2.1 | Classical.choose, sum_vals_eq |
| 5.2 | Circuits.lean | ~300 | 1.2, 1.3, 5.1, 2.1 | match ckt, denote typecheck |
| 5.3 | Aggregation.lean | ~70 | 4.1 | Finset.sum vs Finsupp.sum |
| 5.4 | Recursive.lean | ~100 | 4.1, 4.2, 5.1 | Function.Commute.iterate_self |
| 6.1 | RelationalExample.lean | ~200 | 2.1, 4.1, 4.2 | pos_equiv/same/equiv interplay |
| 6.2 | DBSP.lean | 12 | all | import order |
| 6.3 | Main.lean | 5 | 6.2 | lake exec |
| | **TOTAL** | **~3180** | | |
