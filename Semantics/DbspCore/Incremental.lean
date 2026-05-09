import Semantics.DbspCore.Linear

/-
comment from the original Lean3 source:

/-!
# Incremental version of an operator

A key idea of DBSP is to define for any `Q: operator a b` an incremental version of it,
`Q^Δ := D ∘ Q ∘ I`. Notice that `Q^Δ : operator a b` — it has the same type as `Q`, but it
takes as input a stream of changes and outputs a stream of diffs.
-/

-/

variable {a : Type} [AddCommGroup a]
variable {b : Type} [AddCommGroup b]
variable {c : Type} [AddCommGroup c]

-- comment from the original Lean3 source:
-- /-- The core definition of DBSP is the incremental version of an operator Q, Q^Δ.
-- If we think of the operator Q as a transformation on databases, Q^Δ operates on a stream
-- of changes and outputs a stream of changes. It does this by simply integrating the input,
-- applying Q, and differentiating the output. The power of DBSP comes from re-arranging
-- incremental computations to produce more efficient plans. -/
def incremental (Q : Operator a b) : Operator a b := λ s => D (Q (I s))

-- comment from the original Lean3 source:
-- applied version of incremental that can be useful for rewriting
lemma incremental_unfold (Q : Operator a b) (s : stream a) : incremental Q s = D (Q (I s)) := rfl

-- comment from the original Lean3 source:
-- /-- A version of incremental for curried operators, defined directly. Written T^Δ2. -/
def incremental2 (T : Operator2 a b c) : Operator2 a b c := λ s1 s2 => D (T (I s1) (I s2))

-- comment from the original Lean3 source:
-- applied version of incremental2 that can be useful for rewriting
lemma incremental2_unfold (Q : Operator2 a b c) (s1 : stream a) (s2 : stream b) :
    incremental2 Q s1 s2 = D (Q (I s1) (I s2)) := rfl

postfix:max "^Δ" => incremental
postfix:max "^Δ2" => incremental2

private def incremental_inv (Q : Operator a b) : Operator a b := I ∘ Q ∘ D

theorem incremental_inversion_l : Function.LeftInverse (@incremental a _ b _) incremental_inv := by
  intro Q
  unfold incremental incremental_inv
  funext s; simp

theorem incremental_inversion_r : Function.RightInverse (@incremental a _ b _) incremental_inv := by
  intro Q
  unfold incremental incremental_inv
  funext s; simp

theorem incremental_bijection : Function.Bijective (@incremental a _ b _) := by
  constructor
  · apply Function.LeftInverse.injective incremental_inversion_r
  · apply Function.RightInverse.surjective incremental_inversion_l

macro "prove_incremental" : tactic =>
  `(tactic| (
    try unfold incremental
    try unfold incremental2
    funext
    simp
  ))

theorem delay_invariance : incremental (@delay a _) = delay := by
  funext s; rw [incremental_unfold, derivative_time_invariant]; simp

theorem integral_invariance : incremental (@I a _) = I := by
  prove_incremental

theorem derivative_invariance : incremental (@D a _) = D := by
  prove_incremental

theorem integrate_push (Q : Operator a b) : Q ∘ I = I ∘ Q^Δ := by
  prove_incremental

theorem derivative_push (Q : Operator a b) : D ∘ Q = Q^Δ ∘ D := by
  prove_incremental

theorem I_push (Q : Operator a b) (s : stream a) : Q (I s) = I (Q^Δ s) := by
  prove_incremental

theorem D_push (Q : Operator a b) (s : stream a) : D (Q s) = Q^Δ (D s) := by
  prove_incremental

theorem D_push2 (Q : Operator2 a b c) (s1 : stream a) (s2 : stream b) : D (Q s1 s2) = Q^Δ2 (D s1) (D s2) := by
  prove_incremental

theorem chain_incremental (Q1 : Operator b c) (Q2 : Operator a b) : (Q1 ∘ Q2)^Δ = Q1^Δ ∘ Q2^Δ := by
  prove_incremental

theorem incremental_comp (Q1 : Operator b c) (Q2 : Operator a b) (s : stream a) :
    (λ s => Q1 (Q2 (s)))^Δ s = Q1^Δ (Q2^Δ s) := by
  prove_incremental

theorem add_incremental (Q1 Q2 : Operator a b) : (Q1 + Q2)^Δ = Q1^Δ + Q2^Δ := by
  prove_incremental
  rw [derivative_linear]
  rfl

lemma cycle_body_strict (T : Operator2 a b b) (hcausal : causal (uncurry_op T)) (s : stream a) :
    strict (λ (α : stream b) => T s (delay α)) :=
  causal_strict_strict delay delay_strict (T s) (causal_uncurry_op_fixed T hcausal s)

lemma cycle_body_integral_strict (T : Operator2 a b b) (hcausal : causal (uncurry_op T)) (s : stream a) :
    strict (λ (α : stream b) => T (I s) (delay α)) :=
  causal_strict_strict delay delay_strict (T (I s)) (causal_uncurry_op_fixed T hcausal (I s))

lemma cycle_body_incremental_strict (T : Operator2 a b b) (hcausal : causal (uncurry_op T)) (s : stream a) :
    strict (λ α => T^Δ2 s (delay α)) := by
  have hc1 : causal (λ α => T (I s) (I α)) :=
    causal_comp_causal I integral_causal (T (I s)) (causal_uncurry_op_fixed T hcausal (I s))
  have hc2 : causal (λ α => D (T (I s) (I α))) :=
    causal_comp_causal (λ α => T (I s) (I α)) hc1 D derivative_causal
  apply causal_strict_strict delay delay_strict (λ α => D (T (I s) (I α))) hc2

theorem cycle_incremental (T : Operator2 a b b) (hcausal : causal (uncurry_op T)) :
    (λ (s : stream a) => fix (λ α => T s (delay α)))^Δ =
    λ s => fix (λ α => T^Δ2 s (delay α)) := by
  funext s
  apply fix_unique
  · apply cycle_body_incremental_strict; assumption
  · unfold incremental incremental2
    rw [integral_time_invariant]
    simp
    apply congrArg D
    apply fix_eq
    apply cycle_body_integral_strict; assumption

lemma incremental_sprod (f : Operator (a × b) c) (s1 : stream a) (s2 : stream b) :
    f^Δ (sprod (s1, s2)) = (λ s1 s2 => f (sprod (s1, s2)))^Δ2 s1 s2 := by
  unfold incremental incremental2
  rw [integral_sprod]

theorem lifting_cycle_body_strict2 (T : Operator2 a b b) (hcausal : causal (uncurry_op T)) (s : stream (stream a)) :
    strict2 (λ (α : stream (stream b)) => ↑²T s (↑↑delay α)) := by
  rw [causal2] at hcausal
  intro s1 s2 n t heq
  apply hcausal
  · exact agree_refl t (s n)
  · intro n' hle
    by_cases h : n' = 0
    · subst n'; simp [lifting, delay]
    · have hpos : 0 < n' := by omega
      simp [lifting, delay, hpos.ne.symm]
      apply heq n (by omega) (n' - 1) (by omega)

lemma sum_vals_nested (s : stream (stream a)) (n t : Nat) : sum_vals s n t = sum_vals (λ n => s n t) n := by
  induction n with
  | zero => simp [sum_vals]; exact zero_apply t
  | succ n ih => simp [sum_vals, add_apply, ih]

lemma integral_lift_time_invariant (s : stream (stream a)) : I ((↑↑delay) s) = (↑↑delay) (I s) := by
  ext n t
  simp [lifting, integral_sum_vals]
  rw [sum_vals_nested]
  by_cases h : t = 0
  · subst t
    simp [sum_vals, delay]
    apply sum_vals_zero (λ _ => (0 : a)) (by intro; rfl)
  · have hpos : 0 < t := by omega
    simp [delay, hpos.ne.symm, sum_vals_nested]

lemma lift_integral_lift_time_invariant (s : stream (stream a)) : (↑↑I) ((↑↑delay) s) = (↑↑delay) ((↑↑I) s) := by
  ext n t
  simp [lifting, integral_time_invariant (a := a) (s := s n)]

lemma lifting_delay_linear : linear ((↑↑ (@delay a _)) : Operator (stream a) (stream a)) :=
  (lifting_lti delay delay_linear).1

lemma integral_causal_nested' (s1 s2 : stream (stream a)) (n t : Nat)
    (heq : ∀ n' ≤ n, s1 n' t = s2 n' t) : I s1 n t = I s2 n t := by
  rw [integral_sum_vals, integral_sum_vals, sum_vals_nested, sum_vals_nested]
  induction n with
  | zero => simp [sum_vals, heq 0 (by omega)]
  | succ n ih =>
      simp [sum_vals]
      rw [heq (n+1) (by omega)]
      have h_ih := ih (λ n' hn' => heq n' (by omega))
      simpa [sum_vals] using h_ih

@[simp]
lemma integral_causal_nested : causal_nested (@I (stream a) _) := by
  intro s1 s2 n t heq
  apply integral_causal_nested'
  intro n' hn'; exact heq n' hn' t (Nat.le_refl t)

@[simp]
lemma derivative_causal_nested : causal_nested (@D (stream a) _) := by
  intro s1 s2 n t heq
  unfold D
  simp [sub_apply]
  have h1 : s1 n t = s2 n t := heq n (Nat.le_refl n) t (Nat.le_refl t)
  rw [h1]
  unfold delay; simp
  split_ifs with hn
  · subst hn; rfl
  · have h2 : s1 (n-1) t = s2 (n-1) t := heq (n-1) (by omega) t (Nat.le_refl t)
    simp [h2]

lemma cycle_body_strict2 (T : Operator2 a (stream b) (stream b)) (s : stream a)
    (hcausal : causal_nested (T s)) : strict2 (λ α => T s ((↑↑delay) α)) := by
  intro s1 s2 n t heq
  apply hcausal
  intro n' hn' t' ht'
  refine lifting_delay_strict2 s1 s2 n' t' ?_
  intro n'' hn'' t'' ht''
  exact heq n'' (by omega) t'' (by omega)

lemma cycle_body_incremental_strict2 (T : Operator2 a (stream b) (stream b)) (s : stream a)
    (hcausal : causal_nested (T (I s))) : strict2 (λ α => T^Δ2 s ((↑↑delay) α)) := by
  intro s1 s2 n t heq
  apply derivative_causal_nested
  intro n' hn' t' ht'
  apply hcausal
  intro n'' hn'' t'' ht''
  apply integral_causal_nested
  intro n''' hn''' t''' ht'''
  refine lifting_delay_strict2 (s1 : stream (stream b)) (s2 : stream (stream b)) n''' t''' ?_
  intro n'''' hn'''' t'''' ht''''
  apply heq n'''' (by omega) t'''' (by omega)

theorem lifting_cycle (T : Operator2 a b b) (hcausal : causal (uncurry_op T)) :
    (↑↑ (λ s => fix (λ α => T s (delay α)))) = λ s => fix2 (λ α => ↑²T s ((↑↑delay) α)) := by
  funext s
  apply fix2_unique
  · apply lifting_cycle_body_strict2; assumption
  · funext t; simp; apply fix_eq; apply cycle_body_strict; assumption

theorem cycle2_incremental (T : Operator2 a (stream b) (stream b)) (hcausal : ∀ s, causal_nested (T s)) :
    (λ (s : stream a) => fix2 (λ α => T s ((↑↑delay) α)))^Δ =
    λ s => fix2 (λ α => T^Δ2 s ((↑↑delay) α)) := by
  funext s
  apply fix2_unique
  · apply cycle_body_incremental_strict2 T s; exact hcausal (I s)
  · unfold incremental incremental2
    rw [integral_lift_time_invariant]; simp
    congr 1
    apply fix2_eq
    apply cycle_body_strict2 T (I s); exact hcausal (I s)

theorem lti_incremental (Q : Operator a b) (h : lti Q) : Q^Δ = Q := by
  rcases h with ⟨hlin, hti⟩
  funext s
  calc
    Q^Δ s = D (Q (I s)) := rfl
    _ = Q (I s) - delay (Q (I s)) := rfl
    _ = Q (I s) - Q (delay (I s)) := by rw [← hti]
    _ = Q (I s) - Q (I (delay s)) := by rw [← integral_time_invariant (a := a)]
    _ = Q (I s - I (delay s)) := by rw [← linear_sub hlin]
    _ = Q (I (s - delay s)) := by rw [← linear_sub integral_linear]
    _ = Q (I (D s)) := rfl
    _ = Q s := by rw [derivative_integral]

@[simp]
theorem I_incremental : I^Δ = @I a _ := by
  apply lti_incremental; apply integral_lti

@[simp]
theorem D_incremental : D^Δ = @D a _ := by
  apply lti_incremental; apply derivative_lti

theorem delay_lti : lti (@delay a _) := by
  constructor
  · apply delay_linear
  · apply delay_time_invariant

@[simp]
theorem delay_incremental : delay^Δ = @delay a _ := by
  apply lti_incremental; apply delay_lti

lemma sprod_time_invariant (s1 : stream a) (s2 : stream b) :
    ((delay s1, delay s2) : stream (a × b)) = delay ((s1, s2) : stream (a × b)) := by
  funext t; simp [delay]; split_ifs <;> simp

lemma time_invariant_map_fst (s : stream (a × b)) (n : Nat) :
    ((delay s) n).1 = delay (λ n => (s n).1) n := by
  unfold delay; split_ifs with h <;> simp

lemma time_invariant_map_snd (s : stream (a × b)) (n : Nat) :
    ((delay s) n).2 = delay (λ n => (s n).2) n := by
  unfold delay; split_ifs with h <;> simp

lemma time_invariant2 (T : Operator2 a b c) :
    time_invariant (uncurry_op T) ↔ (∀ s1 s2, T (delay s1) (delay s2) = delay (T s1 s2)) := by
  constructor
  · intro hti s1 s2
    rw [uncurry_op_intro T (delay s1) (delay s2), uncurry_op_intro T s1 s2]
    rw [← hti ((s1, s2) : stream (a × b))]
    congr
    exact sprod_time_invariant s1 s2
  · intro h s
    calc
      uncurry_op T (delay s) = T (↑↑Prod.fst (delay s)) (↑↑Prod.snd (delay s)) := rfl
      _ = T (delay (↑↑Prod.fst s)) (delay (↑↑Prod.snd s)) := by
        congr 1
        · ext n; exact time_invariant_map_fst s n
        · ext n; exact time_invariant_map_snd s n
      _ = delay (T (↑↑Prod.fst s) (↑↑Prod.snd s)) := h (↑↑Prod.fst s) (↑↑Prod.snd s)
      _ = delay (uncurry_op T s) := rfl

@[simp]
theorem causal_incremental (Q : Operator a b) (h : causal Q) : causal (Q^Δ) := by
  unfold incremental
  exact causal_comp_causal (Q ∘ I) (causal_comp_causal I integral_causal Q h) D derivative_causal

theorem causal_incremental2 (Q : Operator2 a b c) (h : causal (uncurry_op Q)) :
    causal (λ s => Q^Δ2 (↑↑Prod.fst s) (↑↑Prod.snd s)) := by
  rw [causal2] at h
  have hS1 : causal (λ (s : stream (a × b)) => Q (I (↑↑Prod.fst s)) (I (↑↑Prod.snd s))) := by
    intro s1 s2 n heq
    simp
    apply h (I (↑↑Prod.fst s1)) (I (↑↑Prod.fst s2)) (I (↑↑Prod.snd s1)) (I (↑↑Prod.snd s2)) n
    · apply causal_respects_agree_upto I integral_causal
      apply causal_respects_agree_upto (↑↑Prod.fst) (lifting_causal Prod.fst)
      exact heq
    · apply causal_respects_agree_upto I integral_causal
      apply causal_respects_agree_upto (↑↑Prod.snd) (lifting_causal Prod.snd)
      exact heq
  exact causal_comp_causal (λ s => Q (I (↑↑Prod.fst s)) (I (↑↑Prod.snd s))) hS1 D derivative_causal

@[simp]
theorem causal_nested_incremental (Q : Operator (stream a) (stream b)) (h : causal_nested Q) :
    causal_nested (Q^Δ) :=
  causal_nested_comp D (Q ∘ I) derivative_causal_nested
    (causal_nested_comp Q I h integral_causal_nested)

@[simp]
theorem causal_nested_lifting2 {d : Type} [AddCommGroup d] (f : stream b → stream c → stream d)
    (g : Operator (stream a) (stream b)) (h : Operator (stream a) (stream c))
    (hf : causal (uncurry_op f)) (hg : causal_nested g) (hh : causal_nested h) :
    causal_nested (λ s => ↑²f (g s) (h s)) := by
  rw [causal2] at hf
  intro s1 s2 n t heq
  simp
  apply hf (g s1 n) (g s2 n) (h s1 n) (h s2 n) t
  · intro t' ht'
    exact hg s1 s2 n t' (λ n' hn' t'' ht'' => heq n' hn' t'' (Nat.le_trans ht'' ht'))
  · intro t' ht'
    exact hh s1 s2 n t' (λ n' hn' t'' ht'' => heq n' hn' t'' (Nat.le_trans ht'' ht'))

@[simp]
theorem causal_nested_lifting2_incremental {d : Type} [AddCommGroup d] (f : stream b → stream c → stream d)
    (g : Operator (stream a) (stream b)) (h : Operator (stream a) (stream c))
    (hf : causal (uncurry_op f)) (hg : causal_nested g) (hh : causal_nested h) :
    causal_nested (λ s => (↑²f)^Δ2 (g s) (h s)) := by
  have hIg : causal_nested (I ∘ g) := causal_nested_comp I g integral_causal_nested hg
  have hIh : causal_nested (I ∘ h) := causal_nested_comp I h integral_causal_nested hh
  apply causal_nested_comp D (λ s => ↑²f ((I ∘ g) s) ((I ∘ h) s)) derivative_causal_nested
  apply causal_nested_lifting2 f (I ∘ g) (I ∘ h) hf hIg hIh

@[simp]
theorem causal_lifting2 {d : Type} [AddCommGroup d] (f : b → c → d) (g : Operator a b) (h : Operator a c)
    (hg : causal g) (hh : causal h) : causal (λ s => ↑²f (g s) (h s)) := by
  intro s1 s2 n heq
  simp
  rw [hg s1 s2 n heq, hh s1 s2 n heq]

@[simp]
theorem causal_lifting2_incremental {d : Type} [AddCommGroup d] (f : b → c → d) (g : Operator a b)
    (h : Operator a c) (hg : causal g) (hh : causal h) :
    causal (λ s => (↑²f)^Δ2 (g s) (h s)) := by
  have hIg : causal (I ∘ g) := causal_comp_causal g hg I integral_causal
  have hIh : causal (I ∘ h) := causal_comp_causal h hh I integral_causal
  exact causal_comp_causal (λ s => ↑²f (I (g s)) (I (h s)))
    (causal_lifting2 f (I ∘ g) (I ∘ h) hIg hIh) D derivative_causal

lemma lifting2_sum (f g : a → b → c) : (↑² (λ x y => f x y + g x y)) = ↑²f + ↑²g := rfl

theorem lifting2_incremental_sum (f g : a → b → c) :
    (↑² (λ x y => f x y + g x y))^Δ2 = (↑²f)^Δ2 + (↑²g)^Δ2 := by
  unfold incremental2
  ext s1 s2 t
  calc
    D ((↑² (λ x y => f x y + g x y)) (I s1) (I s2)) t
        = D ((↑²f + ↑²g) (I s1) (I s2)) t := by rw [lifting2_sum]
    _ = D (↑²f (I s1) (I s2) + ↑²g (I s1) (I s2)) t := by simp
    _ = (D (↑²f (I s1) (I s2)) + D (↑²g (I s1) (I s2))) t := by rw [derivative_linear]
    _ = ((↑²f)^Δ2 s1 s2 + (↑²g)^Δ2 s1 s2) t := rfl

private lemma lifting2_incremental_unfold {d e : Type} [AddCommGroup d] [AddCommGroup e]
    (f : b → c → d) (g : a → b) (h : e → c) :
    (↑² (λ x y => f (g x) (h y)))^Δ2 = λ s1 s2 => D (↑²f (↑↑g (I s1)) (↑↑h (I s2))) :=
  rfl

lemma lifting2_incremental_comp {d e : Type} [AddCommGroup d] [AddCommGroup e]
    (f : b → c → d) (g : a → b) (h : e → c) :
    (↑² (λ x y => f (g x) (h y)))^Δ2 = λ s1 s2 => (↑²f)^Δ2 ((↑↑g)^Δ s1) ((↑↑h)^Δ s2) := by
  ext s1 s2 n
  rw [lifting2_incremental_unfold]
  calc
    (D (↑²f (↑↑g (I s1)) (↑↑h (I s2)))) n
        = ((↑²f)^Δ2 (D (↑↑g (I s1))) (D (↑↑h (I s2)))) n := by rw [D_push2]
    _ = ((↑²f)^Δ2 ((↑↑g)^Δ (D (I s1))) ((↑↑h)^Δ (D (I s2)))) n := by simp [D_push]
    _ = ((↑²f)^Δ2 ((↑↑g)^Δ s1) ((↑↑h)^Δ s2)) n := by simp

@[simp]
lemma incremental_id : incremental (λ (x : stream a) => x) = id := by
  ext s; rw [incremental_unfold]; simp

@[simp]
lemma incremental_id' : incremental (@id (stream a)) = id := by
  ext s; rw [incremental_unfold]; simp

lemma lifting2_incremental_comp_1' {d : Type} [AddCommGroup d] (f : b → c → d) (g : a → b) :
    (↑² (λ x => f (g x)))^Δ2 = λ s1 => (↑²f)^Δ2 ((↑↑g)^Δ s1) := by
  ext s1 s2 n
  rw [lifting2_incremental_comp f g (λ x => x)]
  simp

lemma lifting2_incremental_comp_1 {d : Type} [AddCommGroup d] (f : b → c → d) (g : a → b) :
    (↑² (λ x y => f (g x) y))^Δ2 = λ s1 s2 => (↑²f)^Δ2 ((↑↑g)^Δ s1) s2 := by
  simpa using lifting2_incremental_comp_1' f g

lemma lifting2_incremental_comp_2 {d e : Type} [AddCommGroup d] [AddCommGroup e] (f : b → c → d)
    (h : e → c) : (↑² (λ x y => f x (h y)))^Δ2 = λ s1 s2 => (↑²f)^Δ2 s1 ((↑↑h)^Δ s2) := by
  ext s1 s2 n
  rw [lifting2_incremental_comp f (λ x => x) h]
  simp

section bilinear

-- comment from the original Lean3 source:
-- This theorem is much more clearly stated using the metavariables a, b, c for
-- (to match the paper), so here we instead use α, β, γ for the types.

variable {α : Type} [AddCommGroup α]
variable {β : Type} [AddCommGroup β]
variable {γ : Type} [AddCommGroup γ]

variable (times : Operator2 α β γ)

def times_incremental : stream α → stream β → stream γ :=
  λ a b => times a b + times (I (delay a)) b + times a (I (delay b))

-- comment from the original Lean3 source:
-- this calculation is almost a transcription of the paper proof in
-- https://github.com/vmware/database-stream-processor/blob/main/doc/spec.pdf
theorem bilinear_incremental (hti : time_invariant (uncurry_op times)) (hbil : bilinear times) :
    times^Δ2 = times_incremental times := by
  funext a b
  have hstream : times^Δ2 a b = times_incremental times a b := by
    calc
      times^Δ2 a b = D (times (I a) (I b)) := rfl
      _ = times (I a) (I b) - delay (times (I a) (I b)) := rfl
      _ = times (I a) (I b) - times (delay (I a)) (delay (I b)) := by
            rw [← ((time_invariant2 times).mp hti) (I a) (I b)]
      _ = times (I a) (I b) - times (delay (I a)) (delay (I b))
              + times (delay (I a)) (I b) - times (delay (I a)) (I b) := by abel
      _ = times (D (I a)) (I b) + times (delay (I a)) (D (I b)) := by
            unfold D
            rw [bilinear_sub_1 hbil, bilinear_sub_2 hbil]
            abel
      _ = times a (I b) + times (delay (I a)) b := by simp
      _ = times a (I b) - times a (delay (I b)) + times a (delay (I b))
              + times (delay (I a)) b := by abel
      _ = times a (D (I b)) + times a (delay (I b)) + times (delay (I a)) b := by
            unfold D
            rw [bilinear_sub_2 hbil]
      _ = times a b + times (delay (I a)) b + times a (delay (I b)) := by
            simp; abel
      _ = times a b + times (I (delay a)) b + times a (I (delay b)) := by
            rw [← integral_time_invariant a, ← integral_time_invariant b]
      _ = times_incremental times a b := rfl
  ext n
  simpa using congrArg (· n) hstream

-- comment from the original Lean3 source:
-- NOTE: this is a much simpler proof than the one in the paper
theorem bilinear_incremental_forward_proof (hti : time_invariant (uncurry_op times))
    (hbil : bilinear times) (a : stream α) (b : stream β) :
    times^Δ2 a b = times a b + times (I (delay a)) b + times a (I (delay b)) := by
  unfold incremental2 D
  have hIa : I a = a + delay (I a) := integral_unfold a
  have hIb : I b = b + delay (I b) := integral_unfold b
  rw (config := {occs := .pos [1]}) [hIa, hIb]
  rw [← (time_invariant2 times).mp hti (I a) (I b)]
  rw [← integral_time_invariant a, ← integral_time_invariant b]
  repeat (first | rw [hbil.1] | rw [hbil.2])
  abel

-- comment from the original Lean3 source:
-- variant of [bilinear_incremental_forward_proof] written with [conv] so the
-- proof itself is readable
theorem bilinear_incremental_short_paper_proof (hti : time_invariant (uncurry_op times))
    (hbil : bilinear times) (a : stream α) (b : stream β) :
    times^Δ2 a b = times a b + times (I (delay a)) b + times a (I (delay b)) := by
  calc
    times^Δ2 a b = D (times (I a) (I b)) := rfl
    _ = times (I a) (I b) - delay (times (I a) (I b)) := rfl
    _ = times (I a) (I b) - times (delay (I a)) (delay (I b)) := by
          rw [← (time_invariant2 times).mp hti (I a) (I b)]
    _ = times (a + delay (I a)) (b + delay (I b))
            - times (delay (I a)) (delay (I b)) := by
          have hIa : I a = a + delay (I a) := integral_unfold a
          have hIb : I b = b + delay (I b) := integral_unfold b
          rw (config := {occs := .pos [1]}) [hIa, hIb]
    _ = times a b + times (delay (I a)) b + times a (delay (I b))
            + times (delay (I a)) (delay (I b)) - times (delay (I a)) (delay (I b)) := by
          rw [hbil.2, hbil.1, hbil.1]
          abel
    _ = times a b + times (delay (I a)) b + times a (delay (I b)) := by abel
    _ = times a b + times (I (delay a)) b + times a (I (delay b)) := by
          rw [integral_time_invariant a, integral_time_invariant b]

end bilinear

attribute [irreducible] incremental incremental2