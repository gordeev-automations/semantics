import Semantics.DbspCore.Operators
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

/-
comment from the original Lean3 source:

/-!
# Linearity, differentiation, and integration

This file extends DBSP with two key operators: differentiation and integration.
These are based on the idea of linearity, a property of streams over Abelian
(commutative) groups.
-/

-/

variable {a : Type} [AddCommGroup a]
variable {b : Type} [AddCommGroup b]
variable {c : Type} [AddCommGroup c]

set_option linter.unusedSectionVars false

instance : AddCommGroup (stream a) := by
  unfold stream; infer_instance

@[simp]
lemma add_apply (s1 s2 : stream a) (n : Nat) : (s1 + s2) n = s1 n + s2 n := rfl

@[simp]
lemma sub_apply (s1 s2 : stream a) (n : Nat) : (s1 - s2) n = s1 n - s2 n := rfl

@[simp]
lemma neg_apply (s : stream a) (n : Nat) : (-s) n = -(s n) := rfl

/-- An operator `S` is linear if S (x + y) = S x + S y. -/
def linear (S : Operator a b) := ∀ x y, S (x + y) = S x + S y

lemma linear_add {S : Operator a b} (h : linear S) (s1 s2 : stream a) : S (s1 + s2) = S s1 + S s2 :=
  h s1 s2

lemma linear_zero {S : Operator a b} (h : linear S) : S 0 = 0 := by
  have h0 := h 0 0
  have hzero : (0 : stream a) + (0 : stream a) = (0 : stream a) := by
    ext n; simp [add_apply, zero_apply]
  rw [hzero] at h0
  ext n
  have h0n : (S 0) n = ((S 0) + (S 0)) n := by simpa using congrArg (· n) h0
  rw [add_apply] at h0n
  calc
    (S 0) n = ((S 0) n + (-(S 0) n)) + (S 0) n := by simp
    _ = ((S 0) n + (S 0) n) + (-(S 0) n) := by abel
    _ = (S 0) n + (-(S 0) n) := by rw [← h0n]
    _ = 0 := by simp

lemma linear_neg {S : Operator a b} (h : linear S) (s : stream a) : S (-s) = -S s := by
  have hsum : (-s : stream a) + s = (0 : stream a) := by
    ext n; simp [add_apply, zero_apply]
  have h0 := h (-s) s
  rw [hsum] at h0
  rw [linear_zero h] at h0
  ext n
  have h0n : (0 : stream b) n = ((S (-s)) + (S s)) n := by simpa using congrArg (· n) h0
  rw [zero_apply, add_apply] at h0n
  have := neg_eq_of_add_eq_zero_left h0n.symm
  simpa [neg_apply] using this.symm

lemma linear_sub {S : Operator a b} (h : linear S) (s1 s2 : stream a) : S (s1 - s2) = S s1 - S s2 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, h, linear_neg h]

theorem lifted_linear (f : a → b) (hlin : ∀ x y, f (x + y) = f x + f y) : linear (lifting f) := by
  intro s1 s2; ext n; simp [lifting, add_apply, hlin]

/-- LTI stands for linear time invariant. -/
def lti (S : Operator a b) := linear S ∧ time_invariant S

lemma lti_operator_zpp (S : Operator a b) (h : lti S) : S 0 0 = 0 :=
  time_invariant_0_0 S h.2

/-- Bilinearity: linear in each argument. -/
-- comment from the original Lean3 source:
-- /-- A function of two arguments is bilinear if it is linear in each argument
-- separately (holding the other constant). A classic example is multiplication. -/
def bilinear {α β γ : Type u} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ] (f : α → β → γ) :=
  (∀ x1 x2 y, f (x1 + x2) y = f x1 y + f x2 y) ∧
  (∀ x y1 y2, f x (y1 + y2) = f x y1 + f x y2)

lemma bilinear_sub_1 {f : Operator2 a b c} (hblin : bilinear f) (x1 x2 : stream a) (y : stream b) :
    f (x1 - x2) y = f x1 y - f x2 y := by
  have h : linear (λ x => f x y) := by
    unfold linear; intro s1 s2; apply hblin.1
  simpa using linear_sub h x1 x2

lemma bilinear_sub_2 {f : Operator2 a b c} (hblin : bilinear f) (x : stream a) (y1 y2 : stream b) :
    f x (y1 - y2) = f x y1 - f x y2 := by
  have h : linear (f x) := hblin.2 x
  exact linear_sub h y1 y2

theorem lifting_bilinear (f : a → b → c) (hf : bilinear f) : bilinear (↑²f) := by
  constructor
  · intro x1 x2 z; funext t; simp; apply hf.1
  · intro x1 x2 z; funext t; simp; apply hf.2

theorem mul_Z_bilinear : bilinear (lifting2 (λ (z1 z2 : ℤ) => z1 * z2)) := by
  apply lifting_bilinear
  constructor <;> intro _ _ _ <;> simp <;> ring

-- comment from the original Lean3 source:
-- NOTE: it is important to take {a: Type} since we don't want to assume the
-- group and ring structures over a separately, we need the group structure to
-- be the one from the ring
theorem mul_ring_bilinear {a : Type} [Ring a] : bilinear (lifting2 (λ (z1 z2 : a) => z1 * z2)) := by
  apply lifting_bilinear
  constructor
  · intro _ _ _; simp; rw [right_distrib]
  · intro _ _ _; simp; rw [left_distrib]

-- comment from the original Lean3 source:
-- A "feedback" circuit that keeps adding its output from the previous time step,
-- defined using a fixpoint. To be well-defined, `S` must be causal.
-- ```
--        ┌─────┐
--   s ───▶ + ───▶│  S  │───▶ α
--        ▲        └─────┘   │
--        │    ┌─────┐       │
--        │    │delay│◀──────┘
--        └────└─────┘
-- ```
def feedback (S : Operator a a) : Operator a a := λ s => fix (λ α => S (s + delay α))

-- comment from the original Lean3 source:
theorem feedback_strict {S : Operator a a} (hcausal : causal S) (s : stream a) :
    strict (λ (α : stream a) => S (s + delay α)) := by
  apply feedback_ckt_body_strict delay delay_strict (λ s' t => S (s' + t))
  rw [causal2]
  intro s1 s1' s2 s2' n h1 h2
  apply hcausal
  intro i hle; simp [add_apply]
  rw [h1 i (by omega), h2 i (by omega)]

-- comment from the original Lean3 source:
-- /-- As long as `S` is [causal], the body of the feedback loop is strict and
-- [feedback] can be unfolded according to its recursive definition. -/
theorem feedback_unfold (S : Operator a a) (hcausal : causal S) (s : stream a) :
    feedback S s = S (s + delay (feedback S s)) := by
  unfold feedback
  apply fix_eq
  apply feedback_strict hcausal

lemma delay_linear : linear (@delay a _) := by
  intro x y; ext t
  simp [delay, add_apply]
  split_ifs <;> simp

theorem add_linear : linear (uncurry_op (fun (x y : stream a) => x + y)) := by
  intro x y; ext t
  unfold uncurry_op
  simp [add_apply]
  abel

lemma agree_upto_respects_add (s1 s2 s1' s2' : stream a) (n : Nat)
    (h1 : agree_upto n s1 s1') (h2 : agree_upto n s2 s2') : agree_upto n (s1 + s2) (s1' + s2') := by
  intro t hle; simp [add_apply, h1 t hle, h2 t hle]

lemma agree_upto_respects_sub (s1 s2 s1' s2' : stream a) (n : Nat)
    (h1 : agree_upto n s1 s1') (h2 : agree_upto n s2 s2') : agree_upto n (s1 - s2) (s1' - s2') := by
  intro t hle; simp [sub_apply, h1 t hle, h2 t hle]

-- comment from the original Lean3 source:
-- TODO: can we give a general characterization of time invariance of fixpoints?
theorem feedback_time_invariant (S : Operator a a) (hcausal : causal S) (hti : time_invariant S) :
    time_invariant (feedback S) := by
  intro s
  rw [agree_everywhere_eq]; intro n
  induction n with
  | zero =>
      rw [agree_upto_0]
      unfold feedback
      simp [fix_0, delay_0]
      have htemp : S (delay s + 0) = S (delay s) := by
        congr 1; ext n; simp [add_apply, zero_apply]
      rw [htemp]
      rw [time_invariant_t hti s 0]
      simp
  | succ n ih =>
      have hfeed := feedback_unfold S hcausal (delay s)
      rw [hfeed]
      rw [← delay_linear s (feedback S (delay s))]
      rw [hti (s + feedback S (delay s))]
      apply delay_succ_upto
      have h : agree_upto n (s + feedback S (delay s)) (s + delay (feedback S s)) := by
        apply agree_upto_respects_add
        · exact agree_refl n s
        · exact ih
      have heq := causal_respects_agree_upto S hcausal (s + feedback S (delay s)) (s + delay (feedback S s)) n h
      rw [feedback_unfold S hcausal s]
      exact heq

theorem feedback_causal (S : Operator a a) (hcausal : causal S) : causal (feedback S) := by
  have h := hcausal
  rw [causal_to_agree] at h ⊢
  intro s1 s2 n heq
  induction n with
  | zero =>
      rw [feedback_unfold S hcausal s1, feedback_unfold S hcausal s2]
      apply h
      rw [agree_upto_0] at heq ⊢
      simp [add_apply, heq]
  | succ n ih =>
      rw [feedback_unfold S hcausal s1, feedback_unfold S hcausal s2]
      apply h
      apply agree_upto_respects_add
      · intro i hi; apply heq; omega
      · apply delay_succ_upto
        apply ih
        apply agree_upto_weaken1 n heq

theorem feedback_linear (S : Operator a a) (hcausal : causal S) (hlti : lti S) :
    linear (feedback S) := by
  rcases hlti with ⟨hlin, hti⟩
  intro s1 s2
  symm; apply fix_unique
  · apply feedback_strict hcausal
  · conv =>
      lhs
      rw [feedback_unfold S hcausal s1, feedback_unfold S hcausal s2]
    repeat (first | rw [hlin] | rw [delay_linear])
    abel

theorem feedback_lti (S : Operator a a) (hcausal : causal S) (hlti : lti S) : lti (feedback S) := by
  constructor
  · apply feedback_linear S hcausal hlti
  · apply feedback_time_invariant S hcausal hlti.2

/-- The derivative operator `D`. `(D s)(t) = s(t) - s(t - 1)`, with `(D s)(0) = s(0)`. -/
-- comment from the original Lean3 source:
-- /-- The derivative operator, written simply `D`, is a core operator in DBSP.
-- It "differentiates" a stream: `(D s)(t) = s(t) - s(t - 1)` (with `(D s)(0) = 0`),
-- producing a stream of what we can think of as changes, although both the input and
-- output are streams of a's. Theorem names related to the derivative will use 'derivative'. -/
def D : Operator a a := λ s => s - delay s

@[simp]
lemma derivative_causal : causal (@D a _) := by
  rw [causal_to_agree]; unfold D
  intro s s' t hagree
  apply agree_upto_respects_sub s (delay s) s' (delay s') t
  · exact hagree
  · apply agree_upto_weaken1 t
    apply delay_succ_upto; exact hagree

lemma derivative_time_invariant : time_invariant (@D a _) := by
  unfold time_invariant D; intro s
  rw [linear_sub delay_linear]

lemma derivative_linear : linear (@D a _) := by
  intro s1 s2; unfold D; ext n
  simp [sub_apply, add_apply, delay]
  split_ifs with h
  · simp
  · abel

lemma derivative_lti : lti (@D a _) := ⟨derivative_linear, derivative_time_invariant⟩

/-- The integral operator `I`. Takes a stream of changes and computes the sum. -/
-- comment from the original Lean3 source:
-- /-- The integral operator is another fundamental operator in DBSP. It takes a
-- stream of changes and computes the sum of the changes so far; this is implemented
-- recursively with a fixpoint. Theorem names will use 'integral' even though the
-- operator is named I. -/
def I : Operator a a := feedback id

private lemma id_causal : causal (@id (stream a)) := by
  intro s s' t heq; apply heq t; omega

private lemma id_time_invariant : time_invariant (@id (stream a)) := by
  unfold time_invariant; simp

private lemma id_lti : lti (@id (stream a)) :=
  ⟨by intro s1 s2; simp, id_time_invariant⟩

@[simp]
lemma integral_causal : causal (@I a _) :=
  feedback_causal _ id_causal

theorem integral_lti : lti (@I a _) :=
  feedback_lti _ id_causal id_lti

theorem integral_time_invariant : time_invariant (@I a _) := integral_lti.2
theorem integral_linear : linear (@I a _) := integral_lti.1

theorem integral_unfold (s : stream a) : I s = s + delay (I s) := by
  unfold I; apply feedback_unfold _ id_causal

/-- The sum of `s[0] .. s[n-1]`. Closed form of the integral operator (offset by 1). -/
def sum_vals (s : stream a) : Nat → a
  | 0 => 0
  | n+1 => s n + sum_vals s n

@[simp] lemma sum_vals_0 (s : stream a) : sum_vals s 0 = 0 := rfl
@[simp] lemma sum_vals_1 (s : stream a) : sum_vals s 1 = s 0 := by unfold sum_vals; simp

-- comment from the original Lean3 source:
-- The sum of an all-zero stream is zero.
lemma sum_vals_zero (s : stream a) (hz : ∀ n, s n = 0) (n : Nat) : sum_vals s n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [sum_vals, hz, ih]

@[simp]
lemma integral_0 (s : stream a) : I s 0 = s 0 := by
  rw [integral_unfold]; simp [add_apply, delay]

theorem integral_sum_vals (s : stream a) (n : Nat) : I s n = sum_vals s n.succ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [integral_unfold, add_apply]
      simp [delay, sum_vals, ih]

@[simp]
lemma integral_zpp : I (0 : stream a) = 0 := by
  ext t; rw [integral_sum_vals]; apply sum_vals_zero; simp

@[simp]
lemma derivative_0 (s : stream a) : D s 0 = s 0 := by unfold D; simp [sub_apply, delay]

theorem derivative_difference_t (s : stream a) (t : Nat) (h : 0 < t) : D s t = s t - s (t - 1) := by
  unfold D delay
  simp [sub_apply, h.ne.symm]

@[simp]
lemma derivative_zpp : D (0 : stream a) = 0 := by
  ext t; unfold D; simp [sub_apply, zero_apply]

lemma add_causal : causal (uncurry_op (fun (x y : stream a) => x + y)) := by
  intro s s' n heq; unfold uncurry_op
  simp [add_apply, lifting]
  have h := heq n (by omega); rw [h]

lemma sum_causal (f g : Operator a b) (hf : causal f) (hg : causal g) : causal (λ x => f x + g x) := by
  intro s s' n heq; simp [add_apply]; rw [hf s s' n heq, hg s s' n heq]

lemma sum_causal_nested (f g : Operator (stream a) (stream b)) (hf : causal_nested f) (hg : causal_nested g) :
    causal_nested (λ x => f x + g x) := by
  intro s s' n t heq; simp [add_apply]; rw [hf s s' n t heq, hg s s' n t heq]

lemma sum_vals_succ_n (s : stream a) (t : Nat) : sum_vals (D s) t.succ = s t := by
  induction t with
  | zero => unfold sum_vals D; simp [sub_apply, delay]
  | succ t ih =>
      simp [sum_vals] at ih ⊢
      rw [derivative_difference_t s t.succ (by omega), ih]
      simp

@[simp]
theorem derivative_integral (s : stream a) : I (D s) = s := by
  funext t; rw [integral_sum_vals, sum_vals_succ_n]

@[simp]
theorem integral_derivative (s : stream a) : D (I s) = s := by
  unfold D
  conv =>
    lhs
    arg 1
    rw [integral_unfold s]
  simp

theorem derivative_integral_inverse (α s : stream a) : α = I s ↔ D α = s := by
  constructor
  · intro h; subst α; rw [integral_derivative]
  · intro h; subst s; rw [derivative_integral]

lemma i_d_comp : I ∘ D = @id (stream a) := by funext s; simp
lemma d_i_comp : D ∘ I = @id (stream a) := by funext s; simp

theorem lifting_linear (f : a → b) (hlin : ∀ x y, f (x + y) = f x + f y) : linear (↑↑f) := by
  intro x y; ext t; simp; apply hlin

-- comment from the original Lean3 source:
-- convenience for generating lti theorems
theorem lifting_lti (f : a → b) (hlin : ∀ x y, f (x + y) = f x + f y) : lti (↑↑ f) := by
  constructor
  · apply lifting_linear f hlin
  · apply lifting_time_invariant f
    have h0 := hlin 0 0; simp at h0; exact h0

lemma derivative_sprod (s1 : stream a) (s2 : stream b) : D (sprod (s1, s2)) = sprod (D s1, D s2) := by
  funext t; apply Prod.ext
  · simp [D, sprod_apply, delay, sub_apply]; split_ifs <;> simp
  · simp [D, sprod_apply, delay, sub_apply]; split_ifs <;> simp

lemma integral_sprod (s1 : stream a) (s2 : stream b) : I (sprod (s1, s2)) = sprod (I s1, I s2) := by
  funext t; apply Prod.ext
  · rw [sprod_apply]; simp
    rw [integral_sum_vals, integral_sum_vals]
    induction t with
    | zero => simp [sum_vals]
    | succ t ih => simp [sum_vals] at ih ⊢; rw [ih]
  · rw [sprod_apply]; simp
    rw [integral_sum_vals, integral_sum_vals]
    induction t with
    | zero => simp [sum_vals]
    | succ t ih => simp [sum_vals] at ih ⊢; rw [ih]

lemma integral_lift_comm (f : a → b) (s : stream a) (hlin : ∀ x y, f (x + y) = f x + f y) :
    I ((↑↑f) s) = (↑↑f) (I s) := by
  funext t; simp
  repeat rw [integral_sum_vals]
  induction t with
  | zero => simp
  | succ t ih => simp [sum_vals] at ih ⊢; rw [hlin, ih]

lemma integral_fst_comm (s : stream (a × b)) : I ((↑↑Prod.fst) s) = (↑↑Prod.fst) (I s) := by
  apply integral_lift_comm; intro x y; simp

lemma integral_snd_comm (s : stream (a × b)) : I ((↑↑Prod.snd) s) = (↑↑Prod.snd) (I s) := by
  apply integral_lift_comm; intro x y; simp
