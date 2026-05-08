import Semantics.Operators
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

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

theorem mul_ring_bilinear {a : Type} [Ring a] : bilinear (lifting2 (λ (z1 z2 : a) => z1 * z2)) := by
  apply lifting_bilinear
  constructor
  · intro _ _ _; simp; rw [right_distrib]
  · intro _ _ _; simp; rw [left_distrib]

def feedback (S : Operator a a) : Operator a a := λ s => fix (λ α => S (s + delay α))

theorem feedback_strict {S : Operator a a} (hcausal : causal S) (s : stream a) :
    strict (λ (α : stream a) => S (s + delay α)) := by
  apply feedback_ckt_body_strict delay delay_strict (λ s' t => S (s' + t))
  rw [causal2]
  intro s1 s1' s2 s2' n h1 h2
  apply hcausal
  intro i hle; simp [add_apply]
  rw [h1 i (by omega), h2 i (by omega)]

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
