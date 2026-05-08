import Semantics.Linear

variable {a : Type} [AddCommGroup a]
variable {b : Type} [AddCommGroup b]
variable {c : Type} [AddCommGroup c]

def incremental (Q : Operator a b) : Operator a b := λ s => D (Q (I s))

lemma incremental_unfold (Q : Operator a b) (s : stream a) : incremental Q s = D (Q (I s)) := rfl

def incremental2 (T : Operator2 a b c) : Operator2 a b c := λ s1 s2 => D (T (I s1) (I s2))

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