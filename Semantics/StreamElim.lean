import Semantics.Stream
import Semantics.Linear
import Semantics.Incremental

section zero

variable {a : Type} [Zero a]

/-- The Dirac delta stream: nonzero only at time 0. -/
def δ0 (x : a) : stream a := λ t => if t = 0 then x else 0

@[simp]
lemma δ0_apply (x : a) (n : Nat) : δ0 x n = if n = 0 then x else 0 := rfl

@[simp]
lemma δ0_0 : δ0 (0 : a) = 0 := by
  ext n; simp

def zero_after (s : stream a) (n : Nat) := ∀ t ≥ n, s t = 0

lemma zero_after_ge {s : stream a} {n1 n2 : Nat} (pf1 : zero_after s n1) (hge : n2 ≥ n1) : zero_after s n2 := by
  intro m hge2; apply pf1; omega

lemma δ0_zero_after (x : a) : zero_after (δ0 x) 1 := by
  intro t hge; unfold δ0; rw [if_neg (by omega)]

end zero

variable {a : Type} [AddCommGroup a]

def drop (k : Nat) (s : stream a) : stream a := λ n => s (k + n)

lemma sum_vals_split (s : stream a) (n k : Nat) :
    sum_vals s (n + k) = sum_vals s n + sum_vals (drop n s) k := by
  induction k generalizing n with
  | zero => simp [sum_vals]
  | succ k ih =>
      simp [sum_vals, drop]
      rw [ih]
      abel
