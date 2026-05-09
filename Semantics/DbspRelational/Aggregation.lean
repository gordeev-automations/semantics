import Semantics.DbspRelational.Relational

open zset

noncomputable section

variable {A : Type} [DecidableEq A]

def count (m : Z[A]) : ℤ := Finsupp.sum m (λ _ n => n)

def count' : Z[A] → Z[ℤ] := λ m => {count m}

theorem count_ok (s : Finset A) : count (zset.from_set s) = s.card := by
  unfold count zset.from_set Finsupp.sum
  simp

theorem count_linear (m1 m2 : Z[A]) : count (m1 + m2) = count m1 + count m2 := by
  unfold count
  apply Finsupp.sum_add_index' <;> simp

theorem count'_ok (s : Finset A) : zset.to_set (count' (zset.from_set s)) = {(s.card : ℤ)} := by
  unfold count' zset.to_set
  rw [count_ok]
  ext a; simp

namespace zset

-- comment from the original Lean3 source:
-- NOTE: this could be generalized to any vector space with ℤ as its constants
protected def sum (m : Z[ℚ]) : ℚ := Finsupp.sum m (λ a n => a * (n : ℚ))

def sum' : Z[ℚ] → Z[ℚ] := λ m => {zset.sum m}

theorem sum_ok (s : Finset ℚ) : zset.sum (zset.from_set s) = Finset.sum s (λ a => a) := by
  unfold zset.sum zset.from_set Finsupp.sum
  simp

theorem sum_linear (m1 m2 : Z[ℚ]) : zset.sum (m1 + m2) = zset.sum m1 + zset.sum m2 := by
  unfold zset.sum
  apply Finsupp.sum_add_index'
  · intro a; simp
  · intro a n1 n2; simp [mul_add, Int.cast_add]

theorem sum'_ok (s : Finset ℚ) : zset.to_set (sum' (zset.from_set s)) = {Finset.sum s (λ a => a)} := by
  unfold sum' zset.to_set
  rw [sum_ok]
  ext a; simp

end zset
