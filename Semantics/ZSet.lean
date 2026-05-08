import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic

noncomputable section

abbrev zset (A : Type) [DecidableEq A] := A →₀ ℤ

notation "Z[" T "]" => zset T

namespace zset

variable {A : Type} [DecidableEq A]

@[simp]
lemma add_apply (m1 m2 : Z[A]) (a : A) : (m1 + m2) a = m1 a + m2 a := rfl

@[simp]
lemma sub_apply (m1 m2 : Z[A]) (a : A) : (m1 - m2) a = m1 a - m2 a := rfl

@[simp]
lemma neg_apply (m : Z[A]) (a : A) : (-m) a = -(m a) := rfl

protected def empty : Z[A] := 0
instance : EmptyCollection Z[A] := ⟨zset.empty⟩

protected def single (a : A) : Z[A] := Finsupp.single a 1
instance : Singleton A Z[A] := ⟨zset.single⟩

protected def insert (a : A) (m : Z[A]) : Z[A] := m + {a}
instance : Insert A Z[A] := ⟨zset.insert⟩

@[simp]
lemma empty_apply (a : A) : (∅ : Z[A]) a = 0 := rfl

@[simp]
lemma single_apply (a a' : A) : ({a} : Z[A]) a' = if a = a' then 1 else 0 := by
  have : ({a} : Z[A]) = Finsupp.single a 1 := rfl
  rw [this, Finsupp.single_apply]

@[simp]
lemma insert_apply (a : A) (m : Z[A]) (a' : A) :
    (insert a m : Z[A]) a' = m a' + (if a = a' then 1 else 0) := by
  have : (insert a m : Z[A]) = m + Finsupp.single a 1 := rfl
  rw [this, add_apply, Finsupp.single_apply]

instance : PartialOrder Z[A] := {
  le := λ m1 m2 => ∀ a, m1 a ≤ m2 a
  le_refl := by intro m a; exact le_refl _
  le_trans := by
    intro m1 m2 m3 h12 h23 a
    exact le_trans (h12 a) (h23 a)
  le_antisymm := by
    intro m1 m2 hle1 hle2
    apply Finsupp.ext
    intro a
    exact le_antisymm (hle1 a) (hle2 a)
}

lemma zset_le_ext (m1 m2 : Z[A]) : (m1 ≤ m2) = (∀ a, m1 a ≤ m2 a) := rfl

instance : Membership A Z[A] := ⟨λ (z : zset A) (x : A) => x ∈ z.support⟩

lemma elem_eq (a : A) (m : Z[A]) : (a ∈ m) = (a ∈ m.support) := rfl

protected def from_set (s : Finset A) : Z[A] := {
  support := s
  toFun := λ a => if a ∈ s then 1 else 0
  mem_support_toFun := by intro a; simp
}

@[simp]
lemma from_set_0 : zset.from_set (∅ : Finset A) = 0 := by
  ext a; simp [zset.from_set]

@[simp]
lemma from_set_apply (s : Finset A) (a : A) : zset.from_set s a = if a ∈ s then 1 else 0 := rfl

@[simp]
lemma from_set_support (s : Finset A) : (zset.from_set s).support = s := by
  ext a; simp [zset.from_set]

protected def to_set (s : Z[A]) : Finset A := s.support

@[simp]
lemma elem_to_set (a : A) (m : Z[A]) : a ∈ m.to_set ↔ a ∈ m := by rfl

@[simp]
lemma elem_from_set (a : A) (s : Finset A) : a ∈ zset.from_set s ↔ a ∈ s := by
  rw [elem_eq]; simp

lemma to_from_set (s : Finset A) : (zset.from_set s).to_set = s := by
  ext a; simp

end zset
