import Semantics.ZSet
import Semantics.Linear

open zset

noncomputable section

variable {A : Type} [DecidableEq A]

lemma distinct_is_set (m : Z[A]) : is_set (distinct m) := by
  intro a ha
  rw [elem_mp] at ha
  rw [distinct_apply] at ha
  split_ifs at ha with h
  · rw [distinct_apply, if_pos h]
  · exfalso; exact ha rfl

lemma distinct_is_bag (m : Z[A]) : is_bag (distinct m) :=
  set_is_bag _ (distinct_is_set m)

lemma distinct_set_id (m : Z[A]) (h : is_set m) : distinct m = m := by
  ext a
  simp
  rcases ((is_set_or _).mp h a) with (hma | hma)
  · rw [hma, if_neg]; omega
  · rw [hma, if_pos]; omega

@[simp]
lemma distinct_set_simp (m : Z[A]) : is_set (distinct m) ↔ True := by
  simp [distinct_is_set m]

@[simp]
lemma distinct_bag_simp (m : Z[A]) : is_bag (distinct m) ↔ True := by
  simp [distinct_is_bag m]

lemma distinct_elem {m : Z[A]} {a : A} (hpos : is_bag m) : a ∈ distinct m ↔ a ∈ m := by
  have ha_nonneg : 0 ≤ m a := hpos a
  rw [elem_mp, elem_mp, distinct_apply]
  split_ifs with h
  · have ha_nonzero : m a ≠ 0 := by omega
    simp [ha_nonzero]
  · have ha_zero : m a = 0 := by omega
    simp [ha_zero]

lemma distinct_pos : fun_positive (@distinct A _) := by
  intro f hp
  simp

@[simp]
lemma distinct_0 : distinct (0 : Z[A]) = 0 := rfl

variable {B : Type} [DecidableEq B]

def query (A B : Type) [DecidableEq A] [DecidableEq B] := Operator Z[A] Z[B]

def union (m1 m2 : Z[A]) := distinct (m1 + m2)

instance : Union Z[A] := ⟨union⟩

lemma union_eq (m1 m2 : Z[A]) : m1 ∪ m2 = union m1 m2 := rfl

lemma union_apply (m1 m2 : Z[A]) (a : A) :
    union m1 m2 a = if 0 < m1 a + m2 a then 1 else 0 := by
  unfold union distinct; simp

theorem union_ok (s1 s2 : Finset A) :
    zset.to_set (zset.from_set s1 ∪ zset.from_set s2) = s1 ∪ s2 := by
  ext a
  simp [union, zset.to_set, zset.from_set, distinct, zset.add_apply, union_eq]
  by_cases ha1 : a ∈ s1 <;> by_cases ha2 : a ∈ s2 <;> simp [ha1, ha2]

theorem union_pos : fun_positive2 (@union A _) := by
  intro m1 m2 h1 h2
  intro a
  rw [union_apply]
  split_ifs <;> simp
