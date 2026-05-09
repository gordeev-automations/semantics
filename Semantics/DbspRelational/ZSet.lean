import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-
comment from the original Lean3 source:

/-!
# Z-sets

The type `Z[A]` is called a Z-set over elements of type A, which we can think of as a
collection of rows of type A. However, Z-sets are more general in that they allow *integer
multiplicities*; multiplicities greater than 1 correspond to duplicates, while negative
multiplicities correspond to retractions or deletions. Hence `Z[A]` can be used not only to
represent a table with rows of type A but also changes to such a table.

Formally `Z[A]` is modeled as a function `A → ℤ` with finite support; that is, only finitely
many elements have non-zero multiplicity. This is necessary to support well-defined summations
over Z-sets.

`Z[A]` has a group structure that is essentially inherited from ℤ (the operations are all
pointwise). Similarly, it has a partial ordering where `m1 ≤ m2 := ∀ x, m1 x ≤ m2 x`.

Note that `Z[A]` is isomorphic to the free abelian group over `A`, so it is in a formal sense
the minimum needed to give `A` a group structure.

In this Lean 4 port, we use `Finsupp` instead of the original `DFinsupp` for a cleaner API.
-/

-/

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

-- comment from the original Lean3 source:
-- TODO: data.dfinsupp.order does contain a partial_order, but it had some weird
-- behavior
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

-- comment from the original Lean3 source:
-- TODO: how do I define `ordered_add_comm_group Z[A]` by just extending the existing
-- instances?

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

def is_set (m : Z[A]) := ∀ a, a ∈ m → m a = 1

-- comment from the original Lean3 source:
-- Unlike the paper, we use [is_bag] for the property on ℤ-sets, [fun_positive] for the
-- property on functions, [positive] for streams, and [is_positive] for the property on
-- operators.
def is_bag (m : Z[A]) := 0 ≤ m

def fun_positive {A B : Type} [DecidableEq A] [DecidableEq B] (f : Z[A] → Z[B]) :=
  ∀ m, is_bag m → is_bag (f m)

def fun_positive2 {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Z[A] → Z[B] → Z[C]) :=
  ∀ m1 m2, is_bag m1 → is_bag m2 → is_bag (f m1 m2)

lemma elem_mp (m : Z[A]) (a : A) : a ∈ m ↔ m a ≠ 0 := by
  rw [elem_eq]; simp

-- comment from the original Lean3 source:
-- mp stands for multiplicity, the result of applying a zset to an element

lemma not_elem_mp (a : A) (m : Z[A]) : a ∉ m ↔ m a = 0 := by
  rw [elem_eq]; simp

lemma is_set_or (s : Z[A]) : is_set s ↔ ∀ a, s a = 0 ∨ s a = 1 := by
  unfold is_set
  constructor
  · intro h a
    rw [← not_elem_mp a s]
    by_cases hmem : a ∈ s
    · have := h a hmem; tauto
    · tauto
  · intro h a hmem
    rcases h a with (h0 | h1)
    · rw [elem_mp] at hmem; exfalso; exact hmem h0
    · exact h1

@[simp]
lemma is_set_0 : is_set (0 : Z[A]) := by
  rw [is_set_or]
  intro a; left; simp

lemma set_is_bag (s : Z[A]) (hset : is_set s) : is_bag s := by
  intro a
  rcases ((is_set_or _).mp hset a) with (h0 | h1)
  · rw [h0]; exact le_rfl
  · rw [h1]; simp

@[simp]
lemma elem_single (a x : A) : x ∈ ({a} : Z[A]) ↔ a = x := by
  rw [elem_mp]; simp

def distinct (m : Z[A]) : Z[A] := {
  support := m.support.filter (λ a => m a > 0)
  toFun := λ a => if m a > 0 then 1 else 0
  mem_support_toFun := by
    intro a
    simp
    intro hpos; omega
}

@[simp]
lemma distinct_apply (m : Z[A]) (a : A) : distinct m a = if m a > 0 then 1 else 0 := rfl

@[simp]
lemma support_single (a : A) : ({a} : Z[A]).support = {a} := by
  ext x; simp; tauto

variable {B : Type} [DecidableEq B]

-- comment from the original Lean3 source:
-- map is sufficiently complex and specific to the zset representation that we
-- define it here and prove some basic properties, from which it is much easier
-- to reason about it as a relational operator

def flatmap (f : A → Z[B]) (m : Z[A]) : Z[B] :=
  Finsupp.sum m (λ a n => n • f a)

theorem flatmap_0 (f : A → Z[B]) : flatmap f 0 = 0 := rfl

theorem flatmap_linear (f : A → Z[B]) (m1 m2 : Z[A]) :
    flatmap f (m1 + m2) = flatmap f m1 + flatmap f m2 := by
  unfold flatmap
  apply Finsupp.sum_add_index'
  · intro a; simp
  · intro a n1 n2
    apply add_zsmul

def map (f : A → B) (m : Z[A]) : Z[B] := flatmap (λ a => {f a}) m

theorem map_linear (f : A → B) (m1 m2 : Z[A]) :
    zset.map f (m1 + m2) = zset.map f m1 + zset.map f m2 :=
  flatmap_linear (λ a => {f a}) m1 m2

lemma map_apply (f : A → B) (m : Z[A]) (b : B) :
    zset.map f m b = m.support.sum (λ a => if f a = b then m a else 0) := by
  unfold zset.map flatmap
  rw [Finsupp.sum_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    (m a • ({f a} : Z[B])) b = m a • (({f a} : Z[B]) b) := rfl
    _ = m a • (if f a = b then 1 else 0) := by rw [zset.single_apply]
    _ = if f a = b then m a else 0 := by split_ifs <;> simp

lemma map_is_card (f : A → B) (s : Finset A) (b : B) :
    zset.map f (zset.from_set s) b = (s.val.map f).count b := by
  rw [map_apply, from_set_support]
  have hsum : s.sum (λ a => if f a = b then (zset.from_set s) a else 0) =
              ((s.filter (λ a => f a = b)).card : ℤ) := by
    calc
      s.sum (λ a => if f a = b then (zset.from_set s) a else 0)
          = s.sum (λ a => if f a = b then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [ha]
      _ = (s.filter (λ a => f a = b)).sum (λ _ => (1 : ℤ)) := by simp
      _ = ((s.filter (λ a => f a = b)).card : ℤ) := by simp
  rw [hsum, Multiset.count_map]
  norm_cast
  simpa [Finset.card, Finset.filter_val, eq_comm]

namespace finset

-- comment from the original Lean3 source:
-- `Finset.sum_nonneg` and `Finset.sum_pos` are not available as standard lemmas
-- for ℤ in mathlib, so we prove them here.

lemma sum_nonneg (s : Finset A) (f : A → ℤ) (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ s.sum f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    have ha_nonneg : 0 ≤ f a := h a (Finset.mem_insert_self a s')
    have hs'_nonneg : ∀ x ∈ s', 0 ≤ f x := λ x hx => h x (Finset.mem_insert_of_mem hx)
    have ih' : 0 ≤ s'.sum f := ih hs'_nonneg
    linarith

lemma sum_pos (s : Finset A) (f : A → ℤ) (hpos : ∃ a, a ∈ s ∧ 0 < f a)
    (hnn : ∀ x ∈ s, 0 ≤ f x) : 0 < s.sum f := by
  rcases hpos with ⟨a, ha, hfa⟩
  rw [← Finset.add_sum_erase s f ha]
  have h : 0 ≤ (s.erase a).sum f :=
    sum_nonneg _ _ (λ x hx => hnn x (Finset.mem_of_mem_erase hx))
  linarith

end finset

lemma map_at_nonneg (f : A → B) (m : Z[A]) (b : B) (hpos : is_bag m) :
    0 ≤ zset.map f m b := by
  rw [map_apply]
  apply finset.sum_nonneg
  intro a ha
  split_ifs
  · apply hpos a
  · rfl

lemma map_at_pos (f : A → B) (m : Z[A]) (b : B) (hpos : is_bag m) :
    (0 < zset.map f m b) ↔ (∃ a, a ∈ m ∧ f a = b) := by
  rw [map_apply]
  constructor
  · intro hsum
    by_cases hex : ∃ a, a ∈ m ∧ f a = b
    · exact hex
    · exfalso
      have hzero : m.support.sum (λ a => if f a = b then m a else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        split_ifs with hfa
        · have ha_mem : a ∈ m := by
            rw [elem_mp]
            exact Finsupp.mem_support_iff.mp ha
          exfalso; exact hex (Exists.intro a (And.intro ha_mem hfa))
        · rfl
      rw [hzero] at hsum
      exact lt_irrefl 0 hsum
  · intro ⟨a, ha_mem, hfa⟩
    have ha_nonzero : m a ≠ 0 := by
      rw [← elem_mp]; exact ha_mem
    have ha_pos : 0 < m a := by
      have ha_nonneg : 0 ≤ m a := hpos a
      omega
    have ha_support : a ∈ m.support := by
      rw [Finsupp.mem_support_iff]
      exact ha_nonzero
    have hterm_pos : 0 < (if f a = b then m a else 0) := by
      simp [hfa, ha_pos]
    have hsum_ex : ∃ a, a ∈ m.support ∧ 0 < (if f a = b then m a else 0) :=
      Exists.intro a (And.intro ha_support hterm_pos)
    refine finset.sum_pos _ _ hsum_ex ?_
    intro x hx
    split_ifs
    · apply hpos x
    · rfl

end zset
