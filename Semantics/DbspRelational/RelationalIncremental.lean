import Semantics.DbspRelational.Relational
import Semantics.DbspCore.Incremental

open zset

noncomputable section

variable {A : Type} [DecidableEq A]

def distinct_H_at (i d : Z[A]) (x : A) : ℤ :=
  if 0 < i x ∧ (i + d) x ≤ 0 then -1 else if i x ≤ 0 ∧ 0 < (i + d) x then 1 else 0

def distinct_H (i d : Z[A]) : Z[A] :=
  Finsupp.onFinset (i.support ∪ d.support) (distinct_H_at i d)
    (λ x hx => by
      unfold distinct_H_at at hx
      split_ifs at hx with h1 h2
      · rcases h1 with ⟨hix, _⟩
        exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by omega))
      · rcases h2 with ⟨hix_le, hsum⟩
        rw [zset.add_apply] at hsum
        have hdx_pos : 0 < d x := by omega
        exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by omega))
      · simp at hx)

@[simp]
lemma distinct_H_apply (i d : Z[A]) (x : A) : distinct_H i d x = distinct_H_at i d x := rfl

def distinct_incremental : stream Z[A] → stream Z[A] :=
  fun d => (↑²distinct_H) (delay (I d)) d

private lemma ite_ite {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] {x z : α} :
    (if c₁ then (if c₂ then x else z) else z) = (if c₁ ∧ c₂ then x else z) := by
  by_cases h1 : c₁ <;> by_cases h2 : c₂ <;> simp [h1, h2]

theorem distinct_incremental_ok :
    (↑↑distinct)^Δ = @distinct_incremental A _ := by
  funext d
  unfold incremental distinct_incremental
  unfold D
  nth_rw 1 [integral_unfold (a := Z[A]) d]
  conv => lhs; conv => arg 2; rw [← (lifting_time_invariant distinct (by simp) (I d))]
  have h_int : delay (I d) = I (delay d) := Eq.symm (integral_time_invariant (a := Z[A]) d)
  rw [h_int]
  ext t a
  unfold lifting2
  simp
  generalize hi : I (delay d) t = i
  generalize hd : d t = dt
  unfold distinct_H_at
  simp
  repeat rw [← ite_ite]
  split_ifs <;> omega

variable {B : Type} [DecidableEq B]

@[simp]
lemma flatmap_incremental (f : A → Z[B]) :
    (↑↑(zset.flatmap f))^Δ = ↑↑(zset.flatmap f) := by
  apply lti_incremental
  apply lifting_lti
  apply flatmap_linear

@[simp]
lemma map_incremental (f : A → B) :
    (↑↑(zset.map f))^Δ = ↑↑(zset.map f) :=
  flatmap_incremental (λ a => {f a})

variable {C : Type} [DecidableEq C]

theorem equi_join_incremental (π1 : A → C) (π2 : B → C) :
    (↑²(equi_join π1 π2))^Δ2 = times_incremental (↑²(equi_join π1 π2)) := by
  rw [bilinear_incremental (↑²(equi_join π1 π2))]
  · rw [lifting2_time_invariant]
    simp
  · apply lifting_bilinear
    apply equi_join_bilinear

@[simp]
lemma filter_incremental (p : A → Prop) [DecidablePred p] :
    (↑↑(filter p))^Δ = ↑↑(filter p) := by
  apply lti_incremental
  apply lifting_lti
  apply filter_linear

