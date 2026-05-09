import Semantics.DbspRelational.ZSet
import Semantics.DbspCore.Linear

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
variable {C : Type} [DecidableEq C]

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

theorem map_ok (f : A → B) (s : Finset A) :
    (zset.map f (zset.from_set s)).support = s.image f := by
  ext b
  simp [Finsupp.mem_support_iff, map_is_card]

theorem map_pos (f : A → B) : fun_positive (zset.map f) := by
  intro m hm a
  exact map_at_nonneg f m a hm

section filter

variable (p : A → Prop) [DecidablePred p]

def filter (m : Z[A]) : Z[A] := {
  support := m.support.filter p
  toFun := λ a => if p a then m a else 0
  mem_support_toFun := by
    intro a
    simp
    exact ⟨λ ⟨h1, h2⟩ => ⟨h2, h1⟩, λ ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
}

lemma filter_support (m : Z[A]) : (filter p m).support = m.support.filter p := rfl

@[simp]
lemma filter_apply (m : Z[A]) (a : A) : filter p m a = if p a then m a else 0 := rfl

theorem filter_ok (s : Finset A) :
    zset.to_set (filter p (zset.from_set s)) = s.filter p := by
  ext a
  simp [filter_apply, elem_mp, and_comm]

lemma filter_linear (m1 m2 : Z[A]) : filter p (m1 + m2) = filter p m1 + filter p m2 := by
  ext a
  simp [zset.add_apply]
  split_ifs <;> rfl

theorem filter_pos : fun_positive (filter p) := by
  intro m hm
  intro a
  simp [filter_apply]
  split_ifs
  · apply hm
  · rfl

lemma filter_0 : filter p 0 = 0 := by
  ext a; simp

end filter

section product

def product (m1 : Z[A]) (m2 : Z[B]) : Z[A × B] := {
  support := Finset.product m1.support m2.support
  toFun := λ ⟨a, b⟩ => m1 a * m2 b
  mem_support_toFun := by
    intro x; rcases x with ⟨a, b⟩; simp
}

@[simp]
lemma product_apply (m1 : Z[A]) (m2 : Z[B]) (ab : A × B) :
    product m1 m2 ab = m1 ab.1 * m2 ab.2 := by
  rcases ab with ⟨a, b⟩; rfl

theorem product_ok (s1 : Finset A) (s2 : Finset B) :
    zset.to_set (product (zset.from_set s1) (zset.from_set s2)) = Finset.product s1 s2 := by
  ext ab
  dsimp [zset.to_set, product]
  simp

theorem product_bilinear : bilinear (product : Z[A] → Z[B] → Z[A × B]) := by
  constructor
  · intro x1 x2 y
    ext ab; rcases ab with ⟨a, b⟩; simp; ring
  · intro x y1 y2
    ext ab; rcases ab with ⟨a, b⟩; simp; ring

theorem product_pos : fun_positive2 (product : Z[A] → Z[B] → Z[A × B]) := by
  intro m1 m2 h1 h2 ab
  rcases ab with ⟨a, b⟩
  simpa using mul_nonneg (h1 a) (h2 b)

@[simp]
lemma product_0 : product (0 : Z[A]) (0 : Z[B]) = (0 : Z[A × B]) := by
  ext x; simp

section equi_join

variable (π1 : A → C) (π2 : B → C)

def equi_join (m1 : Z[A]) (m2 : Z[B]) : Z[A × B] :=
  filter (λ t => π1 t.1 = π2 t.2) (product m1 m2)

@[simp]
lemma equi_join_apply (m1 : Z[A]) (m2 : Z[B]) (t : A × B) :
    equi_join π1 π2 m1 m2 t = if π1 t.1 = π2 t.2 then m1 t.1 * m2 t.2 else 0 := by
  unfold equi_join; simp

theorem equi_join_bilinear : bilinear (equi_join π1 π2) := by
  dsimp [bilinear]
  constructor
  · intro x1 x2 y
    unfold equi_join
    rw [product_bilinear.1, filter_linear]
  · intro x y1 y2
    unfold equi_join
    rw [product_bilinear.2, filter_linear]

theorem equi_join_pos : fun_positive2 (equi_join π1 π2) := by
  intro m1 m2 h1 h2
  apply filter_pos
  apply product_pos
  exact h1
  exact h2

@[simp]
lemma equi_join_0_l (b : Z[B]) : equi_join π1 π2 0 b = 0 := by
  ext x; simp

@[simp]
lemma equi_join_0_r (a : Z[A]) : equi_join π1 π2 a 0 = 0 := by
  ext x; simp

end equi_join

end product

-- comment from the original Lean3 source:
-- TODO: paper says intersection can be defined as a special case of an
-- equijoin, but this construction requires projecting A × A → A (where both are
-- equal due to the filter), and it's not obvious that project preserves
-- bilinearity. In any case the direct definition is straightforward.
section intersect

def intersect (m1 m2 : Z[A]) : Z[A] := {
  support := m1.support ∩ m2.support
  toFun := λ a => m1 a * m2 a
  mem_support_toFun := by
    intro a
    simp [mul_ne_zero, Finset.mem_inter, Finsupp.mem_support_iff]
}

instance : Inter Z[A] := ⟨intersect⟩

@[simp]
lemma intersect_apply (m1 m2 : Z[A]) (a : A) : (m1 ∩ m2) a = m1 a * m2 a := rfl

@[simp]
lemma intersect_0 : (0 : Z[A]) ∩ (0 : Z[A]) = (0 : Z[A]) := by
  ext a; simp

@[simp]
lemma intersect_support (m1 m2 : Z[A]) : (m1 ∩ m2).support = m1.support ∩ m2.support := by
  ext a; simp

theorem intersect_ok (s1 s2 : Finset A) :
    zset.to_set (zset.from_set s1 ∩ zset.from_set s2) = s1 ∩ s2 := by
  ext a
  dsimp [zset.to_set, Inter.inter, intersect]
  simp

theorem intersect_pos : fun_positive2 (fun (m1 m2 : Z[A]) => m1 ∩ m2) := by
  intro m1 m2 h1 h2 a
  simp
  apply mul_nonneg (h1 a) (h2 a)

theorem intersect_bilinear : bilinear (fun (m1 m2 : Z[A]) => m1 ∩ m2) := by
  constructor
  · intro x1 x2 y; ext a; simp; ring
  · intro x y1 y2; ext a; simp; ring

end intersect

def difference (m1 m2 : Z[A]) : Z[A] := distinct (m1 - m2)

theorem difference_ok (s1 s2 : Finset A) :
    zset.to_set (difference (zset.from_set s1) (zset.from_set s2)) = s1 \ s2 := by
  ext a
  dsimp [zset.to_set, difference]
  simp [distinct, zset.sub_apply, zset.from_set_apply, Finset.mem_sdiff]
  by_cases ha1 : a ∈ s1 <;> by_cases ha2 : a ∈ s2 <;> simp [ha1, ha2]

variable {K : Type} [DecidableEq K]

def group_by (p : A → K) (m : Z[A]) : DFinsupp (λ (_ : K) => Z[A]) :=
  DFinsupp.mk (m.support.image p) (λ k =>
    Finsupp.onFinset (m.support.filter (λ a => p a = k))
      (λ a => if p a = k then m a else 0)
      (λ a ha => by
        have : (if p a = k then m a else 0) ≠ 0 := ha
        split_ifs at this with hpa
        · simp [hpa, Finset.mem_filter, Finsupp.mem_support_iff, this]
        · simp at this))

@[simp]
lemma group_by_apply (p : A → K) (m : Z[A]) (k : K) (a : A) :
    group_by p m k a = if p a = k then m a else 0 := by
  unfold group_by
  by_cases hk : k ∈ Finset.image p m.support
  · simp [hk]
  · dsimp
    split_ifs with hpa
    · have ha_support : a ∉ m.support := by
        intro ha; apply hk; exact Finset.mem_image.mpr ⟨a, ha, hpa⟩
      have ha_not_mem : a ∉ (m : Z[A]) := by rw [elem_eq]; exact ha_support
      have ha_zero : m a = 0 := (not_elem_mp a m).mp ha_not_mem
      simp [ha_zero]
    · rfl

lemma group_by_support (p : A → K) (m : Z[A]) (k : K) :
    (group_by p m k).support = m.support.filter (λ a => p a = k) := by
  unfold group_by
  by_cases hk : k ∈ Finset.image p m.support
  · ext a; simp [hk, and_comm]
  · ext a; simp [hk]
    intro hma_ne_zero hpa
    have ha_support : a ∈ m.support := Finsupp.mem_support_iff.mpr hma_ne_zero
    apply hk
    exact Finset.mem_image.mpr ⟨a, ha_support, hpa⟩

lemma elem_group_by (p : A → K) (m : Z[A]) (k : K) (a : A) :
    a ∈ group_by p m k ↔ p a = k ∧ a ∈ m := by
  rw [elem_mp, elem_mp]
  simp

lemma group_by_linear (p : A → K) (m1 m2 : Z[A]) :
    group_by p (m1 + m2) = group_by p m1 + group_by p m2 := by
  refine DFinsupp.ext (λ k => ?_)
  refine Finsupp.ext (λ a => ?_)
  simp
  split_ifs <;> simp

-- comment from the original Lean3 source:
-- A few properties about [distinct]
lemma filter_distinct_comm (p : A → Prop) [DecidablePred p] (i : Z[A]) :
    filter p (distinct i) = distinct (filter p i) := by
  ext a; simp; split_ifs <;> try omega <;> simp

theorem product_distinct_comm (i1 : Z[A]) (i2 : Z[B]) (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    product (distinct i1) (distinct i2) = distinct (product i1 i2) := by
  ext ab; rcases ab with ⟨a, b⟩; simp
  have h1 : 0 ≤ i1 a := hpos1 a
  have h2 : 0 ≤ i2 b := hpos2 b
  by_cases hpa : 0 < i1 a
  · by_cases hpb : 0 < i2 b
    · have hprod : 0 < i1 a * i2 b := mul_pos hpa hpb
      simp [hpa, hpb, hprod]
    · have h2zero : i2 b = 0 := by omega
      simp [hpa, h2zero]
  · have h1zero : i1 a = 0 := by omega
    simp [h1zero]

theorem join_distinct_comm (π1 : A → C) (π2 : B → C) (i1 : Z[A]) (i2 : Z[B])
    (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    equi_join π1 π2 (distinct i1) (distinct i2) = distinct (equi_join π1 π2 i1 i2) := by
  unfold equi_join
  rw [← filter_distinct_comm, ← product_distinct_comm i1 i2 hpos1 hpos2]

theorem intersect_distinct_comm (i1 i2 : Z[A]) (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    distinct i1 ∩ distinct i2 = distinct (i1 ∩ i2) := by
  ext a; simp
  have h1 : 0 ≤ i1 a := hpos1 a
  have h2 : 0 ≤ i2 a := hpos2 a
  by_cases hpa : 0 < i1 a
  · by_cases hpb : 0 < i2 a
    · have hprod : 0 < i1 a * i2 a := mul_pos hpa hpb
      simp [hpa, hpb, hprod]
    · have h2zero : i2 a = 0 := by omega
      simp [hpa, h2zero]
  · have h1zero : i1 a = 0 := by omega
    simp [h1zero]

@[simp]
lemma distinct_idem (i : Z[A]) : distinct (distinct i) = distinct i := by
  ext a; simp; split_ifs <;> omega

lemma filter_distinct_dedup (p : A → Prop) [DecidablePred p] (i : Z[A]) :
    distinct (filter p (distinct i)) = distinct (filter p i) := by
  rw [filter_distinct_comm, distinct_idem]

theorem add_distinct_dedup (i1 i2 : Z[A]) (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    distinct (distinct i1 + distinct i2) = distinct (i1 + i2) := by
  ext a; simp
  have h1 := hpos1 a; have h2 := hpos2 a
  simp at h1 h2
  split_ifs <;> omega

theorem product_distinct_dedup (i1 : Z[A]) (i2 : Z[B]) (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    distinct (product (distinct i1) (distinct i2)) = distinct (product i1 i2) := by
  rw [product_distinct_comm i1 i2 hpos1 hpos2, distinct_idem]

theorem join_distinct_dedup (π1 : A → C) (π2 : B → C) (i1 : Z[A]) (i2 : Z[B])
    (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    distinct (equi_join π1 π2 (distinct i1) (distinct i2)) = distinct (equi_join π1 π2 i1 i2) := by
  rw [join_distinct_comm π1 π2 i1 i2 hpos1 hpos2, distinct_idem]

theorem intersect_distinct_dedup (i1 i2 : Z[A]) (hpos1 : is_bag i1) (hpos2 : is_bag i2) :
    distinct (distinct i1 ∩ distinct i2) = distinct (i1 ∩ i2) := by
  rw [intersect_distinct_comm i1 i2 hpos1 hpos2, distinct_idem]

theorem map_inj_distinct_comm (f : A → B) (hf_inj : Function.Injective f) (i : Z[A]) (hpos : is_bag i) :
    distinct (zset.map f i) = zset.map f (distinct i) := by
  ext b
  rw [distinct_apply]
  have hmappos := map_at_pos f i b hpos
  by_cases hb : zset.map f i b > 0
  · rw [if_pos hb, map_apply]
    rcases hmappos.mp hb with ⟨a, ha_mem, ha_eq⟩
    have ha_pos : 0 < i a := by
      have ha_nonneg : 0 ≤ i a := hpos a
      have ha_nonzero : i a ≠ 0 := by rw [← elem_mp]; exact ha_mem
      omega
    have ha_in_support : a ∈ (distinct i).support := by simp [ha_pos]
    apply Eq.symm
    have hfilter : ((distinct i).support.filter (λ x => f x = b)) = {a} := by
      ext x; constructor
      · intro hx
        rcases Finset.mem_filter.mp hx with ⟨hx_support, hfx_eq⟩
        apply Finset.mem_singleton.mpr
        apply hf_inj (hfx_eq.trans ha_eq.symm)
      · intro hx
        rcases Finset.mem_singleton.mp hx with rfl
        refine Finset.mem_filter.mpr ⟨ha_in_support, ha_eq⟩
    calc
      (distinct i).support.sum (λ x => if f x = b then (distinct i) x else 0)
          = ((distinct i).support.filter (λ x => f x = b)).sum (λ x => (distinct i) x) := by
            rw [← Finset.sum_filter]
      _ = ({a} : Finset A).sum (λ x => (distinct i) x) := by rw [hfilter]
      _ = (distinct i) a := by rw [Finset.sum_singleton]
      _ = 1 := by simp [ha_pos]
  · rw [if_neg hb, map_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro x hx
    have hx_pos : 0 < i x := by
      have hx_ne_zero : (distinct i) x ≠ 0 := Finsupp.mem_support_iff.mp hx
      simp at hx_ne_zero; omega
    have hx_mem : x ∈ i := by rw [elem_mp]; omega
    split_ifs with hfx
    · exfalso; exact hb (hmappos.mpr ⟨x, hx_mem, hfx⟩)
    · rfl

theorem map_distinct_dedup (f : A → B) (i : Z[A]) (hpos : is_bag i) :
    distinct (zset.map f (distinct i)) = distinct (zset.map f i) := by
  ext b
  simp
  have hmappos_d := map_at_pos f (distinct i) b (distinct_is_bag i)
  have hmappos_i := map_at_pos f i b hpos
  have h_eq : (0 < zset.map f (distinct i) b) ↔ (0 < zset.map f i b) := by
    rw [hmappos_d, hmappos_i]
    constructor
    · rintro ⟨a, ha_d, ha_eq⟩; exact ⟨a, ((distinct_elem hpos).mp ha_d), ha_eq⟩
    · rintro ⟨a, ha_i, ha_eq⟩; exact ⟨a, ((distinct_elem hpos).mpr ha_i), ha_eq⟩
  simp [h_eq]
