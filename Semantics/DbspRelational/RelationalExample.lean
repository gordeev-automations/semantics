import Semantics.DbspCore.Incremental
import Semantics.DbspRelational.Relational
import Semantics.DbspRelational.RelationalIncremental

open zset

noncomputable section

class schema where
  (T R : Type)
  (σT : T → Prop) (σR : R → Prop)
  (T1X T2Y Id : Type)
  (π1 : T → T1X × Id) (π2 : R → Id × T2Y)

def πxy (S : schema) (t : (S.T1X × S.Id) × (S.Id × S.T2Y)) : S.T1X × S.T2Y :=
  (t.1.1, t.2.2)

class schema_ok (S : schema) where
  i1 : DecidableEq S.T
  i2 : DecidableEq S.R
  i3 : DecidablePred S.σT
  i4 : DecidablePred S.σR
  i5 : DecidableEq S.T1X
  i6 : DecidableEq S.T2Y
  i7 : DecidableEq S.Id

variable (S : schema) [h : schema_ok S]
attribute [local instance] schema_ok.i1 schema_ok.i2 schema_ok.i3 schema_ok.i4
  schema_ok.i5 schema_ok.i6 schema_ok.i7

def t1 : Z[S.T] → Z[S.T1X × S.Id] :=
  λ t => distinct (zset.map S.π1 (distinct (filter S.σT (distinct t))))

def t2 : Z[S.R] → Z[S.Id × S.T2Y] :=
  λ r => distinct (zset.map S.π2 (distinct (filter S.σR (distinct r))))

def V : Z[S.T] → Z[S.R] → Z[S.T1X × S.T2Y] :=
  λ t r => distinct
    (zset.map (πxy S)
      (equi_join Prod.snd Prod.fst (t1 S t) (t2 S r)))

-- comment from the original Lean3 source:
-- set up optimizations
def pos_equiv {A B : Type} [DecidableEq A] [DecidableEq B] (f1 f2 : Z[A] → Z[B]) :=
  ∀ i, is_bag i → f1 i = f2 i

def pos_equiv2 {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f1 f2 : Z[A] → Z[B] → Z[C]) :=
  ∀ i1 i2, is_bag i1 → is_bag i2 → f1 i1 i2 = f2 i1 i2

infix:50 " =≤= " => pos_equiv
infix:50 " =≤2= " => pos_equiv2

def same {A : Type} (x y : A) := x = y

lemma same_def {A : Type} (x y : A) : same x y = (x = y) := rfl

attribute [local irreducible] same

lemma same_intro {A : Type} (x y : A) : same x y → x = y := by
  unfold same; exact id

lemma same_elim {A : Type} (x : A) : same x x := by
  unfold same; rfl

infix:50 " === " => same

structure sig (A : Type) (p : A → Prop) where
  (witness : A)
  (pf : p witness)

def t1_opt_goal : sig (Z[S.T] → Z[S.T1X × S.Id]) (λ opt => t1 S =≤= opt) :=
  ⟨t1 S, λ _ _ => rfl⟩

def t1_opt : Z[S.T] → Z[S.T1X × S.Id] := (t1_opt_goal S).witness

lemma t1_opt_ok : t1 S =≤= t1_opt S := (t1_opt_goal S).pf

def t2_opt_goal : sig (Z[S.R] → Z[S.Id × S.T2Y]) (λ opt => t2 S =≤= opt) :=
  ⟨t2 S, λ _ _ => rfl⟩

def t2_opt : Z[S.R] → Z[S.Id × S.T2Y] := (t2_opt_goal S).witness

lemma t2_opt_ok : t2 S =≤= t2_opt S := (t2_opt_goal S).pf

-- comment from the original Lean3 source:
-- The optimized ℤ-set query from the paper
def Vopt (t1 : Z[S.T]) (t2 : Z[S.R]) : Z[S.T1X × S.T2Y] :=
  distinct $ zset.map (πxy S)
    (equi_join Prod.snd Prod.fst
      (zset.map S.π1 (filter S.σT t1))
      (zset.map S.π2 (filter S.σR t2)))

def v_opt_goal : sig (Z[S.T] → Z[S.R] → Z[S.T1X × S.T2Y]) (λ opt => V S =≤2= opt) :=
  ⟨Vopt S, by
    intro i1 i2 hpos1 hpos2
    simp [V, Vopt, t1, t2]
    rw [filter_distinct_dedup S.σT i1]
    have hpos_f1 : is_bag (filter S.σT i1) := filter_pos S.σT i1 hpos1
    rw [map_distinct_dedup S.π1 (filter S.σT i1) hpos_f1]
    rw [filter_distinct_dedup S.σR i2]
    have hpos_f2 : is_bag (filter S.σR i2) := filter_pos S.σR i2 hpos2
    rw [map_distinct_dedup S.π2 (filter S.σR i2) hpos_f2]
    have hpos_left : is_bag (zset.map S.π1 (filter S.σT i1)) := map_pos S.π1 (filter S.σT i1) hpos_f1
    have hpos_right : is_bag (zset.map S.π2 (filter S.σR i2)) := map_pos S.π2 (filter S.σR i2) hpos_f2
    rw [join_distinct_comm Prod.snd Prod.fst
      (zset.map S.π1 (filter S.σT i1)) (zset.map S.π2 (filter S.σR i2))
      hpos_left hpos_right]
    have hpos_join : is_bag (equi_join Prod.snd Prod.fst
      (zset.map S.π1 (filter S.σT i1)) (zset.map S.π2 (filter S.σR i2))) :=
      equi_join_pos Prod.snd Prod.fst
        (zset.map S.π1 (filter S.σT i1)) (zset.map S.π2 (filter S.σR i2))
        hpos_left hpos_right
    rw [map_distinct_dedup (πxy S) _ hpos_join]⟩

lemma v_opt_ok : V S =≤2= Vopt S := (v_opt_goal S).pf

lemma v_lifted : ↑²(Vopt S) =
  λ t1 t2 => ↑↑distinct (↑↑(zset.map (πxy S)) (↑²(equi_join Prod.snd Prod.fst)
    (↑↑(zset.map S.π1) (↑↑(filter S.σT) t1))
    (↑↑(zset.map S.π2) (↑↑(filter S.σR) t2)))) := rfl

-- comment from the original Lean3 source:
-- This is the intermediate incremental circuit
def VΔ1 (t1 : stream Z[S.T]) (t2 : stream Z[S.R]) : stream Z[S.T1X × S.T2Y] :=
  (↑↑distinct)^Δ $ ↑↑(zset.map (πxy S)) $ (↑²(equi_join Prod.snd Prod.fst))^Δ2
    (↑↑(zset.map S.π1) (↑↑(filter S.σT) t1))
    (↑↑(zset.map S.π2) (↑↑(filter S.σR) t2))

lemma VΔ1_ok : (↑²(Vopt S))^Δ2 = VΔ1 S := by
  funext t1 t2
  unfold VΔ1
  rw [incremental2_unfold, v_lifted]
  rw [D_push, D_push]
  rw [map_incremental (πxy S)]
  rw [D_push2, D_push, D_push, D_push, D_push]
  rw [map_incremental S.π1, map_incremental S.π2]
  rw [D_push]
  simp

def VΔ (t1 : stream Z[S.T]) (t2 : stream Z[S.R]) : stream Z[S.T1X × S.T2Y] :=
  distinct_incremental $ ↑↑(zset.map $ πxy S) $ times_incremental (↑²(equi_join Prod.snd Prod.fst))
    (↑↑(zset.map S.π1) (↑↑(filter S.σT) t1))
    (↑↑(zset.map S.π2) (↑↑(filter S.σR) t2))

theorem VΔ_ok : (↑²(Vopt S))^Δ2 = VΔ S := by
  rw [VΔ1_ok]
  funext t1 t2
  unfold VΔ1
  rw [distinct_incremental_ok, equi_join_incremental]
  rfl
