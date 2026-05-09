import Semantics.Incremental
import Semantics.Relational
import Semantics.RelationalIncremental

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
