import Semantics.Operators
import Semantics.Linear
import Semantics.StreamElim
import Semantics.Incremental

namespace ckt

section ckts

variable (Func : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type)
variable (Func_denote : ∀ {a b : Type} [AddCommGroup a] [AddCommGroup b], Func a b → (a → b))

inductive ckt : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type 1
  | delay {a : Type} [AddCommGroup a] : ckt a a
  | derivative {a : Type} [AddCommGroup a] : ckt a a
  | integral {a : Type} [AddCommGroup a] : ckt a a
  | incremental {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : ckt a b) : ckt a b
  | lifting {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : Func a b) : ckt a b
  | seq {a b c : Type} [AddCommGroup a] [AddCommGroup b] [AddCommGroup c]
      (f1 : ckt a b) (f2 : ckt b c) : ckt a c
  | par {a₁ b₁ a₂ b₂ : Type} [AddCommGroup a₁] [AddCommGroup a₂] [AddCommGroup b₁] [AddCommGroup b₂]
      (f1 : ckt a₁ b₁) (f2 : ckt a₂ b₂) : ckt (a₁ × a₂) (b₁ × b₂)
  | feedback {a b : Type} [AddCommGroup a] [AddCommGroup b] (F : ckt (a × b) b) : ckt a b

variable {a b c d : Type} [AddCommGroup a] [AddCommGroup b] [AddCommGroup c] [AddCommGroup d]

def denote {a b : Type} [AddCommGroup a] [AddCommGroup b] : ckt Func a b → stream a → stream b
  | ckt.delay => delay
  | ckt.derivative => D
  | ckt.integral => I
  | ckt.incremental f => (denote f)^Δ
  | ckt.lifting f => ↑↑(Func_denote f)
  | ckt.seq f1 f2 => λ s => denote f2 (denote f1 s)
  | ckt.par f1 f2 => uncurry_op (λ x1 x2 => sprod (denote f1 x1, denote f2 x2))
  | ckt.feedback F => λ s => fix (λ α => denote F (sprod (s, delay α)))

def equiv (f1 f2 : ckt Func a b) := denote Func Func_denote f1 = denote Func Func_denote f2

@[refl]
lemma equiv_refl (f : ckt Func a b) : equiv Func Func_denote f f := by
  unfold equiv; rfl

@[symm]
lemma equiv_symm (f1 f2 : ckt Func a b) (h : equiv Func Func_denote f1 f2) : equiv Func Func_denote f2 f1 := by
  unfold equiv at h ⊢; rw [h]

@[trans]
lemma equiv_trans (f1 f2 f3 : ckt Func a b) (h12 : equiv Func Func_denote f1 f2) (h23 : equiv Func Func_denote f2 f3) : equiv Func Func_denote f1 f3 := by
  unfold equiv at h12 h23 ⊢; rw [h12, h23]

@[simp]
lemma denote_seq (f1 : ckt Func a b) (f2 : ckt Func b c) :
    denote Func Func_denote (ckt.seq f1 f2) = λ x => denote Func Func_denote f2 (denote Func Func_denote f1 x) := rfl

@[simp]
lemma denote_par (f1 : ckt Func a b) (f2 : ckt Func c d) :
    denote Func Func_denote (ckt.par f1 f2) = uncurry_op (λ x1 x2 => sprod (denote Func Func_denote f1 x1, denote Func Func_denote f2 x2)) := rfl

@[simp]
lemma denote_delay : denote Func Func_denote (ckt.delay (a := a)) = delay := rfl

@[simp]
lemma denote_derivative : denote Func Func_denote (ckt.derivative (a := a)) = D := rfl

@[simp]
lemma denote_incremental (f : ckt Func a b) : denote Func Func_denote (ckt.incremental f) = (denote Func Func_denote f)^Δ := rfl

@[simp]
lemma denote_integral : denote Func Func_denote (ckt.integral (a := a)) = I := rfl

@[simp]
lemma denote_lifting (f : Func a b) : denote Func Func_denote (ckt.lifting f) = ↑↑(Func_denote f) := rfl

@[simp]
lemma denote_feedback (F : ckt Func (a × b) b) :
    denote Func Func_denote (ckt.feedback F) = λ s => fix (λ α => denote Func Func_denote F (sprod (s, delay α))) := rfl

def ckt_causal (f : ckt Func a b) : causal (denote Func Func_denote f) := by
  induction f with
  | delay => simpa using delay_causal
  | derivative => simpa
  | integral => simpa
  | incremental f ih =>
      simpa using @causal_incremental _ _ _ _ (denote Func Func_denote f) ih
  | lifting f => simpa
  | seq f1 f2 ih1 ih2 =>
      simpa [denote_seq] using @causal_comp_causal _ _ _ _ _ _ (denote Func Func_denote f1) ih1
        (denote Func Func_denote f2) ih2
  | par f1 f2 ih1 ih2 =>
      simp [denote_par, causal2, sprod_apply]
      intro s1 s1' s2 s2' n h1 h2
      constructor
      · simpa using ih1 s1 s1' n h1
      · simpa using ih2 s2 s2' n h2
  | feedback F ih =>
      apply feedback_ckt_causal delay delay_strict (λ s α => denote Func Func_denote F (sprod (s, α)))
      simp [causal2]
      intro s1 s1' s2 s2' n h1 h2
      apply ih
      intro i hi
      simp [sprod_apply, h1 i hi, h2 i hi]

def is_strict {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : ckt Func a b) :
    {isStrict : Bool // isStrict → strict (denote Func Func_denote f)} :=
  match f with
  | ckt.delay => ⟨true, λ _ => by simpa using delay_strict⟩
  | ckt.derivative => ⟨false, λ h => nomatch h⟩
  | ckt.integral => ⟨false, λ h => nomatch h⟩
  | ckt.incremental f' =>
      match is_strict f' with
      | ⟨true, h⟩ => ⟨true, λ _ => by
          have hs : strict (denote Func Func_denote f') := h rfl
          have hgoal : strict (fun s => D (denote Func Func_denote f' (I s))) :=
            causal_strict_strict (fun s => denote Func Func_denote f' (I s))
              (strict_causal_strict I integral_causal (denote Func Func_denote f') hs)
              D derivative_causal
          intro s1 s2 n hpre
          have hh := hgoal s1 s2 n hpre
          simpa [incremental_unfold] using hh⟩
      | ⟨false, h⟩ => ⟨false, λ heq => nomatch heq⟩
  | ckt.lifting f' => ⟨false, λ h => nomatch h⟩
  | ckt.seq f1 f2 =>
      match is_strict f1, is_strict f2 with
      | ⟨true, h1⟩, ⟨true, h2⟩ => ⟨true, λ _ => by
          have hs1 : strict (denote Func Func_denote f1) := h1 rfl
          have hs2 : strict (denote Func Func_denote f2) := h2 rfl
          simpa [denote_seq] using
            strict_causal_strict (denote Func Func_denote f1)
              (strict_causal_to_causal _ hs1)
              (denote Func Func_denote f2) hs2⟩
      | ⟨true, h1⟩, ⟨false, _⟩ => ⟨true, λ _ => by
          have hs1 : strict (denote Func Func_denote f1) := h1 rfl
          simpa [denote_seq] using
            causal_strict_strict (denote Func Func_denote f1) hs1
              (denote Func Func_denote f2) (ckt_causal Func Func_denote f2)⟩
      | ⟨false, _⟩, ⟨true, h2⟩ => ⟨true, λ _ => by
          have hs2 : strict (denote Func Func_denote f2) := h2 rfl
          simpa [denote_seq] using
            strict_causal_strict (denote Func Func_denote f1) (ckt_causal Func Func_denote f1)
              (denote Func Func_denote f2) hs2⟩
      | ⟨false, _⟩, ⟨false, _⟩ => ⟨false, λ heq => nomatch heq⟩
  | ckt.par f1 f2 =>
      match is_strict f1, is_strict f2 with
      | ⟨true, h1⟩, ⟨true, h2⟩ => ⟨true, λ _ => by
          have hs1 : strict (denote Func Func_denote f1) := h1 rfl
          have hs2 : strict (denote Func Func_denote f2) := h2 rfl
          simpa [denote_par, uncurry_op, sprod_apply] using (by
            intro s1 s2 n hpre
            have h1_val : denote Func Func_denote f1 ((↑↑Prod.fst) s1) n =
                          denote Func Func_denote f1 ((↑↑Prod.fst) s2) n :=
              hs1 ((↑↑Prod.fst) s1) ((↑↑Prod.fst) s2) n
                (λ i hi => congrArg (·.1) (hpre i hi))
            have h2_val : denote Func Func_denote f2 ((↑↑Prod.snd) s1) n =
                          denote Func Func_denote f2 ((↑↑Prod.snd) s2) n :=
              hs2 ((↑↑Prod.snd) s1) ((↑↑Prod.snd) s2) n
                (λ i hi => congrArg (·.2) (hpre i hi))
            exact Prod.ext h1_val h2_val)⟩
      | ⟨_, _⟩, ⟨false, _⟩ => ⟨false, λ heq => nomatch heq⟩
      | ⟨false, _⟩, ⟨_, _⟩ => ⟨false, λ heq => nomatch heq⟩
  | ckt.feedback F => ⟨false, λ h => nomatch h⟩

theorem seq_assoc (f1 : ckt Func a b) (f2 : ckt Func b c) (f3 : ckt Func c d) :
    equiv Func Func_denote (ckt.seq (ckt.seq f1 f2) f3) (ckt.seq f1 (ckt.seq f2 f3)) := by
  unfold equiv; simp