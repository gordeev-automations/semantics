import Semantics.DbspCore.Stream

/-
comment from the original Lean3 source:

/-!
# DBSP operators

We define the DBSP core constructs (lifting, delay, and fixpoints) and the associated
properties of causality, time invariance, and strict causality. This file defines properties
over `stream a` that only depend on the existence of an arbitrary "zero" element `0 : a`.
This zero need not have particular properties.

NOTE: paper implicitly assumes groups throughout, here we are able to weaken that assumption.
-/

-/

universe u v

-- comment from the original Lean3 source:
-- /-- An operator is a function between streams. -/
@[reducible]
def Operator (a b : Type u) : Type u := stream a → stream b

-- comment from the original Lean3 source:
-- /-- An operator2 is a function on two streams. This is isomorphic to
-- `operator (a × b) c`, but in Lean this is easier to use; there may be a better way
-- to use the uncurried version to avoid defining this specially. -/
@[reducible]
def Operator2 (a b c : Type u) : Type u := stream a → stream b → stream c

-- comment from the original Lean3 source:
-- /-- ↑↑f turns an ordinary function into an operator by pointwise lifting.
-- The paper uses ↑f for this notion, but that means a different notion (also called lift)
-- in mathlib. -/
def lifting {a b : Type} (f : a → b) : Operator a b := λ s n => f (s n)

-- comment from the original Lean3 source:
-- lifting binds very tightly (similar to ⁻¹), so that ↑↑f x is (↑↑f) x
prefix:max "↑↑" => lifting

@[simp]
lemma lifting_eq {a b : Type} (f : a → b) (s : stream a) (n : Nat) : (↑↑f) s n = f (s n) := rfl

-- comment from the original Lean3 source:
-- /-- Lift a curried function. See [lifting]. -/
def lifting2 {a b c : Type} (f : a → b → c) : Operator2 a b c := λ s1 s2 n => f (s1 n) (s2 n)

prefix:max "↑²" => lifting2

@[simp]
lemma lifting2_apply {a b c : Type} (f : a → b → c) (s1 : stream a) (s2 : stream b) (n : Nat) :
    (↑²f) s1 s2 n = f (s1 n) (s2 n) := rfl

@[simp]
lemma lifting_id {a : Type} : lifting (λ (x:a) => x) = id := rfl

variable {a : Type} [Zero a]
variable {b : Type} [Zero b]
variable {c : Type} [Zero c]

-- comment from the original Lean3 source:
-- note that we will overload 0 for
-- - 0 : ℕ
-- - 0 : a (the group element)
-- - 0 : stream a (which is just [λ _, (0:a)])

-- comment from the original Lean3 source:
-- /-- Product of two streams as a single stream. This is part of how multi-argument versions
-- are formalized, which is more explicit than in the paper. -/
def sprod {a b : Type} (s : stream a × stream b) : stream (a × b) := λ n => (s.1 n, s.2 n)

instance : CoeTC (stream a × stream b) (stream (a × b)) := ⟨λ s n => (s.1 n, s.2 n)⟩

@[simp] lemma sprod_apply (s : stream a × stream b) (n : Nat) : (sprod s) n = (s.1 n, s.2 n) := rfl
@[simp] lemma sprod_coe_unfold (s : stream a × stream b) (n : Nat) : ((s : stream (a × b)) n) = (s.1 n, s.2 n) := rfl

-- comment from the original Lean3 source:
-- /-- Convert a curried [operator2] into an ordinary [operator] over a tuple. -/
def uncurry_op (T : Operator2 a b c) : Operator (a × b) c := λ s => T (↑↑Prod.fst s) (↑↑Prod.snd s)

lemma uncurry_op_intro (T : Operator2 a b c) (s1 : stream a) (s2 : stream b) : T s1 s2 = uncurry_op T (s1, s2) := by
  funext t; rfl

theorem lifting_distributivity {a b c : Type} (f : a → b) (g : b → c) : lifting (g ∘ f) = lifting g ∘ lifting f := rfl

theorem lifting_comp {a b c : Type} (f : a → b) (g : b → c) (s : stream a) :
    (↑↑ (λ x => g (f x))) s = (↑↑ g) ((↑↑ f) s) := rfl

theorem lifting2_comp {a b c d e : Type} (f : a → c) (g : b → d) (T : c → d → e) (s1 : stream a) (s2 : stream b) :
    (↑² (λ x y => T (f x) (g y))) s1 s2 = (↑²T) ((↑↑f) s1) ((↑↑g) s2) := rfl

theorem lifting2_comp' {a b c d e : Type} (f : a → c) (g : b → d) (T : c → d → e) :
    (↑² (λ x y => T (f x) (g y))) = λ s1 s2 => (↑²T) ((↑↑f) s1) ((↑↑g) s2) := rfl

-- comment from the original Lean3 source:
-- /-- The delay operator `delay` (written z⁻¹ in the paper) is a fundamental DBSP operator
-- that shifts a stream over by one time step. For `t=0` it inserts a zero element, which is
-- the main reason a `0 : a` (expressed with `Zero a` here) is required. -/
def delay : Operator a a := λ s t => if t = 0 then 0 else s (t - 1)

@[simp] lemma delay_t_0 (s : stream a) : delay s 0 = 0 := rfl

@[simp] lemma delay_0 : delay (0 : stream a) = 0 := by
  funext t; unfold delay; simp

@[simp] lemma delay_succ (s : stream a) (n : Nat) : delay s n.succ = s n := rfl

lemma delay_sub_1 (s : stream a) (n : Nat) (h : 0 < n) : delay s n = s (n - 1) := by
  unfold delay; rw [if_neg (by omega)]

lemma delay_eq_at (s1 s2 : stream a) (t : Nat) (heq : 0 < t → s1 (t - 1) = s2 (t - 1)) :
    delay s1 t = delay s2 t := by
  unfold delay; split_ifs with h
  · rfl
  · apply heq; omega

-- comment from the original Lean3 source:
-- /-- Time invariance intuitively expresses that an operator does not depend on the exact
-- time, only the sequence. It is expressed by saying that `S ∘ delay = delay ∘ S`, that is,
-- that the operator commutes with delay (see [time_invariant_comp] for a proof that this
-- definition equals that one). Essentially all operators considered in DBSP are time invariant
-- (although this may not be strictly necessary). -/
def time_invariant (S : Operator a b) := ∀ s, S (delay s) = delay (S s)

-- comment from the original Lean3 source:
-- /-- Show [time_invariant] is equivalent to the definition in the paper.
-- The definition of [time_invariant] is easier to use in Lean since it can be used
-- directly as a rewrite, whereas composed functions don't appear syntactically in proofs. -/
lemma time_invariant_comp (S : Operator a b) : time_invariant S ↔ S ∘ delay = delay ∘ S := by
  constructor
  · intro h; funext s; simp; rw [h]
  · intro h s; exact congrArg (· s) h

-- comment from the original Lean3 source:
-- /-- Characterizes time invariance for lifted operators: they must satisfy the
-- "zero preservation property", namely `f 0 = 0`. This arises because the delay
-- inserts a 0 at `delay (S ↑↑f) 0`, and the function must do the same in
-- `S (delay (↑↑ f)) 0`. -/
theorem lifting_time_invariance (f : a → b) : time_invariant (lifting f) ↔ f 0 = 0 := by
  unfold time_invariant
  constructor
  · intro h
    have heq := congrArg (· 0) (h 0)
    simp [delay, lifting] at heq; exact heq
  · intro h0 s; funext t
    simp [delay, lifting]; split_ifs with h
    · simp [h0]
    · rfl

lemma lifting_time_invariant (f : a → b) (h : f 0 = 0) : time_invariant (↑↑ f) :=
  (lifting_time_invariance f).mpr h

lemma time_invariant_0_0 (S : Operator a b) (h : time_invariant S) : S 0 0 = 0 := by
  have h0 := congrArg (· 0) (h 0); simp at h0; exact h0

lemma time_invariant_t {S : Operator a b} (h : time_invariant S) (s : stream a) (t : Nat) :
    S (delay s) t = delay (S s) t := congrArg (· t) (h s)

lemma time_invariant_zpp (S : Operator a b) (h : time_invariant S) : S 0 = 0 := by
  funext t
  induction t with
  | zero => apply time_invariant_0_0 S h
  | succ t ih =>
      rw [← delay_0 (a := a)]
      rw [time_invariant_t h 0 t.succ]
      simpa [zero_apply] using ih

lemma lift_time_invariant (f : a → b) (hzpp : f 0 = 0) : time_invariant (↑↑f) := by
  intro s; funext t; simp; unfold delay; split_ifs with h
  · apply hzpp
  · rfl

lemma delay_time_invariant : time_invariant (@delay a _) := by
  intro s; rfl

theorem lifting2_time_invariant (f : a → b → c) : time_invariant (uncurry_op (↑² f)) ↔ f 0 0 = 0 := by
  constructor
  · intro h; exact congrArg (· 0) (h 0)
  · intro h0 s; funext t; simp [delay, lifting2, uncurry_op]; split_ifs with h
    · simp [h0]
    · rfl

-- comment from the original Lean3 source:
-- /-- A causal operator intuitively depends at time `t` only on previous inputs.
-- Note that an operator can use its input at time `t` itself; imagine all operators
-- operate synchronously, and we compute all of them before emitting the output.
-- The formal definition says that if two streams agree up to time t, then S must
-- return the same result at time t for both. -/
def causal (S : Operator a b) := ∀ (s s' : stream a), ∀ t, agree_upto t s s' → S s t = S s' t

@[simp]
theorem lifting_causal (f : a → b) : causal (lifting f) := by
  intro s s' t hpre; simp [lifting]; rw [hpre t (by omega)]

theorem delay_causal : causal (@delay a _) := by
  intro s s' t hpre; unfold delay; split_ifs with h
  · rfl
  · rw [hpre (t - 1) (by omega)]

theorem causal_comp_causal (S1 : Operator a b) (h1 : causal S1) (S2 : Operator b c) (h2 : causal S2) :
    causal (λ s => S2 (S1 s)) := by
  intro s1 s2 n heq; simp; apply h2; intro i hle; apply h1; intro j hle_j; apply heq; omega

lemma causal_respects_agree_upto (S : Operator a b) (h : causal S) (s1 s2 : stream a) (n : Nat)
    (heq : agree_upto n s1 s2) : agree_upto n (S s1) (S s2) := by
  intro m hle; apply h; intro i hle'; apply heq; omega

lemma causal_to_agree (S : Operator a b) : causal S ↔ (∀ s1 s2 n, agree_upto n s1 s2 → agree_upto n (S s1) (S s2)) := by
  constructor
  · intro h s1 s2 n heq; apply causal_respects_agree_upto S h; assumption
  · intro h s1 s2 t hagree; apply (h s1 s2 t hagree) t; omega

-- comment from the original Lean3 source:
-- More convenient definition of causal for two-argument operators. `causal
-- (uncurry_op T)` is a convenient way to re-use the definition of causal, but
-- this is easier to use for the curried operator directly.
lemma causal2 (T : Operator2 a b c) : causal (uncurry_op T) ↔
    (∀ s1 s1' s2 s2' n, agree_upto n s1 s1' → agree_upto n s2 s2' → T s1 s2 n = T s1' s2' n) := by
  constructor
  · intro hc s1 s1' s2 s2' n h1 h2
    have h := hc (sprod (s1, s2)) (sprod (s1', s2')) n
    simp [uncurry_op] at h ⊢
    apply h
    intro i hle; simp [h1 i (by omega), h2 i (by omega)]
  · intro h s s' n heq
    simp [uncurry_op]
    apply h (↑↑Prod.fst s) (↑↑Prod.fst s') (↑↑Prod.snd s) (↑↑Prod.snd s') n
    · intro i hle; simpa using congrArg (·.1) (heq i hle)
    · intro i hle; simpa using congrArg (·.2) (heq i hle)

lemma causal2_agree (T : Operator2 a b c) (hc : causal (uncurry_op T)) : ∀ s1 s1' s2 s2' n,
    agree_upto n s1 s1' → agree_upto n s2 s2' → agree_upto n (T s1 s2) (T s1' s2') := by
  rw [causal2] at hc
  intro s1 s1' s2 s2' n heq1 heq2 m hle
  apply hc s1 s1' s2 s2' m
  · apply agree_upto_weaken n m heq1; omega
  · apply agree_upto_weaken n m heq2; omega

lemma causal_uncurry_op_fixed (T : Operator2 a b b) (hc : causal (uncurry_op T)) (s : stream a) :
    causal (T s) := by
  intro s' s'' n heq
  rw [causal2] at hc
  apply hc s s s' s'' n
  · exact agree_refl n s
  · exact heq

theorem uncurry_op_lifting {d : Type} [AddCommGroup d] (f : c → d) (t : stream a → stream b → stream c) :
    uncurry_op (λ x y => (↑↑f) (t x y)) = (↑↑f) ∘ uncurry_op t := by
  funext xy t'; simp [uncurry_op]

lemma lifting_lifting2_comp {d : Type} [Zero d] (f : c → d) (g : a → b → c) (s1 : stream a) (s2 : stream b) :
    (↑↑f) ((↑²g) s1 s2) = (↑² (λ x y => f (g x y))) s1 s2 := by
  funext t; simp

lemma uncurry_op_lifting2 (f : a → b → c) : uncurry_op (↑²f) = lifting (λ (xy : a × b) => f xy.1 xy.2) := rfl

-- comment from the original Lean3 source:
-- /-- Strictly causal. Similar to [causal], a strictly causal (or simply _strict_)
-- operator depends only on past inputs; unlike causal, a strict operator at time `n`
-- can depend only on `t < n` and not `n` itself. -/
def strict (S : Operator a b) := ∀ (s s' : stream a), ∀ t, (∀ i < t, s i = s' i) → S s t = S s' t

-- comment from the original Lean3 source:
-- /-- Strictly causal operators have a unique output at time 0 (because they aren't
-- allowed to depend on the input at time 0), but it need not actually be 0.
-- That requirement can come from [time_invariant]. -/
theorem strict_unique_zero (S : Operator a b) (h : strict S) (s s' : stream a) : S s 0 = S s' 0 := by
  apply h; intro i hcontra; exfalso; omega

theorem strict_causal_to_causal (S : Operator a b) (h : strict S) : causal S := by
  intro s s' t hpre; apply h; intro i hlt; apply hpre; omega

theorem delay_strict : strict (@delay a _) := by
  intro s s' t hpre; unfold delay; split_ifs with h
  · rfl
  · apply hpre; omega

theorem causal_strict_strict (F : Operator a b) (hF : strict F) (T : Operator b c) (hT : causal T) :
    strict (λ α => T (F α)) := by
  intro s1 s2 n hagree; simp; apply hT; intro i hle; apply hF; intro j hjle; apply hagree; omega

theorem strict_causal_strict (F : Operator a b) (hF : causal F) (T : Operator b c) (hT : strict T) :
    strict (λ α => T (F α)) := by
  intro s1 s2 n hagree; simp; apply hT; intro i hle; apply hF; intro j hjle; apply hagree; omega

lemma strict_zpp_zero (S : Operator a b) (hstrict : strict S) (hzpp : S 0 0 = 0) (s : stream a) : S s 0 = 0 := by
  calc S s 0 = S 0 0 := strict_unique_zero S hstrict s 0
    _ = 0 := hzpp

lemma strict_agree_at_next (S : Operator a b) (hstrict : strict S) (s s' : stream a) (n : Nat)
    (hagree : agree_upto n s s') : S s n.succ = S s' n.succ := by
  apply hstrict; intro i hlt; apply hagree; omega

lemma agree_upto_strict_extend (S : Operator a b) (hstrict : strict S) (s s' : stream a) (n : Nat)
    (hagree : agree_upto n s s') : agree_upto n.succ (S s) (S s') := by
  intro t hle; apply hstrict; intro i hlt; apply hagree; omega

lemma delay_succ_upto (s1 s2 : stream a) (n : Nat) (heq : agree_upto n s1 s2) :
    agree_upto n.succ (delay s1) (delay s2) := by
  intro t hle; unfold delay
  have h' : t = 0 ∨ 1 ≤ t := by omega
  cases h' with
  | inl ht => subst ht; rfl
  | inr ht => rw [if_neg (by omega), if_neg (by omega)]; apply heq; omega

-- comment from the original Lean3 source:
-- To construct the fixpoint of F, we first define nth F n, which is
-- F (F ... (F 0)) with (n+1) copies of F. The fixpoint [fix] turns out to be
-- `nth F n n` — the nth iterate is correct up to time n.
--
-- We apply F at the bottom so that fix F 0 is given by F rather than being
-- forced to be (0 : a). This seems to generalize the paper, which doesn't
-- consider such operators! (The assumption that everything is time invariant
-- forces operators to have F 0 0 = 0, as proven in [time_invariant_0_0].)
private def nth (F : Operator a a) : Nat → stream a
  | 0 => F 0
  | n+1 => F (nth F n)

@[simp] lemma nth_0 (F : Operator a a) : nth F 0 = F 0 := rfl
@[simp] lemma nth_succ (F : Operator a a) (n : Nat) : nth F n.succ = F (nth F n) := rfl

-- comment from the original Lean3 source:
-- /-- `fix (α, F α)` for a [strict] operator `F` is a fundamental operator that
-- implements a form of recursion. It is a fixpoint in that `fix F` is a solution to
-- `α = F(α)`. When `F` is [strict], this recursion is well-defined:
-- `fix F = F (fix F)` (see [fix_eq]), and the solution is unique (see [fix_unique]).
--
-- Note that in this formalization, `fix F` always produces _some_ stream; however,
-- if F is not strict, then it need not satisfy `fix F = F (fix F)`. -/
def fix (F : Operator a a) : stream a := λ t => nth F t t

@[simp] lemma fix_0 (F : Operator a a) : fix F 0 = F 0 0 := rfl

private lemma and_wlog2 {p1 p2 : Prop} (h2 : p2) (h21 : p2 → p1) : p1 ∧ p2 := ⟨h21 h2, h2⟩

private lemma nth_fix_agree_aux (F : Operator a a) (hstrict : strict F) (n : Nat) :
    agree_upto n (nth F n) (fix F) ∧ agree_upto n (fix F) (F (fix F)) := by
  induction n with
  | zero =>
      rw [agree_upto_0, agree_upto_0]
      constructor
      · rfl
      · unfold fix; simp [nth]; apply strict_unique_zero F hstrict
  | succ n ih =>
      rcases ih with ⟨h_fix, h_unfold⟩
      have h : agree_upto n.succ (F (nth F n)) (F (fix F)) :=
        agree_upto_strict_extend F hstrict (nth F n) (fix F) n h_fix
      apply and_wlog2
      · apply agree_upto_extend n (fix F) (F (fix F))
        · exact h_unfold
        · simp [fix, nth]
          apply strict_agree_at_next F hstrict (nth F n) (fix F) n h_fix
      · intro h2 i hi
        rw [nth_succ]
        rw [h i hi, h2 i hi]

theorem fix_eq (F : Operator a a) (hstrict : strict F) : fix F = F (fix F) := by
  funext t
  have h := nth_fix_agree_aux F hstrict t
  rcases h with ⟨_, h_unfold⟩
  apply h_unfold t; omega

-- comment from the original Lean3 source:
-- We show two solutions α to α = F(α) are equal, from which obviously
-- they are all equal to fix F, which is one such solution from [fix_eq].
--
-- Users will typically want the special case of [fix_unique], which is written
-- in terms of our particular solution [fix].
theorem fixpoints_unique (F : Operator a a) (hstrict : strict F) (α β : stream a)
    (hα : α = F α) (hβ : β = F β) : α = β := by
  rw [agree_everywhere_eq]; intro n
  induction n with
  | zero => rw [hα, hβ, agree_upto_0]; apply strict_unique_zero F hstrict
  | succ n ih => rw [hα, hβ]; apply agree_upto_strict_extend F hstrict; exact ih

theorem fix_unique (F : Operator a a) (hstrict : strict F) (α : stream a) (h_fix : α = F α) :
    α = fix F :=
  fixpoints_unique F hstrict α (fix F) h_fix (fix_eq F hstrict)

section fix2

def fix2 (F : Operator (stream a) (stream a)) : stream (stream a) := λ n t => nth F t n t

def causal_nested (Q : Operator (stream a) (stream b)) :=
  ∀ (s s' : stream (stream a)), ∀ n t, (∀ n' ≤ n, ∀ t' ≤ t, s n' t' = s' n' t') → Q s n t = Q s' n t

def strict2 (Q : Operator (stream a) (stream b)) :=
  ∀ (s s' : stream (stream a)), ∀ n t, (∀ n' ≤ n, ∀ t' < t, s n' t' = s' n' t') → Q s n t = Q s' n t

theorem strict2_is_causal_nested (Q : Operator (stream a) (stream b)) (h : strict2 Q) : causal_nested Q := by
  intro s s' n t heq; apply h; intro n' hn' t' ht'; exact heq n' hn' t' (by omega)

lemma strict2_agree_0 (F : Operator (stream a) (stream b)) (h : strict2 F) (s s' : stream (stream a)) (n : Nat) :
    F s n 0 = F s' n 0 := by
  apply h; intro n' hn' t' ht'; exfalso; omega

lemma strict2_eq_0 (F : Operator (stream a) (stream b)) (h : strict2 F) (s : stream (stream a)) (n : Nat) :
    F s n 0 = F 0 n 0 := strict2_agree_0 F h s 0 n

def agree_upto2 (t : Nat) (s1 s2 : stream (stream a)) := ∀ n, ∀ t' ≤ t, s1 n t' = s2 n t'

lemma agree_upto2_symm (t : Nat) (s1 s2 : stream (stream a)) (h : agree_upto2 t s1 s2) :
    agree_upto2 t s2 s1 := by
  intro n t' ht'; rw [h n t' ht']

lemma agree_upto2_trans (t : Nat) (s1 s2 s3 : stream (stream a))
    (h12 : agree_upto2 t s1 s2) (h23 : agree_upto2 t s2 s3) : agree_upto2 t s1 s3 := by
  intro n t' ht'; rw [h12 n t' ht', h23 n t' ht']

lemma agree_upto2_0 (s1 s2 : stream (stream a)) : agree_upto2 0 s1 s2 ↔ (∀ n, s1 n 0 = s2 n 0) := by
  unfold agree_upto2; constructor
  · intro h n; apply h n 0; omega
  · intro h n t' hle
    have ht'0 : t' = 0 := by omega
    simpa [ht'0] using h n

lemma agree_upto2_extend (t : Nat) (s s' : stream (stream a))
    (h : agree_upto2 t s s') (hnext : ∀ n, s n t.succ = s' n t.succ) : agree_upto2 t.succ s s' := by
  intro n t' ht'
  have : t' ≤ t ∨ t' = t.succ := by omega
  cases this with
  | inl hle => apply h n t' hle
  | inr heq => subst heq; apply hnext

lemma agree_upto2_strict_extend (S : Operator (stream a) (stream b)) (hstrict : strict2 S)
    (s s' : stream (stream a)) (t : Nat) (h : agree_upto2 t s s') : agree_upto2 t.succ (S s) (S s') := by
  intro n t' ht'; apply hstrict; intro n' hn' t'' ht''
  have h1 : t'' ≤ t := by omega
  apply h n' t'' h1

lemma strict_agree2_at_next (S : Operator (stream a) (stream b)) (hstrict : strict2 S)
    (s s' : stream (stream a)) (t : Nat) (h : agree_upto2 t s s') (n : Nat) :
    S s n t.succ = S s' n t.succ := by
  apply hstrict; intro n' hn' t' ht'; apply h n' t'; omega

private lemma nth_fix2_agree_aux (F : Operator (stream a) (stream a)) (hstrict : strict2 F) (t : Nat) :
    agree_upto2 t (nth F t) (fix2 F) ∧ agree_upto2 t (fix2 F) (F (fix2 F)) := by
  induction t with
  | zero =>
      rw [agree_upto2_0, agree_upto2_0]
      constructor
      · intro n; unfold fix2; rfl
      · intro n; simpa [fix2, nth_0] using strict2_agree_0 F hstrict 0 (fix2 F) n
  | succ t ih =>
      rcases ih with ⟨h_fix, h_unfold⟩
      have h : agree_upto2 t.succ (F (nth F t)) (F (fix2 F)) :=
        agree_upto2_strict_extend F hstrict (nth F t) (fix2 F) t h_fix
      apply and_wlog2
      · apply agree_upto2_extend t (fix2 F) (F (fix2 F))
        · exact h_unfold
        · intro n; simp [fix2, nth]
          apply strict_agree2_at_next F hstrict (nth F t) (fix2 F) t h_fix
      · intro h2 n t' ht'
        rw [nth_succ]
        rw [h n t' ht', h2 n t' ht']

theorem fix2_eq (F : Operator (stream a) (stream a)) (hstrict : strict2 F) : fix2 F = F (fix2 F) := by
  funext n t
  have h := nth_fix2_agree_aux F hstrict t
  rcases h with ⟨_, h_unfold⟩
  apply h_unfold n t; omega

theorem agree2_everywhere_eq (s1 s2 : stream (stream a)) (h : ∀ t, agree_upto2 t s1 s2) : s1 = s2 := by
  funext n t; apply (h t) n t; omega

theorem fixpoints2_unique (F : Operator (stream a) (stream a)) (hstrict : strict2 F)
    (α β : stream (stream a)) (hα : α = F α) (hβ : β = F β) : α = β := by
  apply agree2_everywhere_eq; intro n
  induction n with
  | zero =>
      rw [hα, hβ]; intro n' t' hle
      have ht'0 : t' = 0 := by omega
      simpa [ht'0] using strict2_agree_0 F hstrict α β n'
  | succ n ih =>
      rw [hα, hβ]
      apply agree_upto2_strict_extend F hstrict
      exact ih

theorem fix2_unique (F : Operator (stream a) (stream a)) (hstrict : strict2 F)
    (α : stream (stream a)) (h_fix : α = F α) : α = fix2 F :=
  fixpoints2_unique F hstrict α (fix2 F) h_fix (fix2_eq F hstrict)

end fix2

theorem lifting_delay_strict2 : strict2 ((↑↑ (@delay a _)) : Operator (stream a) (stream a)) := by
  intro s s' n t heq; simp; unfold delay; split_ifs with h
  · rfl
  · exact heq n (Nat.le_refl n) (t - 1) (by
      have : 0 < t := by omega
      exact Nat.sub_lt this (by omega))

@[simp]
theorem causal_nested_const (c : stream (stream b)) : causal_nested (λ (_ : stream (stream a)) => c) := by
  intro s s' n t _; rfl

theorem causal_nested_id : causal_nested (λ (x : stream (stream a)) => x) := by
  intro s s' n t heq; exact heq n (Nat.le_refl n) t (Nat.le_refl t)

theorem causal_nested_comp (Q1 : Operator (stream b) (stream c)) (Q2 : Operator (stream a) (stream b))
    (h1 : causal_nested Q1) (h2 : causal_nested Q2) : causal_nested (λ s => Q1 (Q2 s)) := by
  intro s s' n t heq; apply h1; intro n' hn'; intro t' ht'; apply h2 s s' n' t'
  intro n'' hn'' t'' ht''; apply heq n'' (by omega) t'' (by omega)

@[simp]
theorem causal_nested_lifting (Q : Operator a b) (h : causal Q) :
    causal_nested ((↑↑Q) : Operator (stream a) (stream b)) := by
  intro s s' n t heq; simp; rw [h]; intro t' ht'; exact heq n (Nat.le_refl n) t' ht'

theorem feedback_ckt_body_strict (F : Operator b b) (hstrict : strict F) (T : Operator2 a b b)
    (hcausal : causal (uncurry_op T)) (s : stream a) : strict (λ α => T s (F α)) :=
  causal_strict_strict F hstrict (T s) (causal_uncurry_op_fixed T hcausal s)

lemma feedback_ckt_unfold (F : Operator b b) (hstrict : strict F) (T : Operator2 a b b)
    (hcausal : causal (uncurry_op T)) (s : stream a) :
    fix (λ α => T s (F α)) = T s (F (fix (λ α => T s (F α)))) :=
  fix_eq _ (feedback_ckt_body_strict F hstrict T hcausal s)

theorem feedback_ckt_causal (F : Operator b b) (hstrict : strict F) (T : Operator2 a b b)
    (hcausal : causal (uncurry_op T)) : causal (λ s => fix (λ α => T s (F α))) := by
  rw [causal_to_agree]
  have hT := hcausal; rw [causal2] at hT
  have h2 := causal2_agree T hcausal
  intro s1 s2 n heq
  induction n with
  | zero =>
      rw [feedback_ckt_unfold F hstrict T hcausal s1,
        feedback_ckt_unfold F hstrict T hcausal s2]
      rw [agree_upto_0] at heq
      rw [agree_upto_0]
      apply hT s1 s2 (F (fix (λ α => T s1 (F α)))) (F (fix (λ α => T s2 (F α)))) 0
      · exact (agree_upto_0 _ _).mpr heq
      · rw [agree_upto_0]; apply strict_unique_zero F hstrict
  | succ n ih =>
      rw [feedback_ckt_unfold F hstrict T hcausal s1,
        feedback_ckt_unfold F hstrict T hcausal s2]
      apply h2 s1 s2 (F (fix (λ α => T s1 (F α)))) (F (fix (λ α => T s2 (F α)))) n.succ
      · exact heq
      · apply agree_upto_strict_extend F hstrict
        apply ih
        exact agree_upto_weaken1 n heq
