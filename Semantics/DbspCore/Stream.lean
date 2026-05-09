import Mathlib.Tactic

/-
comment from the original Lean3 source:

/-!
# Streams

Definition of streams and some basic properties. We don't use mathlib streams because we
hardly need any definitions from it.

A stream over a type `a` is a `ℕ → a`.

Defines `agree_upto n s s'`, usually written with the notation `s ==n== s'` in the paper,
which says that s and s' agree on all indices in 0..n (inclusive).
-/

-/

/-- A stream is an infinite sequence of elements from `a`. -/
-- comment from the original Lean3 source:
-- /-- The indices usually use the metavariable `t`, meant to represent (a discrete notion
-- of) time. -/
def stream (a : Type u) : Type u := Nat → a

variable {a : Type u}

/-- `s₁` and `s₂` are equal up to (and including) time `n`. -/
def agree_upto (n : Nat) (s₁ s₂ : stream a) := ∀ t ≤ n, s₁ t = s₂ t

@[ext]
theorem stream_ext {s1 s2 : stream a} (h : ∀ n, s1 n = s2 n) : s1 = s2 := by
  funext; apply h

instance [Zero a] : Zero (stream a) where
  zero _ := 0

@[simp]
lemma zero_apply [Zero a] (n : Nat) : (0 : stream a) n = 0 := rfl

lemma agree_refl (n : Nat) (s : stream a) : agree_upto n s s := by
  intro i _; rfl

lemma agree_symm (n : Nat) {s1 s2 : stream a} (h : agree_upto n s1 s2) : agree_upto n s2 s1 := by
  intro i hle; rw [h i hle]

lemma agree_trans {n : Nat} {s1 s2 s3 : stream a}
    (h12 : agree_upto n s1 s2) (h23 : agree_upto n s2 s3) : agree_upto n s1 s3 := by
  intro i hle; rw [h12 i hle, h23 i hle]

theorem agree_everywhere_eq (s s' : stream a) : s = s' ↔ (∀ n, agree_upto n s s') := by
  constructor
  · intro h n; rw [h]; exact agree_refl n s'
  · intro h; funext n; exact (h n n) (by omega)

lemma agree_upto_weaken {s s' : stream a} (n n' : Nat)
    (heq : agree_upto n s s') (hle' : n' ≤ n) : agree_upto n' s s' := by
  intro i hle_i; apply heq; omega

lemma agree_upto_weaken1 {s s' : stream a} (n : Nat)
    (heq : agree_upto n.succ s s') : agree_upto n s s' :=
  agree_upto_weaken n.succ n heq (by omega)

lemma agree_upto_0 (s s' : stream a) : agree_upto 0 s s' ↔ s 0 = s' 0 := by
  unfold agree_upto
  constructor
  · intro h; apply h 0; omega
  · intro h0 t hle
    have h : t = 0 := by omega
    subst h; assumption

lemma agree_upto_extend (n : Nat) (s s' : stream a)
    (heq : agree_upto n s s') (hnext : s n.succ = s' n.succ) : agree_upto n.succ s s' := by
  intro i hle
  have h : i ≤ n ∨ i = n.succ := by omega
  cases h with
  | inl hle' => apply heq; assumption
  | inr hi => subst hi; assumption

namespace cutting

variable [Zero a]

-- comment from the original Lean3 source:
-- We don't use this theory because everything is based on [agree_upto], but
-- formalize a little bit from the paper.

/-- Construct a stream that matches `s` up to time `t` and is 0 afterward. -/
def cut (s : stream a) (t : Nat) : stream a := λ i => if i < t then s i else 0

lemma cut_at_0 (s : stream a) : cut s 0 = 0 := by
  ext n; unfold cut; split_ifs with h
  · exfalso; omega
  · rfl

lemma cut_0 : cut (0 : stream a) = 0 := by
  ext n; unfold cut; split_ifs <;> simp

theorem cut_cut (s : stream a) (t1 t2 : Nat) : cut (cut s t1) t2 = cut s (min t1 t2) := by
  funext i; simp [cut]
  split_ifs <;> try simp
  · omega
  · exfalso; linarith
  · exfalso; linarith

theorem cut_comm (s : stream a) (t1 t2 : Nat) :
    cut (cut s t1) t2 = cut (cut s t2) t1 := by
  rw [cut_cut, cut_cut, Nat.min_comm]

theorem cut_idem (s : stream a) (t : Nat) : cut (cut s t) t = cut s t := by
  rw [cut_cut]; simp

/-- Relate `agree_upto` to equality on `cut`. -/
theorem agree_upto_cut (s1 s2 : stream a) (n : Nat) :
    agree_upto n s1 s2 ↔ cut s1 n.succ = cut s2 n.succ := by
  constructor
  · intro heq
    funext t; simp [cut]
    split_ifs <;> try rfl
    apply heq; omega
  · intro heq t hle
    have h := congrArg (· t) heq
    simp [cut] at h
    split_ifs at h
    · assumption
    · exfalso; rename_i h_1; apply h_1; omega

lemma cut_agree_succ (s1 s2 : stream a) (t : Nat)
    (hcut : cut s1 t = cut s2 t) (heq : s1 t = s2 t) : cut s1 t.succ = cut s2 t.succ := by
  cases t with
  | zero =>
      ext n; unfold cut; split_ifs <;> try rfl
      have hn0 : n = 0 := by omega
      subst hn0; exact heq
  | succ t =>
      have h_ag_t : agree_upto t s1 s2 := ((agree_upto_cut s1 s2 t).mpr hcut)
      have h_ag : agree_upto t.succ s1 s2 := agree_upto_extend t s1 s2 h_ag_t heq
      exact ((agree_upto_cut s1 s2 t.succ).mp h_ag)

theorem agree_with_cut (s : stream a) (n : Nat) : agree_upto n s (cut s n.succ) := by
  rw [agree_upto_cut, cut_idem]

end cutting
