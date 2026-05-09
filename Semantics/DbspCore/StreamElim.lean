import Semantics.DbspCore.Stream
import Semantics.DbspCore.Linear
import Semantics.DbspCore.Incremental

section zero

variable {a : Type} [Zero a]

/-- The Dirac delta stream: nonzero only at time 0. -/
def δ0 (x : a) : stream a := λ t => if t = 0 then x else 0

@[simp]
lemma δ0_apply (x : a) (n : Nat) : δ0 x n = if n = 0 then x else 0 := rfl

@[simp]
lemma δ0_0 : δ0 (0 : a) = 0 := by
  ext n; simp

def zero_after (s : stream a) (n : Nat) := ∀ t ≥ n, s t = 0

lemma zero_after_ge {s : stream a} {n1 n2 : Nat} (pf1 : zero_after s n1) (hge : n2 ≥ n1) : zero_after s n2 := by
  intro m hge2; apply pf1; omega

lemma δ0_zero_after (x : a) : zero_after (δ0 x) 1 := by
  intro t hge; unfold δ0; rw [if_neg (by omega)]

end zero

variable {a : Type} [AddCommGroup a]

def drop (k : Nat) (s : stream a) : stream a := λ n => s (k + n)

lemma sum_vals_split (s : stream a) (n k : Nat) :
    sum_vals s (n + k) = sum_vals s n + sum_vals (drop n s) k := by
  induction k generalizing n with
  | zero => simp [sum_vals]
  | succ k ih =>
      simp [sum_vals, drop]
      rw [ih]
      abel

lemma sum_vals_zero_ge (s : stream a) (n m : Nat) (hz : zero_after s n) (hge : m ≥ n) :
    sum_vals s n = sum_vals s m := by
  have h := sum_vals_split s n (m - n)
  have hdiff : m = n + (m - n) := by omega
  rw [hdiff, h]
  have hzero : ∀ t, (drop n s) t = 0 := by
    intro t; unfold drop; apply hz; omega
  rw [sum_vals_zero (drop n s) hzero (m - n), add_zero]

lemma sum_vals_eq_helper (s : stream a) (n1 n2 : Nat) (hz1 : zero_after s n1) (_hz2 : zero_after s n2)
    (hle : n1 ≤ n2) : sum_vals s n1 = sum_vals s n2 := by
  apply sum_vals_zero_ge s n1 n2 hz1; omega

lemma sum_vals_eq (s : stream a) (n1 n2 : Nat) (hz1 : zero_after s n1) (hz2 : zero_after s n2) :
    sum_vals s n1 = sum_vals s n2 := by
  by_cases hle : n1 ≤ n2
  · apply sum_vals_eq_helper s n1 n2 hz1 hz2 hle
  · symm; apply sum_vals_eq_helper s n2 n1 hz2 hz1; omega

open scoped Classical

noncomputable def stream_elim (s : stream a) : a :=
  if h : ∃ n, zero_after s n then sum_vals s (Classical.choose h) else 0

prefix:max "∫" => stream_elim

lemma stream_elim_zero_after (s : stream a) (n : Nat) (pf : zero_after s n) :
    stream_elim s = sum_vals s n := by
  unfold stream_elim
  split_ifs with h
  · apply sum_vals_eq _ _ _ (Classical.choose_spec h) pf
  · exfalso; exact h ⟨n, pf⟩

@[simp]
lemma stream_elim_0 : ∫ (0 : stream a) = 0 := by
  rw [stream_elim_zero_after (0 : stream a) 0 (by
    intro t _; simp)]
  simp

theorem stream_elim_delta (x : a) : ∫ (δ0 x) = x := by
  rw [stream_elim_zero_after (δ0 x) 1 (δ0_zero_after x)]
  simp

theorem delta_linear (x y : a) : δ0 (x + y) = δ0 x + δ0 y := by
  ext t; simp
  split_ifs <;> simp

@[simp]
lemma delta_incremental : (↑↑ (@δ0 a _))^Δ = ↑↑ δ0 := by
  apply lti_incremental
  apply lifting_lti
  apply delta_linear

lemma sum_vals_linear (s1 s2 : stream a) (n : Nat) :
    sum_vals (s1 + s2) n = sum_vals s1 n + sum_vals s2 n := by
  induction n with
  | zero => simp [sum_vals]
  | succ n ih =>
      simp [sum_vals, add_apply]
      rw [ih]
      abel

lemma sum_zero_after {s1 s2 : stream a} {n1 : Nat} (pf1 : zero_after s1 n1) {n2 : Nat}
    (pf2 : zero_after s2 n2) : zero_after (s1 + s2) (max n1 n2) := by
  intro m hge
  have hm1 : m ≥ n1 := by
    have := Nat.le_max_left n1 n2; omega
  have hm2 : m ≥ n2 := by
    have := Nat.le_max_right n1 n2; omega
  have h1 : s1 m = 0 := pf1 m hm1
  have h2 : s2 m = 0 := pf2 m hm2
  simp [add_apply, h1, h2]

lemma sub_zero_after {s1 s2 : stream a} {n1 : Nat} (pf1 : zero_after s1 n1) {n2 : Nat}
    (pf2 : zero_after s2 n2) : zero_after (s1 - s2) (max n1 n2) := by
  intro m hge
  have hm1 : m ≥ n1 := by
    have := Nat.le_max_left n1 n2; omega
  have hm2 : m ≥ n2 := by
    have := Nat.le_max_right n1 n2; omega
  have h1 : s1 m = 0 := pf1 m hm1
  have h2 : s2 m = 0 := pf2 m hm2
  simp [sub_apply, h1, h2]

theorem stream_elim_linear (s1 s2 : stream a) (n1 : Nat) (pf1 : zero_after s1 n1) (n2 : Nat)
    (pf2 : zero_after s2 n2) : ∫ (s1 + s2) = ∫ s1 + ∫ s2 := by
  rw [stream_elim_zero_after s1 n1 pf1]
  rw [stream_elim_zero_after s2 n2 pf2]
  rw [stream_elim_zero_after (s1 + s2) (max n1 n2) (sum_zero_after pf1 pf2)]
  rw [sum_vals_linear s1 s2 (max n1 n2)]
  have hle1 : max n1 n2 ≥ n1 := Nat.le_max_left _ _
  have hle2 : max n1 n2 ≥ n2 := Nat.le_max_right _ _
  rw [sum_vals_zero_ge s1 n1 (max n1 n2) pf1 (by omega)]
  rw [sum_vals_zero_ge s2 n2 (max n1 n2) pf2 (by omega)]

lemma stream_elim_time_invariant : time_invariant (↑↑ (@stream_elim a _)) := by
  apply lifting_time_invariant; simp

lemma integral_zero (s : stream a) (n : Nat) (hz : zero_after (I s) n) : zero_after s n.succ := by
  intro m hge
  have hm := hz m (by omega)
  rw [integral_unfold s] at hm
  simp [add_apply] at hm
  have hm_pos : m ≠ 0 := by omega
  have hdelay : delay (I s) m = I s (m - 1) := by
    unfold delay; rw [if_neg hm_pos]
  rw [hdelay] at hm
  have hz_prev := hz (m - 1) (by omega)
  rw [hz_prev] at hm
  simpa [add_apply] using hm

lemma integral_nested_unfold (s : stream (stream a)) (t : Nat) (hnz : 0 < t) :
    I s t = s t + I s (t - 1) := by
  have h_point : I s t = (s + delay (I s)) t := by
    simpa using congrArg (· t) (integral_unfold s)
  rw [h_point]
  simp [add_apply]
  have h := delay_sub_1 (I s) t hnz
  simp [h]

lemma integral_zero' (s : stream (stream a)) (t n : Nat) (hz : zero_after (I s t) n)
    (hz' : zero_after (I s (t - 1)) n) : zero_after (s t) n.succ := by
  by_cases ht : t = 0
  · subst ht
    have : I s 0 = s 0 := by
      rw [integral_unfold s]; simp [add_apply, delay]
    rw [this] at hz
    exact zero_after_ge hz (by omega)
  · intro m hge
    have hgoal : D (I s) t m = 0 := by
      unfold D
      simp [sub_apply]
      have hz1 := hz m (by omega)
      have hz2 := hz' m (by omega)
      rw [hz1]
      have htemp : delay (I s) t m = I s (t - 1) m := by
        simpa using congrArg (· m) (delay_sub_1 (I s) t (by omega))
      calc
        0 - delay (I s) t m = 0 - I s (t - 1) m := by rw [htemp]
        _ = 0 := by rw [hz2]; simp
    have : s t m = D (I s) t m := by simp
    rw [this, hgoal]

lemma integral_delta (x : a) : I (δ0 x) = λ _n => x := by
  ext t
  induction t with
  | zero => simp
  | succ t ih =>
      rw [integral_unfold (δ0 x)]
      simp [add_apply, δ0, delay, ih]

@[simp]
lemma integral_delta_apply (x : a) (n : Nat) : I (δ0 x) n = x := by
  rw [integral_delta x]

-- comment from the original Lean3 source:
-- stream_elim_incremental is not provable:
-- ↑↑(@stream_elim a _)^Δ = ↑↑stream_elim
-- The issue is that ∫ (I s t) might converge while ∫ (I s (t-1)) diverges
-- and ∫ (s t) converges. In general, if both integrals on the left-hand side
-- converge, then the right-hand side converges and the equality holds, but
-- this is not provable in general without additional assumptions.

variable {b : Type} [AddCommGroup b]

lemma nested_zpp (Q : Operator a b) (hti : time_invariant Q) : ∫ (Q (δ0 0)) = 0 := by
  rw [δ0_0, time_invariant_zpp Q hti, stream_elim_0]
