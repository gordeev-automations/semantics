import Semantics.DbspRelational.Relational
import Semantics.DbspRelational.RelationalIncremental
import Semantics.DbspCore.StreamElim
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

open zset

noncomputable section

section recursion

variable {A : Type} [DecidableEq A]

-- comment from the original Lean3 source:
-- idea is that we're supposed to compute O such that R(O) = O
variable (R : Z[A] → Z[A])

private def approxs : stream Z[A] :=
  fix (fun (o : stream Z[A]) => ↑↑R (delay o))

lemma approxs_unfold : approxs R = ↑↑R (delay (approxs R)) := by
  unfold approxs
  apply fix_eq
  apply causal_strict_strict delay delay_strict (↑↑R)
  simp

lemma approxs_apply (n : ℕ) : approxs R n = (R^[n.succ]) 0 := by
  induction n with
  | zero =>
      unfold approxs
      rw [fix_0]; simp
  | succ n ih =>
      rw [approxs_unfold]
      simp
      rw [ih]
      simp
      rw [← Function.Commute.iterate_self R n (R 0)]

lemma approxs_unfold_succ (n : ℕ) : approxs R n.succ = R (approxs R n) := by
  rw [approxs_apply, approxs_apply]
  simp
  rw [Function.Commute.iterate_self R n]

private lemma eq_succ_is_fixpoint (n : ℕ) (heqn : R^[n.succ] 0 = (R^[n]) 0) (m : ℕ) (hmn : m ≥ n) :
    R^[m] 0 = (R^[n]) 0 := by
  have h0 : R^[n] 0 = (R^[n]) 0 := rfl
  have hstep : ∀ k, n ≤ k → (R^[k] 0 = (R^[n]) 0) → (R^[k+1] 0 = (R^[n]) 0) := by
    intro k hk ih
    rw [Function.iterate_succ' R k, Function.comp_apply]
    rw [ih]
    rw [Function.iterate_succ' R n, Function.comp_apply] at heqn
    exact heqn
  exact Nat.le_induction h0 hstep m hmn

lemma derivative_approx_almost_zero (n : ℕ) (heqn : R^[n.succ] 0 = (R^[n]) 0) :
    zero_after (D (approxs R)) n.succ := by
  intro m hge
  rw [derivative_difference_t (approxs R) m (by omega)]
  repeat rw [approxs_apply]
  have heq_succ : (m - 1).succ = m := by omega
  rw [heq_succ]
  rw [eq_succ_is_fixpoint R n heqn m (by omega)]
  rw [eq_succ_is_fixpoint R n heqn m.succ (by omega)]
  simp

noncomputable def recursive_fixpoint : Z[A] :=
  ∫ (D (approxs R))

theorem recursive_fixpoint_ok (n : ℕ) (heqn : R^[n.succ] 0 = (R^[n]) 0) :
    recursive_fixpoint R = (R^[n]) 0 := by
  unfold recursive_fixpoint
  rw [stream_elim_zero_after (D (approxs R)) n.succ
    (derivative_approx_almost_zero R n heqn)]
  rw [← integral_sum_vals (D (approxs R)) n]
  simp
  rw [approxs_apply]
  exact heqn

end recursion

section seminaive

variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (R : Z[B] → Z[A] → Z[A])

noncomputable def naive : Z[B] → Z[A] :=
  fun i => ∫ (D (fix (fun (o : stream Z[A]) => ↑²R (I (δ0 i)) (delay o))))

noncomputable def seminaive : Z[B] → Z[A] :=
  fun i => ∫ (fix (fun (o : stream Z[A]) => (↑²R)^Δ2 (δ0 i) (delay o)))

-- comment from the original Lean3 source:
-- hack to make the change work (need a better way to introduce incremental)
theorem seminaive_equiv : seminaive R = naive R := by
  ext x
  unfold naive seminaive
  congr 1
  have hchange : D (fix (fun (o : stream Z[A]) => ↑²R (I (δ0 x)) (delay o))) =
      (fun i => fix (fun (o : stream Z[A]) => ↑²R i (delay o)))^Δ (δ0 x) := by
    simp [incremental_unfold, integral_delta]
  rw [hchange]
  have hcausal : causal (uncurry_op (fun i o => ↑²R i o)) := by
    rw [uncurry_op_lifting2]
    apply lifting_causal
  rw [cycle_incremental (fun i o => ↑²R i o) hcausal]

theorem naive_ok (i : Z[B]) (n : ℕ) (heqn : (R i)^[n.succ] 0 = ((R i)^[n]) 0) :
    naive R i = ((R i)^[n]) 0 := by
  unfold naive
  have heq := recursive_fixpoint_ok (R i) n heqn
  unfold recursive_fixpoint approxs at heq
  rw [← heq]
  congr 3
  funext o
  congr 1
  funext t; simp [integral_delta_apply]

theorem seminaive_ok (i : Z[B]) (n : ℕ) (heqn : (R i)^[n.succ] 0 = ((R i)^[n]) 0) :
    seminaive R i = ((R i)^[n]) 0 := by
  rw [seminaive_equiv]
  apply naive_ok
  exact heqn

end seminaive
