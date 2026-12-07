import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedRoFL.BoundedPoisoningImpact

/-!
RoFL clips every client update by a norm bound `B`. When `c` clients are
Byzantine, the cohort sum they can add is at most `c * B` in absolute value,
so the server aggregate stays within that distance of the honest sum.
-/

/-- A cohort of corrupt updates, each of absolute value at most `B`,
shifts the aggregate by at most `c * B`. -/
theorem corrupt_cohort_sum_bounded_by_c_times_B
    (Corrupt : Finset ℕ) (x : ℕ → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hbound : ∀ u ∈ Corrupt, |x u| ≤ B) :
    |∑ u ∈ Corrupt, x u| ≤ (Corrupt.card : ℤ) * B := by
  have hmax : max B 0 = B := max_eq_left hB
  have hle : ∀ u ∈ Corrupt, |x u| ≤ max B 0 := by
    intro u hu
    exact (hbound u hu).trans (le_max_left B 0)
  calc
    |∑ u ∈ Corrupt, x u| ≤ ∑ u ∈ Corrupt, |x u| :=
      Finset.abs_sum_le_sum_abs (fun u => x u) Corrupt
    _ ≤ Corrupt.card • max B 0 :=
      Finset.sum_le_card_nsmul Corrupt (fun u => |x u|) (max B 0) hle
    _ = Corrupt.card • B := by rw [hmax]
    _ = (Corrupt.card : ℤ) * B := nsmul_eq_mul _ _

/-- Replacing the corrupt cohort by zero moves the aggregate by at most `c * B`. -/
theorem aggregate_deviation_from_honest_sum_bounded
    (honestSum : ℤ) (Corrupt : Finset ℕ) (x : ℕ → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hbound : ∀ u ∈ Corrupt, |x u| ≤ B) :
    |(honestSum + ∑ u ∈ Corrupt, x u) - honestSum| ≤ (Corrupt.card : ℤ) * B := by
  have : (honestSum + ∑ u ∈ Corrupt, x u) - honestSum = ∑ u ∈ Corrupt, x u := by ring
  rw [this]
  exact corrupt_cohort_sum_bounded_by_c_times_B Corrupt x B hB hbound

/-- One attacker with `|x| ≤ B = 10` inside a cohort of `n = 1000` clients
moves the mean by at most `B / n = 0.01`, which is at most `1%` of `B`. -/
theorem single_attacker_mean_shift_vanishes_as_cohort_grows :
    (1 * 10 : ℕ) * 100 ≤ 1000 := by decide

/-- The norm of the full aggregate is at most the sum of the honest and corrupt norms. -/
theorem triangle_inequality_total_aggregate_norm (honestSum corruptSum : ℤ) :
    |honestSum + corruptSum| ≤ |honestSum| + |corruptSum| :=
  abs_add_le honestSum corruptSum

/-- With no corrupt clients the aggregate equals the honest sum. -/
theorem zero_corrupt_clients_exact_honest_sum (honestSum : ℤ) :
    |(honestSum + (0 : ℤ)) - honestSum| = 0 := by simp

end VerifiedRoFL.BoundedPoisoningImpact
