import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedRoFL.RoFLSoundnessExtractor

/-!
Bagdasaryan's single-client model-replacement attack on plain secure aggregation,
and the checks that stop it: an L2 norm proof, versus an L∞-only bound, and a
consistent blinding sum when the aggregate commitment is opened.
-/

/-- One malicious client overwrites the plain SecAgg average. With `n > 0`
clients, `n - 1` honest gradients summing to `honestSum`, and the attacker
submitting `x_adv := n * backdoorTarget - honestSum`, the cohort mean equals
`backdoorTarget`. -/
theorem unbounded_plain_secagg_allows_single_client_total_model_replacement
    (n honestSum backdoorTarget : ℤ) (hn : n > 0) :
    (honestSum + (n * backdoorTarget - honestSum)) / n = backdoorTarget := by
  have : honestSum + (n * backdoorTarget - honestSum) = backdoorTarget * n := by ring
  rw [this, Int.mul_ediv_cancel _ (by omega)]

/-- For `n = 1000`, `honestSum = 0`, `backdoorTarget = 5`, and bound `B = 10`,
the replacement vector `x_adv = 1000 * 5 = 5000` has squared norm
`25000000 > 100 = B * B`, so the RoFL norm proof rejects it before aggregation. -/
theorem rofl_norm_proof_rejects_model_replacement_vector :
    ((1000 * 5 : ℤ) * (1000 * 5)) > (10 * 10) := by
  decide

/-- If every one of `d = 10000` coordinates is set to the per-coordinate bound
`B = 10`, the squared Euclidean energy is `10000 * (10 * 10) = 1000000`, which
is strictly larger than `B * B = 100`. An L∞-only check therefore admits a
vector whose L2 energy is `100×` the squared scalar bound. -/
theorem only_linf_without_l2_allows_sqrt_d_larger_euclidean_norm :
    (10000 * (10 * 10) : ℤ) > (10 * 10) := by
  decide

/-- Opening `g * x_sum + h * r_sum` equals the unblinded aggregate `g * x_sum`
only when the blinding term vanishes. A nonzero blinding key `h` and a nonzero
mask sum `r_sum` make the opened value differ from the aggregate. -/
theorem mismatched_blinding_sum_breaks_aggregate_opening
    (g h x_sum r_sum : ℤ) (hh : h ≠ 0) (hr : r_sum ≠ 0) :
    g * x_sum + h * r_sum ≠ g * x_sum := by
  intro heq
  have : h * r_sum = 0 := by linarith
  exact (mul_eq_zero.mp this).elim hh hr

end VerifiedRoFL.RoFLSoundnessExtractor
