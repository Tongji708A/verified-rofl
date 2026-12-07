import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedRoFL.SquaredL2NormBoundGuard

/-!
RoFL rejects a client update unless the squared Euclidean norm of its
coordinates is at most `B * B`. Over `ℤ`, that global bound forces every
coordinate into `[-B, B]`, and a uniform per-coordinate bound lifts back to a
cardinality-scaled squared-norm bound.
-/

/-- `|a| * |a| = a * a` over `ℤ`. -/
theorem abs_mul_abs_self (a : ℤ) : |a| * |a| = a * a := by
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg]; ring
  · rw [hzero, abs_zero, zero_mul]
  · rw [abs_of_pos hpos]

theorem single_coordinate_square_le_total_l2_norm
    (coords : Finset ℕ) (x : ℕ → ℤ) {j0 : ℕ} (hj0 : j0 ∈ coords) :
    x j0 * x j0 ≤ ∑ j ∈ coords, x j * x j := by
  have hsplit := Finset.add_sum_erase coords (fun j => x j * x j) hj0
  have htail : 0 ≤ ∑ j ∈ coords.erase j0, x j * x j :=
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (x j))
  linarith

theorem l2_norm_bound_implies_coordinate_linf_bound
    (coords : Finset ℕ) (x : ℕ → ℤ) (B : ℤ) (hB : 0 ≤ B) {j0 : ℕ}
    (hj0 : j0 ∈ coords) (hsum : ∑ j ∈ coords, x j * x j ≤ B * B) :
    |x j0| ≤ B := by
  have hsq : x j0 * x j0 ≤ B * B :=
    le_trans (single_coordinate_square_le_total_l2_norm coords x hj0) hsum
  by_contra hgt
  have hlt : B < |x j0| := lt_of_not_ge hgt
  have hsqLt : B * B < |x j0| * |x j0| := by
    nlinarith [hB, abs_nonneg (x j0)]
  rw [abs_mul_abs_self (x j0)] at hsqLt
  nlinarith

theorem linf_per_coord_bound_implies_l2_bound
    (coords : Finset ℕ) (x : ℕ → ℤ) (b : ℤ) (hb : 0 ≤ b)
    (hcoord : ∀ j ∈ coords, |x j| ≤ b) :
    ∑ j ∈ coords, x j * x j ≤ (coords.card : ℤ) * (b * b) := by
  have hle : ∀ j ∈ coords, x j * x j ≤ b * b := by
    intro j hj
    have hsq : |x j| * |x j| = x j * x j := abs_mul_abs_self (x j)
    have hmul : |x j| * |x j| ≤ b * b := by
      nlinarith [hb, abs_nonneg (x j), hcoord j hj]
    linarith
  have hsum :=
    Finset.sum_le_card_nsmul coords (fun j => x j * x j) (b * b) hle
  simpa [nsmul_eq_mul] using hsum

theorem zero_update_always_passes_norm_guard (B : ℤ) : 0 ≤ B * B :=
  mul_self_nonneg B

theorem quantized_fixed_point_scale_squares_bound (scale x : ℤ) :
    (scale * x) * (scale * x) = (scale * scale) * (x * x) := by
  ring

end VerifiedRoFL.SquaredL2NormBoundGuard
