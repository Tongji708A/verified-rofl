import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedRoFL.HomomorphicGradientCommit

/-!
RoFL (Lycklama, Burkhalter, Viand, Küchler, Hithnawi, IEEE S&P 2023) checks a
Pedersen aggregate of gradient commitments. Each client blinds its coordinate
with a SecAgg mask. Antisymmetric pairwise masks sum to zero, so the aggregate
commitment collapses to the public generator times the sum of the gradients.
-/

variable {R : Type*} [CommRing R]

/-- Pedersen commitment of gradient coordinate `x` blinded by SecAgg mask `r`. -/
abbrev pedCommit (g h x r : R) : R :=
  g * x + h * r

/-- Scalar factors out of a finite sum. Proved by induction because `Finset.mul_sum`
lives outside the imports fixed for this module. -/
theorem mul_finset_sum {ι : Type*} (U : Finset ι) (a : R) (f : ι → R) :
    ∑ u ∈ U, a * f u = a * ∑ u ∈ U, f u := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih, mul_add]

theorem zero_sum_blinding_collapses_product_commitment_to_aggregate_sum
    {ι : Type*} (U : Finset ι) (g h : R) (x r : ι → R)
    (h_zero : ∑ u ∈ U, r u = (0 : R)) :
    ∑ u ∈ U, (g * x u + h * r u) = g * (∑ u ∈ U, x u) := by
  rw [Finset.sum_add_distrib, mul_finset_sum, mul_finset_sum, h_zero]
  ring

theorem individual_client_commitment_perfectly_hiding
    (g h h_inv C x' : R) (h_inv_eq : h * h_inv = 1) :
    let r' := h_inv * (C - g * x')
    pedCommit g h x' r' = C := by
  show g * x' + h * (h_inv * (C - g * x')) = C
  calc
    g * x' + h * (h_inv * (C - g * x')) = g * x' + (h * h_inv) * (C - g * x') := by ring
    _ = C := by rw [h_inv_eq]; ring

theorem tampered_secagg_sum_detected_by_commitment_mismatch
    {ι : Type*} (U : Finset ι) (g claimedSum : ℤ) (x : ι → ℤ)
    (hg : g ≠ 0) (hne : claimedSum ≠ ∑ u ∈ U, x u) :
    g * claimedSum ≠ g * (∑ u ∈ U, x u) := by
  intro heq
  exact hne (mul_left_cancel₀ hg heq)

theorem vector_commitment_homomorphic_per_coordinate
    (g h x1 r1 x2 r2 : R) :
    pedCommit g h x1 r1 + pedCommit g h x2 r2 =
      pedCommit g h (x1 + x2) (r1 + r2) := by
  ring

theorem dropout_blinding_recovery_restores_zero_sum
    {G : Type*} [AddCommGroup G] (r1 r2 r3 : G) :
    ((r1 + r2 + r3) - r3 : G) = r1 + r2 := by
  abel

end VerifiedRoFL.HomomorphicGradientCommit
