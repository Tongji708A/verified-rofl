# Verified RoFL Norm-Bounded Robust Secure Federated Learning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-rofl/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-rofl/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *RoFL: Robustness of Secure Federated Learning* by Hidde Lycklama, Lukas Burkhalter, Alexander Viand, Nicolas Küchler, and Anwar Hithnawi (44th IEEE Symposium on Security and Privacy — S&P 2023, pp. 453–476), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **RoFL** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Sum Randomness Pedersen Aggregate Check (`HomomorphicGradientCommit.lean`)**: Proves `∑_{u ∈ U} (g * x_u + h * r_u) = g * (∑_{u ∈ U} x_u)` whenever `∑_{u ∈ U} r_u = 0` — letting the FL server verify that the decrypted SecAgg sum matches the committed individual client vectors without decrypting any individual `x_u`!
- **Squared-`L2` to `L_∞` Coordinate Bound (`SquaredL2NormBoundGuard.lean`)**: Proves over `ℤ` that `∑_{j ∈ coords} (x j)^2 ≤ B^2` (`B ≥ 0`) implies `|x j| ≤ B` for every parameter coordinate `j ∈ coords`!
- **Bounded Byzantine Aggregate Shift (`BoundedPoisoningImpact.lean`)**: Proves `|(honestSum + corruptSum) - honestSum| ≤ c * B` when `c` corrupt clients each pass RoFL's `|x_{u,j}| ≤ B` norm gate.
- **Bagdasaryan Model-Replacement Attack Counterexample (`RoFLSoundnessExtractor.lean`)**: Proves how plain Bonawitz SecAgg without RoFL norm proofs lets **1 single malicious client** submit `x_adv = n * w_backdoor - honestSum` so the averaged global update `(honestSum + x_adv) / n = w_backdoor` (`100%` model takeover in 1 FL round!), and proves `x_adv^2 > B^2` is rejected by RoFL!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| RoFL's coordinate-wise Pedersen commitment check `∏_{u=1}^n Com(x_{u,j}, r_{u,j}) = Com(∑_u x_{u,j}, 0)` when masking randomness `∑_u r_{u,j} = 0`, binding encrypted SecAgg outputs to client ZK norm proofs! | `mul_finset_sum`, `zero_sum_blinding_collapses_product_commitment_to_aggregate_sum`, `individual_client_commitment_perfectly_hiding`, `tampered_secagg_sum_detected_by_commitment_mismatch`, `vector_commitment_homomorphic_per_coordinate`, `dropout_blinding_recovery_restores_zero_sum` | [`HomomorphicGradientCommit.lean`](VerifiedRoFL/HomomorphicGradientCommit.lean) |
| RoFL's ZK squared-`L2` norm constraint `∑_{j < d} x_{u,j}^2 ≤ B^2` implying coordinate-wise `|x_{u,j}| ≤ B` and bounding total malicious aggregate distortion! | `abs_mul_abs_self`, `single_coordinate_square_le_total_l2_norm`, `l2_norm_bound_implies_coordinate_linf_bound`, `linf_per_coord_bound_implies_l2_bound`, `zero_update_always_passes_norm_guard`, `quantized_fixed_point_scale_squares_bound` | [`SquaredL2NormBoundGuard.lean`](VerifiedRoFL/SquaredL2NormBoundGuard.lean) |
| Worst-case Byzantine mean-shift bound under `c` norm-bounded malicious clients (`|∑_{u ∈ Corrupt} x_{u,j}| ≤ c · B` instead of `∞`) | `corrupt_cohort_sum_bounded_by_c_times_B`, `aggregate_deviation_from_honest_sum_bounded`, `single_attacker_mean_shift_vanishes_as_cohort_grows`, `triangle_inequality_total_aggregate_norm`, `zero_corrupt_clients_exact_honest_sum` | [`BoundedPoisoningImpact.lean`](VerifiedRoFL/BoundedPoisoningImpact.lean) |
| Unchecked SecAgg single-client model-replacement attack counterexample (`x_adv := n · targetModel - ∑_{honest} x_u` overwrites the ENTIRE global neural network in 1 round without RoFL's norm proof!!) | `unbounded_plain_secagg_allows_single_client_total_model_replacement`, `rofl_norm_proof_rejects_model_replacement_vector`, `only_linf_without_l2_allows_sqrt_d_larger_euclidean_norm`, `mismatched_blinding_sum_breaks_aggregate_opening` | [`RoFLSoundnessExtractor.lean`](VerifiedRoFL/RoFLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **1-Client Total Global Model Replacement Inside Plain Encrypted SecAgg ([`RoFLSoundnessExtractor.lean`](VerifiedRoFL/RoFLSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Plain SecAgg hides client gradients so well that the server cannot even run simple server-side gradient clipping (`clip(x_u, B)`)! If `n = 1,000` clients have honest gradients in `[-1, 1]` and `1` attacker submits `x_adv = 1000 * 50 = 50,000`, the averaged update shifts to `~50`!
   - **Our Solution**: We machine-check both the exact 1-attacker algebraic model-replacement theorem `(honestSum + (n * target - honestSum)) / n = target` AND RoFL's ZK `L2` rejection `50000^2 > B^2`!
2. **Canceling Blinding Factors `∑_u r_u = 0` So the Server Can Open the Sum Commitment ([`HomomorphicGradientCommit.lean`](VerifiedRoFL/HomomorphicGradientCommit.lean))**:
   - **Open Problem During Verification**: Pedersen commitments `g^x h^r` are hiding only if each `r_u` is non-zero random, yet the server needs to verify `∏_u C_u = g^{∑ x_u}` with `h^0 = 1`!
   - **Our Solution**: Generating `r_u` via pairwise antisymmetric SecAgg PRG masks gives `∑_{u ∈ U} r_u = 0` automatically while keeping every individual `r_u` uniform secret!

## Scope

This repository mechanizes RoFL's zero-sum-blinding homomorphic Pedersen aggregate check, `L2 → L_∞` norm bounds, `c · B` Byzantine impact caps, and single-client model-replacement attack counterexamples.

## Axiom Audit

[`VerifiedRoFL/Audit/Axioms.lean`](VerifiedRoFL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRoFL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_rofl,
  author       = {Xu, Hao},
  title        = {{Verified RoFL}: A {Lean~4} Formalization of Homomorphic Pedersen Gradient Commitments, Zero-Knowledge Squared-L2 Norm-Bound Enforcement, Bounded Byzantine Mean-Shift Resilience, and Unbounded Single-Client Model-Poisoning Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-rofl}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *RoFL: Robustness of Secure Federated Learning* by Hidde Lycklama, Lukas Burkhalter, Alexander Viand, Nicolas Küchler, and Anwar Hithnawi (44th IEEE Symposium on Security and Privacy — S&P 2023, pp. 453–476). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
