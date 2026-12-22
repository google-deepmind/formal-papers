/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Panoc.Envelope

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# PANOC Algorithm, Global Convergence, and Fast Steps

Formalization of the fixed-parameter Proximal Averaged Newton-type method for Optimal Control
(PANOC) on a general real Hilbert space `H` for minimizing `ℓ : H → ℝ` with `L`-Lipschitz gradient
`g` over a nonempty closed convex subset `U ⊆ H`:

1. **PANOC trial point, dyadic FBE backtracking, and stateful iteration**:
   `PaperLib.Optimization.panocTrialPoint`, `PaperLib.Optimization.PanocSufficientDecrease`, finite
   dyadic termination from local quadratic descent (`exists_panocBacktrackExp_of_local_descent`)
   and global smoothness (`exists_panocBacktrackExp`), minimal exponent
   `PaperLib.Optimization.panocBacktrackExp`, step size `PaperLib.Optimization.panocStepSize`, step
   map `PaperLib.Optimization.panocStep`, stateful iterator `PaperLib.Optimization.panocStateIter`
   / `PaperLib.Optimization.panocIter`, and sequence predicate `PaperLib.Optimization.IsPanocSeq`.
2. **Global convergence of PANOC and finite `ℓ_∞` termination**: antitonicity
   (`antitone_constrainedFBE_of_isPanocSeq`), telescoping bound
   (`panoc_partial_sum_residual_sq_le`), square-summability and vanishing of residuals under
   `BddBelow (ℓ '' U)` or nonemptiness of `clusterSet u` or `clusterSet (T_γ ∘ u)`, cluster-set
   equality (`clusterSet_panoc_bar_eq_clusterSet`), cluster-point criticality
   (`isGammaCritical_of_mem_clusterSet_panoc`, `isGammaCritical_of_mem_clusterSet_panoc_bar`), and
   finite termination of the coordinate `ℓ_∞` residual stopping criterion on `PiLp 2` spaces
   (`PaperLib.Optimization.piLpInfNorm`, `exists_piLpInfNorm_fixedPointResidual_le_of_bddBelow`,
   `exists_stackedControlInfNorm_fixedPointResidual_le_of_bddBelow`).
3. **Eventual acceptance of unit fast steps (no Maratos effect)**: near a local minimizer
   `uStar ∈ U`, directions satisfying `‖u ν + d ν - uStar‖ = o(‖R_γ(u ν)‖)` are eventually
   accepted with unit step size `τ = 1` (`eventually_panocStep_eq_add_dir`).
4. **Safeguarded 1D secant fast direction**: inverse-curvature direction and state update
   (`PaperLib.Optimization.panocSecantDir`, `PaperLib.Optimization.panocSecantNextState`).

## Main definitions

- `PaperLib.Optimization.panocTrialPoint`: convex combination trial point
  `u(τ) = (1 - τ) • barU + τ • (u + d)`.
- `PaperLib.Optimization.PanocSufficientDecrease`: FBE sufficient-decrease predicate at step `τ`.
- `PaperLib.Optimization.panocBacktrackExp`, `PaperLib.Optimization.panocStepSize`,
  `PaperLib.Optimization.panocStep`: minimal dyadic exponent, accepted step size, and next iterate.
- `PaperLib.Optimization.panocStateIter`, `PaperLib.Optimization.panocIter`,
  `PaperLib.Optimization.panocDirIter`, `PaperLib.Optimization.IsPanocSeq`: stateful PANOC iterator
  and sequence predicate.
- `PaperLib.Optimization.piLpInfNorm`, `PaperLib.Optimization.stackedControlInfNorm`: coordinate
  `ℓ_∞` norms on finite `PiLp 2` and stacked Euclidean control spaces.
- `PaperLib.Optimization.panocSecantDir`, `PaperLib.Optimization.panocSecantNextState`: safeguarded
  1D secant direction and state update.

## Main results

- `PaperLib.Optimization.exists_panocBacktrackExp_of_local_descent`,
  `PaperLib.Optimization.exists_panocBacktrackExp`,
  `PaperLib.Optimization.constrainedFBE_panocStep_le_of_local_descent`,
  `PaperLib.Optimization.constrainedFBE_panocStep_le`,
  `PaperLib.Optimization.isPanocSeq_panocStateIter`.
- `PaperLib.Optimization.panoc_cluster_core`,
  `PaperLib.Optimization.antitone_constrainedFBE_of_isPanocSeq`,
  `PaperLib.Optimization.panoc_partial_sum_residual_sq_le`,
  `PaperLib.Optimization.summable_norm_residual_sq_of_bddBelow`,
  `PaperLib.Optimization.summable_norm_residual_sq_of_clusterSet_nonempty`,
  `PaperLib.Optimization.summable_norm_residual_sq_of_bar_clusterSet_nonempty`,
  `PaperLib.Optimization.tendsto_norm_residual_zero_of_bddBelow`,
  `PaperLib.Optimization.tendsto_norm_residual_zero_of_clusterSet_nonempty`,
  `PaperLib.Optimization.tendsto_norm_residual_zero_of_bar_clusterSet_nonempty`,
  `PaperLib.Optimization.isGammaCritical_of_mem_clusterSet_panoc`,
  `PaperLib.Optimization.isGammaCritical_of_mem_clusterSet_panoc_bar`,
  `PaperLib.Optimization.clusterSet_panoc_bar_eq_clusterSet`.
- `PaperLib.Optimization.exists_piLpInfNorm_fixedPointResidual_le_of_bddBelow`,
  `PaperLib.Optimization.exists_stackedControlInfNorm_fixedPointResidual_le_of_bddBelow`,
  `PaperLib.Optimization.eventually_panocStep_eq_add_dir`.

## References

- Lorenzo Stella, Andreas Themelis, Pantelis Sopasakis, and Panagiotis Patrinos, *A simple and
  efficient algorithm for nonlinear model predictive control*, 2017 IEEE 56th Annual Conference
  on Decision and Control (CDC), 2017, doi:10.1109/cdc.2017.8263933.
- Andreas Themelis, Lorenzo Stella, and Panagiotis Patrinos, *Forward-backward envelope for the
  sum of two nonconvex functions: Further properties and nonmonotone linesearch algorithms*,
  SIAM J. Optim. 28 (2018), no. 3, 2274–2303, doi:10.1137/16m1080240.
- Amir Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  doi:10.1137/1.9781611974997.
- Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, 2nd ed., Springer Series in
  Operations Research and Financial Engineering, Springer, 2006, doi:10.1007/978-0-387-40065-5.
* Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, et al.,
  *Embedded nonlinear model predictive control for obstacle avoidance using PANOC*,
  arXiv:1904.10546 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### PANOC Trial Point and Dyadic FBE Backtracking Line Search -/

section PanocTrialPoint

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Convex combination trial point `u(τ) := (1 - τ) • barU + τ • (u + d)` interpolating between
the projected-gradient point `barU` (`τ = 0`) and the fast step `u + d` (`τ = 1`). -/
def panocTrialPoint (u barU d : H) (τ : ℝ) : H := (1 - τ) • barU + τ • (u + d)

/-- Definitional unfolding of `PaperLib.Optimization.panocTrialPoint`. -/
theorem panocTrialPoint_def (u barU d : H) (τ : ℝ) :
    panocTrialPoint u barU d τ = (1 - τ) • barU + τ • (u + d) := by rfl

/-- Initial trial point `τ = 0` recovers the projected-gradient step `barU`. -/
@[simp, grind =]
theorem panocTrialPoint_zero (u barU d : H) : panocTrialPoint u barU d 0 = barU := by
  simp [panocTrialPoint_def]

/-- Unit trial point `τ = 1` recovers the fast step `u + d`. -/
@[simp, grind =]
theorem panocTrialPoint_one (u barU d : H) : panocTrialPoint u barU d 1 = u + d := by
  simp [panocTrialPoint_def]

end PanocTrialPoint

section PanocLineSearch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Residual representation of the PANOC trial point: for `γ ≠ 0`,
`panocTrialPoint u (T_γ(u)) d τ = u - ((1 - τ) * γ) • R_γ(u) + τ • d`. -/
theorem panocTrialPoint_eq_sub_add (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : γ ≠ 0) (u d : H) (τ : ℝ) :
    panocTrialPoint u (projGradStep g U hne hclosed hconv γ u) d τ =
      u - ((1 - τ) * γ) • fixedPointResidual g U hne hclosed hconv γ u + τ • d := by
  rw [panocTrialPoint_def, projGradStep_eq_sub_smul_fixedPointResidual g hne hclosed hconv hγ u,
    smul_sub, smul_add, smul_smul, sub_smul, one_smul]
  abel

/-- The PANOC FBE sufficient-decrease condition at trial step size `τ`:
`φ_γ(panocTrialPoint u (T_γ(u)) d τ) ≤ φ_γ(u) - σ * ‖R_γ(u)‖ ^ 2`. -/
def PanocSufficientDecrease (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) (τ : ℝ) : Prop :=
  constrainedFBE ℓ g U γ (panocTrialPoint u (projGradStep g U hne hclosed hconv γ u) d τ) ≤
    constrainedFBE ℓ g U γ u - σ * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.PanocSufficientDecrease`. -/
lemma panocSufficientDecrease_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) (τ : ℝ) :
    PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d τ =
      (constrainedFBE ℓ g U γ (panocTrialPoint u (projGradStep g U hne hclosed hconv γ u) d τ) ≤
        constrainedFBE ℓ g U γ u - σ * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2) := by rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.PanocSufficientDecrease`. -/
@[simp, grind =]
lemma panocSufficientDecrease_iff {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H} {τ : ℝ} :
    PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d τ ↔
      constrainedFBE ℓ g U γ (panocTrialPoint u (projGradStep g U hne hclosed hconv γ u) d τ) ≤
        constrainedFBE ℓ g U γ u - σ * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
  Iff.rfl

/-- Lower FBE sandwich bound at `u` from local quadratic descent at the projected-gradient step
`T_γ(u)`. -/
theorem apply_projGradStep_add_le_constrainedFBE_of_local_descent {ℓ : H → ℝ} {g : H → H}
    {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {L γ : ℝ}
    (hγ : 0 < γ) {u : H}
    (hloc : ℓ (projGradStep g U hne hclosed hconv γ u) ≤
      ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
        (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2) :
    ℓ (projGradStep g U hne hclosed hconv γ u) +
        (γ * (1 - γ * L) / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 ≤
      constrainedFBE ℓ g U γ u := by
  set p := projGradStep g U hne hclosed hconv γ u
  set r := fixedPointResidual g U hne hclosed hconv γ u
  rw [constrainedFBE_eq_quadUpperModel_projGradStep ℓ g hne hclosed hconv hγ u, quadUpperModel_def]
  have hpu : p - u = -(γ • r) := by
    have hp := projGradStep_eq_sub_smul_fixedPointResidual g hne hclosed hconv hγ.ne' u
    change p = u - γ • r at hp; rw [hp]; abel
  have hinner : ⟪g u, p - u⟫ = -(γ * ⟪g u, r⟫) := by
    rw [hpu, inner_neg_right, real_inner_smul_right]
  have hnorm_smul : ‖γ • r‖ ^ 2 = γ ^ 2 * ‖r‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hnorm_pu : ‖p - u‖ ^ 2 = γ ^ 2 * ‖r‖ ^ 2 := by rw [hpu, norm_neg, hnorm_smul]
  have hquad : (2 * γ)⁻¹ * (γ ^ 2 * ‖r‖ ^ 2) = (γ / 2) * ‖r‖ ^ 2 := by field_simp [hγ.ne']
  rw [hinner, hnorm_pu, hquad]; rw [hnorm_smul] at hloc; linarith

/-- Finite termination of the dyadic FBE backtracking line search under local quadratic descent. -/
theorem exists_panocBacktrackExp_of_local_descent {ℓ : H → ℝ} {g : H → H} (hℓ : Continuous ℓ)
    (hg : Continuous g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U)
    {L γ σ : ℝ} (hγ : 0 < γ) (hσ_lt : σ < γ * (1 - γ * L) / 2) {u d : H}
    (hloc : ℓ (projGradStep g U hne hclosed hconv γ u) ≤
      ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
        (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2)
    (hd0 : fixedPointResidual g U hne hclosed hconv γ u = 0 → d = 0) :
    ∃ i : ℕ, PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i) := by
  set p := projGradStep g U hne hclosed hconv γ u
  set r := fixedPointResidual g U hne hclosed hconv γ u
  by_cases hr : r = 0
  · refine ⟨0, ?_⟩
    rw [panocSufficientDecrease_iff, pow_zero, panocTrialPoint_one, hd0 hr, add_zero]
    change constrainedFBE ℓ g U γ u ≤ constrainedFBE ℓ g U γ u - σ * ‖r‖ ^ 2
    rw [hr, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  · have hnorm_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hr)
    have hlow := apply_projGradStep_add_le_constrainedFBE_of_local_descent hne hclosed hconv hγ hloc
    have htop :=
      constrainedFBE_le ℓ g hne hclosed hconv hγ (projGradStep_mem g hne hclosed hconv γ u)
    have hstrict : constrainedFBE ℓ g U γ p < constrainedFBE ℓ g U γ u - σ * ‖r‖ ^ 2 := by
      have hmul : σ * ‖r‖ ^ 2 < (γ * (1 - γ * L) / 2) * ‖r‖ ^ 2 :=
        mul_lt_mul_of_pos_right hσ_lt hnorm_pos
      linarith
    have hcont_trial : Continuous (fun τ : ℝ ↦ panocTrialPoint u p d τ) := by
      change Continuous (fun τ : ℝ ↦ (1 - τ) • p + τ • (u + d))
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hcont_ψ : Continuous (fun τ : ℝ ↦ constrainedFBE ℓ g U γ (panocTrialPoint u p d τ)) :=
      (continuous_constrainedFBE hℓ hg hne hclosed hconv hγ).comp hcont_trial
    have hpow : Tendsto (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have htend : Tendsto (fun i : ℕ ↦ constrainedFBE ℓ g U γ
        (panocTrialPoint u p d ((2 : ℝ)⁻¹ ^ i))) atTop (𝓝 (constrainedFBE ℓ g U γ p)) := by
      have hcomp : Tendsto ((fun τ ↦ constrainedFBE ℓ g U γ (panocTrialPoint u p d τ)) ∘
          fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i) atTop (𝓝 (constrainedFBE ℓ g U γ (panocTrialPoint u p d 0))) :=
        (hcont_ψ.continuousAt (x := (0 : ℝ))).tendsto.comp hpow
      simpa only [Function.comp_def, panocTrialPoint_zero] using hcomp
    obtain ⟨i, hi⟩ := (htend.eventually (Iio_mem_nhds hstrict)).exists
    exact ⟨i, hi.le⟩

/-- Finite termination of the dyadic FBE backtracking line search under global `L`-smoothness. -/
theorem exists_panocBacktrackExp {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ_lt : σ < γ * (1 - γ * L) / 2) {u d : H}
    (hd0 : fixedPointResidual g U hne hclosed hconv γ u = 0 → d = 0) :
    ∃ i : ℕ, PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i) := by
  have hloc : ℓ (projGradStep g U hne hclosed hconv γ u) ≤
      ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
        (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 := by
    set p := projGradStep g U hne hclosed hconv γ u
    set r := fixedPointResidual g U hne hclosed hconv γ u
    have hdesc := hL.apply_le_add_inner_add_div_norm_sq u p
    have hpu : p - u = -(γ • r) := by
      have hp := projGradStep_eq_sub_smul_fixedPointResidual g hne hclosed hconv hγ.ne' u
      change p = u - γ • r at hp; rw [hp]; abel
    rw [hpu, inner_neg_right, real_inner_smul_right, norm_neg] at hdesc
    linarith
  exact exists_panocBacktrackExp_of_local_descent hL.continuous hL.continuous_grad hne hclosed
    hconv hγ hσ_lt hloc hd0

/-- Minimal dyadic backtracking exponent `i ∈ ℕ` satisfying `PanocSufficientDecrease`. -/
noncomputable def panocBacktrackExp (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) : ℕ :=
  sInf {i : ℕ | PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i)}

/-- Definitional unfolding of `PaperLib.Optimization.panocBacktrackExp`. -/
theorem panocBacktrackExp_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) :
    panocBacktrackExp ℓ g U hne hclosed hconv γ σ u d =
      sInf {i : ℕ | PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i)} := by
        rfl

/-- Largest accepted dyadic step size `τ = 2⁻¹ ^ panocBacktrackExp` in the PANOC line search. -/
noncomputable def panocStepSize (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) : ℝ :=
  (2 : ℝ)⁻¹ ^ panocBacktrackExp ℓ g U hne hclosed hconv γ σ u d

/-- Definitional unfolding of `PaperLib.Optimization.panocStepSize`. -/
theorem panocStepSize_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) :
    panocStepSize ℓ g U hne hclosed hconv γ σ u d =
      (2 : ℝ)⁻¹ ^ panocBacktrackExp ℓ g U hne hclosed hconv γ σ u d := by rfl

/-- Next PANOC iterate `u⁺ := panocTrialPoint u (T_γ(u)) d (panocStepSize ...)`. -/
noncomputable def panocStep (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) : H :=
  panocTrialPoint u (projGradStep g U hne hclosed hconv γ u) d
    (panocStepSize ℓ g U hne hclosed hconv γ σ u d)

/-- Definitional unfolding of `PaperLib.Optimization.panocStep`. -/
theorem panocStep_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (u d : H) :
    panocStep ℓ g U hne hclosed hconv γ σ u d =
      panocTrialPoint u (projGradStep g U hne hclosed hconv γ u) d
        (panocStepSize ℓ g U hne hclosed hconv γ σ u d) := by rfl

/-- Accepted dyadic step `panocStepSize` satisfies `PanocSufficientDecrease` when nonempty. -/
theorem panocSufficientDecrease_panocStepSize_of_exists {ℓ : H → ℝ} {g : H → H} {U : Set H}
    {hne : U.Nonempty} {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H}
    (hex : ∃ i : ℕ, PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i)) :
    PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d
      (panocStepSize ℓ g U hne hclosed hconv γ σ u d) :=
  Nat.sInf_mem (s := {i : ℕ |
    PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i)}) hex

/-- Minimality of `panocBacktrackExp`: no strictly smaller exponent satisfies decrease. -/
theorem lt_panocBacktrackExp_not_decrease {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H} {j : ℕ}
    (hj : j < panocBacktrackExp ℓ g U hne hclosed hconv γ σ u d) :
    ¬ PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ j) :=
  Nat.notMem_of_lt_sInf hj

/-- Any exponent `i` satisfying `PanocSufficientDecrease` upper-bounds `panocBacktrackExp`. -/
theorem panocBacktrackExp_le_of_decrease {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H} {i : ℕ}
    (hi : PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d ((2 : ℝ)⁻¹ ^ i)) :
    panocBacktrackExp ℓ g U hne hclosed hconv γ σ u d ≤ i := Nat.sInf_le hi

/-- If the unit step `τ = 1` satisfies `PanocSufficientDecrease`, then `panocBacktrackExp = 0`. -/
theorem panocBacktrackExp_eq_zero_of_decrease {ℓ : H → ℝ} {g : H → H} {U : Set H}
    {hne : U.Nonempty} {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H}
    (h1 : PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d 1) :
    panocBacktrackExp ℓ g U hne hclosed hconv γ σ u d = 0 :=
  Nat.eq_zero_of_le_zero (panocBacktrackExp_le_of_decrease (i := 0) (by simpa only [pow_zero]))

/-- If the unit step `τ = 1` satisfies `PanocSufficientDecrease`, then `panocStepSize = 1`. -/
theorem panocStepSize_eq_one_of_decrease {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H}
    (h1 : PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d 1) :
    panocStepSize ℓ g U hne hclosed hconv γ σ u d = 1 := by
  rw [panocStepSize_def, panocBacktrackExp_eq_zero_of_decrease h1, pow_zero]

/-- If the unit step `τ = 1` satisfies `PanocSufficientDecrease`, then `panocStep = u + d`. -/
theorem panocStep_eq_add_of_decrease {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : H}
    (h1 : PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ u d 1) :
    panocStep ℓ g U hne hclosed hconv γ σ u d = u + d := by
  rw [panocStep_def, panocStepSize_eq_one_of_decrease h1, panocTrialPoint_one]

/-- One-step FBE sufficient decrease of `panocStep` under local quadratic descent. -/
theorem constrainedFBE_panocStep_le_of_local_descent {ℓ : H → ℝ} {g : H → H} (hℓ : Continuous ℓ)
    (hg : Continuous g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U)
    {L γ σ : ℝ} (hγ : 0 < γ) (hσ_lt : σ < γ * (1 - γ * L) / 2) {u d : H}
    (hloc : ℓ (projGradStep g U hne hclosed hconv γ u) ≤
      ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
        (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2)
    (hd0 : fixedPointResidual g U hne hclosed hconv γ u = 0 → d = 0) :
    constrainedFBE ℓ g U γ (panocStep ℓ g U hne hclosed hconv γ σ u d) ≤
      constrainedFBE ℓ g U γ u - σ * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
  panocSufficientDecrease_panocStepSize_of_exists
    (exists_panocBacktrackExp_of_local_descent hℓ hg hne hclosed hconv hγ hσ_lt hloc hd0)

/-- One-step FBE sufficient decrease of `panocStep` under global `L`-smoothness. -/
theorem constrainedFBE_panocStep_le {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ_lt : σ < γ * (1 - γ * L) / 2) {u d : H}
    (hd0 : fixedPointResidual g U hne hclosed hconv γ u = 0 → d = 0) :
    constrainedFBE ℓ g U γ (panocStep ℓ g U hne hclosed hconv γ σ u d) ≤
      constrainedFBE ℓ g U γ u - σ * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
  panocSufficientDecrease_panocStepSize_of_exists
    (exists_panocBacktrackExp hL hne hclosed hconv hγ hσ_lt hd0)

/-- Generic stateful PANOC iterator tracking `(u_ν, s_ν) : H × S`, where `dir state u r` produces
a fast direction and `nextState state uOld rOld uNew rNew` updates the state. -/
noncomputable def panocStateIter {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) : ℕ → H × S
  | 0 => (u₀, s₀)
  | ν + 1 =>
    let cur := panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν
    let rOld := fixedPointResidual g U hne hclosed hconv γ cur.1
    let uNew := panocStep ℓ g U hne hclosed hconv γ σ cur.1 (dir cur.2 cur.1 rOld)
    (uNew, nextState cur.2 cur.1 rOld uNew (fixedPointResidual g U hne hclosed hconv γ uNew))

/-- Initial state of `PaperLib.Optimization.panocStateIter`. -/
@[simp, grind =]
theorem panocStateIter_zero {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ 0 = (u₀, s₀) := by rfl

/-- Successor step of `PaperLib.Optimization.panocStateIter`. -/
theorem panocStateIter_succ {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ (ν + 1) =
      let cur := panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν
      let rOld := fixedPointResidual g U hne hclosed hconv γ cur.1
      let uNew := panocStep ℓ g U hne hclosed hconv γ σ cur.1 (dir cur.2 cur.1 rOld)
      (uNew, nextState cur.2 cur.1 rOld uNew (fixedPointResidual g U hne hclosed hconv γ uNew))
        := by
  rfl

/-- Iterate sequence `u_ν` extracted from `PaperLib.Optimization.panocStateIter`. -/
noncomputable def panocIter {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) : H :=
  (panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν).1

/-- Definitional unfolding of `PaperLib.Optimization.panocIter`. -/
theorem panocIter_def {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    panocIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν =
      (panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν).1 := by rfl

/-- Initial iterate of `PaperLib.Optimization.panocIter`. -/
@[simp, grind =]
theorem panocIter_zero {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    panocIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ 0 = u₀ := by rfl

/-- Fast search direction sequence `d_ν` extracted from `PaperLib.Optimization.panocStateIter`. -/
noncomputable def panocDirIter {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) : H :=
  let cur := panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν
  dir cur.2 cur.1 (fixedPointResidual g U hne hclosed hconv γ cur.1)

/-- Definitional unfolding of `PaperLib.Optimization.panocDirIter`. -/
theorem panocDirIter_def {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    panocDirIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν =
      let cur := panocStateIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν
      dir cur.2 cur.1 (fixedPointResidual g U hne hclosed hconv γ cur.1) := by rfl

/-- Successor step of `PaperLib.Optimization.panocIter`. -/
theorem panocIter_succ {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (dir : S → H → H → H)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    panocIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ (ν + 1) =
      panocStep ℓ g U hne hclosed hconv γ σ
        (panocIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν)
        (panocDirIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν) := by rfl

/-- Predicate characterizing a fixed-parameter PANOC sequence `(u, d)`. -/
def IsPanocSeq (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ σ : ℝ) (u d : ℕ → H) : Prop :=
  (∀ ν : ℕ, u (ν + 1) = panocStep ℓ g U hne hclosed hconv γ σ (u ν) (d ν)) ∧
    (∀ ν : ℕ, fixedPointResidual g U hne hclosed hconv γ (u ν) = 0 → d ν = 0)

/-- Definitional equality for `PaperLib.Optimization.IsPanocSeq`. -/
lemma isPanocSeq_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ σ : ℝ) (u d : ℕ → H) :
    IsPanocSeq ℓ g U hne hclosed hconv γ σ u d =
      ((∀ ν : ℕ, u (ν + 1) = panocStep ℓ g U hne hclosed hconv γ σ (u ν) (d ν)) ∧
        (∀ ν : ℕ, fixedPointResidual g U hne hclosed hconv γ (u ν) = 0 → d ν = 0)) := by rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsPanocSeq`. -/
@[grind =]
lemma isPanocSeq_iff {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {γ σ : ℝ} {u d : ℕ → H} :
    IsPanocSeq ℓ g U hne hclosed hconv γ σ u d ↔
      (∀ ν : ℕ, u (ν + 1) = panocStep ℓ g U hne hclosed hconv γ σ (u ν) (d ν)) ∧
        (∀ ν : ℕ, fixedPointResidual g U hne hclosed hconv γ (u ν) = 0 → d ν = 0) :=
  Iff.rfl

/-- Every stateful PANOC run whose direction map vanishes at zero residual generates an
`IsPanocSeq`. -/
theorem isPanocSeq_panocStateIter {S : Type*} (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ)
    {dir : S → H → H → H} (hdir0 : ∀ s u, dir s u 0 = 0)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    IsPanocSeq ℓ g U hne hclosed hconv γ σ
      (panocIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀)
      (panocDirIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀) := by
  refine ⟨fun _ ↦ rfl, fun ν hr ↦ ?_⟩
  rw [panocDirIter_def]
  change dir _ _ (fixedPointResidual g U hne hclosed hconv γ
    (panocIter ℓ g U hne hclosed hconv γ σ dir nextState u₀ s₀ ν)) = 0
  rw [hr, hdir0]

end PanocLineSearch

/-! ### Global Convergence of PANOC -/

section PanocConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma partial_sum_le_of_succ_sub_le {φ a : ℕ → ℝ} {σ : ℝ}
    (hstep : ∀ ν : ℕ, φ (ν + 1) ≤ φ ν - σ * a ν) (N : ℕ) :
    σ * ∑ ν ∈ Finset.range N, a ν ≤ φ 0 - φ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep N]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma antitone_of_succ_sub_sq_le {φ : ℕ → ℝ} {r : ℕ → H} {σ : ℝ} (hσ : 0 < σ)
    (hstep : ∀ ν : ℕ, φ (ν + 1) ≤ φ ν - σ * ‖r ν‖ ^ 2) : Antitone φ :=
  antitone_nat_of_succ_le fun ν ↦ by
    have hnn : 0 ≤ σ * ‖r ν‖ ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
    linarith [hstep ν]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Square-summability of normed residuals `‖r ν‖ ^ 2` from a descent inequality
`φ (ν + 1) ≤ φ ν - σ * ‖r ν‖ ^ 2` with `0 < σ` and a uniform lower bound `M ≤ φ ν`. -/
theorem summable_norm_sq_of_lower_bound {φ : ℕ → ℝ} {r : ℕ → H} {σ M : ℝ} (hσ : 0 < σ)
    (hstep : ∀ ν : ℕ, φ (ν + 1) ≤ φ ν - σ * ‖r ν‖ ^ 2) (hM : ∀ ν : ℕ, M ≤ φ ν) :
    Summable (fun ν : ℕ ↦ ‖r ν‖ ^ 2) := by
  refine summable_of_sum_range_le (c := (φ 0 - M) / σ) (fun ν ↦ sq_nonneg _) fun N ↦ ?_
  rw [le_div_iff₀' hσ]; linarith [partial_sum_le_of_succ_sub_le hstep N, hM N]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Vanishing of norms `‖r ν‖ → 0` deduced from square-summability `Summable (fun ν ↦ ‖r ν‖ ^ 2)`.
-/
theorem tendsto_norm_zero_of_summable_sq {r : ℕ → H}
    (hsum : Summable (fun ν : ℕ ↦ ‖r ν‖ ^ 2)) : Tendsto (fun ν : ℕ ↦ ‖r ν‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun ν ↦ Real.sqrt_sq (norm_nonneg (r ν))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma mapClusterPt_of_tendsto_sub {x y : ℕ → H} {z : H}
    (hx : MapClusterPt z atTop x) (hdiff : Tendsto (fun ν : ℕ ↦ y ν - x ν) atTop (𝓝 0)) :
    MapClusterPt z atTop y := by
  obtain ⟨θ, hθ, hlim⟩ := subseq_tendsto_of_neBot hx
  have hy_sub : Tendsto (y ∘ θ) atTop (𝓝 z) := by
    have hadd := hlim.add (hdiff.comp hθ.tendsto_atTop)
    simpa only [Function.comp_def, add_sub_cancel, add_zero] using hadd
  exact hy_sub.mapClusterPt.of_comp hθ.tendsto_atTop

/-- Uniform lower bound on `ν ↦ constrainedFBE ℓ g U γ (u ν)` when `clusterSet u` is nonempty
along a monotone FBE descent sequence. -/
theorem fbe_lower_bound_of_clusterSet_nonempty {ℓ : H → ℝ} {g : H → H} (hℓ : Continuous ℓ)
    (hg : Continuous g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U)
    {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {u : ℕ → H}
    (hdec : ∀ ν : ℕ, constrainedFBE ℓ g U γ (u (ν + 1)) ≤
      constrainedFBE ℓ g U γ (u ν) - σ * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2)
    (hclust : (clusterSet u).Nonempty) :
    ∃ M : ℝ, ∀ ν : ℕ, M ≤ constrainedFBE ℓ g U γ (u ν) := by
  obtain ⟨uStar, huStar⟩ := hclust
  have hanti := antitone_of_succ_sub_sq_le (φ := fun ν ↦ constrainedFBE ℓ g U γ (u ν)) hσ hdec
  have hφ_clust := (mem_clusterSet_iff.1 huStar).map
    ((continuous_constrainedFBE hℓ hg hne hclosed hconv hγ).continuousAt) tendsto_map
  exact ⟨constrainedFBE ℓ g U γ uStar, fun ν ↦
    isClosed_Iic.mem_of_mapClusterPt hφ_clust (eventually_atTop.2 ⟨ν, fun n hn ↦ hanti hn⟩)⟩

/-- Uniform lower bound on `ν ↦ constrainedFBE ℓ g U γ (u ν)` when the projected-gradient sequence
`ν ↦ T_γ(u ν)` admits a cluster point. -/
theorem fbe_lower_bound_of_bar_clusterSet_nonempty {ℓ : H → ℝ} {g : H → H} (hℓ : Continuous ℓ)
    {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U)
    {γ σ : ℝ} (hσ : 0 < σ) {u : ℕ → H}
    (hdec : ∀ ν : ℕ, constrainedFBE ℓ g U γ (u (ν + 1)) ≤
      constrainedFBE ℓ g U γ (u ν) - σ * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2)
    (hlow : ∀ ν : ℕ, ℓ (projGradStep g U hne hclosed hconv γ (u ν)) ≤ constrainedFBE ℓ g U γ (u ν))
    (hclust : (clusterSet (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν))).Nonempty) :
    ∃ M : ℝ, ∀ ν : ℕ, M ≤ constrainedFBE ℓ g U γ (u ν) := by
  obtain ⟨barStar, hbarStar⟩ := hclust
  have hanti := antitone_of_succ_sub_sq_le (φ := fun ν ↦ constrainedFBE ℓ g U γ (u ν)) hσ hdec
  have hℓ_clust := (mem_clusterSet_iff.1 hbarStar).map hℓ.continuousAt tendsto_map
  exact ⟨ℓ barStar, fun ν ↦ isClosed_Iic.mem_of_mapClusterPt hℓ_clust
    (eventually_atTop.2 ⟨ν, fun n hn ↦ (hlow n).trans (hanti hn)⟩)⟩

/-- Core cluster-point criticality and cluster-set equality theorem for any sequence satisfying
FBE sufficient decrease and the lower sandwich inequality at fixed `γ > 0`. -/
theorem panoc_cluster_core {ℓ : H → ℝ} {g : H → H} (hℓ : Continuous ℓ) (hg : Continuous g)
    {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U)
    {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {u : ℕ → H}
    (hdec : ∀ ν : ℕ, constrainedFBE ℓ g U γ (u (ν + 1)) ≤
      constrainedFBE ℓ g U γ (u ν) - σ * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2)
    (hlow : ∀ ν : ℕ, ℓ (projGradStep g U hne hclosed hconv γ (u ν)) ≤
      constrainedFBE ℓ g U γ (u ν)) :
    (∀ uStar ∈ clusterSet u, IsGammaCritical g U hne hclosed hconv γ uStar) ∧
      clusterSet (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν)) = clusterSet u := by
  have hres_zero_of_u : ∀ uStar ∈ clusterSet u,
      Tendsto (fun ν : ℕ ↦ fixedPointResidual g U hne hclosed hconv γ (u ν)) atTop (𝓝 0) := by
    intro uStar huStar
    obtain ⟨M, hM⟩ := fbe_lower_bound_of_clusterSet_nonempty hℓ hg hne hclosed hconv hγ hσ hdec
      ⟨uStar, huStar⟩
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_norm_zero_of_summable_sq (summable_norm_sq_of_lower_bound hσ hdec hM))
  have hcrit : ∀ uStar ∈ clusterSet u, IsGammaCritical g U hne hclosed hconv γ uStar := by
    intro uStar huStar
    have hR_clust := (mem_clusterSet_iff.1 huStar).map
      ((continuous_fixedPointResidual hg hne hclosed hconv γ).continuousAt) tendsto_map
    exact (isGammaCritical_iff_fixedPointResidual_eq_zero hne hclosed hconv hγ.ne').2
      (eq_of_nhds_neBot (hR_clust.mono (hres_zero_of_u uStar huStar)))
  refine ⟨hcrit, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · obtain ⟨M, hM⟩ := fbe_lower_bound_of_bar_clusterSet_nonempty hℓ hne hclosed hconv hσ hdec hlow
      ⟨z, hz⟩
    have hres_lim : Tendsto (fun ν : ℕ ↦ fixedPointResidual g U hne hclosed hconv γ (u ν))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_norm_zero_of_summable_sq (summable_norm_sq_of_lower_bound hσ hdec hM))
    have h1 := (tendsto_const_nhds (x := γ)).smul hres_lim
    refine mapClusterPt_of_tendsto_sub (mem_clusterSet_iff.1 hz)
      ((by simpa [smul_zero] using h1 : Tendsto
        (fun ν : ℕ ↦ γ • fixedPointResidual g U hne hclosed hconv γ (u ν)) atTop (𝓝 0)).congr
        fun ν ↦ ?_)
    rw [projGradStep_eq_sub_smul_fixedPointResidual g hne hclosed hconv hγ.ne' (u ν)]
    rw [sub_sub_cancel]
  · have h1 := ((tendsto_const_nhds (x := γ)).smul (hres_zero_of_u z hz)).neg
    refine mapClusterPt_of_tendsto_sub (mem_clusterSet_iff.1 hz)
      ((by simpa [smul_zero, neg_zero] using h1 : Tendsto
        (fun ν : ℕ ↦ -(γ • fixedPointResidual g U hne hclosed hconv γ (u ν))) atTop (𝓝 0)).congr
        fun ν ↦ ?_)
    rw [projGradStep_eq_sub_smul_fixedPointResidual g hne hclosed hconv hγ.ne' (u ν)]; abel

private lemma constrainedFBE_succ_le_of_isPanocSeq {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) (ν : ℕ) :
    constrainedFBE ℓ g U γ (u (ν + 1)) ≤ constrainedFBE ℓ g U γ (u ν) -
      σ * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2 := by
  rw [hseq.1 ν]; exact constrainedFBE_panocStep_le hL hne hclosed hconv hγ hσ_lt (hseq.2 ν)

private lemma apply_projGradStep_le_constrainedFBE_of_lt {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    (u : H) : ℓ (projGradStep g U hne hclosed hconv γ u) ≤ constrainedFBE ℓ g U γ u := by
  have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
  have hnn : 0 ≤ (γ * (1 - γ * L) / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Monotonicity of the constrained FBE along any PANOC sequence: `ν ↦ φ_γ(u ν)` is nonincreasing.
-/
theorem antitone_constrainedFBE_of_isPanocSeq {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) :
    Antitone (fun ν : ℕ ↦ constrainedFBE ℓ g U γ (u ν)) :=
  antitone_of_succ_sub_sq_le hσ
    (constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq)

/-- Telescoping partial-sum bound along any PANOC sequence:
`σ * ∑ ν ∈ Finset.range N, ‖R_γ(u ν)‖ ^ 2 ≤ φ_γ(u 0) - φ_γ(u N)`. -/
theorem panoc_partial_sum_residual_sq_le {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) (N : ℕ) :
    σ * ∑ ν ∈ Finset.range N, ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2 ≤
      constrainedFBE ℓ g U γ (u 0) - constrainedFBE ℓ g U γ (u N) :=
  partial_sum_le_of_succ_sub_le (φ := fun ν ↦ constrainedFBE ℓ g U γ (u ν))
    (constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq) N

/-- Square-summability of fixed-point residuals along PANOC when `ℓ` is bounded below on `U`. -/
theorem summable_norm_residual_sq_of_bddBelow {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) (hbdd : BddBelow (ℓ '' U)) :
    Summable (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2) := by
  obtain ⟨M, hM⟩ := hbdd
  refine summable_norm_sq_of_lower_bound (φ := fun ν ↦ constrainedFBE ℓ g U γ (u ν)) hσ
    (constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq) (M := M) fun ν ↦ ?_
  exact (hM ⟨projGradStep g U hne hclosed hconv γ (u ν),
    projGradStep_mem g hne hclosed hconv γ (u ν), rfl⟩).trans
    (apply_projGradStep_le_constrainedFBE_of_lt hL hne hclosed hconv hγ hσ hσ_lt (u ν))

/-- Square-summability of fixed-point residuals along PANOC when `{u ν}` admits a cluster point. -/
theorem summable_norm_residual_sq_of_clusterSet_nonempty {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d)
    (hclust : (clusterSet u).Nonempty) :
    Summable (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2) := by
  have hdec := constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq
  obtain ⟨M, hM⟩ := fbe_lower_bound_of_clusterSet_nonempty hL.continuous hL.continuous_grad hne
    hclosed hconv hγ hσ hdec hclust
  exact summable_norm_sq_of_lower_bound hσ hdec hM

/-- Square-summability of fixed-point residuals along PANOC when `{T_γ(u ν)}` admits a cluster
point. -/
theorem summable_norm_residual_sq_of_bar_clusterSet_nonempty {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d)
    (hclust : (clusterSet (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν))).Nonempty) :
    Summable (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2) := by
  have hdec := constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq
  obtain ⟨M, hM⟩ := fbe_lower_bound_of_bar_clusterSet_nonempty hL.continuous hne hclosed hconv hσ
    hdec (fun ν ↦ apply_projGradStep_le_constrainedFBE_of_lt hL hne hclosed hconv hγ hσ hσ_lt (u ν))
    hclust
  exact summable_norm_sq_of_lower_bound hσ hdec hM

/-- Fixed-point residuals vanish along PANOC when `ℓ` is bounded below on `U`. -/
theorem tendsto_norm_residual_zero_of_bddBelow {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) (hbdd : BddBelow (ℓ '' U)) :
    Tendsto (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (summable_norm_residual_sq_of_bddBelow hL hne hclosed hconv hγ hσ hσ_lt hseq hbdd)

/-- Fixed-point residuals vanish along PANOC when `{u ν}` admits a cluster point. -/
theorem tendsto_norm_residual_zero_of_clusterSet_nonempty {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d)
    (hclust : (clusterSet u).Nonempty) :
    Tendsto (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (summable_norm_residual_sq_of_clusterSet_nonempty hL hne hclosed hconv hγ hσ hσ_lt hseq hclust)

/-- Fixed-point residuals vanish along PANOC when `{T_γ(u ν)}` admits a cluster point. -/
theorem tendsto_norm_residual_zero_of_bar_clusterSet_nonempty {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d)
    (hclust : (clusterSet (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν))).Nonempty) :
    Tendsto (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (summable_norm_residual_sq_of_bar_clusterSet_nonempty hL hne hclosed hconv hγ hσ hσ_lt hseq
      hclust)

/-- Unconditional cluster-point criticality for PANOC iterates. -/
theorem isGammaCritical_of_mem_clusterSet_panoc {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) {uStar : H}
    (hclust : uStar ∈ clusterSet u) :
    IsGammaCritical g U hne hclosed hconv γ uStar :=
  (panoc_cluster_core hL.continuous hL.continuous_grad hne hclosed hconv hγ hσ
    (constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq)
    (fun ν ↦ apply_projGradStep_le_constrainedFBE_of_lt hL hne hclosed hconv hγ hσ hσ_lt
      (u ν))).1 uStar hclust

/-- Equality of cluster-point sets for PANOC: `clusterSet (T_γ ∘ u) = clusterSet u`. -/
theorem clusterSet_panoc_bar_eq_clusterSet {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) :
    clusterSet (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν)) = clusterSet u :=
  (panoc_cluster_core hL.continuous hL.continuous_grad hne hclosed hconv hγ hσ
    (constrainedFBE_succ_le_of_isPanocSeq hL hne hclosed hconv hγ hσ_lt hseq)
    (fun ν ↦ apply_projGradStep_le_constrainedFBE_of_lt hL hne hclosed hconv hγ hσ hσ_lt (u ν))).2

/-- Unconditional cluster-point criticality for projected PANOC iterates. -/
theorem isGammaCritical_of_mem_clusterSet_panoc_bar {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) {barStar : H}
    (hclust : barStar ∈ clusterSet (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν))) :
    IsGammaCritical g U hne hclosed hconv γ barStar := by
  rw [clusterSet_panoc_bar_eq_clusterSet hL hne hclosed hconv hγ hσ hσ_lt hseq] at hclust
  exact isGammaCritical_of_mem_clusterSet_panoc hL hne hclosed hconv hγ hσ hσ_lt hseq hclust

end PanocConvergence

/-! ### Coordinate `ℓ_∞` Residual Stopping Criterion and Finite Termination -/

section InfNormStopping

/-- Coordinate `ℓ_∞` norm `‖v‖_∞ = ‖WithLp.toLp ⊤ v.ofLp‖` of a finite `L²` product vector
`v : PiLp 2 β`. -/
noncomputable def piLpInfNorm {ι : Type*} [Fintype ι] {β : ι → Type*}
    [(i : ι) → SeminormedAddCommGroup (β i)] (v : PiLp 2 β) : ℝ :=
  ‖WithLp.toLp ⊤ v.ofLp‖

/-- Definitional unfolding of `PaperLib.Optimization.piLpInfNorm`. -/
theorem piLpInfNorm_def {ι : Type*} [Fintype ι] {β : ι → Type*}
    [(i : ι) → SeminormedAddCommGroup (β i)] (v : PiLp 2 β) :
    piLpInfNorm v = ‖WithLp.toLp ⊤ v.ofLp‖ := by rfl

/-- Supremum formula for `PaperLib.Optimization.piLpInfNorm`. -/
theorem piLpInfNorm_eq_iSup {ι : Type*} [Fintype ι] {β : ι → Type*}
    [(i : ι) → SeminormedAddCommGroup (β i)] (v : PiLp 2 β) :
    piLpInfNorm v = ⨆ i : ι, ‖v.ofLp i‖ :=
  PiLp.norm_eq_ciSup _

/-- Nonnegativity of `PaperLib.Optimization.piLpInfNorm`. -/
theorem piLpInfNorm_nonneg {ι : Type*} [Fintype ι] {β : ι → Type*}
    [(i : ι) → SeminormedAddCommGroup (β i)] (v : PiLp 2 β) :
    0 ≤ piLpInfNorm v := by
  rw [piLpInfNorm_def]
  exact norm_nonneg _

/-- Coordinate bound `‖v.ofLp i‖ ≤ piLpInfNorm v`. -/
theorem norm_apply_le_piLpInfNorm {ι : Type*} [Fintype ι] {β : ι → Type*}
    [(i : ι) → SeminormedAddCommGroup (β i)] (v : PiLp 2 β) (i : ι) :
    ‖v.ofLp i‖ ≤ piLpInfNorm v := by
  rw [piLpInfNorm_eq_iSup]
  exact le_ciSup ((Set.finite_range fun j : ι ↦ ‖v.ofLp j‖).bddAbove) i

/-- Euclidean dominance bound: `piLpInfNorm v ≤ ‖v‖` on every finite `PiLp 2` space. -/
theorem piLpInfNorm_le_norm {ι : Type*} [Fintype ι] {β : ι → Type*}
    [(i : ι) → SeminormedAddCommGroup (β i)] (v : PiLp 2 β) :
    piLpInfNorm v ≤ ‖v‖ := by
  rw [piLpInfNorm_eq_iSup]
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [norm_nonneg]
  · exact ciSup_le fun i ↦ PiLp.norm_apply_le v i

/-- Finite termination of the `ℓ_∞` residual stopping criterion (`‖R_γ(u ν)‖_∞ ≤ ε`) for
fixed-parameter PANOC on finite `PiLp 2` spaces (including `EuclideanSpace ℝ (Fin n)`). -/
theorem exists_piLpInfNorm_fixedPointResidual_le_of_bddBelow {ι : Type*} [Fintype ι]
    {β : ι → Type*} [(i : ι) → NormedAddCommGroup (β i)]
    [(i : ι) → InnerProductSpace ℝ (β i)] [(i : ι) → CompleteSpace (β i)]
    {L : ℝ} {ℓ : PiLp 2 β → ℝ} {g : PiLp 2 β → PiLp 2 β}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set (PiLp 2 β)} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hσ_lt : σ < γ * (1 - γ * L) / 2) {u d : ℕ → PiLp 2 β}
    (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) (hbdd : BddBelow (ℓ '' U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℕ, piLpInfNorm (fixedPointResidual g U hne hclosed hconv γ (u ν)) ≤ ε := by
  have htend := tendsto_norm_residual_zero_of_bddBelow hL hne hclosed hconv hγ hσ hσ_lt hseq hbdd
  obtain ⟨ν, hν⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  exact ⟨ν, (piLpInfNorm_le_norm _).trans (le_of_lt hν)⟩

/-- Scalar coordinate `ℓ_∞` norm `max_{k, i} |u_{k,i}|` on a stacked finite-dimensional control
space `WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))`. -/
noncomputable def stackedControlInfNorm {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) : ℝ :=
  ‖WithLp.toLp (⊤ : ENNReal) fun k : Fin N ↦ WithLp.toLp (⊤ : ENNReal) (u.ofLp k).ofLp‖

/-- Definitional unfolding of `PaperLib.Optimization.stackedControlInfNorm`. -/
theorem stackedControlInfNorm_def {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) :
    stackedControlInfNorm u =
      ‖WithLp.toLp (⊤ : ENNReal) fun k : Fin N ↦ WithLp.toLp (⊤ : ENNReal) (u.ofLp k).ofLp‖ := by
  rfl

/-- Iterated supremum formula `⨆ k, ⨆ i, |(u_k)_i|` for
`PaperLib.Optimization.stackedControlInfNorm`. -/
theorem stackedControlInfNorm_eq_iSup {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) :
    stackedControlInfNorm u = ⨆ k : Fin N, ⨆ i : Fin n_u, |(u.ofLp k).ofLp i| := by
  simp only [stackedControlInfNorm_def, PiLp.norm_eq_ciSup]
  rfl

/-- Nonnegativity of `PaperLib.Optimization.stackedControlInfNorm`. -/
theorem stackedControlInfNorm_nonneg {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) :
    0 ≤ stackedControlInfNorm u := by
  rw [stackedControlInfNorm_def]
  exact norm_nonneg _

/-- Coordinate bound `|(u_k)_i| ≤ stackedControlInfNorm u`. -/
theorem abs_apply_le_stackedControlInfNorm {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) (k : Fin N) (i : Fin n_u) :
    |(u.ofLp k).ofLp i| ≤ stackedControlInfNorm u := by
  rw [stackedControlInfNorm_eq_iSup]
  have h1 : |(u.ofLp k).ofLp i| ≤ ⨆ j : Fin n_u, |(u.ofLp k).ofLp j| :=
    le_ciSup (Set.finite_range fun j : Fin n_u ↦ |(u.ofLp k).ofLp j|).bddAbove i
  exact h1.trans (le_ciSup
    (Set.finite_range fun m : Fin N ↦ ⨆ j : Fin n_u, |(u.ofLp m).ofLp j|).bddAbove k)

/-- Euclidean dominance bound: `stackedControlInfNorm u ≤ ‖u‖`. -/
theorem stackedControlInfNorm_le_norm {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) :
    stackedControlInfNorm u ≤ ‖u‖ := by
  rw [stackedControlInfNorm_def, PiLp.norm_eq_ciSup]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [norm_nonneg]
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    exact ciSup_le fun k ↦ (piLpInfNorm_le_norm (u.ofLp k)).trans (PiLp.norm_apply_le u k)

/-- Finite termination of the scalar coordinate `ℓ_∞` residual stopping criterion
`stackedControlInfNorm (R_γ(u ν)) ≤ ε` for fixed-parameter PANOC on stacked Euclidean control
spaces `WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))`. -/
theorem exists_stackedControlInfNorm_fixedPointResidual_le_of_bddBelow {N n_u : ℕ}
    {L : ℝ} {ℓ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) → ℝ}
    {g : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))}
    (hL : TauCeti.HasLipschitzGrad L ℓ g)
    {U : Set (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))}
    (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) (hbdd : BddBelow (ℓ '' U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℕ, stackedControlInfNorm (fixedPointResidual g U hne hclosed hconv γ (u ν)) ≤ ε := by
  have htend := tendsto_norm_residual_zero_of_bddBelow hL hne hclosed hconv hγ hσ hσ_lt hseq hbdd
  obtain ⟨ν, hν⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  exact ⟨ν, (stackedControlInfNorm_le_norm _).trans (le_of_lt hν)⟩

end InfNormStopping

/-! ### Eventual Acceptance of Unit Fast Steps (No Maratos Effect) -/

section PanocFastSteps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Eventual acceptance of unit fast steps (no Maratos effect)**: if a PANOC sequence `u`
converges to a local minimizer `uStar ∈ U` of `ℓ` on `U` and the fast directions satisfy
`‖u ν + d ν - uStar‖ = o(‖R_γ(u ν)‖)`, then eventually `panocStepSize = 1` and
`u (ν + 1) = u ν + d ν`. -/
theorem eventually_panocStep_eq_add_dir {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    {u d : ℕ → H} (hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d) {uStar : H}
    (hu_lim : Tendsto u atTop (𝓝 uStar)) (huStar : uStar ∈ U) (hloc : IsLocalMinOn ℓ U uStar)
    (hsuper : ∀ ε > 0, ∀ᶠ ν in atTop,
      ‖u ν + d ν - uStar‖ ≤ ε * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖) :
    ∀ᶠ ν in atTop,
      panocStepSize ℓ g U hne hclosed hconv γ σ (u ν) (d ν) = 1 ∧ u (ν + 1) = u ν + d ν := by
  have hcrit : IsGammaCritical g U hne hclosed hconv γ uStar :=
    isGammaCritical_of_mem_clusterSet_panoc hL hne hclosed hconv hγ hσ hσ_lt hseq
      (mem_clusterSet_iff.2 hu_lim.mapClusterPt)
  have hbar_tendsto : Tendsto (fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν))
      atTop (𝓝[U] uStar) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun ν ↦ projGradStep_mem g hne hclosed hconv γ (u ν)⟩
    have hcont := (continuous_projGradStep hL.continuous_grad hne hclosed hconv γ).continuousAt
      (x := uStar)
    have hcomp : Tendsto (projGradStep g U hne hclosed hconv γ ∘ u) atTop
        (𝓝 (projGradStep g U hne hclosed hconv γ uStar)) := hcont.tendsto.comp hu_lim
    simpa only [Function.comp_def, isGammaCritical_iff.1 hcrit] using hcomp
  have hev_min : ∀ᶠ ν in atTop, ℓ uStar ≤ ℓ (projGradStep g U hne hclosed hconv γ (u ν)) :=
    hbar_tendsto.eventually hloc
  let c : ℝ := γ * (1 - γ * L) / 2 - σ
  have hc_pos : 0 < c := sub_pos.2 hσ_lt
  have h1gL_pos : 0 < 1 + γ * L := by have := hL.nonneg; positivity
  let ε : ℝ := Real.sqrt (2 * γ * c / (1 + γ * L))
  have hε_pos : 0 < ε := Real.sqrt_pos.2 (div_pos (by positivity) h1gL_pos)
  have hε_sq : ((1 + γ * L) / (2 * γ)) * ε ^ 2 = c := by
    have hsq : ε ^ 2 = 2 * γ * c / (1 + γ * L) := Real.sq_sqrt (by positivity)
    rw [hsq]; field_simp [hγ.ne', h1gL_pos.ne']
  filter_upwards [hev_min, hsuper ε hε_pos] with ν hmin hdir
  have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ (u ν)
  have hup := constrainedFBE_sub_le_of_mem hL hne hclosed hconv hγ huStar (u ν + d ν)
  have hdir_sq : ‖u ν + d ν - uStar‖ ^ 2 ≤
      ε ^ 2 * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hdir 2
    rwa [mul_pow] at hpow
  have hmul : ((1 + γ * L) / (2 * γ)) * ‖u ν + d ν - uStar‖ ^ 2 ≤
      c * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2 := by
    calc ((1 + γ * L) / (2 * γ)) * ‖u ν + d ν - uStar‖ ^ 2
        ≤ ((1 + γ * L) / (2 * γ)) *
            (ε ^ 2 * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdir_sq (by positivity)
      _ = (((1 + γ * L) / (2 * γ)) * ε ^ 2) *
            ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2 := by ring
      _ = c * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2 := by rw [hε_sq]
  have hdec1 : PanocSufficientDecrease ℓ g U hne hclosed hconv γ σ (u ν) (d ν) 1 := by
    rw [panocSufficientDecrease_iff, panocTrialPoint_one]
    dsimp only [c] at hmul; linarith
  exact ⟨panocStepSize_eq_one_of_decrease hdec1,
    by rw [hseq.1 ν, panocStep_eq_add_of_decrease hdec1]⟩

end PanocFastSteps

/-! ### Nontrivial Concrete Witness -/

section Witnesses

/-- Safeguarded 1D secant fast direction `d = -(h * r)` using inverse-curvature state `h : ℝ`. -/
def panocSecantDir (h _u r : ℝ) : ℝ := -(h * r)

/-- Definitional unfolding of `PaperLib.Optimization.panocSecantDir`. -/
theorem panocSecantDir_def (h u r : ℝ) : panocSecantDir h u r = -(h * r) := by rfl

/-- Zero-residual vanishing of `PaperLib.Optimization.panocSecantDir`. -/
@[simp, grind =]
theorem panocSecantDir_zero (h u : ℝ) : panocSecantDir h u 0 = 0 := by
  rw [panocSecantDir_def, mul_zero, neg_zero]

/-- Safeguarded 1D secant state update replacing `h` by `(uNew - uOld) / (rNew - rOld)` when
`(uNew - uOld) * (rNew - rOld) > 0`. -/
noncomputable def panocSecantNextState (h uOld rOld uNew rNew : ℝ) : ℝ := by
  classical
  exact if 0 < (uNew - uOld) * (rNew - rOld) then (uNew - uOld) / (rNew - rOld) else h

/-- Definitional unfolding of `PaperLib.Optimization.panocSecantNextState`. -/
theorem panocSecantNextState_def (h uOld rOld uNew rNew : ℝ) :
    panocSecantNextState h uOld rOld uNew rNew =
      if 0 < (uNew - uOld) * (rNew - rOld) then (uNew - uOld) / (rNew - rOld) else h := by
  classical
  unfold panocSecantNextState
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Nontrivial fixed-parameter PANOC witness on `ℓ(u) = Real.sin (2 * u)` over `U = [0, 2]` with
`L = 4`, `γ = 3 / 20`, `σ = 1 / 100`, initial iterate `u₀ = 1`, and a 1D safeguarded secant state.
-/
private theorem panoc_sin_two_mul_witness :
    let ℓ : ℝ → ℝ := fun u ↦ Real.sin (2 * u)
    let g : ℝ → ℝ := fun u ↦ 2 * Real.cos (2 * u)
    let U : Set ℝ := Set.Icc (0 : ℝ) 2
    let hne : U.Nonempty := ⟨0, Set.left_mem_Icc.2 (by norm_num)⟩
    let u := panocIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (1 / 100)
      panocSecantDir panocSecantNextState 1 1
    let d := panocDirIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (1 / 100)
      panocSecantDir panocSecantNextState 1 1
    IsPanocSeq ℓ g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (1 / 100) u d ∧
      BddBelow (ℓ '' U) ∧
      Summable (fun ν : ℕ ↦
        ‖fixedPointResidual g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (u ν)‖ ^ 2) ∧
      Tendsto (fun ν : ℕ ↦
        ‖fixedPointResidual g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (u ν)‖) atTop (𝓝 0) ∧
      (clusterSet u).Nonempty ∧
      ∀ uStar ∈ clusterSet u,
        IsGammaCritical g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) uStar := by
  let ℓ : ℝ → ℝ := fun u ↦ Real.sin (2 * u)
  let g : ℝ → ℝ := fun u ↦ 2 * Real.cos (2 * u)
  let U : Set ℝ := Set.Icc (0 : ℝ) 2
  let hne : U.Nonempty := ⟨0, Set.left_mem_Icc.2 (by norm_num)⟩
  let u := panocIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (1 / 100)
    panocSecantDir panocSecantNextState 1 1
  let d := panocDirIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (1 / 100)
    panocSecantDir panocSecantNextState 1 1
  have hseq := isPanocSeq_panocStateIter ℓ g hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (1 / 100)
    panocSecantDir_zero panocSecantNextState 1 1
  have hbdd : BddBelow (ℓ '' U) :=
    ⟨-1, by rintro _ ⟨x, _, rfl⟩; exact Real.neg_one_le_sin (2 * x)⟩
  have hbar_ne : (clusterSet (fun ν : ℕ ↦
      projGradStep g U hne isClosed_Icc (convex_Icc 0 2) (3 / 20) (u ν))).Nonempty :=
    clusterSet_nonempty_of_isCompact isCompact_Icc
      (Eventually.of_forall fun ν ↦ projGradStep_mem g hne isClosed_Icc (convex_Icc 0 2) _ _)
  have hu_ne : (clusterSet u).Nonempty := by
    rwa [← clusterSet_panoc_bar_eq_clusterSet hasLipschitzGrad_sin_two_mul hne isClosed_Icc
      (convex_Icc 0 2) (by norm_num) (by norm_num) (by norm_num) hseq]
  exact ⟨hseq, hbdd,
    summable_norm_residual_sq_of_bddBelow hasLipschitzGrad_sin_two_mul hne isClosed_Icc
      (convex_Icc 0 2) (by norm_num) (by norm_num) (by norm_num) hseq hbdd,
    tendsto_norm_residual_zero_of_bddBelow hasLipschitzGrad_sin_two_mul hne isClosed_Icc
      (convex_Icc 0 2) (by norm_num) (by norm_num) (by norm_num) hseq hbdd,
    hu_ne, fun uStar huStar ↦ isGammaCritical_of_mem_clusterSet_panoc hasLipschitzGrad_sin_two_mul
      hne isClosed_Icc (convex_Icc 0 2) (by norm_num) (by norm_num) (by norm_num) hseq huStar⟩

end Witnesses

end PaperLib.Optimization
