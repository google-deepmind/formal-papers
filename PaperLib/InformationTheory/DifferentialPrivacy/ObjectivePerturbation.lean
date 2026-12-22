/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Objective Perturbation for Pure Differential Privacy

Chaudhuri–Monteleoni–Sarwate objective perturbation for pure $(\varepsilon, 0)$-differential
privacy on `EuclideanSpace ℝ ι`: strongly convex regularized perturbed objectives with unique
global minimizers, global $C^1$ gradient diffeomorphisms, exact Euclidean Laplace Jacobian
pushforward densities, rank-$k$ symmetric positive semidefinite determinant ratio bounds,
$(\varepsilon, 0)$-differential privacy guarantees, and `Fin 2` positive and sharpness witnesses.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `InformationTheory.regPerturbObj`: regularized linearly perturbed objective
  $f(\theta) + \frac{\gamma}{2}\|\theta\|^2 + \langle w, \theta \rangle$.
* `InformationTheory.objPerturbMinimizer`: canonical global minimizer selector for
  `regPerturbObj f γ w` (totalized to `0` when no global minimizer exists).
* `InformationTheory.objPerturbNoise`: inverse output-to-noise map
  $T_{f, \gamma}(\theta) = -(\nabla f(\theta) + \gamma \theta)$.
* `InformationTheory.objPerturbEquiv`, `InformationTheory.objPerturbDiffeomorph`: global bijection
  and global $C^1$ diffeomorphism `ContDiffDiffeomorph ℝ 1 E E` between `objPerturbNoise f γ` and
  `objPerturbMinimizer f γ`.
* `InformationTheory.quadWitnessObj`: `Fin 2` quadratic witness objective
  $q_y(\theta) = \frac{1}{2}(\theta_0 - y)^2$.

## Main results

* `InformationTheory.strongConvexOn_univ_regPerturbObj`,
  `InformationTheory.isMinOn_univ_regPerturbObj_iff`,
  `InformationTheory.existsUnique_isMinOn_univ_regPerturbObj`,
  `InformationTheory.coercive_neg_fderiv_objPerturbNoise`,
  `InformationTheory.posDef_hessianMatrix_add_smul`,
  `InformationTheory.le_eigenvalues_hessianMatrix_add_smul`: strong convexity, unique global
  minimization, $(1/\gamma)$-Lipschitz continuity, $C^1$ diffeomorphism, coercivity, and Hessian
  spectral lower bounds.
* `InformationTheory.laplacePiMeasure_eq_withDensity`,
  `InformationTheory.laplaceEuclideanMeasure_eq_withDensity`,
  `InformationTheory.map_symm_laplaceEuclideanMeasure_apply`,
  `InformationTheory.map_objPerturbMinimizer_laplaceEuclideanMeasure_apply`: Lebesgue density and
  Jacobian change-of-variables pushforward formulas for Laplace noise.
* `InformationTheory.det_add_sum_rankOne_finset_le`, `InformationTheory.det_add_sum_rankOne_le`,
  `InformationTheory.det_add_sum_rankOne_ratio_le`,
  `InformationTheory.det_fderiv_add_smul_eq_det_hessianMatrix`,
  `InformationTheory.isApproxIndistinguishable_objPerturb`,
  `InformationTheory.isDifferentiallyPrivate_objPerturb`,
  `InformationTheory.isApproxIndistinguishable_objPerturb_of_hessianRankOne`: rank-$k$ symmetric
  PSD determinant ratio bounds and pure $(\varepsilon, 0)$-differential privacy of objective
  perturbation.
* `InformationTheory.isDifferentiallyPrivate_bool_quadWitnessObj`,
  `InformationTheory.not_isDifferentiallyPrivate_bool_quadWitnessObj_small_lam`,
  `InformationTheory.not_exists_isMinOn_quadWitnessObj_zero`,
  `InformationTheory.not_existsUnique_isMinOn_quadWitnessObj_zero`: positive privacy and noise/
  regularization sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* K. Chaudhuri, C. Monteleoni, and A. D. Sarwate, *Differentially private empirical risk
  minimization*, Journal of Machine Learning Research **12** (2011), 1069–1109, `Zbl 1280.62073`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, ISBN `978-0-521-83378-3`.
* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and
  Trends in Theoretical Computer Science **9** (2014), no. 3–4, 211–407,
  `doi:10.1561/0400000042`.
* T. Tony Cai, Abhinav Chakraborty, Yichen Wang, *Optimal Differentially Private Ranking from
  Pairwise Comparisons*, arXiv:2507.09388 (2025) (source licensed under CC BY 4.0).

## Tags

differential privacy, objective perturbation, empirical risk minimization, strong convexity,
Jacobian determinant, Laplace mechanism
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Matrix Topology

namespace InformationTheory

/-! ### 1. Regularized perturbed objective, unique minimizer, and gradient diffeomorphism -/
section RegularizedMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regularized perturbed objective `f(θ) + (γ / 2) * ‖θ‖ ^ 2 + ⟪w, θ⟫_ℝ`. -/
@[expose] noncomputable def regPerturbObj (f : E → ℝ) (γ : ℝ) (w θ : E) : ℝ :=
  f θ + (γ / 2) * ‖θ‖ ^ 2 + inner ℝ w θ

/-- Unfolding formula for `InformationTheory.regPerturbObj`. -/
lemma regPerturbObj_def (f : E → ℝ) (γ : ℝ) (w θ : E) :
    regPerturbObj f γ w θ = f θ + (γ / 2) * ‖θ‖ ^ 2 + inner ℝ w θ := rfl

/-- Canonical global minimizer selector for `regPerturbObj f γ w` (`0` if none exists). -/
@[expose] noncomputable def objPerturbMinimizer (f : E → ℝ) (γ : ℝ) (w : E) : E := by
  classical
  exact if h : ∃ θ : E, IsMinOn (regPerturbObj f γ w) Set.univ θ then Classical.choose h else 0

/-- Unfolding formula for `InformationTheory.objPerturbMinimizer`. -/
lemma objPerturbMinimizer_def (f : E → ℝ) (γ : ℝ) (w : E) :
    objPerturbMinimizer f γ w = by
      classical
      exact if h : ∃ θ : E, IsMinOn (regPerturbObj f γ w) Set.univ θ then Classical.choose h
        else 0 := rfl

/-- Inverse output-to-noise map `T(θ) = -(∇ f(θ) + γ • θ)`. -/
@[expose] noncomputable def objPerturbNoise [CompleteSpace E] (f : E → ℝ) (γ : ℝ) (θ : E) : E :=
  -(gradient f θ + γ • θ)

/-- Unfolding formula for `InformationTheory.objPerturbNoise`. -/
lemma objPerturbNoise_def [CompleteSpace E] (f : E → ℝ) (γ : ℝ) (θ : E) :
    objPerturbNoise f γ θ = -(gradient f θ + γ • θ) := rfl

/-- If `f` is convex on `Set.univ`, then `regPerturbObj f γ w` is `γ`-strongly convex. -/
theorem strongConvexOn_univ_regPerturbObj {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (γ : ℝ)
    (w : E) : StrongConvexOn Set.univ γ (regPerturbObj f γ w) := by
  rw [strongConvexOn_iff_convex, show (fun θ : E ↦ regPerturbObj f γ w θ - γ / 2 * ‖θ‖ ^ 2) =
      fun θ : E ↦ f θ + inner ℝ w θ by
    ext θ
    simp only [regPerturbObj_def]
    ring]
  exact hf.add (((innerSL ℝ w : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).convexOn convex_univ)

private lemma hasGradientAt_add_fun [CompleteSpace E] {f g : E → ℝ} {f' g' θ : E}
    (hf : HasGradientAt f f' θ) (hg : HasGradientAt g g' θ) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

section CompleteMinimizer

variable [CompleteSpace E]

/-- Exact Hilbert-space gradient of `regPerturbObj f γ w` at any differentiable point of `f`. -/
theorem hasGradientAt_regPerturbObj {f : E → ℝ} {γ : ℝ} {w θ : E} (hf : DifferentiableAt ℝ f θ) :
    HasGradientAt (regPerturbObj f γ w) (gradient f θ + γ • θ + w) θ :=
  hasGradientAt_add_fun (hasGradientAt_add_fun hf.hasGradientAt
    (by simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add γ 0 θ))
    (by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ w).hasFDerivAt.congr_fderiv (by ext v; simp))

/-- First-order stationarity characterization for `regPerturbObj f γ w` (`0 ≤ γ`). -/
theorem isMinOn_univ_regPerturbObj_iff {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ}
    (hγ : 0 ≤ γ) {w θ : E} (hf_diff : DifferentiableAt ℝ f θ) :
    IsMinOn (regPerturbObj f γ w) Set.univ θ ↔ objPerturbNoise f γ θ = w := by
  have hgrad := hasGradientAt_regPerturbObj (γ := γ) (w := w) hf_diff
  rw [← show gradient f θ + γ • θ + w = 0 ↔ objPerturbNoise f γ θ = w from by
    rw [objPerturbNoise_def]
    exact ⟨fun h ↦ by rw [eq_neg_of_add_eq_zero_left h, neg_neg], fun h ↦ by rw [← h]; abel⟩]
  refine ⟨fun hmin ↦ (InnerProductSpace.toDual ℝ E).injective (by
      simpa only [map_zero] using (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
        hgrad.hasFDerivAt), fun hzero ↦ isMinOn_iff.mpr fun z _ ↦ ?_⟩
  have htan := (strongConvexOn_univ_regPerturbObj hf_conv γ w).add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ θ) (Set.mem_univ z) hgrad.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply, hzero, inner_zero_left, add_zero] at htan
  linarith only [htan, show (0 : ℝ) ≤ γ / 2 * ‖z - θ‖ ^ 2 by positivity]

end CompleteMinimizer

section FiniteDimMinimizer

variable [FiniteDimensional ℝ E]

/-- Unique global minimization of `regPerturbObj f γ w` on finite-dimensional `E` for `0 < γ`. -/
theorem existsUnique_isMinOn_univ_regPerturbObj {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (w : E) :
    ∃! θStar : E, IsMinOn (regPerturbObj f γ w) Set.univ θStar := by
  have hstrong := strongConvexOn_univ_regPerturbObj hf_conv γ w
  -- Step 1: Coercivity outside the closed ball of radius `R = 2 * ‖g0‖ / γ + 1`.
  let g0 : E := gradient f 0 + γ • (0 : E) + w
  let R : ℝ := 2 * ‖g0‖ / γ + 1
  have hR_pos : 0 < R := by positivity
  have hcoerc : ∀ θ : E, R < ‖θ‖ → regPerturbObj f γ w 0 < regPerturbObj f γ w θ := fun θ hθ ↦ by
    have htan := hstrong.add_add_le_of_hasFDerivWithinAt (Set.mem_univ (0 : E)) (Set.mem_univ θ)
      (hasGradientAt_regPerturbObj (γ := γ) (w := w) (hf_diff 0)).hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, sub_zero] at htan
    have h1 : 2 * ‖g0‖ < ‖θ‖ * γ := (div_lt_iff₀ hγ).mp (by linarith only [hθ])
    have hθ_pos : 0 < ‖θ‖ := hR_pos.trans hθ
    linarith only [htan, (abs_le.mp (abs_real_inner_le_norm g0 θ)).1,
      show 0 < γ / 2 * ‖θ‖ ^ 2 - ‖g0‖ * ‖θ‖ by nlinarith]
  -- Step 2: Compactness on `closedBall 0 R` yields a global minimizer `θStar`.
  obtain ⟨θStar, _, hθStar_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ ((hf_diff.continuous.add
      (continuous_const.mul (continuous_norm.pow 2))).add (innerSL ℝ w).continuous).continuousOn
  have hmin : IsMinOn (regPerturbObj f γ w) Set.univ θStar := isMinOn_iff.mpr fun θ _ ↦ by
    by_cases hball : θ ∈ Metric.closedBall (0 : E) R
    · exact isMinOn_iff.mp hθStar_min θ hball
    · exact (isMinOn_iff.mp hθStar_min 0 (Metric.mem_closedBall_self hR_pos.le)).trans
        (hcoerc θ (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)).le
  -- Step 3: Strict convexity (`γ > 0`) forces uniqueness.
  refine ⟨θStar, hmin, fun θ hθ ↦ ?_⟩
  by_contra hne
  have hstrict := (hstrong.strictConvexOn hγ).2 (Set.mem_univ θ) (Set.mem_univ θStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 := isMinOn_iff.mp hmin ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • θStar) (Set.mem_univ _)
  simp only [smul_eq_mul] at hstrict hle1
  linarith only [hstrict, hle1, isMinOn_iff.mp hmin θ (Set.mem_univ _),
    isMinOn_iff.mp hθ θStar (Set.mem_univ _)]

/-- `objPerturbMinimizer f γ w` globally minimizes `regPerturbObj f γ w` when `0 < γ`. -/
theorem isMinOn_objPerturbMinimizer {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (w : E) :
    IsMinOn (regPerturbObj f γ w) Set.univ (objPerturbMinimizer f γ w) := by
  classical
  have hex : ∃ θ : E, IsMinOn (regPerturbObj f γ w) Set.univ θ :=
    let ⟨θStar, hθStar, _⟩ := existsUnique_isMinOn_univ_regPerturbObj hf_conv hf_diff hγ w
    ⟨θStar, hθStar⟩
  rw [show objPerturbMinimizer f γ w = Classical.choose hex by
    rw [objPerturbMinimizer_def]
    split_ifs
    rfl]
  exact Classical.choose_spec hex

/-- Characterization of `objPerturbMinimizer f γ w` via first-order stationarity. -/
theorem objPerturbMinimizer_eq_iff {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (w θ : E) :
    objPerturbMinimizer f γ w = θ ↔ objPerturbNoise f γ θ = w := by
  have hmin := isMinOn_objPerturbMinimizer hf_conv hf_diff hγ w
  rw [← isMinOn_univ_regPerturbObj_iff hf_conv hγ.le (hf_diff θ)]
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_univ_regPerturbObj hf_conv hf_diff hγ w
  exact ⟨fun h ↦ h ▸ hmin, fun hθ ↦ (huniq _ hmin).trans (huniq _ hθ).symm⟩

/-- Right-inverse identity `objPerturbNoise f γ (objPerturbMinimizer f γ w) = w`. -/
@[simp, grind =] theorem objPerturbNoise_objPerturbMinimizer {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (w : E) :
    objPerturbNoise f γ (objPerturbMinimizer f γ w) = w :=
  (objPerturbMinimizer_eq_iff hf_conv hf_diff hγ w _).mp rfl

/-- Left-inverse identity `objPerturbMinimizer f γ (objPerturbNoise f γ θ) = θ`. -/
@[simp, grind =] theorem objPerturbMinimizer_objPerturbNoise {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (θ : E) :
    objPerturbMinimizer f γ (objPerturbNoise f γ θ) = θ :=
  (objPerturbMinimizer_eq_iff hf_conv hf_diff hγ _ θ).mpr rfl

/-- Strong monotonicity: `γ * ‖θ₁ - θ₂‖ ≤ ‖objPerturbNoise f γ θ₁ - objPerturbNoise f γ θ₂‖`. -/
theorem mul_norm_sub_le_objPerturbNoise_sub {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (γ : ℝ) (θ₁ θ₂ : E) :
    γ * ‖θ₁ - θ₂‖ ≤ ‖objPerturbNoise f γ θ₁ - objPerturbNoise f γ θ₂‖ := by
  have hmono : 0 ≤ inner ℝ (gradient f θ₁ - gradient f θ₂) (θ₁ - θ₂) := by
    have h1 := (strongConvexOn_zero.mpr hf_conv).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ θ₁) (Set.mem_univ θ₂) (hf_diff θ₁).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    have h2 := (strongConvexOn_zero.mpr hf_conv).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ θ₂) (Set.mem_univ θ₁) (hf_diff θ₂).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at h1 h2
    rw [show θ₂ - θ₁ = -(θ₁ - θ₂) by abel, inner_neg_right] at h1
    rw [inner_sub_left]
    linarith only [h1, h2]
  have hstrong : γ * ‖θ₁ - θ₂‖ ^ 2 ≤
      inner ℝ (objPerturbNoise f γ θ₂ - objPerturbNoise f γ θ₁) (θ₁ - θ₂) := by
    rw [show objPerturbNoise f γ θ₂ - objPerturbNoise f γ θ₁ =
        (gradient f θ₁ - gradient f θ₂) + γ • (θ₁ - θ₂) by
      simp only [objPerturbNoise_def, smul_sub]
      abel_nf,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith only [hmono]
  have hcs : inner ℝ (objPerturbNoise f γ θ₂ - objPerturbNoise f γ θ₁) (θ₁ - θ₂) ≤
      ‖objPerturbNoise f γ θ₁ - objPerturbNoise f γ θ₂‖ * ‖θ₁ - θ₂‖ := by
    rw [norm_sub_rev]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (θ₁ - θ₂)).eq_or_lt with h0 | _ <;>
    [exact (by rw [← h0, mul_zero]; exact norm_nonneg _); nlinarith]

/-- Global `(1 / γ)`-Lipschitz bound for `objPerturbMinimizer f γ`. -/
theorem norm_objPerturbMinimizer_sub_le {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (w₁ w₂ : E) :
    ‖objPerturbMinimizer f γ w₁ - objPerturbMinimizer f γ w₂‖ ≤ ‖w₁ - w₂‖ / γ := by
  have h := mul_norm_sub_le_objPerturbNoise_sub hf_conv hf_diff γ
    (objPerturbMinimizer f γ w₁) (objPerturbMinimizer f γ w₂)
  rw [objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ,
    objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ] at h
  exact (le_div_iff₀' hγ).mpr h

/-- Continuity of `objPerturbMinimizer f γ`. -/
@[fun_prop] theorem continuous_objPerturbMinimizer {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) : Continuous (objPerturbMinimizer f γ) := by
  rw [Metric.continuous_iff]
  refine fun w ε hε ↦ ⟨γ * ε, mul_pos hγ hε, fun w' hw' ↦ ?_⟩
  rw [dist_eq_norm] at hw' ⊢
  exact (norm_objPerturbMinimizer_sub_le hf_conv hf_diff hγ w' w).trans_lt
    ((div_lt_iff₀ hγ).mpr (by linarith only [hw']))

/-- Measurability of `objPerturbMinimizer f γ`. -/
@[fun_prop] theorem measurable_objPerturbMinimizer [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) {γ : ℝ}
    (hγ : 0 < γ) : Measurable (objPerturbMinimizer f γ) :=
  (continuous_objPerturbMinimizer hf_conv hf_diff hγ).measurable

/-- Bundled equivalence `E ≃ E` between `objPerturbNoise f γ` and `objPerturbMinimizer f γ`. -/
@[expose] noncomputable def objPerturbEquiv {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) : E ≃ E :=
  ⟨objPerturbNoise f γ, objPerturbMinimizer f γ,
    objPerturbMinimizer_objPerturbNoise hf_conv hf_diff hγ,
    objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ⟩

@[simp, grind =] lemma objPerturbEquiv_apply {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (θ : E) :
    objPerturbEquiv hf_conv hf_diff hγ θ = objPerturbNoise f γ θ := rfl

@[simp, grind =] lemma objPerturbEquiv_symm_apply {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {γ : ℝ} (hγ : 0 < γ) (w : E) :
    (objPerturbEquiv hf_conv hf_diff hγ).symm w = objPerturbMinimizer f γ w := rfl

/-- When `f` is `C^2`, `objPerturbNoise f γ` is `C^1` on `E`. -/
@[fun_prop] theorem contDiff_objPerturbNoise {f : E → ℝ} (hf : ContDiff ℝ 2 f) (γ : ℝ) :
    ContDiff ℝ 1 (objPerturbNoise f γ) :=
  ((hf.gradient_right (m := 1) (by norm_num)).add (contDiff_id.const_smul γ)).neg

/-- Fréchet derivative of `objPerturbNoise f γ` at a `C^2` point `θ`. -/
theorem hasFDerivAt_objPerturbNoise {f : E → ℝ} {θ : E} (hf : ContDiffAt ℝ 2 f θ) (γ : ℝ) :
    HasFDerivAt (objPerturbNoise f γ)
      (-(TauCeti.hessianOperator f θ + γ • ContinuousLinearMap.id ℝ E)) θ :=
  (hf.hasFDerivAt_gradient.add ((hasFDerivAt_id θ).const_smul γ)).neg

/-- For convex `f` that is `C^2` at `θ`, `-fderiv ℝ (objPerturbNoise f γ) θ` is symmetric. -/
theorem isSymmetric_neg_fderiv_objPerturbNoise {f : E → ℝ} (_ : ConvexOn ℝ Set.univ f)
    {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) (γ : ℝ) :
    (-(fderiv ℝ (objPerturbNoise f γ) θ) : E →ₗ[ℝ] E).IsSymmetric := by
  rw [(hasFDerivAt_objPerturbNoise hf_c2 γ).fderiv]
  intro v w
  simp only [ContinuousLinearMap.toLinearMap_neg, neg_neg, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, TauCeti.inner_hessianOperator_left]
  nth_rw 2 [real_inner_comm]
  rw [TauCeti.inner_hessianOperator_left, hf_c2.isSymmSndFDerivAt (by norm_num) v w]

/-- For convex `f` that is `C^2` at `θ`, `-fderiv ℝ (objPerturbNoise f γ) θ` is `γ`-coercive. -/
theorem coercive_neg_fderiv_objPerturbNoise {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) (γ : ℝ) (v : E) :
    γ * ‖v‖ ^ 2 ≤ inner ℝ (-(fderiv ℝ (objPerturbNoise f γ) θ) v) v := by
  rw [(hasFDerivAt_objPerturbNoise hf_c2 γ).fderiv]
  simp only [neg_apply, neg_neg, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hdiff : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ f y :=
    (hf_c2.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hHv : 0 ≤ inner ℝ (TauCeti.hessianOperator f θ v) v :=
    (hf_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem hdiff
      hf_c2.hasFDerivAt_gradient).inner_nonneg_left v
  linarith only [hHv]

/-- Invertibility of `fderiv ℝ (objPerturbNoise f γ) θ` for convex `C^2` `f` and `0 < γ`. -/
theorem isInvertible_fderiv_objPerturbNoise {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) {γ : ℝ} (hγ : 0 < γ) :
    (fderiv ℝ (objPerturbNoise f γ) θ).IsInvertible :=
  ⟨(TauCeti.continuousLinearEquivOfCoercive (T := -(fderiv ℝ (objPerturbNoise f γ) θ)) hγ
      (coercive_neg_fderiv_objPerturbNoise hf_conv hf_c2 γ)).trans
    { toFun := -id, invFun := -id, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun c x ↦ (smul_neg c x).symm,
      continuous_toFun := continuous_neg, continuous_invFun := continuous_neg }, by ext v; simp⟩

/-- Nonvanishing Jacobian determinant `(fderiv ℝ (objPerturbNoise f γ) θ).det ≠ 0`. -/
theorem det_fderiv_objPerturbNoise_ne_zero {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) {γ : ℝ} (hγ : 0 < γ) :
    (fderiv ℝ (objPerturbNoise f γ) θ).det ≠ 0 := by
  obtain ⟨e, he⟩ := isInvertible_fderiv_objPerturbNoise hf_conv hf_c2 hγ
  rw [← he, ContinuousLinearMap.det]
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

/-- Global $C^1$ diffeomorphism `ContDiffDiffeomorph ℝ 1 E E` for `objPerturbNoise f γ`. -/
@[expose] noncomputable def objPerturbDiffeomorph {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_c2 : ContDiff ℝ 2 f) {γ : ℝ} (hγ : 0 < γ) : ContDiffDiffeomorph ℝ 1 E E :=
  let h : E ≃ₜ E := ⟨objPerturbEquiv hf_conv (hf_c2.differentiable (by norm_num)) hγ,
    (contDiff_objPerturbNoise hf_c2 γ).continuous,
    continuous_objPerturbMinimizer hf_conv (hf_c2.differentiable (by norm_num)) hγ⟩
  ⟨h, contDiff_objPerturbNoise hf_c2 γ,
    h.contDiff_symm_of_isInvertible_fderiv (contDiff_objPerturbNoise hf_c2 γ)
      fun _ ↦ isInvertible_fderiv_objPerturbNoise hf_conv hf_c2.contDiffAt hγ⟩

@[simp, grind =] lemma objPerturbDiffeomorph_apply {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_c2 : ContDiff ℝ 2 f) {γ : ℝ} (hγ : 0 < γ) (θ : E) :
    objPerturbDiffeomorph hf_conv hf_c2 hγ θ = objPerturbNoise f γ θ := rfl

@[simp, grind =] lemma objPerturbDiffeomorph_symm_apply {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f) {γ : ℝ} (hγ : 0 < γ) (w : E) :
    (objPerturbDiffeomorph hf_conv hf_c2 hγ).symm w = objPerturbMinimizer f γ w := rfl

section OrthonormalHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In any orthonormal basis `b`, `TauCeti.hessianMatrix b f θ` of convex $C^2$ `f` is PSD. -/
theorem posSemidef_hessianMatrix_of_convexOn (b : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) :
    (TauCeti.hessianMatrix b f θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact TauCeti.hessianMatrix_transpose b hf_c2) fun x ↦ ?_
  have hdiff : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ f y :=
    (hf_c2.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  let v : E := ∑ j : ι, x j • b j
  rw [show star x ⬝ᵥ (TauCeti.hessianMatrix b f θ *ᵥ x) =
      inner ℝ (TauCeti.hessianOperator f θ v) v by
    rw [star_trivial]
    simp only [v, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.hessianMatrix_apply, TauCeti.inner_hessianOperator_left,
      hf_c2.isSymmSndFDerivAt (by norm_num)]
    simp only [starRingEnd_apply, star_trivial]
    ring]
  exact (hf_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem hdiff
    hf_c2.hasFDerivAt_gradient).inner_nonneg_left v

/-- For convex $C^2$ `f` and `0 < γ`, `TauCeti.hessianMatrix b f θ + γ • 1` is PD. -/
theorem posDef_hessianMatrix_add_smul (b : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) {γ : ℝ} (hγ : 0 < γ) :
    (TauCeti.hessianMatrix b f θ + γ • (1 : Matrix ι ι ℝ)).PosDef :=
  ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hγ).posSemidef_add
    (posSemidef_hessianMatrix_of_convexOn b hf_conv hf_c2)

/-- Every eigenvalue of `TauCeti.hessianMatrix b f θ + γ • 1` for convex $C^2$ `f` is `≥ γ`. -/
theorem le_eigenvalues_hessianMatrix_add_smul (b : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {θ : E} (hf_c2 : ContDiffAt ℝ 2 f θ) (γ : ℝ)
    (hM : (TauCeti.hessianMatrix b f θ + γ • (1 : Matrix ι ι ℝ)).IsHermitian) (i : ι) :
    γ ≤ hM.eigenvalues i := by
  have heig := hM.eigenvalues_eq i
  simp only [RCLike.re_to_real, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at heig
  have hH_nn : 0 ≤ (⇑(hM.eigenvectorBasis i)) ⬝ᵥ
      (TauCeti.hessianMatrix b f θ *ᵥ ⇑(hM.eigenvectorBasis i)) := by
    simpa only [star_trivial] using (posSemidef_hessianMatrix_of_convexOn b hf_conv
      hf_c2).dotProduct_mulVec_nonneg ⇑(hM.eigenvectorBasis i)
  have hunit : (⇑(hM.eigenvectorBasis i)) ⬝ᵥ (⇑(hM.eigenvectorBasis i)) = 1 := by
    have hnorm : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [(hM.eigenvectorBasis).orthonormal.1 i, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hnorm
    simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using hnorm
  rw [heig, hunit, mul_one]
  linarith only [hH_nn]

end OrthonormalHessian
end FiniteDimMinimizer
end RegularizedMinimizer

/-! ### 2. Pushforward density of Euclidean Laplace noise under `T⁻¹` -/
section PushforwardDensity

private lemma map_symm_withDensity_of_measurePreserving {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    {g : Y → ℝ≥0∞} (hg : Measurable g) : (ν.withDensity g).map e.symm = μ.withDensity (g ∘ e) := by
  ext s hs
  have hpre : e.symm ⁻¹' s = e '' s := Set.ext fun y ↦
    ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
     fun ⟨x, hx, hxy⟩ ↦ Set.mem_preimage.mpr (by rwa [← hxy, e.symm_apply_apply])⟩
  rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs),
    withDensity_apply _ hs, hpre, ← he.map_eq,
    ← lintegral_indicator (e.measurableEmbedding.measurableSet_image' hs),
    lintegral_map (hg.indicator (e.measurableEmbedding.measurableSet_image' hs)) e.measurable,
    ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> [simp [hx];
    simp [hx, show e x ∉ e '' s from fun ⟨_, hx', heq⟩ ↦ hx (e.injective heq ▸ hx')]]

/-- Explicit Lebesgue-density representation of `laplacePiMeasure μ b` for `0 < b`. -/
theorem laplacePiMeasure_eq_withDensity {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b) (μ : ι → ℝ) :
    laplacePiMeasure μ b =
      (volume : Measure (ι → ℝ)).withDensity (fun y ↦ ENNReal.ofReal
        ((2 * b) ^ (-(Fintype.card ι : ℤ)) * Real.exp (-(∑ i : ι, |y i - μ i|) / b))) := by
  -- Step 1: Factor the joint density as a product of 1D Laplace PDFs.
  let f : ι → ℝ → ℝ := fun i ↦ TauCeti.Probability.laplacePDFReal (μ i) b
  have hf_nn : ∀ i t, 0 ≤ f i t := fun i t ↦ TauCeti.Probability.laplacePDFReal_nonneg (μ i) b t
  have hprob : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  have hprod : ∀ y : ι → ℝ, (2 * b) ^ (-(Fintype.card ι : ℤ)) *
      Real.exp (-(∑ i : ι, |y i - μ i|) / b) = ∏ i : ι, f i (y i) := fun y ↦ by
    simp only [f, TauCeti.Probability.laplacePDFReal_of_pos hb, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, zpow_neg, zpow_natCast, inv_pow, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib]
  -- Step 2: Check agreement on measurable rectangles via Fubini factorization.
  rw [laplacePiMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hs_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hind : ∀ i, Integrable ((s i).indicator (f i)) volume :=
    fun i ↦ (TauCeti.Probability.integrable_laplacePDFReal (b := b) (μ i)).indicator (hs i)
  have hp_int : Integrable (fun y : ι → ℝ ↦ ∏ i, (s i).indicator (f i) (y i))
      (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) := Integrable.fintype_prod hind
  have hind_eq : (Set.univ.pi s).indicator (fun y : ι → ℝ ↦ ENNReal.ofReal (∏ i, f i (y i))) =
      fun y ↦ ENNReal.ofReal (∏ i, (s i).indicator (f i) (y i)) := by
    ext y
    by_cases hy : y ∈ Set.univ.pi s
    · simp only [Set.indicator_of_mem hy]
      exact congrArg ENNReal.ofReal
        (Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hy i trivial) _).symm)
    · simp only [Set.indicator_of_notMem hy, Set.mem_univ_pi, not_forall] at hy ⊢
      obtain ⟨i, hi⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  simp_rw [hprod]
  rw [withDensity_apply _ hs_pi, ← lintegral_indicator hs_pi, hind_eq,
    volume_pi, ← ofReal_integral_eq_lintegral_ofReal hp_int
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun i _ ↦
        Set.indicator_nonneg (fun t _ ↦ hf_nn i t) _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ integral_nonneg fun _ ↦ Set.indicator_nonneg (fun t _ ↦ hf_nn i t) _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hind i)
      (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun t _ ↦ hf_nn i t) _),
    TauCeti.Probability.laplaceMeasure_eq_withDensity, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  exact lintegral_congr fun t ↦ by
    by_cases ht : t ∈ s i <;> simp [ht, f, TauCeti.Probability.laplacePDF_eq_ofReal]

/-- Explicit Lebesgue-density representation of `laplaceEuclideanMeasure μ b` (`0 < b`). -/
theorem laplaceEuclideanMeasure_eq_withDensity {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (μ : EuclideanSpace ℝ ι) :
    laplaceEuclideanMeasure μ b =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun w ↦ ENNReal.ofReal
        ((2 * b) ^ (-(Fintype.card ι : ℤ)) * Real.exp (-(∑ i : ι, |w i - μ i|) / b))) := by
  rw [laplaceEuclideanMeasure_def, laplacePiMeasure_eq_withDensity hb (WithLp.ofLp μ)]
  have hpush := map_symm_withDensity_of_measurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι)
    (Measurable.ennreal_ofReal (by fun_prop) : Measurable (fun y : ι → ℝ ↦ ENNReal.ofReal
      ((2 * b) ^ (-(Fintype.card ι : ℤ)) * Real.exp (-(∑ i : ι, |y i - WithLp.ofLp μ i|) / b))))
  change Measure.map (⇑(MeasurableEquiv.toLp 2 (ι → ℝ))) _ = _ at hpush
  rwa [MeasurableEquiv.coe_toLp] at hpush

/-- Exact Jacobian pushforward of `laplaceEuclideanMeasure μ b` under `T.symm`. -/
theorem map_symm_laplaceEuclideanMeasure_apply {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (μ : EuclideanSpace ℝ ι) (T : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι)
    (hTsymm : Measurable T.symm) (hT : Differentiable ℝ T) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    ((laplaceEuclideanMeasure μ b).map T.symm) A =
      ∫⁻ θ in A, ENNReal.ofReal ((2 * b) ^ (-(Fintype.card ι : ℤ)) *
        Real.exp (-(∑ i : ι, |T θ i - μ i|) / b) * |(fderiv ℝ T θ).det|) ∂volume := by
  have hpre : T.symm ⁻¹' A = T '' A := Set.ext fun w ↦
    ⟨fun hw ↦ ⟨T.symm w, hw, T.apply_symm_apply w⟩,
     fun ⟨θ, hθ, hθw⟩ ↦ Set.mem_preimage.mpr (by rwa [← hθw, T.symm_apply_apply])⟩
  have himg : MeasurableSet (T '' A) := measurable_image_of_fderivWithin hA
    (fun x _ ↦ (hT x).hasFDerivAt.hasFDerivWithinAt) T.injective.injOn
  rw [Measure.map_apply hTsymm hA, hpre, laplaceEuclideanMeasure_eq_withDensity hb μ,
    withDensity_apply _ himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
      (fun x _ ↦ (hT x).hasFDerivAt.hasFDerivWithinAt) T.injective.injOn]
  refine setLIntegral_congr_fun hA fun θ _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- Exact Jacobian pushforward density for `objPerturbMinimizer f γ`. -/
theorem map_objPerturbMinimizer_laplaceEuclideanMeasure_apply {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer f γ)) A =
      ∫⁻ θ in A, ENNReal.ofReal ((2 * lam) ^ (-(Fintype.card ι : ℤ)) *
        Real.exp (-(∑ i : ι, |objPerturbNoise f γ θ i|) / lam) *
        |(fderiv ℝ (objPerturbNoise f γ) θ).det|) ∂volume := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have h := map_symm_laplaceEuclideanMeasure_apply hlam (0 : EuclideanSpace ℝ ι)
    (objPerturbEquiv hf_conv hf_diff hγ) (measurable_objPerturbMinimizer hf_conv hf_diff hγ)
    ((contDiff_objPerturbNoise hf_c2 γ).differentiable one_ne_zero) hA
  have hcoe : ⇑(objPerturbEquiv hf_conv hf_diff hγ) = objPerturbNoise f γ := rfl
  have hsymm : ⇑(objPerturbEquiv hf_conv hf_diff hγ).symm = objPerturbMinimizer f γ := rfl
  rw [hsymm, hcoe] at h
  simpa only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] using h

end PushforwardDensity

/-! ### 3. Rank-k PSD determinant ratio bounds and (ε, 0)-DP of objective perturbation -/
private lemma posSemidef_smul_vecMulVec {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) :
    (c • Matrix.vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star u).smul hc

section MatrixDeterminantRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic-form bound `0 ≤ u ⬝ᵥ ((A + γ • 1)⁻¹ *ᵥ u) ≤ (u ⬝ᵥ u) / γ`. -/
theorem dotProduct_add_smul_inv_mulVec_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ ((A + γ • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ u) ∧
      u ⬝ᵥ ((A + γ • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ u) ≤ (u ⬝ᵥ u) / γ := by
  let P : Matrix ι ι ℝ := A + γ • (1 : Matrix ι ι ℝ)
  have hP : P.PosDef := ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hγ).posSemidef_add hA
  have hnn : 0 ≤ u ⬝ᵥ (P⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg u
  refine ⟨hnn, ?_⟩
  let v : ι → ℝ := P⁻¹ *ᵥ u
  have hcoerc : γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ u := by
    rw [← show P *ᵥ v = u by simp [v, Matrix.mul_nonsing_inv P hP.det_pos.ne'.isUnit]]
    simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith only [show 0 ≤ v ⬝ᵥ (A *ᵥ v) by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v]
  have hvu : u ⬝ᵥ (P⁻¹ *ᵥ u) = v ⬝ᵥ u := dotProduct_comm u v
  rw [hvu, le_div_iff₀ hγ]
  by_cases hv : v = 0
  · rw [hv, zero_dotProduct, zero_mul]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hvv_pos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hcs : (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
    have hmul : (v ⬝ᵥ v) * (γ * (v ⬝ᵥ u)) ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) :=
      (by ring : (v ⬝ᵥ v) * (γ * (v ⬝ᵥ u)) = (γ * (v ⬝ᵥ v)) * (v ⬝ᵥ u)).trans_le
        ((mul_le_mul_of_nonneg_right hcoerc (hvu ▸ hnn)).trans (by simpa only [sq] using hcs))
    linarith only [le_of_mul_le_mul_left hmul hvv_pos]

/-- Single rank-one PSD update determinant bound. -/
theorem det_add_smul_vecMulVec_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {γ c κ₂ B : ℝ}
    (hγ : 0 < γ) (hc0 : 0 ≤ c) (hc : c ≤ κ₂) (u : ι → ℝ) (hu : ∑ i : ι, u i ^ 2 ≤ B) :
    (A + γ • (1 : Matrix ι ι ℝ) + c • Matrix.vecMulVec u u).det ≤
      (1 + κ₂ * B / γ) * (A + γ • (1 : Matrix ι ι ℝ)).det := by
  let P : Matrix ι ι ℝ := A + γ • (1 : Matrix ι ι ℝ)
  have hP : P.PosDef := ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hγ).posSemidef_add hA
  have hdet : (P + c • Matrix.vecMulVec u u).det = P.det * (1 + c * (u ⬝ᵥ (P⁻¹ *ᵥ u))) := by
    rw [show c • Matrix.vecMulVec u u = Matrix.vecMulVec (c • u) u by
        ext i j; simp [Matrix.vecMulVec_apply, mul_assoc],
      Matrix.det_add_vecMulVec_eq_mul hP.isUnit (c • u) u, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
  have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)).trans hu
  have h1 := mul_le_mul_of_nonneg_left ((dotProduct_add_smul_inv_mulVec_le hA hγ u).2.trans
    (div_le_div_of_nonneg_right (by simpa only [dotProduct, sq] using hu) hγ.le)) hc0
  have h2 := mul_le_mul_of_nonneg_right hc (div_nonneg hB hγ.le)
  rw [hdet]
  nlinarith [hP.det_pos, show κ₂ * (B / γ) = κ₂ * B / γ by ring]

/-- Rank-`s.card` symmetric PSD matrix determinant ratio bound over a finite index set `s`. -/
theorem det_add_sum_rankOne_finset_le {κ : Type*} (s : Finset κ) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {γ κ₂ B : ℝ} (hγ : 0 < γ) (c : κ → ℝ) (u : κ → ι → ℝ)
    (hc : ∀ r ∈ s, 0 ≤ c r ∧ c r ≤ κ₂) (hu : ∀ r ∈ s, ∑ i : ι, u r i ^ 2 ≤ B) :
    0 < (A + γ • (1 : Matrix ι ι ℝ)).det ∧
      (A + γ • (1 : Matrix ι ι ℝ) + ∑ r ∈ s, c r • Matrix.vecMulVec (u r) (u r)).det /
          (A + γ • (1 : Matrix ι ι ℝ)).det ≤ (1 + κ₂ * B / γ) ^ s.card ∧
      (1 + κ₂ * B / γ) ^ s.card ≤ Real.exp ((s.card : ℝ) * κ₂ * B / γ) := by
  classical
  have hP_pos : 0 < (A + γ • (1 : Matrix ι ι ℝ)).det :=
    (((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hγ).posSemidef_add hA).det_pos
  -- Step 1: Induct on `t : Finset κ`, absorbing prior rank-one terms into the PSD base matrix.
  have hmul : ∀ t : Finset κ, (∀ r ∈ t, 0 ≤ c r ∧ c r ≤ κ₂) → (∀ r ∈ t, ∑ i : ι, u r i ^ 2 ≤ B) →
      (A + γ • (1 : Matrix ι ι ℝ) + ∑ r ∈ t, c r • Matrix.vecMulVec (u r) (u r)).det ≤
        (1 + κ₂ * B / γ) ^ t.card * (A + γ • (1 : Matrix ι ι ℝ)).det := by
    intro t
    induction t using Finset.induction with
    | empty => intro _ _; simp
    | insert r t hrt ih =>
      intro hct hut
      have hct' : ∀ j ∈ t, 0 ≤ c j ∧ c j ≤ κ₂ := fun j hj ↦ hct j (Finset.mem_insert_of_mem hj)
      have hut' : ∀ j ∈ t, ∑ i : ι, u j i ^ 2 ≤ B := fun j hj ↦ hut j (Finset.mem_insert_of_mem hj)
      have hAt : (A + ∑ j ∈ t, c j • Matrix.vecMulVec (u j) (u j)).PosSemidef :=
        hA.add (Matrix.posSemidef_sum t fun j hj ↦ posSemidef_smul_vecMulVec (hct' j hj).1 (u j))
      have hrc := hct r (Finset.mem_insert_self r t)
      have hru := hut r (Finset.mem_insert_self r t)
      have hκ₂ : 0 ≤ κ₂ := hrc.1.trans hrc.2
      have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u r i)).trans hru
      have hfac_nn : 0 ≤ 1 + κ₂ * B / γ := by positivity
      rw [show A + γ • (1 : Matrix ι ι ℝ) +
          ∑ j ∈ insert r t, c j • Matrix.vecMulVec (u j) (u j) =
          (A + ∑ j ∈ t, c j • Matrix.vecMulVec (u j) (u j)) + γ • (1 : Matrix ι ι ℝ) +
            c r • Matrix.vecMulVec (u r) (u r) by rw [Finset.sum_insert hrt]; abel,
        Finset.card_insert_of_notMem hrt, pow_succ']
      have hstep := det_add_smul_vecMulVec_le hAt hγ hrc.1 hrc.2 (u r) hru
      have heq_det : ((A + ∑ j ∈ t, c j • Matrix.vecMulVec (u j) (u j)) + γ • 1).det =
          (A + γ • 1 + ∑ j ∈ t, c j • Matrix.vecMulVec (u j) (u j)).det := by
        congr 1
        rw [add_assoc A, add_comm _ (γ • 1), ← add_assoc A]
      exact (hstep.trans_eq (congrArg _ heq_det)).trans
        ((mul_le_mul_of_nonneg_left (ih hct' hut') hfac_nn).trans_eq (by ring))
  -- Step 2: Apply `(1 + t)^|s| ≤ exp(|s| * t)` to obtain the exponential upper bound.
  refine ⟨hP_pos, (div_le_iff₀ hP_pos).mpr (hmul s hc hu), ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · simp
  have hκ₂ : 0 ≤ κ₂ := (hc r₀ hr₀).1.trans (hc r₀ hr₀).2
  have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u r₀ i)).trans (hu r₀ hr₀)
  have hfac_nn : 0 ≤ 1 + κ₂ * B / γ := by positivity
  have hexp_le : 1 + κ₂ * B / γ ≤ Real.exp (κ₂ * B / γ) := by
    linarith only [Real.add_one_le_exp (κ₂ * B / γ)]
  exact (pow_le_pow_left₀ hfac_nn hexp_le s.card).trans_eq (by rw [← Real.exp_natCast_mul]; ring_nf)

/-- Rank-$k$ symmetric PSD matrix determinant ratio bound on `Fin k`. -/
theorem det_add_sum_rankOne_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {γ κ₂ B : ℝ} (hγ : 0 < γ)
    (k : ℕ) (c : Fin k → ℝ) (u : Fin k → ι → ℝ) (hc : ∀ r : Fin k, 0 ≤ c r ∧ c r ≤ κ₂)
    (hu : ∀ r : Fin k, ∑ i : ι, u r i ^ 2 ≤ B) :
    0 < (A + γ • (1 : Matrix ι ι ℝ)).det ∧
      (A + γ • (1 : Matrix ι ι ℝ) + ∑ r : Fin k, c r • Matrix.vecMulVec (u r) (u r)).det /
          (A + γ • (1 : Matrix ι ι ℝ)).det ≤ (1 + κ₂ * B / γ) ^ k ∧
      (1 + κ₂ * B / γ) ^ k ≤ Real.exp ((k : ℝ) * κ₂ * B / γ) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    det_add_sum_rankOne_finset_le (Finset.univ : Finset (Fin k)) hA hγ c u
      (fun r _ ↦ hc r) (fun r _ ↦ hu r)

/-- Two-dataset rank-`K` determinant ratio bound with `γ ≥ 2 * K * κ₂ * B / ε`. -/
theorem det_add_sum_rankOne_ratio_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {γ ε κ₂ B : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {K : ℕ} (hγK : 2 * (K : ℝ) * κ₂ * B / ε ≤ γ)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ K) (c₁ : Fin k₁ → ℝ) (u₁ : Fin k₁ → ι → ℝ)
    (hc₁ : ∀ r, 0 ≤ c₁ r ∧ c₁ r ≤ κ₂) (hu₁ : ∀ r, ∑ i, u₁ r i ^ 2 ≤ B)
    (c₂ : Fin k₂ → ℝ) (u₂ : Fin k₂ → ι → ℝ) (hc₂ : ∀ r, 0 ≤ c₂ r) :
    (A + γ • (1 : Matrix ι ι ℝ) + ∑ r, c₁ r • Matrix.vecMulVec (u₁ r) (u₁ r)).det ≤
      Real.exp (ε / 2) *
        (A + γ • (1 : Matrix ι ι ℝ) + ∑ r, c₂ r • Matrix.vecMulVec (u₂ r) (u₂ r)).det := by
  obtain ⟨hP_pos, hdiv, hexp⟩ := det_add_sum_rankOne_le hA hγ k₁ c₁ u₁ hc₁ hu₁
  have hexp_bound : (k₁ : ℝ) * κ₂ * B / γ ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁_pos
    · simp only [CharP.cast_eq_zero, zero_mul, zero_div]
      positivity
    · have hκ₂ : 0 ≤ κ₂ := (hc₁ ⟨0, hk₁_pos⟩).1.trans (hc₁ ⟨0, hk₁_pos⟩).2
      have hB : 0 ≤ B :=
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u₁ ⟨0, hk₁_pos⟩ i)).trans (hu₁ ⟨0, hk₁_pos⟩)
      have hk₁K : (k₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk₁
      have hK_le : (K : ℝ) * κ₂ * B / γ ≤ ε / 2 := by
        rw [div_le_iff₀ hγ]
        linarith only [(div_le_iff₀' hε).mp hγK]
      exact (by gcongr : (k₁ : ℝ) * κ₂ * B / γ ≤ (K : ℝ) * κ₂ * B / γ).trans hK_le
  have hS₂ : (∑ r, c₂ r • Matrix.vecMulVec (u₂ r) (u₂ r)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun r _ ↦ posSemidef_smul_vecMulVec (hc₂ r) (u₂ r)
  have hP_psd : (A + γ • (1 : Matrix ι ι ℝ)).PosSemidef :=
    (((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hγ).posSemidef_add hA).posSemidef
  have h1 : (A + γ • (1 : Matrix ι ι ℝ) + ∑ r, c₁ r • Matrix.vecMulVec (u₁ r) (u₁ r)).det ≤
      Real.exp (ε / 2) * (A + γ • (1 : Matrix ι ι ℝ)).det :=
    ((div_le_iff₀ hP_pos).mp (hdiv.trans hexp)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bound) hP_pos.le)
  exact h1.trans (mul_le_mul_of_nonneg_left (hP_psd.det_le_det_add hS₂) (Real.exp_nonneg _))

/-- Bridge identifying `(fderiv ℝ (fun x ↦ gradient f x + γ • x) θ).det` with
`(TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f θ + γ • 1).det`. -/
theorem det_fderiv_add_smul_eq_det_hessianMatrix {f : EuclideanSpace ℝ ι → ℝ}
    {θ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f θ) (γ : ℝ) :
    (fderiv ℝ (fun x ↦ gradient f x + γ • x) θ).det =
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f θ + γ • (1 : Matrix ι ι ℝ)).det := by
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ gradient f x + γ • x)
      (TauCeti.hessianOperator f θ + γ • ContinuousLinearMap.id ℝ _) θ :=
    hf.hasFDerivAt_gradient.add ((hasFDerivAt_id θ).const_smul γ)
  have hid : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = LinearMap.id := rfl
  rw [hfd.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis]
  congr 1
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, hid,
    map_add, map_smul, LinearMap.toMatrix_id, TauCeti.hessianMatrix_def]

end MatrixDeterminantRatio

section ObjectivePerturbationPrivacy

private lemma abs_det_fderiv_objPerturbNoise_eq_add_smul {ι : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ ι → ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ ι) :
    |(fderiv ℝ (objPerturbNoise g γ) θ).det| =
      |(fderiv ℝ (fun x ↦ gradient g x + γ • x) θ).det| := by
  have heq : objPerturbNoise g γ = -(fun x : EuclideanSpace ℝ ι ↦ gradient g x + γ • x) := rfl
  rw [heq, fderiv_neg, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
    ← neg_one_smul ℝ ((fderiv ℝ (fun x ↦ gradient g x + γ • x) θ :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι),
    LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← ContinuousLinearMap.det]

/-- Absolute determinant identity `|det DT(θ)| = |det (H(θ) + γ • 1)|`. -/
theorem abs_det_fderiv_objPerturbNoise_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f θ) (γ : ℝ) :
    |(fderiv ℝ (objPerturbNoise f γ) θ).det| =
      |(TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f θ + γ • (1 : Matrix ι ι ℝ)).det| := by
  rw [abs_det_fderiv_objPerturbNoise_eq_add_smul, det_fderiv_add_smul_eq_det_hessianMatrix hf γ]

private lemma isProbabilityMeasure_map_objPerturbMinimizer {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hg_c2 : ContDiff ℝ 2 g)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    IsProbabilityMeasure ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map
      (objPerturbMinimizer g γ)) := by
  have hprob := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ ι)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_objPerturbMinimizer hg_conv
    (hg_c2.differentiable (by norm_num)) hγ).aemeasurable).mpr hprob

private lemma objPerturb_measureReal_le {ι : Type*} [Fintype ι]
    {g₁ g₂ : EuclideanSpace ℝ ι → ℝ} (hg₁_conv : ConvexOn ℝ Set.univ g₁) (hg₁_c2 : ContDiff ℝ 2 g₁)
    (hg₂_conv : ConvexOn ℝ Set.univ g₂) (hg₂_c2 : ContDiff ℝ 2 g₂)
    {γ lam ε Δ₁ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hε : 0 < ε)
    (hgrad12 : ∀ θ, ∑ i : ι, |gradient g₁ θ i - gradient g₂ θ i| ≤ Δ₁)
    (hlam_bound : 2 * Δ₁ / ε ≤ lam)
    (hdet12 : ∀ θ, |(fderiv ℝ (fun x ↦ gradient g₁ x + γ • x) θ).det| ≤
      Real.exp (ε / 2) * |(fderiv ℝ (fun x ↦ gradient g₂ x + γ • x) θ).det|)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer g₁ γ)).real A ≤
      Real.exp ε * ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map
        (objPerturbMinimizer g₂ γ)).real A := by
  have hprob₁ := isProbabilityMeasure_map_objPerturbMinimizer hg₁_conv hg₁_c2 hγ hlam
  have hprob₂ := isProbabilityMeasure_map_objPerturbMinimizer hg₂_conv hg₂_c2 hγ hlam
  -- Step 1: Bound the pushforward Lebesgue density pointwise using `ε / 2` from noise and
  -- `ε / 2` from the Jacobian determinant ratio.
  have hpt : ∀ θ : EuclideanSpace ℝ ι,
      (2 * lam) ^ (-(Fintype.card ι : ℤ)) *
        Real.exp (-(∑ i : ι, |objPerturbNoise g₁ γ θ i|) / lam) *
        |(fderiv ℝ (objPerturbNoise g₁ γ) θ).det| ≤
      Real.exp ε * ((2 * lam) ^ (-(Fintype.card ι : ℤ)) *
        Real.exp (-(∑ i : ι, |objPerturbNoise g₂ γ θ i|) / lam) *
        |(fderiv ℝ (objPerturbNoise g₂ γ) θ).det|) := fun θ ↦ by
    have htri : ∑ i : ι, |objPerturbNoise g₂ γ θ i| -
        ∑ i : ι, |objPerturbNoise g₁ γ θ i| ≤ Δ₁ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hgrad12 θ)
      have hd : objPerturbNoise g₁ γ θ i - objPerturbNoise g₂ γ θ i =
          -(gradient g₁ θ i - gradient g₂ θ i) := by
        simp only [objPerturbNoise_def, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      exact ((abs_sub_abs_le_abs_sub (objPerturbNoise g₂ γ θ i)
        (objPerturbNoise g₁ γ θ i)).trans_eq (abs_sub_comm _ _)).trans_eq (by rw [hd, abs_neg])
    have hexp1 : Real.exp (-(∑ i : ι, |objPerturbNoise g₁ γ θ i|) / lam) ≤
        Real.exp (ε / 2) * Real.exp (-(∑ i : ι, |objPerturbNoise g₂ γ θ i|) / lam) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : Δ₁ / lam ≤ ε / 2 := by
        rw [div_le_iff₀ hlam]
        linarith only [(div_le_iff₀' hε).mp hlam_bound]
      have hle : -(∑ i : ι, |objPerturbNoise g₁ γ θ i|) / lam ≤
          Δ₁ / lam + -(∑ i : ι, |objPerturbNoise g₂ γ θ i|) / lam := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [htri]) hlam.le
      linarith only [hle, hdiv]
    have hdet_pt : |(fderiv ℝ (objPerturbNoise g₁ γ) θ).det| ≤
        Real.exp (ε / 2) * |(fderiv ℝ (objPerturbNoise g₂ γ) θ).det| := by
      rw [abs_det_fderiv_objPerturbNoise_eq_add_smul, abs_det_fderiv_objPerturbNoise_eq_add_smul]
      exact hdet12 θ
    have hconst_nn : 0 ≤ (2 * lam) ^ (-(Fintype.card ι : ℤ)) := by positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hconst_nn) hdet_pt (abs_nonneg _)
      (by positivity)).trans_eq (by rw [show Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) by
        rw [← Real.exp_add, add_halves]]; ring)
  -- Step 2: Integrate the pointwise density inequality over `A` and pass to `Measure.real`.
  have hmeas_le :
      ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer g₁ γ)) A ≤
        ENNReal.ofReal (Real.exp ε) *
          ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map
            (objPerturbMinimizer g₂ γ)) A := by
    rw [map_objPerturbMinimizer_laplaceEuclideanMeasure_apply hg₁_conv hg₁_c2 hγ hlam hA,
      map_objPerturbMinimizer_laplaceEuclideanMeasure_apply hg₂_conv hg₂_c2 hγ hlam hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hA fun θ _ ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (hpt θ)
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)) hmeas_le

/-- **Pure $(\varepsilon, 0)$-approximate indistinguishability of objective perturbation**. -/
theorem isApproxIndistinguishable_objPerturb {ι : Type*} [Fintype ι]
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (hf₁_conv : ConvexOn ℝ Set.univ f₁) (hf₁_c2 : ContDiff ℝ 2 f₁)
    (hf₂_conv : ConvexOn ℝ Set.univ f₂) (hf₂_c2 : ContDiff ℝ 2 f₂)
    {γ lam ε Δ₁ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hε : 0 < ε)
    (hgrad : ∀ θ, ∑ i : ι, |gradient f₁ θ i - gradient f₂ θ i| ≤ Δ₁)
    (hlam_bound : 2 * Δ₁ / ε ≤ lam)
    (hdet₁₂ : ∀ θ, |(fderiv ℝ (fun x ↦ gradient f₁ x + γ • x) θ).det| ≤
      Real.exp (ε / 2) * |(fderiv ℝ (fun x ↦ gradient f₂ x + γ • x) θ).det|)
    (hdet₂₁ : ∀ θ, |(fderiv ℝ (fun x ↦ gradient f₂ x + γ • x) θ).det| ≤
      Real.exp (ε / 2) * |(fderiv ℝ (fun x ↦ gradient f₁ x + γ • x) θ).det|) :
    IsApproxIndistinguishable ε 0
      ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer f₁ γ))
      ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer f₂ γ)) := by
  have hprob₁ := isProbabilityMeasure_map_objPerturbMinimizer hf₁_conv hf₁_c2 hγ hlam
  have hprob₂ := isProbabilityMeasure_map_objPerturbMinimizer hf₂_conv hf₂_c2 hγ hlam
  rw [isApproxIndistinguishable_iff_forall]
  intro A hA
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨objPerturb_measureReal_le hf₁_conv hf₁_c2 hf₂_conv hf₂_c2 hγ hlam hε
      hgrad hlam_bound hdet₁₂ hA,
    objPerturb_measureReal_le hf₂_conv hf₂_c2 hf₁_conv hf₁_c2 hγ hlam hε
      (fun θ ↦ by simpa only [abs_sub_comm] using hgrad θ) hlam_bound hdet₂₁ hA⟩

/-- **Pure $(\varepsilon, 0)$-differential privacy of dataset-indexed objective perturbation**. -/
theorem isDifferentiallyPrivate_objPerturb {Z ι : Type*} [Fintype ι] {n : ℕ}
    (f : (Fin n → Z) → EuclideanSpace ℝ ι → ℝ)
    (hf_conv : ∀ x, ConvexOn ℝ Set.univ (f x)) (hf_c2 : ∀ x, ContDiff ℝ 2 (f x))
    {γ lam ε Δ₁ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hε : 0 < ε)
    (hgrad : ∀ x x' : Fin n → Z, AdjacentDatasets x x' →
      ∀ θ, ∑ i : ι, |gradient (f x) θ i - gradient (f x') θ i| ≤ Δ₁)
    (hlam_bound : 2 * Δ₁ / ε ≤ lam)
    (hdet : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ∀ θ,
      |(fderiv ℝ (fun z ↦ gradient (f x) z + γ • z) θ).det| ≤
        Real.exp (ε / 2) * |(fderiv ℝ (fun z ↦ gradient (f x') z + γ • z) θ).det|) :
    IsDifferentiallyPrivate (fun x ↦
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map
        (objPerturbMinimizer (f x) γ)) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_objPerturb (hf_conv x) (hf_c2 x) (hf_conv x') (hf_c2 x')
    hγ hlam hε (hgrad x x' hAdj) hlam_bound (hdet x x' hAdj) (hdet x' x hAdj.symm)

/-- **End-to-end objective perturbation privacy from rank-$K$ Hessian decomposition**. -/
theorem isApproxIndistinguishable_objPerturb_of_hessianRankOne {ι : Type*}
    [Fintype ι] [DecidableEq ι] {f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
    (hf₁_conv : ConvexOn ℝ Set.univ f₁) (hf₁_c2 : ContDiff ℝ 2 f₁)
    (hf₂_conv : ConvexOn ℝ Set.univ f₂) (hf₂_c2 : ContDiff ℝ 2 f₂)
    {γ lam ε Δ₁ κ₂ B : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hε : 0 < ε) {K : ℕ}
    (hgrad : ∀ θ, ∑ i : ι, |gradient f₁ θ i - gradient f₂ θ i| ≤ Δ₁)
    (hlam_bound : 2 * Δ₁ / ε ≤ lam) (hγ_bound : 2 * (K : ℝ) * κ₂ * B / ε ≤ γ)
    (H₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (hH₀ : ∀ θ, (H₀ θ).PosSemidef)
    (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ K) (hk₂ : k₂ ≤ K)
    (c₁ : EuclideanSpace ℝ ι → Fin k₁ → ℝ) (u₁ : EuclideanSpace ℝ ι → Fin k₁ → ι → ℝ)
    (hc₁ : ∀ θ r, 0 ≤ c₁ θ r ∧ c₁ θ r ≤ κ₂) (hu₁ : ∀ θ r, ∑ i, u₁ θ r i ^ 2 ≤ B)
    (c₂ : EuclideanSpace ℝ ι → Fin k₂ → ℝ) (u₂ : EuclideanSpace ℝ ι → Fin k₂ → ι → ℝ)
    (hc₂ : ∀ θ r, 0 ≤ c₂ θ r ∧ c₂ θ r ≤ κ₂) (hu₂ : ∀ θ r, ∑ i, u₂ θ r i ^ 2 ≤ B)
    (hH₁ : ∀ θ, TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f₁ θ =
      H₀ θ + ∑ r : Fin k₁, c₁ θ r • Matrix.vecMulVec (u₁ θ r) (u₁ θ r))
    (hH₂ : ∀ θ, TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f₂ θ =
      H₀ θ + ∑ r : Fin k₂, c₂ θ r • Matrix.vecMulVec (u₂ θ r) (u₂ θ r)) :
    IsApproxIndistinguishable ε 0
      ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer f₁ γ))
      ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ ι) lam).map (objPerturbMinimizer f₂ γ)) := by
  have hdet_pos : ∀ (g : EuclideanSpace ℝ ι → ℝ), ConvexOn ℝ Set.univ g → ContDiff ℝ 2 g → ∀ θ,
      0 ≤ (TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) g θ + γ • (1 : Matrix ι ι ℝ)).det :=
    fun g hg_conv hg_c2 θ ↦ (posDef_hessianMatrix_add_smul (EuclideanSpace.basisFun ι ℝ) hg_conv
      hg_c2.contDiffAt hγ).det_pos.le
  refine isApproxIndistinguishable_objPerturb hf₁_conv hf₁_c2 hf₂_conv hf₂_c2
    hγ hlam hε hgrad hlam_bound (fun θ ↦ ?_) (fun θ ↦ ?_) <;>
  · rw [det_fderiv_add_smul_eq_det_hessianMatrix hf₁_c2.contDiffAt γ,
      det_fderiv_add_smul_eq_det_hessianMatrix hf₂_c2.contDiffAt γ,
      abs_of_nonneg (hdet_pos f₁ hf₁_conv hf₁_c2 θ),
      abs_of_nonneg (hdet_pos f₂ hf₂_conv hf₂_c2 θ),
      hH₁ θ, hH₂ θ, add_right_comm (H₀ θ) _ (γ • 1), add_right_comm (H₀ θ) _ (γ • 1)]
    first
    | exact det_add_sum_rankOne_ratio_le (hH₀ θ) hγ hε hγ_bound hk₁
        (c₁ θ) (u₁ θ) (hc₁ θ) (hu₁ θ) (c₂ θ) (u₂ θ) (fun r ↦ (hc₂ θ r).1)
    | exact det_add_sum_rankOne_ratio_le (hH₀ θ) hγ hε hγ_bound hk₂
        (c₂ θ) (u₂ θ) (hc₂ θ) (hu₂ θ) (c₁ θ) (u₁ θ) (fun r ↦ (hc₁ θ r).1)

end ObjectivePerturbationPrivacy

/-! ### 4. Positive and sharpness witnesses on `Fin 2` -/
section ObjectivePerturbationWitnesses

/-- Concrete `Fin 2` quadratic witness objective `f_y(θ) = (θ 0 - y) ^ 2 / 2`. -/
@[expose] noncomputable def quadWitnessObj (y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (θ 0 - y) ^ 2 / 2

/-- Unfolding formula for `InformationTheory.quadWitnessObj`. -/
lemma quadWitnessObj_def (y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    quadWitnessObj y θ = (θ 0 - y) ^ 2 / 2 := rfl

/-- `quadWitnessObj y` is globally convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_univ_quadWitnessObj (y : ℝ) : ConvexOn ℝ Set.univ (quadWitnessObj y) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have hnn : 0 ≤ a * b * (u 0 - v 0) ^ 2 / 2 := by positivity
    have hid : a * quadWitnessObj y u + b * quadWitnessObj y v -
        quadWitnessObj y (a • u + b • v) = a * b * (u 0 - v 0) ^ 2 / 2 := by
      simp only [quadWitnessObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [eq_sub_of_add_eq' hab]
      ring
    simp only [smul_eq_mul] at hid ⊢
    linarith only [hnn, hid]⟩

/-- `quadWitnessObj y` is `ContDiff ℝ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem contDiff_quadWitnessObj (y : ℝ) : ContDiff ℝ 2 (quadWitnessObj y) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub contDiff_const).pow 2).div_const 2

/-- Gradient of `quadWitnessObj y` at `θ`: `(θ 0 - y) • e₀`. -/
theorem gradient_quadWitnessObj (y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (quadWitnessObj y) θ = (θ 0 - y) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  have hc : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) θ := by
    rw [show (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) =
        fun v ↦ inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) v by
          ext v; simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply],
      hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).hasFDerivAt.congr_fderiv (by ext; simp)
  exact ((by simpa [mul_comm] using (((hasDerivAt_id' (θ 0)).sub_const y).pow 2).div_const 2 :
    HasDerivAt (fun t : ℝ ↦ (t - y) ^ 2 / 2) (θ 0 - y) (θ 0)).comp_hasGradientAt
      (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc).gradient

/-- Closed-form minimizer of the regularized perturbed quadratic witness `quadWitnessObj y`. -/
theorem objPerturbMinimizer_quadWitnessObj (y : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (w θ : EuclideanSpace ℝ (Fin 2)) : objPerturbMinimizer (quadWitnessObj y) γ w = θ ↔
      θ 0 = (y - w 0) / (1 + γ) ∧ θ 1 = -w 1 / γ := by
  rw [objPerturbMinimizer_eq_iff (convexOn_univ_quadWitnessObj y)
      ((contDiff_quadWitnessObj y).differentiable (by norm_num)) hγ w θ, objPerturbNoise_def,
    gradient_quadWitnessObj, show ∀ x : EuclideanSpace ℝ (Fin 2), x = w ↔ x 0 = w 0 ∧ x 1 = w 1 from
      fun x ↦ ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
        fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> [exact h0; exact h1]⟩]
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one,
    Fin.reduceEq, mul_zero, zero_add]
  have h1γ : 1 + γ ≠ 0 := by linarith only [hγ]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨eq_div_of_mul_eq h1γ (by linarith only [h0]),
      eq_div_of_mul_eq hγ.ne' (by linarith only [h1])⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linarith only [(eq_div_iff h1γ).mp h0],
      by linarith only [(eq_div_iff hγ.ne').mp h1]⟩⟩

/-- **Positive witness**: `quadWitnessObj` with `γ > 0`, `lam = 2 / ε` is `(ε, 0)`-DP. -/
theorem isDifferentiallyPrivate_bool_quadWitnessObj {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    IsDifferentiallyPrivate (fun (D : Fin 2 → Bool) ↦
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 2)) (2 / ε)).map
        (objPerturbMinimizer (quadWitnessObj (if D 0 then (1 : ℝ) else 0)) γ)) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro D D' _
  have hfd : ∀ y₁ y₂ θ, fderiv ℝ (fun x ↦ gradient (quadWitnessObj y₁) x + γ • x) θ =
      fderiv ℝ (fun x ↦ gradient (quadWitnessObj y₂) x + γ • x) θ := fun y₁ y₂ θ ↦ by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ gradient (quadWitnessObj y₁) x + γ • x) =
        fun x ↦ (gradient (quadWitnessObj y₂) x + γ • x) +
          (y₂ - y₁) • EuclideanSpace.basisFun (Fin 2) ℝ 0 by
      ext x i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_quadWitnessObj,
          EuclideanSpace.basisFun_apply]
        ring
      · simp [gradient_quadWitnessObj, EuclideanSpace.basisFun_apply]]
    exact fderiv_add_const _
  refine isApproxIndistinguishable_objPerturb (convexOn_univ_quadWitnessObj _)
    (contDiff_quadWitnessObj _) (convexOn_univ_quadWitnessObj _) (contDiff_quadWitnessObj _)
    hγ (div_pos zero_lt_two hε) hε (Δ₁ := 1) (fun θ ↦ by
      simp only [gradient_quadWitnessObj, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
        PiLp.single_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_one,
        Fin.reduceEq, mul_zero, sub_self, abs_zero, add_zero]
      cases D 0 <;> cases D' 0 <;> norm_num) (by norm_num)
    (fun θ ↦ by
      rw [hfd _ (if D' 0 then 1 else 0)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity)))
    (fun θ ↦ by
      rw [hfd _ (if D 0 then 1 else 0)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity)))

/-- **Negative sharpness witness (insufficient noise scale)**: `lam = 1 / (2 * ε)` fails
`(ε, 0)`-DP for every `γ > 0` and `ε > 0`. -/
theorem not_isDifferentiallyPrivate_bool_quadWitnessObj_small_lam {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) : ¬ IsDifferentiallyPrivate (fun (D : Fin 2 → Bool) ↦
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 2)) (1 / (2 * ε))).map
        (objPerturbMinimizer (quadWitnessObj (if D 0 then (1 : ℝ) else 0)) γ)) ε 0 := by
  intro hDP
  let lam : ℝ := 1 / (2 * ε)
  have hlam : 0 < lam := one_div_pos.mpr (mul_pos zero_lt_two hε)
  -- Step 1: Test adjacent datasets `D = (true, true)` and `D' = (false, true)` on the
  -- half-space `A = {θ | 1 / (1 + γ) ≤ θ 0}`.
  let D : Fin 2 → Bool := fun _ ↦ true
  let D' : Fin 2 → Bool := Function.update D 0 false
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 1 / (1 + γ) ≤ θ 0}
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hInd := ((isDifferentiallyPrivate_iff _ _ _).mp hDP D D'
    (adjacentDatasets_update D 0 false)).approxIndistinguishableReal hAm
  -- Step 2: Evaluate the pushforward measure of `A` as a 1D Laplace tail probability.
  have heval : ∀ y : ℝ, ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 2)) lam).map
      (objPerturbMinimizer (quadWitnessObj y) γ)).real A =
        (TauCeti.Probability.laplaceMeasure (0 : ℝ) lam).real (Set.Iic (y - 1)) := fun y ↦ by
    have hprob := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hlam 0
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Iic (y - 1) else univ
    have hSm : MeasurableSet S := MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> [exact measurableSet_Iic; exact MeasurableSet.univ]
    have hpre : objPerturbMinimizer (quadWitnessObj y) γ ⁻¹' A = (WithLp.ofLp) ⁻¹' S := by
      ext w
      let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(y - w 0) / (1 + γ), -w 1 / γ]
      have hθ₀ := (objPerturbMinimizer_quadWitnessObj y hγ w θ₀).mpr ⟨rfl, rfl⟩
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, hθ₀, S, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      have h1γ : 0 < 1 + γ := by linarith only [hγ]
      refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Set.mem_Iic]
          linarith only [(div_le_div_iff_of_pos_right h1γ).mp h]
        · simp
      · have h0 : w 0 ≤ y - 1 := by simpa using h 0
        exact (div_le_div_iff_of_pos_right h1γ).mpr (by linarith only [h0])
    rw [map_measureReal_apply (measurable_objPerturbMinimizer (convexOn_univ_quadWitnessObj y)
        ((contDiff_quadWitnessObj y).differentiable (by norm_num)) hγ) hAm,
      hpre, laplaceEuclideanMeasure_def,
      map_measureReal_apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ))
        (hSm.preimage (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))),
      show (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
          ((WithLp.ofLp) ⁻¹' S) = S by rfl,
      measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_two]
    simp only [measureReal_def, Fin.isValue, ↓reduceIte, Fin.reduceEq, WithLp.ofLp_zero,
      Pi.zero_apply, measure_univ, mul_one]
  -- Step 3: Compare `1 / 2 ≤ exp ε * (exp (-2 * ε) / 2)` to contradict `ε > 0`.
  have hD_val : ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 2)) lam).map
      (objPerturbMinimizer (quadWitnessObj (if D 0 then 1 else 0)) γ)).real A = 1 / 2 := by
    simp only [D, ↓reduceIte, heval 1, sub_self,
      TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hlam le_rfl, zero_div, Real.exp_zero]
  have hD'_val : ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 2)) lam).map
      (objPerturbMinimizer (quadWitnessObj (if D' 0 then 1 else 0)) γ)).real A =
      Real.exp (-(2 * ε)) / 2 := by
    simp only [D, D', Function.update_self, Bool.false_eq_true, ↓reduceIte, heval 0, zero_sub]
    rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hlam (by norm_num)]
    congr 2
    simp only [lam, sub_zero]
    field_simp
  have hle := hInd.1
  rw [hD_val, hD'_val, add_zero] at hle
  have hexp : 1 ≤ Real.exp (-ε) := by
    linarith only [hle, show Real.exp ε * (Real.exp (-(2 * ε)) / 2) = Real.exp (-ε) / 2 by
      rw [mul_div_assoc', ← Real.exp_add]
      congr 2
      ring]
  linarith only [Real.log_nonneg hexp, Real.log_exp (-ε), hε]

/-- **Sharpness at `γ = 0` (non-existence of minimizer)** for `quadWitnessObj 0` at `w = e₁`. -/
theorem not_exists_isMinOn_quadWitnessObj_zero : ¬ ∃ θ : EuclideanSpace ℝ (Fin 2),
    IsMinOn (regPerturbObj (quadWitnessObj 0) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1)) Set.univ θ :=
  fun ⟨θ, hθ⟩ ↦ by
    let θ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![0, regPerturbObj (quadWitnessObj 0) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) θ - 1]
    linarith only [isMinOn_iff.mp hθ θ' (Set.mem_univ _),
      show regPerturbObj (quadWitnessObj 0) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) θ' =
        regPerturbObj (quadWitnessObj 0) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) θ - 1 by
          simp [regPerturbObj_def, quadWitnessObj_def, PiLp.inner_apply,
            EuclideanSpace.basisFun_apply, θ']]

/-- **Sharpness at `γ = 0` (non-uniqueness of minimizers)** for `quadWitnessObj 0` at `w = 0`. -/
theorem not_existsUnique_isMinOn_quadWitnessObj_zero :
    ¬ ∃! θ : EuclideanSpace ℝ (Fin 2), IsMinOn (regPerturbObj (quadWitnessObj 0) 0 0) Set.univ θ :=
  fun ⟨_, _, huniq⟩ ↦ by
    have hnn : ∀ v, 0 ≤ regPerturbObj (quadWitnessObj 0) 0 0 v := fun v ↦ by
      simp only [regPerturbObj_def, quadWitnessObj_def, sub_zero, zero_div, zero_mul, add_zero,
        inner_zero_left]
      exact div_nonneg (sq_nonneg (v 0)) zero_le_two
    have hmin0 : IsMinOn (regPerturbObj (quadWitnessObj 0) 0 0) Set.univ 0 := isMinOn_iff.mpr
      fun v _ ↦ by
        rw [show regPerturbObj (quadWitnessObj 0) 0 0 0 = 0 by
          simp [regPerturbObj_def, quadWitnessObj_def]]
        exact hnn v
    have hmin1 : IsMinOn (regPerturbObj (quadWitnessObj 0) 0 0) Set.univ
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) := isMinOn_iff.mpr fun v _ ↦ by
      rw [show regPerturbObj (quadWitnessObj 0) 0 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 by
        simp [regPerturbObj_def, quadWitnessObj_def, EuclideanSpace.basisFun_apply]]
      exact hnn v
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      ((huniq 0 hmin0).trans (huniq _ hmin1).symm)
    simp [EuclideanSpace.basisFun_apply] at h1

end ObjectivePerturbationWitnesses
end InformationTheory
