/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Moments.Variance

/-!
# Continuous and Vector-Valued Randomized Ball Smoothing

Extends `PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing` to continuous
Banach- and Hilbert-valued mappings, Rademacher Jacobian representations, Shamir constant
sharpness, Hilbert-space variance identities, and mini-batch spherical sampling.

## Main declarations (`namespace NonsmoothOptimization`)

* **Vector smoothing & convex invariance**: `vecBallSmooth`, `map_vecBallSmooth`,
  `inner_vecBallSmooth_eq_ballSmoothedFun`, `euclideanSpace_vecBallSmooth_apply`,
  `vecBallSmooth_mem_of_closed_convex`, `vecBallSmooth_mem_of_closed_convex_forall`.
* **Spherical Jacobian & $C^1$ smoothing**: `onePointJacobianEst`, `twoPointJacobianEst`,
  `vecSphereSmoothJac`, `integral_twoPointJacobianEst_eq_vecSphereSmoothJac`,
  `continuous_vecSphereSmoothJac`, `hasFDerivAt_vecBallSmooth`, `fderiv_vecBallSmooth`,
  `contDiff_vecBallSmooth`, adjoint formulas, `hasGradientAt_ballSmoothedFun_of_continuous`,
  `gradient_ballSmoothedFun_of_continuous`, `contDiff_ballSmoothedFun_of_continuous`.
* **Lipschitz & smoothness bounds**: `norm_vecBallSmooth_sub_self_le`,
  `lipschitzWith_vecBallSmooth`, `norm_fderiv_vecBallSmooth_le`,
  `norm_fderiv_vecBallSmooth_sub_le` (sharp $k_1 = 1$), `lipschitzWith_fderiv_vecBallSmooth`.
* **Rademacher representation**: `nonDiffBallSet`, `ae_differentiableAt_ball_shift`,
  `uniformBallMeasure_nonDiffBallSet_eq_zero`, `integrable_fderiv_comp_ball_shift`,
  `fderiv_vecBallSmooth_eq_integral_fderiv`.
* **Sharpness, variance & mini-batches**: `lipschitzWith_mul_inner`,
  `integral_norm_twoPointEstimator_sq_linear`, `one_le_of_forall_twoPointEstimator_sq_le`,
  `integral_norm_sub_mean_sq_le`, `uniformSphereBatchMeasure`,
  `integral_empiricalAvg_uniformSphereBatchMeasure`,
  `integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure`,
  `integral_norm_empiricalAvg_sq_uniformSphereBatchMeasure`.
* **Witnesses**: `vecBallSmooth_abs_nonneg_witness`, `vecBallSmooth_closedBall_witness`,
  `exists_vecBallSmooth_not_mem_unitSphere_witness`.

## References

* Wenjie Li, Mohamad Assaad, *Distributed Zeroth-Order Stochastic Optimization in Time-varying
  Networks*, arXiv:2105.12597 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti
  TauCeti.Probability Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Private Measure & Continuity Helpers -/

section Helpers
section Geom
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_ball_shift (ε : ℝ) (x : E) : Continuous (fun u : E ↦ x + ε • u) :=
  continuous_const.add (continuous_const.smul continuous_id)

private lemma continuous_sphere_shift (ε : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ x + ε • (u : E)) :=
  continuous_const.add (continuous_const.smul continuous_subtypeVal)

private lemma norm_smulRight_innerSL_sphere_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : sphere (0 : E) 1) (y : F) :
    ‖ContinuousLinearMap.smulRight (innerSL ℝ (u : E)) y‖ ≤ ‖y‖ := by
  refine opNorm_le_bound _ (norm_nonneg y) fun w ↦ ?_
  simp only [smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg y)).trans_eq <| by
    rw [norm_eq_of_mem_sphere u, one_mul, mul_comm]

private lemma add_smul_mem_closedBall {x z u : E} {ε : ℝ}
    (hz : z ∈ ball x 1) (hu : u ∈ closedBall (0 : E) 1) :
    z + ε • u ∈ closedBall x (|ε| + 1) := by
  rw [mem_closedBall, dist_eq_norm, show z + ε • u - x = (z - x) + ε • u by abel]
  have hz1 : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using hz
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hle : ‖(z - x) + ε • u‖ ≤ ‖z - x‖ + |ε| * ‖u‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (z - x) (ε • u)
  linarith [mul_le_mul_of_nonneg_left hu1 (abs_nonneg ε)]

private lemma continuous_smulRight_innerSL [FiniteDimensional ℝ E] {α F : Type*}
    [TopologicalSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F] {a : α → E} {b : α → F}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t ↦ ContinuousLinearMap.smulRight (innerSL ℝ (a t)) (b t)) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous.comp
    ((InnerProductSpace.toDual ℝ E).continuous.comp ha)).clm_apply hb
end Geom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isProbBall : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
  isProbabilityMeasure_uniformBallMeasure zero_le_one

private lemma integrable_ball_of_continuous {G : Type*} [NormedAddCommGroup G]
    {f : E → G} (hf : Continuous f) : Integrable f (uniformBallMeasure (0 : E) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C <| by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu; exact hC u hu

private lemma integrable_ball_shift {G : Type*} [NormedAddCommGroup G] {f : E → G}
    (hf : Continuous f) (ε : ℝ) (x : E) :
    Integrable (fun u : E ↦ f (x + ε • u)) (uniformBallMeasure (0 : E) 1) :=
  integrable_ball_of_continuous (hf.comp (continuous_ball_shift ε x))

private lemma integrable_sphere_of_continuous {G : Type*} [NormedAddCommGroup G]
    {f : sphere (0 : E) 1 → G} (hf : Continuous f) : Integrable f (uniformSphereMeasure E) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun u ↦ hC u trivial)
end Helpers

/-! ### 2. Vector-Valued Uniform Ball Smoothing & Closed Convex Invariance -/

section VectorBallSmooth
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vector-valued uniform ball smoothing `𝔼_{u ~ Unif(B(0, 1))} [g (x + ε • u)]`. -/
def vecBallSmooth (ε : ℝ) (g : E → F) (x : E) : F :=
  ∫ u, g (x + ε • u) ∂uniformBallMeasure (0 : E) 1

theorem vecBallSmooth_def (ε : ℝ) (g : E → F) (x : E) :
    vecBallSmooth ε g x = ∫ u, g (x + ε • u) ∂uniformBallMeasure (0 : E) 1 := (rfl)

@[simp, grind =] theorem vecBallSmooth_zero [CompleteSpace F] (g : E → F) (x : E) :
    vecBallSmooth 0 g x = g x := by
  have := isProbBall (E := E)
  rw [vecBallSmooth_def]; simp only [zero_smul, add_zero, integral_const, probReal_univ, one_smul]

@[simp] theorem vecBallSmooth_const [CompleteSpace F] (ε : ℝ) (c : F) (x : E) :
    vecBallSmooth ε (fun _ ↦ c) x = c := by
  have := isProbBall (E := E); rw [vecBallSmooth_def, integral_const, probReal_univ, one_smul]

@[simp, grind =] theorem vecBallSmooth_neg (ε : ℝ) (g : E → F) (x : E) :
    vecBallSmooth ε (-g) x = -vecBallSmooth ε g x := by simp [vecBallSmooth_def, integral_neg]

@[simp] theorem vecBallSmooth_smul (ε c : ℝ) (g : E → F) (x : E) :
    vecBallSmooth ε (fun z ↦ c • g z) x = c • vecBallSmooth ε g x := by
  simp [vecBallSmooth_def, integral_smul]

theorem vecBallSmooth_add {g₁ g₂ : E → F} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (ε : ℝ) (x : E) :
    vecBallSmooth ε (g₁ + g₂) x = vecBallSmooth ε g₁ x + vecBallSmooth ε g₂ x := by
  simpa only [vecBallSmooth_def, Pi.add_apply] using
    integral_add (integrable_ball_shift hg₁ ε x) (integrable_ball_shift hg₂ ε x)

@[simp, grind =] theorem vecBallSmooth_eq_ballSmoothedFun (ε : ℝ) (g : E → ℝ) (x : E) :
    vecBallSmooth ε g x = ballSmoothedFun ε g x := by rw [vecBallSmooth_def, ballSmoothedFun_def]

theorem map_vecBallSmooth [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (L : F →L[ℝ] G) {g : E → F} (hg : Continuous g) (ε : ℝ) (x : E) :
    L (vecBallSmooth ε g x) = vecBallSmooth ε (fun z ↦ L (g z)) x :=
  (L.integral_comp_comm (integrable_ball_shift hg ε x)).symm

theorem inner_vecBallSmooth_eq_ballSmoothedFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : E → H} (hg : Continuous g)
    (ε : ℝ) (x : E) (w : H) :
    ⟪w, vecBallSmooth ε g x⟫ = ballSmoothedFun ε (fun z ↦ ⟪w, g z⟫) x := by
  rw [← vecBallSmooth_eq_ballSmoothedFun]; exact map_vecBallSmooth (innerSL ℝ w) hg ε x

theorem euclideanSpace_vecBallSmooth_apply {ι : Type*} [Fintype ι]
    {g : E → EuclideanSpace ℝ ι} (hg : Continuous g) (ε : ℝ) (x : E) (i : ι) :
    (vecBallSmooth ε g x).ofLp i = ballSmoothedFun ε (fun z ↦ (g z).ofLp i) x := by
  rw [← vecBallSmooth_eq_ballSmoothedFun]; exact map_vecBallSmooth (EuclideanSpace.proj i) hg ε x

/-- **Closed convex set invariance of `vecBallSmooth`** (local). -/
theorem vecBallSmooth_mem_of_closed_convex [CompleteSpace F] {Y : Set F}
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) {g : E → F} (hg : Continuous g)
    {ε : ℝ} (hε : 0 ≤ ε) {x : E} (hmem : ∀ z ∈ closedBall x ε, g z ∈ Y) :
    vecBallSmooth ε g x ∈ Y := by
  have := isProbBall (E := E)
  by_contra hnot
  obtain ⟨l, α, hlY, hlx⟩ := geometric_hahn_banach_closed_point hY_conv hY_closed hnot
  have hle : ∫ u, l (g (x + ε • u)) ∂uniformBallMeasure (0 : E) 1 ≤ α := by
    rw [← show (∫ _ : E, α ∂uniformBallMeasure (0 : E) 1) = α by simp]
    refine integral_mono_ae (integrable_ball_shift (l.continuous.comp hg) ε x)
      (integrable_const α) ?_
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
    refine (hlY _ (hmem _ ?_)).le
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (by simpa using hu : ‖u‖ ≤ 1) hε).trans_eq (mul_one ε)
  linarith [show l (vecBallSmooth ε g x) = _ from
    (l.integral_comp_comm (integrable_ball_shift hg ε x)).symm]

/-- **Closed convex set invariance of `vecBallSmooth`** (global). -/
theorem vecBallSmooth_mem_of_closed_convex_forall [CompleteSpace F] {Y : Set F}
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) {g : E → F} (hg : Continuous g)
    {ε : ℝ} (hε : 0 ≤ ε) (hmem : ∀ z : E, g z ∈ Y) (x : E) :
    vecBallSmooth ε g x ∈ Y :=
  vecBallSmooth_mem_of_closed_convex hY_closed hY_conv hg hε (fun z _ ↦ hmem z)
end VectorBallSmooth

/-! ### 3. Spherical Boundary Jacobian Estimators & $C^1$ Differentiability -/

section JacobianDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One-point spherical Jacobian estimator `(d / ε) • (g (x + ε • v) ⊗ v)`. -/
def onePointJacobianEst (g : E → F) (ε : ℝ) (x v : E) : E →L[ℝ] F :=
  ((finrank ℝ E : ℝ) / ε) • ContinuousLinearMap.smulRight (innerSL ℝ v) (g (x + ε • v))

theorem onePointJacobianEst_def (g : E → F) (ε : ℝ) (x v : E) :
    onePointJacobianEst g ε x v =
      ((finrank ℝ E : ℝ) / ε) • ContinuousLinearMap.smulRight (innerSL ℝ v) (g (x + ε • v)) :=
  (rfl)

@[simp, grind =] theorem onePointJacobianEst_apply (g : E → F) (ε : ℝ) (x v w : E) :
    onePointJacobianEst g ε x v w = ((finrank ℝ E : ℝ) / ε) • (⟪v, w⟫ • g (x + ε • v)) := (rfl)

@[simp, grind =] theorem onePointJacobianEst_zero_radius (g : E → F) (x v : E) :
    onePointJacobianEst g 0 x v = 0 := by simp [onePointJacobianEst_def]

/-- Symmetric two-point spherical Jacobian estimator
`(d / (2 * ε)) • ((g (x + ε • v) - g (x - ε • v)) ⊗ v)`. -/
def twoPointJacobianEst (g : E → F) (ε : ℝ) (x v : E) : E →L[ℝ] F :=
  ((finrank ℝ E : ℝ) / (2 * ε)) •
    ContinuousLinearMap.smulRight (innerSL ℝ v) (g (x + ε • v) - g (x - ε • v))

theorem twoPointJacobianEst_def (g : E → F) (ε : ℝ) (x v : E) :
    twoPointJacobianEst g ε x v = ((finrank ℝ E : ℝ) / (2 * ε)) •
      ContinuousLinearMap.smulRight (innerSL ℝ v) (g (x + ε • v) - g (x - ε • v)) := (rfl)

@[simp, grind =] theorem twoPointJacobianEst_apply (g : E → F) (ε : ℝ) (x v w : E) :
    twoPointJacobianEst g ε x v w =
      ((finrank ℝ E : ℝ) / (2 * ε)) • (⟪v, w⟫ • (g (x + ε • v) - g (x - ε • v))) := (rfl)

@[simp, grind =] theorem twoPointJacobianEst_zero_radius (g : E → F) (x v : E) :
    twoPointJacobianEst g 0 x v = 0 := by simp [twoPointJacobianEst_def]

@[simp, grind =] theorem twoPointJacobianEst_neg_dir (g : E → F) (ε : ℝ) (x v : E) :
    twoPointJacobianEst g ε x (-v) = twoPointJacobianEst g ε x v := by
  ext w; simp only [twoPointJacobianEst_apply, inner_neg_left, neg_smul, ← smul_neg, neg_sub]
  rw [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]

section PointwiseAdjoints
variable [FiniteDimensional ℝ E]

/-- Continuity of `u ↦ onePointJacobianEst g ε x u` on the unit sphere. -/
theorem continuous_onePointJacobianEst {g : E → F} (hg : Continuous g) (ε : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ onePointJacobianEst g ε x (u : E)) :=
  (continuous_smulRight_innerSL continuous_subtypeVal
    (hg.comp (continuous_sphere_shift ε x))).const_smul ((finrank ℝ E : ℝ) / ε)

/-- Continuity of `u ↦ twoPointJacobianEst g ε x u` on the unit sphere. -/
theorem continuous_twoPointJacobianEst {g : E → F} (hg : Continuous g) (ε : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ twoPointJacobianEst g ε x (u : E)) :=
  (continuous_smulRight_innerSL continuous_subtypeVal
    ((hg.comp (continuous_sphere_shift ε x)).sub
      (hg.comp (continuous_const.sub (continuous_subtypeVal.const_smul ε))))).const_smul
    ((finrank ℝ E : ℝ) / (2 * ε))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp, grind =] theorem onePointJacobianEst_adjoint_apply (g : E → H) (ε : ℝ) (x v : E) (w : H) :
    (onePointJacobianEst g ε x v).adjoint w =
      ((finrank ℝ E : ℝ) / ε) • (⟪w, g (x + ε • v)⟫ • v) := by
  refine ext_inner_right ℝ fun u ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [onePointJacobianEst_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (g (x + ε • v)) w]; ring

@[simp, grind =] theorem twoPointJacobianEst_adjoint_apply (g : E → H) (ε : ℝ) (x v : E) (w : H) :
    (twoPointJacobianEst g ε x v).adjoint w = twoPointEstimator (fun z ↦ ⟪w, g z⟫) ε x v := by
  refine ext_inner_right ℝ fun u ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [twoPointJacobianEst_apply, twoPointEstimator_def, inner_sub_left,
    real_inner_smul_left, real_inner_comm _ w]; ring
end PointwiseAdjoints
end JacobianDefs

section SphericalJacobian
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Expected one-point spherical Jacobian `𝔼_{u ~ Unif(S(0, 1))} [onePointJacobianEst g ε x u]`. -/
def vecSphereSmoothJac (ε : ℝ) (g : E → F) (x : E) : E →L[ℝ] F :=
  ∫ u : sphere (0 : E) 1, onePointJacobianEst g ε x (u : E) ∂uniformSphereMeasure E

theorem vecSphereSmoothJac_def (ε : ℝ) (g : E → F) (x : E) :
    vecSphereSmoothJac ε g x =
      ∫ u : sphere (0 : E) 1, onePointJacobianEst g ε x (u : E) ∂uniformSphereMeasure E := (rfl)

@[simp, grind =] theorem vecSphereSmoothJac_zero_radius (g : E → F) (x : E) :
    vecSphereSmoothJac 0 g x = 0 := by simp [vecSphereSmoothJac_def]

theorem integrable_onePointJacobianEst {g : E → F} (hg : Continuous g) (ε : ℝ) (x : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ onePointJacobianEst g ε x (u : E))
      (uniformSphereMeasure E) :=
  integrable_sphere_of_continuous (continuous_onePointJacobianEst hg ε x)

theorem integrable_twoPointJacobianEst {g : E → F} (hg : Continuous g) (ε : ℝ) (x : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ twoPointJacobianEst g ε x (u : E))
      (uniformSphereMeasure E) :=
  integrable_sphere_of_continuous (continuous_twoPointJacobianEst hg ε x)

theorem vecSphereSmoothJac_apply {g : E → F} (hg : Continuous g)
    (ε : ℝ) (x v : E) :
    vecSphereSmoothJac ε g x v =
      ∫ u : sphere (0 : E) 1, onePointJacobianEst g ε x (u : E) v ∂uniformSphereMeasure E :=
  ContinuousLinearMap.integral_apply (integrable_onePointJacobianEst hg ε x) v

/-- **Unbiasedness of the two-point spherical Jacobian estimator**. -/
theorem integral_twoPointJacobianEst_eq_vecSphereSmoothJac {g : E → F} (hg : Continuous g)
    (ε : ℝ) (x : E) :
    ∫ u : sphere (0 : E) 1, twoPointJacobianEst g ε x (u : E) ∂uniformSphereMeasure E =
      vecSphereSmoothJac ε g x := by
  by_cases hε : ε = 0; · subst hε; simp
  let hP : sphere (0 : E) 1 → E →L[ℝ] F := fun u ↦
    ContinuousLinearMap.smulRight (innerSL ℝ (u : E)) (g (x + ε • (u : E)))
  let hM : sphere (0 : E) 1 → E →L[ℝ] F := fun u ↦
    ContinuousLinearMap.smulRight (innerSL ℝ (u : E)) (g (x - ε • (u : E)))
  have hp : Continuous hP :=
    continuous_smulRight_innerSL continuous_subtypeVal (hg.comp (continuous_sphere_shift ε x))
  have hm : Continuous hM := continuous_smulRight_innerSL continuous_subtypeVal
    (hg.comp (continuous_const.sub (continuous_subtypeVal.const_smul ε)))
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmem : ∀ z ∈ sphere (0 : E) 1, negE z ∈ sphere (0 : E) 1 := fun z hz ↦ by simpa using hz
  have hmap := integral_map (μ := uniformSphereMeasure E)
    (negE.continuous.measurable.subtype_map hmem).aemeasurable hp.aestronglyMeasurable
  rw [negE.map_uniformSphereMeasure,
    show (fun u : sphere (0 : E) 1 ↦ hP (Subtype.map negE hmem u)) = fun u ↦ -hM u from
      funext fun u ↦ by ext w; simp [hP, hM, negE, smul_neg, ← sub_eq_add_neg],
    integral_neg] at hmap
  rw [vecSphereSmoothJac_def,
    show (fun u : sphere (0 : E) 1 ↦ twoPointJacobianEst g ε x (u : E)) =
      fun u ↦ ((finrank ℝ E : ℝ) / (2 * ε)) • (hP u - hM u) from
      funext fun u ↦ by ext w; simp [hP, hM, smul_sub],
    integral_smul, integral_sub (integrable_sphere_of_continuous hp)
      (integrable_sphere_of_continuous hm),
    show ∫ u, hM u ∂uniformSphereMeasure E = -∫ u, hP u ∂uniformSphereMeasure E by
      rw [hmap, neg_neg], sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    show (fun u : sphere (0 : E) 1 ↦ onePointJacobianEst g ε x (u : E)) =
      fun u ↦ ((finrank ℝ E : ℝ) / ε) • hP u from rfl, integral_smul]
  congr 1; field_simp [hε]

private lemma dual_comp_vecSphereSmoothJac [CompleteSpace F] (l : F →L[ℝ] ℝ)
    {g : E → F} (hg : Continuous g) (ε : ℝ) (x v : E) :
    l (vecSphereSmoothJac ε g x v) =
      ⟪((finrank ℝ E : ℝ) / ε) •
          ∫ u : sphere (0 : E) 1, l (g (x + ε • (u : E))) • (u : E) ∂uniformSphereMeasure E,
        v⟫ := by
  have hint : Integrable (fun u : sphere (0 : E) 1 ↦ onePointJacobianEst g ε x (u : E) v)
      (uniformSphereMeasure E) :=
    (ContinuousLinearMap.apply ℝ F v).integrable_comp (integrable_onePointJacobianEst hg ε x)
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ l (g (x + ε • (u : E))) • (u : E)) :=
    ((l.continuous.comp hg).comp (continuous_sphere_shift ε x)).smul continuous_subtypeVal
  rw [vecSphereSmoothJac_apply hg ε x v, ← l.integral_comp_comm hint, real_inner_smul_left,
    real_inner_comm, ← integral_inner (integrable_sphere_of_continuous hcont), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    simp only [onePointJacobianEst_apply, map_smul, smul_eq_mul, real_inner_smul_right,
      real_inner_comm (u : E) v]; ring)

/-- One-point and two-point spherical gradient estimators share the same expectation. -/
theorem integral_onePointEstimator_eq_integral_twoPointEstimator
    {g : E → ℝ} (hg : Continuous g) (ε : ℝ) (x : E) :
    ((finrank ℝ E : ℝ) / ε) •
        ∫ u : sphere (0 : E) 1, g (x + ε • (u : E)) • (u : E) ∂uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂uniformSphereMeasure E := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have h2cont : Continuous (fun u : sphere (0 : E) 1 ↦ twoPointEstimator g ε x (u : E)) := by
    simp only [twoPointEstimator_def]
    exact (((hg.comp (continuous_sphere_shift ε x)).sub (hg.comp (continuous_const.sub
      (continuous_subtypeVal.const_smul ε)))).smul continuous_subtypeVal).const_smul
      ((finrank ℝ E : ℝ) / (2 * ε))
  have h1 := dual_comp_vecSphereSmoothJac (ContinuousLinearMap.id ℝ ℝ) hg ε x v
  simp only [ContinuousLinearMap.id_apply] at h1
  rw [← integral_twoPointJacobianEst_eq_vecSphereSmoothJac hg ε x,
    ContinuousLinearMap.integral_apply (integrable_twoPointJacobianEst hg ε x) v] at h1
  rw [← h1, real_inner_comm, ← integral_inner (integrable_sphere_of_continuous h2cont)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    simp only [twoPointJacobianEst_apply, twoPointEstimator_def, smul_eq_mul,
      real_inner_smul_right, real_inner_comm (u : E) v]; ring)

/-- Continuity of `x ↦ vecSphereSmoothJac ε g x` for continuous `g : E → F`. -/
theorem continuous_vecSphereSmoothJac {g : E → F} (hg : Continuous g) (ε : ℝ) :
    Continuous (vecSphereSmoothJac ε g) := by
  rw [continuous_iff_continuousAt]; intro x
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (|ε| + 1)).exists_bound_of_continuousOn hg.continuousOn
  refine continuousAt_of_dominated (μ := uniformSphereMeasure E)
    (bound := fun _ ↦ |(finrank ℝ E : ℝ) / ε| * max C 0)
    (Eventually.of_forall fun z ↦ (continuous_onePointJacobianEst hg ε z).aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall fun u ↦
      ((continuous_smulRight_innerSL (a := fun _ : E ↦ (u : E)) continuous_const
        (hg.comp (continuous_id.add continuous_const))).const_smul
        ((finrank ℝ E : ℝ) / ε)).continuousAt)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
  refine Eventually.of_forall fun u ↦ ?_
  rw [onePointJacobianEst_def, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_smulRight_innerSL_sphere_le u _).trans
    ((hC _ (add_smul_mem_closedBall hz (sphere_subset_closedBall u.property))).trans
        (le_max_left C 0)))
    (abs_nonneg _)

private lemma hasFDerivAt_vecBallSmooth_of_contDiff_lipschitz [CompleteSpace F]
    (h1 : 1 ≤ finrank ℝ E) {h : E → F} {M : ℝ≥0} (hh : ContDiff ℝ 1 h) (hM : LipschitzWith M h)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (vecBallSmooth ε h) (vecSphereSmoothJac ε h x) x := by
  set μB := uniformBallMeasure (0 : E) 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall x (|ε| + 1)).exists_bound_of_continuousOn
    (hh.continuous_fderiv one_ne_zero).continuousOn
  have hF_deriv : HasFDerivAt (vecBallSmooth ε h) (∫ u, fderiv ℝ h (x + ε • u) ∂μB) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μB)
      (F := fun z u ↦ h (z + ε • u)) (F' := fun z u ↦ fderiv ℝ h (z + ε • u))
      (x₀ := x) (s := ball x 1) (bound := fun _ ↦ max B 0)
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      (Eventually.of_forall fun z ↦
        (hh.continuous.comp (continuous_ball_shift ε z)).aestronglyMeasurable)
      (integrable_ball_shift hh.continuous ε x)
      ((hh.continuous_fderiv one_ne_zero).comp (continuous_ball_shift ε x)).aestronglyMeasurable
      (by filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu z hz
          exact (hB _ (add_smul_mem_closedBall hz hu)).trans (le_max_left B 0))
      (integrable_const _) (Eventually.of_forall fun u z _ ↦ by
        simpa [Function.comp_def] using (hh.differentiable one_ne_zero (z + ε • u)).hasFDerivAt.comp
          z ((hasFDerivAt_id z).add_const (ε • u)))
  refine hF_deriv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  by_contra hne
  have hAn : ‖(∫ u, fderiv ℝ h (x + ε • u) ∂μB) v - vecSphereSmoothJac ε h x v‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ _ hAn
  have hcomp_deriv : HasFDerivAt (ballSmoothedFun ε (fun z ↦ l (h z)))
      (l.comp (∫ u, fderiv ℝ h (x + ε • u) ∂μB)) x := by
    rw [show ballSmoothedFun ε (fun z ↦ l (h z)) = fun z ↦ l (vecBallSmooth ε h z) from
      funext fun z ↦ by rw [← vecBallSmooth_eq_ballSmoothedFun, map_vecBallSmooth l hh.continuous]]
    exact l.hasFDerivAt.comp x hF_deriv
  have hlip : LipschitzWith (‖l‖₊ * M) (fun z ↦ l (h z)) := l.lipschitzWith.comp hM
  have huniq := congrArg (fun T : E →L[ℝ] ℝ ↦ T v)
    (hcomp_deriv.unique (hasGradientAt_ballSmoothedFun h1 hlip hε x).hasFDerivAt)
  have hl_eq : l ((∫ u, fderiv ℝ h (x + ε • u) ∂μB) v) = l (vecSphereSmoothJac ε h x v) := by
    rw [dual_comp_vecSphereSmoothJac l hh.continuous ε x v,
      integral_onePointEstimator_eq_integral_twoPointEstimator (g := fun z ↦ l (h z))
        (l.continuous.comp hh.continuous)]
    simpa [InnerProductSpace.toDual_apply_apply] using huniq
  exact hAn (hl.symm.trans (by rw [map_sub, hl_eq, sub_self]))

/-- **Fréchet differentiability of `vecBallSmooth` for arbitrary continuous Banach-valued maps**. -/
theorem hasFDerivAt_vecBallSmooth [CompleteSpace F] {g : E → F} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (vecBallSmooth ε g) (vecSphereSmoothJac ε g x) x := by
  by_cases h0 : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 h0
    exact hasFDerivAt_iff_isLittleO_nhds_zero.2 <| Asymptotics.isLittleO_iff.2 fun c _ ↦
      Eventually.of_forall fun h ↦ by simp [Subsingleton.elim h 0]
  have h1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 h0
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
  have := isProbBall (E := E)
  set d : ℝ := (finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
  let χ : ContDiffBump x := ⟨ε + 1, ε + 2, by positivity, by linarith⟩
  let gCut : E → F := fun z ↦ χ z • g z
  have hgCut_cont : Continuous gCut := χ.continuous.smul hg
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.smul_right.exists_bound_of_continuous hgCut_cont
  have hagree (z : E) (hz : z ∈ closedBall x (ε + 1)) : gCut z = g z := by
    simp [gCut, χ.one_of_mem_closedBall hz]
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let h : ℕ → E → F := fun n ↦ (ρ n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] gCut
  have h_c1 (n : ℕ) : ContDiff ℝ 1 (h n) := ((ρ n).hasCompactSupport_normed
    (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ) ((ρ n).contDiff_normed (n := 1))
    hgCut_cont.locallyIntegrable
  have h_lip (n : ℕ) : ∃ M : ℝ≥0, LipschitzWith M (h n) := ⟨_, ((ρ n).hasCompactSupport_normed
    (μ := volume)).lipschitzWith_convolution_left ((ρ n).contDiff_normed (n := 1))
    hgCut_cont.locallyIntegrable hB⟩
  have h_unif : TendstoUniformly h gCut atTop := ContDiffBump.tendstoUniformly_normed_convolution
    (ContDiffBump.tendsto_rOut_shrinking one_pos)
    (χ.hasCompactSupport.smul_right.uniformContinuous_of_continuous hgCut_cont)
  have hval_lim (z : E) :
      Tendsto (fun n : ℕ ↦ vecBallSmooth ε (h n) z) atTop (𝓝 (vecBallSmooth ε gCut z)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [Metric.tendstoUniformly_iff.1 h_unif (δ / 2) (by positivity)] with n hn
    rw [dist_eq_norm, vecBallSmooth_def, vecBallSmooth_def, ← integral_sub
      (integrable_ball_shift (h_c1 n).continuous ε z) (integrable_ball_shift hgCut_cont ε z)]
    exact ((norm_integral_le_of_norm_le (integrable_const (δ / 2)) (Eventually.of_forall fun u ↦ by
      rw [← dist_eq_norm, dist_comm]; exact (hn _).le)).trans_eq (by simp)).trans_lt
      (half_lt_self hδ)
  have hjac_unif : TendstoUniformly (fun n z ↦ vecSphereSmoothJac ε (h n) z)
      (fun z ↦ vecSphereSmoothJac ε gCut z) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro δ hδ
    filter_upwards [Metric.tendstoUniformly_iff.1 h_unif (δ * ε / (2 * d))
      (by positivity)] with n hn z
    rw [dist_eq_norm, vecSphereSmoothJac_def, vecSphereSmoothJac_def, ← integral_sub
      (integrable_onePointJacobianEst hgCut_cont ε z)
      (integrable_onePointJacobianEst (h_c1 n).continuous ε z)]
    refine ((norm_integral_le_of_norm_le (integrable_const (δ / 2))
      (Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)).trans_lt (half_lt_self hδ)
    rw [show onePointJacobianEst gCut ε z (u : E) - onePointJacobianEst (h n) ε z (u : E) =
        (d / ε) • ContinuousLinearMap.smulRight (innerSL ℝ (u : E))
          (gCut (z + ε • (u : E)) - h n (z + ε • (u : E))) by ext w; simp [d, smul_sub],
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ d / ε)]
    exact (mul_le_mul_of_nonneg_left ((norm_smulRight_innerSL_sphere_le u _).trans
      (show ‖gCut (z + ε • (u : E)) - h n (z + ε • (u : E))‖ ≤ δ * ε / (2 * d) by
        rw [← dist_eq_norm]; exact (hn _).le)) (by positivity)).trans_eq
      (by field_simp [hε.ne', hd_pos.ne'])
  have hderiv_cut := hasFDerivAt_of_tendstoUniformly hjac_unif (fun n z ↦ let ⟨_, hM⟩ := h_lip n
    hasFDerivAt_vecBallSmooth_of_contDiff_lipschitz h1 (h_c1 n) hM hε z) hval_lim x
  have hloc : vecBallSmooth ε g =ᶠ[𝓝 x] vecBallSmooth ε gCut := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
    exact (hagree _ (by simpa [abs_of_pos hε] using add_smul_mem_closedBall (ε := ε) hz hu)).symm
  rw [show vecSphereSmoothJac ε g x = vecSphereSmoothJac ε gCut x from
    integral_congr_ae (Eventually.of_forall fun u ↦ by
      have hmem : x + ε • (u : E) ∈ closedBall x (ε + 1) := by
        simpa [abs_of_pos hε] using add_smul_mem_closedBall (x := x) (z := x) (ε := ε)
          (mem_ball_self one_pos) (sphere_subset_closedBall u.property)
      simp only [onePointJacobianEst_def, hagree _ hmem])]
  exact hderiv_cut.congr_of_eventuallyEq hloc

/-- Explicit formula for `fderiv ℝ (vecBallSmooth ε g) x` as `vecSphereSmoothJac ε g x`. -/
theorem fderiv_vecBallSmooth [CompleteSpace F] {g : E → F} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (vecBallSmooth ε g) x = vecSphereSmoothJac ε g x :=
  (hasFDerivAt_vecBallSmooth hg hε x).fderiv

/-- Everywhere differentiability of `vecBallSmooth ε g` for continuous `g` and `0 < ε`. -/
theorem differentiable_vecBallSmooth [CompleteSpace F] {g : E → F} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : Differentiable ℝ (vecBallSmooth ε g) :=
  fun x ↦ (hasFDerivAt_vecBallSmooth hg hε x).differentiableAt

/-- **Continuous differentiability ($C^1$) of `vecBallSmooth ε g`** for continuous `g : E → F`. -/
theorem contDiff_vecBallSmooth [CompleteSpace F] {g : E → F} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (vecBallSmooth ε g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_vecBallSmooth hg hε, ?_⟩
  rw [show fderiv ℝ (vecBallSmooth ε g) = vecSphereSmoothJac ε g from
    funext fun x ↦ fderiv_vecBallSmooth hg hε x]
  exact continuous_vecSphereSmoothJac hg ε

/-- Adjoint evaluation of `vecSphereSmoothJac` recovers the expected two-point scalar gradient. -/
theorem vecSphereSmoothJac_adjoint_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : E → H} (hg : Continuous g) (ε : ℝ) (x : E)
    (w : H) :
    (vecSphereSmoothJac ε g x).adjoint w =
      ∫ u : sphere (0 : E) 1,
        twoPointEstimator (fun z ↦ ⟪w, g z⟫) ε x (u : E) ∂uniformSphereMeasure E := by
  rw [← integral_onePointEstimator_eq_integral_twoPointEstimator (continuous_const.inner hg) ε x]
  refine ext_inner_right ℝ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  exact dual_comp_vecSphereSmoothJac (innerSL ℝ w) hg ε x v

/-- Continuity of `x ↦ 𝔼_{u ~ Unif(S(0, 1))} [twoPointEstimator g ε x u]` for continuous `g`. -/
theorem continuous_integral_twoPointEstimator {g : E → ℝ} (hg : Continuous g) (ε : ℝ) :
    Continuous (fun x : E ↦
      ∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂uniformSphereMeasure E) := by
  rw [show (fun x : E ↦ ∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E)
      ∂uniformSphereMeasure E) = fun x ↦ (vecSphereSmoothJac ε g x).adjoint (1 : ℝ) from
    funext fun x ↦ by simpa using (vecSphereSmoothJac_adjoint_apply hg ε x (1 : ℝ)).symm]
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.comp
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_vecSphereSmoothJac hg ε))

/-- **One-point spherical gradient formula for continuous ball smoothing** (no Lipschitz bound). -/
theorem hasGradientAt_ballSmoothedFun_onePoint_of_continuous {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasGradientAt (ballSmoothedFun ε g)
      (((finrank ℝ E : ℝ) / ε) •
        ∫ u : sphere (0 : E) 1, g (x + ε • (u : E)) • (u : E) ∂uniformSphereMeasure E) x := by
  have hf := hasFDerivAt_vecBallSmooth hg hε x
  rw [show vecBallSmooth ε g = ballSmoothedFun ε g from
    funext fun z ↦ vecBallSmooth_eq_ballSmoothedFun ε g z] at hf
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    rw [InnerProductSpace.toDual_apply_apply]
    exact dual_comp_vecSphereSmoothJac (ContinuousLinearMap.id ℝ ℝ) hg ε x v)

/-- **Continuous-function scalar ball smoothing gradient formula** (two-point form). -/
theorem hasGradientAt_ballSmoothedFun_of_continuous {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasGradientAt (ballSmoothedFun ε g)
      (∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂uniformSphereMeasure E) x := by
  rw [← integral_onePointEstimator_eq_integral_twoPointEstimator hg ε x]
  exact hasGradientAt_ballSmoothedFun_onePoint_of_continuous hg hε x

theorem gradient_ballSmoothedFun_of_continuous {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    gradient (ballSmoothedFun ε g) x =
      ∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂uniformSphereMeasure E :=
  (hasGradientAt_ballSmoothedFun_of_continuous hg hε x).gradient

theorem gradient_ballSmoothedFun_onePoint_of_continuous {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    gradient (ballSmoothedFun ε g) x =
      ((finrank ℝ E : ℝ) / ε) •
        ∫ u : sphere (0 : E) 1, g (x + ε • (u : E)) • (u : E) ∂uniformSphereMeasure E :=
  (hasGradientAt_ballSmoothedFun_onePoint_of_continuous hg hε x).gradient

theorem differentiable_ballSmoothedFun_of_continuous {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : Differentiable ℝ (ballSmoothedFun ε g) :=
  fun x ↦ (hasGradientAt_ballSmoothedFun_of_continuous hg hε x).differentiableAt

/-- **Continuous differentiability ($C^1$) of `ballSmoothedFun ε g`** for continuous `g`. -/
theorem contDiff_ballSmoothedFun_of_continuous {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (ballSmoothedFun ε g) := by
  simpa only [show vecBallSmooth ε g = ballSmoothedFun ε g from
    funext fun z ↦ vecBallSmooth_eq_ballSmoothedFun ε g z] using contDiff_vecBallSmooth hg hε

theorem fderiv_vecBallSmooth_adjoint_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : E → H} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (x : E) (w : H) :
    (fderiv ℝ (vecBallSmooth ε g) x).adjoint w =
      gradient (ballSmoothedFun ε (fun z ↦ ⟪w, g z⟫)) x := by
  rw [fderiv_vecBallSmooth hg hε x, vecSphereSmoothJac_adjoint_apply hg ε x w,
    gradient_ballSmoothedFun_of_continuous (continuous_const.inner hg) hε x]

/-! ### 4. Lipschitz Preservation and Sharp Operator-Norm Smoothness Bounds -/

/-- **Uniform approximation bound for `vecBallSmooth`**: `‖vecBallSmooth ε g x - g x‖ ≤ L * ε`. -/
theorem norm_vecBallSmooth_sub_self_le [CompleteSpace F] {g : E → F} {L : ℝ≥0}
    (hg : LipschitzWith L g) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    ‖vecBallSmooth ε g x - g x‖ ≤ (L : ℝ) * ε := by
  have := isProbBall (E := E)
  rw [vecBallSmooth_def, show g x = ∫ _ : E, g x ∂uniformBallMeasure (0 : E) 1 by simp,
    ← integral_sub (integrable_ball_shift hg.continuous ε x) (integrable_const (g x))]
  refine (norm_integral_le_of_norm_le (integrable_const ((L : ℝ) * ε)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  exact (show ‖g (x + ε • u) - g x‖ ≤ (L : ℝ) * (ε * ‖u‖) by
    simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hε] using hg.dist_le_mul (x + ε • u) x
    ).trans <| (by gcongr : (L : ℝ) * (ε * ‖u‖) ≤ (L : ℝ) * (ε * 1)).trans_eq (by ring)

theorem norm_vecBallSmooth_sub_vecBallSmooth_le {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g)
    (ε : ℝ) (x z : E) :
    ‖vecBallSmooth ε g x - vecBallSmooth ε g z‖ ≤ (L : ℝ) * ‖x - z‖ := by
  have := isProbBall (E := E)
  rw [vecBallSmooth_def, vecBallSmooth_def, ← integral_sub
    (integrable_ball_shift hg.continuous ε x) (integrable_ball_shift hg.continuous ε z)]
  refine (norm_integral_le_of_norm_le (integrable_const ((L : ℝ) * ‖x - z‖))
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
  simpa [dist_eq_norm] using hg.dist_le_mul (x + ε • u) (z + ε • u)

theorem lipschitzWith_vecBallSmooth {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g) (ε : ℝ) :
    LipschitzWith L (vecBallSmooth ε g) :=
  LipschitzWith.of_dist_le_mul fun x z ↦ by
    simpa [dist_eq_norm] using norm_vecBallSmooth_sub_vecBallSmooth_le hg ε x z

theorem norm_fderiv_vecBallSmooth_le {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g)
    (ε : ℝ) (x : E) : ‖fderiv ℝ (vecBallSmooth ε g) x‖ ≤ (L : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_vecBallSmooth hg ε)

/-- **Sharp `k_1 = 1` operator-norm Lipschitz bound on the smoothed Jacobian**. -/
theorem norm_fderiv_vecBallSmooth_sub_le [CompleteSpace F] {g : E → F} {L : ℝ≥0}
    (hg : LipschitzWith L g) {ε : ℝ} (hε : 0 < ε) (x z : E) :
    ‖fderiv ℝ (vecBallSmooth ε g) x - fderiv ℝ (vecBallSmooth ε g) z‖ ≤
      (Real.sqrt (finrank ℝ E) * (L : ℝ) / ε) * ‖x - z‖ := by
  by_cases h0 : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 h0
    rw [show fderiv ℝ (vecBallSmooth ε g) x - fderiv ℝ (vecBallSmooth ε g) z = 0 by
      ext v; simp [Subsingleton.elim v 0], norm_zero]; positivity
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w := (fderiv ℝ (vecBallSmooth ε g) x - fderiv ℝ (vecBallSmooth ε g) z) v
  obtain ⟨l, hl_norm, hlw⟩ := exists_dual_vector'' ℝ w
  let hl_fun : E → ℝ := fun y ↦ l (g y)
  have hl_lip : LipschitzWith L hl_fun := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, ← map_sub]
    exact (l.le_opNorm _).trans <| (mul_le_mul hl_norm
      (by simpa [dist_eq_norm] using hg.dist_le_mul a b) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hdual (y : E) : l (fderiv ℝ (vecBallSmooth ε g) y v) =
      ⟪∫ u : sphere (0 : E) 1, twoPointEstimator hl_fun ε y (u : E) ∂uniformSphereMeasure E,
        v⟫ := by
    rw [fderiv_vecBallSmooth hg.continuous hε y, dual_comp_vecSphereSmoothJac l hg.continuous ε y v,
      integral_onePointEstimator_eq_integral_twoPointEstimator hl_lip.continuous ε y]
  have hG_lip := (lipschitzWith_integral_twoPointEstimator (Nat.one_le_iff_ne_zero.2 h0)
    hl_lip hε).dist_le_mul x z
  rw [dist_eq_norm, dist_eq_norm] at hG_lip
  calc ‖w‖ = l w := by simpa using hlw.symm
    _ = ⟪(∫ u : sphere (0 : E) 1, twoPointEstimator hl_fun ε x (u : E) ∂uniformSphereMeasure E) -
          (∫ u : sphere (0 : E) 1, twoPointEstimator hl_fun ε z (u : E) ∂uniformSphereMeasure E),
          v⟫ := by simp only [w, sub_apply, map_sub, hdual, inner_sub_left]
    _ ≤ ‖_‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ((Real.sqrt (finrank ℝ E) * (L : ℝ) / ε) * ‖x - z‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hG_lip (norm_nonneg v)

theorem lipschitzWith_fderiv_vecBallSmooth [CompleteSpace F] {g : E → F} {L : ℝ≥0}
    (hg : LipschitzWith L g) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨Real.sqrt (finrank ℝ E) * (L : ℝ) / ε, by positivity⟩
      (fderiv ℝ (vecBallSmooth ε g)) :=
  LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_fderiv_vecBallSmooth_sub_le hg hε x z
end SphericalJacobian

/-! ### 5. Rademacher Integral Representation of the Smoothed Jacobian -/

section NonDiffBallSetDef
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Points `u ∈ closedBall (0 : E) 1` where `g` is not Fréchet differentiable at `x + ε • u`. -/
def nonDiffBallSet (g : E → F) (ε : ℝ) (x : E) : Set E :=
  {u : E | u ∈ closedBall (0 : E) 1 ∧ ¬ DifferentiableAt ℝ g (x + ε • u)}

theorem nonDiffBallSet_def (g : E → F) (ε : ℝ) (x : E) :
    nonDiffBallSet g ε x =
      {u : E | u ∈ closedBall (0 : E) 1 ∧ ¬ DifferentiableAt ℝ g (x + ε • u)} := (rfl)

@[simp, grind =] theorem mem_nonDiffBallSet_iff (g : E → F) (ε : ℝ) (x u : E) :
    u ∈ nonDiffBallSet g ε x ↔
      u ∈ closedBall (0 : E) 1 ∧ ¬ DifferentiableAt ℝ g (x + ε • u) := Iff.rfl
end NonDiffBallSetDef

section RademacherRepresentation
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rademacher a.e. differentiability of `g` at shifted ball points `x + ε • u`. -/
theorem ae_differentiableAt_ball_shift [FiniteDimensional ℝ F] {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∀ᵐ u ∂uniformBallMeasure (0 : E) 1, DifferentiableAt ℝ g (x + ε • u) := by
  have hmap : uniformBallMeasure x ε = (uniformBallMeasure (0 : E) 1).map (fun u : E ↦ x + ε • u) :=
    by simpa [Function.comp_def, smul_eq_mul] using uniformBallMeasure_eq_map_unitBall x hε.le
  have hmeas : MeasurableSet {z : E | ¬ DifferentiableAt ℝ g z} :=
    (measurableSet_of_differentiableAt ℝ g).compl
  rw [ae_iff]
  simpa [Set.preimage] using show (uniformBallMeasure (0 : E) 1)
      ((fun u : E ↦ x + ε • u) ⁻¹' {z : E | ¬ DifferentiableAt ℝ g z}) = 0 by
    rw [← Measure.map_apply (continuous_ball_shift ε x).measurable hmeas, ← hmap]
    exact uniformBallMeasure_absolutelyContinuous hε.ne' hg.ae_differentiableAt

/-- `nonDiffBallSet g ε x` has zero uniform ball measure for Lipschitz `g`. -/
theorem uniformBallMeasure_nonDiffBallSet_eq_zero [FiniteDimensional ℝ F] {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    uniformBallMeasure (0 : E) 1 (nonDiffBallSet g ε x) = 0 :=
  measure_mono_null (t := {u : E | ¬ DifferentiableAt ℝ g (x + ε • u)}) (fun _ hu ↦ hu.2)
    (by simpa [ae_iff] using ae_differentiableAt_ball_shift hg hε x)

/-- Integrability of `u ↦ fderiv ℝ g (x + ε • u)` under `uniformBallMeasure (0 : E) 1`. -/
theorem integrable_fderiv_comp_ball_shift [FiniteDimensional ℝ F] {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (ε : ℝ) (x : E) :
    Integrable (fun u : E ↦ fderiv ℝ g (x + ε • u)) (uniformBallMeasure (0 : E) 1) := by
  borelize (E →L[ℝ] F)
  exact Integrable.of_bound
    ((measurable_fderiv ℝ g).comp (continuous_ball_shift ε x).measurable).aestronglyMeasurable
    (K : ℝ) (Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hg)

/-- **Rademacher integral representation of the smoothed Jacobian**. -/
theorem fderiv_vecBallSmooth_eq_integral_fderiv [FiniteDimensional ℝ F] {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (vecBallSmooth ε g) x =
      ∫ u, fderiv ℝ g (x + ε • u) ∂uniformBallMeasure (0 : E) 1 := by
  set μB := uniformBallMeasure (0 : E) 1; have := isProbBall (E := E)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.integral_apply (integrable_fderiv_comp_ball_shift hg ε x) v]
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_lim : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa [t, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))) (Eventually.of_forall ht_pos)
  let q : ℕ → E → F := fun n u ↦ (t n)⁻¹ • (g (x + t n • v + ε • u) - g (x + ε • u))
  have hlhs : Tendsto (fun n ↦ (t n)⁻¹ • (vecBallSmooth ε g (x + t n • v) - vecBallSmooth ε g x))
      atTop (𝓝 (fderiv ℝ (vecBallSmooth ε g) x v)) := by
    rw [fderiv_vecBallSmooth hg.continuous hε x]
    simpa [Function.comp_def, slope_def_module] using
      ((hasFDerivAt_vecBallSmooth hg.continuous hε x).hasLineDerivAt
        v).tendsto_slope_zero_right.comp ht_lim
  refine tendsto_nhds_unique (hlhs.congr fun n ↦ by
      rw [vecBallSmooth_def, vecBallSmooth_def, ← integral_sub
        (integrable_ball_shift hg.continuous ε (x + t n • v))
        (integrable_ball_shift hg.continuous ε x), ← integral_smul]) <|
    tendsto_integral_of_dominated_convergence (F := q) (fun _ ↦ (K : ℝ) * ‖v‖)
      (fun n ↦ (((hg.continuous.comp (continuous_ball_shift ε (x + t n • v))).sub
        (hg.continuous.comp (continuous_ball_shift ε x))).const_smul (t n)⁻¹).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun u ↦ ?_) ?_
  · dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos n).le)]
    have hlip := hg.dist_le_mul (x + t n • v + ε • u) (x + ε • u)
    rw [dist_eq_norm, dist_eq_norm, show x + t n • v + ε • u - (x + ε • u) = t n • v by abel,
      norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hlip
    exact (by gcongr : (t n)⁻¹ * ‖g (x + t n • v + ε • u) - g (x + ε • u)‖ ≤
      (t n)⁻¹ * ((K : ℝ) * (t n * ‖v‖))).trans_eq (by field_simp [(ht_pos n).ne'])
  · filter_upwards [ae_differentiableAt_ball_shift hg hε x] with u hu
    exact ((hu.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp ht_lim).congr
      fun n ↦ by simp [q, add_assoc, add_comm (t n • v)]
end RademacherRepresentation

/-! ### 6. Shamir Constant Sharpness, Variance Identity, and Mini-Batch Measure -/

section SharpnessAndVariance

/-- For `e : E` with `‖e‖ ≤ 1` and `L : ℝ≥0`, `z ↦ (L : ℝ) * ⟪e, z⟫` is `L`-Lipschitz. -/
theorem lipschitzWith_mul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ ≤ 1) (L : ℝ≥0) :
    LipschitzWith L (fun z : E ↦ (L : ℝ) * ⟪e, z⟫) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, ← mul_sub, ← inner_sub_right, abs_mul,
      abs_of_nonneg (NNReal.coe_nonneg L)]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (NNReal.coe_nonneg L)).trans
      ((by gcongr : (L : ℝ) * (‖e‖ * ‖a - b‖) ≤ (L : ℝ) * (1 * ‖a - b‖)).trans_eq (by rw [one_mul]))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact second moment of `twoPointEstimator` on a linear function**. -/
theorem integral_norm_twoPointEstimator_sq_linear {e : E} (he : ‖e‖ = 1) (L : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (x : E) :
    ∫ u : sphere (0 : E) 1,
        ‖twoPointEstimator (fun z ↦ L * ⟪e, z⟫) ε x (u : E)‖ ^ 2 ∂uniformSphereMeasure E =
      (finrank ℝ E : ℝ) * L ^ 2 := by
  have : Nontrivial E := ⟨e, 0, fun h ↦ by simp [h] at he⟩
  have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
  have hpt (u : sphere (0 : E) 1) :
      ‖twoPointEstimator (fun z ↦ L * ⟪e, z⟫) ε x (u : E)‖ ^ 2 =
        ((finrank ℝ E : ℝ) * L) ^ 2 * (⟪e, (u : E)⟫ * ⟪e, (u : E)⟫) := by
    rw [show twoPointEstimator (fun z ↦ L * ⟪e, z⟫) ε x (u : E) =
          ((finrank ℝ E : ℝ) * L * ⟪e, (u : E)⟫) • (u : E) by
        simp only [twoPointEstimator_def, inner_add_right, inner_sub_right, real_inner_smul_right,
          smul_smul]; congr 1; field_simp [hε]; ring,
      norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hpt]; rw [integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure e e,
    real_inner_self_eq_norm_sq, he]; field_simp [hd_pos.ne']

/-- **Sharpness lower bound `1 ≤ c` for Shamir's universal constant**. -/
theorem one_le_of_forall_twoPointEstimator_sq_le (h1 : 1 ≤ finrank ℝ E)
    {ε : ℝ} (hε : ε ≠ 0) {L : ℝ≥0} (hL : 0 < L) (x : E) {c : ℝ}
    (hc : ∀ h : E → ℝ, LipschitzWith L h →
      ∫ u : sphere (0 : E) 1, ‖twoPointEstimator h ε x (u : E)‖ ^ 2 ∂uniformSphereMeasure E ≤
        c * (finrank ℝ E : ℝ) * (L : ℝ) ^ 2) : 1 ≤ c := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hbound := hc (fun z ↦ (L : ℝ) * ⟪‖v‖⁻¹ • v, z⟫) (lipschitzWith_mul_inner he.le L)
  rw [integral_norm_twoPointEstimator_sq_linear he (L : ℝ) hε x] at hbound
  exact le_of_mul_le_mul_right (by linarith : 1 * ((finrank ℝ E : ℝ) * (L : ℝ) ^ 2) ≤
    c * ((finrank ℝ E : ℝ) * (L : ℝ) ^ 2))
    (mul_pos (Nat.cast_pos.2 (by omega)) (sq_pos_of_pos (NNReal.coe_pos.2 hL)))
end SharpnessAndVariance

section HilbertVariance
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integral_norm_add_const_sq [CompleteSpace H] {X : Ω → H} (hX : MemLp X 2 μ) (c : H) :
    ∫ a : Ω, ‖X a + c‖ ^ 2 ∂μ =
      (∫ a : Ω, ‖X a‖ ^ 2 ∂μ) + 2 * ⟪∫ a : Ω, X a ∂μ, c⟫ + ‖c‖ ^ 2 := by
  have hX_int : Integrable X μ := hX.integrable one_le_two
  have hcross_int : Integrable (fun a : Ω ↦ 2 * ⟪X a, c⟫) μ := by
    simpa [real_inner_comm] using ((innerSL ℝ c).integrable_comp hX_int).const_mul (2 : ℝ)
  have hsum_int : Integrable (fun a : Ω ↦ ‖X a‖ ^ 2 + 2 * ⟪X a, c⟫) μ :=
    hX.norm.integrable_sq.add hcross_int
  have hcross : ∫ a : Ω, 2 * ⟪X a, c⟫ ∂μ = 2 * ⟪∫ a : Ω, X a ∂μ, c⟫ := by
    rw [integral_const_mul, show (fun a : Ω ↦ ⟪X a, c⟫) = fun a ↦ ⟪c, X a⟫ from
      funext fun a ↦ real_inner_comm c (X a), integral_inner hX_int c, real_inner_comm]
  rw [show (fun a : Ω ↦ ‖X a + c‖ ^ 2) = fun a ↦ (‖X a‖ ^ 2 + 2 * ⟪X a, c⟫) + ‖c‖ ^ 2 from
      funext fun a ↦ norm_add_sq_real (X a) c,
    integral_add hsum_int (integrable_const _), integral_add hX.norm.integrable_sq hcross_int,
    hcross, integral_const, probReal_univ, one_smul]

/-- Hilbert-space variance is bounded above by the second moment. -/
theorem integral_norm_sub_mean_sq_le {X : Ω → H} (hX : MemLp X 2 μ) :
    ∫ a : Ω, ‖X a - ∫ b : Ω, X b ∂μ‖ ^ 2 ∂μ ≤ ∫ a : Ω, ‖X a‖ ^ 2 ∂μ := by
  rw [hX.integral_norm_sub_integral_sq]; linarith [sq_nonneg ‖∫ a : Ω, X a ∂μ‖]
end HilbertVariance

section MiniBatchSphere
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

private lemma integral_norm_sum_mean_zero_sq_pi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ξ : α → H} (hξ : MemLp ξ 2 ν)
    (hξ_mean : ∫ u, ξ u ∂ν = 0) (Q : ℕ) :
    (∫ v : Fin Q → α, ‖∑ q : Fin Q, ξ (v q)‖ ^ 2 ∂Measure.pi (fun _ : Fin Q ↦ ν)) =
      (Q : ℝ) * ∫ u : α, ‖ξ u‖ ^ 2 ∂ν := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    let μQ : Measure (Fin Q → α) := Measure.pi (fun _ : Fin Q ↦ ν)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (Q + 1) ↦ α) 0
    have hmp : MeasurePreserving e.symm (ν.prod μQ) (Measure.pi (fun _ : Fin (Q + 1) ↦ ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (Q + 1) ↦ ν) 0).symm
    let S : (Fin Q → α) → H := fun w ↦ ∑ j : Fin Q, ξ (w j)
    have hS_lp : MemLp S 2 μQ := memLp_finsetSum Finset.univ fun j _ ↦
      hξ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin Q ↦ ν) j)
    have hprod_lp : MemLp (fun p : α × (Fin Q → α) ↦ ξ p.1 + S p.2) 2 (ν.prod μQ) :=
      (hξ.comp_measurePreserving measurePreserving_fst).add
        (hS_lp.comp_measurePreserving measurePreserving_snd)
    rw [← hmp.integral_comp e.symm.measurableEmbedding
        (fun v : Fin (Q + 1) → α ↦ ‖∑ q : Fin (Q + 1), ξ (v q)‖ ^ 2),
      show (fun p : α × (Fin Q → α) ↦ ‖∑ q : Fin (Q + 1), ξ (e.symm p q)‖ ^ 2) =
        fun p ↦ ‖ξ p.1 + S p.2‖ ^ 2 from funext fun ⟨u, w⟩ ↦ by simp [e, S, Fin.sum_univ_succ],
      integral_prod_symm _ hprod_lp.norm.integrable_sq]
    simp_rw [fun w : Fin Q → α ↦ show (∫ u : α, ‖ξ u + S w‖ ^ 2 ∂ν) =
        (∫ u : α, ‖ξ u‖ ^ 2 ∂ν) + ‖S w‖ ^ 2 by
      rw [integral_norm_add_const_sq hξ (S w), hξ_mean, inner_zero_left, mul_zero, add_zero]]
    rw [integral_add (integrable_const _) hS_lp.norm.integrable_sq, integral_const, probReal_univ,
      one_smul, ih, Nat.cast_add, Nat.cast_one]; ring

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product probability measure for `Q` i.i.d. draws from `uniformSphereMeasure E`. -/
def uniformSphereBatchMeasure (Q : ℕ) : Measure (Fin Q → sphere (0 : E) 1) :=
  Measure.pi (fun _ : Fin Q ↦ uniformSphereMeasure E)

theorem uniformSphereBatchMeasure_def (Q : ℕ) :
    uniformSphereBatchMeasure E Q = Measure.pi (fun _ : Fin Q ↦ uniformSphereMeasure E) := (rfl)

/-- For nontrivial `E`, `uniformSphereBatchMeasure E Q` is a probability measure. -/
instance isProbabilityMeasure_uniformSphereBatchMeasure [Nontrivial E] (Q : ℕ) :
    IsProbabilityMeasure (uniformSphereBatchMeasure E Q) := by
  rw [uniformSphereBatchMeasure_def]; infer_instance

theorem uniformSphereBatchMeasure_univ_pi (Q : ℕ)
    (s : Fin Q → Set (sphere (0 : E) 1)) :
    uniformSphereBatchMeasure E Q (Set.univ.pi s) = ∏ q : Fin Q, uniformSphereMeasure E (s q) := by
  rw [uniformSphereBatchMeasure_def, Measure.pi_pi]

theorem map_eval_uniformSphereBatchMeasure [Nontrivial E] {Q : ℕ} (q : Fin Q) :
    (uniformSphereBatchMeasure E Q).map (fun v : Fin Q → sphere (0 : E) 1 ↦ v q) =
      uniformSphereMeasure E :=
  (measurePreserving_eval (fun _ : Fin Q ↦ uniformSphereMeasure E) q).map_eq

/-- **Unbiasedness of empirical mini-batch averages** over `Q` i.i.d. uniform spherical draws. -/
theorem integral_empiricalAvg_uniformSphereBatchMeasure [Nontrivial E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : ℕ} (hQ : 0 < Q) {ξ : sphere (0 : E) 1 → G}
    (hξ : Integrable ξ (uniformSphereMeasure E)) :
    ∫ v : Fin Q → sphere (0 : E) 1, ((Q : ℝ)⁻¹ • ∑ q : Fin Q, ξ (v q))
        ∂uniformSphereBatchMeasure E Q =
      ∫ u : sphere (0 : E) 1, ξ u ∂uniformSphereMeasure E := by
  have hcomp_eq (q : Fin Q) :
      ∫ v : Fin Q → sphere (0 : E) 1, ξ (v q) ∂uniformSphereBatchMeasure E Q =
        ∫ u : sphere (0 : E) 1, ξ u ∂uniformSphereMeasure E := by
    have hmap := integral_map (μ := uniformSphereBatchMeasure E Q)
      (measurable_pi_apply q).aemeasurable
      (by rw [map_eval_uniformSphereBatchMeasure]; exact hξ.aestronglyMeasurable)
    rw [map_eval_uniformSphereBatchMeasure] at hmap; exact hmap.symm
  have hcomp_int (q : Fin Q) :
      Integrable (fun v : Fin Q → sphere (0 : E) 1 ↦ ξ (v q)) (uniformSphereBatchMeasure E Q) :=
    (measurePreserving_eval
      (fun _ : Fin Q ↦ uniformSphereMeasure E) q).integrable_comp_of_integrable hξ
  rw [integral_smul, integral_finsetSum _ fun q _ ↦ hcomp_int q]; simp_rw [hcomp_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hQ.ne'), one_smul]

/-- **`1 / Q` variance reduction identity** for Hilbert-valued empirical averages. -/
theorem integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure [Nontrivial E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : ℕ} (hQ : 0 < Q) {ξ : sphere (0 : E) 1 → H}
    (hξ : MemLp ξ 2 (uniformSphereMeasure E)) :
    ∫ v : Fin Q → sphere (0 : E) 1,
        ‖((Q : ℝ)⁻¹ • ∑ q : Fin Q, ξ (v q)) -
          ∫ u : sphere (0 : E) 1, ξ u ∂uniformSphereMeasure E‖ ^ 2
        ∂uniformSphereBatchMeasure E Q =
      (Q : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
        ‖ξ u - ∫ u' : sphere (0 : E) 1, ξ u' ∂uniformSphereMeasure E‖ ^ 2
        ∂uniformSphereMeasure E := by
  set m : H := ∫ u : sphere (0 : E) 1, ξ u ∂uniformSphereMeasure E
  let η : sphere (0 : E) 1 → H := fun u ↦ ξ u - m
  have hη_lp : MemLp η 2 (uniformSphereMeasure E) := hξ.sub (memLp_const m)
  have hη_mean : ∫ u, η u ∂uniformSphereMeasure E = 0 := by
    rw [integral_sub (hξ.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hdiff (v : Fin Q → sphere (0 : E) 1) :
      ((Q : ℝ)⁻¹ • ∑ q : Fin Q, ξ (v q)) - m = (Q : ℝ)⁻¹ • ∑ q : Fin Q, η (v q) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hQ_ne, one_smul]
  simp_rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg Q)), mul_pow]
  rw [integral_const_mul, uniformSphereBatchMeasure_def,
    integral_norm_sum_mean_zero_sq_pi hη_lp hη_mean Q]
  field_simp [hQ_ne]; rfl

/-- **Second-moment decomposition for empirical mini-batch averages**. -/
theorem integral_norm_empiricalAvg_sq_uniformSphereBatchMeasure [Nontrivial E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : ℕ} (hQ : 0 < Q) {ξ : sphere (0 : E) 1 → H}
    (hξ : MemLp ξ 2 (uniformSphereMeasure E)) :
    ∫ v : Fin Q → sphere (0 : E) 1,
        ‖(Q : ℝ)⁻¹ • ∑ q : Fin Q, ξ (v q)‖ ^ 2 ∂uniformSphereBatchMeasure E Q =
      ‖∫ u : sphere (0 : E) 1, ξ u ∂uniformSphereMeasure E‖ ^ 2 +
        (Q : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
          ‖ξ u - ∫ u' : sphere (0 : E) 1, ξ u' ∂uniformSphereMeasure E‖ ^ 2
          ∂uniformSphereMeasure E := by
  have havg_lp : MemLp (fun v : Fin Q → sphere (0 : E) 1 ↦ (Q : ℝ)⁻¹ • ∑ q : Fin Q, ξ (v q)) 2
      (uniformSphereBatchMeasure E Q) :=
    (memLp_finsetSum Finset.univ fun q _ ↦ hξ.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin Q ↦ uniformSphereMeasure E) q)).const_smul (Q : ℝ)⁻¹
  have hvar := havg_lp.integral_norm_sub_integral_sq
  rw [integral_empiricalAvg_uniformSphereBatchMeasure E hQ (hξ.integrable one_le_two)] at hvar
  linarith [integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure E hQ hξ]
end MiniBatchSphere

/-! ### 7. Nontrivial Witnesses (Positive & Negative) -/

section Witnesses

/-- Positive witness on `ℝ`: `vecBallSmooth` of `|·|` stays in `[0, ∞)`. -/
theorem vecBallSmooth_abs_nonneg_witness :
    vecBallSmooth (E := ℝ) 1 (fun z : ℝ ↦ |z|) 0 ∈ Set.Ici (0 : ℝ) :=
  vecBallSmooth_mem_of_closed_convex_forall isClosed_Ici (convex_Ici 0) continuous_abs
    zero_le_one (fun z ↦ abs_nonneg z) 0

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: contraction stays in `closedBall 0 1`. -/
theorem vecBallSmooth_closedBall_witness :
    vecBallSmooth (E := EuclideanSpace ℝ (Fin 2)) 1
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖z‖)⁻¹ • z) 0 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hg_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖z‖)⁻¹ • z) :=
    ((continuous_const.add continuous_norm).inv₀
      (fun z ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne')).smul continuous_id
  refine vecBallSmooth_mem_of_closed_convex_forall isClosed_closedBall (convex_closedBall 0 1)
    hg_cont zero_le_one (fun z ↦ ?_) 0
  have hpos : 0 < 1 + ‖z‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    inv_mul_le_iff₀ hpos]; linarith

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: a continuous map taking values in the closed
non-convex unit circle `S¹` whose uniform ball smoothing leaves `S¹`. -/
theorem exists_vecBallSmooth_not_mem_unitSphere_witness :
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous g ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), g z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      vecBallSmooth 1 g 0 ∉ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let t : E2 → ℝ := fun z ↦ z.ofLp 0
  let g : E2 → E2 := fun z ↦
    WithLp.toLp 2 ![(1 - t z ^ 2) / (1 + t z ^ 2), 2 * t z / (1 + t z ^ 2)]
  have ht_cont : Continuous t := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hden (z : E2) : 1 + t z ^ 2 ≠ 0 := by positivity
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_const.sub (ht_cont.pow 2)).div
          (continuous_const.add (ht_cont.pow 2)) hden
      · exact (continuous_const.mul ht_cont).div (continuous_const.add (ht_cont.pow 2)) hden)
  have hg_sphere (z : E2) : g z ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖g z‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; have := hden z; field_simp; ring
    nlinarith [norm_nonneg (g z)]
  refine ⟨g, hg_cont, hg_sphere, fun hw_mem ↦ ?_⟩
  set μB := uniformBallMeasure (0 : E2) 1; have := isProbBall (E := E2)
  set w : E2 := vecBallSmooth 1 g 0
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw_mem
  have hw_eq : w = ∫ u : E2, g u ∂μB := by
    rw [show w = vecBallSmooth 1 g 0 from rfl, vecBallSmooth_def]; simp [μB]
  let φ : E2 → ℝ := fun u ↦ 1 - ⟪w, g u⟫
  have hφ_cont : Continuous φ := continuous_const.sub (continuous_const.inner hg_cont)
  have hφ_nonneg (u : E2) : 0 ≤ φ u := by
    have h1 := (le_abs_self ⟪w, g u⟫).trans (abs_real_inner_le_norm w (g u))
    rw [hw_norm, mem_sphere_zero_iff_norm.1 (hg_sphere u), mul_one] at h1; dsimp [φ]; linarith
  have hφ_ae : φ =ᵐ[μB] 0 :=
    (integral_eq_zero_iff_of_nonneg hφ_nonneg (integrable_ball_of_continuous hφ_cont)).1 <| by
      rw [integral_sub (integrable_const (1 : ℝ)) (integrable_ball_of_continuous
        (continuous_const.inner hg_cont)), integral_const, probReal_univ, one_smul,
        integral_inner (integrable_ball_of_continuous hg_cont), ← hw_eq,
        real_inner_self_eq_norm_sq, hw_norm]; norm_num
  let s : Set E2 := ball (0 : E2) 1 ∩ {u : E2 | φ u ≠ 0}
  have hs_open : IsOpen s := isOpen_ball.inter (isClosed_eq hφ_cont continuous_const).isOpen_compl
  have hs_null : (volume : Measure E2) s = 0 := by
    have hμs : μB s = 0 := measure_mono_null (fun _ hu ↦ hu.2) (ae_iff.1 hφ_ae)
    rw [show μB = (volume (ball (0 : E2) 1))⁻¹ • (volume : Measure E2).restrict (ball (0 : E2) 1) by
        simp [μB, uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond],
      FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply hs_open.measurableSet,
      Set.inter_eq_left.2 Set.inter_subset_left, smul_eq_mul, mul_eq_zero] at hμs
    exact hμs.resolve_left (ENNReal.inv_ne_zero.2 measure_ball_lt_top.ne)
  have hg_const (u : E2) (hu : u ∈ ball (0 : E2) 1) : g u = w := by
    have hφu : φ u = 0 := by
      by_contra hne; exact (hs_open.measure_pos (volume : Measure E2) ⟨u, hu, hne⟩).ne' hs_null
    have hsq : ‖g u - w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 (hg_sphere u), hw_norm, real_inner_comm,
        show ⟪w, g u⟫ = 1 by dsimp only [φ] at hφu; linarith]; ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
  let u₁ : E2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hu₁ : u₁ ∈ ball (0 : E2) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖u₁‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [u₁]
    nlinarith [norm_nonneg u₁]
  have heq := congrArg (fun z : E2 ↦ z.ofLp 1) ((hg_const 0 (mem_ball_self one_pos)).trans
    (hg_const u₁ hu₁).symm)
  norm_num [g, t, u₁] at heq
end Witnesses

end NonsmoothOptimization
