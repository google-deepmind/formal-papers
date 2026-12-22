/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BanachLocalTheory.BanachMazur
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing

import PaperLib.Probability.Concentration.PoincareExponential
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Dual-Norm Moment Bounds for Spherical Two-Point Gradient Estimators

General-norm and dual-norm moment infrastructure for randomized ball smoothing and the symmetric
two-point spherical gradient estimator on finite-dimensional real inner product spaces `E`, paired
with an arbitrary real normed space `F` via `e : E ≃L[ℝ] F` (dual norm in `StrongDual ℝ F`).

## Main declarations (`namespace NonsmoothOptimization`)

* **Convexity, non-Euclidean bias, one-point unbiasedness**: `convexOn_ballSmoothedFun`,
  `abs_ballSmoothedFun_sub_le_of_equiv`, `integral_onePointEstimator_eq_gradient_ballSmoothedFun`.
* **Canonical dual functional & fourth-moment factor**: `dualOfInner` (`_def`, `_apply`,
  `_apply_equiv`, `_smul`, `_add`, `_neg`, `_sub`, `_zero`, `continuous_dualOfInner`,
  `norm_dualOfInner_le`, `norm_dualOfInner_refl`, `norm_dualOfInner_twoPointEstimator_le`,
  `norm_dualOfInner_twoPointEstimator_le_symm`), `sphereDualNormFourthMoment` (`_def`, `_nonneg`,
  `_le_of_bound`, `_le_norm_symm_sq`, `_refl`).
* **Fourth-moment concentration & Shamir (2017) Lemma 9**: `integral_twoPoint_diff_pow_four_le`,
  `integral_homog_twoPointEstimator_sq_le`, `integral_norm_dualOfInner_twoPointEstimator_sq_le`,
  `integral_norm_dualOfInner_twoPointEstimator_sq_le_of_equiv`,
  `integral_norm_dualOfInner_twoPointEstimator_sq_le_of_bound`.
* **`ℓ_2`/`ℓ_1` specializations** (`PiLp.idCLE`): `norm_piLp_idCLE_two_one_symm_le`,
  `norm_piLp_idCLE_two_one_le`, `norm_dualOfInner_piLp_idCLE_two_one_eq`,
  `norm_dualOfInner_piLp_idCLE_two_one_sphere_le`,
  `sphereDualNormFourthMoment_piLp_idCLE_two_one_le`,
  `integral_norm_dualOfInner_refl_twoPointEstimator_sq_le`,
  `integral_norm_dualOfInner_l1_twoPointEstimator_sq_le`.
* **Witnesses**: `exists_dualNormTwoPoint_witness`,
  `exists_dualOfInner_strict_lt_euclidean_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Convexity Preservation, Non-Euclidean Bias, and One-Point Unbiasedness -/

section OnePointAndConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lipschitzWith_of_equiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] F) {g : E → ℝ} {L_F : ℝ} (hL : 0 ≤ L_F)
    (hg : ∀ x y, |g x - g y| ≤ L_F * ‖e x - e y‖) :
    LipschitzWith ⟨L_F * ‖(e : E →L[ℝ] F)‖, by positivity⟩ g :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm]; change |g a - g b| ≤ (L_F * ‖(e : E →L[ℝ] F)‖) * ‖a - b‖
    calc |g a - g b| ≤ L_F * ‖(e : E →L[ℝ] F) (a - b)‖ := by rw [map_sub]; exact hg a b
      _ ≤ L_F * (‖(e : E →L[ℝ] F)‖ * ‖a - b‖) := by gcongr; exact (e : E →L[ℝ] F).le_opNorm _
      _ = (L_F * ‖(e : E →L[ℝ] F)‖) * ‖a - b‖ := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_sphere_twoPoint_diff [NormedSpace ℝ E] {g : E → ℝ} (hg : Continuous g)
    (ε : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ g (x + ε • (u : E)) - g (x - ε • (u : E))) :=
  (hg.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal))).sub
    (hg.comp (continuous_const.sub (continuous_const.smul continuous_subtypeVal)))

private lemma memLp_two_sphere_of_continuous {Y : Type*} [NormedAddCommGroup Y]
    {f : sphere (0 : E) 1 → Y} (hf : Continuous f) :
    MemLp f (ENNReal.ofReal 2) (uniformSphereMeasure E) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun u ↦ hC u trivial)

private lemma integrable_sphere_of_continuous {Y : Type*} [NormedAddCommGroup Y]
    {f : sphere (0 : E) 1 → Y} (hf : Continuous f) : Integrable f (uniformSphereMeasure E) :=
  (memLp_two_sphere_of_continuous hf).integrable (by norm_num)

/-- **Convexity preservation under ball smoothing** for continuous convex `g : E → ℝ`. -/
theorem convexOn_ballSmoothedFun {g : E → ℝ} (hg : Continuous g)
    (hconv : ConvexOn ℝ Set.univ g) (ε : ℝ) :
    ConvexOn ℝ Set.univ (ballSmoothedFun ε g) := by
  have h0 : ConvexOn ℝ Set.univ (fun z ↦ g z + (0 / 2 : ℝ) * ‖z‖ ^ 2) := by simpa using hconv
  simpa using convexOn_ballSmoothedFun_add_half_norm_sq hg h0 ε

/-- **Non-Euclidean uniform approximation bound for ball smoothing** under `e : E ≃L[ℝ] F`. -/
theorem abs_ballSmoothedFun_sub_le_of_equiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {g : E → ℝ} {L_F ε : ℝ} (hL : 0 ≤ L_F) (hε : 0 ≤ ε)
    (hg : ∀ x y, |g x - g y| ≤ L_F * ‖e x - e y‖) (x : E) :
    |ballSmoothedFun ε g x - g x| ≤ ε * L_F * ‖(e : E →L[ℝ] F)‖ :=
  (abs_ballSmoothedFun_sub_le (lipschitzWith_of_equiv e hL hg) hε x).trans_eq <| by
    change ε * (L_F * ‖(e : E →L[ℝ] F)‖) = _; ring

/-- **Unbiasedness of the one-point spherical gradient estimator.** -/
theorem integral_onePointEstimator_eq_gradient_ballSmoothedFun (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, ((finrank ℝ E : ℝ) / ε * g (x + ε • (u : E))) • (u : E)
        ∂uniformSphereMeasure E =
      gradient (ballSmoothedFun ε g) x := by
  rw [gradient_ballSmoothedFun h1 hg hε x]
  set μS := uniformSphereMeasure E; set d : ℝ := (finrank ℝ E : ℝ)
  let hPlus : sphere (0 : E) 1 → E := fun u ↦ (d / (2 * ε) * g (x + ε • (u : E))) • (u : E)
  let hMinus : sphere (0 : E) 1 → E := fun u ↦ (d / (2 * ε) * g (x - ε • (u : E))) • (u : E)
  have hPlus_cont : Continuous hPlus := (continuous_const.mul (hg.continuous.comp
    (continuous_const.add (continuous_const.smul continuous_subtypeVal)))).smul
    continuous_subtypeVal
  have hMinus_cont : Continuous hMinus := (continuous_const.mul (hg.continuous.comp
    (continuous_const.sub (continuous_const.smul continuous_subtypeVal)))).smul
    continuous_subtypeVal
  have hanti : ∫ u : sphere (0 : E) 1, hMinus u ∂μS = -∫ u : sphere (0 : E) 1, hPlus u ∂μS := by
    let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let φ : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun u hu ↦ by simpa using hu
    have hφ_meas : Measurable φ := f.continuous.measurable.subtype_map _
    have hmap := integral_map (μ := μS) hφ_meas.aemeasurable hPlus_cont.aestronglyMeasurable
    rw [f.map_uniformSphereMeasure] at hmap
    have hcomp (u : sphere (0 : E) 1) : hPlus (φ u) = -hMinus u := by
      have hφ_coe : (φ u : E) = -(u : E) := by simp only [φ]; rw [Subtype.map_coe]; simp [f]
      simp only [hPlus, hMinus, hφ_coe, smul_neg, ← sub_eq_add_neg]
    simp_rw [hcomp, integral_neg] at hmap; rw [hmap, neg_neg]
  have htwo_eq : (fun u : sphere (0 : E) 1 ↦ twoPointEstimator g ε x (u : E)) =
      fun u ↦ hPlus u - hMinus u := by
    ext u; simp only [twoPointEstimator_def, hPlus, hMinus, smul_smul, ← sub_smul]; congr 1; ring
  have hone_eq : (fun u : sphere (0 : E) 1 ↦ (d / ε * g (x + ε • (u : E))) • (u : E)) =
      fun u ↦ (2 : ℝ) • hPlus u := by
    ext u; simp only [hPlus, smul_smul]; congr 1; field_simp [hε.ne']
  rw [htwo_eq, hone_eq, integral_sub (integrable_sphere_of_continuous hPlus_cont)
    (integrable_sphere_of_continuous hMinus_cont), hanti, sub_neg_eq_add, integral_smul, two_smul]

end OnePointAndConvexity

/-! ### 2. Canonical Dual Functional and Spherical Fourth-Moment Factor -/

section DualFunctional

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical dual functional in `StrongDual ℝ F` representing `y ↦ ⟪v, e.symm y⟫`. -/
def dualOfInner (e : E ≃L[ℝ] F) (v : E) : StrongDual ℝ F :=
  (InnerProductSpace.toDualMap ℝ E v).comp e.symm.toContinuousLinearMap

/-- Unfolding formula for `dualOfInner`. -/
theorem dualOfInner_def (e : E ≃L[ℝ] F) (v : E) :
    dualOfInner e v = (InnerProductSpace.toDualMap ℝ E v).comp e.symm.toContinuousLinearMap := by
  rfl

@[simp, grind =] theorem dualOfInner_apply (e : E ≃L[ℝ] F) (v : E) (y : F) :
    dualOfInner e v y = ⟪v, e.symm y⟫ := by rfl

@[grind =] theorem dualOfInner_apply_equiv (e : E ≃L[ℝ] F) (v x : E) :
    dualOfInner e v (e x) = ⟪v, x⟫ := by simp [dualOfInner_apply]

@[simp, grind =] theorem dualOfInner_smul (e : E ≃L[ℝ] F) (c : ℝ) (v : E) :
    dualOfInner e (c • v) = c • dualOfInner e v := by ext y; simp [real_inner_smul_left]

@[simp, grind =] theorem dualOfInner_add (e : E ≃L[ℝ] F) (v₁ v₂ : E) :
    dualOfInner e (v₁ + v₂) = dualOfInner e v₁ + dualOfInner e v₂ := by ext y; simp [inner_add_left]

@[simp, grind =] theorem dualOfInner_neg (e : E ≃L[ℝ] F) (v : E) :
    dualOfInner e (-v) = -dualOfInner e v := by ext y; simp [inner_neg_left]

@[simp, grind =] theorem dualOfInner_sub (e : E ≃L[ℝ] F) (v₁ v₂ : E) :
    dualOfInner e (v₁ - v₂) = dualOfInner e v₁ - dualOfInner e v₂ := by ext y; simp [inner_sub_left]

@[simp, grind =] theorem dualOfInner_zero (e : E ≃L[ℝ] F) : dualOfInner e 0 = 0 := by ext y; simp

/-- Continuity of `dualOfInner e : E → StrongDual ℝ F`. -/
theorem continuous_dualOfInner (e : E ≃L[ℝ] F) : Continuous (dualOfInner e) :=
  (((ContinuousLinearMap.compL ℝ F E ℝ).flip e.symm.toContinuousLinearMap).continuous).comp
    (InnerProductSpace.toDualMap ℝ E).continuous

/-- Operator-norm upper bound `‖dualOfInner e v‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖v‖`. -/
theorem norm_dualOfInner_le (e : E ≃L[ℝ] F) (v : E) :
    ‖dualOfInner e v‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖v‖ := by
  rw [dualOfInner_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq <| by
    rw [(InnerProductSpace.toDualMap ℝ E).norm_map, mul_comm]

/-- Under `ContinuousLinearEquiv.refl ℝ E`, `‖dualOfInner (refl ℝ E) v‖ = ‖v‖`. -/
@[simp, grind =] theorem norm_dualOfInner_refl (v : E) :
    ‖dualOfInner (ContinuousLinearEquiv.refl ℝ E) v‖ = ‖v‖ := by
  have heq : dualOfInner (ContinuousLinearEquiv.refl ℝ E) v =
      InnerProductSpace.toDualMap ℝ E v := by ext y; rfl
  rw [heq, (InnerProductSpace.toDualMap ℝ E).norm_map]

/-- Pathwise dual-norm bound for `twoPointEstimator`. -/
theorem norm_dualOfInner_twoPointEstimator_le (e : E ≃L[ℝ] F)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E)
    (u : sphere (0 : E) 1) :
    ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ≤
      (finrank ℝ E : ℝ) * (M : ℝ) * ‖dualOfInner e (u : E)‖ := by
  have hdiff : |g (x + ε • (u : E)) - g (x - ε • (u : E))| ≤ 2 * ε * (M : ℝ) := by
    have hlip := hg.dist_le_mul (x + ε • (u : E)) (x - ε • (u : E))
    rw [Real.dist_eq, dist_eq_norm,
      show (x + ε • (u : E)) - (x - ε • (u : E)) = (2 * ε) • (u : E) by module, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε), norm_eq_of_mem_sphere u, mul_one] at hlip
    linarith
  rw [twoPointEstimator_def, smul_smul, dualOfInner_smul, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (finrank ℝ E : ℝ) / (2 * ε))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity))
    (norm_nonneg _)).trans_eq (by field_simp [hε.ne'])

/-- Pathwise dual-norm bound in terms of `‖(e.symm : F →L[ℝ] E)‖`. -/
theorem norm_dualOfInner_twoPointEstimator_le_symm (e : E ≃L[ℝ] F)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E)
    (u : sphere (0 : E) 1) :
    ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ≤
      (finrank ℝ E : ℝ) * (M : ℝ) * ‖(e.symm : F →L[ℝ] E)‖ :=
  (norm_dualOfInner_twoPointEstimator_le e hg hε x u).trans <| by
    have hu : ‖dualOfInner e (u : E)‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ := by
      simpa [norm_eq_of_mem_sphere u] using norm_dualOfInner_le e (u : E)
    gcongr

end DualFunctional

section SphereDualFourthMoment

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Square root of the spherical fourth moment `(𝔼 ‖dualOfInner e u‖ ^ 4) ^ (1 / 2)`. -/
def sphereDualNormFourthMoment (e : E ≃L[ℝ] F) : ℝ :=
  (∫ u : sphere (0 : E) 1, ‖dualOfInner e (u : E)‖ ^ 4 ∂uniformSphereMeasure E) ^ ((1 : ℝ) / 2)

/-- Unfolding formula for `sphereDualNormFourthMoment`. -/
theorem sphereDualNormFourthMoment_def (e : E ≃L[ℝ] F) :
    sphereDualNormFourthMoment e =
      (∫ u : sphere (0 : E) 1, ‖dualOfInner e (u : E)‖ ^ 4
        ∂uniformSphereMeasure E) ^ ((1 : ℝ) / 2) := by rfl

/-- Nonnegativity of `sphereDualNormFourthMoment`. -/
theorem sphereDualNormFourthMoment_nonneg (e : E ≃L[ℝ] F) : 0 ≤ sphereDualNormFourthMoment e :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

/-- Uniform spherical dual-norm bound implies `sphereDualNormFourthMoment e ≤ B ^ 2`. -/
theorem sphereDualNormFourthMoment_le_of_bound (e : E ≃L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ u : sphere (0 : E) 1, ‖dualOfInner e (u : E)‖ ≤ B) :
    sphereDualNormFourthMoment e ≤ B ^ 2 := by
  rw [sphereDualNormFourthMoment_def]
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _; simp [sq_nonneg B]
  · have hle : ∫ u : sphere (0 : E) 1, ‖dualOfInner e (u : E)‖ ^ 4 ∂uniformSphereMeasure E ≤
        B ^ 4 :=
      (integral_mono (integrable_sphere_of_continuous
        ((((continuous_dualOfInner e).comp continuous_subtypeVal).norm).pow 4))
        (integrable_const _) fun u ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound u) 4).trans_eq
        (by simp)
    exact (Real.rpow_le_rpow (z := (1 : ℝ) / 2) (integral_nonneg fun _ ↦ by positivity) hle
      (by norm_num)).trans_eq (by rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hB]; norm_num)

/-- Upper bound `sphereDualNormFourthMoment e ≤ ‖(e.symm : F →L[ℝ] E)‖ ^ 2`. -/
theorem sphereDualNormFourthMoment_le_norm_symm_sq (e : E ≃L[ℝ] F) :
    sphereDualNormFourthMoment e ≤ ‖(e.symm : F →L[ℝ] E)‖ ^ 2 :=
  sphereDualNormFourthMoment_le_of_bound e (norm_nonneg _) fun u ↦ by
    simpa [norm_eq_of_mem_sphere u] using norm_dualOfInner_le e (u : E)

/-- In the Euclidean case, `sphereDualNormFourthMoment (refl ℝ E) = 1` for `1 ≤ finrank ℝ E`. -/
@[simp] theorem sphereDualNormFourthMoment_refl (h1 : 1 ≤ finrank ℝ E) :
    sphereDualNormFourthMoment (ContinuousLinearEquiv.refl ℝ E) = 1 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  rw [sphereDualNormFourthMoment_def]; simp [norm_dualOfInner_refl, norm_eq_of_mem_sphere]

end SphereDualFourthMoment

/-! ### 3. Fourth-Moment Spherical Concentration and Shamir (2017) Lemma 9 -/

section FourthMomentAndShamir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lipschitzWith_homog_twoPoint_diff {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    LipschitzWith ⟨6 * ε * (M : ℝ), by positivity⟩ (fun z : E ↦
      ‖z‖ * (g (x + ε • NormedSpace.normalize z) - g (x - ε • NormedSpace.normalize z))) := by
  let F : E → ℝ := fun z ↦
    ‖z‖ * (g (x + ε • NormedSpace.normalize z) - g (x - ε • NormedSpace.normalize z))
  have hdiff (z : E) :
      |g (x + ε • NormedSpace.normalize z) - g (x - ε • NormedSpace.normalize z)| ≤
        2 * ε * (M : ℝ) := by
    have hlip := hg.dist_le_mul (x + ε • NormedSpace.normalize z) (x - ε • NormedSpace.normalize z)
    rw [Real.dist_eq, dist_eq_norm, show (x + ε • NormedSpace.normalize z) -
        (x - ε • NormedSpace.normalize z) = (2 * ε) • NormedSpace.normalize z by module,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε)] at hlip
    have hn : ‖NormedSpace.normalize z‖ ≤ 1 := by
      by_cases hz : z = 0 <;> simp [hz, NormedSpace.norm_normalize]
    exact hlip.trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn (by positivity)) M.coe_nonneg).trans_eq (by ring)
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]; change |F z₁ - F z₂| ≤ (6 * ε * (M : ℝ)) * ‖z₁ - z₂‖
  have hεM : 0 ≤ ε * (M : ℝ) := by positivity
  by_cases hz₁ : z₁ = 0
  · subst hz₁; rw [show F 0 = 0 by simp [F], zero_sub, abs_neg, zero_sub, norm_neg]
    have hF2 : |F z₂| ≤ (2 * ε * (M : ℝ)) * ‖z₂‖ := by
      dsimp only [F]; rw [abs_mul, abs_of_nonneg (norm_nonneg z₂), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiff z₂) (norm_nonneg z₂)
    exact hF2.trans (by nlinarith [norm_nonneg z₂])
  set u₁ := NormedSpace.normalize z₁; set u₂ := NormedSpace.normalize z₂
  have h1 : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.2 hz₁
  have hnu : ‖z₂‖ * ‖u₁ - u₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
    have hid : ‖z₂‖ • (u₁ - u₂) = ((‖z₂‖ - ‖z₁‖) / ‖z₁‖) • z₁ + (z₁ - z₂) := by
      rw [smul_sub, NormedSpace.norm_smul_normalize,
        show ‖z₂‖ • u₁ = ((‖z₂‖ - ‖z₁‖) / ‖z₁‖) • z₁ + z₁ by
          rw [show ‖z₂‖ • u₁ = (‖z₂‖ / ‖z₁‖) • z₁ by
            simp [u₁, NormedSpace.normalize, smul_smul, div_eq_mul_inv],
            show ‖z₂‖ / ‖z₁‖ = (‖z₂‖ - ‖z₁‖) / ‖z₁‖ + 1 by field_simp [h1]; ring,
            add_smul, one_smul]]
      abel
    calc ‖z₂‖ * ‖u₁ - u₂‖ = ‖‖z₂‖ • (u₁ - u₂)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z₂)]
      _ ≤ |‖z₂‖ - ‖z₁‖| + ‖z₁ - z₂‖ := by
          rw [hid]; exact (norm_add_le _ _).trans_eq <| by
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.2 hz₁),
              div_mul_cancel₀ _ h1]
      _ ≤ ‖z₂ - z₁‖ + ‖z₁ - z₂‖ := by gcongr; exact abs_norm_sub_norm_le z₂ z₁
      _ = 2 * ‖z₁ - z₂‖ := by rw [norm_sub_rev z₂ z₁]; ring
  have h2_pm (s : ℝ) (hs : |s| = ε) :
      |g (x + s • u₁) - g (x + s • u₂)| ≤ (M : ℝ) * (ε * ‖u₁ - u₂‖) := by
    have hlip := hg.dist_le_mul (x + s • u₁) (x + s • u₂)
    rwa [Real.dist_eq, dist_eq_norm, show (x + s • u₁) - (x + s • u₂) = s • (u₁ - u₂) by module,
      norm_smul, Real.norm_eq_abs, hs] at hlip
  have h2_term : |(g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))| ≤
      2 * ε * (M : ℝ) * ‖u₁ - u₂‖ := (abs_sub _ _).trans <| by
    have hp := h2_pm ε (abs_of_pos hε)
    have hm : |g (x - ε • u₁) - g (x - ε • u₂)| ≤ (M : ℝ) * (ε * ‖u₁ - u₂‖) := by
      simpa [sub_eq_add_neg, neg_smul] using h2_pm (-ε) (by rw [abs_neg, abs_of_pos hε])
    linarith
  rw [show F z₁ - F z₂ = (‖z₁‖ - ‖z₂‖) * (g (x + ε • u₁) - g (x - ε • u₁)) +
      ‖z₂‖ * ((g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))) by
    dsimp only [F, u₁, u₂]; ring]
  calc _ ≤ |‖z₁‖ - ‖z₂‖| * |g (x + ε • u₁) - g (x - ε • u₁)| +
          ‖z₂‖ * |(g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))| := by
        simpa [abs_mul, abs_of_nonneg (norm_nonneg z₂)] using abs_add_le
          ((‖z₁‖ - ‖z₂‖) * (g (x + ε • u₁) - g (x - ε • u₁)))
          (‖z₂‖ * ((g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))))
    _ ≤ 2 * ε * (M : ℝ) * ‖z₁ - z₂‖ + 2 * ε * (M : ℝ) * (‖z₂‖ * ‖u₁ - u₂‖) := by
        have h1' := abs_norm_sub_norm_le z₁ z₂; have h2' := hdiff z₁
        calc _ ≤ ‖z₁ - z₂‖ * (2 * ε * (M : ℝ)) + ‖z₂‖ * (2 * ε * (M : ℝ) * ‖u₁ - u₂‖) := by gcongr
          _ = _ := by ring
    _ ≤ 2 * ε * (M : ℝ) * ‖z₁ - z₂‖ + 2 * ε * (M : ℝ) * (2 * ‖z₁ - z₂‖) := by gcongr
    _ = (6 * ε * (M : ℝ)) * ‖z₁ - z₂‖ := by ring

private lemma pow_four_le_twentyfour_mul_exp_add_exp_neg (y : ℝ) :
    y ^ 4 ≤ 24 * (Real.exp y + Real.exp (-y)) := by
  have hnn (u : ℝ) (hu : 0 ≤ u) : u ^ 4 ≤ 24 * Real.exp u := by
    have h4 := Real.pow_div_factorial_le_exp u hu 4
    rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial],
      div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h4; linarith
  rcases le_total 0 y with hy | hy
  · linarith [hnn y hy, Real.exp_pos (-y)]
  · have := hnn (-y) (neg_nonneg.mpr hy); have : (-y) ^ 4 = y ^ 4 := by ring
    linarith [Real.exp_pos y]

private lemma sq_le_integral_pow_four_chiMeasure {m : ℝ} (hm : 0 ≤ m) :
    m ^ 2 ≤ ∫ r : ℝ, r ^ 4 ∂chiMeasure m 1 := by
  have := isProbabilityMeasure_chiMeasure hm one_pos
  have h0 : 0 ≤ ∫ r : ℝ, (r ^ 2 - m) ^ 2 ∂chiMeasure m 1 := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 := integrable_pow_chiMeasure m 1 4
  have h2 := (integrable_pow_chiMeasure m 1 2).const_mul (2 * m)
  have hsub : Integrable (fun r : ℝ ↦ r ^ 4 - (2 * m) * r ^ 2) (chiMeasure m 1) := h4.sub h2
  rw [show (fun r : ℝ ↦ (r ^ 2 - m) ^ 2) = fun r ↦ (r ^ 4 - (2 * m) * r ^ 2) + m ^ 2 by
      ext r; ring,
    integral_add hsub (integrable_const _), integral_sub h4 h2, integral_const_mul,
    integral_sq_chiMeasure hm one_pos, integral_const, probReal_univ, one_smul] at h0
  nlinarith

/-- **Fourth-moment spherical difference concentration** for `M`-Lipschitz `g`. -/
theorem integral_twoPoint_diff_pow_four_le (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 4
        ∂uniformSphereMeasure E ≤
      48 * Real.exp 1 * (6 * ε * (M : ℝ)) ^ 4 / (finrank ℝ E : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg M) with hM0 | hMpos
  · have hzero (u : sphere (0 : E) 1) : g (x + ε • (u : E)) - g (x - ε • (u : E)) = 0 := by
      have h := hg.dist_le_mul (x + ε • (u : E)) (x - ε • (u : E))
      rw [← hM0, zero_mul] at h; exact sub_eq_zero.mpr (dist_le_zero.mp h)
    simp [hzero, ← hM0]
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set m : ℝ := (finrank ℝ E : ℝ); have hm_pos : 0 < m := Nat.cast_pos.2 (by omega)
  have := isProbabilityMeasure_chiMeasure hm_pos.le one_pos
  let F : E → ℝ := fun z ↦
    ‖z‖ * (g (x + ε • NormedSpace.normalize z) - g (x - ε • NormedSpace.normalize z))
  let KF : ℝ≥0 := ⟨6 * ε * (M : ℝ), by positivity⟩
  have hKF_pos : 0 < (KF : ℝ) := by change 0 < 6 * ε * (M : ℝ); positivity
  have hF_lip : LipschitzWith KF F := lipschitzWith_homog_twoPoint_diff hg hε x
  have hmean : ∫ z, F z ∂stdGaussian E = 0 := by
    have hodd : Function.Odd F := fun z ↦ by
      dsimp only [F]
      rw [norm_neg, NormedSpace.normalize_neg, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring
    simpa [integral_id_stdGaussian] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) hodd
  have hsg : HasTwoSidedSubGammaMGF F (KF ^ 2) (KF / 2) (stdGaussian E) := by
    simpa [hmean] using
      Measure.hasTwoSidedSubGammaMGF_sub_integral_stdGaussian_of_lipschitzWith hF_lip
  set t : ℝ := (KF : ℝ)⁻¹; have ht_pos : 0 < t := inv_pos.mpr hKF_pos
  have hct_pos : ((KF / 2 : ℝ≥0) : ℝ) * |t| < 1 := by
    rw [abs_of_pos ht_pos]; push_cast
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hKF_pos.ne']; norm_num
  have hct_neg : ((KF / 2 : ℝ≥0) : ℝ) * |-t| < 1 := by rwa [abs_neg]
  have hint_pos := hsg.integrable_exp_mul hct_pos; have hint_neg := hsg.integrable_exp_mul hct_neg
  have hexp_eval : (((KF ^ 2 : ℝ≥0) : ℝ) * t ^ 2) /
      (2 * (1 - ((KF / 2 : ℝ≥0) : ℝ) * |t|)) = 1 := by
    rw [abs_of_pos ht_pos]; push_cast; dsimp [t]
    have hne : (KF : ℝ) ≠ 0 := hKF_pos.ne'; field_simp [hne]; ring
  have hmgf_pos : mgf F (stdGaussian E) t ≤ Real.exp 1 :=
    (hsg.mgf_le hct_pos).trans_eq (congrArg Real.exp hexp_eval)
  have hmgf_neg : mgf F (stdGaussian E) (-t) ≤ Real.exp 1 := by
    have h := hsg.mgf_le hct_neg; rw [neg_sq, abs_neg, hexp_eval] at h; exact h
  have hpt (z : E) : (t * F z) ^ 4 ≤ 24 * (Real.exp (t * F z) + Real.exp ((-t) * F z)) := by
    simpa [neg_mul] using pow_four_le_twentyfour_mul_exp_add_exp_neg (t * F z)
  have hint_F4 : Integrable (fun z ↦ (t * F z) ^ 4) (stdGaussian E) :=
    ((hint_pos.add hint_neg).const_mul 24).mono'
      (((hF_lip.continuous.const_mul t).pow 4).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (t * F z) ^ 4)]
        exact (hpt z).trans_eq (by simp only [Pi.add_apply]))
  have hgauss_t4 : t ^ 4 * ∫ z, F z ^ 4 ∂stdGaussian E ≤ 48 * Real.exp 1 := by
    rw [← integral_const_mul]; simp_rw [← mul_pow]
    calc ∫ z, (t * F z) ^ 4 ∂stdGaussian E
        ≤ 24 * (mgf F (stdGaussian E) t + mgf F (stdGaussian E) (-t)) :=
          (integral_mono hint_F4 ((hint_pos.add hint_neg).const_mul 24) hpt).trans_eq <| by
            rw [integral_const_mul]; simp_rw [Pi.add_apply]
            rw [integral_add hint_pos hint_neg]; rfl
      _ ≤ 24 * (Real.exp 1 + Real.exp 1) := by gcongr
      _ = 48 * Real.exp 1 := by ring
  have hgauss_F4 : ∫ z, F z ^ 4 ∂stdGaussian E ≤ 48 * Real.exp 1 * (KF : ℝ) ^ 4 :=
    (mul_le_mul_of_nonneg_right hgauss_t4 (by positivity)).trans_eq' <| by
      rw [mul_right_comm, show t ^ 4 * (KF : ℝ) ^ 4 = 1 by
        dsimp [t]; rw [← mul_pow, inv_mul_cancel₀ hKF_pos.ne', one_pow], one_mul]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e₀ : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v₀, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv₀)⟩
  let ψ : sphere (0 : E) 1 → ℝ := fun u ↦ (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 4
  have hpolar : ∫ z, F z ^ 4 ∂stdGaussian E =
      (∫ u : sphere (0 : E) 1, ψ u ∂uniformSphereMeasure E) * ∫ r : ℝ, r ^ 4 ∂chiMeasure m 1 := by
    have hdecomp (z : E) : F z ^ 4 = ψ (sphereDirection e₀ z) * ‖z‖ ^ 4 := by
      by_cases hz : z = 0
      · simp [F, hz]
      · simp [F, ψ, coe_sphereDirection_of_ne_zero e₀ hz]; ring
    rw [integral_congr_ae (Eventually.of_forall hdecomp),
      (integral_map (μ := stdGaussian E) (φ := fun z : E ↦ (sphereDirection e₀ z, ‖z‖))
        ((measurable_sphereDirection e₀).prodMk measurable_norm).aemeasurable
        (f := fun p : sphere (0 : E) 1 × ℝ ↦ ψ p.1 * p.2 ^ 4) (by
          rw [stdGaussian_map_sphereDirection_prod_norm e₀]
          exact ((((continuous_sphere_twoPoint_diff hg.continuous ε x).pow 4).comp
            continuous_fst).mul (continuous_snd.pow 4)).aestronglyMeasurable)).symm,
      stdGaussian_map_sphereDirection_prod_norm e₀, integral_prod_mul ψ (fun r : ℝ ↦ r ^ 4)]
  rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
  exact (mul_le_mul_of_nonneg_left (sq_le_integral_pow_four_chiMeasure hm_pos.le)
    (integral_nonneg fun _ ↦ by positivity)).trans (hpolar ▸ hgauss_F4)

/-- **General positively-homogeneous seminorm second-moment bound for the two-point estimator.** -/
theorem integral_homog_twoPointEstimator_sq_le (h1 : 1 ≤ finrank ℝ E)
    {p : E → ℝ} (hp_cont : Continuous p)
    (hp_smul : ∀ c : ℝ, 0 ≤ c → ∀ u, p (c • u) = c * p u) (hp_neg : ∀ u, p (-u) = p u)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, p (twoPointEstimator g ε x (u : E)) ^ 2 ∂uniformSphereMeasure E ≤
      110 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 *
        (∫ u : sphere (0 : E) 1, p (u : E) ^ 4 ∂uniformSphereMeasure E) ^ ((1 : ℝ) / 2) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set m : ℝ := (finrank ℝ E : ℝ); have hm_pos : 0 < m := Nat.cast_pos.2 (by omega)
  set μS := uniformSphereMeasure E
  have hp_abs (c : ℝ) (u : E) : p (c • u) = |c| * p u := by
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc, hp_smul c hc u]
    · rw [abs_of_nonpos hc, show c • u = (-c) • (-u) by rw [smul_neg, neg_smul, neg_neg],
        hp_smul (-c) (neg_nonneg.mpr hc) (-u), hp_neg u]
  let f : sphere (0 : E) 1 → ℝ := fun u ↦ (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 2
  let h : sphere (0 : E) 1 → ℝ := fun u ↦ p (u : E) ^ 2
  have hcs : ∫ u : sphere (0 : E) 1, f u * h u ∂μS ≤
      (∫ u : sphere (0 : E) 1, (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 4 ∂μS) ^
          ((1 : ℝ) / 2) *
        (∫ u : sphere (0 : E) 1, p (u : E) ^ 4 ∂μS) ^ ((1 : ℝ) / 2) := by
    have h0 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ ↦ sq_nonneg _ : (0 : sphere (0 : E) 1 → ℝ) ≤ᵐ[μS] f)
      (Eventually.of_forall fun _ ↦ sq_nonneg _ : (0 : sphere (0 : E) 1 → ℝ) ≤ᵐ[μS] h)
      (memLp_two_sphere_of_continuous ((continuous_sphere_twoPoint_diff hg.continuous ε x).pow 2))
      (memLp_two_sphere_of_continuous ((hp_cont.comp continuous_subtypeVal).pow 2))
    rwa [show (fun u : sphere (0 : E) 1 ↦ f u ^ (2 : ℝ)) =
          fun u : sphere (0 : E) 1 ↦ (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 4 by
          ext u; dsimp [f]; rw [Real.rpow_two, ← pow_mul],
      show (fun u : sphere (0 : E) 1 ↦ h u ^ (2 : ℝ)) =
          fun u : sphere (0 : E) 1 ↦ p (u : E) ^ 4 by
          ext u; dsimp [h]; rw [Real.rpow_two, ← pow_mul]] at h0
  rw [show (fun u : sphere (0 : E) 1 ↦ p (twoPointEstimator g ε x (u : E)) ^ 2) =
      fun u ↦ (m ^ 2 / (4 * ε ^ 2)) * (f u * h u) by
      ext u; simp only [twoPointEstimator_def, smul_smul, hp_abs, mul_pow, sq_abs, f, h]; ring,
    integral_const_mul]
  have h4_sqrt : (∫ u : sphere (0 : E) 1,
      (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 4 ∂μS) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt (48 * Real.exp 1) * (36 * ε ^ 2 * (M : ℝ) ^ 2 / m) :=
    (Real.rpow_le_rpow (z := (1 : ℝ) / 2) (integral_nonneg fun _ ↦ by positivity)
      (integral_twoPoint_diff_pow_four_le h1 hg hε x) (by norm_num)).trans_eq <| by
      rw [← Real.sqrt_eq_rpow, show 48 * Real.exp 1 * (6 * ε * (M : ℝ)) ^ 4 / m ^ 2 =
          (48 * Real.exp 1) * (36 * ε ^ 2 * (M : ℝ) ^ 2 / m) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hp4_nn : 0 ≤ (∫ u : sphere (0 : E) 1, p (u : E) ^ 4 ∂μS) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hconst : 9 * Real.sqrt (48 * Real.exp 1) ≤ 110 := by
    have hrt := (Real.sqrt_le_sqrt
      (by linarith [Real.exp_one_lt_d9] : 48 * Real.exp 1 ≤ (12 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12))
    linarith
  calc (m ^ 2 / (4 * ε ^ 2)) * ∫ u : sphere (0 : E) 1, f u * h u ∂μS
      ≤ (9 * Real.sqrt (48 * Real.exp 1)) * m * (M : ℝ) ^ 2 *
          (∫ u : sphere (0 : E) 1, p (u : E) ^ 4 ∂μS) ^ ((1 : ℝ) / 2) :=
        (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right h4_sqrt hp4_nn))
          (by positivity)).trans_eq (by field_simp [hε.ne', hm_pos.ne']; ring)
    _ ≤ 110 * m * (M : ℝ) ^ 2 *
          (∫ u : sphere (0 : E) 1, p (u : E) ^ 4 ∂μS) ^ ((1 : ℝ) / 2) := by gcongr

/-- **Shamir (2017) Lemma 9 for general dual norms.** -/
theorem integral_norm_dualOfInner_twoPointEstimator_sq_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h1 : 1 ≤ finrank ℝ E) (e : E ≃L[ℝ] F)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ^ 2
        ∂uniformSphereMeasure E ≤
      110 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 * sphereDualNormFourthMoment e := by
  rw [sphereDualNormFourthMoment_def]
  exact integral_homog_twoPointEstimator_sq_le h1 (continuous_dualOfInner e).norm
    (fun c hc u ↦ by rw [dualOfInner_smul, norm_smul, Real.norm_of_nonneg hc])
    (fun u ↦ by rw [dualOfInner_neg, norm_neg]) hg hε x

/-- **Dual-norm second-moment bound under `F`-norm Lipschitzness** (`0 ≤ L_F`). -/
theorem integral_norm_dualOfInner_twoPointEstimator_sq_le_of_equiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h1 : 1 ≤ finrank ℝ E) (e : E ≃L[ℝ] F)
    {g : E → ℝ} {L_F ε : ℝ} (hL : 0 ≤ L_F) (hε : 0 < ε)
    (hg : ∀ x y, |g x - g y| ≤ L_F * ‖e x - e y‖) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ^ 2
        ∂uniformSphereMeasure E ≤
      110 * (finrank ℝ E : ℝ) * (L_F * ‖(e : E →L[ℝ] F)‖) ^ 2 * sphereDualNormFourthMoment e :=
  integral_norm_dualOfInner_twoPointEstimator_sq_le h1 e (lipschitzWith_of_equiv e hL hg) hε x

/-- **Sharp dual-norm second-moment bound under a uniform spherical dual-norm bound.** -/
theorem integral_norm_dualOfInner_twoPointEstimator_sq_le_of_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h1 : 1 ≤ finrank ℝ E) (e : E ≃L[ℝ] F)
    {B : ℝ} (hbound : ∀ u : sphere (0 : E) 1, ‖dualOfInner e (u : E)‖ ≤ B)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ^ 2
        ∂uniformSphereMeasure E ≤
      9 * B ^ 2 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 := by
  have hpt (u : sphere (0 : E) 1) :
      ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ^ 2 ≤
        B ^ 2 * ‖twoPointEstimator g ε x (u : E)‖ ^ 2 := by
    rw [twoPointEstimator_def, smul_smul, dualOfInner_smul, norm_smul, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, mul_pow, mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound u) 2) (sq_nonneg _)
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ twoPointEstimator g ε x (u : E)) := by
    rw [show (fun u : sphere (0 : E) 1 ↦ twoPointEstimator g ε x (u : E)) =
        fun u : sphere (0 : E) 1 ↦ ((finrank ℝ E : ℝ) / (2 * ε)) •
          ((g (x + ε • (u : E)) - g (x - ε • (u : E))) • (u : E)) from
        funext fun u ↦ twoPointEstimator_def g ε x (u : E)]
    exact continuous_const.smul ((continuous_sphere_twoPoint_diff hg.continuous ε x).smul
      continuous_subtypeVal)
  calc ∫ u : sphere (0 : E) 1, ‖dualOfInner e (twoPointEstimator g ε x (u : E))‖ ^ 2
          ∂uniformSphereMeasure E
      ≤ B ^ 2 * ∫ u : sphere (0 : E) 1, ‖twoPointEstimator g ε x (u : E)‖ ^ 2
          ∂uniformSphereMeasure E :=
        (integral_mono (integrable_sphere_of_continuous (((continuous_dualOfInner e).comp
          hcont).norm.pow 2)) ((integrable_norm_twoPointEstimator_sq hg.continuous ε x
          ).const_mul _) hpt).trans_eq (integral_const_mul _ _)
    _ ≤ B ^ 2 * (9 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2) := by
        gcongr; exact integral_norm_twoPointEstimator_sq_le h1 hg hε x
    _ = 9 * B ^ 2 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 := by ring

end FourthMomentAndShamir

/-! ### 4. Euclidean (`ℓ_2`) and `ℓ_1` Specializations -/

section L2AndL1Specializations

/-- The inverse of `PiLp.idCLE ℝ ι 2 1` (`ℓ_1 → ℓ_2`) has operator norm at most `1`. -/
theorem norm_piLp_idCLE_two_one_symm_le (ι : Type*) [Fintype ι] :
    ‖((PiLp.idCLE ℝ ι 2 1).symm : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (PiLp 1 (fun _ : ι ↦ ℝ)) := inferInstance; simp
  · rw [PiLp.idCLE_symm, PiLp.coe_idCLE, PiLp.norm_idCLM_of_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)]

/-- `PiLp.idCLE ℝ ι 2 1` (`ℓ_2 → ℓ_1`) has operator norm at most `√(Fintype.card ι)`. -/
theorem norm_piLp_idCLE_two_one_le (ι : Type*) [Fintype ι] :
    ‖(PiLp.idCLE ℝ ι 2 1 : EuclideanSpace ℝ ι →L[ℝ] PiLp 1 (fun _ : ι ↦ ℝ))‖ ≤
      Real.sqrt (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (EuclideanSpace ℝ ι) := inferInstance; simp
  · rw [PiLp.coe_idCLE, PiLp.norm_idCLM_of_lt (by norm_num : (1 : ℝ≥0∞) < 2), Real.sqrt_eq_rpow,
      show ((1 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ) / 2 by
        simp [ENNReal.toReal_inv]; norm_num]

/-- Under `PiLp.idCLE ℝ ι 2 1`, `‖dualOfInner (PiLp.idCLE ℝ ι 2 1) v‖ = ‖PiLp.idCLE ℝ ι 2 ∞ v‖`. -/
theorem norm_dualOfInner_piLp_idCLE_two_one_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖dualOfInner (PiLp.idCLE ℝ ι 2 1) v‖ = ‖PiLp.idCLE ℝ ι 2 ∞ v‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (EuclideanSpace ℝ ι) := inferInstance; rw [Subsingleton.elim v 0]; simp
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [dualOfInner_apply, PiLp.inner_apply]
    have hsum : |∑ i : ι, ⟪v i, ((PiLp.idCLE ℝ ι 2 1).symm y) i⟫| ≤
        ‖PiLp.idCLE ℝ ι 2 ∞ v‖ * ∑ i : ι, |y i| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [RCLike.inner_apply, conj_trivial, abs_mul, PiLp.idCLE_symm, PiLp.idCLE_apply, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa [PiLp.idCLE_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (PiLp.idCLE ℝ ι 2 ∞ v) i) (abs_nonneg _)
    simpa [Real.norm_eq_abs, PiLp.norm_eq_of_L1] using hsum
  · rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
    let ei : PiLp 1 (fun _ : ι ↦ ℝ) := PiLp.single 1 i (1 : ℝ)
    have hle := (dualOfInner (PiLp.idCLE ℝ ι 2 1) v).le_opNorm ei
    rw [show dualOfInner (PiLp.idCLE ℝ ι 2 1) v ei = v i by
        rw [dualOfInner_apply, PiLp.inner_apply]
        simp [ei, RCLike.inner_apply, PiLp.idCLE_symm, PiLp.idCLE_apply, PiLp.single_apply],
      show ‖ei‖ = 1 by simp [ei], mul_one, Real.norm_eq_abs] at hle
    simpa [PiLp.idCLE_apply, Real.norm_eq_abs] using hle

/-- On the Euclidean unit sphere, `‖dualOfInner (PiLp.idCLE ℝ ι 2 1) u‖ ≤ 1`. -/
theorem norm_dualOfInner_piLp_idCLE_two_one_sphere_le {ι : Type*} [Fintype ι]
    (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ‖dualOfInner (PiLp.idCLE ℝ ι 2 1) (u : EuclideanSpace ℝ ι)‖ ≤ 1 :=
  (norm_dualOfInner_le _ _).trans <| by
    rw [norm_eq_of_mem_sphere u, mul_one]; exact norm_piLp_idCLE_two_one_symm_le ι

/-- The spherical dual-norm fourth-moment factor for `ℓ_1` is at most `1`. -/
theorem sphereDualNormFourthMoment_piLp_idCLE_two_one_le (ι : Type*) [Fintype ι] :
    sphereDualNormFourthMoment (PiLp.idCLE ℝ ι 2 1) ≤ 1 := by
  simpa using sphereDualNormFourthMoment_le_of_bound (PiLp.idCLE ℝ ι 2 1) zero_le_one
    norm_dualOfInner_piLp_idCLE_two_one_sphere_le

/-- **Euclidean (`ℓ_2`) specialization** of the dual-norm two-point second-moment bound. -/
theorem integral_norm_dualOfInner_refl_twoPointEstimator_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1,
        ‖dualOfInner (ContinuousLinearEquiv.refl ℝ E) (twoPointEstimator g ε x (u : E))‖ ^ 2
        ∂uniformSphereMeasure E ≤
      9 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 := by
  simpa [norm_dualOfInner_refl] using integral_norm_twoPointEstimator_sq_le h1 hg hε x

/-- **`ℓ_1` specialization** of the dual-norm two-point second-moment bound (`1 ≤ card ι`). -/
theorem integral_norm_dualOfInner_l1_twoPointEstimator_sq_le {ι : Type*} [Fintype ι]
    (h1 : 1 ≤ Fintype.card ι) {g : EuclideanSpace ℝ ι → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        ‖dualOfInner (PiLp.idCLE ℝ ι 2 1)
          (twoPointEstimator g ε x (u : EuclideanSpace ℝ ι))‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) ≤
      9 * (Fintype.card ι : ℝ) * (M : ℝ) ^ 2 := by
  have h1' : 1 ≤ finrank ℝ (EuclideanSpace ℝ ι) := by rwa [finrank_euclideanSpace]
  simpa [finrank_euclideanSpace] using integral_norm_dualOfInner_twoPointEstimator_sq_le_of_bound
    h1' (PiLp.idCLE ℝ ι 2 1) norm_dualOfInner_piLp_idCLE_two_one_sphere_le hg hε x

end L2AndL1Specializations

/-! ### 5. Non-Vacuity and Strict-Separation Witnesses -/

section Witnesses

/-- **Non-vacuity and exact linear-scaling witness on every `[Nontrivial]` `E`.** For any `0 < ε`
and `x : E`, `g z = ⟪v₀, z⟫` (`‖v₀‖ = 1`) is `1`-Lipschitz and convex, satisfies
`ballSmoothedFun ε g = g`, recovers `v₀` via the one-point estimator, and attains Euclidean
dual-norm second moment `finrank ℝ E > 0`. -/
theorem exists_dualNormTwoPoint_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∃ (g : E → ℝ) (v₀ : E),
      LipschitzWith 1 g ∧ ConvexOn ℝ Set.univ g ∧ ‖v₀‖ = 1 ∧
        ballSmoothedFun ε g = g ∧ ConvexOn ℝ Set.univ (ballSmoothedFun ε g) ∧
        (∫ u : sphere (0 : E) 1, ((finrank ℝ E : ℝ) / ε * g (x + ε • (u : E))) • (u : E)
          ∂uniformSphereMeasure E) = v₀ ∧
        (∫ u : sphere (0 : E) 1, ‖dualOfInner (ContinuousLinearEquiv.refl ℝ E)
          (twoPointEstimator g ε x (u : E))‖ ^ 2 ∂uniformSphereMeasure E) = (finrank ℝ E : ℝ) ∧
        0 < ∫ u : sphere (0 : E) 1, ‖dualOfInner (ContinuousLinearEquiv.refl ℝ E)
          (twoPointEstimator g ε x (u : E))‖ ^ 2 ∂uniformSphereMeasure E := by
  have h1 : 1 ≤ finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  let v₀ : E := NormedSpace.normalize u₀; have hv₀ : ‖v₀‖ = 1 := NormedSpace.norm_normalize hu₀
  let g : E → ℝ := fun z ↦ ⟪v₀, z⟫
  have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [g, dist_eq_norm, ← inner_sub_right, NNReal.coe_one, one_mul]
    simpa [hv₀] using abs_real_inner_le_norm v₀ (a - b)
  have hconv : ConvexOn ℝ Set.univ g :=
    ⟨convex_univ, fun a _ b _ s t _ _ _ ↦ by simp [g, inner_add_right, real_inner_smul_right]⟩
  have hsm : ballSmoothedFun ε g = g := by
    ext z; simpa [g] using ballSmoothedFun_affine ε v₀ 0 z
  have hgrad : gradient (ballSmoothedFun ε g) x = v₀ := by
    rw [hsm]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (InnerProductSpace.toDual ℝ E v₀).hasFDerivAt (x := x)
    rwa [show (⇑(InnerProductSpace.toDual ℝ E v₀) : E → ℝ) = g from
      funext fun _ ↦ InnerProductSpace.toDual_apply_apply] at hfd
  have hmom : (∫ u : sphere (0 : E) 1, ‖dualOfInner (ContinuousLinearEquiv.refl ℝ E)
      (twoPointEstimator g ε x (u : E))‖ ^ 2 ∂uniformSphereMeasure E) = (finrank ℝ E : ℝ) := by
    have hpt (u : sphere (0 : E) 1) :
        ‖dualOfInner (ContinuousLinearEquiv.refl ℝ E) (twoPointEstimator g ε x (u : E))‖ ^ 2 =
          (finrank ℝ E : ℝ) ^ 2 * (⟪v₀, (u : E)⟫ * ⟪v₀, (u : E)⟫) := by
      rw [norm_dualOfInner_refl, twoPointEstimator_def, smul_smul, norm_smul,
        norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs,
        show g (x + ε • (u : E)) - g (x - ε • (u : E)) = 2 * ε * ⟪v₀, (u : E)⟫ by
          simp only [g, inner_add_right, inner_sub_right, real_inner_smul_right]; ring,
        show (finrank ℝ E : ℝ) / (2 * ε) * (2 * ε * ⟪v₀, (u : E)⟫) =
          (finrank ℝ E : ℝ) * ⟪v₀, (u : E)⟫ by field_simp [hε.ne']]; ring
    simp_rw [hpt, integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, hv₀, one_pow]
    field_simp [(Nat.cast_pos.2 (by omega) : (0 : ℝ) < (finrank ℝ E : ℝ)).ne']
  exact ⟨g, v₀, hlip, hconv, hv₀, hsm, convexOn_ballSmoothedFun hlip.continuous hconv ε,
    (integral_onePointEstimator_eq_gradient_ballSmoothedFun h1 hlip hε x).trans hgrad,
    hmom, hmom ▸ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < (finrank ℝ E : ℝ))⟩

/-- **Strict non-Euclidean dual-norm separation witness** on `EuclideanSpace ℝ (Fin 2)` vs `ℓ_1`. -/
theorem exists_dualOfInner_strict_lt_euclidean_witness :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖dualOfInner (PiLp.idCLE ℝ (Fin 2) 2 1) (u : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hv : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [v]
  refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, ?_⟩
  rw [norm_dualOfInner_piLp_idCLE_two_one_eq, PiLp.norm_eq_ciSup]
  have hlt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)), Real.lt_sqrt zero_le_one]
    norm_num
  refine lt_of_le_of_lt (ciSup_le fun i ↦ ?_) hlt
  fin_cases i <;> simp [v, PiLp.idCLE_apply, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]

end Witnesses
end NonsmoothOptimization
