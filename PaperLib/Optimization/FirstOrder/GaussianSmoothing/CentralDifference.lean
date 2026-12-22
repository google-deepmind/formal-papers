/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Optimization.FirstOrder.GaussianSmoothing.NesterovSpokoiny
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Central Gaussian Finite-Difference Jacobian Estimators and Banach-Valued Stein Unbiasedness

This module develops the symmetric central two-point Gaussian finite-difference Jacobian estimator
`PaperLib.Optimization.centralGaussianDiff` for maps `h : E → F` from a finite-dimensional real
inner product space `E` to a real Banach space `F`, together with scalar two-point Stein
unbiasedness and sharp `|μ| * L * √d` bias bounds.

## Main declarations

* `PaperLib.Optimization.centralGaussianDiff` and its algebraic/norm API (`_def`, `_apply`,
  `_zero_radius`, `_zero_dir`, `_const`, `_zero_fun`, `_add_const`, `_neg`, `_neg_dir`,
  `_neg_radius`, `_real_eq_innerSL`, `norm_centralGaussianDiff_eq`, `_le`, `_le_of_lipschitz`).
* `PaperLib.Optimization.integral_smulRight_innerSL_eq`,
  `PaperLib.Optimization.integral_smulRight_innerSL_eq_id`: Banach-valued Gaussian rank-one
  reconstruction under `ProbabilityTheory.stdGaussian E`.
* `PaperLib.Optimization.integral_centralGaussianDiff_eq_symm_fderiv`, `_eq_average_fderiv`,
  `norm_integral_centralGaussianDiff_sub_fderiv_le`, `integral_norm_centralGaussianDiff_sq_le`:
  Banach-valued Stein unbiasedness (`μ ≠ 0`), `|μ| * L₁ * √d` bias bound, and second moment.
* `PaperLib.Optimization.integral_gaussianTwoPointEst_eq_gaussianSmoothGrad`,
  `PaperLib.Optimization.norm_gaussianSmoothGrad_sub_le_sqrt_finrank`: scalar two-point Stein
  unbiasedness and `|μ| * L * √d` smoothed gradient bias bound.
* `PaperLib.Optimization.centralGaussianDiff_affine`,
  `PaperLib.Optimization.integral_centralGaussianDiff_affine`,
  `PaperLib.Optimization.hasFDerivAt_sin_lipschitz`,
  `PaperLib.Optimization.integral_centralGaussianDiff_sin_zero`: affine exactness and `Real.sin`
  bias witnesses.

## References

* Hassaan Hashmi, Spyridon Pougkakiotis, Dionysios S. Kalogerias, *Model-Free Learning of
  Two-Stage Beamformers for Passive IRS-Aided Network Design*, arXiv:2304.11464 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Central two-point Gaussian finite-difference Jacobian estimator API -/

section CentralGaussianDiffDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator-valued central two-point Gaussian finite-difference Jacobian estimator
`(2 * μ)⁻¹ • (innerSL ℝ u).smulRight (h (x + μ • u) - h (x - μ • u))` for `h : E → F`
at `x : E` along direction `u : E` with smoothing radius `μ : ℝ` (vanishing at `μ = 0`). -/
@[expose]
def centralGaussianDiff (μ : ℝ) (h : E → F) (x u : E) : E →L[ℝ] F :=
  (2 * μ)⁻¹ • (innerSL ℝ u).smulRight (h (x + μ • u) - h (x - μ • u))

/-- Defining operator formula for `PaperLib.Optimization.centralGaussianDiff`. -/
theorem centralGaussianDiff_def (μ : ℝ) (h : E → F) (x u : E) :
    centralGaussianDiff μ h x u =
      (2 * μ)⁻¹ • (innerSL ℝ u).smulRight (h (x + μ • u) - h (x - μ • u)) := (rfl)

/-- Pointwise evaluation of `PaperLib.Optimization.centralGaussianDiff` at `v : E`. -/
@[simp, grind =]
theorem centralGaussianDiff_apply (μ : ℝ) (h : E → F) (x u v : E) :
    centralGaussianDiff μ h x u v =
      ((2 * μ)⁻¹ * ⟪u, v⟫) • (h (x + μ • u) - h (x - μ • u)) := by
  simp [centralGaussianDiff_def, smul_smul]

/-- The central Gaussian finite-difference estimator vanishes at `μ = 0`. -/
@[simp, grind =]
theorem centralGaussianDiff_zero_radius (h : E → F) (x u : E) :
    centralGaussianDiff 0 h x u = 0 := by simp [centralGaussianDiff_def]

/-- The central Gaussian finite-difference estimator vanishes along direction `0`. -/
@[simp, grind =]
theorem centralGaussianDiff_zero_dir (μ : ℝ) (h : E → F) (x : E) :
    centralGaussianDiff μ h x 0 = 0 := by ext v; simp

/-- The central Gaussian finite-difference estimator of a constant map vanishes. -/
@[simp]
theorem centralGaussianDiff_const (μ : ℝ) (c : F) (x u : E) :
    centralGaussianDiff μ (fun _ ↦ c) x u = 0 := by simp [centralGaussianDiff_def]

/-- The central Gaussian finite-difference estimator of the zero map vanishes. -/
@[simp, grind =]
theorem centralGaussianDiff_zero_fun (μ : ℝ) (x u : E) :
    centralGaussianDiff μ (0 : E → F) x u = 0 := by simp [centralGaussianDiff_def]

/-- Adding a constant vector to `h` leaves `centralGaussianDiff` unchanged. -/
@[simp]
theorem centralGaussianDiff_add_const (μ : ℝ) (c : F) (h : E → F) (x u : E) :
    centralGaussianDiff μ (fun y ↦ h y + c) x u = centralGaussianDiff μ h x u := by ext v; simp

/-- `centralGaussianDiff` commutes with negation of `h`. -/
theorem centralGaussianDiff_neg (μ : ℝ) (h : E → F) (x u : E) :
    centralGaussianDiff μ (-h) x u = -centralGaussianDiff μ h x u := by
  ext v; simp only [centralGaussianDiff_apply, Pi.neg_apply, neg_apply]
  rw [neg_sub_neg, ← neg_sub (h _), smul_neg]

/-- `centralGaussianDiff` is even in the perturbation direction `u`. -/
theorem centralGaussianDiff_neg_dir (μ : ℝ) (h : E → F) (x u : E) :
    centralGaussianDiff μ h x (-u) = centralGaussianDiff μ h x u := by
  ext v
  simp only [centralGaussianDiff_apply, inner_neg_left, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]
  rw [← neg_sub (h _), smul_neg, mul_neg, neg_smul, neg_neg]

/-- `centralGaussianDiff` is even in the smoothing radius `μ`. -/
theorem centralGaussianDiff_neg_radius (μ : ℝ) (h : E → F) (x u : E) :
    centralGaussianDiff (-μ) h x u = centralGaussianDiff μ h x u := by
  ext v
  simp only [centralGaussianDiff_apply, mul_neg, inv_neg, neg_smul, sub_neg_eq_add,
    ← sub_eq_add_neg]
  rw [← neg_sub (h _), smul_neg, neg_mul, neg_smul, neg_neg]

/-- For scalar objectives `f : E → ℝ`, `centralGaussianDiff μ f x u` is the Riesz dual functional
of `NonsmoothOptimization.gaussianTwoPointEst f μ x u`. -/
theorem centralGaussianDiff_real_eq_innerSL (μ : ℝ) (f : E → ℝ) (x u : E) :
    centralGaussianDiff μ f x u =
      innerSL ℝ (NonsmoothOptimization.gaussianTwoPointEst f μ x u) := by
  ext v
  simp only [centralGaussianDiff_apply, innerSL_apply_apply,
    NonsmoothOptimization.gaussianTwoPointEst_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- Exact operator norm of `centralGaussianDiff μ h x u`. -/
theorem norm_centralGaussianDiff_eq (μ : ℝ) (h : E → F) (x u : E) :
    ‖centralGaussianDiff μ h x u‖ = |(2 * μ)⁻¹| * ‖u‖ * ‖h (x + μ • u) - h (x - μ • u)‖ := by
  rw [centralGaussianDiff_def, norm_smul, Real.norm_eq_abs,
    ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_assoc]

/-- Upper bound on the operator norm of `centralGaussianDiff μ h x u`. -/
theorem norm_centralGaussianDiff_le (μ : ℝ) (h : E → F) (x u : E) :
    ‖centralGaussianDiff μ h x u‖ ≤ |(2 * μ)⁻¹| * ‖u‖ * ‖h (x + μ • u) - h (x - μ • u)‖ :=
  (norm_centralGaussianDiff_eq μ h x u).le

private lemma nonneg_of_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [Nontrivial X] {φ : X → Y} {L : ℝ} (hφ : ∀ a b : X, ‖φ a - φ b‖ ≤ L * ‖a - b‖) :
    0 ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact nonneg_of_mul_nonneg_left
    (by simpa using (norm_nonneg (φ v - φ 0)).trans (hφ v 0)) (norm_pos_iff.2 hv)

/-- For globally `L₀`-Lipschitz `h`, `‖centralGaussianDiff μ h x u‖ ≤ L₀ * ‖u‖ ^ 2` for every
smoothing radius `μ : ℝ`. -/
theorem norm_centralGaussianDiff_le_of_lipschitz {h : E → F} {L₀ : ℝ}
    (hlip : ∀ a b : E, ‖h a - h b‖ ≤ L₀ * ‖a - b‖) (μ : ℝ) (x u : E) :
    ‖centralGaussianDiff μ h x u‖ ≤ L₀ * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  have hL₀ : 0 ≤ L₀ := nonneg_of_lipschitz hlip
  rcases eq_or_ne μ 0 with rfl | hμ; · simp [mul_nonneg hL₀ (sq_nonneg _)]
  have hdiff : ‖(x + μ • u) - (x - μ • u)‖ = |2 * μ| * ‖u‖ := by
    rw [show (x + μ • u) - (x - μ • u) = (2 * μ) • u by rw [two_mul, add_smul]; abel,
      norm_smul, Real.norm_eq_abs]
  calc ‖centralGaussianDiff μ h x u‖
      = |(2 * μ)⁻¹| * ‖u‖ * ‖h (x + μ • u) - h (x - μ • u)‖ :=
        norm_centralGaussianDiff_eq μ h x u
    _ ≤ |(2 * μ)⁻¹| * ‖u‖ * (L₀ * (|2 * μ| * ‖u‖)) := by
        gcongr; simpa only [hdiff] using hlip (x + μ • u) (x - μ • u)
    _ = (|(2 * μ)⁻¹| * |2 * μ|) * L₀ * ‖u‖ ^ 2 := by ring
    _ = L₀ * ‖u‖ ^ 2 := by
        rw [← abs_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ), abs_one, one_mul]

end CentralGaussianDiffDefs

/-! ### Banach-valued rank-one reconstruction and Stein unbiasedness -/

section BanachStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma integrable_smulRight_innerSL_comp (A : E →L[ℝ] F) :
    Integrable (fun u : E ↦ (innerSL ℝ u).smulRight (A u)) (ProbabilityTheory.stdGaussian E) := by
  refine ((NonsmoothOptimization.integrable_pow_norm_stdGaussian (E := E) 2).const_mul ‖A‖).mono'
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous₂.comp
      ((innerSL ℝ).continuous.prodMk A.continuous)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  nlinarith [A.le_opNorm u, norm_nonneg u]

private lemma integrable_inner_smul_id (v : E) :
    Integrable (fun u : E ↦ ⟪v, u⟫ • u) (ProbabilityTheory.stdGaussian E) := by
  refine ((NonsmoothOptimization.integrable_pow_norm_stdGaussian (E := E) 2).const_mul ‖v‖).mono'
    ((continuous_const.inner continuous_id).smul continuous_id).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm v u, norm_nonneg u]

/-- **Gaussian rank-one operator reconstruction:** for every `A : E →L[ℝ] F`,
`∫ u, (innerSL ℝ u).smulRight (A u) ∂stdGaussian E = A`. -/
theorem integral_smulRight_innerSL_eq (A : E →L[ℝ] F) :
    ∫ u : E, (innerSL ℝ u).smulRight (A u) ∂ProbabilityTheory.stdGaussian E = A := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (ContinuousLinearMap.apply ℝ F v)
      (∫ u : E, (innerSL ℝ u).smulRight (A u) ∂ProbabilityTheory.stdGaussian E) = A v
  rw [← (ContinuousLinearMap.apply ℝ F v).integral_comp_comm
    (integrable_smulRight_innerSL_comp A)]
  have heq : (fun u : E ↦ ((innerSL ℝ u).smulRight (A u)) v) =
      fun u : E ↦ A (⟪v, u⟫ • u) := funext fun u ↦ by simp [real_inner_comm u v, map_smul]
  simp only [ContinuousLinearMap.apply_apply, heq,
    A.integral_comp_comm (integrable_inner_smul_id v), integral_inner_smul_stdGaussian]

/-- **Gaussian rank-one identity reconstruction:**
`∫ u, (innerSL ℝ u).smulRight u ∂stdGaussian E = ContinuousLinearMap.id ℝ E`. -/
theorem integral_smulRight_innerSL_eq_id :
    ∫ u : E, (innerSL ℝ u).smulRight u ∂ProbabilityTheory.stdGaussian E =
      ContinuousLinearMap.id ℝ E :=
  integral_smulRight_innerSL_eq (ContinuousLinearMap.id ℝ E)

private lemma measurePreserving_neg_stdGaussian :
    MeasurePreserving (fun u : E ↦ -u) (ProbabilityTheory.stdGaussian E)
      (ProbabilityTheory.stdGaussian E) := by
  let fNeg : E ≃ₗᵢ[ℝ] E := { toLinearEquiv := LinearEquiv.neg ℝ, norm_map' := norm_neg }
  exact ⟨measurable_neg, by rw [show (fun u : E ↦ -u) = ⇑fNeg from rfl, stdGaussian_map fNeg]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
private lemma continuous_centralGaussianDiff_of_continuous {h : E → F} (hcont_h : Continuous h)
    (μ : ℝ) (x : E) : Continuous (centralGaussianDiff μ h x) := by
  rw [show centralGaussianDiff μ h x = fun u : E ↦ (2 * μ)⁻¹ •
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (innerSL ℝ u) (h (x + μ • u) - h (x - μ • u))
    from funext (centralGaussianDiff_def μ h x)]
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous₂.comp ((innerSL ℝ).continuous.prodMk
    ((hcont_h.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
      (hcont_h.comp (continuous_const.sub (continuous_const.smul continuous_id)))))).const_smul
    (2 * μ)⁻¹

omit [CompleteSpace F] in
private lemma integrable_centralGaussianDiff_of_hasFDerivAt {L₁ : ℝ} {h : E → F}
    {Dh : E → E →L[ℝ] F} (hDh : ∀ z : E, HasFDerivAt h (Dh z) z)
    (hLip : ∀ z₁ z₂ : E, ‖Dh z₁ - Dh z₂‖ ≤ L₁ * ‖z₁ - z₂‖) {μ : ℝ} (hμ : μ ≠ 0) (x : E) :
    Integrable (centralGaussianDiff μ h x) (ProbabilityTheory.stdGaussian E) := by
  have hcont := continuous_centralGaussianDiff_of_continuous
    (continuous_iff_continuousAt.2 fun z ↦ (hDh z).continuousAt) μ x
  have hdom : Integrable (fun u : E ↦ ‖Dh x‖ * ‖u‖ ^ 2 + (|L₁| * |μ|) * ‖u‖ ^ 3)
      (ProbabilityTheory.stdGaussian E) :=
    ((NonsmoothOptimization.integrable_pow_norm_stdGaussian (E := E) 2).const_mul ‖Dh x‖).add
      ((NonsmoothOptimization.integrable_pow_norm_stdGaussian (E := E) 3).const_mul (|L₁| * |μ|))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  set r : ℝ := |μ| * ‖u‖
  have hmem_pos : x + μ • u ∈ closedBall x r := by simp [norm_smul, Real.norm_eq_abs, r]
  have hmem_neg : x - μ • u ∈ closedBall x r := by simp [norm_smul, Real.norm_eq_abs, r]
  have hderiv_bound : ∀ z ∈ closedBall x r, ‖Dh z‖ ≤ ‖Dh x‖ + |L₁| * r := fun z hz ↦ by
    rw [mem_closedBall_iff_norm] at hz
    linarith [hLip z x, norm_le_insert' (Dh z) (Dh x),
      mul_le_mul (le_abs_self L₁) hz (norm_nonneg _) (abs_nonneg L₁)]
  have hmvt := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hDh z).hasFDerivWithinAt) hderiv_bound hmem_neg hmem_pos
  have hdiff_norm : ‖(x + μ • u) - (x - μ • u)‖ = 2 * |μ| * ‖u‖ := by
    rw [show (x + μ • u) - (x - μ • u) = (2 * μ) • u by rw [two_mul, add_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
  rw [hdiff_norm] at hmvt
  calc ‖centralGaussianDiff μ h x u‖
      ≤ |(2 * μ)⁻¹| * ‖u‖ * ((‖Dh x‖ + |L₁| * (|μ| * ‖u‖)) * (2 * |μ| * ‖u‖)) :=
        (norm_centralGaussianDiff_le μ h x u).trans
          (mul_le_mul_of_nonneg_left hmvt (by positivity))
    _ = ‖Dh x‖ * ‖u‖ ^ 2 + (|L₁| * |μ|) * ‖u‖ ^ 3 := by
        rw [abs_inv, abs_mul, abs_two]; field_simp [(abs_pos.2 hμ).ne']

private lemma integral_centralGaussianDiff_basis {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) {L₁ μ : ℝ} {h : E → F} {Dh : E → E →L[ℝ] F}
    (hDh : ∀ z : E, HasFDerivAt h (Dh z) z)
    (hLip : ∀ z₁ z₂ : E, ‖Dh z₁ - Dh z₂‖ ≤ L₁ * ‖z₁ - z₂‖)
    (hμ : μ ≠ 0) (x : E) (i : Fin (n + 1)) :
    ∫ u, centralGaussianDiff μ h x u (b i) ∂ProbabilityTheory.stdGaussian E =
      ∫ u, (1 / 2 : ℝ) • (Dh (x + μ • u) (b i) + Dh (x - μ • u) (b i))
        ∂ProbabilityTheory.stdGaussian E := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let πγ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1
  let T : (Fin (n + 1) → ℝ) → E := fun z ↦ ∑ j, z j • b j
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  let S : (Fin n → ℝ) → E := fun w ↦ ∑ k : Fin n, w k • b (i.succAbove k)
  have hstd := stdGaussian_eq_map_pi_orthonormalBasis b
  have hT_cont : Continuous T := by fun_prop
  have hmp : MeasurePreserving e (γ.prod γn) πγ :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) i).symm
  have hTe : ∀ (t : ℝ) (w : Fin n → ℝ), T (e (t, w)) = t • b i + S w := fun t w ↦ by
    simp only [T, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [Fin.insertNth_apply_succAbove])
  have hinner_Te : ∀ (t : ℝ) (w : Fin n → ℝ), ⟪T (e (t, w)), b i⟫ = t := fun t w ↦ by
    have hS : ⟪S w, b i⟫ = 0 := by
      simp only [S, sum_inner, real_inner_smul_left]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [b.inner_eq_zero (Fin.succAbove_ne i k), mul_zero]
    rw [hTe t w, inner_add_left, real_inner_smul_left, hS, add_zero,
      real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one]
  have hLHS_map : Integrable (fun u : E ↦ centralGaussianDiff μ h x u (b i)) (πγ.map T) :=
    hstd ▸ (ContinuousLinearMap.apply ℝ F (b i)).integrable_comp
      (integrable_centralGaussianDiff_of_hasFDerivAt hDh hLip hμ x)
  have hRHS_map : Integrable (fun u : E ↦
      (1 / 2 : ℝ) • (Dh (x + μ • u) (b i) + Dh (x - μ • u) (b i))) (πγ.map T) :=
    hstd ▸ (((ContinuousLinearMap.apply ℝ F (b i)).integrable_comp
        (integrable_comp_add_smul_stdGaussian_of_lipschitz hLip μ x)).add
      ((ContinuousLinearMap.apply ℝ F (b i)).integrable_comp (by
        simpa [sub_eq_add_neg, neg_smul] using
          integrable_comp_add_smul_stdGaussian_of_lipschitz hLip (-μ) x))).smul (1 / 2 : ℝ)
  let F₁ : ℝ × (Fin n → ℝ) → F := fun p ↦ centralGaussianDiff μ h x (T (e p)) (b i)
  let F₂ : ℝ × (Fin n → ℝ) → F :=
    fun p ↦ (1 / 2 : ℝ) • (Dh (x + μ • T (e p)) (b i) + Dh (x - μ • T (e p)) (b i))
  have hF₁_int : Integrable F₁ (γ.prod γn) := (hmp.integrable_comp_emb e.measurableEmbedding).2
    ((integrable_map_measure hLHS_map.aestronglyMeasurable hT_cont.aemeasurable).1 hLHS_map)
  have hF₂_int : Integrable F₂ (γ.prod γn) := (hmp.integrable_comp_emb e.measurableEmbedding).2
    ((integrable_map_measure hRHS_map.aestronglyMeasurable hT_cont.aemeasurable).1 hRHS_map)
  rw [hstd, integral_map hT_cont.aemeasurable hLHS_map.aestronglyMeasurable, ← hmp.integral_comp',
    integral_prod_symm F₁ hF₁_int, integral_map hT_cont.aemeasurable
    hRHS_map.aestronglyMeasurable, ← hmp.integral_comp', integral_prod_symm F₂ hF₂_int]
  refine integral_congr_ae ?_
  filter_upwards [hF₁_int.prod_left_ae, hF₂_int.prod_left_ae] with w hw₁ hw₂
  let φ : ℝ → F := fun t ↦
    (2 * μ)⁻¹ • (h (x + μ • (t • b i + S w)) - h (x - μ • (t • b i + S w)))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((1 / 2 : ℝ) •
      (Dh (x + μ • (t • b i + S w)) (b i) + Dh (x - μ • (t • b i + S w)) (b i))) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • b i + S w) (b i) t := by
      simpa using ((hasDerivAt_id t).smul_const (b i)).add_const (S w)
    refine ((((hDh _).comp_hasDerivAt t (by
        simpa using (hline.const_smul μ).const_add x)).sub
      ((hDh _).comp_hasDerivAt t (((hasDerivAt_const t x).sub
        (hline.const_smul μ)).congr_deriv (zero_sub _)))).const_smul (2 * μ)⁻¹).congr_deriv ?_
    simp only [map_neg, map_smul, sub_neg_eq_add, ← smul_add, smul_smul]; congr 1; field_simp [hμ]
  have hF₁_fun : (fun t : ℝ ↦ F₁ (t, w)) = fun t ↦ (t - 0) • φ t := by
    ext t; simp only [F₁, φ, centralGaussianDiff_apply, sub_zero, smul_smul]
    rw [hinner_Te, hTe]; congr 1; ring
  have hF₂_fun : (fun t : ℝ ↦ F₂ (t, w)) = deriv φ := by
    ext t; simp only [F₂, hTe, (hφ_deriv t).deriv]
  rw [hF₁_fun, hF₂_fun]
  simpa using TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
    0 1 φ (fun t ↦ (hφ_deriv t).differentiableAt)
    (by simpa only [hF₁_fun] using hw₁) (by simpa only [hF₂_fun] using hw₂)

/-- **Symmetrized Banach-valued Stein unbiasedness:** if `h : E → F` has globally `L₁`-Lipschitz
Fréchet derivative `Dh : E → E →L[ℝ] F` and `μ ≠ 0`, then `∫ u, centralGaussianDiff μ h x u`
equals `(1 / 2 : ℝ) • ∫ u, (Dh (x + μ • u) + Dh (x - μ • u))` under `stdGaussian E`. -/
theorem integral_centralGaussianDiff_eq_symm_fderiv {L₁ μ : ℝ} {h : E → F} {Dh : E → E →L[ℝ] F}
    (hDh : ∀ z : E, HasFDerivAt h (Dh z) z)
    (hLip : ∀ z₁ z₂ : E, ‖Dh z₁ - Dh z₂‖ ≤ L₁ * ‖z₁ - z₂‖) (hμ : μ ≠ 0) (x : E) :
    ∫ u, centralGaussianDiff μ h x u ∂ProbabilityTheory.stdGaussian E =
      (1 / 2 : ℝ) • ∫ u, (Dh (x + μ • u) + Dh (x - μ • u)) ∂ProbabilityTheory.stdGaussian E := by
  rcases subsingleton_or_nontrivial E with hE | hE; · exact Subsingleton.elim _ _
  let n := Module.finrank ℝ E - 1
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (Nat.sub_add_cancel finrank_pos).symm)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hint_cd := integrable_centralGaussianDiff_of_hasFDerivAt hDh hLip hμ x
  have hint_Dh_pos := integrable_comp_add_smul_stdGaussian_of_lipschitz hLip μ x
  have hint_Dh_neg : Integrable (fun u : E ↦ Dh (x - μ • u))
      (ProbabilityTheory.stdGaussian E) := by
    simpa [sub_eq_add_neg, neg_smul] using
      integrable_comp_add_smul_stdGaussian_of_lipschitz hLip (-μ) x
  have hLHS : (∫ u, centralGaussianDiff μ h x u ∂ProbabilityTheory.stdGaussian E) v =
      ∫ u, centralGaussianDiff μ h x u v ∂ProbabilityTheory.stdGaussian E :=
    ((ContinuousLinearMap.apply ℝ F v).integral_comp_comm hint_cd).symm
  have hRHS : ((1 / 2 : ℝ) •
      ∫ u, (Dh (x + μ • u) + Dh (x - μ • u)) ∂ProbabilityTheory.stdGaussian E) v =
      ∫ u, (1 / 2 : ℝ) • (Dh (x + μ • u) v + Dh (x - μ • u) v)
        ∂ProbabilityTheory.stdGaussian E := by
    change (1 / 2 : ℝ) • (ContinuousLinearMap.apply ℝ F v)
        (∫ u, (Dh (x + μ • u) + Dh (x - μ • u)) ∂ProbabilityTheory.stdGaussian E) = _
    rw [← (ContinuousLinearMap.apply ℝ F v).integral_comp_comm
      (show Integrable (fun u : E ↦ Dh (x + μ • u) + Dh (x - μ • u))
        (ProbabilityTheory.stdGaussian E) from hint_Dh_pos.add hint_Dh_neg),
      ← integral_smul]; simp
  rw [hLHS, hRHS, ← b.sum_repr' v]; simp_rw [map_sum, map_smul]
  have hsum_rhs : ∀ u : E,
      (1 / 2 : ℝ) • ((∑ i, ⟪b i, v⟫ • Dh (x + μ • u) (b i)) +
          ∑ i, ⟪b i, v⟫ • Dh (x - μ • u) (b i)) =
        ∑ i, ⟪b i, v⟫ • ((1 / 2 : ℝ) • (Dh (x + μ • u) (b i) + Dh (x - μ • u) (b i))) :=
    fun u ↦ by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, smul_comm]
  simp_rw [hsum_rhs]
  have hint_cd_i : ∀ i : Fin (n + 1),
      Integrable (fun u : E ↦ ⟪b i, v⟫ • centralGaussianDiff μ h x u (b i))
        (ProbabilityTheory.stdGaussian E) := fun i ↦
    ((ContinuousLinearMap.apply ℝ F (b i)).integrable_comp hint_cd).smul _
  have hint_Dh_i : ∀ i : Fin (n + 1),
      Integrable (fun u : E ↦ ⟪b i, v⟫ • ((1 / 2 : ℝ) •
          (Dh (x + μ • u) (b i) + Dh (x - μ • u) (b i))))
        (ProbabilityTheory.stdGaussian E) := fun i ↦
    ((((ContinuousLinearMap.apply ℝ F (b i)).integrable_comp hint_Dh_pos).add
      ((ContinuousLinearMap.apply ℝ F (b i)).integrable_comp hint_Dh_neg)).smul _).smul _
  rw [integral_finsetSum _ fun i _ ↦ hint_cd_i i, integral_finsetSum _ fun i _ ↦ hint_Dh_i i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_smul, integral_smul, integral_centralGaussianDiff_basis b hDh hLip hμ x i]

/-- **Banach-valued Stein unbiasedness:** if `h : E → F` has globally `L₁`-Lipschitz Fréchet
derivative `Dh : E → E →L[ℝ] F` and `μ ≠ 0`, then
`∫ u, centralGaussianDiff μ h x u ∂stdGaussian E = ∫ u, Dh (x + μ • u) ∂stdGaussian E`. -/
theorem integral_centralGaussianDiff_eq_average_fderiv {L₁ μ : ℝ} {h : E → F} {Dh : E → E →L[ℝ] F}
    (hDh : ∀ z : E, HasFDerivAt h (Dh z) z)
    (hLip : ∀ z₁ z₂ : E, ‖Dh z₁ - Dh z₂‖ ≤ L₁ * ‖z₁ - z₂‖) (hμ : μ ≠ 0) (x : E) :
    ∫ u, centralGaussianDiff μ h x u ∂ProbabilityTheory.stdGaussian E =
      ∫ u, Dh (x + μ • u) ∂ProbabilityTheory.stdGaussian E := by
  have hint_pos := integrable_comp_add_smul_stdGaussian_of_lipschitz hLip μ x
  have hint_neg : Integrable (fun u : E ↦ Dh (x - μ • u)) (ProbabilityTheory.stdGaussian E) := by
    simpa [sub_eq_add_neg, neg_smul] using
      integrable_comp_add_smul_stdGaussian_of_lipschitz hLip (-μ) x
  have hsymm : ∫ u, Dh (x - μ • u) ∂ProbabilityTheory.stdGaussian E =
      ∫ u, Dh (x + μ • u) ∂ProbabilityTheory.stdGaussian E := by
    simpa only [Function.comp_def, smul_neg, sub_neg_eq_add] using
      ((measurePreserving_neg_stdGaussian (E := E)).integral_comp
        measurableEmbedding_neg (fun u : E ↦ Dh (x - μ • u))).symm
  rw [integral_centralGaussianDiff_eq_symm_fderiv hDh hLip hμ x,
    integral_add hint_pos hint_neg, hsymm, ← two_smul ℝ, smul_smul]; norm_num

private lemma norm_integral_add_smul_sub_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {Φ : E → G} {L : ℝ} (hLip : ∀ z₁ z₂ : E, ‖Φ z₁ - Φ z₂‖ ≤ L * ‖z₁ - z₂‖)
    (μ : ℝ) (x : E) :
    ‖(∫ u : E, Φ (x + μ • u) ∂ProbabilityTheory.stdGaussian E) - Φ x‖ ≤
      |μ| * L * Real.sqrt (Module.finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hc : ∀ u : E, Φ (x + μ • u) = Φ x := fun u ↦ by
      rw [Subsingleton.elim u 0, smul_zero, add_zero]
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, Real.sqrt_zero, mul_zero]; simp [hc]
  have hL : 0 ≤ L := nonneg_of_lipschitz hLip
  have hint := integrable_comp_add_smul_stdGaussian_of_lipschitz hLip μ x
  rw [show (∫ u : E, Φ (x + μ • u) ∂ProbabilityTheory.stdGaussian E) - Φ x =
      ∫ u : E, (Φ (x + μ • u) - Φ x) ∂ProbabilityTheory.stdGaussian E by
    conv_lhs => rw [show Φ x = ∫ _u : E, Φ x ∂ProbabilityTheory.stdGaussian E by simp]
    exact (integral_sub hint (integrable_const (Φ x))).symm]
  calc ‖∫ u : E, (Φ (x + μ • u) - Φ x) ∂ProbabilityTheory.stdGaussian E‖
      ≤ ∫ u : E, ‖Φ (x + μ • u) - Φ x‖ ∂ProbabilityTheory.stdGaussian E :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : E, (|μ| * L) * ‖u‖ ∂ProbabilityTheory.stdGaussian E := by
        refine integral_mono (hint.sub (integrable_const (Φ x))).norm
          (integrable_norm_stdGaussian.const_mul (|μ| * L)) fun u ↦ ?_
        have h := hLip (x + μ • u) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h; linarith
    _ = |μ| * L * ∫ u : E, ‖u‖ ∂ProbabilityTheory.stdGaussian E := integral_const_mul _ _
    _ ≤ |μ| * L * Real.sqrt (Module.finrank ℝ E) :=
        mul_le_mul_of_nonneg_left integral_norm_stdGaussian_le_sqrt_finrank
          (mul_nonneg (abs_nonneg μ) hL)

/-- **Sharp `|μ| * L₁ * √d` operator bias bound:** for `h : E → F` with globally `L₁`-Lipschitz
Fréchet derivative `Dh` and nonzero smoothing radius `μ ≠ 0`,
`‖(∫ u, centralGaussianDiff μ h x u ∂stdGaussian E) - Dh x‖ ≤ |μ| * L₁ * √(finrank ℝ E)`.
(Note that `μ ≠ 0` is essential because `centralGaussianDiff 0 = 0`.) -/
theorem norm_integral_centralGaussianDiff_sub_fderiv_le {L₁ μ : ℝ} {h : E → F}
    {Dh : E → E →L[ℝ] F} (hDh : ∀ z : E, HasFDerivAt h (Dh z) z)
    (hLip : ∀ z₁ z₂ : E, ‖Dh z₁ - Dh z₂‖ ≤ L₁ * ‖z₁ - z₂‖) (hμ : μ ≠ 0) (x : E) :
    ‖(∫ u, centralGaussianDiff μ h x u ∂ProbabilityTheory.stdGaussian E) - Dh x‖ ≤
      |μ| * L₁ * Real.sqrt (Module.finrank ℝ E) := by
  rw [integral_centralGaussianDiff_eq_average_fderiv hDh hLip hμ x]
  exact norm_integral_add_smul_sub_le hLip μ x

omit [CompleteSpace F] in
/-- **Second-moment bound for the central Gaussian Jacobian estimator:** for any globally
`L₀`-Lipschitz map `h : E → F` and any smoothing radius `μ : ℝ` (including `μ ≠ 0`),
`∫ u, ‖centralGaussianDiff μ h x u‖ ^ 2 ∂stdGaussian E ≤ L₀ ^ 2 * (d ^ 2 + 2 * d)`. -/
theorem integral_norm_centralGaussianDiff_sq_le {h : E → F} {L₀ : ℝ}
    (hlip : ∀ a b : E, ‖h a - h b‖ ≤ L₀ * ‖a - b‖) (μ : ℝ) (x : E) :
    ∫ u, ‖centralGaussianDiff μ h x u‖ ^ 2 ∂ProbabilityTheory.stdGaussian E ≤
      L₀ ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) := by
  have hcont_h : Continuous h := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |L₀|) fun a b ↦
    by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg L₀)]
      exact (hlip a b).trans (by gcongr; exact le_abs_self L₀)).continuous
  have hpt : ∀ u : E, ‖centralGaussianDiff μ h x u‖ ^ 2 ≤ L₀ ^ 2 * ‖u‖ ^ 4 := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu; · simp
    nlinarith [pow_le_pow_left₀ (norm_nonneg _)
      (norm_centralGaussianDiff_le_of_lipschitz hlip μ x u) 2,
      show (L₀ * ‖u‖ ^ 2) ^ 2 = L₀ ^ 2 * ‖u‖ ^ 4 by ring]
  have hint_dom : Integrable (fun u : E ↦ L₀ ^ 2 * ‖u‖ ^ 4) (ProbabilityTheory.stdGaussian E) :=
    (NonsmoothOptimization.integrable_pow_norm_stdGaussian (E := E) 4).const_mul _
  have hint_lhs : Integrable (fun u : E ↦ ‖centralGaussianDiff μ h x u‖ ^ 2)
      (ProbabilityTheory.stdGaussian E) :=
    hint_dom.mono' ((continuous_centralGaussianDiff_of_continuous hcont_h μ x).norm.pow
      2).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt u)
  calc ∫ u, ‖centralGaussianDiff μ h x u‖ ^ 2 ∂ProbabilityTheory.stdGaussian E
      ≤ ∫ u, L₀ ^ 2 * ‖u‖ ^ 4 ∂ProbabilityTheory.stdGaussian E :=
        integral_mono hint_lhs hint_dom hpt
    _ = L₀ ^ 2 * ∫ u, ‖u‖ ^ 4 ∂ProbabilityTheory.stdGaussian E := integral_const_mul _ _
    _ = L₀ ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) := by
        rw [integral_norm_pow_four_stdGaussian]; ring

end BanachStein

/-! ### Scalar two-point Stein unbiasedness and √d gradient bias bound -/

section ScalarTwoPointStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Stein unbiasedness of the symmetric two-point Gaussian estimator:** for any `L`-smooth
pair `(f, g)` and nonzero smoothing radius `μ ≠ 0`,
`∫ u, NonsmoothOptimization.gaussianTwoPointEst f μ x u ∂stdGaussian E =
gaussianSmoothGrad μ g x`. -/
theorem integral_gaussianTwoPointEst_eq_gaussianSmoothGrad {L μ : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hμ : μ ≠ 0) (x : E) :
    ∫ u, NonsmoothOptimization.gaussianTwoPointEst f μ x u ∂ProbabilityTheory.stdGaussian E =
      gaussianSmoothGrad μ g x := by
  have hLip : ∀ z₁ z₂ : E, ‖innerSL ℝ (g z₁) - innerSL ℝ (g z₂)‖ ≤ L * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by
      rw [← map_sub (innerSL ℝ : E →L[ℝ] StrongDual ℝ E), innerSL_apply_norm]
      exact h.lipschitz z₁ z₂
  let T : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hT_apply : ∀ y : E, T (innerSL ℝ y) = y := (InnerProductSpace.toDual ℝ E).symm_apply_apply
  have h1 := congrArg T (integral_centralGaussianDiff_eq_average_fderiv h.hasFDerivAt hLip hμ x)
  rw [← T.integral_comp_comm
      (integrable_centralGaussianDiff_of_hasFDerivAt h.hasFDerivAt hLip hμ x),
    ← T.integral_comp_comm (integrable_comp_add_smul_stdGaussian_of_lipschitz hLip μ x)] at h1
  simpa only [centralGaussianDiff_real_eq_innerSL, hT_apply, gaussianSmoothGrad_def] using h1

/-- **Dimension-square-root smoothed gradient bias bound:** for any `L`-smooth pair `(f, g)`,
smoothing radius `μ : ℝ`, and `x : E`,
`‖gaussianSmoothGrad μ g x - g x‖ ≤ |μ| * L * √(finrank ℝ E)`. -/
theorem norm_gaussianSmoothGrad_sub_le_sqrt_finrank {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    ‖gaussianSmoothGrad μ g x - g x‖ ≤ |μ| * L * Real.sqrt (Module.finrank ℝ E) := by
  rw [gaussianSmoothGrad_def]; exact norm_integral_add_smul_sub_le h.lipschitz μ x

end ScalarTwoPointStein

/-! ### Affine exactness and non-affine sharpness witnesses -/

section AffineWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- On an affine map `y ↦ A y + b` with nonzero smoothing radius `μ ≠ 0`, `centralGaussianDiff`
simplifies pointwise to the rank-one operator `(innerSL ℝ u).smulRight (A u)`. -/
theorem centralGaussianDiff_affine {μ : ℝ} (hμ : μ ≠ 0) (A : E →L[ℝ] F) (b : F) (x u : E) :
    centralGaussianDiff μ (fun y ↦ A y + b) x u = (innerSL ℝ u).smulRight (A u) := by
  ext v
  simp only [centralGaussianDiff_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [show (A (x + μ • u) + b) - (A (x - μ • u) + b) = (2 * μ) • A u by
      rw [map_add, map_sub, map_smul, two_mul, add_smul]; abel,
    smul_smul]
  congr 1; field_simp [hμ]

/-- **Affine exactness witness:** for any affine map `y ↦ A y + b` and any nonzero smoothing
radius `μ ≠ 0`, the central Gaussian estimator recovers `A` with zero bias. -/
theorem integral_centralGaussianDiff_affine {μ : ℝ} (hμ : μ ≠ 0) (A : E →L[ℝ] F) (b : F)
    (x : E) :
    ∫ u, centralGaussianDiff μ (fun y ↦ A y + b) x u ∂ProbabilityTheory.stdGaussian E = A := by
  rw [show (fun u : E ↦ centralGaussianDiff μ (fun y ↦ A y + b) x u) =
      fun u : E ↦ (innerSL ℝ u).smulRight (A u) from funext (centralGaussianDiff_affine hμ A b x)]
  exact integral_smulRight_innerSL_eq A

end AffineWitnesses

/-- `Real.sin` has everywhere Fréchet derivative `t ↦ (Real.cos t) • ContinuousLinearMap.id ℝ ℝ`
which is globally `1`-Lipschitz. -/
theorem hasFDerivAt_sin_lipschitz :
    (∀ t : ℝ, HasFDerivAt Real.sin ((Real.cos t) • ContinuousLinearMap.id ℝ ℝ) t) ∧
      ∀ t₁ t₂ : ℝ,
        ‖(Real.cos t₁) • ContinuousLinearMap.id ℝ ℝ -
          (Real.cos t₂) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 * ‖t₁ - t₂‖ := by
  refine ⟨fun t ↦ (Real.hasDerivAt_sin t).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]), fun t₁ t₂ ↦ ?_⟩
  rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, one_mul]
  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul t₁ t₂

/-- Exact evaluation of the central Gaussian difference estimator of `Real.sin` at `0` with
radius `1`: its expectation equals `exp (-1 / 2) • ContinuousLinearMap.id ℝ ℝ`. -/
theorem integral_centralGaussianDiff_sin_zero :
    ∫ u : ℝ, centralGaussianDiff 1 Real.sin 0 u ∂ProbabilityTheory.stdGaussian ℝ =
      Real.exp (-1 / 2) • ContinuousLinearMap.id ℝ ℝ := by
  have hstd_eq : ProbabilityTheory.stdGaussian ℝ = gaussianReal 0 1 := by
    apply Measure.ext_of_charFun; ext t
    rw [charFun_stdGaussian, charFun_gaussianReal]; congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, Real.norm_eq_abs]
    norm_cast; rw [sq_abs]; ring
  have hcos_int : ∫ u : ℝ, Real.cos u ∂ProbabilityTheory.stdGaussian ℝ = Real.exp (-1 / 2) := by
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) 1
    rw [charFun_apply_real] at hcf
    rw [hstd_eq, show (∫ u : ℝ, Real.cos u ∂gaussianReal 0 1) =
        (∫ u : ℝ, Complex.exp ((1 : ℝ) * u * Complex.I) ∂gaussianReal 0 1).re from by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun u ↦ by simp))]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        simp [Complex.exp_mul_I, ← Complex.ofReal_cos]), hcf]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, NNReal.coe_one,
      one_pow]
    rw [show (0 * Complex.I - 1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [integral_centralGaussianDiff_eq_average_fderiv
      hasFDerivAt_sin_lipschitz.1 hasFDerivAt_sin_lipschitz.2 one_ne_zero (0 : ℝ),
    show (fun u : ℝ ↦ (Real.cos ((0 : ℝ) + (1 : ℝ) • u)) • ContinuousLinearMap.id ℝ ℝ) =
      fun u : ℝ ↦ Real.cos u • ContinuousLinearMap.id ℝ ℝ by ext u; simp,
    integral_smul_const, hcos_int]

/-- **Non-affine bias sharpness witness on `ℝ`:** for `Real.sin` at `0` with `μ = 1`, the central
Gaussian estimator has strictly nonzero bias while obeying the `|μ| * L₁ * √1 = 1` bound. -/
private lemma centralGaussianDiff_sin_witness :
    (∫ u : ℝ, centralGaussianDiff 1 Real.sin 0 u ∂ProbabilityTheory.stdGaussian ℝ) ≠
        ContinuousLinearMap.id ℝ ℝ ∧
      ‖(∫ u : ℝ, centralGaussianDiff 1 Real.sin 0 u ∂ProbabilityTheory.stdGaussian ℝ) -
          ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hv := DFunLike.congr_fun (integral_centralGaussianDiff_sin_zero.symm.trans heq) (1 : ℝ)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hv
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)]
  · simpa [Real.cos_zero] using norm_integral_centralGaussianDiff_sub_fderiv_le
      hasFDerivAt_sin_lipschitz.1 hasFDerivAt_sin_lipschitz.2 one_ne_zero (0 : ℝ)

end PaperLib.Optimization

end
