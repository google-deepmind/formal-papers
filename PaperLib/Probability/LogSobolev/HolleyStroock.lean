module

public import PaperLib.Probability.LogSobolev.Tensorization
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.CovarianceBilin

import PaperLib.Probability.Concentration.GaussianHolder
import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
public import TauCeti.Probability.Concentration.Poincare.Linear
public import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# Rothaus Linearization, Holley–Stroock Perturbations, and Otto–Reznikoff Diagonal Dominance

This module establishes three foundational structural tools for logarithmic Sobolev inequalities on
real normed spaces and general measurable spaces:

1. **Smooth saturation and Rothaus linearization**: using a smooth odd `1`-Lipschitz saturation
   family `ψ_n` and a third-order Taylor expansion of `(1 + r) ^ 2 * log ((1 + r) ^ 2)` on
   `[-1 / 2, 1 / 2]`, every probability measure satisfying `LogSobolevInequality μ C` (`C : ℝ`)
   satisfies `PoincareInequality μ C`, hence `poincareConstant μ ≤ logSobolevConstant μ`,
   covariance bounds on Hilbert spaces, and `variance f μ ≤ C * K ^ 2` for `K`-Lipschitz
   observables on finite-dimensional Borel normed spaces.
2. **Holley–Stroock bounded perturbation theorem**: for Mathlib's canonical Gibbs-tilted
   probability measure `μ.tilted V` with `∀ᵐ x ∂μ, V x ∈ Set.Icc a b`, the Rothaus–Holley–Stroock
   variational characterization of functional entropy (`entropy_eq_iInf_integral_entropyDefect`)
   gives `(μ.tilted V).entropy g ≤ (Real.exp b / Z) * μ.entropy g ≤ Real.exp (b - a) * μ.entropy g`
   and `variance f (μ.tilted V) ≤ Real.exp (b - a) * variance f μ`. Canceling the partition
   function `Z` against the reverse Dirichlet-energy bound yields `LogSobolevInequality` and
   `PoincareInequality` with factor `Real.exp (b - a)`.
3. **Otto–Reznikoff diagonal dominance and conditional Gibbs factorization**: via Gershgorin
   row-sum PSD dominance (`Matrix.posSemidef_diagonal_sub_of_rowSum_le`), symmetric matrices with
   `∀ i, d i + ∑ j ≠ i, |A i j| ≤ A i i` satisfy `(A - Matrix.diagonal d).PosSemidef` (and
   `c • 1 ≤ A` when `d = fun _ ↦ c`). For mean-field Hamiltonians
   `H x = ∑ i, V (x i) + (1 / (2 * N)) * ∑ i, ∑ j, W (x i) (x j)` with symmetric pair
   interaction `W`, isolating site `i` in `H (Function.update x i y)` yields a `y`-independent
   remainder canceled by `tilted_add_const`, giving uniform-in-`N` single-site conditional LSI
   bounds and explicit high-temperature and weak-interaction diagonal-dominance margins.
4. **Domain-authentic `[Nontrivial]` witnesses**: on `ℝ`, `(gaussianReal 0 1).tilted Real.cos`
   satisfies `LogSobolevInequality` with `Real.exp 2`, while `bernoulliMeasure 1 0 p` (`0 < p < 1`)
   satisfies no `LogSobolevInequality C` for any `C : ℝ`.

## Main declarations

* `MeasureTheory.Measure.LogSobolevInequality.toPoincareInequality`,
  `PaperLib.Probability.LogSobolev.poincareConstant`, `MeasureTheory.Measure.poincareConstant_def`,
  `PaperLib.Probability.LogSobolev.poincareConstant_le`,
  `PaperLib.Probability.LogSobolev.poincareConstant_le_iff`,
  
  `MeasureTheory.Measure.LogSobolevInequality.covarianceBilin_self_le`,
  
  `MeasureTheory.Measure.LogSobolevInequality.variance_le_of_lipschitzWith`,
  `MeasureTheory.Measure.poincareConstant_le_logSobolevConstant`: Rothaus linearization and
  consequences.
* `MeasureTheory.Measure.tilted_add_const`, `MeasureTheory.Measure.tilted_const_add`,
  `MeasureTheory.Measure.entropy_tilted_le_div`, `MeasureTheory.Measure.entropy_tilted_le`,
  `MeasureTheory.Measure.variance_tilted_le_div`, `MeasureTheory.Measure.variance_tilted_le`,
  `MeasureTheory.Measure.LogSobolevInequality.tilted`,
  `MeasureTheory.Measure.PoincareInequality.tilted`,
  `MeasureTheory.Measure.logSobolevConstant_tilted_le`,
  `MeasureTheory.Measure.poincareConstant_tilted_le`: Holley–Stroock perturbation theory.
* `Matrix.IsHermitian.posSemidef_sub_diagonal_of_rowSum_le`,
  `Matrix.IsHermitian.posSemidef_sub_smul_one_of_rowSum_le`,
  `Matrix.IsHermitian.le_dotProduct_mulVec_of_rowSum_le`,
  `MeasureTheory.Measure.meanFieldHamiltonian_update_eq`,
  `MeasureTheory.Measure.tilted_meanFieldHamiltonian_update`,
  `MeasureTheory.Measure.LogSobolevInequality.tilted_meanField_update`,
  `MeasureTheory.Measure.LogSobolevInequality.tilted_meanField_update_weak`,
  `MeasureTheory.Measure.exists_pos_of_exp_neg_mul_sub_mul_pos`,
  `MeasureTheory.Measure.uniform_diagonalDominance_highTemp`,
  `MeasureTheory.Measure.uniform_diagonalDominance_weakInteraction`: Otto–Reznikoff spectral
  margin and uniform-in-`N` positivity bounds.
* `ProbabilityTheory.logSobolevInequality_tilted_cos_gaussianReal`,
  `MeasureTheory.Measure.not_logSobolevInequality_bernoulliMeasure`,
  `MeasureTheory.Measure.exists_nontrivial_tilted_logSobolevInequality_and_not`: `[Nontrivial]`
  witnesses on `ℝ`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Matrix NNReal Topology unitInterval

/-! ### Part 1: Smooth saturation and Rothaus linearization -/

namespace MeasureTheory.Measure

section SmoothSaturation

private noncomputable def satBumpHS (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)
private lemma satBumpHS_apply (u : ℝ) :
    satBumpHS u = Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u) := rfl
private lemma contDiff_satBumpHS : ContDiff ℝ ∞ satBumpHS :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
private lemma satBumpHS_nonneg (u : ℝ) : 0 ≤ satBumpHS u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private lemma satBumpHS_le_one (u : ℝ) : satBumpHS u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
private lemma satBumpHS_even (u : ℝ) : satBumpHS (-u) = satBumpHS u := by
  rw [satBumpHS_apply, satBumpHS_apply, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
private lemma satBumpHS_eq_one_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : satBumpHS u = 1 := by
  have hle : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  simp [satBumpHS_apply, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + u)]
private noncomputable def smoothSatHS (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBumpHS u
private lemma smoothSatHS_apply (t : ℝ) : smoothSatHS t = ∫ u in (0 : ℝ)..t, satBumpHS u := rfl
private lemma hasDerivAt_smoothSatHS (t : ℝ) : HasDerivAt smoothSatHS (satBumpHS t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBumpHS.continuous.intervalIntegrable 0 t)
    (contDiff_satBumpHS.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBumpHS.continuous.continuousAt
private lemma contDiff_smoothSatHS : ContDiff ℝ ∞ smoothSatHS :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSatHS t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSatHS t).deriv] using contDiff_satBumpHS⟩

private lemma smoothSatHS_odd (t : ℝ) : smoothSatHS (-t) = -smoothSatHS t := by
  rw [smoothSatHS_apply, smoothSatHS_apply]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBumpHS) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, satBumpHS_even] at hcomp
  rw [hcomp, intervalIntegral.integral_symm]

private lemma smoothSatHS_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothSatHS t :=
  intervalIntegral.integral_nonneg ht fun u _ ↦ satBumpHS_nonneg u

private lemma smoothSatHS_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSatHS t ≤ t := by
  calc smoothSatHS t = ∫ u in (0 : ℝ)..t, satBumpHS u := rfl
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          (contDiff_satBumpHS.continuous.intervalIntegrable (μ := volume) 0 t)
          intervalIntegrable_const fun u _ ↦ satBumpHS_le_one u
    _ = t := by simp

private lemma smoothSatHS_le_two_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSatHS t ≤ 2 := by
  rcases le_or_gt t 2 with ht2 | ht2
  · exact (smoothSatHS_le_self_of_nonneg ht).trans ht2
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (contDiff_satBumpHS.continuous.intervalIntegrable (μ := volume) 0 2)
      (contDiff_satBumpHS.continuous.intervalIntegrable (μ := volume) 2 t)).symm
    have hzero : ∫ u in (2 : ℝ)..t, satBumpHS u = 0 := by
      rw [intervalIntegral.integral_of_le ht2.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [satBumpHS, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
    calc smoothSatHS t = (∫ u in (0 : ℝ)..2, satBumpHS u) + ∫ u in (2 : ℝ)..t, satBumpHS u :=
          hsplit
      _ = smoothSatHS 2 := by rw [hzero, add_zero]; rfl
      _ ≤ 2 := smoothSatHS_le_self_of_nonneg zero_le_two

private lemma abs_smoothSatHS_le_abs (t : ℝ) : |smoothSatHS t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSatHS_nonneg_of_nonneg ht), abs_of_nonneg ht]
    exact smoothSatHS_le_self_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSatHS t = -smoothSatHS (-t) by rw [smoothSatHS_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSatHS_nonneg_of_nonneg hnt), abs_of_nonpos ht]
    exact smoothSatHS_le_self_of_nonneg hnt

private lemma abs_smoothSatHS_le_two (t : ℝ) : |smoothSatHS t| ≤ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSatHS_nonneg_of_nonneg ht)]
    exact smoothSatHS_le_two_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSatHS t = -smoothSatHS (-t) by rw [smoothSatHS_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSatHS_nonneg_of_nonneg hnt)]
    exact smoothSatHS_le_two_of_nonneg hnt

private lemma smoothSatHS_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    smoothSatHS t = t := by
  rw [smoothSatHS_apply, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
  · simp
  · intro u hu
    have habsu : |u| ≤ 1 := by
      rcases le_total 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hu
        exact abs_le.mpr ⟨by linarith [hu.1], hu.2.trans (abs_le.mp ht).2⟩
      · rw [uIcc_of_ge ht0] at hu
        exact abs_le.mpr ⟨(abs_le.mp ht).1.trans hu.1, by linarith [hu.2]⟩
    exact satBumpHS_eq_one_of_abs_le_one habsu

private noncomputable def truncSatHS {E : Type*} (f : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ((n : ℝ) + 1) * smoothSatHS (f x / ((n : ℝ) + 1))

private lemma truncSatHS_def {E : Type*} (f : E → ℝ) (n : ℕ) :
    truncSatHS f n = fun x ↦ ((n : ℝ) + 1) * smoothSatHS (f x / ((n : ℝ) + 1)) := rfl

private lemma truncSatHS_apply {E : Type*} (f : E → ℝ) (n : ℕ) (x : E) :
    truncSatHS f n x = ((n : ℝ) + 1) * smoothSatHS (f x / ((n : ℝ) + 1)) := rfl

private lemma contDiff_truncSatHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (truncSatHS f n) := by
  rw [truncSatHS_def]
  exact contDiff_const.mul (contDiff_smoothSatHS.comp (hf.div_const ((n : ℝ) + 1)))

private lemma abs_truncSatHS_le_mul {E : Type*} (f : E → ℝ) (n : ℕ) (x : E) :
    |truncSatHS f n x| ≤ 2 * ((n : ℝ) + 1) := by
  rw [truncSatHS_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_smoothSatHS_le_two _) hn_pos.le

private lemma abs_truncSatHS_le_abs {E : Type*} (f : E → ℝ) (n : ℕ) (x : E) :
    |truncSatHS f n x| ≤ |f x| := by
  rw [truncSatHS_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos]
  calc ((n : ℝ) + 1) * |smoothSatHS (f x / ((n : ℝ) + 1))|
      ≤ ((n : ℝ) + 1) * |f x / ((n : ℝ) + 1)| :=
        mul_le_mul_of_nonneg_left (abs_smoothSatHS_le_abs _) hn_pos.le
    _ = |f x| := by rw [abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne']

private lemma norm_fderiv_truncSatHS_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ‖fderiv ℝ (truncSatHS f n) x‖ =
      satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • f
  have hfd_at : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hα_diff : DifferentiableAt ℝ α x := hfd_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
  have hd1 : DifferentiableAt ℝ (smoothSatHS ∘ α) x :=
    (contDiff_smoothSatHS.differentiable (by simp)).differentiableAt.comp x hα_diff
  have heq : truncSatHS f n = ((n : ℝ) + 1) • (smoothSatHS ∘ α) := by
    ext y; simp [truncSatHS_apply, α, div_eq_inv_mul]
  have hsat_fderiv : fderiv ℝ smoothSatHS (α x) =
      satBumpHS (α x) • ContinuousLinearMap.id ℝ ℝ := by
    rw [(hasDerivAt_smoothSatHS (α x)).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext_ring (by simp)
  rw [heq, fderiv_const_smul hd1, fderiv_comp x
      ((contDiff_smoothSatHS.differentiable (by simp)).differentiableAt) hα_diff,
    hsat_fderiv, show α = (((n : ℝ) + 1)⁻¹ : ℝ) • f from rfl, fderiv_const_smul hfd_at,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn_pos,
    abs_of_pos (inv_pos.mpr hn_pos), abs_of_nonneg (satBumpHS_nonneg _)]
  have hcancel :
      ((n : ℝ) + 1) * (satBumpHS (((n : ℝ) + 1)⁻¹ * f x) * ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖) =
        satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖ := by
    have harg : ((n : ℝ) + 1)⁻¹ * f x = f x / ((n : ℝ) + 1) := by ring
    rw [harg]
    calc ((n : ℝ) + 1) * (satBumpHS (f x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖)
        = (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) *
            (satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖) := by ring
      _ = satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖ := by
          rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
  simpa only [α, Pi.smul_apply, smul_eq_mul, mul_assoc] using hcancel

private lemma tendsto_truncSatHS {E : Type*} (f : E → ℝ) (x : E) :
    Tendsto (fun n ↦ truncSatHS f n x) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn_ge)]
  rw [truncSatHS_apply, smoothSatHS_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hn_pos.ne']

private lemma tendsto_norm_fderiv_truncSatHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    Tendsto (fun n ↦ ‖fderiv ℝ (truncSatHS f n) x‖ ^ 2) atTop (𝓝 (‖fderiv ℝ f x‖ ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn_ge)]
  rw [norm_fderiv_truncSatHS_eq hf, satBumpHS_eq_one_of_abs_le_one habs, one_mul]

end SmoothSaturation

section RothausLinearization

private lemma monotoneOn_Icc_of_hasDerivAt {F F' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u)
    (hnn : ∀ u ∈ Ioo a b, 0 ≤ F' u) : MonotoneOn F (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]
  exact hnn u hu

private lemma antitoneOn_Icc_of_hasDerivAt {F F' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u)
    (hnp : ∀ u ∈ Ioo a b, F' u ≤ 0) : AntitoneOn F (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]
  exact hnp u hu

private lemma scalar_taylor_sq_mul_log {r : ℝ} (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |(1 + r) ^ 2 * Real.log ((1 + r) ^ 2) - (2 * r + 3 * r ^ 2)| ≤ 4 / 3 * |r| ^ 3 := by
  have hphi : (1 + r) ^ 2 * Real.log ((1 + r) ^ 2) = 2 * (1 + r) ^ 2 * Real.log (1 + r) := by
    rw [Real.log_pow]; push_cast; ring
  rw [hphi]
  let D : ℝ → ℝ := fun u ↦ 2 * (1 + u) ^ 2 * Real.log (1 + u) - (2 * u + 3 * u ^ 2)
  let D' : ℝ → ℝ := fun u ↦ 4 * (1 + u) * Real.log (1 + u) - 4 * u
  let D'' : ℝ → ℝ := fun u ↦ 4 * Real.log (1 + u)
  have hD_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt D (D' u) u := by
    have h1 : HasDerivAt (fun x ↦ 2 * (1 + x) ^ 2) (4 * (1 + u)) u :=
      (((hasDerivAt_id u).const_add 1).pow 2 |>.const_mul 2).congr_deriv
        (by simp only [id_eq]; ring)
    have h2 : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log hu.ne'
    have h3 : HasDerivAt (fun x ↦ 2 * x + 3 * x ^ 2) (2 + 6 * u) u :=
      (((hasDerivAt_id u).const_mul 2).add
        (((hasDerivAt_id u).pow 2).const_mul 3)).congr_deriv (by simp only [id_eq]; ring)
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    dsimp only [D']
    field_simp [hu.ne']
    ring
  have hD'_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt D' (D'' u) u := by
    have h1 : HasDerivAt (fun x ↦ 4 * (1 + x)) 4 u := by
      simpa using ((hasDerivAt_id u).const_add 1).const_mul 4
    have h2 : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log hu.ne'
    have h3 : HasDerivAt (fun x ↦ 4 * x) 4 u := by
      simpa using (hasDerivAt_id u).const_mul 4
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    dsimp only [D'']
    field_simp [hu.ne']
    ring
  rcases le_total 0 r with hr0 | hr0
  · have hD''_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ D'' u := fun u hu ↦
      mul_nonneg zero_le_four (Real.log_nonneg (by linarith [hu.1]))
    have hD''_le : ∀ u ∈ Icc (0 : ℝ) (1 / 2), D'' u ≤ 8 * u := fun u hu ↦ by
      have hlog := Real.log_le_sub_one_of_pos (by linarith [hu.1] : 0 < 1 + u)
      dsimp only [D'']; linarith [hu.1]
    have hD'_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ D' u := fun u hu ↦ by
      have hm := monotoneOn_Icc_of_hasDerivAt (fun v hv ↦ hD'_deriv (by linarith [hv.1]))
        fun v hv ↦ hD''_nn v (Ioo_subset_Icc_self hv)
      simpa [D'] using hm (left_mem_Icc.mpr (by norm_num)) hu hu.1
    have hD_nn : 0 ≤ D r := by
      have hm := monotoneOn_Icc_of_hasDerivAt (fun v hv ↦ hD_deriv (by linarith [hv.1]))
        fun v hv ↦ hD'_nn v (Ioo_subset_Icc_self hv)
      simpa [D] using hm (left_mem_Icc.mpr (by norm_num)) ⟨hr0, hr.2⟩ hr0
    let G' : ℝ → ℝ := fun u ↦ 4 * u ^ 2 - D' u
    let G : ℝ → ℝ := fun u ↦ 4 / 3 * u ^ 3 - D u
    have hG'_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt G' (8 * u - D'' u) u :=
      ((((hasDerivAt_id u).pow 2).const_mul 4).congr_deriv (by simp; ring)).sub (hD'_deriv hu)
    have hG_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt G (G' u) u :=
      ((((hasDerivAt_id u).pow 3).const_mul (4 / 3)).congr_deriv (by simp; ring)).sub (hD_deriv hu)
    have hG'_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ G' u := fun u hu ↦ by
      have hm := monotoneOn_Icc_of_hasDerivAt (a := 0) (b := 1 / 2)
        (fun v hv ↦ hG'_deriv (by linarith [hv.1]))
        fun v hv ↦ by linarith [hD''_le v (Ioo_subset_Icc_self hv)]
      simpa [G', D'] using hm (left_mem_Icc.mpr (by norm_num)) hu hu.1
    have hG_nn : 0 ≤ G r := by
      have hm := monotoneOn_Icc_of_hasDerivAt (fun v hv ↦ hG_deriv (by linarith [hv.1]))
        fun v hv ↦ hG'_nn v (Ioo_subset_Icc_self hv)
      simpa [G, D] using hm (left_mem_Icc.mpr (by norm_num)) ⟨hr0, hr.2⟩ hr0
    rw [abs_of_nonneg hD_nn, abs_of_nonneg hr0]
    dsimp only [G] at hG_nn
    linarith
  · have hD''_np : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, D'' u ≤ 0 := fun u hu ↦
      mul_nonpos_of_nonneg_of_nonpos zero_le_four
        (Real.log_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
    have hD''_ge : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, 8 * u ≤ D'' u := fun u hu ↦ by
      have hu_pos : 0 < 1 + u := by linarith [hu.1]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hlog
      have hbound : (1 + u)⁻¹ - 1 ≤ -2 * u := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hu_pos]
        nlinarith [hu.1, hu.2]
      dsimp only [D'']; linarith
    have hD'_nn : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, 0 ≤ D' u := fun u hu ↦ by
      have ha := antitoneOn_Icc_of_hasDerivAt (fun v hv ↦ hD'_deriv (by linarith [hv.1]))
        fun v hv ↦ hD''_np v (Ioo_subset_Icc_self hv)
      simpa [D'] using ha hu (right_mem_Icc.mpr (by norm_num)) hu.2
    have hD_np : D r ≤ 0 := by
      have hm := monotoneOn_Icc_of_hasDerivAt (fun v hv ↦ hD_deriv (by linarith [hv.1]))
        fun v hv ↦ hD'_nn v (Ioo_subset_Icc_self hv)
      simpa [D] using hm ⟨hr.1, hr0⟩ (right_mem_Icc.mpr (by norm_num)) hr0
    let H' : ℝ → ℝ := fun u ↦ D' u - 4 * u ^ 2
    let H : ℝ → ℝ := fun u ↦ D u - 4 / 3 * u ^ 3
    have hH'_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt H' (D'' u - 8 * u) u :=
      (hD'_deriv hu).sub ((((hasDerivAt_id u).pow 2).const_mul 4).congr_deriv (by simp; ring))
    have hH_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt H (H' u) u :=
      (hD_deriv hu).sub ((((hasDerivAt_id u).pow 3).const_mul (4 / 3)).congr_deriv (by simp; ring))
    have hH'_np : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, H' u ≤ 0 := fun u hu ↦ by
      have hm := monotoneOn_Icc_of_hasDerivAt (a := -1 / 2) (b := 0)
        (fun v hv ↦ hH'_deriv (by linarith [hv.1]))
        fun v hv ↦ by linarith [hD''_ge v (Ioo_subset_Icc_self hv)]
      simpa [H', D'] using hm hu (right_mem_Icc.mpr (by norm_num)) hu.2
    have hH_nn : 0 ≤ H r := by
      have ha := antitoneOn_Icc_of_hasDerivAt (fun v hv ↦ hH_deriv (by linarith [hv.1]))
        fun v hv ↦ hH'_np v (Ioo_subset_Icc_self hv)
      simpa [H, D] using ha ⟨hr.1, hr0⟩ (right_mem_Icc.mpr (by norm_num)) hr0
    rw [abs_of_nonpos hD_np, abs_of_nonpos hr0]
    dsimp only [H] at hH_nn
    linarith

private lemma rothaus_linearization_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfm : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hf_int : Integrable f μ :=
    Integrable.of_bound hfm M (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hfL : MemLp f 2 μ :=
    MemLp.of_bound hfm M (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  set m := ∫ y, f y ∂μ
  let h : E → ℝ := fun x ↦ f x - m
  have hh_smooth : ContDiff ℝ ∞ h := hf.sub contDiff_const
  have hh_meas : AEStronglyMeasurable h μ := hfm.sub aestronglyMeasurable_const
  have hh_mean : ∫ x, h x ∂μ = 0 := by
    simp only [h, integral_sub hf_int (integrable_const m), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    exact sub_self _
  have hm_le : |m| ≤ M := by
    calc |m| ≤ ∫ y, |f y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂μ := integral_mono hf_int.abs (integrable_const M) hM
      _ = M := by simp
  have hh_bdd (x : E) : |h x| ≤ 2 * M := by
    calc |h x| = |f x - m| := rfl
      _ ≤ |f x| + |m| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM x) hm_le
      _ = 2 * M := by ring
  have hh_sq_int : Integrable (fun x ↦ h x ^ 2) μ :=
    Integrable.of_bound (hh_meas.pow 2) ((2 * M) ^ 2) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd x) 2)
  set V : ℝ := variance f μ
  have hV_nonneg : 0 ≤ V := variance_nonneg f μ
  have hV_eq : ∫ x, h x ^ 2 ∂μ = V := by
    dsimp [V, h, m]
    exact (variance_eq_integral hfL.aemeasurable).symm
  have hhd_eq (x : E) : ‖fderiv ℝ h x‖ = ‖fderiv ℝ f x‖ := by
    simp only [h, fderiv_sub_const]
  let ε₀ : ℝ := 1 / (4 * M + 1)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hstep {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ ε₀) :
      V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2 ≤
        C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    let g : E → ℝ := fun x ↦ 1 + ε * h x
    have hg_smooth : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hh_smooth)
    have hg_meas : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_const.add (hh_meas.const_mul ε)
    have hg_eps_bdd (x : E) : |ε * h x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hε0]
      calc ε * |h x| ≤ (1 / (4 * M + 1)) * (2 * M) :=
            mul_le_mul hε1 (hh_bdd x) (abs_nonneg _) hε₀.le
        _ ≤ 1 / 2 := by
            rw [one_div, inv_mul_le_iff₀ (by positivity)]
            linarith
    have hg_mem (x : E) : g x ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      have habs := abs_le.mp (hg_eps_bdd x)
      exact ⟨by linarith, by linarith⟩
    have hg_deriv (x : E) : ‖fderiv ℝ g x‖ = ε * ‖fderiv ℝ f x‖ := by
      have heq : g = fun y ↦ 1 + (ε • h) y := rfl
      have hfd_at : DifferentiableAt ℝ h x := (hh_smooth.differentiable (by simp)).differentiableAt
      rw [heq, fderiv_const_add, fderiv_const_smul hfd_at, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε0, hhd_eq]
    have hg_memLp : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ := by
      simpa only [hg_deriv] using hdf.const_mul ε
    have hg2_int : Integrable (fun x ↦ g x ^ 2) μ :=
      Integrable.of_bound (hg_meas.pow 2) ((3 / 2 : ℝ) ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (by linarith [(hg_mem x).1]) (hg_mem x).2 2)
    have hg2log_int : Integrable (fun x ↦ g x ^ 2 * Real.log (g x ^ 2)) μ := by
      refine Integrable.of_bound
        ((hg_meas.pow 2).mul
          (Real.measurable_log.comp_aemeasurable (hg_meas.pow 2).aemeasurable).aestronglyMeasurable)
        ((3 / 2 : ℝ) ^ 2 * max |Real.log ((1 / 2 : ℝ) ^ 2)| |Real.log ((3 / 2 : ℝ) ^ 2)|)
        (.of_forall fun x ↦ ?_)
      have hg2_mem : g x ^ 2 ∈ Icc ((1 / 2 : ℝ) ^ 2) ((3 / 2 : ℝ) ^ 2) :=
        ⟨pow_le_pow_left₀ (by norm_num) (hg_mem x).1 2,
          pow_le_pow_left₀ (by linarith [(hg_mem x).1]) (hg_mem x).2 2⟩
      have hlog_le : |Real.log (g x ^ 2)| ≤
          max |Real.log ((1 / 2 : ℝ) ^ 2)| |Real.log ((3 / 2 : ℝ) ^ 2)| :=
        abs_le.mpr
          ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
            (Real.log_le_log (by norm_num) hg2_mem.1)),
          (Real.log_le_log (by linarith [hg2_mem.1]) hg2_mem.2).trans
            ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hg2_mem.2 hlog_le (abs_nonneg _) (by positivity)
    have hlsi := hLSI.apply g hg_smooth hg_memLp hg2_int hg2log_int
    have hh_sub_int : Integrable h μ := hf_int.sub (integrable_const m)
    have hg2_mean : ∫ x, g x ^ 2 ∂μ = 1 + ε ^ 2 * V := by
      have hexp : (fun x ↦ g x ^ 2) = fun x ↦ (1 + (2 * ε) * h x) + ε ^ 2 * h x ^ 2 := by
        ext x; dsimp only [g]; ring
      have hi1 : Integrable (fun x ↦ 1 + (2 * ε) * h x) μ :=
        (integrable_const 1).add (hh_sub_int.const_mul (2 * ε))
      rw [hexp, integral_add hi1 (hh_sq_int.const_mul (ε ^ 2)),
        integral_add (integrable_const 1) (hh_sub_int.const_mul (2 * ε)),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, integral_const_mul, hh_mean, hV_eq]
      ring
    have hent_lb : 2 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 - ε ^ 4 * V ^ 2 ≤
        μ.entropy (fun x ↦ g x ^ 2) := by
      have htaylor (x : E) : (2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3 ≤
          g x ^ 2 * Real.log (g x ^ 2) := by
        have hmem_eps : ε * h x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
          obtain ⟨h1, h2⟩ := abs_le.mp (hg_eps_bdd x)
          exact ⟨by linarith, by linarith⟩
        have h1 := (abs_le.mp (scalar_taylor_sq_mul_log hmem_eps)).1
        have hcube : |ε * h x| ^ 3 ≤ (2 * M * ε) ^ 3 := by
          rw [abs_mul, abs_of_pos hε0]
          exact pow_le_pow_left₀ (by positivity)
            ((mul_le_mul_of_nonneg_left (hh_bdd x) hε0.le).trans_eq (by ring)) 3
        have hcube' : (32 / 3 : ℝ) * M ^ 3 * ε ^ 3 = 4 / 3 * (2 * M * ε) ^ 3 := by ring
        dsimp only [g]
        linarith
      have hlin_eq : (fun x ↦ (2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3) =
          fun x ↦ ((2 * ε) * h x + (3 * ε ^ 2) * h x ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3 := by
        ext x; ring
      have hlin1 : Integrable (fun x ↦ (2 * ε) * h x + (3 * ε ^ 2) * h x ^ 2) μ :=
        (hh_sub_int.const_mul (2 * ε)).add (hh_sq_int.const_mul (3 * ε ^ 2))
      have hlin_int : Integrable (fun x ↦
          (2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3) μ := by
        rw [hlin_eq]
        exact hlin1.sub (integrable_const _)
      have hint_lb : 3 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 ≤
          ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂μ := by
        have hmono := integral_mono hlin_int hg2log_int htaylor
        have hlhs : ∫ x, ((2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3) ∂μ =
            3 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 := by
          rw [hlin_eq, integral_sub hlin1 (integrable_const _),
            integral_add (hh_sub_int.const_mul (2 * ε)) (hh_sq_int.const_mul (3 * ε ^ 2)),
            integral_const_mul, integral_const_mul, hh_mean, hV_eq, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
          ring
        linarith
      have hmean_ub : (1 + ε ^ 2 * V) * Real.log (1 + ε ^ 2 * V) ≤
          ε ^ 2 * V + ε ^ 4 * V ^ 2 := by
        have hpos : 0 < 1 + ε ^ 2 * V := by positivity
        have hlog : Real.log (1 + ε ^ 2 * V) ≤ ε ^ 2 * V := by
          linarith [Real.log_le_sub_one_of_pos hpos]
        nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
      rw [Measure.entropy_def, hg2_mean]
      linarith
    have hrhs_eq : 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ =
        (2 * ε ^ 2) * (C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
      have heq : (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) = fun x ↦ ε ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
        ext x; rw [hg_deriv]; ring
      rw [heq, integral_const_mul]
      ring
    have hcomb : (2 * ε ^ 2) * (V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2) ≤
        (2 * ε ^ 2) * (C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
      calc (2 * ε ^ 2) * (V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2)
          = 2 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 - ε ^ 4 * V ^ 2 := by ring
        _ ≤ μ.entropy (fun x ↦ g x ^ 2) := hent_lb
        _ ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := hlsi
        _ = (2 * ε ^ 2) * (C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := hrhs_eq
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have htend : Tendsto (fun ε : ℝ ↦ V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 V) := by
    have hc : Continuous fun ε : ℝ ↦ V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2 := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2 ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    exact hstep hε.1 hε.2
  exact le_of_tendsto htend hev

/-- **Rothaus linearization**: if a probability measure `μ` on a real normed space `E` satisfies
`LogSobolevInequality μ C` (`C : ℝ`), then `μ` satisfies `PoincareInequality μ C` with the exact
same constant `C`. -/
theorem LogSobolevInequality.toPoincareInequality {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) : μ.PoincareInequality C := by
  rw [PoincareInequality_def]
  intro f hf hfL hdf
  have hfn_cont (n : ℕ) :
      Continuous (fun t : ℝ ↦ ((n : ℝ) + 1) * smoothSatHS (t / ((n : ℝ) + 1))) :=
    continuous_const.mul (contDiff_smoothSatHS.continuous.comp (continuous_id.div_const _))
  have hfn_meas (n : ℕ) : AEStronglyMeasurable (truncSatHS f n) μ :=
    (hfn_cont n).comp_aestronglyMeasurable hfL.aestronglyMeasurable
  have hfn_memLp (n : ℕ) : MemLp (truncSatHS f n) 2 μ :=
    hfL.norm.mono' (hfn_meas n) (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_truncSatHS_le_abs f n x)
  have hfn_grad_meas (n : ℕ) :
      AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (truncSatHS f n) x‖) μ := by
    have heq : (fun x ↦ ‖fderiv ℝ (truncSatHS f n) x‖) =
        fun x ↦ satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖ :=
      funext fun x ↦ norm_fderiv_truncSatHS_eq hf n x
    rw [heq]
    exact ((contDiff_satBumpHS.continuous.comp
        (continuous_id.div_const _)).comp_aestronglyMeasurable
      hfL.aestronglyMeasurable).mul hdf.aestronglyMeasurable
  have hfn_grad_memLp (n : ℕ) : MemLp (fun x ↦ ‖fderiv ℝ (truncSatHS f n) x‖) 2 μ :=
    hdf.mono' (hfn_grad_meas n) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_fderiv_truncSatHS_eq hf]
      calc satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖
          ≤ 1 * ‖fderiv ℝ f x‖ :=
            mul_le_mul_of_nonneg_right (satBumpHS_le_one _) (norm_nonneg _)
        _ = ‖fderiv ℝ f x‖ := one_mul _)
  have hstep (n : ℕ) :
      variance (truncSatHS f n) μ ≤ C * ∫ x, ‖fderiv ℝ (truncSatHS f n) x‖ ^ 2 ∂μ :=
    rothaus_linearization_of_bdd hLSI (contDiff_truncSatHS hf n) (hfn_meas n)
      (abs_truncSatHS_le_mul f n) (hfn_grad_memLp n)
  have hmean : Tendsto (fun n ↦ ∫ x, truncSatHS f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) hfn_meas
      (hfL.integrable one_le_two).norm
      (fun n ↦ .of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_truncSatHS_le_abs f n x)
      (.of_forall (tendsto_truncSatHS f))
  have hsecond : Tendsto (fun n ↦ ∫ x, truncSatHS f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (fun n ↦ (hfn_meas n).pow 2) hfL.integrable_sq
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        calc |truncSatHS f n x| ^ 2 ≤ |f x| ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_truncSatHS_le_abs f n x) 2
          _ = f x ^ 2 := sq_abs _)
      (.of_forall fun x ↦ (tendsto_truncSatHS f x).pow 2)
  have hvar : Tendsto (fun n ↦ variance (truncSatHS f n) μ) atTop (𝓝 (variance f μ)) := by
    simp_rw [variance_eq_sub (hfn_memLp _), variance_eq_sub hfL]
    exact hsecond.sub (hmean.pow 2)
  have hgrad : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (truncSatHS f n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖fderiv ℝ f x‖ ^ 2)
      (fun n ↦ (hfn_grad_meas n).pow 2) hdf.integrable_sq
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_fderiv_truncSatHS_eq hf]
        calc (satBumpHS (f x / ((n : ℝ) + 1)) * ‖fderiv ℝ f x‖) ^ 2
            ≤ (1 * ‖fderiv ℝ f x‖) ^ 2 := pow_le_pow_left₀
              (mul_nonneg (satBumpHS_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (satBumpHS_le_one _) (norm_nonneg _)) 2
          _ = ‖fderiv ℝ f x‖ ^ 2 := by ring)
      (.of_forall (tendsto_norm_fderiv_truncSatHS hf))
  exact le_of_tendsto_of_tendsto hvar (hgrad.const_mul C) (.of_forall hstep)

/-- The optimal Poincaré constant of a measure `μ` on a real normed space. -/
def _root_.PaperLib.Probability.LogSobolev.poincareConstant {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : μ.PoincareInequality C), (C : ℝ≥0∞)

/-- Definitional unfolding of `poincareConstant`. -/
theorem poincareConstant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    PaperLib.Probability.LogSobolev.poincareConstant μ = ⨅ (C : ℝ≥0) (_ : μ.PoincareInequality C),
      (C : ℝ≥0∞) := by
  rw [PaperLib.Probability.LogSobolev.poincareConstant]

/-- If `μ` satisfies `PoincareInequality μ C` (`C : ℝ≥0`), then `poincareConstant μ ≤ C`. -/
theorem _root_.PaperLib.Probability.LogSobolev.poincareConstant_le {E : Type*}
  [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {C : ℝ≥0}
    (hP : μ.PoincareInequality C) : PaperLib.Probability.LogSobolev.poincareConstant μ ≤ C :=
      iInf₂_le C hP

/-- `poincareConstant μ ≤ C` holds if and only if `μ.PoincareInequality C`. -/
theorem _root_.PaperLib.Probability.LogSobolev.poincareConstant_le_iff {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {C : ℝ≥0} :
    PaperLib.Probability.LogSobolev.poincareConstant μ ≤ C ↔ μ.PoincareInequality C := by
  refine ⟨fun h ↦ (PoincareInequality_def _ _).mpr fun f hf hfL hdf ↦ ?_,
    PaperLib.Probability.LogSobolev.poincareConstant_le⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden : 0 < ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_one
  let ε' : ℝ≥0 := ⟨ε / (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ + 1), div_nonneg hε.le hden.le⟩
  have hlt : PaperLib.Probability.LogSobolev.poincareConstant μ < ((C + ε' : ℝ≥0) : ℝ≥0∞) :=
    h.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right C (div_pos hε hden)))
  simp only [PaperLib.Probability.LogSobolev.poincareConstant, iInf_lt_iff] at hlt
  obtain ⟨D, hPD, hDlt⟩ := hlt
  have h1 := (hPD.mono (by exact_mod_cast (ENNReal.coe_lt_coe.mp hDlt).le :
    (D : ℝ) ≤ C + ε')).apply f hf hfL hdf
  have h2 : (ε' : ℝ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (div_nonneg hε.le hden.le)).trans (div_mul_cancel₀ ε hden.ne').le
  nlinarith

/-- On a Borel real Hilbert space, a probability measure satisfying `LogSobolevInequality μ C`
with finite second moment satisfies `covarianceBilin μ v v ≤ C * ‖v‖ ^ 2`. -/
theorem LogSobolevInequality.covarianceBilin_self_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hμ : MemLp (id : E → E) 2 μ) (v : E) :
    covarianceBilin μ v v ≤ C * ‖v‖ ^ 2 :=
  hLSI.toPoincareInequality.covarianceBilin_self_le hμ v

/-- On a finite-dimensional real Borel normed space, if a probability measure `μ` satisfies
`LogSobolevInequality μ C` with `0 ≤ C`, then every `K`-Lipschitz function `f : E → ℝ` has
`variance f μ ≤ C * (K : ℝ) ^ 2` (with square-integrability deduced automatically via Herbst's
exponential integrability theorem). -/
theorem LogSobolevInequality.variance_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hLSI : μ.LogSobolevInequality C)
    (hC : 0 ≤ C) {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    variance f μ ≤ C * (K : ℝ) ^ 2 :=
  hLSI.toPoincareInequality.variance_le_of_lipschitzWith hC hf
    (by simpa using hLSI.memLp_of_lipschitzWith hf (2 : ℝ≥0))

/-- On any real normed space, the optimal Poincaré constant of a probability measure is at most
its optimal logarithmic Sobolev constant: `poincareConstant μ ≤ logSobolevConstant μ`. -/
theorem poincareConstant_le_logSobolevConstant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    PaperLib.Probability.LogSobolev.poincareConstant μ ≤ logSobolevConstant μ :=
  le_logSobolevConstant fun _ hC ↦ (PaperLib.Probability.LogSobolev.poincareConstant_le
    hC.toPoincareInequality)

end RothausLinearization

/-! ### Part 2: Holley–Stroock bounded perturbation theorem -/

section HolleyStroock

/-- Shifting a potential by a constant `c` leaves Mathlib's exponentially tilted measure
`μ.tilted V` unchanged. -/
theorem tilted_add_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (V : α → ℝ) (c : ℝ) :
    μ.tilted (fun x ↦ V x + c) = μ.tilted V := by
  simp only [Measure.tilted, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- Shifting a potential by a constant `c` on the left leaves `μ.tilted V` unchanged. -/
theorem tilted_const_add {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) (V : α → ℝ) :
    μ.tilted (fun x ↦ c + V x) = μ.tilted V := by
  simpa only [add_comm c] using tilted_add_const μ V c

private lemma integrable_exp_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V : α → ℝ} {b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ≤ b) :
    Integrable (fun x ↦ Real.exp (V x)) μ := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable hVm) (Real.exp b) ?_
  filter_upwards [hV] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr hx

private lemma integrable_tilted_iff_of_mem_Icc {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {V : α → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : α → E) :
    Integrable g (μ.tilted V) ↔ Integrable g μ := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  rw [integrable_tilted_iff hexp]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · refine (hg.norm.const_mul (Real.exp (-a))).mono' ?_ ?_
    · refine ((Real.continuous_exp.comp_aestronglyMeasurable hVm.neg).smul
        hg.aestronglyMeasurable).congr ?_
      filter_upwards with x
      change Real.exp (-V x) • Real.exp (V x) • g x = g x
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    · filter_upwards [hV] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc ‖g x‖ = Real.exp (-V x) * (Real.exp (V x) * ‖g x‖) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-a) * (Real.exp (V x) * ‖g x‖) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx.1)) (by positivity)
  · refine (hg.norm.const_mul (Real.exp b)).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable hVm).smul hg.aestronglyMeasurable) ?_
    filter_upwards [hV] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (norm_nonneg _)

private lemma integrable_tilted_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V g : α → ℝ} {b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ≤ b) (hg : Integrable g μ) :
    Integrable g (μ.tilted V) := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ := integrable_exp_of_ae_le hVm hV
  rw [integrable_tilted_iff hexp]
  refine (hg.norm.const_mul (Real.exp b)).mono'
    ((Real.continuous_exp.comp_aestronglyMeasurable hVm).smul hg.aestronglyMeasurable) ?_
  filter_upwards [hV] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (norm_nonneg _)

private lemma memLp_tilted_iff_of_mem_Icc {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {V : α → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b)
    (g : α → ℝ) :
    MemLp g 2 (μ.tilted V) ↔ MemLp g 2 μ := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  have hac1 : μ.tilted V ≪ μ := tilted_absolutelyContinuous μ V
  have hac2 : μ ≪ μ.tilted V := absolutelyContinuous_tilted hexp
  constructor <;> intro hg
  · exact (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable.mono_ac hac2)).mpr
      ((integrable_tilted_iff_of_mem_Icc hVm hV _).mp hg.integrable_sq)
  · exact (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable.mono_ac hac1)).mpr
      ((integrable_tilted_iff_of_mem_Icc hVm hV _).mpr hg.integrable_sq)

/-- **Holley–Stroock entropy comparison (partition-function form)**: under a probability measure
`μ` and an upper-bounded potential `V ≤ b` `μ`-a.e., the functional entropy of any nonnegative
`g` under `μ.tilted V` satisfies `(μ.tilted V).entropy g ≤ (exp b / ∫ exp V dμ) * μ.entropy g`. -/
theorem entropy_tilted_le_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V g : α → ℝ} {b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ≤ b)
    (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    (μ.tilted V).entropy g ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) * μ.entropy g := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ := integrable_exp_of_ae_le hVm hV
  have hZ_pos : 0 < ∫ x, Real.exp (V x) ∂μ := integral_exp_pos hexp
  have hprob : IsProbabilityMeasure (μ.tilted V) := isProbabilityMeasure_tilted hexp
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hg_ae0_t : g =ᵐ[μ.tilted V] 0 := (tilted_absolutelyContinuous μ V).ae_eq hg_ae0
    rw [entropy_congr_ae (μ.tilted V) hg_ae0_t, entropy_congr_ae μ hg_ae0]
    simp [entropy_def]
  · have hdef_int : Integrable (fun x ↦ entropyDefect (∫ y, g y ∂μ) (g x)) μ :=
      integrable_entropyDefect hg hglog (∫ y, g y ∂μ)
    have hdef_nonneg : ∀ᵐ x ∂μ, 0 ≤ entropyDefect (∫ y, g y ∂μ) (g x) :=
      hg0.mono fun x hx ↦ entropyDefect_nonneg hm hx
    have hg_t : Integrable g (μ.tilted V) := integrable_tilted_of_le hVm hV hg
    have hglog_t : Integrable (fun x ↦ g x * Real.log (g x)) (μ.tilted V) :=
      integrable_tilted_of_le hVm hV hglog
    have hg0_t : 0 ≤ᵐ[μ.tilted V] g := (tilted_absolutelyContinuous μ V).ae_le hg0
    calc (μ.tilted V).entropy g
        ≤ ∫ x, entropyDefect (∫ y, g y ∂μ) (g x) ∂(μ.tilted V) :=
          entropy_le_integral_entropyDefect hg0_t hg_t hglog_t hm
      _ = ∫ x, (Real.exp (V x) / ∫ y, Real.exp (V y) ∂μ) *
            entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := by
          rw [integral_tilted]; rfl
      _ ≤ ∫ x, (Real.exp b / ∫ y, Real.exp (V y) ∂μ) *
            entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := by
          refine integral_mono_ae ?_ (hdef_int.const_mul _) ?_
          · have h1 := (integrable_tilted_iff hexp (fun x ↦ entropyDefect (∫ y, g y ∂μ) (g x))).mp
              (integrable_entropyDefect hg_t hglog_t (∫ y, g y ∂μ))
            exact (h1.div_const (∫ y, Real.exp (V y) ∂μ)).congr (.of_forall fun x ↦ by
              simp only [smul_eq_mul]; ring)
          · filter_upwards [hV, hdef_nonneg] with x hxV hxdef
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hxV) hZ_pos.le) hxdef
      _ = (Real.exp b / ∫ y, Real.exp (V y) ∂μ) *
            ∫ x, entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := integral_const_mul _ _
      _ = (Real.exp b / ∫ y, Real.exp (V y) ∂μ) * μ.entropy g := by
          rw [entropy_eq_integral_entropyDefect hg hglog]

/-- **Holley–Stroock entropy comparison**: if `a ≤ V x ≤ b` `μ`-a.e., then
`(μ.tilted V).entropy g ≤ Real.exp (b - a) * μ.entropy g`. -/
theorem entropy_tilted_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V g : α → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b)
    (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    (μ.tilted V).entropy g ≤ Real.exp (b - a) * μ.entropy g := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  have hZa : Real.exp a ≤ ∫ x, Real.exp (V x) ∂μ := by
    calc Real.exp a = ∫ _, Real.exp a ∂μ := by simp
      _ ≤ ∫ x, Real.exp (V x) ∂μ :=
        integral_mono_ae (integrable_const _) hexp (hV.mono fun _ hx ↦ Real.exp_le_exp.mpr hx.1)
  have hdiv : Real.exp b / ∫ x, Real.exp (V x) ∂μ ≤ Real.exp (b - a) := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos b).le (Real.exp_pos a) hZa
  exact (entropy_tilted_le_div hVm (hV.mono fun _ hx ↦ hx.2) hg0 hg hglog).trans
    (mul_le_mul_of_nonneg_right hdiv (entropy_nonneg μ hg0 hg hglog))

/-- **Holley–Stroock variance comparison (partition-function form)**: under `V ≤ b` `μ`-a.e.,
`variance f (μ.tilted V) ≤ (exp b / ∫ exp V dμ) * variance f μ`. -/
theorem variance_tilted_le_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V f : α → ℝ} {b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ≤ b) (hf : MemLp f 2 μ) :
    variance f (μ.tilted V) ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) * variance f μ := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ := integrable_exp_of_ae_le hVm hV
  have hZ_pos : 0 < ∫ x, Real.exp (V x) ∂μ := integral_exp_pos hexp
  have hprob : IsProbabilityMeasure (μ.tilted V) := isProbabilityMeasure_tilted hexp
  set m := ∫ y, f y ∂μ
  have hf_sub : MemLp (fun x ↦ f x - m) 2 μ := hf.sub (memLp_const m)
  have hf_sub_t : MemLp (fun x ↦ f x - m) 2 (μ.tilted V) :=
    (memLp_two_iff_integrable_sq
      (hf_sub.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous μ V))).mpr
      (integrable_tilted_of_le hVm hV hf_sub.integrable_sq)
  have hvar_sub : variance f (μ.tilted V) = variance (fun x ↦ f x - m) (μ.tilted V) :=
    (variance_sub_const (hf.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous μ V)) m).symm
  calc variance f (μ.tilted V)
      = variance (fun x ↦ f x - m) (μ.tilted V) := hvar_sub
    _ ≤ ∫ x, (f x - m) ^ 2 ∂(μ.tilted V) := by
        rw [variance_eq_sub hf_sub_t]
        exact sub_le_self _ (sq_nonneg _)
    _ = ∫ x, (Real.exp (V x) / ∫ y, Real.exp (V y) ∂μ) * (f x - m) ^ 2 ∂μ := by
        rw [integral_tilted]; rfl
    _ ≤ ∫ x, (Real.exp b / ∫ y, Real.exp (V y) ∂μ) * (f x - m) ^ 2 ∂μ := by
        refine integral_mono_ae ?_ (hf_sub.integrable_sq.const_mul _) ?_
        · have h1 := (integrable_tilted_iff hexp (fun x ↦ (f x - m) ^ 2)).mp hf_sub_t.integrable_sq
          exact (h1.div_const (∫ y, Real.exp (V y) ∂μ)).congr (.of_forall fun x ↦ by
            simp only [smul_eq_mul]; ring)
        · filter_upwards [hV] with x hxV
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hxV) hZ_pos.le) (sq_nonneg _)
    _ = (Real.exp b / ∫ y, Real.exp (V y) ∂μ) * ∫ x, (f x - m) ^ 2 ∂μ := integral_const_mul _ _
    _ = (Real.exp b / ∫ y, Real.exp (V y) ∂μ) * variance f μ := by
        rw [← variance_eq_integral hf.aemeasurable]

/-- **Holley–Stroock variance comparison**: if `a ≤ V x ≤ b` `μ`-a.e., then
`variance f (μ.tilted V) ≤ Real.exp (b - a) * variance f μ`. -/
theorem variance_tilted_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V f : α → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b) (hf : MemLp f 2 μ) :
    variance f (μ.tilted V) ≤ Real.exp (b - a) * variance f μ := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  have hZa : Real.exp a ≤ ∫ x, Real.exp (V x) ∂μ := by
    calc Real.exp a = ∫ _, Real.exp a ∂μ := by simp
      _ ≤ ∫ x, Real.exp (V x) ∂μ :=
        integral_mono_ae (integrable_const _) hexp (hV.mono fun _ hx ↦ Real.exp_le_exp.mpr hx.1)
  have hdiv : Real.exp b / ∫ x, Real.exp (V x) ∂μ ≤ Real.exp (b - a) := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos b).le (Real.exp_pos a) hZa
  exact (variance_tilted_le_div hVm (hV.mono fun _ hx ↦ hx.2) hf).trans
    (mul_le_mul_of_nonneg_right hdiv (variance_nonneg f μ))

private lemma integral_sq_norm_fderiv_le_tilted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {V : E → ℝ} {a b : ℝ} (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b)
    {f : E → ℝ} (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (μ.tilted V)) :
    ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ≤
      ((∫ y, Real.exp (V y) ∂μ) * Real.exp (-a)) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V) := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  have hZ_pos : 0 < ∫ x, Real.exp (V x) ∂μ := integral_exp_pos hexp
  have hdf_mu : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ :=
    (memLp_tilted_iff_of_mem_Icc hVm hV _).mp hdf
  have hint_t : Integrable (fun x ↦ (Real.exp (V x) / ∫ y, Real.exp (V y) ∂μ) *
      ‖fderiv ℝ f x‖ ^ 2) μ := by
    have h1 := (integrable_tilted_iff hexp (fun x ↦ ‖fderiv ℝ f x‖ ^ 2)).mp hdf.integrable_sq
    exact (h1.div_const (∫ y, Real.exp (V y) ∂μ)).congr (.of_forall fun x ↦ by
      simp only [smul_eq_mul]; ring)
  have hlow : (Real.exp a / ∫ y, Real.exp (V y) ∂μ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ≤
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V) := by
    calc (Real.exp a / ∫ y, Real.exp (V y) ∂μ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ
        = ∫ x, (Real.exp a / ∫ y, Real.exp (V y) ∂μ) * ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x, (Real.exp (V x) / ∫ y, Real.exp (V y) ∂μ) * ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
          refine integral_mono_ae (hdf_mu.integrable_sq.const_mul _) hint_t ?_
          filter_upwards [hV] with x hx
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx.1) hZ_pos.le) (sq_nonneg _)
      _ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V) := by
          rw [integral_tilted]; rfl
  have hmul := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg hZ_pos.le (Real.exp_pos (-a)).le)
  have hcancel : (∫ y, Real.exp (V y) ∂μ) * Real.exp (-a) *
      ((Real.exp a / ∫ y, Real.exp (V y) ∂μ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) =
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    rw [Real.exp_neg]
    field_simp [hZ_pos.ne', (Real.exp_pos a).ne']
  linarith

/-- **Holley–Stroock bounded perturbation theorem (LSI)**: if a probability measure `μ` satisfies
`LogSobolevInequality μ C` (`0 ≤ C`) and `V` satisfies `∀ᵐ x ∂μ, V x ∈ Set.Icc a b`, then the
Gibbs-tilted probability measure `μ.tilted V` satisfies `LogSobolevInequality` with constant
`Real.exp (b - a) * C`. -/
theorem LogSobolevInequality.tilted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {V : E → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b) :
    (μ.tilted V).LogSobolevInequality (Real.exp (b - a) * C) := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  have hZ_pos : 0 < ∫ x, Real.exp (V x) ∂μ := integral_exp_pos hexp
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hdf_mu : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ :=
    (memLp_tilted_iff_of_mem_Icc hVm hV _).mp hdf
  have hf2_mu : Integrable (fun x ↦ f x ^ 2) μ :=
    (integrable_tilted_iff_of_mem_Icc hVm hV _).mp hf2
  have hf2log_mu : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ :=
    (integrable_tilted_iff_of_mem_Icc hVm hV _).mp hf2log
  have hent := entropy_tilted_le_div hVm (hV.mono fun _ hx ↦ hx.2)
    (.of_forall fun _ ↦ sq_nonneg _) hf2_mu hf2log_mu
  have hlsi := hLSI.apply f hf hdf_mu hf2_mu hf2log_mu
  have hdir := integral_sq_norm_fderiv_le_tilted hVm hV hdf
  have hcoef : (Real.exp b / ∫ x, Real.exp (V x) ∂μ) *
      (2 * C * ((∫ x, Real.exp (V x) ∂μ) * Real.exp (-a))) =
      2 * (Real.exp (b - a) * C) := by
    rw [Real.exp_sub, Real.exp_neg]
    field_simp [hZ_pos.ne', (Real.exp_pos a).ne']
  calc (μ.tilted V).entropy (fun x ↦ f x ^ 2)
      ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) * μ.entropy (fun x ↦ f x ^ 2) := hent
    _ ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) *
          (2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hlsi (div_nonneg (Real.exp_pos b).le hZ_pos.le)
    _ ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) *
          (2 * C * (((∫ y, Real.exp (V y) ∂μ) * Real.exp (-a)) *
            ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir (by linarith))
          (div_nonneg (Real.exp_pos b).le hZ_pos.le)
    _ = 2 * (Real.exp (b - a) * C) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V) := by
        rw [← hcoef]; ring

/-- **Holley–Stroock bounded perturbation theorem (Poincaré)**: if a probability measure `μ`
satisfies `PoincareInequality μ C` (`0 ≤ C`) and `V` satisfies `∀ᵐ x ∂μ, V x ∈ Set.Icc a b`,
then `μ.tilted V` satisfies `PoincareInequality` with constant `Real.exp (b - a) * C`. -/
theorem PoincareInequality.tilted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hP : μ.PoincareInequality C) (hC : 0 ≤ C) {V : E → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b) :
    (μ.tilted V).PoincareInequality (Real.exp (b - a) * C) := by
  have hexp : Integrable (fun x ↦ Real.exp (V x)) μ :=
    integrable_exp_of_ae_le hVm (hV.mono fun _ hx ↦ hx.2)
  have hZ_pos : 0 < ∫ x, Real.exp (V x) ∂μ := integral_exp_pos hexp
  rw [PoincareInequality_def]
  intro f hf hfL hdf
  have hfL_mu : MemLp f 2 μ := (memLp_tilted_iff_of_mem_Icc hVm hV _).mp hfL
  have hdf_mu : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ :=
    (memLp_tilted_iff_of_mem_Icc hVm hV _).mp hdf
  have hvar := variance_tilted_le_div hVm (hV.mono fun _ hx ↦ hx.2) hfL_mu
  have hp := hP.apply f hf hfL_mu hdf_mu
  have hdir := integral_sq_norm_fderiv_le_tilted hVm hV hdf
  have hcoef : (Real.exp b / ∫ x, Real.exp (V x) ∂μ) *
      (C * ((∫ x, Real.exp (V x) ∂μ) * Real.exp (-a))) =
      Real.exp (b - a) * C := by
    rw [Real.exp_sub, Real.exp_neg]
    field_simp [hZ_pos.ne', (Real.exp_pos a).ne']
  calc variance f (μ.tilted V)
      ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) * variance f μ := hvar
    _ ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) * (C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hp (div_nonneg (Real.exp_pos b).le hZ_pos.le)
    _ ≤ (Real.exp b / ∫ x, Real.exp (V x) ∂μ) *
          (C * (((∫ y, Real.exp (V y) ∂μ) * Real.exp (-a)) *
            ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir hC)
          (div_nonneg (Real.exp_pos b).le hZ_pos.le)
    _ = (Real.exp (b - a) * C) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ.tilted V) := by
        rw [← hcoef]; ring

/-- Under a bounded potential `V ∈ [a, b]` `μ`-a.e., the optimal logarithmic Sobolev constant of
`μ.tilted V` is bounded by `ENNReal.ofReal (Real.exp (b - a)) * logSobolevConstant μ`. -/
theorem logSobolevConstant_tilted_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {V : E → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b) :
    logSobolevConstant (μ.tilted V) ≤
      ENNReal.ofReal (Real.exp (b - a)) * logSobolevConstant μ := by
  let r : ℝ≥0 := ⟨Real.exp (b - a), (Real.exp_pos _).le⟩
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
  have hr_eq : ENNReal.ofReal (Real.exp (b - a)) = (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hr_eq]
  by_cases htop : logSobolevConstant μ = ⊤
  · rw [htop, ENNReal.mul_top hr_ne0]
    exact le_top
  · let C : ℝ≥0 := (logSobolevConstant μ).toNNReal
    have hC_eq : (C : ℝ≥0∞) = logSobolevConstant μ := ENNReal.coe_toNNReal htop
    have hLSI_C : μ.LogSobolevInequality C := logSobolevConstant_le_iff.mp hC_eq.ge
    have htilt := (hLSI_C.tilted C.coe_nonneg hVm hV).logSobolevConstant_le (C := r * C)
    exact_mod_cast htilt.trans_eq (by rw [ENNReal.coe_mul, hC_eq])

/-- Under a bounded potential `V ∈ [a, b]` `μ`-a.e., the optimal Poincaré constant of `μ.tilted V`
is bounded by `ENNReal.ofReal (Real.exp (b - a)) * poincareConstant μ`. -/
theorem poincareConstant_tilted_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {V : E → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V μ) (hV : ∀ᵐ x ∂μ, V x ∈ Icc a b) :
    PaperLib.Probability.LogSobolev.poincareConstant (μ.tilted V) ≤
      ENNReal.ofReal (Real.exp (b - a)) * PaperLib.Probability.LogSobolev.poincareConstant μ := by
  let r : ℝ≥0 := ⟨Real.exp (b - a), (Real.exp_pos _).le⟩
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
  have hr_eq : ENNReal.ofReal (Real.exp (b - a)) = (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hr_eq]
  by_cases htop : PaperLib.Probability.LogSobolev.poincareConstant μ = ⊤
  · rw [htop, ENNReal.mul_top hr_ne0]
    exact le_top
  · let C : ℝ≥0 := (PaperLib.Probability.LogSobolev.poincareConstant μ).toNNReal
    have hC_eq : (C : ℝ≥0∞) = PaperLib.Probability.LogSobolev.poincareConstant μ :=
      ENNReal.coe_toNNReal htop
    have hP_C : μ.PoincareInequality C := PaperLib.Probability.LogSobolev.poincareConstant_le_iff.mp
      hC_eq.ge
    have htilt := PaperLib.Probability.LogSobolev.poincareConstant_le (C := r * C)
      (hP_C.tilted C.coe_nonneg hVm hV)
    exact_mod_cast htilt.trans_eq (by rw [ENNReal.coe_mul, hC_eq])

end HolleyStroock

end MeasureTheory.Measure

/-! ### Part 3: Otto–Reznikoff diagonal dominance and conditional Gibbs factorization -/

namespace Matrix

section OttoReznikoffMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gershgorin diagonal-dominance PSD margin (diagonal form)**: if `A : Matrix ι ι ℝ` is
symmetric (`A.IsHermitian`) and `∀ i, d i + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ A i i`, then
`A - Matrix.diagonal d` is positive semidefinite. -/
theorem IsHermitian.posSemidef_sub_diagonal_of_rowSum_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {d : ι → ℝ} (hd : ∀ i, d i + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ A i i) :
    (A - Matrix.diagonal d).PosSemidef := by
  let S : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ A i i) - A
  have hS : S.IsHermitian := (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).sub hA
  have hrow (i : ι) : ∑ j, |S i j| ≤ A i i - d i := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |S i j|) (Finset.mem_univ i)]
    have hdiag : S i i = 0 := by simp [S]
    have hoff : ∑ j ∈ Finset.univ.erase i, |S i j| = ∑ j ∈ Finset.univ.erase i, |A i j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [S, Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm]
    rw [hdiag, abs_zero, zero_add, hoff]
    linarith [hd i]
  have hmat : A - Matrix.diagonal d = Matrix.diagonal (fun i ↦ A i i - d i) - S := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S]
    · simp [S, Matrix.diagonal_apply_ne _ hij]
  rw [hmat]
  exact Matrix.posSemidef_diagonal_sub_of_rowSum_le hS hrow

/-- **Gershgorin spectral margin for symmetric matrices**: if `A : Matrix ι ι ℝ` is symmetric
(`A.IsHermitian`) and `∀ i, c + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ A i i`, then
`(A - c • (1 : Matrix ι ι ℝ)).PosSemidef`. -/
theorem IsHermitian.posSemidef_sub_smul_one_of_rowSum_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : ∀ i, c + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ A i i) :
    (A - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [← show Matrix.diagonal (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℝ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  exact hA.posSemidef_sub_diagonal_of_rowSum_le hc

/-- **Quadratic-form Gershgorin lower bound**: under the hypotheses of
`posSemidef_sub_smul_one_of_rowSum_le`, `c * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v` for every vector `v`. -/
theorem IsHermitian.le_dotProduct_mulVec_of_rowSum_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : ∀ i, c + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ A i i) (v : ι → ℝ) :
    c * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  have hpsd := (hA.posSemidef_sub_smul_one_of_rowSum_le hc).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

end OttoReznikoffMatrix

end Matrix

namespace MeasureTheory.Measure

section ConditionalGibbsFactorization

/-- **Single-site conditional expansion of mean-field Hamiltonians**: for a symmetric pair
interaction `W` (`∀ a b, W a b = W b a`), evaluating `∑ k, V (x k) + κ * ∑ k, ∑ l, W (x k) (x l)`
at `Function.update x i y` separates the `y`-dependent single-site potential
`V y + (2 * κ) * ∑ j ∈ Finset.univ.erase i, W y (x j) + κ * W y y` from a remainder independent
of `y`. -/
theorem meanFieldHamiltonian_update_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (V : α → ℝ) (W : α → α → ℝ) (hW : ∀ a b, W a b = W b a) (κ : ℝ)
    (x : ι → α) (i : ι) (y : α) :
    (∑ k, V (Function.update x i y k) +
        κ * ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l)) =
      (V y + (2 * κ) * ∑ j ∈ Finset.univ.erase i, W y (x j) + κ * W y y) +
        (∑ k ∈ Finset.univ.erase i, V (x k) +
          κ * ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, W (x k) (x l)) := by
  have hVsum : ∑ k, V (Function.update x i y k) = V y + ∑ k ∈ Finset.univ.erase i, V (x k) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ V (Function.update x i y k))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hWsum : ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l) =
      2 * ∑ j ∈ Finset.univ.erase i, W y (x j) + W y y +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, W (x k) (x l) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k ↦ ∑ l, W (Function.update x i y k) (Function.update x i y l)) (Finset.mem_univ i)]
    have hki : ∑ l, W (Function.update x i y i) (Function.update x i y l) =
        W y y + ∑ l ∈ Finset.univ.erase i, W y (x l) := by
      rw [Function.update_self, ← Finset.add_sum_erase Finset.univ
        (fun l ↦ W y (Function.update x i y l)) (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have hk_ne : ∑ k ∈ Finset.univ.erase i,
        ∑ l, W (Function.update x i y k) (Function.update x i y l) =
        ∑ k ∈ Finset.univ.erase i, W y (x k) +
          ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, W (x k) (x l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        ← Finset.add_sum_erase Finset.univ (fun l ↦ W (x k) (Function.update x i y l))
          (Finset.mem_univ i), Function.update_self, hW (x k) y]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hki, hk_ne]
    ring
  rw [hVsum, hWsum]
  ring

/-- **Exact shift invariance of single-site conditional Gibbs tilts**: tilting a single-site base
measure `μ` by `s * H (Function.update x i ·)` for
`H x = ∑ k, V (x k) + (1 / (2 * N)) * ∑ k, ∑ l, W (x k) (x l)` cancels the `y`-independent
remainder identically. -/
theorem tilted_meanFieldHamiltonian_update {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : ℕ} (V : α → ℝ) (W : α → α → ℝ) (hW : ∀ a b, W a b = W b a) (s : ℝ)
    (x : Fin N → α) (i : Fin N) :
    μ.tilted (fun y ↦ s * (∑ k, V (Function.update x i y k) +
        (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l))) =
      μ.tilted (fun y ↦ s * (V y + (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
        (1 / (2 * (N : ℝ))) * W y y)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have h2κ : 2 * (1 / (2 * (N : ℝ))) = 1 / (N : ℝ) := by field_simp [hN]
  have heq : (fun y ↦ s * (∑ k, V (Function.update x i y k) +
        (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l))) =
      fun y ↦ s * (V y + (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
        (1 / (2 * (N : ℝ))) * W y y) +
        s * (∑ k ∈ Finset.univ.erase i, V (x k) +
          (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.univ.erase i,
            ∑ l ∈ Finset.univ.erase i, W (x k) (x l)) := by
    ext y
    rw [meanFieldHamiltonian_update_eq V W hW (1 / (2 * (N : ℝ))) x i y, h2κ, mul_add]
  rw [heq, tilted_add_const]

private lemma abs_condMeanFieldPair_le {α : Type*} {N : ℕ} (W : α → α → ℝ) {M_W : ℝ}
    (hMW : 0 ≤ M_W) (hW : ∀ y z, |W y z| ≤ M_W) (x : Fin N → α) (i : Fin N) (y : α) :
    |(1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
        (1 / (2 * (N : ℝ))) * W y y| ≤ M_W := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have h2N : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos i)), Nat.cast_one]
  calc |(1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
          (1 / (2 * (N : ℝ))) * W y y|
      ≤ |(1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j)| +
          |(1 / (2 * (N : ℝ))) * W y y| := abs_add_le _ _
    _ = (1 / (N : ℝ)) * |∑ j ∈ Finset.univ.erase i, W y (x j)| +
          (1 / (2 * (N : ℝ))) * |W y y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1N, abs_of_nonneg h2N]
    _ ≤ (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, |W y (x j)|) +
          (1 / (2 * (N : ℝ))) * M_W := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h1N)
          (mul_le_mul_of_nonneg_left (hW y y) h2N)
    _ ≤ (1 / (N : ℝ)) * ((N : ℝ) - 1) * M_W + (1 / (2 * (N : ℝ))) * M_W := by
        have hsum : ∑ _j ∈ Finset.univ.erase i, |W y (x _j)| ≤ ((N : ℝ) - 1) * M_W := by
          calc ∑ j ∈ Finset.univ.erase i, |W y (x j)|
              ≤ ∑ _j ∈ Finset.univ.erase i, M_W := Finset.sum_le_sum fun j _ ↦ hW y (x j)
            _ = ((N : ℝ) - 1) * M_W := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
        linarith [mul_le_mul_of_nonneg_left hsum h1N]
    _ = ((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) * M_W := by
        field_simp [hN_pos.ne']; ring
    _ ≤ 1 * M_W := by
        refine mul_le_mul_of_nonneg_right ?_ hMW
        rw [div_le_one (by positivity)]
        linarith
    _ = M_W := one_mul _

/-- **Uniform-in-`N` single-site conditional LSI bound (high-temperature mean-field Gibbs)**:
if `μ` satisfies `LogSobolevInequality C₀` (`0 ≤ C₀`) and `|V| ≤ M_V`, `|W| ≤ M_W` with `W`
symmetric, then for every `β ≥ 0` and every configuration `x : Fin N → E`, the single-site
conditional Gibbs measure at site `i` satisfies `LogSobolevInequality` with constant
`Real.exp (2 * β * (M_V + M_W)) * C₀`, uniformly in `N` and `x`. -/
theorem LogSobolevInequality.tilted_meanField_update {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C₀ : ℝ}
    (hLSI : μ.LogSobolevInequality C₀) (hC₀ : 0 ≤ C₀)
    {V : E → ℝ} {W : E → E → ℝ} {M_V M_W β : ℝ} (hMW : 0 ≤ M_W) (hβ : 0 ≤ β)
    (hVm : AEStronglyMeasurable V μ) (hWm : ∀ z, AEStronglyMeasurable (fun y ↦ W y z) μ)
    (hWdiag : AEStronglyMeasurable (fun y ↦ W y y) μ)
    (hWsym : ∀ a b, W a b = W b a) (hV : ∀ y, |V y| ≤ M_V) (hW : ∀ y z, |W y z| ≤ M_W)
    {N : ℕ} (x : Fin N → E) (i : Fin N) :
    Measure.LogSobolevInequality (μ.tilted (fun y ↦ -β * (∑ k, V (Function.update x i y k) +
        (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l))))
      (Real.exp (2 * β * (M_V + M_W)) * C₀) := by
  rw [tilted_meanFieldHamiltonian_update μ V W hWsym (-β) x i]
  let U : E → ℝ := fun y ↦ -β * (V y + (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
    (1 / (2 * (N : ℝ))) * W y y)
  have hUm : AEStronglyMeasurable U μ := by
    have hsum : AEStronglyMeasurable (fun y ↦ ∑ j ∈ Finset.univ.erase i, W y (x j)) μ := by
      convert Finset.aestronglyMeasurable_sum (Finset.univ.erase i) fun j _ ↦ hWm (x j) using 1
      ext y; simp
    exact ((hVm.add (hsum.const_mul (1 / (N : ℝ)))).add
      (hWdiag.const_mul (1 / (2 * (N : ℝ))))).const_mul (-β)
  have hU_bdd : ∀ᵐ y ∂μ, U y ∈ Icc (-(β * (M_V + M_W))) (β * (M_V + M_W)) :=
    .of_forall fun y ↦ abs_le.mp <| by
      dsimp only [U]
      rw [abs_mul, abs_neg, abs_of_nonneg hβ]
      refine mul_le_mul_of_nonneg_left ?_ hβ
      calc |V y + (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
              (1 / (2 * (N : ℝ))) * W y y|
          ≤ |V y| + |(1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
              (1 / (2 * (N : ℝ))) * W y y| := by
              rw [add_assoc]; exact abs_add_le _ _
        _ ≤ M_V + M_W := add_le_add (hV y) (abs_condMeanFieldPair_le W hMW hW x i y)
  have hLSI_t := hLSI.tilted hC₀ hUm hU_bdd
  have hexp_eq : β * (M_V + M_W) - -(β * (M_V + M_W)) = 2 * β * (M_V + M_W) := by ring
  rwa [hexp_eq] at hLSI_t

/-- **Uniform-in-`N` single-site conditional LSI bound (weak-interaction regime)**: if the tilted
single-site reference measure `μ_V = μ.tilted (fun y ↦ -V y)` satisfies `LogSobolevInequality C₀`
(`0 ≤ C₀`), `exp (-V)` is `μ`-integrable, and `|W| ≤ M_W` with `W` symmetric, then for every
`ε ≥ 0` and every `x : Fin N → E`, the single-site conditional Gibbs measure of
`∑ k, V (x k) + (ε / (2 * N)) * ∑ k, ∑ l, W (x k) (x l)` satisfies `LogSobolevInequality` with
constant `Real.exp (2 * ε * M_W) * C₀`, uniformly in `N` and `x`. -/
theorem LogSobolevInequality.tilted_meanField_update_weak {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C₀ : ℝ}
    {V : E → ℝ} (hexpV : Integrable (fun y ↦ Real.exp (-V y)) μ)
    (hLSI : (μ.tilted (fun y ↦ -V y)).LogSobolevInequality C₀) (hC₀ : 0 ≤ C₀)
    {W : E → E → ℝ} {M_W ε : ℝ} (hMW : 0 ≤ M_W) (hε : 0 ≤ ε)
    (hWm : ∀ z, AEStronglyMeasurable (fun y ↦ W y z) μ)
    (hWdiag : AEStronglyMeasurable (fun y ↦ W y y) μ)
    (hWsym : ∀ a b, W a b = W b a) (hW : ∀ y z, |W y z| ≤ M_W)
    {N : ℕ} (x : Fin N → E) (i : Fin N) :
    Measure.LogSobolevInequality (μ.tilted (fun y ↦ -(∑ k, V (Function.update x i y k) +
        (ε / (2 * (N : ℝ))) * ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l))))
      (Real.exp (2 * ε * M_W) * C₀) := by
  let Wε : E → E → ℝ := fun a b ↦ ε * W a b
  have hWεsym : ∀ a b, Wε a b = Wε b a := fun a b ↦ by simp only [Wε, hWsym a b]
  have hham : (fun y ↦ -(∑ k, V (Function.update x i y k) +
      (ε / (2 * (N : ℝ))) *
        ∑ k, ∑ l, W (Function.update x i y k) (Function.update x i y l))) =
      fun y ↦ (-1 : ℝ) * (∑ k, V (Function.update x i y k) +
        (1 / (2 * (N : ℝ))) *
          ∑ k, ∑ l, Wε (Function.update x i y k) (Function.update x i y l)) := by
    ext y
    simp only [Wε, ← Finset.mul_sum]
    ring
  rw [hham, tilted_meanFieldHamiltonian_update μ V Wε hWεsym (-1) x i]
  let μV := μ.tilted (fun y ↦ -V y)
  have hprobV : IsProbabilityMeasure μV := isProbabilityMeasure_tilted hexpV
  let U : E → ℝ := fun y ↦ -ε * ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W y (x j) +
    (1 / (2 * (N : ℝ))) * W y y)
  have hsum_eq : (fun y ↦ (-1 : ℝ) * (V y + (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Wε y (x j) +
      (1 / (2 * (N : ℝ))) * Wε y y)) = (fun y ↦ -V y) + U := by
    ext y
    simp only [Pi.add_apply, U, Wε, ← Finset.mul_sum]
    ring
  rw [hsum_eq, ← tilted_tilted hexpV U]
  have hac : μV ≪ μ := tilted_absolutelyContinuous μ _
  have hUm : AEStronglyMeasurable U μV := by
    have hsum : AEStronglyMeasurable (fun y ↦ ∑ j ∈ Finset.univ.erase i, W y (x j)) μ := by
      convert Finset.aestronglyMeasurable_sum (Finset.univ.erase i) fun j _ ↦ hWm (x j) using 1
      ext y; simp
    have hUm0 : AEStronglyMeasurable U μ :=
      ((hsum.const_mul (1 / (N : ℝ))).add (hWdiag.const_mul (1 / (2 * (N : ℝ))))).const_mul (-ε)
    exact hUm0.mono_ac hac
  have hU_bdd : ∀ᵐ y ∂μV, U y ∈ Icc (-(ε * M_W)) (ε * M_W) :=
    .of_forall fun y ↦ abs_le.mp <| by
      dsimp only [U]
      rw [abs_mul, abs_neg, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (abs_condMeanFieldPair_le W hMW hW x i y) hε
  have hLSI_t := hLSI.tilted hC₀ hUm hU_bdd
  have hexp_eq : ε * M_W - -(ε * M_W) = 2 * ε * M_W := by ring
  rwa [hexp_eq] at hLSI_t

end ConditionalGibbsFactorization

section UniformDiagonalDominance

/-- **Abstract exponential-vs-linear positivity threshold**: for any `lam₀ > 0`, `A ≥ 0`, and
`B ≥ 0`, there exists `t₀ > 0` such that `Real.exp (-t * A) * lam₀ - t * B > 0` (in fact
`≥ lam₀ / 2`) for all `t ∈ Set.Ioo 0 t₀`. -/
theorem exists_pos_of_exp_neg_mul_sub_mul_pos {lam₀ A B : ℝ}
    (hlam₀ : 0 < lam₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, 0 < Real.exp (-t * A) * lam₀ - t * B := by
  let t₀ : ℝ := lam₀ / (2 * (A * lam₀ + B) + 1)
  have hden : 0 < 2 * (A * lam₀ + B) + 1 := by positivity
  refine ⟨t₀, div_pos hlam₀ hden, fun t ht ↦ ?_⟩
  have hexp : 1 - t * A ≤ Real.exp (-t * A) := by
    linarith [Real.add_one_le_exp (-t * A)]
  have hlin : t * (A * lam₀ + B) < lam₀ / 2 := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ A * lam₀ + B) with h0 | hpos
    · rw [← h0, mul_zero]; exact div_pos hlam₀ zero_lt_two
    · calc t * (A * lam₀ + B) < t₀ * (A * lam₀ + B) := mul_lt_mul_of_pos_right ht.2 hpos
        _ ≤ lam₀ / 2 := by
            dsimp only [t₀]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hden zero_lt_two]
            nlinarith [hlam₀]
  have hbound : lam₀ - t * (A * lam₀ + B) ≤ Real.exp (-t * A) * lam₀ - t * B := by
    nlinarith [mul_le_mul_of_nonneg_right hexp hlam₀.le]
  linarith

/-- **Uniform-in-`N` Otto–Reznikoff diagonal-dominance margin (high-temperature regime)**: for any
single-site rate `lam₀ > 0` and bounds `M_V ≥ 0`, `M_W ≥ 0`, `K_W ≥ 0`, there exists `β₀ > 0`
such that for every `β ∈ Set.Ioo 0 β₀`, there is a dimension-independent spectral margin `c > 0`
with `c ≤ Real.exp (-2 * β * (M_V + M_W)) * lam₀ - β * ((N - 1 : ℝ) / N) * K_W` for all
`N ≥ 1`. -/
theorem uniform_diagonalDominance_highTemp {lam₀ M_V M_W K_W : ℝ}
    (hlam₀ : 0 < lam₀) (hMV : 0 ≤ M_V) (hMW : 0 ≤ M_W) (hKW : 0 ≤ K_W) :
    ∃ β₀ > 0, ∀ β ∈ Ioo 0 β₀, ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
      c ≤ Real.exp (-2 * β * (M_V + M_W)) * lam₀ - β * (((N : ℝ) - 1) / N) * K_W := by
  obtain ⟨β₀, hβ₀, hpos⟩ := exists_pos_of_exp_neg_mul_sub_mul_pos hlam₀
    (by positivity : 0 ≤ 2 * (M_V + M_W)) hKW
  refine ⟨β₀, hβ₀, fun β hβ ↦ ⟨Real.exp (-2 * β * (M_V + M_W)) * lam₀ - β * K_W, ?_, ?_⟩⟩
  · simpa only [neg_mul, show β * (2 * (M_V + M_W)) = 2 * β * (M_V + M_W) by ring] using
      hpos β hβ
  · intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    have hfrac : ((N : ℝ) - 1) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      linarith
    have hterm : β * (((N : ℝ) - 1) / N) * K_W ≤ β * K_W := by
      calc β * (((N : ℝ) - 1) / N) * K_W = (β * K_W) * (((N : ℝ) - 1) / N) := by ring
        _ ≤ (β * K_W) * 1 := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hβ.1.le hKW)
        _ = β * K_W := mul_one _
    linarith

/-- **Uniform-in-`N` Otto–Reznikoff diagonal-dominance margin (weak-interaction regime)**: for any
single-site rate `lam₀ > 0` and bounds `M_W ≥ 0`, `K_W ≥ 0`, there exists `ε₀ > 0` such that for
every `ε ∈ Set.Ioo 0 ε₀`, there is a dimension-independent spectral margin `c > 0` with
`c ≤ Real.exp (-2 * ε * M_W) * lam₀ - ε * ((N - 1 : ℝ) / N) * K_W` for all `N ≥ 1`. -/
theorem uniform_diagonalDominance_weakInteraction {lam₀ M_W K_W : ℝ}
    (hlam₀ : 0 < lam₀) (hMW : 0 ≤ M_W) (hKW : 0 ≤ K_W) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
      c ≤ Real.exp (-2 * ε * M_W) * lam₀ - ε * (((N : ℝ) - 1) / N) * K_W := by
  simpa only [zero_add] using uniform_diagonalDominance_highTemp hlam₀ le_rfl hMW hKW

end UniformDiagonalDominance

end MeasureTheory.Measure

/-! ### Part 4: Domain-authentic `[Nontrivial]` witnesses -/

namespace ProbabilityTheory

/-- **Positive Holley–Stroock witness on `ℝ`**: tilting the standard Gaussian measure
`gaussianReal 0 1` by the bounded smooth potential `Real.cos` yields a probability measure
satisfying `LogSobolevInequality` with constant `Real.exp 2`. -/
theorem logSobolevInequality_tilted_cos_gaussianReal :
    ((gaussianReal 0 1).tilted Real.cos).LogSobolevInequality (Real.exp 2) := by
  have h := logSobolevInequality_gaussianReal_zero_one.tilted zero_le_one
    Real.continuous_cos.aestronglyMeasurable
    (.of_forall fun x ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩)
  simpa only [sub_neg_eq_add, one_add_one_eq_two, mul_one] using h

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- **Negative Rothaus witness on `ℝ`**: for `0 < p < 1`, the two-point Bernoulli probability
measure `Ber((1 : ℝ), 0, p)` satisfies no logarithmic Sobolev inequality for any constant `C : ℝ`.
-/
theorem not_logSobolevInequality_bernoulliMeasure {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (C : ℝ) : ¬ (Ber((1 : ℝ), 0, p)).LogSobolevInequality C := fun hLSI ↦
  TauCeti.Probability.not_poincareInequality_bernoulliMeasure hp₀ hp₁ C hLSI.toPoincareInequality

/-- **Explicit `[Nontrivial]` witnesses on `ℝ`**: `(gaussianReal 0 1).tilted Real.cos` is a
probability measure satisfying `LogSobolevInequality` with constant `Real.exp 2`, while the fair
Bernoulli measure `Ber((1 : ℝ), 0, 2⁻¹)` is a probability measure satisfying no
`LogSobolevInequality` for any constant `C : ℝ`. -/
theorem exists_nontrivial_tilted_logSobolevInequality_and_not :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.LogSobolevInequality (Real.exp 2)) ∧
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ C : ℝ, ¬ ν.LogSobolevInequality C) := by
  have hexp : Integrable (fun x : ℝ ↦ Real.exp (Real.cos x)) (gaussianReal 0 1) :=
    Integrable.of_bound (Real.continuous_exp.comp Real.continuous_cos).aestronglyMeasurable
      (Real.exp 1) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (Real.cos_le_one x))
  let pHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨(gaussianReal 0 1).tilted Real.cos, isProbabilityMeasure_tilted hexp,
      logSobolevInequality_tilted_cos_gaussianReal⟩,
    ⟨Ber((1 : ℝ), 0, pHalf), inferInstance,
      not_logSobolevInequality_bernoulliMeasure (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)⟩⟩

end MeasureTheory.Measure

