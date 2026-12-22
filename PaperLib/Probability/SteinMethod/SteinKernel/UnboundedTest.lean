module

public import PaperLib.Probability.SteinMethod.SteinKernel.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stein Kernel Integration by Parts for Unbounded Test Functions and Total Variation Duality

Extension of the univariate Stein kernel integration-by-parts identity to differentiable test
functions of linear growth, dual test-function characterizations of total variation distance, and
Gaussian / Dirac witnesses:

1. **Stein kernel IBP for unbounded test functions with bounded derivative**:
   * `ProbabilityTheory.integrable_mul_sub_mean_mul_of_bdd_deriv`: integrability of
     `x ↦ φ x * (x - μ) * p x` whenever `p` has finite second moment and `φ` is differentiable
     with bounded derivative.
   * `ProbabilityTheory.integral_deriv_mul_steinKernel_mul_eq_of_bdd_deriv`: Stein kernel IBP
     `∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - μ) * p x` without assuming `φ` is
     bounded or `C¹`.
   * `ProbabilityTheory.steinTailIntegral_id_eq_zero_of_ordConnected` and
     `ProbabilityTheory.integral_deriv_mul_steinKernel_mul_eq_of_ordConnected_of_bdd_deriv`:
     automatic vanishing of `steinTailIntegral p id` on `{p = 0}` when `{0 < p}` is
     order-connected, yielding Stein kernel IBP without an a.e. tail-vanishing assumption.
2. **Dual test-function characterization of total variation (`tvDist`)**:
   * `MeasureTheory.abs_integral_sub_integral_le_tvDist`: dual bound
     `|∫ h ∂μ - ∫ h ∂ν| ≤ tvDist μ ν` for measurable test functions bounded by `1`.
   * `MeasureTheory.tvDist_eq_sSup_measurable`: exact representation of `tvDist μ ν` as the
     supremum of `|∫ h ∂μ - ∫ h ∂ν|` over measurable `h` with `|h| ≤ 1`.
   * `MeasureTheory.tvDist_le_of_forall_continuous` and `MeasureTheory.tvDist_eq_sSup_continuous`:
     approximation by bounded continuous functions on normal spaces with weakly regular `μ + ν`,
     showing `tvDist μ ν` equals the supremum over continuous `h` with `|h| ≤ 1`.
   * `MeasureTheory.tendstoInDistribution_of_tendsto_tvDist`: convergence in total variation
     implies convergence in distribution.
3. **Non-vacuity and sharpness witnesses**:
   * `ProbabilityTheory.steinKernel_gaussianPDFReal_unbounded_linear_witness`: Stein kernel IBP for
     the unbounded linear test function `φ = id` against `gaussianPDFReal 0 1`.
   * `MeasureTheory.tvDist_dirac_gaussianReal_continuous_witness`: explicit continuous tent-function
     sequence witnessing `tvDist (Measure.dirac 0) (gaussianReal 0 1) = 2`, together with strict
     sub-optimality `< 2` for every individual continuous test function.

## Main declarations

* `ProbabilityTheory.integrable_mul_sub_mean_mul_of_bdd_deriv`,
  `ProbabilityTheory.integral_deriv_mul_steinKernel_mul_eq_of_bdd_deriv`,
  `ProbabilityTheory.steinTailIntegral_id_eq_zero_of_ordConnected`,
  `ProbabilityTheory.integral_deriv_mul_steinKernel_mul_eq_of_ordConnected_of_bdd_deriv`
* `MeasureTheory.abs_integral_sub_integral_le_tvDist`,
  `MeasureTheory.tvDist_eq_sSup_measurable`,
  `MeasureTheory.tvDist_le_of_forall_continuous`,
  `MeasureTheory.tvDist_eq_sSup_continuous`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_tvDist`
* `ProbabilityTheory.steinKernel_gaussianPDFReal_unbounded_linear_witness`,
  `MeasureTheory.tvDist_dirac_gaussianReal_continuous_witness`

## References

* N. T. Dung, H. T. P. Thao, *Total variation bounds in the Lindeberg central limit theorem*,
  arXiv:2511.02391 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Interval NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stein Kernel IBP for Unbounded Test Functions with Bounded Derivative -/

section UnboundedSteinIBP

private lemma integrable_abs_mul_of_integrable_sq_mul {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume) :
    Integrable (fun y ↦ |y| * p y) volume := by
  refine (hp.add h_sq).mono' (continuous_abs.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp_nn y)), Pi.add_apply]
  have h1 : |y| ≤ 1 + y ^ 2 := by
    rcases le_or_gt |y| 1 with hy | hy <;> nlinarith [sq_abs y, abs_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_right h1 (hp_nn y)]

private lemma integrable_centered_mul_id {p : ℝ → ℝ} (hp : Integrable p volume)
    (hxp : Integrable (fun y ↦ y * p y) volume) :
    Integrable (fun y ↦ (y - ∫ u, u * p u) * p y) volume := by
  rw [show (fun y ↦ (y - ∫ u, u * p u) * p y) =
      fun y ↦ y * p y - (∫ u, u * p u) * p y by ext y; ring]
  exact hxp.sub (hp.const_mul _)

private lemma integral_centered_mul_id_eq_zero {p : ℝ → ℝ} (hp : Integrable p volume)
    (hp1 : ∫ u, p u = 1) (hxp : Integrable (fun y ↦ y * p y) volume) :
    ∫ y, (y - ∫ u, u * p u) * p y = 0 := by
  rw [show (fun y ↦ (y - ∫ u, u * p u) * p y) =
      fun y ↦ y * p y - (∫ u, u * p u) * p y by ext y; ring,
    integral_sub hxp (hp.const_mul _), integral_const_mul, hp1, mul_one, sub_self]

/-- If `p ≥ 0` is integrable with finite second moment and `φ` is everywhere differentiable with
bounded derivative, then `x ↦ φ x * (x - ∫ u, u * p u) * p x` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_mul_sub_mean_mul_of_bdd_deriv {p φ : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hφ : Differentiable ℝ φ) {B : ℝ} (hB : ∀ x, |deriv φ x| ≤ B) :
    Integrable (fun x ↦ φ x * (x - ∫ u, u * p u) * p x) volume := by
  set μ : ℝ := ∫ u, u * p u
  have hB0 : 0 ≤ B := (abs_nonneg (deriv φ 0)).trans (hB 0)
  have h_yp : Integrable (fun y ↦ |y| * p y) volume :=
    integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have h_mvt (x : ℝ) : |φ x - φ 0| ≤ B * |x| := by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hφ z) (fun z _ ↦ hB z) (mem_univ 0) (mem_univ x)
  have hφ_bd (x : ℝ) : |φ x| ≤ |φ 0| + B * |x| := by
    calc |φ x| = |(φ x - φ 0) + φ 0| := by ring_nf
      _ ≤ |φ x - φ 0| + |φ 0| := abs_add_le _ _
      _ ≤ B * |x| + |φ 0| := add_le_add_left (h_mvt x) _
      _ = |φ 0| + B * |x| := add_comm _ _
  have hdom : Integrable (fun x ↦ (|φ 0| * |μ|) * p x +
      (|φ 0| + B * |μ|) * (|x| * p x) + B * (x ^ 2 * p x)) volume :=
    ((hp.const_mul (|φ 0| * |μ|)).add (h_yp.const_mul (|φ 0| + B * |μ|))).add (h_sq.const_mul B)
  refine hdom.mono'
    ((hφ.continuous.mul (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hp.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn x)]
  have hsub : |x - μ| ≤ |x| + |μ| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-μ)
  calc |φ x| * |x - μ| * p x
      ≤ (|φ 0| + B * |x|) * (|x| + |μ|) * p x := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (hφ_bd x) hsub (abs_nonneg _) (by positivity)) (hp_nn x)
    _ = (|φ 0| * |μ|) * p x + (|φ 0| + B * |μ|) * (|x| * p x) + B * (|x| ^ 2 * p x) := by ring
    _ = (|φ 0| * |μ|) * p x + (|φ 0| + B * |μ|) * (|x| * p x) + B * (x ^ 2 * p x) := by
        rw [sq_abs]

private lemma intervalIntegral_deriv_mul_steinTailIntegral_id_eq_of_bdd_deriv {p φ : ℝ → ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) {a b : ℝ} (hab : a ≤ b)
    (hφ : Differentiable ℝ φ) {B : ℝ} (hB : ∀ x, |deriv φ x| ≤ B) :
    ∫ x in a..b, deriv φ x * steinTailIntegral p id x =
      ∫ y, (y - ∫ u, u * p u) * p y * φ (min (max y a) b) := by
  let f : ℝ → ℝ := fun y ↦ (y - ∫ u, u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul_id hp hxp
  have hB0 : 0 ≤ B := (abs_nonneg (deriv φ 0)).trans (hB 0)
  let g : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then deriv φ q.1 * f q.2 else 0
  have hg_aem : AEStronglyMeasurable g ((volume.restrict (Ioc a b)).prod volume) := by
    have hprod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ deriv φ q.1 * f q.2)
        ((volume.restrict (Ioc a b)).prod volume) :=
      ((aestronglyMeasurable_deriv φ _).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact (hprod.indicator (measurableSet_lt measurable_fst measurable_snd)).congr
      (ae_of_all _ fun q ↦ by simp [g, Set.indicator_apply])
  have hg_int : Integrable g ((volume.restrict (Ioc a b)).prod volume) := by
    refine (integrable_prod_iff hg_aem).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      have hg_x : AEStronglyMeasurable (fun y ↦ g (x, y)) volume :=
        ((hf.aestronglyMeasurable.const_mul (deriv φ x)).indicator
          (measurableSet_Ioi (a := x))).congr (ae_of_all _ fun y ↦ by
            change (Ioi x).indicator (fun z ↦ deriv φ x * f z) y = g (x, y)
            simp [g, Set.indicator_apply])
      refine (hf.const_mul (deriv φ x)).mono hg_x (ae_of_all _ fun y ↦ ?_)
      simp only [g]; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · have hdom : Integrable (fun _ : ℝ ↦ B * ∫ y, ‖f y‖) (volume.restrict (Ioc a b)) :=
        integrableOn_const (by simp)
      refine hdom.mono' hg_aem.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hf.norm.const_mul B) (ae_of_all _ fun y ↦ ?_)
      simp only [g]; split_ifs
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
      · rw [norm_zero]; exact mul_nonneg hB0 (norm_nonneg _)
  have hfub := (integral_prod_symm g hg_int).symm.trans (integral_prod g hg_int)
  have hlhs :
      ∫ x in a..b, deriv φ x * steinTailIntegral p id x = ∫ x in Ioc a b, ∫ y, g (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp only [steinTailIntegral_def, id_eq, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext y; simp [g, Set.indicator_apply, f]
  have hrhs_inner (y : ℝ) : ∫ x in Ioc a b, g (x, y) = f y * (φ (min (max y a) b) - φ a) := by
    rw [show (fun x ↦ g (x, y)) = fun x ↦ f y * (Iio y).indicator (deriv φ) x by
      ext x; simp only [g, Set.indicator_apply, mem_Iio]; split_ifs <;> ring, integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Ioc, Set.indicator_indicator,
      integral_indicator (measurableSet_Ioc.inter measurableSet_Iio)]
    have hae : (Ioc a b ∩ Iio y : Set ℝ) =ᵐ[volume] Ioc a (min b y) := by
      have heq : (Ioc a b ∩ Iic y : Set ℝ) = Ioc a (min b y) := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; tauto
      rw [← heq]; exact (Filter.EventuallyEqSet.rfl).inter (Iio_ae_eq_Iic (a := y))
    rw [setIntegral_congr_set hae]
    rcases le_or_gt y a with hya | hay
    · rw [Ioc_eq_empty (not_lt.mpr (min_le_of_right_le hya)), setIntegral_empty,
        max_eq_right hya, min_eq_left hab, sub_self]
    · have hint_φ : IntervalIntegrable (deriv φ) volume a (min b y) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_min hab hay.le)).mpr
          ((integrableOn_const (by simp)).mono' (aestronglyMeasurable_deriv φ _)
            (ae_of_all _ fun x ↦ hB x))
      rw [← intervalIntegral.integral_of_le (le_min hab hay.le),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hφ x).hasDerivAt) hint_φ,
        max_eq_left hay.le, min_comm b y]
  rw [hlhs, ← hfub]
  have hint_bnd : Integrable (fun y ↦ f y * φ (min (max y a) b)) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hclamp : Continuous (fun y : ℝ ↦ min (max y a) b) :=
      (continuous_id.max continuous_const).min continuous_const
    have hmem : ∀ y, min (max y a) b ∈ Icc a b :=
      fun y ↦ ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
    exact (hf.bdd_mul (hφ.continuous.comp hclamp).aestronglyMeasurable
      (ae_of_all _ fun y ↦ hM _ (hmem y))).congr (ae_of_all _ fun y ↦ mul_comm _ _)
  have hint_a : Integrable (fun y ↦ f y * φ a) volume :=
    (hf.const_mul (φ a)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [show (∫ y, ∫ x in Ioc a b, g (x, y)) = ∫ y, (f y * φ (min (max y a) b) - f y * φ a) from
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hrhs_inner y]; ring),
    integral_sub hint_bnd hint_a,
    show (fun y ↦ f y * φ a) = fun y ↦ φ a * f y from funext fun y ↦ mul_comm _ _,
    integral_const_mul, integral_centered_mul_id_eq_zero hp hp1 hxp, mul_zero, sub_zero]

/-- **Stein kernel integration by parts for unbounded test functions**: if `p ≥ 0` has `∫ p = 1`,
finite second moment, and `steinTailIntegral p id x = 0` for a.e. `x` with `p x = 0`, then for
every everywhere-differentiable `φ : ℝ → ℝ` with bounded derivative,
`∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - ∫ u, u * p u) * p x`. -/
theorem integral_deriv_mul_steinKernel_mul_eq_of_bdd_deriv {p φ : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hp_ae : ∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0)
    (hφ : Differentiable ℝ φ) {B : ℝ} (hB : ∀ x, |deriv φ x| ≤ B) :
    ∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - ∫ u, u * p u) * p x := by
  have hB0 : 0 ≤ B := (abs_nonneg (deriv φ 0)).trans (hB 0)
  have h_yp : Integrable (fun y ↦ |y| * p y) volume :=
    integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have hxp : Integrable (fun y ↦ y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  have h_yyp : Integrable (fun y ↦ |y| * |id y| * p y) volume :=
    h_sq.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [id_eq, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg y)])
  have hint_T : Integrable (steinTailIntegral p id) volume :=
    integrable_steinTailIntegral hp_nn hp hp1 hxp h_yp h_yyp
  have hint : Integrable (fun x ↦ deriv φ x * steinTailIntegral p id x) volume :=
    hint_T.bdd_mul (aestronglyMeasurable_deriv φ volume) (ae_of_all _ hB)
  have hae : (fun x ↦ deriv φ x * steinKernel p x * p x) =ᵐ[volume]
      fun x ↦ deriv φ x * steinTailIntegral p id x :=
    (ae_steinKernel_mul_eq_steinTailIntegral hp_ae).mono fun x hx ↦ by
      dsimp only; rw [mul_assoc, hx]
  rw [integral_congr_ae hae]
  set μ : ℝ := ∫ u, u * p u
  have h_lhs : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, deriv φ x * steinTailIntegral p id x) atTop
      (𝓝 (∫ x, deriv φ x * steinTailIntegral p id x)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have h_mvt (z : ℝ) : |φ z - φ 0| ≤ B * |z| := by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ hφ w) (fun w _ ↦ hB w) (mem_univ 0) (mem_univ z)
  have hφ_bd (z : ℝ) : |φ z| ≤ |φ 0| + B * |z| := by
    calc |φ z| = |(φ z - φ 0) + φ 0| := by ring_nf
      _ ≤ |φ z - φ 0| + |φ 0| := abs_add_le _ _
      _ ≤ B * |z| + |φ 0| := add_le_add_left (h_mvt z) _
      _ = |φ 0| + B * |z| := add_comm _ _
  have h_dom : Integrable (fun y ↦ |(y - μ) * p y| * (|φ 0| + B * |y|)) volume := by
    have hdom0 : Integrable (fun y ↦ (|φ 0| * |μ|) * p y +
        (|φ 0| + B * |μ|) * (|y| * p y) + B * (y ^ 2 * p y)) volume :=
      ((hp.const_mul (|φ 0| * |μ|)).add (h_yp.const_mul (|φ 0| + B * |μ|))).add (h_sq.const_mul B)
    refine hdom0.mono'
      ((integrable_centered_mul_id hp hxp).aestronglyMeasurable.norm.mul
        (continuous_const.add (continuous_const.mul continuous_abs)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
    have h1 : |(y - μ) * p y| ≤ (|y| + |μ|) * p y := by
      rw [abs_mul, abs_of_nonneg (hp_nn y)]
      exact mul_le_mul_of_nonneg_right
        (by simpa [sub_eq_add_neg, abs_neg] using abs_add_le y (-μ)) (hp_nn y)
    calc |(y - μ) * p y| * (|φ 0| + B * |y|)
        ≤ (|y| + |μ|) * p y * (|φ 0| + B * |y|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (|φ 0| * |μ|) * p y + (|φ 0| + B * |μ|) * (|y| * p y) + B * (|y| ^ 2 * p y) := by ring
      _ = (|φ 0| * |μ|) * p y + (|φ 0| + B * |μ|) * (|y| * p y) + B * (y ^ 2 * p y) := by
          rw [sq_abs]
  have h_rhs : Tendsto (fun R : ℝ ↦ ∫ y, (y - μ) * p y * φ (min (max y (-R)) R)) atTop
      (𝓝 (∫ y, (y - μ) * p y * φ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ |(y - μ) * p y| * (|φ 0| + B * |y|))
      (.of_forall fun R ↦ (integrable_centered_mul_id hp hxp).aestronglyMeasurable.mul
        (hφ.continuous.comp
          ((continuous_id.max continuous_const).min continuous_const)).aestronglyMeasurable)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ae_of_all _ fun y ↦ ?_) h_dom ?_
    · have hclamp : |min (max y (-R)) R| ≤ |y| := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · exact (le_min (neg_abs_le y) (by linarith [abs_nonneg y])).trans
            (min_le_min (le_max_left _ _) le_rfl)
        · exact (min_le_left _ _).trans (max_le (le_abs_self y) (by linarith [abs_nonneg y]))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((hφ_bd _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hclamp hB0) _))
        (abs_nonneg _)
    · filter_upwards with y
      have hev : ∀ᶠ R : ℝ in atTop,
          (y - μ) * p y * φ y = (y - μ) * p y * φ (min (max y (-R)) R) :=
        (eventually_ge_atTop |y|).mono fun R hR ↦ by
          rw [max_eq_left (by linarith [neg_abs_le y]), min_eq_left (by linarith [le_abs_self y])]
      exact tendsto_const_nhds.congr' hev
  have h_eq : ∫ x, deriv φ x * steinTailIntegral p id x = ∫ y, (y - μ) * p y * φ y :=
    tendsto_nhds_unique h_lhs (h_rhs.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦
      (intervalIntegral_deriv_mul_steinTailIntegral_id_eq_of_bdd_deriv hp hp1 hxp
        (by linarith) hφ hB).symm))
  exact h_eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ by simp only [μ]; ring))

/-- If `p ≥ 0` has `∫ p = 1`, finite first moment, and order-connected positivity set
`{x : ℝ | 0 < p x}`, then `steinTailIntegral p id x = 0` at every point `x` where `p x = 0`. -/
theorem steinTailIntegral_id_eq_zero_of_ordConnected {p : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x}) {x : ℝ} (hx : p x = 0) :
    steinTailIntegral p id x = 0 := by
  by_cases htop : ∀ y > x, p y = 0
  · rw [steinTailIntegral_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [htop y (mem_Ioi.mp hy), mul_zero]
  · push Not at htop
    obtain ⟨y₁, hy₁_gt, hy₁_ne⟩ := htop
    have hy₁_pos : 0 < p y₁ := lt_of_le_of_ne (hp_nn y₁) (Ne.symm hy₁_ne)
    have hbot : ∀ y ≤ x, p y = 0 := by
      intro y hy
      by_contra hy_ne
      have hy_pos : 0 < p y := lt_of_le_of_ne (hp_nn y) (Ne.symm hy_ne)
      have hx_pos : 0 < p x := hconn.out hy_pos hy₁_pos ⟨hy, hy₁_gt.le⟩
      linarith
    rw [steinTailIntegral_eq_neg_Iic hp hp1 (by simpa using hxp)]
    have hint0 : ∫ y in Iic x, (id y - ∫ u, id u * p u) * p y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [hbot y (mem_Iic.mp hy), mul_zero]
    rw [hint0, neg_zero]

/-- **Stein kernel integration by parts on order-connected support**: if `p ≥ 0` has `∫ p = 1`,
finite second moment, and order-connected positivity set `{x : ℝ | 0 < p x}`, then for every
everywhere-differentiable `φ : ℝ → ℝ` with bounded derivative,
`∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - ∫ u, u * p u) * p x`. -/
theorem integral_deriv_mul_steinKernel_mul_eq_of_ordConnected_of_bdd_deriv {p φ : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x})
    (hφ : Differentiable ℝ φ) {B : ℝ} (hB : ∀ x, |deriv φ x| ≤ B) :
    ∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - ∫ u, u * p u) * p x := by
  have h_yp : Integrable (fun y ↦ |y| * p y) volume :=
    integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have hxp : Integrable (fun y ↦ y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  have hp_ae : ∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0 :=
    ae_of_all _ fun x hx ↦ steinTailIntegral_id_eq_zero_of_ordConnected hp_nn hp hp1 hxp hconn hx
  exact integral_deriv_mul_steinKernel_mul_eq_of_bdd_deriv hp_nn hp hp1 h_sq hp_ae hφ hB

end UnboundedSteinIBP

end ProbabilityTheory

namespace MeasureTheory

/-! ### 2. Dual Test-Function Characterization of Total Variation Distance -/

section TotalVariationDuality

private lemma integrableOn_Ioc_measureReal_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    IntegrableOn (fun t : ℝ ↦ μ.real {a : α | t ≤ f a}) (Ioc 0 1) volume := by
  have hanti : Antitone (fun t : ℝ ↦ μ.real {a : α | t ≤ f a}) := fun s t hst ↦
    measureReal_mono fun a ha ↦ hst.trans ha
  refine (integrableOn_const (C := μ.real univ) (by simp)).mono'
    hanti.measurable.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

private lemma integral_sub_integral_le_tvDist_of_measurable {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {h : α → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ 1) :
    ∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ tvDist μ ν := by
  let hpos : α → ℝ := fun x ↦ max (h x) 0
  let hneg : α → ℝ := fun x ↦ max (-h x) 0
  have hm_pos : Measurable hpos := hm.max measurable_const
  have hm_neg : Measurable hneg := hm.neg.max measurable_const
  have hpos_nn : ∀ x, 0 ≤ hpos x := fun x ↦ le_max_right _ _
  have hneg_nn : ∀ x, 0 ≤ hneg x := fun x ↦ le_max_right _ _
  have hpos_le : ∀ x, hpos x ≤ 1 := fun x ↦ max_le (abs_le.mp (hb x)).2 (by norm_num)
  have hneg_le : ∀ x, hneg x ≤ 1 := fun x ↦
    max_le (neg_le.mpr (abs_le.mp (hb x)).1) (by norm_num)
  have hsplit : h = hpos - hneg := by
    ext x; simp only [Pi.sub_apply, hpos, hneg]
    rcases le_total 0 (h x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hint_pos_μ : Integrable hpos μ := Integrable.of_bound hm_pos.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hpos_nn x)]; exact hpos_le x)
  have hint_pos_ν : Integrable hpos ν := Integrable.of_bound hm_pos.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hpos_nn x)]; exact hpos_le x)
  have hint_neg_μ : Integrable hneg μ := Integrable.of_bound hm_neg.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hneg_nn x)]; exact hneg_le x)
  have hint_neg_ν : Integrable hneg ν := Integrable.of_bound hm_neg.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hneg_nn x)]; exact hneg_le x)
  have hlc_pos_μ := hint_pos_μ.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ hpos_nn) (ae_of_all _ hpos_le)
  have hlc_pos_ν := hint_pos_ν.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ hpos_nn) (ae_of_all _ hpos_le)
  have hlc_neg_μ := hint_neg_μ.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ hneg_nn) (ae_of_all _ hneg_le)
  have hlc_neg_ν := hint_neg_ν.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ hneg_nn) (ae_of_all _ hneg_le)
  have hrew : ∫ x, h x ∂μ - ∫ x, h x ∂ν =
      ∫ t in Ioc (0 : ℝ) 1, ((μ.real {a | t ≤ hpos a} - ν.real {a | t ≤ hpos a}) -
        (μ.real {a | t ≤ hneg a} - ν.real {a | t ≤ hneg a})) := by
    simp_rw [hsplit, Pi.sub_apply]
    rw [integral_sub hint_pos_μ hint_neg_μ, integral_sub hint_pos_ν hint_neg_ν,
      hlc_pos_μ, hlc_pos_ν, hlc_neg_μ, hlc_neg_ν, sub_sub_sub_comm,
      ← integral_sub (integrableOn_Ioc_measureReal_le μ hpos)
        (integrableOn_Ioc_measureReal_le ν hpos),
      ← integral_sub (integrableOn_Ioc_measureReal_le μ hneg)
        (integrableOn_Ioc_measureReal_le ν hneg)]
    exact (integral_sub
      ((integrableOn_Ioc_measureReal_le μ hpos).sub (integrableOn_Ioc_measureReal_le ν hpos))
      ((integrableOn_Ioc_measureReal_le μ hneg).sub
        (integrableOn_Ioc_measureReal_le ν hneg))).symm
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  set j := s.toJordanDecomposition
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      (μ.real {a | t ≤ hpos a} - ν.real {a | t ≤ hpos a}) -
        (μ.real {a | t ≤ hneg a} - ν.real {a | t ≤ hneg a}) ≤
      j.posPart.real univ + j.negPart.real univ := by
    intro t _
    have hA : MeasurableSet {a | t ≤ hpos a} := measurableSet_le measurable_const hm_pos
    have hB : MeasurableSet {a | t ≤ hneg a} := measurableSet_le measurable_const hm_neg
    have h1 : μ.real {a | t ≤ hpos a} - ν.real {a | t ≤ hpos a} ≤ j.posPart.real univ := by
      rw [← Measure.toSignedMeasure_sub_apply hA, s.apply_eq_posPart_real_sub_negPart_real hA]
      exact (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (subset_univ _))
    have h2 : -(μ.real {a | t ≤ hneg a} - ν.real {a | t ≤ hneg a}) ≤ j.negPart.real univ := by
      rw [← Measure.toSignedMeasure_sub_apply hB, s.apply_eq_posPart_real_sub_negPart_real hB,
        neg_sub]
      exact (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (subset_univ _))
    linarith
  have hint_diff : IntegrableOn (fun t : ℝ ↦ (μ.real {a | t ≤ hpos a} - ν.real {a | t ≤ hpos a}) -
      (μ.real {a | t ≤ hneg a} - ν.real {a | t ≤ hneg a})) (Ioc 0 1) volume :=
    ((integrableOn_Ioc_measureReal_le μ hpos).sub
      (integrableOn_Ioc_measureReal_le ν hpos)).sub
      ((integrableOn_Ioc_measureReal_le μ hneg).sub
        (integrableOn_Ioc_measureReal_le ν hneg))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ j.posPart.real univ + j.negPart.real univ)
      (Ioc 0 1) volume := integrableOn_const (by simp)
  have hmono := setIntegral_mono_on hint_diff hconst_int measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
    one_mul] at hmono
  have htv : tvDist μ ν = j.posPart.real univ + j.negPart.real univ := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  linarith

/-- For any finite measures `μ, ν` and `(μ + ν)`-a.e. strongly measurable test function
`h : α → ℝ` with `|h x| ≤ 1`, `|∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ tvDist μ ν`. -/
theorem abs_integral_sub_integral_le_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {h : α → ℝ} (hm : AEStronglyMeasurable h (μ + ν)) (hb : ∀ x, |h x| ≤ 1) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ tvDist μ ν := by
  let h' : α → ℝ := fun x ↦ max (-1) (min 1 (hm.mk h x))
  have hm' : Measurable h' := measurable_const.max (measurable_const.min hm.measurable_mk)
  have hb' : ∀ x, |h' x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hae : h =ᵐ[μ + ν] h' := by
    filter_upwards [hm.ae_eq_mk] with x hx
    change h x = max (-1) (min 1 (hm.mk h x))
    rw [← hx, min_eq_right (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1]
  have hae_μ : h =ᵐ[μ] h' := ae_mono (Measure.le_add_right le_rfl) hae
  have hae_ν : h =ᵐ[ν] h' := ae_mono (Measure.le_add_left le_rfl) hae
  rw [integral_congr_ae hae_μ, integral_congr_ae hae_ν]
  refine abs_le.mpr ⟨?_, integral_sub_integral_le_tvDist_of_measurable (μ := μ) (ν := ν) hm' hb'⟩
  have hneg := integral_sub_integral_le_tvDist_of_measurable (μ := μ) (ν := ν) hm'.neg
    (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hb' x)
  simp only [Pi.neg_apply, integral_neg] at hneg
  linarith

private lemma exists_measurable_integral_sub_eq_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
      ∫ x, h x ∂μ - ∫ x, h x ∂ν = tvDist μ ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  set j := s.toJordanDecomposition
  obtain ⟨S, hS, hpos, hneg⟩ := j.mutuallySingular
  refine ⟨Sᶜ.indicator (fun _ ↦ (1 : ℝ)) - S.indicator (fun _ ↦ (1 : ℝ)),
    (measurable_const.indicator hS.compl).sub (measurable_const.indicator hS),
    fun x ↦ by by_cases hx : x ∈ S <;> simp [hx], ?_⟩
  have hint_μ1 : Integrable (Sᶜ.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator hS.compl
  have hint_μ2 : Integrable (S.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator hS
  have hint_ν1 : Integrable (Sᶜ.indicator (fun _ : α ↦ (1 : ℝ))) ν :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator hS.compl
  have hint_ν2 : Integrable (S.indicator (fun _ : α ↦ (1 : ℝ))) ν :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator hS
  have hμ : ∫ x, (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) - S.indicator (fun _ ↦ (1 : ℝ))) x ∂μ =
      μ.real Sᶜ - μ.real S := by
    rw [Pi.sub_def, integral_sub hint_μ1 hint_μ2, integral_indicator hS.compl,
      integral_indicator hS, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  have hν : ∫ x, (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) - S.indicator (fun _ ↦ (1 : ℝ))) x ∂ν =
      ν.real Sᶜ - ν.real S := by
    rw [Pi.sub_def, integral_sub hint_ν1 hint_ν2, integral_indicator hS.compl,
      integral_indicator hS, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  have hpos_univ : s.toJordanDecomposition.posPart.real univ =
      s.toJordanDecomposition.posPart.real Sᶜ :=
    congrArg ENNReal.toReal (by rw [← measure_add_measure_compl hS, hpos, zero_add])
  have hneg_univ : s.toJordanDecomposition.negPart.real univ =
      s.toJordanDecomposition.negPart.real S :=
    congrArg ENNReal.toReal (by rw [← measure_add_measure_compl hS, hneg, add_zero])
  have hpos_S : j.posPart.real S = 0 := by rw [measureReal_def, hpos, ENNReal.toReal_zero]
  have hneg_Sc : j.negPart.real Sᶜ = 0 := by rw [measureReal_def, hneg, ENNReal.toReal_zero]
  have htv : tvDist μ ν = s.toJordanDecomposition.posPart.real Sᶜ +
      s.toJordanDecomposition.negPart.real S := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change s.toJordanDecomposition.posPart.real univ + s.toJordanDecomposition.negPart.real univ = _
    rw [hpos_univ, hneg_univ]
  rw [hμ, hν, show (μ.real Sᶜ - μ.real S) - (ν.real Sᶜ - ν.real S) =
      (μ.real Sᶜ - ν.real Sᶜ) - (μ.real S - ν.real S) by ring,
    ← Measure.toSignedMeasure_sub_apply hS.compl, ← Measure.toSignedMeasure_sub_apply hS,
    s.apply_eq_posPart_real_sub_negPart_real hS.compl,
    s.apply_eq_posPart_real_sub_negPart_real hS,
    hneg_Sc, hpos_S, sub_zero, zero_sub, sub_neg_eq_add, htv]

/-- **Dual measurable characterization of total variation**: for finite measures of equal total
mass, `tvDist μ ν` equals the supremum of `|∫ x, h x ∂μ - ∫ x, h x ∂ν|` over measurable
functions `h : α → ℝ` with `∀ x, |h x| ≤ 1`. -/
theorem tvDist_eq_sSup_measurable {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] (huv : μ Set.univ = ν Set.univ) :
    tvDist μ ν = sSup {r : ℝ | ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
      r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by
  have : IsFiniteMeasure ν := ⟨huv ▸ measure_lt_top μ univ⟩
  let S : Set ℝ := {r : ℝ | ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
    r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}
  have hS_ne : S.Nonempty := ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ by simp, by simp⟩
  have hS_ub : BddAbove S := by
    refine ⟨tvDist μ ν, fun r ⟨h, hm, hb, hr⟩ ↦ ?_⟩
    rw [hr]
    exact abs_integral_sub_integral_le_tvDist hm.aestronglyMeasurable hb
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨h, hm, hb, hr⟩ ↦
    hr ▸ abs_integral_sub_integral_le_tvDist hm.aestronglyMeasurable hb)
  obtain ⟨h₀, hm₀, hb₀, heq₀⟩ := exists_measurable_integral_sub_eq_tvDist μ ν
  have hmem : tvDist μ ν ∈ S := ⟨h₀, hm₀, hb₀, by rw [heq₀, abs_of_nonneg tvDist_nonneg]⟩
  exact le_csSup hS_ub hmem

/-- **Continuous dual upper bound for total variation**: on a normal space with `(μ + ν)` weakly
regular, if `|∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ C` for every continuous `h : α → ℝ` with
`∀ x, |h x| ≤ 1`, then `tvDist μ ν ≤ C`. -/
theorem tvDist_le_of_forall_continuous {α : Type*} [TopologicalSpace α] [NormalSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular]
    {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ h : α → ℝ, Continuous h → (∀ x, |h x| ≤ 1) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ C) :
    tvDist μ ν ≤ C := by
  by_cases h0 : tvDist μ ν = 0
  · exact h0 ▸ hC
  · obtain ⟨h₀, hm₀, hb₀, heq₀⟩ := exists_measurable_integral_sub_eq_tvDist μ ν
    have hint_h₀ : Integrable h₀ (μ + ν) := Integrable.of_bound hm₀.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hb₀ x)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, hg_int, _⟩ := hint_h₀.exists_boundedContinuous_integral_sub_le hε
    let g' : α → ℝ := fun x ↦ max (-1) (min 1 (g x))
    have hg'_cont : Continuous g' :=
      continuous_const.max (continuous_const.min g.continuous)
    have hg'_bd : ∀ x, |g' x| ≤ 1 := fun x ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hpt : ∀ x, |h₀ x - g' x| ≤ |h₀ x - g x| := by
      intro x
      obtain ⟨ha1, ha2⟩ := abs_le.mp (hb₀ x)
      rcases lt_trichotomy (g x) (-1) with hlt | heq | hgt
      · have hmin : min 1 (g x) = g x := min_eq_right (by linarith)
        have hmax : max (-1) (min 1 (g x)) = -1 := by rw [hmin]; exact max_eq_left hlt.le
        dsimp only [g']; rw [hmax]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hmin : min 1 (g x) = g x := min_eq_right (by linarith)
        have hmax : max (-1) (min 1 (g x)) = g x := by rw [hmin]; exact max_eq_right heq.ge
        dsimp only [g']; rw [hmax]
      · rcases le_or_gt (g x) 1 with hle1 | hgt1
        · have hmin : min 1 (g x) = g x := min_eq_right hle1
          have hmax : max (-1) (min 1 (g x)) = g x := by rw [hmin]; exact max_eq_right hgt.le
          dsimp only [g']; rw [hmax]
        · have hmin : min 1 (g x) = 1 := min_eq_left hgt1.le
          have hmax : max (-1) (min 1 (g x)) = 1 := by rw [hmin]; exact max_eq_right (by norm_num)
          dsimp only [g']; rw [hmax]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
    have hint_diff_μ : Integrable (fun x ↦ h₀ x - g' x) μ :=
      Integrable.of_bound (hm₀.sub hg'_cont.measurable).aestronglyMeasurable 2
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          calc |h₀ x - g' x| ≤ |h₀ x| + |g' x| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hb₀ x) (hg'_bd x)
            _ = 2 := by norm_num)
    have hint_diff_ν : Integrable (fun x ↦ h₀ x - g' x) ν :=
      Integrable.of_bound (hm₀.sub hg'_cont.measurable).aestronglyMeasurable 2
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          calc |h₀ x - g' x| ≤ |h₀ x| + |g' x| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hb₀ x) (hg'_bd x)
            _ = 2 := by norm_num)
    have hint_abs_add : Integrable (fun x ↦ |h₀ x - g' x|) (μ + ν) :=
      Integrable.of_bound
        (continuous_abs.measurable.comp (hm₀.sub hg'_cont.measurable)).aestronglyMeasurable 2
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          calc |h₀ x - g' x| ≤ |h₀ x| + |g' x| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hb₀ x) (hg'_bd x)
            _ = 2 := by norm_num)
    have hint_g_add : Integrable (fun x ↦ |h₀ x - g x|) (μ + ν) :=
      (hint_h₀.sub (Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
        (ae_of_all _ fun x ↦ g.norm_coe_le_norm x))).abs
    have hint_h₀_μ : Integrable h₀ μ := hint_h₀.mono_measure (Measure.le_add_right le_rfl)
    have hint_h₀_ν : Integrable h₀ ν := hint_h₀.mono_measure (Measure.le_add_left le_rfl)
    have hint_g'_μ : Integrable g' μ := Integrable.of_bound hg'_cont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg'_bd x)
    have hint_g'_ν : Integrable g' ν := Integrable.of_bound hg'_cont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg'_bd x)
    have h_err : |(∫ x, h₀ x ∂μ - ∫ x, h₀ x ∂ν) - (∫ x, g' x ∂μ - ∫ x, g' x ∂ν)| ≤ ε := by
      calc |(∫ x, h₀ x ∂μ - ∫ x, h₀ x ∂ν) - (∫ x, g' x ∂μ - ∫ x, g' x ∂ν)|
          = |(∫ x, h₀ x ∂μ - ∫ x, g' x ∂μ) - (∫ x, h₀ x ∂ν - ∫ x, g' x ∂ν)| := by ring_nf
        _ ≤ |∫ x, h₀ x ∂μ - ∫ x, g' x ∂μ| + |∫ x, h₀ x ∂ν - ∫ x, g' x ∂ν| := abs_sub _ _
        _ = |∫ x, (h₀ x - g' x) ∂μ| + |∫ x, (h₀ x - g' x) ∂ν| := by
            rw [integral_sub hint_h₀_μ hint_g'_μ, integral_sub hint_h₀_ν hint_g'_ν]
        _ ≤ ∫ x, |h₀ x - g' x| ∂μ + ∫ x, |h₀ x - g' x| ∂ν :=
            add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
        _ = ∫ x, |h₀ x - g' x| ∂(μ + ν) :=
            (integral_add_measure hint_diff_μ.abs hint_diff_ν.abs).symm
        _ ≤ ∫ x, |h₀ x - g x| ∂(μ + ν) :=
            integral_mono hint_abs_add hint_g_add hpt
        _ ≤ ε := by simpa only [Real.norm_eq_abs] using hg_int
    have h1 : ∫ x, h₀ x ∂μ - ∫ x, h₀ x ∂ν ≤ (∫ x, g' x ∂μ - ∫ x, g' x ∂ν) + ε := by
      linarith [(abs_le.mp h_err).2]
    have h2 : ∫ x, g' x ∂μ - ∫ x, g' x ∂ν ≤ C :=
      (le_abs_self _).trans (hcont g' hg'_cont hg'_bd)
    linarith

/-- **Dual continuous characterization of total variation**: on a normal space with `(μ + ν)`
weakly regular, `tvDist μ ν` equals the supremum of `|∫ x, h x ∂μ - ∫ x, h x ∂ν|` over
continuous functions `h : α → ℝ` with `∀ x, |h x| ≤ 1`. -/
theorem tvDist_eq_sSup_continuous {α : Type*} [TopologicalSpace α] [NormalSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular] :
    tvDist μ ν = sSup {r : ℝ | ∃ h : α → ℝ, Continuous h ∧ (∀ x, |h x| ≤ 1) ∧
      r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by
  let S : Set ℝ := {r : ℝ | ∃ h : α → ℝ, Continuous h ∧ (∀ x, |h x| ≤ 1) ∧
    r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}
  have h0 : (0 : ℝ) ∈ S := ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by simp, by simp⟩
  have hS_ne : S.Nonempty := ⟨0, h0⟩
  have hS_ub : BddAbove S := by
    refine ⟨tvDist μ ν, fun r ⟨h, hc, hb, hr⟩ ↦ ?_⟩
    rw [hr]
    exact abs_integral_sub_integral_le_tvDist hc.aestronglyMeasurable hb
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨h, hc, hb, hr⟩ ↦
    hr ▸ abs_integral_sub_integral_le_tvDist hc.aestronglyMeasurable hb)
  exact tvDist_le_of_forall_continuous (le_csSup hS_ub h0)
    fun h hc hb ↦ le_csSup hS_ub ⟨h, hc, hb, rfl⟩

/-- **Convergence in total variation implies convergence in distribution**: if `X n` has law
converging to `ν` in `tvDist` and `Z` has law `ν`, then `X n` converges to `Z` in
distribution. -/
theorem tendstoInDistribution_of_tendsto_tvDist {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : ProbabilityTheory.HasLaw Z ν P')
    (htv : Filter.Tendsto (fun n ↦ tvDist (P.map (X n)) ν) Filter.atTop (𝓝 0)) :
    TendstoInDistribution X Filter.atTop Z (fun _ ↦ P) P' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ.aemeasurable]
  intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using htv.const_mul (‖f‖ + 1))
  have hmap_n : ∫ ω, f (X n ω) ∂P = ∫ x, f x ∂(P.map (X n)) :=
    (integral_map (hX n) f.continuous.aestronglyMeasurable).symm
  have hmap_Z : ∫ ω, f (Z ω) ∂P' = ∫ x, f x ∂ν := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable]
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  let h : ℝ → ℝ := fun x ↦ M⁻¹ * f x
  have hc : Continuous h := continuous_const.mul f.continuous
  have hb : ∀ x, |h x| ≤ 1 := fun x ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_le_one₀ hM]
    exact (f.norm_coe_le_norm x).trans (by linarith)
  have hbound := abs_integral_sub_integral_le_tvDist (μ := P.map (X n)) (ν := ν)
    hc.aestronglyMeasurable hb
  rw [hmap_n, hmap_Z, Real.norm_eq_abs]
  calc |∫ x, f x ∂(P.map (X n)) - ∫ x, f x ∂ν|
      = |M * (∫ x, h x ∂(P.map (X n)) - ∫ x, h x ∂ν)| := by
        simp only [h, integral_const_mul]
        congr 1
        field_simp [hM.ne']
    _ = M * |∫ x, h x ∂(P.map (X n)) - ∫ x, h x ∂ν| := by
        rw [abs_mul, abs_of_pos hM]
    _ ≤ M * tvDist (P.map (X n)) ν := mul_le_mul_of_nonneg_left hbound hM.le

end TotalVariationDuality

end MeasureTheory

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

namespace ProbabilityTheory

private lemma integrable_sq_mul_gaussianPDFReal_zero_one :
    Integrable (fun y ↦ y ^ 2 * gaussianPDFReal 0 1 y) volume := by
  have hint : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal 2).integrable_norm_rpow (by norm_num) (by norm_num)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at hint
  exact hint.congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])

/-- **Unbounded linear test-function witness**: for `p = gaussianPDFReal 0 1` and the unbounded
test function `φ = id` (`|deriv id x| = 1 ≤ 1`),
`integral_deriv_mul_steinKernel_mul_eq_of_bdd_deriv` evaluates
`∫ x, deriv id x * steinKernel (gaussianPDFReal 0 1) x * gaussianPDFReal 0 1 x = 1`. -/
theorem steinKernel_gaussianPDFReal_unbounded_linear_witness :
    Differentiable ℝ (id : ℝ → ℝ) ∧
      (∀ x : ℝ, |deriv id x| ≤ 1) ∧
      (∀ M : ℝ, ∃ x : ℝ, M < |id x|) ∧
      ∫ x, deriv id x * steinKernel (gaussianPDFReal 0 1) x * gaussianPDFReal 0 1 x = 1 := by
  refine ⟨differentiable_id, fun x ↦ by simp, fun M ↦ ⟨|M| + 1, ?_⟩, ?_⟩
  · rw [id_eq, abs_of_pos (by positivity)]
    linarith [le_abs_self M]
  have hconn : Set.OrdConnected {x : ℝ | 0 < gaussianPDFReal 0 1 x} := by
    rw [show {x : ℝ | 0 < gaussianPDFReal 0 1 x} = univ from
      eq_univ_of_forall fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero]
    exact ordConnected_univ
  have hibp := integral_deriv_mul_steinKernel_mul_eq_of_ordConnected_of_bdd_deriv
    (gaussianPDFReal_nonneg 0 1) (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0))
    integrable_sq_mul_gaussianPDFReal_zero_one
    hconn differentiable_id (B := 1) (fun x ↦ by simp)
  have hmean : ∫ u, u * gaussianPDFReal 0 1 u = 0 := by
    have h0 : ∫ u, u ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h0
    simpa [smul_eq_mul, mul_comm] using h0
  have hvar : ∫ x, x ^ 2 * gaussianPDFReal 0 1 x = 1 := by
    have hv : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hv
    simpa [smul_eq_mul, mul_comm] using hv
  rw [hibp, hmean]
  simpa [sub_zero, id_eq, sq] using hvar

end ProbabilityTheory

namespace MeasureTheory

private lemma gaussianReal_zero_one_abs_integral_eq_zero_false {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_bdd : ∀ x, g x ≤ 2) (hg0 : 0 < g 0)
    (hg_int : ∫ x, g x ∂ProbabilityTheory.gaussianReal 0 1 = 0) : False := by
  have hint : Integrable g (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 2
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_bdd x)
  have hae_gauss : g =ᵐ[ProbabilityTheory.gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn) hint).mp hg_int
  have hae_vol : g =ᵐ[volume] 0 :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hae_gauss
  have hsub : {x : ℝ | 0 < g x} ⊆ {x : ℝ | g x ≠ 0} := fun x hx ↦ ne_of_gt hx
  have hzero : volume {x : ℝ | 0 < g x} = 0 := measure_mono_null hsub (ae_iff.mp hae_vol)
  exact (IsOpen.measure_pos volume (isOpen_lt continuous_const hg_cont) ⟨0, hg0⟩).ne' hzero

/-- **Dual continuous test-function witness**: `tvDist (Measure.dirac 0) (gaussianReal 0 1) = 2`,
witnessed by the sequence of continuous tent functions
`h n x = max (-1) (1 - 2 * (n + 1) * |x|)` bounded by `1`, while every individual continuous
function bounded by `1` achieves strictly less than `2`. -/
theorem tvDist_dirac_gaussianReal_continuous_witness :
    tvDist (Measure.dirac (0 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) = 2 ∧
      (∀ n : ℕ, Continuous (fun x : ℝ ↦ max (-1) (1 - 2 * ((n : ℝ) + 1) * |x|)) ∧
        ∀ x : ℝ, |max (-1) (1 - 2 * ((n : ℝ) + 1) * |x|)| ≤ 1) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ |∫ x, max (-1 : ℝ) (1 - 2 * ((n : ℝ) + 1) * |x|) ∂Measure.dirac 0 -
          ∫ x, max (-1 : ℝ) (1 - 2 * ((n : ℝ) + 1) * |x|)
            ∂ProbabilityTheory.gaussianReal 0 1|)
        Filter.atTop (𝓝 2) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂Measure.dirac 0 - ∫ x, f x ∂ProbabilityTheory.gaussianReal 0 1| < 2 := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have htv : tvDist (Measure.dirac (0 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) = 2 := by
    simp [tvDist_dirac_left, Measure.real]
  let h : ℕ → ℝ → ℝ := fun n x ↦ max (-1) (1 - 2 * ((n : ℝ) + 1) * |x|)
  have hcont : ∀ n : ℕ, Continuous (h n) := fun n ↦
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))
  have hbd : ∀ (n : ℕ) (x : ℝ), |h n x| ≤ 1 := fun n x ↦ by
    refine abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have hnonneg : 0 ≤ 2 * ((n : ℝ) + 1) * |x| := by positivity
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ |∫ x, h n x ∂Measure.dirac 0 -
      ∫ x, h n x ∂ProbabilityTheory.gaussianReal 0 1|) Filter.atTop (𝓝 2) := by
    have hdirac (n : ℕ) : ∫ x, h n x ∂Measure.dirac 0 = 1 := by
      rw [integral_dirac]; simp [h]
    have hgauss : Filter.Tendsto
        (fun n : ℕ ↦ ∫ x, h n x ∂ProbabilityTheory.gaussianReal 0 1)
        Filter.atTop (𝓝 (-1)) := by
      rw [show (-1 : ℝ) = ∫ _ : ℝ, (-1 : ℝ) ∂ProbabilityTheory.gaussianReal 0 1 by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        (fun n ↦ (hcont n).aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbd n x) ?_
      have hne0 : ∀ᵐ x ∂ProbabilityTheory.gaussianReal 0 1, x ≠ (0 : ℝ) :=
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
      filter_upwards [hne0] with x (hx : x ≠ 0)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      have hmul : 1 ≤ ((n : ℝ) + 1) * |x| := by
        have h1 : 1 / |x| < (n : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
        rw [div_lt_iff₀ hx_pos] at h1
        exact h1.le
      dsimp only [h]
      symm
      exact max_eq_left (by linarith)
    simp_rw [hdirac]
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hgauss
    convert hsub.abs using 2
    norm_num
  refine ⟨htv, fun n ↦ ⟨hcont n, hbd n⟩, htend, fun f hf_cont hf_bd ↦ ?_⟩
  have hle : |∫ x, f x ∂Measure.dirac 0 - ∫ x, f x ∂ProbabilityTheory.gaussianReal 0 1| ≤ 2 := by
    rw [← htv]
    exact abs_integral_sub_integral_le_tvDist hf_cont.aestronglyMeasurable hf_bd
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [integral_dirac] at heq
  set I : ℝ := ∫ x, f x ∂ProbabilityTheory.gaussianReal 0 1
  have hf0 : |f 0| ≤ 1 := hf_bd 0
  have hI : |I| ≤ 1 := by
    calc |I| ≤ ∫ x, |f x| ∂ProbabilityTheory.gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ProbabilityTheory.gaussianReal 0 1 :=
        integral_mono (Integrable.of_bound hf_cont.aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)).abs
          (integrable_const 1) hf_bd
      _ = 1 := by simp
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp heq with hpos2 | hneg2
  · have hf0_1 : f 0 = 1 := by linarith [(abs_le.mp hf0).2, (abs_le.mp hI).1]
    have hI_neg1 : I = -1 := by linarith [(abs_le.mp hf0).2, (abs_le.mp hI).1]
    have hint_f : Integrable f (ProbabilityTheory.gaussianReal 0 1) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)
    refine gaussianReal_zero_one_abs_integral_eq_zero_false
      (hf_cont.add (continuous_const (y := (1 : ℝ))))
      (fun x ↦ by simp only [Pi.add_apply]; linarith [(abs_le.mp (hf_bd x)).1])
      (fun x ↦ by simp only [Pi.add_apply]; linarith [(abs_le.mp (hf_bd x)).2])
      (by simp only [Pi.add_apply]; linarith) ?_
    simp only [Pi.add_apply]
    rw [integral_add hint_f (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul,
      show ∫ x, f x ∂ProbabilityTheory.gaussianReal 0 1 = I from rfl, hI_neg1]
    ring
  · have hf0_neg1 : f 0 = -1 := by linarith [(abs_le.mp hf0).1, (abs_le.mp hI).2]
    have hI_1 : I = 1 := by linarith [(abs_le.mp hf0).1, (abs_le.mp hI).2]
    have hint_f : Integrable f (ProbabilityTheory.gaussianReal 0 1) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)
    refine gaussianReal_zero_one_abs_integral_eq_zero_false
      ((continuous_const (y := (1 : ℝ))).sub hf_cont)
      (fun x ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.mp (hf_bd x)).2])
      (fun x ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.mp (hf_bd x)).1])
      (by simp only [Pi.sub_apply]; linarith) ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const (1 : ℝ)) hint_f, integral_const, probReal_univ, one_smul,
      show ∫ x, f x ∂ProbabilityTheory.gaussianReal 0 1 = I from rfl, hI_1]
    ring

end MeasureTheory

end
