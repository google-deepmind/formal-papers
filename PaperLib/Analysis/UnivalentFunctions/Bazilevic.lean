module

public import PaperLib.Analysis.UnivalentFunctions.PrincipalPower

import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bazilevič Integral Kernel, Classes, and Differential Characterization

This module develops the Bazilevič integral kernel and the Bazilevič classes
$\mathcal{B}(\vartheta, \tau, g, p)$ and $\mathcal{B}$ on `Metric.ball (0 : ℂ) 1`, all under
standard Lean axioms:

1. **Bazilevič integral kernel** (`Complex.bazilevicIntegralKernel`): the radial integral
   $(\vartheta + i\tau) \int_0^1 u^{\vartheta + i\tau - 1} p(uz) (g(uz)/(uz))^\vartheta\,du$,
   its normalization at $0$, holomorphy on `Metric.ball 0 1`, and Euler differential equation
   $z K'(z) + (\vartheta + i\tau) K(z) = (\vartheta + i\tau) p(z) (g(z)/z)^\vartheta$.
2. **Bazilevič classes and differential characterization** (`Complex.IsBazilevicWith`,
   `Complex.IsBazilevic`): equivalence `Complex.isBazilevicWith_iff_differential` with the
   Pommerenke differential identity and recovery of the radial and contour principal-power integral
   representations.

## Main declarations

- Kernel and Euler ODE: `Complex.bazilevicIntegralKernel`,
  `Complex.bazilevicIntegralKernel_def`, `Complex.bazilevicIntegralKernel_apply`,
  `Complex.bazilevicIntegralKernel_zero_of_pos`, `Complex.bazilevicIntegralKernel_zero`,
  `Complex.bazilevicIntegralKernel_id`, `Complex.IsStarlikeOfOrder.differentiableOn_dslope_cpow`,
  `Complex.differentiableOn_bazilevicIntegralKernel`, `Complex.hasDerivAt_bazilevicIntegralKernel`,
  `Complex.bazilevicIntegralKernel_diffEq`.
- Bazilevič classes: `Complex.IsBazilevicWith`, `Complex.isBazilevicWith_def`,
  `Complex.isBazilevicWith_iff`, `Complex.IsBazilevicWith.pos`,
  `Complex.IsBazilevicWith.isNormalizedAnalytic`,
  `Complex.IsBazilevicWith.isStarlikeOfOrder_zero`,
  `Complex.IsBazilevicWith.isNormalizedCaratheodory`,
  `Complex.IsBazilevicWith.dslope_ne_zero`, `Complex.IsBazilevicWith.kernel_eq_exp`,
  `Complex.IsBazilevicWith.congr`, `Complex.IsBazilevic`, `Complex.isBazilevic_def`,
  `Complex.isBazilevic_iff`, `Complex.IsBazilevic.isNormalizedAnalytic`,
  `Complex.IsBazilevic.dslope_ne_zero`, `Complex.IsBazilevic.congr`,
  `Complex.isBazilevicWith_iff_differential`,
  `Complex.IsBazilevicWith.eq_radial_principal_pow`,
  `Complex.IsBazilevicWith.eq_integral_principal_pow_of_slitPlane`,
  `Complex.IsBazilevicWith.eq_integral_principal_pow_ofReal`.

## References

* Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain
  Subclasses of Bazilevič functions*, arXiv:2109.13509 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Complex

/-! ### 1. Bazilevič integral kernel and Euler differential equation -/

section Kernel

/-- Radial Bazilevič integral kernel:
`((ϑ : ℂ) + (τ : ℂ) * I) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((ϑ : ℂ) + (τ : ℂ) * I - 1) *
p ((u : ℂ) * z) * dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ)`. -/
noncomputable def bazilevicIntegralKernel (ϑ τ : ℝ) (g p : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((ϑ : ℂ) + (τ : ℂ) * I) *
    ∫ u in (0 : ℝ)..1,
      (u : ℂ) ^ ((ϑ : ℂ) + (τ : ℂ) * I - 1) * p ((u : ℂ) * z) *
        dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ)

/-- Unapplied function-level formula for `Complex.bazilevicIntegralKernel`. -/
theorem bazilevicIntegralKernel_def (ϑ τ : ℝ) (g p : ℂ → ℂ) :
    bazilevicIntegralKernel ϑ τ g p =
      fun z ↦
        ((ϑ : ℂ) + (τ : ℂ) * I) *
          ∫ u in (0 : ℝ)..1,
            (u : ℂ) ^ ((ϑ : ℂ) + (τ : ℂ) * I - 1) * p ((u : ℂ) * z) *
              dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ) := by
  funext z; rw [bazilevicIntegralKernel]

/-- Pointwise evaluation formula for `Complex.bazilevicIntegralKernel`. -/
@[simp, grind =]
theorem bazilevicIntegralKernel_apply (ϑ τ : ℝ) (g p : ℂ → ℂ) (z : ℂ) :
    bazilevicIntegralKernel ϑ τ g p z =
      ((ϑ : ℂ) + (τ : ℂ) * I) *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ ((ϑ : ℂ) + (τ : ℂ) * I - 1) * p ((u : ℂ) * z) *
            dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ) := by
  rw [bazilevicIntegralKernel]

private lemma bazilevicParam_re {ϑ τ : ℝ} : ((ϑ : ℂ) + (τ : ℂ) * I).re = ϑ := by
  simp

private lemma bazilevicParam_ne_zero {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) :
    ((ϑ : ℂ) + (τ : ℂ) * I) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [bazilevicParam_re, zero_re] at hre
  exact hϑ.ne' hre

private lemma inv_bazilevicParam_re_pos {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) :
    0 < (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹).re := by
  rw [Complex.inv_re, bazilevicParam_re]
  exact div_pos hϑ (normSq_pos.mpr (bazilevicParam_ne_zero hϑ τ))

private lemma integral_cpow_sub_one {a : ℂ} (ha : 0 < a.re) :
    ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (a - 1) = a⁻¹ := by
  have hre : -1 < (a - 1).re := by simp only [sub_re, one_re]; linarith
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
  rw [integral_cpow (Or.inl hre), ofReal_one, one_cpow, ofReal_zero,
    show a - 1 + 1 = a by ring, zero_cpow ha0, sub_zero, one_div]

/-- At `z = 0` with `0 < ϑ`, `Complex.bazilevicIntegralKernel` evaluates to
`p 0 * dslope g 0 0 ^ (ϑ : ℂ)`. -/
theorem bazilevicIntegralKernel_zero_of_pos {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) (g p : ℂ → ℂ) :
    bazilevicIntegralKernel ϑ τ g p 0 = p 0 * dslope g 0 0 ^ (ϑ : ℂ) := by
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
  have ha_re : 0 < a.re := by simp [a, hϑ]
  have ha0 : a ≠ 0 := bazilevicParam_ne_zero hϑ τ
  rw [bazilevicIntegralKernel_apply]
  simp only [mul_zero]
  have hcongr :
      (fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * p 0 * dslope g 0 0 ^ (ϑ : ℂ)) =
        fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * (p 0 * dslope g 0 0 ^ (ϑ : ℂ)) := by
    funext u; ring
  rw [show ((ϑ : ℂ) + (τ : ℂ) * I) = a by rfl, hcongr, intervalIntegral.integral_mul_const,
    integral_cpow_sub_one ha_re, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]

/-- Normalization at the origin: if `0 < ϑ`, `deriv g 0 = 1`, and `p 0 = 1`, then
`bazilevicIntegralKernel ϑ τ g p 0 = 1`. -/
theorem bazilevicIntegralKernel_zero {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) {g p : ℂ → ℂ}
    (hg : deriv g 0 = 1) (hp : p 0 = 1) : bazilevicIntegralKernel ϑ τ g p 0 = 1 := by
  rw [bazilevicIntegralKernel_zero_of_pos hϑ τ g p, hp, dslope_same, hg, one_cpow, mul_one]

/-- Evaluation on `id` and `fun _ ↦ 1`: `bazilevicIntegralKernel ϑ τ id (fun _ ↦ 1) z = 1`
for all `0 < ϑ` and `z : ℂ`. -/
theorem bazilevicIntegralKernel_id {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) (z : ℂ) :
    bazilevicIntegralKernel ϑ τ id (fun _ ↦ 1) z = 1 := by
  have hds : ∀ w : ℂ, dslope (id : ℂ → ℂ) 0 w = 1 := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp [dslope_same]
    · rw [dslope_of_ne _ hw, slope_def_field]; simp [div_self hw]
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
  have ha_re : 0 < a.re := by simp [a, hϑ]
  have ha0 : a ≠ 0 := bazilevicParam_ne_zero hϑ τ
  rw [bazilevicIntegralKernel_apply]
  have heq :
      (fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * (1 : ℂ) * dslope (id : ℂ → ℂ) 0 ((u : ℂ) * z) ^ (ϑ : ℂ)) =
        fun u : ℝ ↦ (u : ℂ) ^ (a - 1) := by
    funext u; rw [hds, one_cpow, mul_one, mul_one]
  change a * ∫ u in (0 : ℝ)..1,
    (u : ℂ) ^ (a - 1) * (1 : ℂ) * dslope (id : ℂ → ℂ) 0 ((u : ℂ) * z) ^ (ϑ : ℂ) = 1
  rw [heq, integral_cpow_sub_one ha_re, mul_inv_cancel₀ ha0]

/-- For `g ∈ IsStarlikeOfOrder 0`, `z ↦ dslope g 0 z ^ (ϑ : ℂ)` is complex differentiable on
`Metric.ball 0 1` for every `ϑ : ℝ`. -/
theorem IsStarlikeOfOrder.differentiableOn_dslope_cpow {g : ℂ → ℂ} (hg : IsStarlikeOfOrder 0 g)
    (ϑ : ℝ) : DifferentiableOn ℂ (fun w ↦ dslope g 0 w ^ (ϑ : ℂ)) (Metric.ball 0 1) := by
  have hgA := isNormalizedHolomorphicOn_ball_iff.mp hg.1
  intro w hw
  have hds : HasDerivAt (dslope g 0) (deriv (dslope g 0) w) w :=
    (hgA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  exact (hds.cpow_const (hg.dslope_mem_slitPlane le_rfl hw)).differentiableAt.differentiableWithinAt

private lemma bazilevicIntegralKernel_eq_eulerDifferentialInverse {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ)
    {g p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ (fun w ↦ dslope g 0 w ^ (ϑ : ℂ)) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicIntegralKernel ϑ τ g p z =
      eulerDifferentialInverse (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹)
        (fun w ↦ p w * dslope g 0 w ^ (ϑ : ℂ)) z := by
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
  let h : ℂ → ℂ := fun w ↦ p w * dslope g 0 w ^ (ϑ : ℂ)
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) := hp.mul hg
  have ha0 : a ≠ 0 := bazilevicParam_ne_zero hϑ τ
  have hζ : 0 ≤ (a⁻¹).re := (inv_bazilevicParam_re_pos hϑ τ).le
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hIoc_ae : ∀ᵐ u : ℝ ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  let F : ℕ → ℝ → ℂ := fun n u ↦
    (taylorCoeffZero h n * z ^ n) * ((u : ℂ) ^ (a - 1) * (u : ℂ) ^ n)
  have hcpow_cont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (a - 1)) (Set.Ioc 0 1) := fun u hu ↦
    (((hasDerivAt_id (u : ℂ)).cpow_const (c := a - 1)
      (ofReal_mem_slitPlane.mpr hu.1)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint_F : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    have hcont : ContinuousOn (F n) (Set.Ioc 0 1) :=
      continuousOn_const.mul (hcpow_cont.mul (Complex.continuous_ofReal.pow n).continuousOn)
    have hint_rpow : Integrable (fun u : ℝ ↦ ‖taylorCoeffZero h n * z ^ n‖ * u ^ (ϑ - 1)) μ :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < ϑ - 1)).1).const_mul _
    refine hint_rpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
      (hIoc_ae.mono fun u hu ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul (a := (u : ℂ) ^ (a - 1)), norm_cpow_eq_rpow_re_of_pos hu.1,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
      show (a - 1).re = ϑ - 1 by simp [a]]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) (pow_le_one₀ hu.1.le hu.2))
      (norm_nonneg _)
  have hint_ϑ : Integrable (fun u : ℝ ↦ u ^ (ϑ - 1)) μ :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < ϑ - 1)).1
  have hsum_int : Summable (fun n : ℕ ↦ ∫ u : ℝ, ‖F n u‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_mono_ae (hint_F n).norm (hint_ϑ.const_mul _)
        (hIoc_ae.mono fun u hu ↦ by
          dsimp only [F]
          rw [norm_mul, norm_mul (a := (u : ℂ) ^ (a - 1)), norm_cpow_eq_rpow_re_of_pos hu.1,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
            show (a - 1).re = ϑ - 1 by simp [a]]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) (pow_le_one₀ hu.1.le hu.2))
            (norm_nonneg _))).trans_eq (integral_const_mul _ _))
      ((hasSum_taylorCoeffZero_mul_pow hh hz).summable.norm.mul_right _)
  have hpoint : ∀ᵐ u : ℝ ∂μ, (∑' n : ℕ, F n u) = (u : ℂ) ^ (a - 1) * h ((u : ℂ) * z) :=
    hIoc_ae.mono fun u hu ↦ by
      have hw : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)
      exact (((hasSum_taylorCoeffZero_mul_pow hh hw).mul_left ((u : ℂ) ^ (a - 1))).congr_fun
        fun n ↦ by dsimp only [F]; rw [mul_pow]; ring).tsum_eq
  have hterm : ∀ n : ℕ, ∫ u : ℝ, F n u ∂μ = (taylorCoeffZero h n * z ^ n) * (a + (n : ℂ))⁻¹ := by
    intro n
    have hae : (fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * (u : ℂ) ^ n) =ᵐ[μ]
        fun u : ℝ ↦ (u : ℂ) ^ (a + (n : ℂ) - 1) :=
      hIoc_ae.mono fun u hu ↦ by
        have hne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
        dsimp only
        rw [← Complex.cpow_natCast (u : ℂ) n, ← Complex.cpow_add _ _ hne]
        congr 1; ring
    have hre : 0 < (a + (n : ℂ)).re := by
      simp only [add_re, natCast_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, add_zero, a]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [F]
    rw [integral_const_mul, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le zero_le_one, integral_cpow_sub_one hre]
  have hs := (hasSum_integral_of_summable_integral_norm hint_F hsum_int).mul_left a
  rw [integral_congr_ae hpoint, ← intervalIntegral.integral_of_le zero_le_one] at hs
  have hker_eq :
      bazilevicIntegralKernel ϑ τ g p z =
        a * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (a - 1) * h ((u : ℂ) * z) := by
    rw [bazilevicIntegralKernel_apply]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [h, a]; ring
  rw [hker_eq]
  refine hs.unique ((hasSum_eulerDifferentialInverse hζ hh hz).congr_fun fun n ↦ ?_)
  rw [hterm n]
  have han0 : a + (n : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, natCast_re, zero_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_zero, a] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  field_simp [ha0, han0]

/-- Holomorphy of `Complex.bazilevicIntegralKernel ϑ τ g p` on `Metric.ball 0 1`. -/
theorem differentiableOn_bazilevicIntegralKernel {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) {g p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ (fun w ↦ dslope g 0 w ^ (ϑ : ℂ)) (Metric.ball 0 1)) :
    DifferentiableOn ℂ (bazilevicIntegralKernel ϑ τ g p) (Metric.ball 0 1) := by
  have hh : DifferentiableOn ℂ (fun w ↦ p w * dslope g 0 w ^ (ϑ : ℂ)) (Metric.ball 0 1) :=
    hp.mul hg
  exact (differentiableOn_eulerDifferentialInverse (inv_bazilevicParam_re_pos hϑ τ).le hh).congr
    fun _ hz ↦ bazilevicIntegralKernel_eq_eulerDifferentialInverse hϑ τ hp hg hz

/-- Complex differentiability at `z ∈ Metric.ball 0 1` for `Complex.bazilevicIntegralKernel`. -/
theorem hasDerivAt_bazilevicIntegralKernel {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) {g p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ (fun w ↦ dslope g 0 w ^ (ϑ : ℂ)) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (bazilevicIntegralKernel ϑ τ g p)
      (deriv (bazilevicIntegralKernel ϑ τ g p) z) z :=
  ((differentiableOn_bazilevicIntegralKernel hϑ τ hp hg).differentiableAt
    (isOpen_ball.mem_nhds hz)).hasDerivAt

/-- First-order Euler differential equation satisfied by `Complex.bazilevicIntegralKernel` on
`Metric.ball 0 1`:
`z * K'(z) + (ϑ + iτ) K(z) = (ϑ + iτ) p(z) dslope(g, 0)(z)^ϑ`. -/
theorem bazilevicIntegralKernel_diffEq {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) {g p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ (fun w ↦ dslope g 0 w ^ (ϑ : ℂ)) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (bazilevicIntegralKernel ϑ τ g p) z +
        ((ϑ : ℂ) + (τ : ℂ) * I) * bazilevicIntegralKernel ϑ τ g p z =
      ((ϑ : ℂ) + (τ : ℂ) * I) * p z * dslope g 0 z ^ (ϑ : ℂ) := by
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
  let h : ℂ → ℂ := fun w ↦ p w * dslope g 0 w ^ (ϑ : ℂ)
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) := hp.mul hg
  have ha0 : a ≠ 0 := bazilevicParam_ne_zero hϑ τ
  have hζ : 0 ≤ (a⁻¹).re := (inv_bazilevicParam_re_pos hϑ τ).le
  have heq : Set.EqOn (bazilevicIntegralKernel ϑ τ g p) (eulerDifferentialInverse a⁻¹ h)
      (Metric.ball 0 1) :=
    fun _ hw ↦ bazilevicIntegralKernel_eq_eulerDifferentialInverse hϑ τ hp hg hw
  have hderiv_eq : deriv (bazilevicIntegralKernel ϑ τ g p) z =
      deriv (eulerDifferentialInverse a⁻¹ h) z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hode := eulerDifferentialInverse_add_mul_deriv hζ hh hz
  rw [← heq hz, ← hderiv_eq] at hode
  have hmul := congrArg (a * ·) hode
  dsimp only [h] at hmul
  have h_lhs : a * (bazilevicIntegralKernel ϑ τ g p z +
      a⁻¹ * (z * deriv (bazilevicIntegralKernel ϑ τ g p) z)) =
      z * deriv (bazilevicIntegralKernel ϑ τ g p) z + a * bazilevicIntegralKernel ϑ τ g p z := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]; ring
  rw [h_lhs] at hmul
  exact hmul.trans (by ring)

end Kernel

/-! ### 2. Bazilevič classes $\mathcal{B}(\vartheta, \tau, g, p)$ and $\mathcal{B}$ -/

section BazilevicClasses

/-- The Bazilevič class $\mathcal{B}(\vartheta, \tau, g, p)$ on `Metric.ball (0 : ℂ) 1` with
parameters `0 < ϑ`, `τ : ℝ`, `g ∈ IsStarlikeOfOrder 0`, and `p ∈ IsNormalizedCaratheodory`. -/
def IsBazilevicWith (ϑ τ : ℝ) (g p f : ℂ → ℂ) : Prop :=
  0 < ϑ ∧
    IsNormalizedAnalytic f ∧
    IsStarlikeOfOrder 0 g ∧
    IsNormalizedCaratheodory p ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      bazilevicIntegralKernel ϑ τ g p z =
        Complex.exp (((ϑ : ℂ) + (τ : ℂ) * I) * holomorphicLogBall (dslope f 0) z)

/-- Definitional unfolding of `Complex.IsBazilevicWith`. -/
theorem isBazilevicWith_def {ϑ τ : ℝ} {g p f : ℂ → ℂ} :
    IsBazilevicWith ϑ τ g p f ↔
      0 < ϑ ∧
        IsNormalizedAnalytic f ∧
        IsStarlikeOfOrder 0 g ∧
        IsNormalizedCaratheodory p ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          bazilevicIntegralKernel ϑ τ g p z =
            Complex.exp (((ϑ : ℂ) + (τ : ℂ) * I) * holomorphicLogBall (dslope f 0) z) := by
  rw [IsBazilevicWith]

/-- Characterization of `Complex.IsBazilevicWith`. -/
@[simp, grind =]
theorem isBazilevicWith_iff {ϑ τ : ℝ} {g p f : ℂ → ℂ} :
    IsBazilevicWith ϑ τ g p f ↔
      0 < ϑ ∧
        IsNormalizedAnalytic f ∧
        IsStarlikeOfOrder 0 g ∧
        IsNormalizedCaratheodory p ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          bazilevicIntegralKernel ϑ τ g p z =
            Complex.exp (((ϑ : ℂ) + (τ : ℂ) * I) * holomorphicLogBall (dslope f 0) z) :=
  isBazilevicWith_def

/-- Parameter positivity projection `0 < ϑ` from `Complex.IsBazilevicWith`. -/
theorem IsBazilevicWith.pos {ϑ τ : ℝ} {g p f : ℂ → ℂ} (hf : IsBazilevicWith ϑ τ g p f) :
    0 < ϑ := hf.1

/-- Normalization projection `IsNormalizedAnalytic f` from `Complex.IsBazilevicWith`. -/
theorem IsBazilevicWith.isNormalizedAnalytic {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) : IsNormalizedAnalytic f := hf.2.1

/-- Starlike witness projection `IsStarlikeOfOrder 0 g` from `Complex.IsBazilevicWith`. -/
theorem IsBazilevicWith.isStarlikeOfOrder_zero {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) : IsStarlikeOfOrder 0 g := hf.2.2.1

/-- Carathéodory witness projection `IsNormalizedCaratheodory p` from `Complex.IsBazilevicWith`.
-/
theorem IsBazilevicWith.isNormalizedCaratheodory {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) : IsNormalizedCaratheodory p := hf.2.2.2.1

/-- Nonvanishing difference quotient `dslope f 0 z ≠ 0` on `Metric.ball 0 1`. -/
theorem IsBazilevicWith.dslope_ne_zero {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := hf.2.2.2.2.1 z hz

/-- Exponential kernel identity for `Complex.IsBazilevicWith`. -/
theorem IsBazilevicWith.kernel_eq_exp {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicIntegralKernel ϑ τ g p z =
      Complex.exp (((ϑ : ℂ) + (τ : ℂ) * I) * holomorphicLogBall (dslope f 0) z) :=
  hf.2.2.2.2.2 z hz

private lemma dslope_eqOn_of_eqOn {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      heq hz, heq (mem_ball_self one_pos)]

private lemma holomorphicLogBall_dslope_eqOn {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (holomorphicLogBall (dslope f₁ 0)) (holomorphicLogBall (dslope f₂ 0))
      (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_eqOn_of_eqOn heq
  rw [holomorphicLogBall_apply, holomorphicLogBall_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  rw [hd htz, (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds htz)).deriv_eq]

/-- Congruence of `Complex.IsBazilevicWith` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevicWith.congr {ϑ τ : ℝ} {g p f₁ f₂ : ℂ → ℂ} (hf : IsBazilevicWith ϑ τ g p f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBazilevicWith ϑ τ g p f₂ := by
  have hd := dslope_eqOn_of_eqOn heq
  have hl := holomorphicLogBall_dslope_eqOn heq
  exact ⟨hf.pos, hf.isNormalizedAnalytic.congr heq, hf.isStarlikeOfOrder_zero,
    hf.isNormalizedCaratheodory,
    fun z hz ↦ by rw [← hd hz]; exact hf.dslope_ne_zero hz,
    fun z hz ↦ by rw [← hl hz]; exact hf.kernel_eq_exp hz⟩

/-- The Bazilevič class $\mathcal{B}$ on `Metric.ball (0 : ℂ) 1`. -/
def IsBazilevic (f : ℂ → ℂ) : Prop :=
  ∃ (ϑ τ : ℝ) (g p : ℂ → ℂ), IsBazilevicWith ϑ τ g p f

/-- Definitional unfolding of `Complex.IsBazilevic`. -/
theorem isBazilevic_def {f : ℂ → ℂ} :
    IsBazilevic f ↔ ∃ (ϑ τ : ℝ) (g p : ℂ → ℂ), IsBazilevicWith ϑ τ g p f := by
  rw [IsBazilevic]

/-- Characterization of `Complex.IsBazilevic`. -/
@[simp, grind =]
theorem isBazilevic_iff {f : ℂ → ℂ} :
    IsBazilevic f ↔ ∃ (ϑ τ : ℝ) (g p : ℂ → ℂ), IsBazilevicWith ϑ τ g p f := isBazilevic_def

/-- Every function in `Complex.IsBazilevic` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsBazilevic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsBazilevic f) :
    IsNormalizedAnalytic f := by
  obtain ⟨_, _, _, _, hf'⟩ := hf; exact hf'.isNormalizedAnalytic

/-- Every function in `Complex.IsBazilevic` has nonvanishing `dslope f 0` on `Metric.ball 0 1`. -/
theorem IsBazilevic.dslope_ne_zero {f : ℂ → ℂ} (hf : IsBazilevic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  obtain ⟨_, _, _, _, hf'⟩ := hf; exact hf'.dslope_ne_zero hz

/-- Congruence of `Complex.IsBazilevic` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsBazilevic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBazilevic f₂ := by
  obtain ⟨ϑ, τ, g, p, hf'⟩ := hf
  exact ⟨ϑ, τ, g, p, hf'.congr heq⟩

/-- **Pommerenke differential characterization of Bazilevič functions.**
`IsBazilevicWith ϑ τ g p f` holds if and only if `0 < ϑ`, `f ∈ IsNormalizedAnalytic`,
`g ∈ IsStarlikeOfOrder 0`, `p ∈ IsNormalizedCaratheodory`, `dslope f 0` is zero-free on
`Metric.ball 0 1`, and for all `z ∈ Metric.ball 0 1`:
`logDerivNormalized f z * exp ((ϑ + iτ) * holomorphicLogBall (dslope f 0) z) =
p z * dslope g 0 z ^ (ϑ : ℂ)`. -/
theorem isBazilevicWith_iff_differential {ϑ τ : ℝ} {g p f : ℂ → ℂ} :
    IsBazilevicWith ϑ τ g p f ↔
      0 < ϑ ∧
        IsNormalizedAnalytic f ∧
        IsStarlikeOfOrder 0 g ∧
        IsNormalizedCaratheodory p ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          logDerivNormalized f z *
              Complex.exp (((ϑ : ℂ) + (τ : ℂ) * I) * holomorphicLogBall (dslope f 0) z) =
            p z * dslope g 0 z ^ (ϑ : ℂ) := by
  constructor
  · rintro ⟨hϑ, hfA, hg, hp, hne, hker⟩
    refine ⟨hϑ, hfA, hg, hp, hne, fun z hz ↦ ?_⟩
    let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
    have ha0 : a ≠ 0 := bazilevicParam_ne_zero hϑ τ
    let Q : ℂ → ℂ := fun w ↦ Complex.exp (a * holomorphicLogBall (dslope f 0) w)
    have hL_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (holomorphicLogBall (dslope f 0))
        (deriv (dslope f 0) w / dslope f 0 w) w := fun w hw ↦
      hasDerivAt_holomorphicLogBall hfA.differentiableOn_dslope hne hw
    have hQ_deriv : HasDerivAt Q (a * (deriv (dslope f 0) z / dslope f 0 z) * Q z) z := by
      have h1 := ((hL_deriv z hz).const_mul a).cexp
      refine h1.congr_deriv ?_
      dsimp only [Q]; ring
    have hQ_ode : z * deriv Q z + a * Q z = a * logDerivNormalized f z * Q z := by
      rw [hQ_deriv.deriv, logDerivNormalized_def]
      field_simp [hne z hz]
      ring
    have heq : Set.EqOn (bazilevicIntegralKernel ϑ τ g p) Q (Metric.ball 0 1) :=
      fun _ hw ↦ hker _ hw
    have hK_deriv : deriv (bazilevicIntegralKernel ϑ τ g p) z = deriv Q z :=
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
      (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
    have hdeq := bazilevicIntegralKernel_diffEq hϑ τ hp_diff
      (hg.differentiableOn_dslope_cpow ϑ) hz
    rw [hK_deriv, heq hz] at hdeq
    change z * deriv Q z + a * Q z = a * p z * dslope g 0 z ^ (ϑ : ℂ) at hdeq
    rw [hQ_ode] at hdeq
    have hmul : a * (logDerivNormalized f z * Q z) = a * (p z * dslope g 0 z ^ (ϑ : ℂ)) := by
      linear_combination hdeq
    exact mul_left_cancel₀ ha0 hmul
  · rintro ⟨hϑ, hfA, hg, hp, hne, hdiff⟩
    refine ⟨hϑ, hfA, hg, hp, hne, fun z hz ↦ ?_⟩
    let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
    have ha0 : a ≠ 0 := bazilevicParam_ne_zero hϑ τ
    let Q : ℂ → ℂ := fun w ↦ Complex.exp (a * holomorphicLogBall (dslope f 0) w)
    let h : ℂ → ℂ := fun w ↦ p w * dslope g 0 w ^ (ϑ : ℂ)
    have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
      ((differentiableOn_holomorphicLogBall hfA.differentiableOn_dslope hne).const_mul a).cexp
    have hQ_ode : ∀ w ∈ Metric.ball (0 : ℂ) 1, Q w + a⁻¹ * (w * deriv Q w) = h w := fun w hw ↦ by
      have hL_deriv : HasDerivAt (holomorphicLogBall (dslope f 0))
          (deriv (dslope f 0) w / dslope f 0 w) w :=
        hasDerivAt_holomorphicLogBall hfA.differentiableOn_dslope hne hw
      have hQ_deriv : HasDerivAt Q (a * (deriv (dslope f 0) w / dslope f 0 w) * Q w) w :=
        (((hL_deriv.const_mul a).cexp).congr_deriv (by dsimp only [Q]; ring))
      rw [hQ_deriv.deriv]
      have hLHS : Q w + a⁻¹ * (w * (a * (deriv (dslope f 0) w / dslope f 0 w) * Q w)) =
          logDerivNormalized f w * Q w := by
        rw [logDerivNormalized_def]
        field_simp [ha0, hne w hw]
      rw [hLHS]
      exact hdiff w hw
    have hEq := eqOn_eulerDifferentialInverse_of_eq (inv_bazilevicParam_re_pos hϑ τ).le
      hQ_diff hQ_ode hz
    have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
      (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
    have hK := bazilevicIntegralKernel_eq_eulerDifferentialInverse hϑ τ
      hp_diff (hg.differentiableOn_dslope_cpow ϑ) hz
    exact hK.trans hEq.symm

/-- Recovery of the radial principal-power formula
`f z = z * bazilevicIntegralKernel ϑ τ g p z ^ (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹)` whenever the
exponent imaginary part lies in `(-π, π]`. -/
theorem IsBazilevicWith.eq_radial_principal_pow {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (him : (((ϑ : ℂ) + (τ : ℂ) * I) * holomorphicLogBall (dslope f 0) z).im ∈
      Set.Ioc (-Real.pi) Real.pi) :
    f z = z * bazilevicIntegralKernel ϑ τ g p z ^ (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹) := by
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
  have ha0 : a ≠ 0 := bazilevicParam_ne_zero hf.pos τ
  have hker := hf.kernel_eq_exp hz
  have hlog : Complex.log (bazilevicIntegralKernel ϑ τ g p z) =
      a * holomorphicLogBall (dslope f 0) z := by
    rw [hker]
    exact Complex.log_exp him.1 him.2
  have hne : bazilevicIntegralKernel ϑ τ g p z ≠ 0 := by
    rw [hker]; exact Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero hne, hlog, mul_assoc,
    show holomorphicLogBall (dslope f 0) z * a⁻¹ = a⁻¹ * holomorphicLogBall (dslope f 0) z by
      ring, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul,
    exp_holomorphicLogBall hf.isNormalizedAnalytic.differentiableOn_dslope
      hf.isNormalizedAnalytic.dslope_zero hf.2.2.2.2.1 hz,
    ← hf.isNormalizedAnalytic.eq_mul_dslope z]

private lemma cpow_mul_of_arg_add_mem_Ioc {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (harg : w₁.arg + w₂.arg ∈ Set.Ioc (-Real.pi) Real.pi) (s : ℂ) :
    (w₁ * w₂) ^ s = w₁ ^ s * w₂ ^ s := by
  have hlog : Complex.log (w₁ * w₂) = Complex.log w₁ + Complex.log w₂ := by
    have hexp : Complex.exp (Complex.log w₁ + Complex.log w₂) = w₁ * w₂ := by
      rw [Complex.exp_add, Complex.exp_log hw₁, Complex.exp_log hw₂]
    rw [← hexp]
    exact Complex.log_exp (by simpa [Complex.log_im] using harg.1)
      (by simpa [Complex.log_im] using harg.2)
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw₁ hw₂), hlog, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hw₁, ← Complex.cpow_def_of_ne_zero hw₂]

/-- Recovery of the classical Bazilevič principal-power contour formula on `Metric.ball 0 1 ∩
Complex.slitPlane` when the radial arguments lie in the principal branch sheet `(-π, π]`. -/
theorem IsBazilevicWith.eq_integral_principal_pow_of_slitPlane {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz_slit : z ∈ Complex.slitPlane)
    (harg_g : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      z.arg + (dslope g 0 ((u : ℂ) * z)).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (him : (((ϑ : ℂ) + (τ : ℂ) * I) *
      (Complex.log z + holomorphicLogBall (dslope f 0) z)).im ∈ Set.Ioc (-Real.pi) Real.pi) :
    f z = (((ϑ : ℂ) + (τ : ℂ) * I) * ∫ u in (0 : ℝ)..1,
      p ((u : ℂ) * z) * g ((u : ℂ) * z) ^ (ϑ : ℂ) *
        ((u : ℂ) * z) ^ ((τ : ℂ) * I - 1) * z) ^ (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹) := by
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I
  have ha0 : a ≠ 0 := bazilevicParam_ne_zero hf.pos τ
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have heq_Ioc : Set.EqOn
      (fun u : ℝ ↦ p ((u : ℂ) * z) * g ((u : ℂ) * z) ^ (ϑ : ℂ) *
        ((u : ℂ) * z) ^ ((τ : ℂ) * I - 1) * z)
      (fun u : ℝ ↦ z ^ a * ((u : ℂ) ^ (a - 1) * p ((u : ℂ) * z) *
        dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ)))
      (Set.Ioc 0 1) := by
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    have huz0 : (u : ℂ) * z ≠ 0 := mul_ne_zero hu0 hz0
    have huz_ball : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)
    have hds_ne : dslope g 0 ((u : ℂ) * z) ≠ 0 :=
      Complex.slitPlane_ne_zero (hf.isStarlikeOfOrder_zero.dslope_mem_slitPlane le_rfl huz_ball)
    have huz_arg : ((u : ℂ) * z).arg = z.arg := Complex.arg_ofReal_mul hu.1 z
    have hg_eq : g ((u : ℂ) * z) = ((u : ℂ) * z) * dslope g 0 ((u : ℂ) * z) :=
      (isNormalizedHolomorphicOn_ball_iff.mp hf.isStarlikeOfOrder_zero.1).eq_mul_dslope _
    dsimp only
    rw [hg_eq, cpow_mul_of_arg_add_mem_Ioc huz0 hds_ne (by rw [huz_arg]; exact harg_g u hu)]
    have hpow_uz : ((u : ℂ) * z) ^ (ϑ : ℂ) * ((u : ℂ) * z) ^ ((τ : ℂ) * I - 1) =
        ((u : ℂ) * z) ^ (a - 1) := by
      rw [← Complex.cpow_add _ _ huz0]
      congr 1; dsimp only [a]; ring
    have huz_split : ((u : ℂ) * z) ^ (a - 1) = (u : ℂ) ^ (a - 1) * z ^ (a - 1) :=
      cpow_mul_of_arg_add_mem_Ioc hu0 hz0
        (by rw [Complex.arg_ofReal_of_nonneg hu.1.le, zero_add]
            exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩) (a - 1)
    have hza : z ^ (a - 1) * z = z ^ a := by
      conv_lhs => arg 2; rw [← Complex.cpow_one z]
      rw [← Complex.cpow_add _ _ hz0]
      congr 1; ring
    calc p ((u : ℂ) * z) * (((u : ℂ) * z) ^ (ϑ : ℂ) * dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ)) *
          ((u : ℂ) * z) ^ ((τ : ℂ) * I - 1) * z
        = p ((u : ℂ) * z) * (((u : ℂ) * z) ^ (ϑ : ℂ) * ((u : ℂ) * z) ^ ((τ : ℂ) * I - 1)) *
            z * dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ) := by ring
      _ = p ((u : ℂ) * z) * ((u : ℂ) ^ (a - 1) * (z ^ (a - 1) * z)) *
            dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ) := by rw [hpow_uz, huz_split]; ring
      _ = z ^ a * ((u : ℂ) ^ (a - 1) * p ((u : ℂ) * z) *
            dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ)) := by rw [hza]; ring
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc heq_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_eq :
      a * (z ^ a * ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ (a - 1) * p ((u : ℂ) * z) * dslope g 0 ((u : ℂ) * z) ^ (ϑ : ℂ)) =
      z ^ a * bazilevicIntegralKernel ϑ τ g p z := by
    rw [bazilevicIntegralKernel_apply]
    dsimp only [a]; ring
  rw [hint_eq, hf.kernel_eq_exp hz, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add,
    mul_comm (Complex.log z) a, ← mul_add]
  have hexp_ne : Complex.exp (a * (Complex.log z + holomorphicLogBall (dslope f 0) z)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero hexp_ne, Complex.log_exp him.1 him.2, mul_assoc,
    show (Complex.log z + holomorphicLogBall (dslope f 0) z) * a⁻¹ =
      a⁻¹ * (Complex.log z + holomorphicLogBall (dslope f 0) z) by ring,
    ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, Complex.exp_add, Complex.exp_log hz0,
    exp_holomorphicLogBall hf.isNormalizedAnalytic.differentiableOn_dslope
      hf.isNormalizedAnalytic.dslope_zero hf.2.2.2.2.1 hz,
    ← hf.isNormalizedAnalytic.eq_mul_dslope z]

/-- Positive-real specialization of `IsBazilevicWith.eq_integral_principal_pow_of_slitPlane`:
for `x ∈ Ioo (0 : ℝ) 1`, `x.arg = 0`, so the starlike argument hypothesis holds automatically. -/
theorem IsBazilevicWith.eq_integral_principal_pow_ofReal {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (him : (((ϑ : ℂ) + (τ : ℂ) * I) *
      (Complex.log (x : ℂ) + holomorphicLogBall (dslope f 0) (x : ℂ))).im ∈
        Set.Ioc (-Real.pi) Real.pi) :
    f (x : ℂ) = (((ϑ : ℂ) + (τ : ℂ) * I) * ∫ u in (0 : ℝ)..1,
      p ((u : ℂ) * (x : ℂ)) * g ((u : ℂ) * (x : ℂ)) ^ (ϑ : ℂ) *
        ((u : ℂ) * (x : ℂ)) ^ ((τ : ℂ) * I - 1) * (x : ℂ)) ^ (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹) :=
  hf.eq_integral_principal_pow_of_slitPlane
    (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2)
    (Complex.ofReal_mem_slitPlane.mpr hx.1)
    (fun u _ ↦ by
      rw [Complex.arg_ofReal_of_nonneg hx.1.le, zero_add]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩)
    him

end BazilevicClasses

end Complex
