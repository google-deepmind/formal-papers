module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Path
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.TietzeExtension
import PaperLib.Geometry.StrebelDessinModuli.KoebeArea
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Normed.Field.Inversion

/-!
# Radial Mollifiers, Exterior Conformal Kernels, and Mergelyan Neighborhood Holomorphization

Analytical core of Mergelyan's polynomial approximation theorem following Rudin's proof:
1. Radial $C^1$ polynomial mollifier (`Complex.mergelyanMollifier`, `Complex.mergelyanMollify`)
   with unit mass, conjugate Wirtinger bounds, and exact preservation inside `interior K`.
2. Simple polygonal arcs in unbounded complementary components and Rudin's exterior conformal
   Garabedian--Mergelyan kernel (`Complex.exists_mergelyan_exterior_kernel`) via Riemann mapping,
   Bieberbach ($|a_2| \le 2$), and Koebe $1/4$.
3. Cauchy--Pompeiu neighborhood holomorphization
   (`Complex.exists_differentiableOn_open_nhds_norm_sub_lt` and
   `Complex.exists_differentiableOn_open_nhds_norm_sub_lt_of_isConnected_compl`).

## Main declarations

* `Complex.mergelyanMollifier`, `Complex.mergelyanMollifier_def`,
  `Complex.contDiff_mergelyanMollifier`, `Complex.hasCompactSupport_mergelyanMollifier`,
  `Complex.integral_mergelyanMollifier`, `Complex.mergelyanMollify`, `Complex.mergelyanMollify_def`,
  `Complex.contDiff_mergelyanMollify`, `Complex.hasCompactSupport_mergelyanMollify`,
  `Complex.norm_mergelyanMollify_sub_le`, `Complex.norm_conjWirtingerDeriv_mergelyanMollify_le`,
  `Complex.mergelyanMollify_eq_of_differentiableOn`,
  `Complex.notMem_tsupport_conjWirtingerDeriv_mergelyanMollify`.
* `Complex.exists_mergelyan_exterior_kernel`, `Complex.exists_mergelyan_exterior_kernel_witness`.
* `Complex.exists_differentiableOn_open_nhds_norm_sub_lt`,
  `Complex.exists_differentiableOn_open_nhds_norm_sub_lt_of_isConnected_compl`.

## References

* Łukasz Pańkowski, *Joint universality of the Riemann zeta-function with arbitrary real shift
  parameters*, arXiv:2610.41600 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Convolution Real

namespace Complex

/-! ### 1. Radial $C^1$ polynomial mollifier -/

/-- The univariate $C^1$ cutoff profile $t \mapsto (\max(0, 1 - t))^2$. -/
private def radialProfile (t : ℝ) : ℝ := (max 0 (1 - t)) ^ 2

private lemma radialProfile_eq_of_lt {t : ℝ} (ht : t < 1) : radialProfile t = (1 - t) ^ 2 := by
  simp only [radialProfile, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t)]

private lemma radialProfile_eq_zero_of_le {t : ℝ} (ht : 1 ≤ t) : radialProfile t = 0 := by
  simp only [radialProfile, max_eq_left (by linarith : 1 - t ≤ 0), zero_pow two_ne_zero]

private lemma hasDerivAt_radialProfile (t : ℝ) :
    HasDerivAt radialProfile (-2 * max 0 (1 - t)) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert h1.pow 2 using 1; ring
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t)]
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun _ hs ↦ radialProfile_eq_of_lt hs)
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun s ↦ ?_) (by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    rw [radialProfile_eq_zero_of_le le_rfl, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hs : s < 0
    · rw [radialProfile_eq_of_lt (by linarith), show 1 - (1 + s) = -s by ring, neg_sq,
        abs_of_nonneg (sq_nonneg s), ← sq_abs s, sq, ← mul_assoc,
        inv_mul_cancel₀ (abs_pos.mpr hs.ne).ne', one_mul]
    · push Not at hs
      rw [radialProfile_eq_zero_of_le (by linarith), abs_zero, mul_zero]; exact abs_nonneg s
  · rw [max_eq_left (by linarith : 1 - t ≤ 0), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ radialProfile_eq_zero_of_le hs.le)

private lemma contDiff_radialProfile : ContDiff ℝ 1 radialProfile := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_radialProfile t).differentiableAt, ?_⟩
  rw [show deriv radialProfile = fun t ↦ -2 * max 0 (1 - t) from
    funext fun t ↦ (hasDerivAt_radialProfile t).deriv]
  fun_prop

/-- The explicit radial $C^1$ polynomial mollifier
`z ↦ (3 / (π * δ ^ 2)) * (max 0 (1 - ‖z‖ ^ 2 / δ ^ 2)) ^ 2` supported in `closedBall 0 δ`. -/
noncomputable def mergelyanMollifier (δ : ℝ) (z : ℂ) : ℝ :=
  (3 / (π * δ ^ 2)) * radialProfile (‖z‖ ^ 2 / δ ^ 2)

/-- Defining formula for `Complex.mergelyanMollifier`. -/
theorem mergelyanMollifier_def (δ : ℝ) (z : ℂ) :
    mergelyanMollifier δ z = (3 / (π * δ ^ 2)) * (max 0 (1 - ‖z‖ ^ 2 / δ ^ 2)) ^ 2 := by rfl

/-- `Complex.mergelyanMollifier` is nonnegative everywhere. -/
theorem mergelyanMollifier_nonneg (δ : ℝ) (z : ℂ) : 0 ≤ mergelyanMollifier δ z := by
  rw [mergelyanMollifier_def]; have := Real.pi_pos; positivity

/-- `Complex.mergelyanMollifier` is even. -/
@[simp]
theorem mergelyanMollifier_neg (δ : ℝ) (z : ℂ) :
    mergelyanMollifier δ (-z) = mergelyanMollifier δ z := by simp [mergelyanMollifier_def]

/-- `Complex.mergelyanMollifier` vanishes outside `ball 0 δ` for `0 < δ`. -/
theorem mergelyanMollifier_eq_zero_of_le_norm {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ ‖z‖) :
    mergelyanMollifier δ z = 0 := by
  rw [mergelyanMollifier, radialProfile_eq_zero_of_le
    ((one_le_div (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hδ.le hz 2)), mul_zero]

/-- Value of `Complex.mergelyanMollifier` at the origin. -/
@[simp]
theorem mergelyanMollifier_zero (δ : ℝ) :
    mergelyanMollifier δ 0 = 3 / (π * δ ^ 2) := by simp [mergelyanMollifier_def]

/-- Non-vacuity witness: `mergelyanMollifier 1` is strictly positive at `0` and vanishes at `1`. -/
theorem mergelyanMollifier_one_witness :
    0 < mergelyanMollifier 1 0 ∧ mergelyanMollifier 1 1 = 0 :=
  ⟨by rw [mergelyanMollifier_zero]; positivity,
    mergelyanMollifier_eq_zero_of_le_norm one_pos (by simp)⟩

private lemma norm_sq_complex_eq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 :=
  funext fun w ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma hasFDerivAt_norm_sq_complex (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  rw [norm_sq_complex_eq]
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa [mul_comm] using (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    simpa [mul_comm] using (Complex.imCLM.hasFDerivAt (x := z)).pow 2
  exact hre.add him

/-- `Complex.mergelyanMollifier δ` is continuously real differentiable ($C^1$) on `ℂ`. -/
theorem contDiff_mergelyanMollifier (δ : ℝ) : ContDiff ℝ 1 (mergelyanMollifier δ) :=
  contDiff_const.mul (contDiff_radialProfile.comp
    ((norm_sq_complex_eq ▸ ((Complex.reCLM.contDiff).pow 2).add ((Complex.imCLM.contDiff).pow 2))
      |>.div_const (δ ^ 2)))

/-- `Complex.mergelyanMollifier δ` has compact support contained in `closedBall 0 δ`. -/
theorem hasCompactSupport_mergelyanMollifier {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (mergelyanMollifier δ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun _ hz ↦
    mergelyanMollifier_eq_zero_of_le_norm hδ (not_le.mp (mem_closedBall_zero_iff.not.mp hz)).le

private lemma norm_complexPolarCoord_symm {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖Complex.polarCoord.symm (r, θ)‖ = r := by
  rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    show (Real.cos θ : ℂ) + Real.sin θ * I = Complex.exp (θ * I) by rw [Complex.exp_mul_I]; simp,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integral_polar_radial (g : ℝ → ℝ) :
    (∫ z : ℂ, g ‖z‖) = 2 * π * ∫ r in Ioi (0 : ℝ), r * g r := by
  have hsimp : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • g ‖Complex.polarCoord.symm p‖ = (p.1 * g p.1) * (1 : ℝ) := fun ⟨r, θ⟩ ⟨hr, _⟩ ↦ by
    rw [norm_complexPolarCoord_symm hr θ, smul_eq_mul, mul_one]
  rw [← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hsimp,
    polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r ↦ r * g r) (g := fun _ ↦ (1 : ℝ)),
    setIntegral_const, Measure.real_def, Real.volume_Ioo, show π - -π = 2 * π by ring,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one, mul_comm]

private lemma setIntegral_Ioi_eq_intervalIntegral {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ r : ℝ, δ < r → f r = 0) :
    (∫ r in Ioi (0 : ℝ), f r) = ∫ r in (0 : ℝ)..δ, f r := by
  rw [intervalIntegral.integral_of_le hδ.le, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1; funext r
  by_cases hr0 : 0 < r
  · by_cases hrδ : r ≤ δ
    · simp [hr0, hrδ]
    · push Not at hrδ; simp [hr0, not_le.mpr hrδ, hf r hrδ]
  · simp [hr0]

/-- `Complex.mergelyanMollifier δ` has unit planar integral for every `δ > 0`. -/
theorem integral_mergelyanMollifier {δ : ℝ} (hδ : 0 < δ) :
    (∫ z : ℂ, mergelyanMollifier δ z) = 1 := by
  let g : ℝ → ℝ := fun r ↦ (3 / (π * δ ^ 2)) * radialProfile (r ^ 2 / δ ^ 2)
  change (∫ z : ℂ, g ‖z‖) = 1
  rw [integral_polar_radial g, setIntegral_Ioi_eq_intervalIntegral hδ fun r hr ↦ by
    simp [g, radialProfile_eq_zero_of_le
      ((one_le_div (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hδ.le hr.le 2))]]
  have hcongr : EqOn (fun r ↦ r * g r)
      (fun r ↦ (3 / (π * δ ^ 2)) * (r - 2 * r ^ 3 / δ ^ 2 + r ^ 5 / δ ^ 4)) (Set.uIcc 0 δ) := by
    intro r hr; rw [Set.uIcc_of_le hδ.le] at hr
    have hlt : r ^ 2 / δ ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hr.1 hr.2 2)
    simp only [g, radialProfile, max_eq_right (sub_nonneg.mpr hlt)]
    field_simp [hδ.ne']; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hprim : ∀ r : ℝ, HasDerivAt
      (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 4 / (2 * δ ^ 2) + t ^ 6 / (6 * δ ^ 4))
      (r - 2 * r ^ 3 / δ ^ 2 + r ^ 5 / δ ^ 4) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) r r := by
      convert (hasDerivAt_pow 2 r).div_const 2 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / (2 * δ ^ 2)) (2 * r ^ 3 / δ ^ 2) r := by
      convert (hasDerivAt_pow 4 r).div_const (2 * δ ^ 2) using 1; field_simp [hδ.ne']; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 6 / (6 * δ ^ 4)) (r ^ 5 / δ ^ 4) r := by
      convert (hasDerivAt_pow 6 r).div_const (6 * δ ^ 4) using 1; field_simp [hδ.ne']; ring
    exact (h1.sub h2).add h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hprim r)
    ((by fun_prop : Continuous fun r : ℝ ↦ r - 2 * r ^ 3 / δ ^ 2 + r ^ 5 / δ ^ 4).intervalIntegrable
      0 δ)]
  field_simp [Real.pi_ne_zero, hδ.ne']; ring

private lemma hasFDerivAt_mergelyanMollifier (δ : ℝ) (z : ℂ) :
    HasFDerivAt (mergelyanMollifier δ)
      (((3 / (π * δ ^ 2)) * (-2 * max 0 (1 - ‖z‖ ^ 2 / δ ^ 2)) / δ ^ 2) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2 / δ ^ 2)
      ((δ ^ 2)⁻¹ • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_norm_sq_complex z).const_mul (δ ^ 2)⁻¹
  refine (((hasDerivAt_radialProfile (‖z‖ ^ 2 / δ ^ 2)).comp_hasFDerivAt z h1).const_mul
    (3 / (π * δ ^ 2))).congr_fderiv ?_
  rw [smul_smul, smul_smul]; congr 1

/-- Explicit formula for the conjugate Wirtinger derivative of `mergelyanMollifier δ`. -/
theorem conjWirtingerDeriv_mergelyanMollifier_apply_one (δ : ℝ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) z 1 =
      ((-(6 / (π * δ ^ 4) * max 0 (1 - ‖z‖ ^ 2 / δ ^ 2)) : ℝ) : ℂ) * z := by
  have hfd : HasFDerivAt (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) _ z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_mergelyanMollifier δ z)
  rw [TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofRealCLM_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofNat, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofNat, Complex.re_ofNat,
      Complex.im_ofNat]; ring

private lemma integral_conjWirtingerDeriv_mergelyanMollifier (δ : ℝ) :
    (∫ z : ℂ, TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) z 1) = 0 := by
  let g : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) z 1
  have hneg : ∀ z : ℂ, g (-z) = -g z := fun z ↦ by
    simp only [g, conjWirtingerDeriv_mergelyanMollifier_apply_one, norm_neg, mul_neg]
  have heq : (∫ z : ℂ, g z) = -(∫ z : ℂ, g z) :=
    (integral_neg_eq_self g volume).symm.trans (by simp_rw [hneg]; exact integral_neg g)
  exact (mul_eq_zero.mp (by linear_combination heq : (2 : ℂ) * (∫ z : ℂ, g z) = 0)).resolve_left
    two_ne_zero

/-- Exact $L^1$ norm of `bar∂ (mergelyanMollifier δ)`: equals `8 / (5 * δ)` for `0 < δ`. -/
theorem integral_norm_conjWirtingerDeriv_mergelyanMollifier {δ : ℝ} (hδ : 0 < δ) :
    (∫ z : ℂ, ‖TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) z 1‖) =
      8 / (5 * δ) := by
  let g : ℝ → ℝ := fun r ↦ (6 / (π * δ ^ 4)) * max 0 (1 - r ^ 2 / δ ^ 2) * r
  have hrew : ∀ z : ℂ,
      ‖TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) z 1‖ = g ‖z‖ := by
    intro z
    rw [conjWirtingerDeriv_mergelyanMollifier_apply_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  simp_rw [hrew]
  rw [integral_polar_radial g, setIntegral_Ioi_eq_intervalIntegral hδ fun r hr ↦ by
    have hle : 1 ≤ r ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hδ.le hr.le 2)
    simp [g, max_eq_left (by linarith : 1 - r ^ 2 / δ ^ 2 ≤ 0)]]
  have hcongr : EqOn (fun r ↦ r * g r)
      (fun r ↦ (6 / (π * δ ^ 4)) * (r ^ 2 - r ^ 4 / δ ^ 2)) (Set.uIcc (0 : ℝ) δ) := by
    intro r hr; rw [Set.uIcc_of_le hδ.le] at hr
    have hlt : r ^ 2 / δ ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hr.1 hr.2 2)
    simp only [g, max_eq_right (sub_nonneg.mpr hlt)]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hprim : ∀ r : ℝ, HasDerivAt
      (fun t : ℝ ↦ t ^ 3 / 3 - t ^ 5 / (5 * δ ^ 2)) (r ^ 2 - r ^ 4 / δ ^ 2) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (r ^ 2) r := by
      convert (hasDerivAt_pow 3 r).div_const 3 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / (5 * δ ^ 2)) (r ^ 4 / δ ^ 2) r := by
      convert (hasDerivAt_pow 5 r).div_const (5 * δ ^ 2) using 1; field_simp [hδ.ne']; ring
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hprim r)
    ((by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 - r ^ 4 / δ ^ 2).intervalIntegrable 0 δ)]
  field_simp [Real.pi_ne_zero, hδ.ne']; ring

/-- Planar mollification of `F : ℂ → ℂ` against `Complex.mergelyanMollifier δ`. -/
noncomputable def mergelyanMollify (δ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w : ℂ, (mergelyanMollifier δ w : ℂ) * F (z - w)

/-- Defining integral formula for `Complex.mergelyanMollify`. -/
theorem mergelyanMollify_def (δ : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    mergelyanMollify δ F z = ∫ w : ℂ, (mergelyanMollifier δ w : ℂ) * F (z - w) := by rfl

private lemma mergelyanMollify_eq_convolution (δ : ℝ) (F : ℂ → ℂ) :
    mergelyanMollify δ F =
      (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ)) ⋆[ContinuousLinearMap.lsmul ℝ ℂ] F :=
  funext fun _ ↦ by
    simp only [mergelyanMollify_def, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- The mollification `mergelyanMollify δ F` of a continuous function is $C^1$ on `ℂ`. -/
theorem contDiff_mergelyanMollify {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (hF : Continuous F) :
    ContDiff ℝ 1 (mergelyanMollify δ F) := by
  rw [mergelyanMollify_eq_convolution]
  exact ((hasCompactSupport_mergelyanMollifier hδ).comp_left Complex.ofReal_zero)
    |>.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℂ)
      (Complex.ofRealCLM.contDiff.comp (contDiff_mergelyanMollifier δ)) hF.locallyIntegrable

/-- The mollification `mergelyanMollify δ F` of a compactly supported function has compact
support. -/
theorem hasCompactSupport_mergelyanMollify {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ}
    (hFc : HasCompactSupport F) : HasCompactSupport (mergelyanMollify δ F) := by
  rw [mergelyanMollify_eq_convolution]
  exact ((hasCompactSupport_mergelyanMollifier hδ).comp_left Complex.ofReal_zero).convolution
    (ContinuousLinearMap.lsmul ℝ ℂ) hFc

/-- Uniform approximation error of `mergelyanMollify δ F` controlled by the $\delta$-oscillation of
`F`. -/
theorem norm_mergelyanMollify_sub_le {δ ω : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (hF : Continuous F)
    (hω : ∀ z w : ℂ, dist z w ≤ δ → ‖F z - F w‖ ≤ ω) (z : ℂ) :
    ‖mergelyanMollify δ F z - F z‖ ≤ ω := by
  have hφc : Continuous (mergelyanMollifier δ) := (contDiff_mergelyanMollifier δ).continuous
  have hφcs : HasCompactSupport (mergelyanMollifier δ) := hasCompactSupport_mergelyanMollifier hδ
  have hφint : Integrable (mergelyanMollifier δ) := hφc.integrable_of_hasCompactSupport hφcs
  have hφc' : Continuous fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ) :=
    Complex.continuous_ofReal.comp hφc
  have hφcs' : HasCompactSupport fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ) :=
    hφcs.comp_left Complex.ofReal_zero
  have hint1 : Integrable fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ) * F (z - w) :=
    (hφc'.mul (hF.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hφcs'.mul_right
  have hint2 : Integrable fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ) * F z :=
    (hφc'.mul continuous_const).integrable_of_hasCompactSupport hφcs'.mul_right
  have hFz : (∫ w : ℂ, (mergelyanMollifier δ w : ℂ) * F z) = F z := by
    have hcoe : (∫ w : ℂ, (mergelyanMollifier δ w : ℂ)) =
        Complex.ofReal (∫ w : ℂ, mergelyanMollifier δ w) :=
      Complex.ofRealCLM.integral_comp_comm hφint
    rw [integral_mul_const, hcoe, integral_mergelyanMollifier hδ]; simp
  rw [mergelyanMollify_def, ← hFz, ← integral_sub hint1 hint2]
  have hpt : ∀ w : ℂ,
      ‖(mergelyanMollifier δ w : ℂ) * F (z - w) - (mergelyanMollifier δ w : ℂ) * F z‖ ≤
        mergelyanMollifier δ w * ω := fun w ↦ by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mergelyanMollifier_nonneg δ w)]
    by_cases hw : ‖w‖ ≤ δ
    · exact mul_le_mul_of_nonneg_left (hω (z - w) z (by simpa [dist_eq_norm] using hw))
        (mergelyanMollifier_nonneg δ w)
    · rw [mergelyanMollifier_eq_zero_of_le_norm hδ (le_of_not_ge hw), zero_mul, zero_mul]
  calc ‖∫ w : ℂ, ((mergelyanMollifier δ w : ℂ) * F (z - w) - (mergelyanMollifier δ w : ℂ) * F z)‖
      ≤ ∫ w : ℂ, mergelyanMollifier δ w * ω :=
        norm_integral_le_of_norm_le (hφint.mul_const ω) (.of_forall hpt)
    _ = (∫ w : ℂ, mergelyanMollifier δ w) * ω := integral_mul_const _ _
    _ = ω := by rw [integral_mergelyanMollifier hδ, one_mul]

/-- Conjugate Wirtinger derivative estimate for `mergelyanMollify δ F`: bounded by `2 * ω / δ`. -/
theorem norm_conjWirtingerDeriv_mergelyanMollify_le {δ ω : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ}
    (hF : Continuous F) (hω : ∀ z w : ℂ, dist z w ≤ δ → ‖F z - F w‖ ≤ ω) (z : ℂ) :
    ‖TauCeti.conjWirtingerDeriv (mergelyanMollify δ F) z 1‖ ≤ 2 * ω / δ := by
  have hω0 : 0 ≤ ω := by simpa using hω 0 0 (by simpa using hδ.le)
  let φ : ℂ → ℂ := fun w ↦ (mergelyanMollifier δ w : ℂ)
  have hφd : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (contDiff_mergelyanMollifier δ)
  have hφcs : HasCompactSupport φ :=
    (hasCompactSupport_mergelyanMollifier hδ).comp_left Complex.ofReal_zero
  have hfd := hφcs.hasFDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℂ) hφd
    hF.locallyIntegrable z
  have hfd' : HasFDerivAt (mergelyanMollify δ F)
      ((fderiv ℝ φ ⋆[(ContinuousLinearMap.lsmul ℝ ℂ).precompL ℂ] F) z) z := by
    rwa [← mergelyanMollify_eq_convolution] at hfd
  have hint_df : Integrable fun w : ℂ ↦
      ((ContinuousLinearMap.lsmul ℝ ℂ).precompL ℂ) (fderiv ℝ φ w) (F (z - w)) := by
    have hcont : Continuous fun w : ℂ ↦
        ((ContinuousLinearMap.lsmul ℝ ℂ).precompL ℂ) (fderiv ℝ φ w) (F (z - w)) := by
      have h1 : Continuous (fderiv ℝ φ) := hφd.continuous_fderiv one_ne_zero
      have h2 : Continuous fun w : ℂ ↦ F (z - w) := hF.comp (continuous_const.sub continuous_id)
      exact ((ContinuousLinearMap.lsmul ℝ ℂ).precompL ℂ).continuous₂.comp (h1.prodMk h2)
    have hcs : HasCompactSupport fun w : ℂ ↦
        ((ContinuousLinearMap.lsmul ℝ ℂ).precompL ℂ) (fderiv ℝ φ w) (F (z - w)) :=
      (hφcs.fderiv ℝ).mono fun _ hw h0 ↦ by simp [h0] at hw
    exact hcont.integrable_of_hasCompactSupport hcs
  have hbar_eq : TauCeti.conjWirtingerDeriv (mergelyanMollify δ F) z 1 =
      ∫ w : ℂ, TauCeti.conjWirtingerDeriv φ w 1 * F (z - w) := by
    rw [TauCeti.conjWirtingerDeriv_apply, hfd'.fderiv]
    simp only [convolution_def, smul_eq_mul, mul_one]
    rw [ContinuousLinearMap.integral_apply hint_df, ContinuousLinearMap.integral_apply hint_df]
    have hlin : ∀ v : ℂ, (∫ w : ℂ,
        ((ContinuousLinearMap.lsmul ℝ ℂ).precompL ℂ) (fderiv ℝ φ w) (F (z - w)) v) =
        ∫ w : ℂ, fderiv ℝ φ w v * F (z - w) := fun _ ↦ by simp
    rw [hlin 1, hlin I, ← integral_const_mul, ← integral_add, ← integral_const_mul]
    · congr 1; funext w
      rw [TauCeti.conjWirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one]; ring
    · exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hint_df).congr
        (.of_forall fun _ ↦ by simp)
    · exact (((ContinuousLinearMap.apply ℝ ℂ I).integrable_comp hint_df).congr
        (.of_forall fun _ ↦ by simp)).const_mul I
  have hbar_cont : Continuous fun w : ℂ ↦ TauCeti.conjWirtingerDeriv φ w 1 := by
    rw [show (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv φ w 1) =
      fun w : ℂ ↦ ((-(6 / (π * δ ^ 4) * max 0 (1 - ‖w‖ ^ 2 / δ ^ 2)) : ℝ) : ℂ) * w from
      funext (conjWirtingerDeriv_mergelyanMollifier_apply_one δ)]
    fun_prop
  have hbar_zero : ∀ w : ℂ, δ ≤ ‖w‖ → TauCeti.conjWirtingerDeriv φ w 1 = 0 := fun w hw ↦ by
    rw [conjWirtingerDeriv_mergelyanMollifier_apply_one]
    have hle : 1 ≤ ‖w‖ ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hδ.le hw 2)
    simp [max_eq_left (by linarith : 1 - ‖w‖ ^ 2 / δ ^ 2 ≤ 0)]
  have hbar_cs : HasCompactSupport fun w : ℂ ↦ TauCeti.conjWirtingerDeriv φ w 1 :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun w hw ↦
      hbar_zero w (not_le.mp (mem_closedBall_zero_iff.not.mp hw)).le
  have hintA : Integrable fun w : ℂ ↦ TauCeti.conjWirtingerDeriv φ w 1 * F (z - w) :=
    (hbar_cont.mul (hF.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hbar_cs.mul_right
  have hintB : Integrable fun w : ℂ ↦ TauCeti.conjWirtingerDeriv φ w 1 * F z :=
    (hbar_cont.mul continuous_const).integrable_of_hasCompactSupport hbar_cs.mul_right
  have hzero : (∫ w : ℂ, TauCeti.conjWirtingerDeriv φ w 1 * F z) = 0 := by
    rw [integral_mul_const, integral_conjWirtingerDeriv_mergelyanMollifier δ, zero_mul]
  rw [hbar_eq, ← sub_zero (∫ w : ℂ, _), ← hzero, ← integral_sub hintA hintB]
  have hpt : ∀ w : ℂ,
      ‖TauCeti.conjWirtingerDeriv φ w 1 * F (z - w) - TauCeti.conjWirtingerDeriv φ w 1 * F z‖ ≤
        ‖TauCeti.conjWirtingerDeriv φ w 1‖ * ω := fun w ↦ by
    rw [← mul_sub, norm_mul]
    by_cases hw : ‖w‖ ≤ δ
    · exact mul_le_mul_of_nonneg_left (hω (z - w) z (by simpa [dist_eq_norm] using hw))
        (norm_nonneg _)
    · simp [hbar_zero w (le_of_not_ge hw)]
  calc ‖∫ w : ℂ, (TauCeti.conjWirtingerDeriv φ w 1 * F (z - w) -
          TauCeti.conjWirtingerDeriv φ w 1 * F z)‖
      ≤ ∫ w : ℂ, ‖TauCeti.conjWirtingerDeriv φ w 1‖ * ω :=
        norm_integral_le_of_norm_le
          ((hbar_cont.norm.integrable_of_hasCompactSupport hbar_cs.norm).mul_const ω)
          (.of_forall hpt)
    _ = (∫ w : ℂ, ‖TauCeti.conjWirtingerDeriv φ w 1‖) * ω := integral_mul_const _ _
    _ = 8 / (5 * δ) * ω := by rw [integral_norm_conjWirtingerDeriv_mergelyanMollifier hδ]
    _ ≤ 2 * ω / δ := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hδ]; nlinarith

/-- Exact preservation: if `F` is holomorphic on `interior K` and `closedBall z δ ⊆ interior K`,
then `mergelyanMollify δ F z = F z`. -/
theorem mergelyanMollify_eq_of_differentiableOn {δ : ℝ} (hδ : 0 < δ) {K : Set ℂ} {F : ℂ → ℂ}
    (hF : Continuous F) (hFd : DifferentiableOn ℂ F (interior K)) {z : ℂ}
    (hz : closedBall z δ ⊆ interior K) :
    mergelyanMollify δ F z = F z := by
  rw [mergelyanMollify_def]
  have heven : (∫ w : ℂ, (mergelyanMollifier δ w : ℂ) * F (z - w)) =
      ∫ w : ℂ, (mergelyanMollifier δ w : ℂ) * F (z + w) := by
    rw [← integral_neg_eq_self (fun w : ℂ ↦ (mergelyanMollifier δ w : ℂ) * F (z - w)) volume]
    congr 1; funext w; simp [sub_neg_eq_add]
  rw [heven, ← Complex.integral_comp_polarCoord_symm]
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • ((mergelyanMollifier δ (Complex.polarCoord.symm p) : ℂ) *
        F (z + Complex.polarCoord.symm p)))
      (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hp : Continuous fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ) := by
      rw [show (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) from
        funext Complex.polarCoord_symm_apply]
      fun_prop
    have hcont : Continuous fun p : ℝ × ℝ ↦
        p.1 • ((mergelyanMollifier δ (Complex.polarCoord.symm p) : ℂ) *
          F (z + Complex.polarCoord.symm p)) :=
      continuous_fst.smul
        ((Complex.continuous_ofReal.comp ((contDiff_mergelyanMollifier δ).continuous.comp hp)).mul
          (hF.comp (continuous_const.add hp)))
    let box : Set (ℝ × ℝ) := Icc (0 : ℝ) δ ×ˢ Icc (-π) π
    have hmeas1 : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :=
      measurableSet_Ioi.prod measurableSet_Ioo
    have hbox : Integrable (box.indicator fun p : ℝ × ℝ ↦
        p.1 • ((mergelyanMollifier δ (Complex.polarCoord.symm p) : ℂ) *
          F (z + Complex.polarCoord.symm p))) (volume.prod volume) :=
      (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    rw [← integrable_indicator_iff hmeas1]
    refine hbox.mono (hcont.aestronglyMeasurable.indicator hmeas1) (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π
    · rw [Set.indicator_of_mem hp]
      by_cases hle : p.1 ≤ δ
      · rw [Set.indicator_of_mem (show p ∈ box from ⟨⟨hp.1.le, hle⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)]
      · push Not at hle
        rw [mergelyanMollifier_eq_zero_of_le_norm hδ
          (by rw [norm_complexPolarCoord_symm hp.1 p.2]; exact hle.le)]
        simp
    · simp [hp]
  rw [polarCoord_target, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
  let g : ℝ → ℝ := fun r ↦ (3 / (π * δ ^ 2)) * radialProfile (r ^ 2 / δ ^ 2)
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in Ioo (-π) π, r • ((mergelyanMollifier δ (Complex.polarCoord.symm (r, θ)) : ℂ) *
        F (z + Complex.polarCoord.symm (r, θ)))) = (2 * π * (r * g r)) • F z := by
    intro r hr0
    have hcongr : ∀ θ : ℝ,
        r • ((mergelyanMollifier δ (Complex.polarCoord.symm (r, θ)) : ℂ) *
          F (z + Complex.polarCoord.symm (r, θ))) = ((r * g r : ℝ) : ℂ) * F (circleMap z r θ) :=
      fun θ ↦ by
        rw [mergelyanMollifier, norm_complexPolarCoord_symm hr0 θ, ← Complex.coe_smul,
          smul_eq_mul, ← mul_assoc]
        congr 1
        · change (r : ℂ) * ((g r : ℝ) : ℂ) = ((r * g r : ℝ) : ℂ); push_cast; rfl
        · congr 1; rw [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]; simp
    simp_rw [hcongr]; rw [integral_const_mul]
    by_cases hrδ : r ≤ δ
    · have hper : Function.Periodic (fun θ : ℝ ↦ F (circleMap z r θ)) (2 * π) := fun θ ↦ by
        simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
      have hshift := hper.intervalIntegral_add_eq (-π) 0
      rw [show (-π : ℝ) + 2 * π = π by ring, zero_add] at hshift
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift]
      have havg : Real.circleAverage F z r = F z :=
        circleAverage_of_differentiable_on_off_countable countable_empty hF.continuousOn
          fun w hw ↦ by
            rw [abs_of_pos hr0, sdiff_empty] at hw
            exact hFd.differentiableAt
              (isOpen_interior.mem_nhds (hz (ball_subset_closedBall (ball_subset_ball hrδ hw))))
      rw [Real.circleAverage_def, Complex.real_smul] at havg
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      rw [← havg, Complex.real_smul, ← mul_assoc, ← mul_assoc]
      congr 1; push_cast; field_simp [h2pi]
    · push Not at hrδ
      simp [show g r = 0 by
        simp [g, radialProfile_eq_zero_of_le
          ((one_le_div (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hδ.le hrδ.le 2))]]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_smul_const,
    show (∫ r in Ioi (0 : ℝ), 2 * π * (r * g r)) = 1 by
      rw [integral_const_mul, ← integral_polar_radial g]; exact integral_mergelyanMollifier hδ,
    one_smul]

/-- If `F` is holomorphic on `interior K` and `closedBall z δ ⊆ interior K`, then `z` lies outside
`tsupport (fun w ↦ TauCeti.conjWirtingerDeriv (mergelyanMollify δ F) w 1)`. -/
theorem notMem_tsupport_conjWirtingerDeriv_mergelyanMollify {δ : ℝ} (hδ : 0 < δ) {K : Set ℂ}
    {F : ℂ → ℂ} (hF : Continuous F) (hFd : DifferentiableOn ℂ F (interior K)) {z : ℂ}
    (hz : closedBall z δ ⊆ interior K) :
    z ∉ tsupport (fun w ↦ TauCeti.conjWirtingerDeriv (mergelyanMollify δ F) w 1) := by
  obtain ⟨η, hη, hthick⟩ :=
    (isCompact_closedBall z δ).exists_cthickening_subset_open isOpen_interior hz
  have hsub : ∀ w ∈ ball z η, closedBall w δ ⊆ interior K := fun w hw u hu ↦
    hthick (Metric.mem_cthickening_of_dist_le u (u - w + z) η (closedBall z δ)
      (by rw [mem_closedBall, dist_eq_norm, show u - w + z - z = u - w by ring]
          simpa [dist_eq_norm] using mem_closedBall.mp hu)
      (by rw [dist_eq_norm, show u - (u - w + z) = w - z by ring, ← dist_eq_norm]
          exact (mem_ball.mp hw).le))
  rw [notMem_tsupport_iff_eventuallyEq]
  refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hη)) fun w hw ↦ ?_
  have hdw : DifferentiableAt ℂ (mergelyanMollify δ F) w :=
    (hFd.differentiableAt (isOpen_interior.mem_nhds (hsub w hw (mem_closedBall_self hδ.le))))
      |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦
        mergelyanMollify_eq_of_differentiableOn hδ hF hFd (hsub u hu))
  exact (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
    (hdw.restrictScalars ℝ)).mp hdw

/-! ### 2. Simple polygonal arcs in unbounded complementary components -/

private noncomputable def segmentPath (a b : ℂ) : Path a b where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma segmentPath_injective {a b : ℂ} (hab : a ≠ b) :
    Function.Injective (segmentPath a b) := fun s t hst ↦ by
  ext
  have h1 : ((s : ℝ) - (t : ℝ)) • (b - a) = 0 := by
    change (1 - (s : ℝ)) • a + (s : ℝ) • b = (1 - (t : ℝ)) • a + (t : ℝ) • b at hst
    simp only [Complex.real_smul] at hst ⊢; push_cast at hst ⊢; linear_combination hst
  linarith [(smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab.symm)]

private lemma range_segmentPath (a b : ℂ) : range (segmentPath a b) = segment ℝ a b := by
  ext z
  simp only [mem_range, segment_eq_image, mem_image, mem_Icc, segmentPath, Path.coe_mk_mk]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨t.val, ⟨t.property.1, t.property.2⟩, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩

private noncomputable def subPathFrom {a b : ℂ} (γ : Path a b) (t₁ : ℝ) :
    Path (γ.extend t₁) b where
  toFun s := γ.extend (t₁ + (s : ℝ) * (1 - t₁))
  continuous_toFun := γ.continuous_extend.comp (by fun_prop)
  source' := by simp
  target' := by simp [show t₁ + (1 - t₁) = 1 by ring]

private lemma subPathFrom_injective {a b : ℂ} {γ : Path a b} (hγ : Function.Injective γ)
    {t₁ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ < 1) : Function.Injective (subPathFrom γ t₁) := by
  intro s₁ s₂ heq
  have hm : ∀ s : unitInterval, t₁ + (s : ℝ) * (1 - t₁) ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨by nlinarith [s.property.1, ht₁1], by nlinarith [s.property.2, ht₁1]⟩
  change γ.extend (t₁ + (s₁ : ℝ) * (1 - t₁)) = γ.extend (t₁ + (s₂ : ℝ) * (1 - t₁)) at heq
  rw [γ.extend_apply (hm s₁), γ.extend_apply (hm s₂)] at heq
  have hval := congrArg Subtype.val (hγ heq)
  ext; nlinarith [sub_pos.mpr ht₁1]

private noncomputable def subPathTo {a b : ℂ} (γ : Path a b) (τ : ℝ) :
    Path a (γ.extend τ) where
  toFun s := γ.extend ((s : ℝ) * τ)
  continuous_toFun := γ.continuous_extend.comp (by fun_prop)
  source' := by simp
  target' := by simp

private lemma subPathTo_injective {a b : ℂ} {γ : Path a b} (hγ : Function.Injective γ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : Function.Injective (subPathTo γ τ) := by
  intro s₁ s₂ heq
  have hm : ∀ s : unitInterval, (s : ℝ) * τ ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨mul_nonneg s.property.1 hτ0.le, by nlinarith [s.property.2, hτ0, hτ1]⟩
  change γ.extend ((s₁ : ℝ) * τ) = γ.extend ((s₂ : ℝ) * τ) at heq
  rw [γ.extend_apply (hm s₁), γ.extend_apply (hm s₂)] at heq
  have hval := congrArg Subtype.val (hγ heq)
  ext; nlinarith

private lemma exists_injective_path_of_polygonal {C : Set ℂ} :
    ∀ {n : ℕ} (v : Fin (n + 1) → ℂ), v 0 ≠ v (Fin.last n) →
      (∀ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) ⊆ C) →
      ∃ γ : Path (v 0) (v (Fin.last n)), Function.Injective γ ∧ range γ ⊆ C
  | 0, _, hne, _ => absurd rfl hne
  | n + 1, v, hne, hseg => by
    let a := v 0
    let q := v (Fin.last (n + 1))
    let S₀ : Set ℂ := segment ℝ a (v 1)
    have hS₀ : S₀ ⊆ C := hseg 0
    by_cases hv1 : v 1 = q
    · exact ⟨segmentPath a q, segmentPath_injective hne,
        by rw [range_segmentPath]; simpa [S₀, hv1] using hS₀⟩
    · obtain ⟨γ₀', hγ'inj0, hγ'C0⟩ := exists_injective_path_of_polygonal
        (fun i : Fin (n + 1) ↦ v i.succ) hv1 (fun i ↦ hseg i.succ)
      let γ' : Path (v 1) q :=
        γ₀'.cast (congrArg v Fin.succ_zero_eq_one).symm (congrArg v (Fin.succ_last n)).symm
      have hγ'inj : Function.Injective γ' := fun _ _ h ↦ hγ'inj0 h
      have hγ'C : range γ' ⊆ C := fun _ ⟨s, hs⟩ ↦ hs ▸ hγ'C0 (mem_range_self s)
      let T : Set ℝ := Icc 0 1 ∩ γ'.extend ⁻¹' S₀
      have hS₀_closed : IsClosed S₀ := by
        rw [show S₀ = range (segmentPath a (v 1)) from (range_segmentPath a (v 1)).symm]
        exact (isCompact_range (segmentPath a (v 1)).continuous).isClosed
      have hTclosed : IsClosed T := isClosed_Icc.inter (hS₀_closed.preimage γ'.continuous_extend)
      have hTne : T.Nonempty :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [S₀] using right_mem_segment ℝ a (v 1)⟩
      have hTbdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
      let t₁ : ℝ := sSup T
      have ht₁ : t₁ ∈ T := hTclosed.csSup_mem hTne hTbdd
      let p : ℂ := γ'.extend t₁
      have hgt_notMem : ∀ t ∈ Ioc t₁ 1, γ'.extend t ∉ S₀ := fun t ht hmem ↦
        not_lt.mpr (le_csSup hTbdd ⟨⟨ht₁.1.1.trans ht.1.le, ht.2⟩, hmem⟩) ht.1
      by_cases hpa : p = a
      · have ht₁1 : t₁ < 1 := lt_of_le_of_ne ht₁.1.2 fun h1 ↦
          hne (hpa.symm.trans (by simp [p, h1] : p = q))
        refine ⟨(subPathFrom γ' t₁).cast hpa.symm rfl,
          fun _ _ h ↦ subPathFrom_injective hγ'inj ht₁.1.1 ht₁1 h,
          fun _ ⟨s, hs⟩ ↦ hs ▸ hγ'C (γ'.extend_range ▸ mem_range_self _)⟩
      · by_cases ht₁1 : t₁ = 1
        · have hpq : q = p := by simp [p, ht₁1]
          exact ⟨segmentPath a q, segmentPath_injective hne, by
            rw [range_segmentPath]
            exact ((convex_segment a (v 1)).segment_subset
              (left_mem_segment ℝ a (v 1)) (hpq ▸ ht₁.2)).trans hS₀⟩
        · have ht₁lt : t₁ < 1 := lt_of_le_of_ne ht₁.1.2 ht₁1
          let σ : Path a p := segmentPath a p
          let τ : Path p q := subPathFrom γ' t₁
          have hσS₀ : range σ ⊆ S₀ := by
            rw [range_segmentPath]
            exact (convex_segment a (v 1)).segment_subset (left_mem_segment ℝ a (v 1)) ht₁.2
          have hσinj : Function.Injective σ := segmentPath_injective (Ne.symm hpa)
          have hτinj : Function.Injective τ := subPathFrom_injective hγ'inj ht₁.1.1 ht₁lt
          refine ⟨σ.trans τ, fun s₁ s₂ h ↦ ?_, fun _ ⟨s, hs⟩ ↦ ?_⟩
          · simp only [Path.trans_apply] at h
            split_ifs at h with h1 h2 h2
            · have := congrArg Subtype.val (hσinj h); ext; linarith
            · exact absurd (h ▸ hσS₀ (mem_range_self _)) (hgt_notMem _
                ⟨by nlinarith [sub_pos.mpr ht₁lt], by nlinarith [s₂.property.2, sub_pos.mpr ht₁lt]⟩)
            · exact absurd (h.symm ▸ hσS₀ (mem_range_self _)) (hgt_notMem _
                ⟨by nlinarith [sub_pos.mpr ht₁lt], by nlinarith [s₁.property.2, sub_pos.mpr ht₁lt]⟩)
            · have := congrArg Subtype.val (hτinj h); ext; linarith
          · rw [← hs, Path.trans_apply]; split_ifs
            · exact hS₀ (hσS₀ (mem_range_self _))
            · exact hγ'C (γ'.extend_range ▸ mem_range_self _)

private lemma exists_injective_path_of_isOpen_isConnected {C : Set ℂ} (hCo : IsOpen C)
    (hCc : IsConnected C) {a q : ℂ} (ha : a ∈ C) (hq : q ∈ C) (haq : a ≠ q) :
    ∃ γ : Path a q, Function.Injective γ ∧ range γ ⊆ C := by
  let P : Set ℂ := {x ∈ C | ∃ (n : ℕ) (v : Fin (n + 1) → ℂ),
    v 0 = a ∧ v (Fin.last n) = x ∧ ∀ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) ⊆ C}
  have hstep : ∀ {x y : ℂ}, x ∈ P → y ∈ C → segment ℝ x y ⊆ C → y ∈ P := by
    rintro x y ⟨_, n, v, hv0, hvn, hvseg⟩ hyC hxy
    refine ⟨hyC, n + 1, Fin.snoc v y, by simpa [Fin.snoc_castSucc] using hv0, by simp, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hvn]; exact hxy
    · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]; exact hvseg j
  have hP_open : IsOpen P := Metric.isOpen_iff.mpr fun x hx ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCo x hx.1
    exact ⟨r, hr, fun y hy ↦ hstep hx (hball hy)
      (((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hball)⟩
  have hQ_open : IsOpen (C \ P) := Metric.isOpen_iff.mpr fun x ⟨hxC, hxP⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCo x hxC
    exact ⟨r, hr, fun y hy ↦ ⟨hball hy, fun hyP ↦ hxP (hstep hyP hxC
      (((convex_ball x r).segment_subset hy (mem_ball_self hr)).trans hball))⟩⟩
  have haP : a ∈ P := ⟨ha, 0, fun _ ↦ a, rfl, rfl, fun i ↦ i.elim0⟩
  have hCsub : C ⊆ P := by
    by_contra hnot
    obtain ⟨x, hxC, hxP⟩ := Set.not_subset.mp hnot
    obtain ⟨_, -, hzP, -, hzP'⟩ := hCc.isPreconnected P (C \ P) hP_open hQ_open
      (fun z hz ↦ by by_cases hzP : z ∈ P <;> [exact Or.inl hzP; exact Or.inr ⟨hz, hzP⟩])
      ⟨a, ha, haP⟩ ⟨x, hxC, hxC, hxP⟩
    exact hzP' hzP
  obtain ⟨_, n, v, hv0, hvn, hvseg⟩ := hCsub hq
  obtain ⟨γ, hγinj, hγC⟩ := exists_injective_path_of_polygonal v (by rwa [hv0, hvn]) hvseg
  exact ⟨γ.cast hv0.symm hvn.symm, fun _ _ h ↦ hγinj h, fun _ ⟨t, ht⟩ ↦ ht ▸ hγC (mem_range_self t)⟩

private lemma exists_simple_arc_in_compl_of_filledHull_eq_self {K : Set ℂ} (hK : IsCompact K)
    (hfill : TauCeti.filledHull K = K) {ζ₀ a : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (ha : a ∈ Kᶜ) (ha_ball : a ∈ closedBall ζ₀ δ) :
    ∃ (b : ℂ) (γ : Path a b), Function.Injective γ ∧ b ∈ sphere ζ₀ (2 * δ) ∧
      range γ ⊆ Kᶜ ∧ range γ ⊆ closedBall ζ₀ (2 * δ) := by
  let C : Set ℂ := connectedComponentIn Kᶜ a
  have hCub : ¬ Bornology.IsBounded C := fun hb ↦ ha (hfill ▸ TauCeti.mem_filledHull_iff.mpr hb)
  obtain ⟨q, hqC, hq_out⟩ := Set.not_subset.mp fun hsub ↦
    hCub ((isBounded_closedBall (x := ζ₀) (r := 2 * δ)).subset hsub)
  rw [mem_closedBall, not_le] at hq_out
  have haq : a ≠ q := fun h ↦ by have := mem_closedBall.mp ha_ball; rw [h] at this; linarith
  obtain ⟨γ, hγinj, hγC⟩ := exists_injective_path_of_isOpen_isConnected
    hK.isClosed.isOpen_compl.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr ha)
    (mem_connectedComponentIn ha) hqC haq
  let U : Set ℝ := Icc 0 1 ∩ {t : ℝ | 2 * δ ≤ dist (γ.extend t) ζ₀}
  have hUclosed : IsClosed U := isClosed_Icc.inter
    (isClosed_le continuous_const (γ.continuous_extend.dist continuous_const))
  have hUne : U.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hq_out.le⟩
  have hUbdd : BddBelow U := ⟨0, fun _ ht ↦ ht.1.1⟩
  let τ : ℝ := sInf U
  have hτ : τ ∈ U := hUclosed.csInf_mem hUne hUbdd
  have hτpos : 0 < τ := lt_of_le_of_ne hτ.1.1 fun h0 ↦ by
    have h2 := hτ.2
    rw [mem_ofPred_eq, ← h0, Path.extend_zero] at h2
    linarith [mem_closedBall.mp ha_ball]
  have hτeq : dist (γ.extend τ) ζ₀ = 2 * δ := by
    refine le_antisymm ?_ hτ.2
    by_contra hlt; push Not at hlt
    obtain ⟨η, hη, hη_gt⟩ := Metric.continuousAt_iff.mp
      (γ.continuous_extend.dist continuous_const).continuousAt
      (dist (γ.extend τ) ζ₀ - 2 * δ) (sub_pos.mpr hlt)
    let s : ℝ := max 0 (τ - η / 2)
    have hs_lt : s < τ := max_lt hτpos (by linarith)
    have hdist : dist s τ < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right (0 : ℝ) (τ - η / 2)]
    have hdiff := abs_lt.mp (Real.dist_eq _ _ ▸ hη_gt hdist)
    exact not_lt.mpr (csInf_le hUbdd ⟨⟨le_max_left _ _, hs_lt.le.trans hτ.1.2⟩,
      show 2 * δ ≤ dist (γ.extend s) ζ₀ by linarith⟩) hs_lt
  refine ⟨γ.extend τ, subPathTo γ τ, subPathTo_injective hγinj hτpos hτ.1.2, mem_sphere.mpr hτeq,
    fun _ ⟨s, hs⟩ ↦ hs ▸ connectedComponentIn_subset Kᶜ a (hγC (γ.extend_range ▸ mem_range_self _)),
    fun _ ⟨s, hs⟩ ↦ ?_⟩
  rw [← hs, mem_closedBall]
  by_cases hs1 : (s : ℝ) = 1
  · simpa [subPathTo, hs1] using hτeq.le
  · have hs_lt : (s : ℝ) * τ < τ := by nlinarith [lt_of_le_of_ne s.property.2 hs1]
    by_contra hgt; push Not at hgt
    exact not_lt.mpr (csInf_le hUbdd ⟨⟨mul_nonneg s.property.1 hτpos.le, hs_lt.le.trans hτ.1.2⟩,
        hgt.le⟩)
      hs_lt

/-! ### 3. Exterior conformal Garabedian--Mergelyan kernel -/

/-- **Exterior conformal Garabedian--Mergelyan kernel (Rudin, Lemma 20.2).**
For any simple arc `E = range γ ⊆ closedBall ζ₀ (2 * δ)` connecting `a ∈ closedBall ζ₀ δ` to
`b ∈ sphere ζ₀ (2 * δ)`, there exist a holomorphic function `f` on `Eᶜ` and a complex shift `β₀`
such that `Q(z, ζ) = f z + (ζ - a + β₀) * f z ^ 2` satisfies the uniform `O(δ⁻¹)` bound on `Eᶜ`
and far-field `O(δ² |z - ζ|⁻³)` cancellation against `(z - ζ)⁻¹` for `ζ ∈ ball ζ₀ δ`. -/
theorem exists_mergelyan_exterior_kernel {ζ₀ a b : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (γ : Path a b) (hγ : Function.Injective γ) (ha : a ∈ closedBall ζ₀ δ)
    (hb : b ∈ sphere ζ₀ (2 * δ)) (hE : range γ ⊆ closedBall ζ₀ (2 * δ)) :
    ∃ (f : ℂ → ℂ) (β₀ : ℂ),
      DifferentiableOn ℂ f (range γ)ᶜ ∧
      (∀ z ∈ (range γ)ᶜ, ‖f z‖ ≤ 4 / δ) ∧
      ‖β₀‖ ≤ 6 * δ ∧
      (∀ z ∈ (range γ)ᶜ, ∀ ζ ∈ ball ζ₀ δ,
        ‖f z + (ζ - a + β₀) * f z ^ 2‖ ≤ 132 / δ) ∧
      (∀ z, 5 * δ ≤ ‖z - ζ₀‖ → ∀ ζ ∈ ball ζ₀ δ,
        ‖f z + (ζ - a + β₀) * f z ^ 2 - (z - ζ)⁻¹‖ ≤ 28728 * δ ^ 2 / ‖z - ζ‖ ^ 3) := by
  let E : Set ℂ := range γ
  have hEc_comp : IsCompact E := isCompact_range γ.continuous
  have hEc_open : IsOpen Eᶜ := hEc_comp.isClosed.isOpen_compl
  have haE : a ∈ E := ⟨0, γ.source⟩
  have hbE : b ∈ E := ⟨1, γ.target⟩
  have ha_le : ‖a - ζ₀‖ ≤ δ := by simpa [dist_eq_norm] using mem_closedBall.mp ha
  have hba_ge : δ ≤ ‖b - a‖ := by
    have h2 : ‖b - ζ₀‖ = 2 * δ := by simpa [dist_eq_norm] using mem_sphere.mp hb
    have htri : ‖b - ζ₀‖ ≤ ‖b - a‖ + ‖a - ζ₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (b - a) (a - ζ₀)
    linarith
  have hba_ne : b - a ≠ 0 := fun h ↦ by rw [h, norm_zero] at hba_ge; linarith
  have hEa3 : ∀ z ∈ E, ‖z - a‖ ≤ 3 * δ := fun z hz ↦ by
    have h1 : ‖z - ζ₀‖ ≤ 2 * δ := by simpa [dist_eq_norm] using mem_closedBall.mp (hE hz)
    calc ‖z - a‖ = ‖(z - ζ₀) - (a - ζ₀)‖ := by ring_nf
      _ ≤ ‖z - ζ₀‖ + ‖a - ζ₀‖ := norm_sub_le _ _
      _ ≤ 3 * δ := by linarith
  -- Inverted simply connected domain `U = {0} ∪ {(z - a)⁻¹ | z ∉ E}`
  let U : Set ℂ := insert 0 ((fun z : ℂ ↦ (z - a)⁻¹) '' Eᶜ)
  have hU_open : IsOpen U :=
    TauCeti.isOpen_insert_zero_image_inv_sub hEc_open (by simpa using hEc_comp.isBounded)
  have h0U : (0 : ℂ) ∈ U := mem_insert 0 _
  have hV_conn : IsConnected ((fun z : ℂ ↦ (z - a)⁻¹) '' Eᶜ) :=
    (γ.isConnected_compl_range_of_injective hγ).image _
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
        have hza : z = a := sub_eq_zero.mp h0; exact hz (hza ▸ haE))
  have hEc_unb : ¬ Bornology.IsBounded Eᶜ := fun hb' ↦
    NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self E) ▸ hEc_comp.isBounded.union hb')
  have hU_conn : IsConnected U := ⟨⟨0, h0U⟩,
    hV_conn.isPreconnected.subset_closure (subset_insert 0 _)
      (by rw [TauCeti.closure_image_inv_sub hEc_unb]
          exact insert_subset_insert (image_mono subset_closure))⟩
  have hwb_not : (b - a)⁻¹ ∉ U := by
    rintro (h0 | ⟨z, hz, heq⟩)
    · exact inv_ne_zero hba_ne h0
    · exact hz ((by linear_combination inv_injective heq : z = b) ▸ hbE)
  have hU_compl_eq : Uᶜ = (fun z : ℂ ↦ (z - a)⁻¹) '' (γ.extend '' Ioc 0 1) := by
    ext w
    simp only [U, mem_compl_iff, mem_insert_iff, not_or, mem_image]
    constructor
    · rintro ⟨hw0, hnot⟩
      have hwE : a + w⁻¹ ∈ E := by_contra fun hnotE ↦ hnot ⟨a + w⁻¹, hnotE, by simp⟩
      obtain ⟨t, ht⟩ := hwE
      have ht0 : (t : ℝ) ≠ 0 := fun h0 ↦ inv_ne_zero hw0 <| by
        have ht0' : t = 0 := Subtype.ext h0
        have : a + w⁻¹ = a := by rw [← ht, ht0', γ.source]
        linear_combination this
      refine ⟨a + w⁻¹, ⟨t.val, ⟨lt_of_le_of_ne t.property.1 ht0.symm, t.property.2⟩, ?_⟩, by simp⟩
      rwa [γ.extend_apply ⟨t.property.1, t.property.2⟩]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hne : γ.extend t - a ≠ 0 := fun h0 ↦ by
        have h1 : γ.extend t = γ.extend 0 := by rw [Path.extend_zero]; exact sub_eq_zero.mp h0
        rw [γ.extend_apply ⟨ht.1.le, ht.2⟩, γ.extend_apply ⟨le_rfl, zero_le_one⟩] at h1
        exact ht.1.ne' (congrArg Subtype.val (hγ h1))
      refine ⟨inv_ne_zero hne, fun ⟨z', hz', heq⟩ ↦ ?_⟩
      have hmem : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
      exact hz' ((by linear_combination inv_injective heq : z' = γ.extend t) ▸ hmem)
  have hU_fill : TauCeti.filledHull U ⊆ U := by
    have ha_notC : a ∉ γ.extend '' Ioc (0 : ℝ) 1 := by
      rintro ⟨t, ht, hta⟩
      rw [γ.extend_apply ⟨ht.1.le, ht.2⟩] at hta
      exact ht.1.ne' (congrArg Subtype.val (hγ (hta.trans γ.source.symm)))
    have ha_clC : a ∈ closure (γ.extend '' Ioc (0 : ℝ) 1) := by
      have h0 : γ.extend 0 ∈ closure (γ.extend '' Ioc (0 : ℝ) 1) :=
        mem_closure_image γ.continuous_extend.continuousAt
          (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
      rwa [Path.extend_zero] at h0
    have hUc_pre : IsPreconnected Uᶜ := by
      rw [hU_compl_eq]
      exact (isPreconnected_Ioc.image _ γ.continuous_extend.continuousOn).image _
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          have hza : z = a := sub_eq_zero.mp h0; exact ha_notC (hza ▸ hz))
    exact (TauCeti.filledHull_eq_self hUc_pre (by
      rw [hU_compl_eq, TauCeti.isBounded_image_inv_sub_iff ha_notC]
      exact not_not.mpr ha_clC)).le
  have hU_sc : IsSimplyConnected U :=
    TauCeti.isSimplyConnected_of_filledHull_subset hU_open hU_conn hU_fill
  have hball_U : ball (0 : ℂ) (3 * δ)⁻¹ ⊆ U := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact h0U
    · refine mem_insert_of_mem 0 ⟨a + w⁻¹, fun hmem ↦ ?_, by simp⟩
      have hle := hEa3 (a + w⁻¹) hmem
      rw [add_sub_cancel_left, norm_inv] at hle
      have hgt : 3 * δ < ‖w‖⁻¹ :=
        (lt_inv_comm₀ (by positivity : (0 : ℝ) < 3 * δ) (norm_pos_iff.mpr hw0)).mpr
          (mem_ball_zero_iff.mp hw)
      linarith
  -- Biholomorphism `h : U → ball 0 1` normalized by `h 0 = 0`, with inverse `g : ball 0 1 → U`
  obtain ⟨h₀, h₀_bij, h₀_diff, g₀_diff, h₀_linv, h₀_rinv⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hU_open hU_sc
      fun h ↦ hwb_not (h ▸ mem_univ _)
  let g₀ := Function.invFunOn h₀ U
  let c : ℂ := h₀ 0
  have hc : ‖c‖ < 1 := mem_ball_zero_iff.mp (h₀_bij.mapsTo h0U)
  have hc' : ‖-c‖ < 1 := by simpa using hc
  let m₁ : ℂ → ℂ := fun u ↦ (u - c) / (1 - (starRingEnd ℂ) c * u)
  let m₂ : ℂ → ℂ := fun u ↦ (u - (-c)) / (1 - (starRingEnd ℂ) (-c) * u)
  have hm₁_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hc
  have hm₂_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hc'
  have hm₁_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hc
  have hm₂_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hc'
  have hm_linv : ∀ u ∈ ball (0 : ℂ) 1, m₂ (m₁ u) = u := fun u hu ↦ by
    simpa [m₁, m₂] using congrArg (fun x : Complex.UnitDisc ↦ (x : ℂ))
      (congrFun (TauCeti.unitDiscMoebius_neg_comp_unitDiscMoebius (Complex.UnitDisc.mk c hc))
        (Complex.UnitDisc.mk u (mem_ball_zero_iff.mp hu)))
  have hm_rinv : ∀ u ∈ ball (0 : ℂ) 1, m₁ (m₂ u) = u := fun u hu ↦ by
    simpa [m₁, m₂] using congrArg (fun x : Complex.UnitDisc ↦ (x : ℂ))
      (congrFun (TauCeti.unitDiscMoebius_comp_unitDiscMoebius_neg (Complex.UnitDisc.mk c hc))
        (Complex.UnitDisc.mk u (mem_ball_zero_iff.mp hu)))
  let h : ℂ → ℂ := fun w ↦ m₁ (h₀ w)
  let g : ℂ → ℂ := fun u ↦ g₀ (m₂ u)
  have hh_diff : DifferentiableOn ℂ h U := hm₁_diff.comp h₀_diff h₀_bij.mapsTo
  have hh_maps : MapsTo h U (ball (0 : ℂ) 1) := fun _ hw ↦ hm₁_maps (h₀_bij.mapsTo hw)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := g₀_diff.comp hm₂_diff hm₂_maps
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) U := fun _ hu ↦
    h₀_bij.surjOn.mapsTo_invFunOn (hm₂_maps hu)
  have hh0 : h 0 = 0 := by simp [h, m₁, c]
  have hgh : ∀ w ∈ U, g (h w) = w := fun w hw ↦ by
    simp only [g, h, hm_linv (h₀ w) (h₀_bij.mapsTo hw)]; exact h₀_linv hw
  have hhg : ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u := fun u hu ↦ by
    simp only [h, g]; rw [h₀_rinv (hm₂_maps hu)]; exact hm_rinv u hu
  have hg0 : g 0 = 0 := by simpa [hh0] using hgh 0 h0U
  have hg_inj : InjOn g (ball (0 : ℂ) 1) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have := congrArg h heq; rwa [hhg u₁ hu₁, hhg u₂ hu₂] at this
  -- Derivatives at `0`, Koebe 1/4, Schwarz, and Bieberbach
  let c₁ : ℂ := deriv h 0
  have hh_da0 : DifferentiableAt ℂ h 0 := hh_diff.differentiableAt (hU_open.mem_nhds h0U)
  have hg_da0 : DifferentiableAt ℂ g 0 := hg_diff.differentiableAt (isOpen_ball.mem_nhds (by simp))
  have hchain : deriv g 0 * c₁ = 1 := by
    have hev : (g ∘ h) =ᶠ[𝓝 0] id := Filter.eventuallyEq_of_mem (hU_open.mem_nhds h0U) hgh
    have hd : HasDerivAt (g ∘ h) (deriv g 0 * c₁) 0 :=
      (by simpa [hh0] using hg_da0.hasDerivAt : HasDerivAt g (deriv g 0) (h 0)).comp 0
        hh_da0.hasDerivAt
    simpa using (hd.congr_of_eventuallyEq hev.symm).deriv.symm
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hchain; exact zero_ne_one hchain
  have hdg0 : deriv g 0 = c₁⁻¹ := eq_inv_of_mul_eq_one_left hchain
  have hkoebe : ‖c₁⁻¹‖ ≤ 4 / δ := by
    have hk := TauCeti.RiemannSurface.norm_deriv_le_four_mul_dist_of_notMem (b := (b - a)⁻¹)
      hg_diff hg_inj (by rintro ⟨u, hu, heq⟩; exact hwb_not (heq ▸ hg_maps hu))
    rw [hdg0, hg0, sub_zero, norm_inv, norm_inv] at hk
    rw [norm_inv]
    calc ‖c₁‖⁻¹ ≤ 4 * ‖b - a‖⁻¹ := hk
      _ ≤ 4 * δ⁻¹ := by gcongr
      _ = 4 / δ := by rw [div_eq_mul_inv]
  have hschwarz : ‖c₁‖ ≤ 3 * δ := by
    simpa [c₁] using Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 1) (hh_diff.mono hball_U)
      (fun _ hw ↦ by rw [hh0]; exact ball_subset_closedBall (hh_maps (hball_U hw)))
      (inv_pos.mpr (by positivity : 0 < 3 * δ))
  let gNorm : ℂ → ℂ := fun u ↦ c₁ * g u
  have hgNorm_diff : DifferentiableOn ℂ gNorm (ball (0 : ℂ) 1) := hg_diff.const_mul c₁
  have hgNorm_inj : InjOn gNorm (ball (0 : ℂ) 1) := fun _ hu₁ _ hu₂ heq ↦
    hg_inj hu₁ hu₂ (mul_left_cancel₀ hc₁_ne heq)
  have hgNorm0 : gNorm 0 = 0 := by simp [gNorm, hg0]
  have hgNorm'0 : deriv gNorm 0 = 1 := by
    rw [(hg_da0.hasDerivAt.const_mul c₁).deriv, hdg0, mul_inv_cancel₀ hc₁_ne]
  let α₂ : ℂ := deriv (dslope gNorm 0) 0
  have hα₂ : ‖α₂‖ ≤ 2 :=
    TauCeti.RiemannSurface.norm_deriv_dslope_zero_le_two hgNorm_diff hgNorm_inj hgNorm0 hgNorm'0
  let β₀ : ℂ := α₂ * c₁
  have hβ₀ : ‖β₀‖ ≤ 6 * δ := by
    calc ‖β₀‖ = ‖α₂‖ * ‖c₁‖ := norm_mul α₂ c₁
      _ ≤ 2 * (3 * δ) := mul_le_mul hα₂ hschwarz (norm_nonneg _) (by positivity)
      _ = 6 * δ := by ring
  -- Define `F₀ w = c₁⁻¹ * h w` on `U` and `f z = F₀ (z - a)⁻¹` on `Eᶜ`
  let F₀ : ℂ → ℂ := fun w ↦ c₁⁻¹ * h w
  let f : ℂ → ℂ := fun z ↦ F₀ (z - a)⁻¹
  have hF₀_diff : DifferentiableOn ℂ F₀ U := hh_diff.const_mul c₁⁻¹
  have hF₀_bound : ∀ w ∈ U, ‖F₀ w‖ ≤ 4 / δ := fun w hw ↦ by
    calc ‖F₀ w‖ = ‖c₁⁻¹‖ * ‖h w‖ := norm_mul _ _
      _ ≤ (4 / δ) * 1 := mul_le_mul hkoebe (mem_ball_zero_iff.mp (hh_maps hw)).le (norm_nonneg _)
          (by positivity)
      _ = 4 / δ := mul_one _
  have hζa_lt : ∀ ζ ∈ ball ζ₀ δ, ‖ζ - a‖ < 2 * δ := fun ζ hζ ↦ by
    have h1 : ‖ζ - ζ₀‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hζ
    calc ‖ζ - a‖ = ‖(ζ - ζ₀) - (a - ζ₀)‖ := by ring_nf
      _ ≤ ‖ζ - ζ₀‖ + ‖a - ζ₀‖ := norm_sub_le _ _
      _ < 2 * δ := by linarith
  have hQ_F₀ : ∀ w ∈ U, ∀ ζ ∈ ball ζ₀ δ, ‖F₀ w + (ζ - a + β₀) * F₀ w ^ 2‖ ≤ 132 / δ := by
    intro w hw ζ hζ
    have hshift : ‖ζ - a + β₀‖ ≤ 8 * δ := (norm_add_le _ _).trans (by linarith [hζa_lt ζ hζ])
    have hFw := hF₀_bound w hw
    calc ‖F₀ w + (ζ - a + β₀) * F₀ w ^ 2‖
        ≤ ‖F₀ w‖ + ‖ζ - a + β₀‖ * ‖F₀ w‖ ^ 2 :=
          (norm_add_le _ _).trans (by rw [norm_mul (ζ - a + β₀), norm_pow])
      _ ≤ 4 / δ + (8 * δ) * (4 / δ) ^ 2 := by gcongr
      _ = 132 / δ := by field_simp [hδ.ne']; ring
  have hf_diff : DifferentiableOn ℂ f Eᶜ :=
    hF₀_diff.comp ((differentiableOn_id.sub (differentiableOn_const a)).inv fun z hz h0 ↦ by
      have hza : z = a := sub_eq_zero.mp h0; exact hz (hza ▸ haE))
      (fun z hz ↦ mem_insert_of_mem 0 ⟨z, hz, rfl⟩)
  refine ⟨f, β₀, hf_diff, fun z hz ↦ hF₀_bound _ (mem_insert_of_mem 0 ⟨z, hz, rfl⟩), hβ₀,
    fun z hz ζ hζ ↦ hQ_F₀ _ (mem_insert_of_mem 0 ⟨z, hz, rfl⟩) ζ hζ, fun z hz5 ζ hζ ↦ ?_⟩
  -- Far-field cubic cancellation via iterated `dslope` and maximum modulus on `ball 0 (4 * δ)⁻¹`
  have hζa : ‖ζ - a‖ < 2 * δ := hζa_lt ζ hζ
  let R : ℂ → ℂ := dslope (dslope (dslope gNorm 0) 0) 0
  have hR_diff : DifferentiableOn ℂ R (ball (0 : ℂ) 1) := by
    have h0b := isOpen_ball.mem_nhds (mem_ball_self one_pos : (0 : ℂ) ∈ ball 0 1)
    exact (Complex.differentiableOn_dslope h0b).mpr <|
      (Complex.differentiableOn_dslope h0b).mpr <|
        (Complex.differentiableOn_dslope h0b).mpr hgNorm_diff
  have hgNorm_exp : ∀ u : ℂ, gNorm u = u + α₂ * u ^ 2 + u ^ 3 * R u := fun u ↦ by
    have h1 := sub_smul_dslope gNorm 0 u
    have h2 := sub_smul_dslope (dslope gNorm 0) 0 u
    have h3 := sub_smul_dslope (dslope (dslope gNorm 0) 0) 0 u
    simp only [sub_zero, smul_eq_mul, hgNorm0, dslope_same, hgNorm'0] at h1 h2 h3
    change u * dslope (dslope gNorm 0) 0 u = dslope gNorm 0 u - 1 at h2
    change u * R u = dslope (dslope gNorm 0) 0 u - α₂ at h3
    linear_combination -h1 - u * h2 - u ^ 2 * h3
  let q : ℂ → ℂ := dslope F₀ 0
  have hq_diff : DifferentiableOn ℂ q U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds h0U)).mpr hF₀_diff
  have hF₀_q : ∀ w : ℂ, F₀ w = w * q w := fun w ↦ by
    simpa [F₀, hh0, sub_zero, smul_eq_mul] using (sub_smul_dslope F₀ 0 w).symm
  have hF₀_id : ∀ w ∈ U, F₀ w + β₀ * F₀ w ^ 2 - w = -c₁ ^ 2 * F₀ w ^ 3 * R (h w) := fun w hw ↦ by
    have hexp := hgNorm_exp (h w)
    rw [show gNorm (h w) = c₁ * w by simp [gNorm, hgh w hw]] at hexp
    have hhw : h w = c₁ * F₀ w := by simp [F₀, mul_inv_cancel_left₀ hc₁_ne]
    refine mul_left_cancel₀ hc₁_ne ?_
    have h1 : c₁ * (F₀ w + β₀ * F₀ w ^ 2 - w) = (c₁ * F₀ w) + α₂ * (c₁ * F₀ w) ^ 2 - c₁ * w := by
      simp only [β₀]; ring
    have h2 : c₁ * (-c₁ ^ 2 * F₀ w ^ 3 * R (h w)) = -(c₁ * F₀ w) ^ 3 * R (h w) := by ring
    rw [h1, h2, ← hhw]; linear_combination -hexp
  let S : ℂ → ℂ := fun w ↦ -(q w) ^ 2 * (β₀ + c₁ ^ 2 * w * q w * R (h w))
  let H : ℂ → ℂ := fun w ↦
    -c₁ ^ 2 * (q w) ^ 3 * R (h w) + (ζ - a) * S w * (q w + 1) - (ζ - a) ^ 2 / (1 - (ζ - a) * w)
  let r₀ : ℝ := (4 * δ)⁻¹
  have hr₀ : 0 < r₀ := inv_pos.mpr (by positivity)
  have hcb_U : closedBall (0 : ℂ) r₀ ⊆ U := fun w hw ↦ hball_U <| mem_ball_zero_iff.mpr <|
    (mem_closedBall_zero_iff.mp hw).trans_lt (inv_strictAnti₀ (by positivity) (by linarith))
  have hden_ge : ∀ w ∈ closedBall (0 : ℂ) r₀, (1 / 2 : ℝ) ≤ ‖1 - (ζ - a) * w‖ := fun w hw ↦ by
    have hprod : ‖(ζ - a) * w‖ ≤ 1 / 2 := by
      rw [norm_mul]
      calc ‖ζ - a‖ * ‖w‖ ≤ (2 * δ) * (4 * δ)⁻¹ :=
            mul_le_mul hζa.le (mem_closedBall_zero_iff.mp hw) (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hδ.ne']; ring
    linarith [norm_sub_norm_le (1 : ℂ) ((ζ - a) * w), norm_one (α := ℂ)]
  have hden_ne : ∀ w ∈ closedBall (0 : ℂ) r₀, 1 - (ζ - a) * w ≠ 0 := fun w hw h0 ↦ by
    have := hden_ge w hw; rw [h0, norm_zero] at this; linarith
  have hH_diff : DifferentiableOn ℂ H (closedBall (0 : ℂ) r₀) := by
    have hRh : DifferentiableOn ℂ (fun w ↦ R (h w)) (closedBall (0 : ℂ) r₀) :=
      hR_diff.comp (hh_diff.mono hcb_U) (fun _ hw ↦ hh_maps (hcb_U hw))
    have hq_cb := hq_diff.mono hcb_U
    have hS_cb : DifferentiableOn ℂ S (closedBall (0 : ℂ) r₀) :=
      (hq_cb.pow 2).neg.mul ((differentiableOn_const β₀).add
        ((((differentiableOn_const (c₁ ^ 2)).mul differentiableOn_id).mul hq_cb).mul hRh))
    exact ((((differentiableOn_const (-c₁ ^ 2)).mul (hq_cb.pow 3)).mul hRh).add
      (((differentiableOn_const (ζ - a)).mul hS_cb).mul (hq_cb.add (differentiableOn_const 1)))).sub
      ((differentiableOn_const ((ζ - a) ^ 2)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const (ζ - a)).mul differentiableOn_id))
        hden_ne)
  have hH_eq : ∀ w ∈ closedBall (0 : ℂ) r₀,
      w ^ 3 * H w = F₀ w + (ζ - a + β₀) * F₀ w ^ 2 - w / (1 - (ζ - a) * w) := fun w hw ↦ by
    have hid := hF₀_id w (hcb_U hw)
    have hq0 := hF₀_q w
    have hgeo : w / (1 - (ζ - a) * w) - w - (ζ - a) * w ^ 2 =
        (ζ - a) ^ 2 * w ^ 3 / (1 - (ζ - a) * w) := by
      rw [sub_sub, div_sub' (hden_ne w hw)]; congr 1; ring
    have hdiff : F₀ w - w = w ^ 2 * S w := by
      simp only [S]; rw [hq0] at hid ⊢; linear_combination hid
    dsimp only [H]
    rw [mul_sub, mul_add, ← mul_div_assoc, show w ^ 3 * (ζ - a) ^ 2 = (ζ - a) ^ 2 * w ^ 3 by ring,
      ← hgeo, show w ^ 3 * ((ζ - a) * S w * (q w + 1)) = (ζ - a) * (F₀ w ^ 2 - w ^ 2) by
        rw [show F₀ w ^ 2 - w ^ 2 = (F₀ w - w) * (F₀ w + w) by ring, hdiff, hq0]; ring,
      show w ^ 3 * (-c₁ ^ 2 * q w ^ 3 * R (h w)) = F₀ w + β₀ * F₀ w ^ 2 - w by rw [hid, hq0]; ring]
    ring
  have hH_bound : ∀ w ∈ closedBall (0 : ℂ) r₀, ‖H w‖ ≤ 8512 * δ ^ 2 := fun w₀ hw₀ ↦ by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hH_diff.mono ball_subset_closedBall,
        (closure_ball (0 : ℂ) hr₀.ne').symm ▸ hH_diff.continuousOn⟩
      (fun w hw ↦ ?_) (by rwa [closure_ball (0 : ℂ) hr₀.ne'])
    have hwn : ‖w‖ = r₀ := mem_sphere_zero_iff_norm.mp (frontier_ball (0 : ℂ) hr₀.ne' ▸ hw)
    have hw_cb : w ∈ closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr hwn.le
    have h2 : ‖w / (1 - (ζ - a) * w)‖ ≤ 1 / (2 * δ) := by
      rw [norm_div, hwn]
      calc r₀ / ‖1 - (ζ - a) * w‖ ≤ r₀ / (1 / 2) :=
            div_le_div_of_nonneg_left hr₀.le (by positivity) (hden_ge w hw_cb)
        _ = 1 / (2 * δ) := by simp only [r₀]; field_simp [hδ.ne']; ring
    have hψ_le : r₀ ^ 3 * ‖H w‖ ≤ 133 / δ := by
      rw [← hwn, ← norm_pow, ← norm_mul, hH_eq w hw_cb]
      calc ‖F₀ w + (ζ - a + β₀) * F₀ w ^ 2 - w / (1 - (ζ - a) * w)‖
          ≤ 132 / δ + 1 / (2 * δ) :=
            (norm_sub_le _ _).trans (add_le_add (hQ_F₀ w (hcb_U hw_cb) ζ hζ) h2)
        _ ≤ 133 / δ := by
            rw [div_add_div _ _ hδ.ne' (by positivity), div_le_div_iff₀ (by positivity) hδ]
            nlinarith
    have hr₀3 : 0 < r₀ ^ 3 := pow_pos hr₀ 3
    calc ‖H w‖ = (r₀ ^ 3)⁻¹ * (r₀ ^ 3 * ‖H w‖) := by field_simp [hr₀3.ne']
      _ ≤ (r₀ ^ 3)⁻¹ * (133 / δ) := mul_le_mul_of_nonneg_left hψ_le (by positivity)
      _ = 8512 * δ ^ 2 := by simp only [r₀]; field_simp [hδ.ne']; ring
  -- Evaluate at `w = (z - a)⁻¹`
  have hza_ge : 4 * δ ≤ ‖z - a‖ := by
    have htri : ‖z - ζ₀‖ ≤ ‖z - a‖ + ‖a - ζ₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - a) (a - ζ₀)
    linarith
  have hza_pos : 0 < ‖z - a‖ := by linarith
  have hza_ne : z - a ≠ 0 := norm_pos_iff.mp hza_pos
  have hw_cb : (z - a)⁻¹ ∈ closedBall (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff, norm_inv]; exact inv_anti₀ (by positivity) hza_ge
  have hzζ_pos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : ‖z - a‖ = ‖ζ - a‖ := by rw [sub_eq_zero.mp h0]
    linarith
  have hinv_le : ‖(z - a)⁻¹‖ ≤ (3 / 2) / ‖z - ζ‖ := by
    have htri : ‖z - ζ‖ ≤ ‖z - a‖ + ‖ζ - a‖ := by
      rw [← norm_sub_rev a ζ]; simpa [sub_add_sub_cancel] using norm_add_le (z - a) (a - ζ)
    rw [norm_inv, le_div_iff₀ hzζ_pos, inv_mul_le_iff₀ hza_pos]; linarith
  have hmatch : (z - a)⁻¹ / (1 - (ζ - a) * (z - a)⁻¹) = (z - ζ)⁻¹ := by
    rw [show 1 - (ζ - a) * (z - a)⁻¹ = (z - ζ) / (z - a) by field_simp [hza_ne]; ring,
      div_div_eq_mul_div, inv_mul_cancel₀ hza_ne, one_div]
  have hval := hH_eq (z - a)⁻¹ hw_cb
  rw [hmatch] at hval
  calc ‖f z + (ζ - a + β₀) * f z ^ 2 - (z - ζ)⁻¹‖
      = ‖(z - a)⁻¹‖ ^ 3 * ‖H (z - a)⁻¹‖ := by rw [← hval, norm_mul, norm_pow]
    _ ≤ ((3 / 2) / ‖z - ζ‖) ^ 3 * (8512 * δ ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv_le 3)
          (hH_bound _ hw_cb) (norm_nonneg _) (by positivity)
    _ = 28728 * δ ^ 2 / ‖z - ζ‖ ^ 3 := by field_simp [hzζ_pos.ne']; ring

/-- Non-vacuity witness for `Complex.exists_mergelyan_exterior_kernel` on the real segment
`[0, 2] ⊆ closedBall 0 2`. -/
theorem exists_mergelyan_exterior_kernel_witness :
    ∃ (f : ℂ → ℂ) (β₀ : ℂ),
      DifferentiableOn ℂ f (segment ℝ (0 : ℂ) 2)ᶜ ∧
      (∀ z ∈ (segment ℝ (0 : ℂ) 2)ᶜ, ‖f z‖ ≤ 4) ∧
      ‖β₀‖ ≤ 6 := by
  have hE : range (segmentPath (0 : ℂ) 2) ⊆ closedBall (0 : ℂ) (2 * 1) := by
    rw [range_segmentPath]
    exact (convex_closedBall (0 : ℂ) (2 * 1)).segment_subset
      (mem_closedBall_self (by norm_num)) (by rw [mem_closedBall_zero_iff]; norm_num)
  obtain ⟨f, β₀, hfd, hfb, hβ, -, -⟩ := exists_mergelyan_exterior_kernel (ζ₀ := 0) (δ := 1)
    one_pos (segmentPath 0 2) (segmentPath_injective (by norm_num))
    (mem_closedBall_self zero_le_one)
    (by rw [mem_sphere_zero_iff_norm]; norm_num : (2 : ℂ) ∈ sphere (0 : ℂ) (2 * 1)) hE
  rw [range_segmentPath] at hfd hfb
  exact ⟨f, β₀, hfd, by simpa using hfb, by simpa using hβ⟩

/-! ### 4. Cauchy--Pompeiu neighborhood holomorphization -/

private lemma exists_continuous_hasCompactSupport_eqOn {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hfc : ContinuousOn f K) :
    ∃ F : ℂ → ℂ, Continuous F ∧ HasCompactSupport F ∧ EqOn F f K := by
  let fRe : C(K, ℝ) := ⟨fun z ↦ (f z.val).re, Complex.continuous_re.comp hfc.domRestrict⟩
  let fIm : C(K, ℝ) := ⟨fun z ↦ (f z.val).im, Complex.continuous_im.comp hfc.domRestrict⟩
  obtain ⟨gRe, -, hgRe⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed fRe
    (fun _ ↦ mem_univ _) ⟨0, mem_univ _⟩ hK.isClosed
  obtain ⟨gIm, -, hgIm⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed fIm
    (fun _ ↦ mem_univ _) ⟨0, mem_univ _⟩ hK.isClosed
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨fun z ↦ (χ z : ℂ) * ((gRe z : ℂ) + (gIm z : ℂ) * I), ?_,
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right, fun z hz ↦ ?_⟩
  · have := χ.continuous; have := gRe.continuous; have := gIm.continuous; fun_prop
  · have hχ1 : χ z = 1 :=
      χ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left R 1) (hKR hz))
    have hre : gRe z = (f z).re := congrFun (congrArg DFunLike.coe hgRe) ⟨z, hz⟩
    have him : gIm z = (f z).im := congrFun (congrArg DFunLike.coe hgIm) ⟨z, hz⟩
    simp [hχ1, hre, him, Complex.re_add_im]

private lemma integrableOn_compl_ball_inv_norm_pow_three {R : ℝ} (hR : 0 < R) (z : ℂ) :
    IntegrableOn (fun ζ : ℂ ↦ (‖z - ζ‖ ^ 3)⁻¹) (ball z R)ᶜ ∧
      (∫ ζ in (ball z R)ᶜ, (‖z - ζ‖ ^ 3)⁻¹) = 2 * π / R := by
  let g : ℝ → ℝ := fun r ↦ if R ≤ r then (r ^ 3)⁻¹ else 0
  have hind : ((ball (0 : ℂ) R)ᶜ).indicator (fun w : ℂ ↦ (‖w‖ ^ 3)⁻¹) = fun w ↦ g ‖w‖ := by
    funext w; by_cases hw : R ≤ ‖w‖ <;> simp [g, hw, Set.indicator, not_lt]
  have h1d : IntegrableOn (fun r : ℝ ↦ r * g r) (Ioi (0 : ℝ)) ∧
      (∫ r in Ioi (0 : ℝ), r * g r) = R⁻¹ := by
    have hae : (fun r : ℝ ↦ r * g r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Ioi R).indicator (fun r : ℝ ↦ r ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := R)))] with r hr0 hrR
      by_cases hlt : R < r
      · rw [Set.indicator_of_mem hlt, Real.rpow_neg hr0.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp only [g, hlt.le, ↓reduceIte]; field_simp [hr0.ne']
      · have hlt' : r < R := lt_of_le_of_ne (le_of_not_gt hlt) hrR
        rw [Set.indicator_of_notMem (not_lt.mpr hlt'.le)]; simp [g, not_le.mpr hlt']
    have hint_ind : Integrable ((Ioi R).indicator (fun r : ℝ ↦ r ^ (-2 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hR)
    refine ⟨(hint_ind.integrableOn (s := Ioi (0 : ℝ))).congr hae.symm, ?_⟩
    rw [MeasureTheory.integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_right hR.le, integral_Ioi_rpow_of_lt (by norm_num) hR]
    norm_num [Real.rpow_neg_one]
  have hint0 : IntegrableOn (fun w : ℂ ↦ (‖w‖ ^ 3)⁻¹) (ball (0 : ℂ) R)ᶜ := by
    rw [← integrable_indicator_iff isOpen_ball.isClosed_compl.measurableSet, hind]
    refine ⟨((Measurable.ite (measurableSet_Ici : MeasurableSet (Ici R))
      (measurable_id.pow_const 3).inv measurable_const).comp
      continuous_norm.measurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm]
    have hcongr : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • ‖g ‖Complex.polarCoord.symm p‖‖ₑ = ‖(p.1 * g p.1) * (1 : ℝ)‖ₑ := by
      rintro ⟨r, θ⟩ ⟨hr, -⟩
      have hg_nn : 0 ≤ g r := by
        dsimp only [g]; split_ifs with h
        · have : 0 ≤ r := hR.le.trans h; positivity
        · exact le_rfl
      rw [smul_eq_mul, norm_complexPolarCoord_symm hr θ, mul_one,
        Real.eNorm_eq_ofReal (mul_nonneg hr.le hg_nn), Real.eNorm_eq_ofReal hg_nn,
        ENNReal.ofReal_mul hr.le]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (h1d.1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))).hasFiniteIntegral
  have heval0 : (∫ w in (ball (0 : ℂ) R)ᶜ, (‖w‖ ^ 3)⁻¹) = 2 * π / R := by
    rw [← integral_indicator isOpen_ball.isClosed_compl.measurableSet, hind,
      integral_polar_radial g, h1d.2, div_eq_mul_inv]
  have hind_shift : ∀ ζ : ℂ,
      ((ball z R)ᶜ).indicator (fun ζ : ℂ ↦ (‖z - ζ‖ ^ 3)⁻¹) ζ =
      ((ball (0 : ℂ) R)ᶜ).indicator (fun w : ℂ ↦ (‖w‖ ^ 3)⁻¹) (z - ζ) := fun ζ ↦ by
    by_cases hζ : ζ ∈ (ball z R)ᶜ
    · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem (by
        simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hζ)]
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem (by
        simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hζ)]
  have hshift : IntegrableOn (fun ζ : ℂ ↦ (‖z - ζ‖ ^ 3)⁻¹) (ball z R)ᶜ := by
    rw [← integrable_indicator_iff isOpen_ball.isClosed_compl.measurableSet]
    exact (((integrable_indicator_iff isOpen_ball.isClosed_compl.measurableSet).mpr
      hint0).comp_sub_left z).congr (.of_forall fun ζ ↦ (hind_shift ζ).symm)
  refine ⟨hshift, ?_⟩
  rw [← integral_indicator isOpen_ball.isClosed_compl.measurableSet, ← heval0,
    ← integral_indicator isOpen_ball.isClosed_compl.measurableSet,
    ← integral_sub_left_eq_self _ volume z]
  congr 1; funext w; simpa [sub_sub_cancel] using hind_shift (z - w)

/-- Every function continuous on a compact planar set `K` with `TauCeti.filledHull K = K` and
complex differentiable on `interior K` can be uniformly approximated on `K` within any `ε > 0`
by a function complex differentiable on an open neighborhood `Ω ⊇ K`. -/
theorem exists_differentiableOn_open_nhds_norm_sub_lt {K : Set ℂ} (hK : IsCompact K)
    (hfill : TauCeti.filledHull K = K) {f : ℂ → ℂ} (hfc : ContinuousOn f K)
    (hfd : DifferentiableOn ℂ f (interior K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℂ) (g : ℂ → ℂ), IsOpen Ω ∧ K ⊆ Ω ∧ DifferentiableOn ℂ g Ω ∧
      ∀ z ∈ K, ‖f z - g z‖ < ε := by
  by_cases hKe : K = ∅
  · exact hKe ▸ ⟨∅, 0, isOpen_empty, Subset.rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  obtain ⟨F, hFcont, hFcs, hFeq⟩ := exists_continuous_hasCompactSupport_eqOn hK hfc
  have hFd : DifferentiableOn ℂ F (interior K) := hfd.congr fun z hz ↦ hFeq (interior_subset hz)
  let η : ℝ := ε / 77000
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hmod⟩ :=
    Metric.uniformContinuous_iff.mp (hFcs.uniformContinuous_of_continuous hFcont) η hη
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have hδ2 : 0 < δ / 2 := by positivity
  have hω : ∀ z w : ℂ, dist z w ≤ δ / 2 → ‖F z - F w‖ ≤ η := fun z w hzw ↦
    (by simpa [dist_eq_norm] using hmod (lt_of_le_of_lt hzw (by dsimp only [δ]; linarith)) :
      ‖F z - F w‖ < η).le
  let Φ : ℂ → ℂ := mergelyanMollify (δ / 2) F
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_mergelyanMollify hδ2 hFcont
  have hΦ_cs : HasCompactSupport Φ := hasCompactSupport_mergelyanMollify hδ2 hFcs
  have hΦ_approx : ∀ z : ℂ, ‖Φ z - F z‖ ≤ η := norm_mergelyanMollify_sub_le hδ2 hFcont hω
  let u : ℂ → ℂ := fun w ↦ TauCeti.conjWirtingerDeriv Φ w 1
  have hu_bound : ∀ w : ℂ, ‖u w‖ ≤ 4 * η / δ := fun w ↦ by
    simpa [show 2 * η / (δ / 2) = 4 * η / δ by ring] using
      norm_conjWirtingerDeriv_mergelyanMollify_le hδ2 hFcont hω w
  have hu_cont : Continuous u := by
    have hfd_cont : Continuous (fderiv ℝ Φ) := hΦ_cd.continuous_fderiv one_ne_zero
    have h1 : Continuous fun w : ℂ ↦ fderiv ℝ Φ w 1 :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hfd_cont
    have hI : Continuous fun w : ℂ ↦ fderiv ℝ Φ w I :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp hfd_cont
    have heq : u = fun w : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ Φ w 1 + I * fderiv ℝ Φ w I) :=
      funext fun w ↦ by simp [u, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
    rw [heq]; fun_prop
  have hu_cs : HasCompactSupport u := (hΦ_cs.fderiv ℝ).mono fun _ hw h0 ↦ by
    simp [u, TauCeti.conjWirtingerDeriv_apply, h0] at hw
  let X : Set ℂ := tsupport u
  have hX_comp : IsCompact X := hu_cs
  have hX_near_compl : ∀ ζ ∈ X, ∃ a ∈ Kᶜ, a ∈ closedBall ζ δ := fun ζ hζ ↦ by
    obtain ⟨w, hw_cb, hw_not_int⟩ := Set.not_subset.mp fun hsub ↦
      notMem_tsupport_conjWirtingerDeriv_mergelyanMollify hδ2 hFcont hFd hsub hζ
    obtain ⟨a, ha_compl, ha_dist⟩ :=
      Metric.mem_closure_iff.mp (by rwa [closure_compl] : w ∈ closure Kᶜ) (δ / 2) hδ2
    refine ⟨a, ha_compl, mem_closedBall.mpr ?_⟩
    calc dist a ζ ≤ dist a w + dist w ζ := dist_triangle a w ζ
      _ ≤ δ / 2 + δ / 2 := add_le_add (dist_comm a w ▸ ha_dist.le) (mem_closedBall.mp hw_cb)
      _ = δ := by ring
  -- Finite cover of compact `X` by open `δ`-balls centered in `X`
  obtain ⟨S, hScover⟩ := hX_comp.elim_finite_subcover
    (fun ζ : X ↦ ball ζ.val δ) (fun _ ↦ isOpen_ball)
    (fun ζ hζ ↦ mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self hδ⟩)
  let N : ℕ := S.card
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ζc : Fin N → ℂ := fun j ↦ (e j).val.val
  have hX_cover : X ⊆ ⋃ j : Fin N, ball (ζc j) δ := fun ζ hζ ↦ by
    obtain ⟨w, hwS, hball⟩ := mem_iUnion₂.mp (hScover hζ)
    exact mem_iUnion.mpr ⟨e.symm ⟨w, hwS⟩, by simpa [ζc] using hball⟩
  -- Build exterior simple arc `E_j ⊆ Kᶜ` and Garabedian--Mergelyan kernel `(f_j, β_j)` per `j`
  have hkern_all : ∀ j : Fin N, ∃ (a : ℂ) (E : Set ℂ) (f_j : ℂ → ℂ) (β_j : ℂ),
      IsCompact E ∧ E ⊆ Kᶜ ∧ DifferentiableOn ℂ f_j Eᶜ ∧
      (∀ z ∈ Eᶜ, ∀ ζ ∈ ball (ζc j) δ, ‖f_j z + (ζ - a + β_j) * f_j z ^ 2‖ ≤ 132 / δ) ∧
      (∀ z, 5 * δ ≤ ‖z - ζc j‖ → ∀ ζ ∈ ball (ζc j) δ,
        ‖f_j z + (ζ - a + β_j) * f_j z ^ 2 - (z - ζ)⁻¹‖ ≤ 28728 * δ ^ 2 / ‖z - ζ‖ ^ 3) := by
    intro j
    obtain ⟨a, ha_compl, ha_cb⟩ := hX_near_compl (ζc j) (e j).val.property
    obtain ⟨b, γ, hγinj, hb_sph, hγK, hγcb⟩ :=
      exists_simple_arc_in_compl_of_filledHull_eq_self hK hfill hδ ha_compl ha_cb
    obtain ⟨f_j, β_j, hfd_j, -, -, hQ_j, hfar_j⟩ :=
      exists_mergelyan_exterior_kernel hδ γ hγinj ha_cb hb_sph hγcb
    exact ⟨a, range γ, f_j, β_j, isCompact_range γ.continuous, hγK, hfd_j, hQ_j, hfar_j⟩
  choose a E fk βk hE_comp hE_K hfk_diff hQ_near hQ_far using hkern_all
  -- Disjointify the cover of `X` into measurable cells `X_j ⊆ X ∩ ball (ζc j) δ`
  let Xj : Fin N → Set ℂ := fun j ↦
    (X ∩ ball (ζc j) δ) \ ⋃ (k : Fin N) (_ : k < j), ball (ζc k) δ
  have hXj_meas : ∀ j : Fin N, MeasurableSet (Xj j) := fun j ↦
    (hX_comp.isClosed.measurableSet.inter isOpen_ball.measurableSet).diff
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ isOpen_ball.measurableSet)
  have hXj_sub : ∀ j : Fin N, Xj j ⊆ X ∩ ball (ζc j) δ := fun _ ↦ sdiff_subset
  have hXj_disj : Pairwise (Function.onFun Disjoint Xj) := fun i j hij ↦
    Set.disjoint_left.mpr fun ζ hζi hζj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hζj.2 (mem_iUnion₂.mpr ⟨i, hlt, hζi.1.2⟩)
      · exact hζi.2 (mem_iUnion₂.mpr ⟨j, hgt, hζj.1.2⟩)
  have hXj_union : (⋃ j : Fin N, Xj j) = X := by
    classical
    refine Subset.antisymm
      (iUnion_subset fun j ↦ (hXj_sub j).trans inter_subset_left) fun ζ hζ ↦ ?_
    let Sζ : Finset (Fin N) := Finset.univ.filter fun j ↦ ζ ∈ ball (ζc j) δ
    have hSζ : Sζ.Nonempty := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hX_cover hζ)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    refine mem_iUnion.mpr ⟨Sζ.min' hSζ, ⟨hζ, (Finset.mem_filter.mp (Finset.min'_mem Sζ hSζ)).2⟩, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k hk hζk
    exact not_lt.mpr (Finset.min'_le Sζ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hζk⟩)) hk
  -- Define open neighborhood `Ω = ⋂ j, (E j)ᶜ ⊇ K` and holomorphic approximant `g`
  let Ω : Set ℂ := ⋂ j : Fin N, (E j)ᶜ
  have hΩ_open : IsOpen Ω := isOpen_iInter_of_finite fun j ↦ (hE_comp j).isClosed.isOpen_compl
  have hKΩ : K ⊆ Ω := subset_iInter fun j z hz hE ↦ hE_K j hE hz
  let c₁ : Fin N → ℂ := fun j ↦ ∫ ζ in Xj j, u ζ
  let c₂ : Fin N → ℂ := fun j ↦ ∫ ζ in Xj j, (ζ - a j + βk j) * u ζ
  let g : ℂ → ℂ := fun z ↦ (π : ℂ)⁻¹ * ∑ j : Fin N, (c₁ j * fk j z + c₂ j * fk j z ^ 2)
  have hg_diff : DifferentiableOn ℂ g Ω :=
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun j _ ↦
      let hfk_Ω := (hfk_diff j).mono (iInter_subset _ j)
      ((differentiableOn_const _).mul hfk_Ω).add ((differentiableOn_const _).mul (hfk_Ω.pow 2)))
  refine ⟨Ω, g, hΩ_open, hKΩ, hg_diff, fun z hzK ↦ ?_⟩
  -- Uniform error bound `‖f z - g z‖ < ε` on `K`
  have hzΩ : z ∈ Ω := hKΩ hzK
  have hint_all : Integrable fun ζ : ℂ ↦ (z - ζ)⁻¹ * u ζ := by
    simpa only [smul_eq_mul] using
      (Complex.locallyIntegrable_sub_inv z).integrable_smul_right_of_hasCompactSupport hu_cont hu_cs
  have hΦ_rep : Φ z = (π : ℂ)⁻¹ * ∑ j : Fin N, ∫ ζ in Xj j, (z - ζ)⁻¹ * u ζ := by
    have hcp := (hΦ_cs.cauchyTransform_conjWirtingerDeriv hΦ_cd z).symm
    rw [TauCeti.cauchyTransform_apply] at hcp; simp only [smul_eq_mul] at hcp
    have hsupp : (∫ ζ : ℂ, (z - ζ)⁻¹ * u ζ) = ∫ ζ in X, (z - ζ)⁻¹ * u ζ := by
      rw [← integral_indicator hX_comp.isClosed.measurableSet]
      congr 1; funext ζ
      by_cases hζ : ζ ∈ X
      · rw [Set.indicator_of_mem hζ]
      · rw [Set.indicator_of_notMem hζ, image_eq_zero_of_notMem_tsupport hζ, mul_zero]
    rw [hcp, hsupp, ← (by simpa using hXj_union : (⋃ j ∈ (Finset.univ : Finset (Fin N)), Xj j) = X),
      integral_biUnion_finset Finset.univ (fun j _ ↦ hXj_meas j)
        (fun i _ j _ hij ↦ hXj_disj hij) (fun _ _ ↦ hint_all.integrableOn)]
  let Q : Fin N → ℂ → ℂ := fun j ζ ↦ fk j z + (ζ - a j + βk j) * fk j z ^ 2
  have hg_rep : g z = (π : ℂ)⁻¹ * ∑ j : Fin N, ∫ ζ in Xj j, Q j ζ * u ζ := by
    dsimp only [g, c₁, c₂]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint1 : IntegrableOn u (Xj j) :=
      (hu_cont.integrable_of_hasCompactSupport hu_cs).integrableOn
    have hint2 : IntegrableOn (fun ζ : ℂ ↦ (ζ - a j + βk j) * u ζ) (Xj j) :=
      ((by fun_prop : Continuous fun ζ ↦ (ζ - a j + βk j) * u ζ).integrable_of_hasCompactSupport
        hu_cs.mul_left).integrableOn
    rw [← integral_mul_const (fk j z), ← integral_mul_const (fk j z ^ 2),
      ← integral_add (hint1.mul_const _) (hint2.mul_const _)]
    congr 1; funext ζ; dsimp only [Q]; ring
  have hdiff_rep : Φ z - g z =
      (π : ℂ)⁻¹ * ∑ j : Fin N, ∫ ζ in Xj j, ((z - ζ)⁻¹ - Q j ζ) * u ζ := by
    rw [hΦ_rep, hg_rep, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hintR : IntegrableOn (fun ζ : ℂ ↦ Q j ζ * u ζ) (Xj j) :=
      ((by fun_prop : Continuous fun ζ ↦ Q j ζ * u ζ).integrable_of_hasCompactSupport
        hu_cs.mul_left).integrableOn
    rw [← integral_sub hint_all.integrableOn hintR]; congr 1; funext ζ; ring
  let Jnear : Finset (Fin N) := Finset.univ.filter fun j ↦ ‖z - ζc j‖ < 5 * δ
  let Jfar : Finset (Fin N) := Finset.univ.filter fun j ↦ 5 * δ ≤ ‖z - ζc j‖
  have hsum_split : ∀ F' : Fin N → ℝ,
      ∑ j : Fin N, F' j = (∑ j ∈ Jnear, F' j) + ∑ j ∈ Jfar, F' j := fun F' ↦ by
    have hdisj : Disjoint Jnear Jfar := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      not_lt.mpr (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hunion : Jnear ∪ Jfar = Finset.univ := by
      ext j; simp only [Jnear, Jfar, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact lt_or_ge _ _
    rw [← Finset.sum_union hdisj, hunion]
  have hnear_sub : (⋃ j ∈ Jnear, Xj j) ⊆ closedBall z (6 * δ) :=
    iUnion₂_subset fun j hj ζ hζ ↦ by
      have hj_lt : ‖z - ζc j‖ < 5 * δ := (Finset.mem_filter.mp hj).2
      have hζ_lt : ‖ζ - ζc j‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp (hXj_sub j hζ).2
      rw [mem_closedBall, dist_eq_norm]
      calc ‖ζ - z‖ = ‖(ζ - ζc j) - (z - ζc j)‖ := by ring_nf
        _ ≤ ‖ζ - ζc j‖ + ‖z - ζc j‖ := norm_sub_le _ _
        _ ≤ 6 * δ := by linarith
  have hfar_sub : (⋃ j ∈ Jfar, Xj j) ⊆ (ball z (4 * δ))ᶜ :=
    iUnion₂_subset fun j hj ζ hζ ↦ by
      have hj_ge : 5 * δ ≤ ‖z - ζc j‖ := (Finset.mem_filter.mp hj).2
      have hζ_lt : ‖ζ - ζc j‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp (hXj_sub j hζ).2
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev]
      have htri : ‖z - ζc j‖ ≤ ‖z - ζ‖ + ‖ζ - ζc j‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - ζ) (ζ - ζc j)
      linarith
  have htail := integrableOn_compl_ball_inv_norm_pow_three (by positivity : 0 < 4 * δ) z
  have h1_int : IntegrableOn (fun ζ : ℂ ↦ ‖z - ζ‖⁻¹) (closedBall z (6 * δ)) :=
    (((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
      (isCompact_closedBall z (6 * δ))).norm).congr (.of_forall fun ζ ↦ norm_inv (z - ζ))
  have hint_cb : IntegrableOn (fun ζ : ℂ ↦ ‖z - ζ‖⁻¹ + 132 / δ) (closedBall z (6 * δ)) :=
    h1_int.add (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  let M : Fin N → ℝ := fun j ↦
    if ‖z - ζc j‖ < 5 * δ then (4 * η / δ) * ∫ ζ in Xj j, (‖z - ζ‖⁻¹ + 132 / δ)
    else (4 * η / δ) * (28728 * δ ^ 2) * ∫ ζ in Xj j, (‖z - ζ‖ ^ 3)⁻¹
  have hcell_le : ∀ j : Fin N, ‖∫ ζ in Xj j, ((z - ζ)⁻¹ - Q j ζ) * u ζ‖ ≤ M j := by
    intro j
    by_cases hnear : ‖z - ζc j‖ < 5 * δ
    · simp only [M, hnear, ↓reduceIte]
      have hj_mem : j ∈ Jnear := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnear⟩
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le
        ((hint_cb.mono_set ((subset_biUnion_of_mem hj_mem).trans hnear_sub)).const_mul _) ?_
      filter_upwards [ae_restrict_mem (hXj_meas j)] with ζ hζ
      have hQ := hQ_near j z (mem_iInter.mp hzΩ j) ζ (hXj_sub j hζ).2
      rw [norm_mul]
      have hsub_le : ‖(z - ζ)⁻¹ - Q j ζ‖ ≤ ‖z - ζ‖⁻¹ + 132 / δ :=
        (norm_sub_le _ _).trans (by rw [norm_inv]; linarith)
      calc ‖(z - ζ)⁻¹ - Q j ζ‖ * ‖u ζ‖ ≤ (‖z - ζ‖⁻¹ + 132 / δ) * (4 * η / δ) :=
            mul_le_mul hsub_le (hu_bound ζ) (norm_nonneg _) (by positivity)
        _ = (4 * η / δ) * (‖z - ζ‖⁻¹ + 132 / δ) := mul_comm _ _
    · push Not at hnear; simp only [M, not_lt.mpr hnear, ↓reduceIte]
      have hj_mem : j ∈ Jfar := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnear⟩
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le
        ((htail.1.mono_set ((subset_biUnion_of_mem hj_mem).trans hfar_sub)).const_mul _) ?_
      filter_upwards [ae_restrict_mem (hXj_meas j)] with ζ hζ
      have hQ := hQ_far j z hnear ζ (hXj_sub j hζ).2
      rw [norm_mul, norm_sub_rev]
      calc ‖Q j ζ - (z - ζ)⁻¹‖ * ‖u ζ‖ ≤ (28728 * δ ^ 2 / ‖z - ζ‖ ^ 3) * (4 * η / δ) :=
            mul_le_mul hQ (hu_bound ζ) (norm_nonneg _) (by positivity)
        _ = (4 * η / δ) * (28728 * δ ^ 2) * (‖z - ζ‖ ^ 3)⁻¹ := by ring
  have hnear_sum : ∑ j ∈ Jnear, M j ≤ 19056 * π * η := by
    have hrew : ∀ j ∈ Jnear, M j = (4 * η / δ) * ∫ ζ in Xj j, (‖z - ζ‖⁻¹ + 132 / δ) :=
      fun j hj ↦ by simp only [M, (Finset.mem_filter.mp hj).2, ↓reduceIte]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
      ← integral_biUnion_finset Jnear (fun j _ ↦ hXj_meas j) (fun i _ j _ hij ↦ hXj_disj hij)
        (fun j hj ↦ hint_cb.mono_set ((subset_biUnion_of_mem hj).trans hnear_sub))]
    have hmono : (∫ ζ in ⋃ j ∈ Jnear, Xj j, (‖z - ζ‖⁻¹ + 132 / δ)) ≤
        ∫ ζ in closedBall z (6 * δ), (‖z - ζ‖⁻¹ + 132 / δ) :=
      setIntegral_mono_set hint_cb (.of_forall fun _ ↦ by positivity) hnear_sub.eventuallySubset
    have heval : (∫ ζ in closedBall z (6 * δ), (‖z - ζ‖⁻¹ + 132 / δ)) = 4764 * π * δ := by
      rw [integral_add h1_int (integrableOn_const (hs := measure_closedBall_lt_top.ne))]
      have hI1 : (∫ ζ in closedBall z (6 * δ), ‖z - ζ‖⁻¹) = 12 * π * δ := by
        have h := TauCeti.integral_norm_sub_inv_closedBall (by positivity : 0 ≤ 6 * δ) z
        simp_rw [norm_sub_rev] at h; linarith
      have hI2 : (∫ _ in closedBall z (6 * δ), (132 / δ : ℝ)) = 4752 * π * δ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Complex.volume_closedBall,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
          ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ENNReal.toReal_ofReal Real.pi_pos.le]
        field_simp [hδ.ne']; ring
      linarith
    calc (4 * η / δ) * ∫ ζ in ⋃ j ∈ Jnear, Xj j, (‖z - ζ‖⁻¹ + 132 / δ)
        ≤ (4 * η / δ) * (4764 * π * δ) := heval ▸ mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 19056 * π * η := by field_simp [hδ.ne']; ring
  have hfar_sum : ∑ j ∈ Jfar, M j ≤ 57456 * π * η := by
    have hrew : ∀ j ∈ Jfar,
        M j = (4 * η / δ) * (28728 * δ ^ 2) * ∫ ζ in Xj j, (‖z - ζ‖ ^ 3)⁻¹ := fun j hj ↦ by
      simp only [M, not_lt.mpr (Finset.mem_filter.mp hj).2, ↓reduceIte]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
      ← integral_biUnion_finset Jfar (fun j _ ↦ hXj_meas j) (fun i _ j _ hij ↦ hXj_disj hij)
        (fun j hj ↦ htail.1.mono_set ((subset_biUnion_of_mem hj).trans hfar_sub))]
    have hmono : (∫ ζ in ⋃ j ∈ Jfar, Xj j, (‖z - ζ‖ ^ 3)⁻¹) ≤
        ∫ ζ in (ball z (4 * δ))ᶜ, (‖z - ζ‖ ^ 3)⁻¹ :=
      setIntegral_mono_set htail.1 (.of_forall fun _ ↦ by positivity) hfar_sub.eventuallySubset
    calc (4 * η / δ) * (28728 * δ ^ 2) * ∫ ζ in ⋃ j ∈ Jfar, Xj j, (‖z - ζ‖ ^ 3)⁻¹
        ≤ (4 * η / δ) * (28728 * δ ^ 2) * (2 * π / (4 * δ)) :=
          htail.2 ▸ mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 57456 * π * η := by field_simp [hδ.ne']; ring
  have hΦg : ‖Φ z - g z‖ ≤ 76512 * η := by
    rw [hdiff_rep, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hsum_le : ‖∑ j : Fin N, ∫ ζ in Xj j, ((z - ζ)⁻¹ - Q j ζ) * u ζ‖ ≤ 76512 * π * η := by
      calc _ ≤ ∑ j : Fin N, ‖∫ ζ in Xj j, ((z - ζ)⁻¹ - Q j ζ) * u ζ‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, M j := Finset.sum_le_sum fun j _ ↦ hcell_le j
        _ = (∑ j ∈ Jnear, M j) + ∑ j ∈ Jfar, M j := hsum_split M
        _ ≤ 19056 * π * η + 57456 * π * η := add_le_add hnear_sum hfar_sum
        _ = 76512 * π * η := by ring
    calc π⁻¹ * ‖∑ j : Fin N, ∫ ζ in Xj j, ((z - ζ)⁻¹ - Q j ζ) * u ζ‖
        ≤ π⁻¹ * (76512 * π * η) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 76512 * η := by field_simp [Real.pi_ne_zero]
  calc ‖f z - g z‖ = ‖(F z - Φ z) + (Φ z - g z)‖ := by rw [← hFeq hzK]; ring_nf
    _ ≤ ‖Φ z - F z‖ + ‖Φ z - g z‖ := by rw [← norm_sub_rev (F z)]; exact norm_add_le _ _
    _ ≤ η + 76512 * η := add_le_add (hΦ_approx z) hΦg
    _ < ε := by simp only [η]; linarith

/-- Connected-complement specialization of
`Complex.exists_differentiableOn_open_nhds_norm_sub_lt`. -/
theorem exists_differentiableOn_open_nhds_norm_sub_lt_of_isConnected_compl {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsConnected Kᶜ) {f : ℂ → ℂ} (hfc : ContinuousOn f K)
    (hfd : DifferentiableOn ℂ f (interior K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℂ) (g : ℂ → ℂ), IsOpen Ω ∧ K ⊆ Ω ∧ DifferentiableOn ℂ g Ω ∧
      ∀ z ∈ K, ‖f z - g z‖ < ε :=
  exists_differentiableOn_open_nhds_norm_sub_lt hK
    (TauCeti.filledHull_eq_self hKc.isPreconnected fun hb ↦
      NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self K) ▸ hK.isBounded.union hb))
    hfc hfd hε

end Complex
