module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Gamma–Laplace Vertical Bounds and `L²` Convolution Operator Bounds

This module provides two domain-agnostic analytic building blocks used by the Stein–Tomas
interpolation kernel in `PaperLib.Analysis.FourierRestriction.SteinTomasKernel`:

1. **Gamma–Laplace identity and vertical inverse-Gamma bound**:
   `inv_norm_Gamma_one_add_mul_I_le` (`‖Γ(1 + i s)‖⁻¹ ≤ exp(π |s| / 2)` for all `s ∈ ℝ`),
   `norm_one_sub_two_pi_mul_I_cpow_le`, and `integral_Ioi_cexp_neg_mul_cpow_mul_I`
   (`∫_{u > 0} e^{-w u} u^{i s} du = Γ(1 + i s) w^{-(1 + i s)}` for `Re w > 0`), proved by
   analytic continuation from the positive real axis.
2. **Additional `L²` convolution operator bounds for `MeasureTheory.Lp.addConvolutionL`**:
   the `L¹ → L^∞` bound from a uniform pointwise kernel bound, the Plancherel `L² → L²` operator
   norm bound via `‖𝓕 K‖_∞`, and the exact inner-product kernel formula
   `⟪g, Lp.addConvolutionL volume 2 (hK.toL1 K) f⟫ = ∫ K(t) (∫ conj(g(x)) f(x - t) dx) dt`.

## Main declarations

* `Microlocal.inv_norm_Gamma_one_add_mul_I_le`
* `Microlocal.norm_one_sub_two_pi_mul_I_cpow_le`
* `Microlocal.integrableOn_cexp_neg_mul_cpow_mul_I`
* `Microlocal.integral_Ioi_cexp_neg_mul_cpow_mul_I`
* `Microlocal.eLpNorm_addConvolutionL_top_le`, `Microlocal.norm_addConvolutionL_le_of_fourier_le`,
  `Microlocal.norm_integral_conj_mul_sub_le`, `Microlocal.inner_addConvolutionL_eq_integral`

## References

* Tomás Godoy, Pablo Rocha, *A decay estimate for the Fourier transform of certain singular
  measures in $\mathbb{R}^{4}$ and applications*, arXiv:2204.11347 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace Microlocal

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### Section 1: Gamma–Laplace Identity and Elementary Complex Power Bounds -/

section GammaLaplace

/-- Elementary hyperbolic bound: `sinh x ≤ x * exp x` for all `x ≥ 0`. -/
private lemma sinh_le_mul_exp {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.exp x := by
  let h : ℝ → ℝ := fun t ↦ t * Real.exp t - Real.sinh t
  have hderiv : ∀ t, HasDerivAt h (t * Real.exp t + (Real.exp t - Real.exp (-t)) / 2) t :=
    fun t ↦ by
      have h1 : HasDerivAt h (1 * Real.exp t + t * Real.exp t - Real.cosh t) t :=
        ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).sub (Real.hasDerivAt_sinh t)
      have h2 : 1 * Real.exp t + t * Real.exp t - Real.cosh t =
          t * Real.exp t + (Real.exp t - Real.exp (-t)) / 2 := by
        rw [Real.cosh_eq]; ring
      rwa [h2] at h1
  have hmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        have h1 : 0 ≤ t * Real.exp t := mul_nonneg ht.le (Real.exp_pos t).le
        have h2 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [ht.out])
        linarith
  have h0 : h 0 ≤ h x := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [h, zero_mul, Real.sinh_zero, sub_self, sub_nonneg] at h0
  exact h0

/-- Uniform vertical-line lower bound for `Γ(1 + i s)`: for every `s : ℝ`,
`‖Γ(1 + i s)‖⁻¹ ≤ exp (π * |s| / 2)`. -/
theorem inv_norm_Gamma_one_add_mul_I_le (s : ℝ) :
    ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp (π * |s| / 2) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hsi_ne : ((s : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero
    have hG_add : Complex.Gamma (1 + (s : ℂ) * Complex.I) =
        ((s : ℂ) * Complex.I) * Complex.Gamma ((s : ℂ) * Complex.I) := by
      rw [add_comm, Complex.Gamma_add_one _ hsi_ne]
    have hsq : ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖ ^ 2 =
        (π * |s|) / Real.sinh (π * |s|) := by
      rw [hG_add, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, mul_pow, sq |s|, mul_assoc, Complex.abs_mul_norm_Gamma_mul_I_sq_eq hs]
      ring
    have hps_pos : 0 < π * |s| := mul_pos Real.pi_pos (abs_pos.mpr hs)
    have hsinh_pos : 0 < Real.sinh (π * |s|) := Real.sinh_pos_iff.mpr hps_pos
    have hexp_le : Real.exp (-(π * |s|)) ≤ ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖ ^ 2 := by
      rw [hsq, Real.exp_neg, le_div_iff₀ hsinh_pos]
      calc (Real.exp (π * |s|))⁻¹ * Real.sinh (π * |s|)
          ≤ (Real.exp (π * |s|))⁻¹ * (π * |s| * Real.exp (π * |s|)) :=
            mul_le_mul_of_nonneg_left (sinh_le_mul_exp hps_pos.le) (by positivity)
        _ = π * |s| := by field_simp [(Real.exp_pos _).ne']
    have hnorm_ge : Real.exp (-(π * |s| / 2)) ≤ ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [← Real.exp_natCast_mul, show (2 : ℕ) * -(π * |s| / 2) = -(π * |s|) by push_cast; ring]
      exact hexp_le
    rw [show Real.exp (π * |s| / 2) = (Real.exp (-(π * |s| / 2)))⁻¹ by
      rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ (Real.exp_pos _) hnorm_ge

/-- Norm bound for `(1 - 2π i x) ^ ζ` in terms of `Re ζ ≤ a` (`0 ≤ a`) and `|Im ζ|`. -/
theorem norm_one_sub_two_pi_mul_I_cpow_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) {ζ : ℂ} (hζ : ζ.re ≤ a) :
    ‖(1 - ((2 * π * x : ℝ) : ℂ) * Complex.I) ^ ζ‖ ≤
      (1 + 2 * π * |x|) ^ a * Real.exp (π / 2 * |ζ.im|) := by
  set u : ℂ := 1 - ((2 * π * x : ℝ) : ℂ) * Complex.I
  have hu_re : u.re = 1 := by simp [u]
  have hu_ne : u ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hu_re] at this
  have hu_norm_ge : 1 ≤ ‖u‖ := by
    have h1 := Complex.abs_re_le_norm u
    rw [hu_re, abs_one] at h1; exact h1
  have hu_norm_le : ‖u‖ ≤ 1 + 2 * π * |x| := by
    calc ‖u‖ ≤ ‖(1 : ℂ)‖ + ‖((2 * π * x : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = 1 + |2 * π * x| := by simp [Real.norm_eq_abs]
      _ = 1 + 2 * π * |x| := by
          rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have harg : |u.arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hu_re]))
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.norm_exp]
  have hre_eq : (Complex.log u * ζ).re = Real.log ‖u‖ * ζ.re - u.arg * ζ.im := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im]
  rw [hre_eq, sub_eq_add_neg, Real.exp_add]
  have h1 : Real.exp (Real.log ‖u‖ * ζ.re) = ‖u‖ ^ ζ.re := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hu_norm_ge)]
  rw [h1]
  have hpow : ‖u‖ ^ ζ.re ≤ (1 + 2 * π * |x|) ^ a :=
    (Real.rpow_le_rpow_of_exponent_le hu_norm_ge hζ).trans
      (Real.rpow_le_rpow (zero_le_one.trans hu_norm_ge) hu_norm_le ha)
  have hexp : Real.exp (-(u.arg * ζ.im)) ≤ Real.exp (π / 2 * |ζ.im|) :=
    Real.exp_le_exp.mpr <| calc -(u.arg * ζ.im) ≤ |-(u.arg * ζ.im)| := le_abs_self _
      _ = |u.arg| * |ζ.im| := by rw [abs_neg, abs_mul]
      _ ≤ π / 2 * |ζ.im| := mul_le_mul_of_nonneg_right harg.le (abs_nonneg _)
  exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)

/-- Continuity of `u ↦ (u : ℂ) ^ (i s)` on `(0, ∞)`. -/
private lemma continuousOn_ofReal_cpow_mul_I (s : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ ((s : ℂ) * Complex.I)) (Ioi 0) := fun u (hu : 0 < u) ↦
  ((differentiableAt_id.cpow_const (Or.inl (by simpa using hu))).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- Integrability of `u ↦ exp (-w * u) * u ^ (i s)` on `(0, ∞)` when `0 < w.re`. -/
theorem integrableOn_cexp_neg_mul_cpow_mul_I {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I))
      (Ioi 0) volume := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-w.re * u)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn
        (fun u : ℝ ↦ Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I)) (Ioi 0) :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
        (continuousOn_ofReal_cpow_mul_I s)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp [Real.rpow_zero, mul_comm]

/-- Complex Laplace–Gamma identity on the open right half-plane `0 < w.re`:
`∫_{u > 0} exp (-w * u) * u ^ (i s) du = Γ(1 + i s) * w ^ (-(1 + i s))`. -/
theorem integral_Ioi_cexp_neg_mul_cpow_mul_I {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I) =
      Complex.Gamma (1 + (s : ℂ) * Complex.I) * w ^ (-(1 + (s : ℂ) * Complex.I)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let F : ℂ → ℂ := fun z ↦
    ∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I)
  let G : ℂ → ℂ := fun z ↦
    Complex.Gamma (1 + (s : ℂ) * Complex.I) * z ^ (-(1 + (s : ℂ) * Complex.I))
  have hF_diff : DifferentiableOn ℂ F U := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    let δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀
    have hball_re : ∀ z ∈ ball z₀ δ, δ ≤ z.re := fun z hz ↦ by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have h2 : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h3 := (abs_lt.mp (h1.trans_lt h2)).1
      dsimp only [δ] at h3 ⊢; linarith
    let f : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I)
    let f' : ℂ → ℝ → ℂ := fun z u ↦
      -(u : ℂ) * Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I)
    let bound : ℝ → ℝ := fun u ↦ u * Real.exp (-δ * u)
    have hbound_int : IntegrableOn bound (Ioi 0) volume := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num)
        one_pos hδ
      exact h.congr_fun (fun u (hu : 0 < u) ↦ by simp [bound, neg_mul]) measurableSet_Ioi
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := f) (F' := f') (x₀ := z₀) (s := ball z₀ δ) (bound := bound)
      (ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z ↦
        (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
          (continuousOn_ofReal_cpow_mul_I s)).aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_cexp_neg_mul_cpow_mul_I hz₀ s)
      ((((Complex.continuous_ofReal.neg.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn).mul
          (continuousOn_ofReal_cpow_mul_I s)).aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.le,
          Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hu]
        simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, mul_one,
          Real.rpow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hball_re z hz])) hu.le)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ z _
        have h1 : HasDerivAt (fun ζ : ℂ ↦ -ζ * (u : ℂ)) (-(u : ℂ)) z := by
          simpa using (hasDerivAt_id z).neg.mul_const (u : ℂ)
        have h2 : HasDerivAt (fun ζ : ℂ ↦ Complex.exp (-ζ * (u : ℂ)))
            (Complex.exp (-z * (u : ℂ)) * -(u : ℂ)) z := h1.cexp
        have h3 := h2.mul_const ((u : ℂ) ^ ((s : ℂ) * Complex.I))
        have hmul_eq : Complex.exp (-z * (u : ℂ)) * -(u : ℂ) * (u : ℂ) ^ ((s : ℂ) * Complex.I) =
            f' z u := by dsimp only [f']; ring
        rwa [hmul_eq] at h3)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun z (hz : 0 < z.re) ↦ by
    have hslit : z ∈ Complex.slitPlane := Or.inl hz
    exact ((differentiableAt_id.cpow_const hslit).const_mul _).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr ↦ by
    have hchange := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * (t : ℂ) ^ ((s : ℂ) * Complex.I)) 0 hr
    rw [mul_zero] at hchange
    have hG_eq : Complex.Gamma (1 + (s : ℂ) * Complex.I) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * (t : ℂ) ^ ((s : ℂ) * Complex.I) := by
      rw [Complex.Gamma_eq_integral (by simp : 0 < (1 + (s : ℂ) * Complex.I).re),
        Complex.GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [add_sub_cancel_left]
    have hr_cpow : ∀ t : ℝ, 0 < t →
        ((r * t : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) =
          (r : ℂ) ^ ((s : ℂ) * Complex.I) * (t : ℂ) ^ ((s : ℂ) * Complex.I) := fun t ht ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hr.le]
    have hF_eval : F (r : ℂ) =
        ((r : ℂ) ^ ((s : ℂ) * Complex.I))⁻¹ *
          ∫ u in Ioi (0 : ℝ), Complex.exp (-((r * u : ℝ) : ℂ)) *
            ((r * u : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [hr_cpow u hu]
      have hne : (r : ℂ) ^ ((s : ℂ) * Complex.I) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, _⟩; exact hr.ne' (Complex.ofReal_eq_zero.mp h0)
      push_cast; field_simp [hne]
    rw [hF_eval, hchange, ← hG_eq, real_smul, Complex.ofReal_inv]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp_split : (r : ℂ) ^ (-(1 + (s : ℂ) * Complex.I)) =
        (r : ℂ)⁻¹ * ((r : ℂ) ^ ((s : ℂ) * Complex.I))⁻¹ := by
      rw [neg_add, Complex.cpow_add _ _ hrC, Complex.cpow_neg_one, Complex.cpow_neg]
    dsimp only [G]
    rw [hexp_split]; ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro s_nhds hs_nhds
    rw [mem_nhdsWithin] at hs_nhds
    obtain ⟨V, hV_open, h1V, hV_sub⟩ := hs_nhds
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let r : ℝ := 1 + ε / 2
    have hr_pos : 0 < r := by positivity
    refine ⟨(r : ℂ), hV_sub ⟨hball ?_, ?_⟩, hreal r hr_pos⟩
    · simp only [Metric.mem_ball, dist_eq_norm, r]
      rw [show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, r]
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conn (by simp [U] : (1 : ℂ) ∈ U)
    hfreq hw

end GammaLaplace

/-! ### Section 2: `L²` Convolution Operator Bounds and Plancherel Norm Bound -/

section ConvolutionCLM

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- `L¹ → L^∞` bound for `Lp.addConvolutionL` from a uniform pointwise bound `‖K x‖ ≤ B`. -/
theorem eLpNorm_addConvolutionL_top_le {K : X → ℂ} (hK : Integrable K volume) {B : ℝ}
    (hKB : ∀ x, ‖K x‖ ≤ B) (f : Lp ℂ 2 (volume : Measure X)) :
    eLpNorm (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) f) ∞ volume ≤
      ENNReal.ofReal B * eLpNorm f 1 volume := by
  have hae : (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) f : X → ℂ) =ᵐ[volume]
      (K ⋆[lsmul ℂ ℂ] (f : X → ℂ)) := by
    simpa only [convolution_congr (lsmul ℂ ℂ) hK.coeFn_toL1 Filter.EventuallyEq.rfl] using
      Lp.coeFn_addConvolutionL (hK.toL1 K) f
  have hcm := hK.aestronglyMeasurable.convolution (lsmul ℂ ℂ) (Lp.aestronglyMeasurable f)
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hcm,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  refine (MeasureTheory.enorm_convolution_le_lintegral (lsmul ℂ ℂ) volume x).trans ?_
  have hlsmul_norm : ‖(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (opNorm_lsmul_le (𝕜 := ℂ) (E := ℂ))
  calc ‖(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ * ∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ
      ≤ 1 * ∫⁻ t, ENNReal.ofReal B * ‖f (x - t)‖ₑ := by
        refine mul_le_mul' hlsmul_norm (lintegral_mono fun t ↦ ?_)
        have hKt : ‖K t‖ₑ ≤ ENNReal.ofReal B := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hKB t)
        exact mul_le_mul_left hKt _
    _ = ENNReal.ofReal B * ∫⁻ t, ‖f (x - t)‖ₑ := by
        rw [one_mul]
        exact lintegral_const_mul'' _ ((Lp.aestronglyMeasurable f).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).eNorm
    _ = ENNReal.ofReal B * ∫⁻ t, ‖f t‖ₑ := by
        rw [(Measure.measurePreserving_sub_left volume x).lintegral_comp_emb
          (measurableEmbedding_subLeft x) (fun t ↦ ‖f t‖ₑ)]

/-- Plancherel `L²` norm bound for `Lp.addConvolutionL` applied to a Schwartz function. -/
private lemma norm_addConvolutionL_schwartz_le {K : X → ℂ} (hK : Integrable K volume) {M : ℝ}
    (hM : 0 ≤ M) (hKM : ∀ ξ, ‖𝓕 K ξ‖ ≤ M) (φ : SchwartzMap X ℂ) :
    ‖Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) (φ.toLp 2)‖ ≤ M * ‖φ.toLp 2‖ := by
  let φf : X → ℂ := φ
  have hconv_int : Integrable (K ⋆[mul ℂ ℂ] φf) volume :=
    hK.integrable_convolution (mul ℂ ℂ) φ.integrable
  have hconv_mem2 : MemLp (K ⋆[mul ℂ ℂ] φf) 2 volume :=
    hK.memLp_convolution (mul ℂ ℂ) (φ.memLp 2 two_ne_zero volume) one_le_two
  have hlsmul_eq : (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) = mul ℂ ℂ := by ext; simp
  have hconv_ae : (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) (φ.toLp 2) : X → ℂ)
      =ᵐ[volume] (K ⋆[mul ℂ ℂ] φf) := by
    rw [φ.toLp_of_ne_zero two_ne_zero]
    simpa only [hlsmul_eq] using
      Lp.coeFn_addConvolutionL_toL1_toLp hK (φ.memLp 2 two_ne_zero volume)
  have hfourier_eq : 𝓕 (K ⋆[mul ℂ ℂ] φf) = fun ξ ↦ 𝓕 K ξ * 𝓕 φf ξ :=
    funext fun ξ ↦ Real.fourier_mul_convolution_eq hK φ.integrable ξ
  have hpl_conv : eLpNorm (𝓕 (K ⋆[mul ℂ ℂ] φf)) 2 volume = eLpNorm (K ⋆[mul ℂ ℂ] φf) 2 volume :=
    hconv_int.eLpNorm_fourier_two_eq hconv_mem2
  have hpl_phi : eLpNorm (𝓕 φf) 2 volume = eLpNorm φf 2 volume :=
    φ.integrable.eLpNorm_fourier_two_eq (φ.memLp 2 two_ne_zero volume)
  have hle_mul : eLpNorm (fun ξ ↦ 𝓕 K ξ * 𝓕 φf ξ) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (𝓕 φf) 2 volume := by
    have hle1 : eLpNorm (fun ξ ↦ 𝓕 K ξ * 𝓕 φf ξ) 2 volume ≤
        eLpNorm (fun ξ ↦ M * ‖𝓕 φf ξ‖) 2 volume :=
      eLpNorm_mono (hK.continuous_fourier.mul φ.integrable.continuous_fourier).aestronglyMeasurable
        fun ξ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hKM ξ) (norm_nonneg _)
    have hsmul : (fun ξ ↦ M * ‖𝓕 φf ξ‖) = M • fun ξ ↦ ‖𝓕 φf ξ‖ := rfl
    refine hle1.trans ?_
    rw [hsmul, eLpNorm_const_smul,
      eLpNorm_norm _ φ.integrable.continuous_fourier.aestronglyMeasurable,
      ← ofReal_norm, Real.norm_of_nonneg hM]
  have h1 : eLpNorm (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) (φ.toLp 2)) 2 volume =
      eLpNorm (K ⋆[mul ℂ ℂ] φf) 2 volume :=
    eLpNorm_congr_ae hconv_ae
  have h2 : eLpNorm (K ⋆[mul ℂ ℂ] φf) 2 volume ≤ ENNReal.ofReal M * eLpNorm φf 2 volume := by
    rw [← hpl_conv, hfourier_eq, ← hpl_phi]; exact hle_mul
  have h3 : eLpNorm φf 2 volume = eLpNorm (φ.toLp 2) 2 volume :=
    (eLpNorm_congr_ae (φ.coeFn_toLp two_ne_zero)).symm
  have hle_eLp : eLpNorm (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) (φ.toLp 2)) 2
      volume ≤ ENNReal.ofReal M * eLpNorm (φ.toLp 2) 2 volume := by
    rw [h1, ← h3]; exact h2
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle_eLp

/-- **Plancherel `L² → L²` norm bound** for `Lp.addConvolutionL`: if `‖𝓕 K ξ‖ ≤ M` for all `ξ`,
then `‖Lp.addConvolutionL volume 2 (hK.toL1 K)‖ ≤ M`. -/
theorem norm_addConvolutionL_le_of_fourier_le {K : X → ℂ} (hK : Integrable K volume) {M : ℝ}
    (hM : 0 ≤ M) (hKM : ∀ ξ, ‖𝓕 K ξ‖ ≤ M) :
    ‖Lp.addConvolutionL (X := ℂ) (volume : Measure X) 2 (hK.toL1 K)‖ ≤ M := by
  refine opNorm_le_bound _ hM fun f ↦ ?_
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_le (Lp.addConvolutionL (X := ℂ) (volume : Measure X) 2 (hK.toL1 K)).continuous.norm
      (continuous_const.mul continuous_norm)) fun φ ↦ ?_
  exact norm_addConvolutionL_schwartz_le hK hM hKM φ

/-- Cauchy–Schwarz bound for translated `L²` norms: `∫ ‖g x‖ * ‖f (x - t)‖ ≤ ‖g‖ * ‖f‖`. -/
private lemma integral_norm_mul_norm_sub_le (f g : Lp ℂ 2 (volume : Measure X)) (t : X) :
    ∫ x, ‖g x‖ * ‖f (x - t)‖ ≤ ‖g‖ * ‖f‖ := by
  have hf_t : MemLp (fun x ↦ f (x - t)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume t)
  set gn : Lp ℝ 2 (volume : Measure X) := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  set fn : Lp ℝ 2 (volume : Measure X) := hf_t.norm.toLp (fun x ↦ ‖f (x - t)‖)
  have hgn_norm : ‖gn‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable g)]
  have hfn_norm : ‖fn‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf_t.norm.coeFn_toLp,
      eLpNorm_norm _ hf_t.aestronglyMeasurable]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (g := (f : X → ℂ)) (Lp.aestronglyMeasurable f)
        (measurePreserving_sub_right volume t))
  have hinner : ⟪gn, fn⟫_ℝ = ∫ x, ‖g x‖ * ‖f (x - t)‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp, hf_t.norm.coeFn_toLp] with x hgx hfx
    rw [hgx, hfx, RCLike.inner_apply, conj_trivial, mul_comm]
  calc ∫ x, ‖g x‖ * ‖f (x - t)‖ = ⟪gn, fn⟫_ℝ := hinner.symm
    _ ≤ ‖⟪gn, fn⟫_ℝ‖ := le_abs_self _
    _ ≤ ‖gn‖ * ‖fn‖ := norm_inner_le_norm gn fn
    _ = ‖g‖ * ‖f‖ := by rw [hgn_norm, hfn_norm]

/-- Uniform bound on the `L²` correlation function `t ↦ ∫ conj(g(x)) * f(x - t) dx`. -/
theorem norm_integral_conj_mul_sub_le (f g : Lp ℂ 2 (volume : Measure X)) (t : X) :
    ‖∫ x, starRingEnd ℂ (g x) * f (x - t)‖ ≤ ‖g‖ * ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Complex.norm_conj] using integral_norm_mul_norm_sub_le f g t

/-- Inner-product kernel representation of `Lp.addConvolutionL`:
`⟪g, Lp.addConvolutionL volume 2 (hK.toL1 K) f⟫_ℂ` equals
`∫ t, K t * ∫ x, starRingEnd ℂ (g x) * f (x - t)`. -/
theorem inner_addConvolutionL_eq_integral {K : X → ℂ} (hK : Integrable K volume)
    (f g : Lp ℂ 2 (volume : Measure X)) :
    ⟪g, Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) f⟫_ℂ =
      ∫ t, K t * ∫ x, starRingEnd ℂ (g x) * f (x - t) := by
  have hae : (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) f : X → ℂ) =ᵐ[volume]
      (K ⋆[lsmul ℂ ℂ] (f : X → ℂ)) := by
    simpa only [convolution_congr (lsmul ℂ ℂ) hK.coeFn_toL1 Filter.EventuallyEq.rfl] using
      Lp.coeFn_addConvolutionL (hK.toL1 K) f
  have hprod_int : Integrable (fun p : X × X ↦ starRingEnd ℂ (g p.1) * (K p.2 * f (p.1 - p.2)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun p : X × X ↦ starRingEnd ℂ (g p.1) * (K p.2 * f (p.1 - p.2)))
        (volume.prod volume) := by
      have hg_m : AEStronglyMeasurable
          (fun p : X × X ↦ starRingEnd ℂ (g p.1)) (volume.prod volume) :=
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).comp_fst
      have hK_m : AEStronglyMeasurable (fun p : X × X ↦ K p.2) (volume.prod volume) :=
        hK.aestronglyMeasurable.comp_snd
      have hf_m : AEStronglyMeasurable (fun p : X × X ↦ f (p.1 - p.2)) (volume.prod volume) :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)
      exact hg_m.mul (hK_m.mul hf_m)
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · have hf_t : MemLp (fun x ↦ f (x - t)) 2 volume :=
        (Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume t)
      have hg_c : MemLp (fun x ↦ starRingEnd ℂ (g x)) 2 volume :=
        (Lp.memLp g).of_le_mul
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
          (c := 1) (ae_of_all _ fun x ↦ by simp)
      have hmul_int : Integrable (fun x ↦ starRingEnd ℂ (g x) * f (x - t)) volume :=
        hg_c.integrable_mul hf_t
      simpa [mul_left_comm] using hmul_int.const_mul (K t)
    · refine (hK.norm.mul_const (‖g‖ * ‖f‖)).mono' ?_ (ae_of_all _ fun t ↦ ?_)
      · exact (hmeas.norm.comp_measurePreserving
          Measure.measurePreserving_swap).integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ x, ‖starRingEnd ℂ (g x) * (K t * f (x - t))‖
            = ‖K t‖ * ∫ x, ‖g x‖ * ‖f (x - t)‖ := by
              rw [← integral_const_mul]
              congr 1; ext x; simp; ring
          _ ≤ ‖K t‖ * (‖g‖ * ‖f‖) :=
              mul_le_mul_of_nonneg_left (integral_norm_mul_norm_sub_le f g t) (norm_nonneg _)
  rw [L2.inner_def]
  calc ∫ x, ⟪g x, (Lp.addConvolutionL (volume : Measure X) 2 (hK.toL1 K) f : X → ℂ) x⟫_ℂ
      = ∫ x, starRingEnd ℂ (g x) * (K ⋆[lsmul ℂ ℂ] (f : X → ℂ)) x := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
    _ = ∫ x, ∫ t, starRingEnd ℂ (g x) * (K t * f (x - t)) := by
        congr 1; ext x; simp [convolution, ← integral_const_mul]
    _ = ∫ t, ∫ x, starRingEnd ℂ (g x) * (K t * f (x - t)) :=
        integral_integral_swap hprod_int
    _ = ∫ t, K t * ∫ x, starRingEnd ℂ (g x) * f (x - t) := by
        congr 1; ext t; rw [← integral_const_mul]; congr 1; ext x; ring

end ConvolutionCLM

end Microlocal
