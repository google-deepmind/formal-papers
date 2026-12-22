module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.MellinInversion

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.MeasureTheory.Integral.Exp.Decay
import PaperLib.Analysis.SpecialFunctions.VerticalStirling

/-!
# One-Dimensional Mellin-Barnes Contour Shifting and Cahen-Mellin Integrals

This module develops normalized vertical-line contour integrals
`(2 * π)⁻¹ * ∫ y : ℝ, f (c + y * I)` in the complex plane, simple-pole residue formulas for Euler's
Gamma function at the nonpositive integers, general one-dimensional vertical-line contour shifting
across finitely many simple poles via Cauchy's rectangle theorem and rational pole-subtraction
kernels, and the classical and generalized Cahen-Mellin exponential integrals together with power
series recovery by leftward contour shifting.

## Main declarations

* `Complex.verticalIntegral`: normalized vertical-line integral
  `(2 * π)⁻¹ * ∫ y : ℝ, f (c + y * I)`.
* `Complex.verticalIntegral_neg_var`, `Complex.verticalIntegral_mul_var`,
  `Complex.verticalIntegral_scale_var`, `Complex.mellinInv_eq_verticalIntegral`:
  reflection, scaling, and inverse-Mellin compatibility for `Complex.verticalIntegral`.
* `Complex.Gamma_mul_add_natCast_eq`, `Complex.tendsto_mul_Gamma_neg_natCast`,
  `Complex.analyticAt_inv_Gamma`: exact finite-shift quotient, simple-pole residues
  `(-1) ^ n / n!` at `z = -n`, and global complex analyticity of `(Complex.Gamma ·)⁻¹`.
* `Complex.verticalIntegral_eq_of_differentiableOn_strip`,
  `Complex.verticalIntegral_sub_eq_sum_residues_complex`,
  `Complex.verticalIntegral_sub_eq_sum_residues`,
  `Complex.verticalIntegral_sub_eq_residue`: pole-free and finite simple-pole vertical contour
  shifting under horizontal strip decay.
* `Complex.integrable_Gamma_mul_cpow_neg_vertical`,
  `Complex.verticalIntegral_Gamma_mul_cpow_neg`,
  `Complex.verticalIntegral_Gamma_mul_cpow_neg_complex`,
  `Complex.verticalIntegral_scaled_Gamma`, `Complex.verticalIntegral_scaled_Gamma_ofReal`,
  `Complex.verticalIntegral_scaled_Gamma_neg_div`,
  `Complex.verticalIntegral_scaled_Gamma_pos`: vertical integrability, real and right-half-plane
  Cahen-Mellin integrals, and scaled Bateman Mellin-Barnes exponential transforms.
* `Complex.verticalIntegral_Gamma_one`,
  `Complex.verticalIntegral_Gamma_mul_one_add_I_cpow_neg`,
  `Complex.verticalIntegral_Gamma_neg_half`: concrete evaluations and a residue-shifted integral.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin-Barnes Integrals*, Encyclopedia of
  Mathematics and its Applications, vol. 85, Cambridge University Press, 2001, Chapters 2–4.
* A. Erdélyi, W. Magnus, F. Oberhettinger, and F. G. Tricomi, *Tables of Integral Transforms*,
  Vol. 1, McGraw-Hill, 1954, Section 6.3.
* Gaetano Agazzotti, Jean-Philippe Aguilar, *Fast and explicit European option pricing under
  tempered stable processes*, arXiv:2510.01211 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology
open scoped Interval Real ComplexConjugate

namespace Complex

section VerticalIntegral

/-- Normalized Mellin-Barnes vertical-line integral `(2 * π)⁻¹ * ∫ y : ℝ, f (c + y * I)`,
representing `(2 * π * i)⁻¹ * ∫_{c - i∞}^{c + i∞} f(s) ds`. -/
def verticalIntegral (c : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, f ((c : ℂ) + (y : ℂ) * I)

/-- Unfolding identity for `Complex.verticalIntegral`. -/
theorem verticalIntegral_def (c : ℝ) (f : ℂ → ℂ) :
    verticalIntegral c f = (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, f ((c : ℂ) + (y : ℂ) * I) := by
  rfl

/-- The vertical contour integral of the zero function vanishes. -/
@[simp]
theorem verticalIntegral_zero (c : ℝ) : verticalIntegral c (fun _ ↦ 0) = 0 := by
  simp [verticalIntegral]

/-- Pointwise congruence of `verticalIntegral` along the vertical line `c + ℝ * I`. -/
theorem verticalIntegral_congr {c : ℝ} {f g : ℂ → ℂ}
    (h : ∀ y : ℝ, f ((c : ℂ) + (y : ℂ) * I) = g ((c : ℂ) + (y : ℂ) * I)) :
    verticalIntegral c f = verticalIntegral c g := by
  simp only [verticalIntegral, integral_congr_ae (Filter.Eventually.of_forall h)]

/-- Negation linearity of `verticalIntegral`. -/
theorem verticalIntegral_neg (c : ℝ) (f : ℂ → ℂ) :
    verticalIntegral c (fun s ↦ -f s) = -verticalIntegral c f := by
  simp [verticalIntegral, integral_neg]

/-- Left scalar linearity of `verticalIntegral`. -/
theorem verticalIntegral_const_mul (c : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    verticalIntegral c (fun s ↦ a * f s) = a * verticalIntegral c f := by
  simp only [verticalIntegral, integral_const_mul]
  ring

/-- Right scalar linearity of `verticalIntegral`. -/
theorem verticalIntegral_mul_const (c : ℝ) (f : ℂ → ℂ) (a : ℂ) :
    verticalIntegral c (fun s ↦ f s * a) = verticalIntegral c f * a := by
  simp only [verticalIntegral, integral_mul_const]
  ring

/-- Additivity of `verticalIntegral` for vertically integrable integrands. -/
theorem verticalIntegral_add {c : ℝ} {f g : ℂ → ℂ}
    (hf : Integrable (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)))
    (hg : Integrable (fun y : ℝ ↦ g ((c : ℂ) + (y : ℂ) * I))) :
    verticalIntegral c (fun s ↦ f s + g s) = verticalIntegral c f + verticalIntegral c g := by
  simp only [verticalIntegral, integral_add hf hg, mul_add]

/-- Subtractivity of `verticalIntegral` for vertically integrable integrands. -/
theorem verticalIntegral_sub {c : ℝ} {f g : ℂ → ℂ}
    (hf : Integrable (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)))
    (hg : Integrable (fun y : ℝ ↦ g ((c : ℂ) + (y : ℂ) * I))) :
    verticalIntegral c (fun s ↦ f s - g s) = verticalIntegral c f - verticalIntegral c g := by
  simp only [verticalIntegral, integral_sub hf hg, mul_sub]

/-- Finite-sum linearity of `verticalIntegral` for vertically integrable summands. -/
theorem verticalIntegral_finset_sum {ι : Type*} (S : Finset ι) (c : ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Integrable (fun y : ℝ ↦ f i ((c : ℂ) + (y : ℂ) * I))) :
    verticalIntegral c (fun s ↦ ∑ i ∈ S, f i s) = ∑ i ∈ S, verticalIntegral c (f i) := by
  simp only [verticalIntegral]
  rw [integral_finsetSum S hf, Finset.mul_sum]

/-- Vertical translation invariance along the imaginary axis: shifting `s ↦ s + t * I` for `t ∈ ℝ`
leaves `verticalIntegral c` unchanged. -/
theorem verticalIntegral_im_add (c t : ℝ) (f : ℂ → ℂ) :
    verticalIntegral c (fun s ↦ f (s + (t : ℂ) * I)) = verticalIntegral c f := by
  simp only [verticalIntegral]
  congr 1
  have hrew : (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I + (t : ℂ) * I)) =
      fun y : ℝ ↦ f ((c : ℂ) + (((y + t : ℝ) : ℂ)) * I) := by ext y; push_cast; ring_nf
  rw [hrew, integral_add_right_eq_self (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) t]

/-- Reflection change of variables `w ↦ -w` in a vertical contour integral:
`verticalIntegral (-c) (fun w ↦ f (-w)) = verticalIntegral c f`. -/
theorem verticalIntegral_neg_var (c : ℝ) (f : ℂ → ℂ) :
    verticalIntegral (-c) (fun w ↦ f (-w)) = verticalIntegral c f := by
  simp only [verticalIntegral]
  congr 1
  have hrew : (fun y : ℝ ↦ f (-(((-c : ℝ) : ℂ) + (y : ℂ) * I))) =
      fun y : ℝ ↦ f ((c : ℂ) + (((-y : ℝ) : ℂ)) * I) := by ext y; push_cast; ring_nf
  rw [hrew, integral_neg_eq_self (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I))]

/-- Positive dilation change of variables `w ↦ h * w` (`0 < h`) in a vertical contour integral:
`verticalIntegral (c / h) (fun w ↦ f (h * w)) = h⁻¹ * verticalIntegral c f`. -/
theorem verticalIntegral_mul_var {c h : ℝ} (hh : 0 < h) (f : ℂ → ℂ) :
    verticalIntegral (c / h) (fun w ↦ f ((h : ℂ) * w)) = (h : ℂ)⁻¹ * verticalIntegral c f := by
  simp only [verticalIntegral]
  have hrew : (fun y : ℝ ↦ f ((h : ℂ) * (((c / h : ℝ) : ℂ) + (y : ℂ) * I))) =
      fun y : ℝ ↦ f ((c : ℂ) + (((h * y : ℝ) : ℂ)) * I) := by
    ext y; congr 1; push_cast
    linear_combination mul_div_cancel₀ (c : ℂ) (ofReal_ne_zero.mpr hh.ne')
  rw [hrew, Measure.integral_comp_mul_left (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) h,
    abs_of_pos (inv_pos.mpr hh), real_smul, ofReal_inv]
  ring

/-- Reflected scaling change of variables `w ↦ -h * w` (`0 < h`) in a vertical contour integral:
`verticalIntegral (c / h) (fun w ↦ f (-h * w)) = h⁻¹ * verticalIntegral (-c) f`. -/
theorem verticalIntegral_scale_var {c h : ℝ} (hh : 0 < h) (f : ℂ → ℂ) :
    verticalIntegral (c / h) (fun w ↦ f (-(h : ℂ) * w)) =
      (h : ℂ)⁻¹ * verticalIntegral (-c) f := by
  have h1 := verticalIntegral_mul_var (c := c) hh (fun s ↦ f (-s))
  have h2 := verticalIntegral_neg_var (-c) f
  rw [neg_neg] at h2
  simpa only [neg_mul, h2] using h1

/-- Inverted reflected scaling form: for `0 < h`,
`verticalIntegral c f = h * verticalIntegral (-c / h) (fun w ↦ f (-h * w))`. -/
theorem verticalIntegral_eq_mul_scale_var {c h : ℝ} (hh : 0 < h) (f : ℂ → ℂ) :
    verticalIntegral c f =
      (h : ℂ) * verticalIntegral (-c / h) (fun w ↦ f (-(h : ℂ) * w)) := by
  have hne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hscale := verticalIntegral_scale_var (c := -c) hh f
  rw [neg_div, neg_neg] at hscale
  rw [neg_div, hscale, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Exact bridge from `mellinInv` to `Complex.verticalIntegral`: for all `c, x ∈ ℝ` and
`f : ℂ → ℂ`, `mellinInv c f x = verticalIntegral c (fun s ↦ x ^ (-s) * f s)`. -/
theorem mellinInv_eq_verticalIntegral (c : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    mellinInv c f x = verticalIntegral c (fun s ↦ (x : ℂ) ^ (-s) * f s) := by
  simp only [mellinInv, verticalIntegral, smul_eq_mul, one_div, real_smul, ofReal_inv, ofReal_mul,
    ofReal_ofNat]

/-- Commuted inverse-Mellin bridge:
`verticalIntegral c (fun s ↦ f s * x ^ (-s)) = mellinInv c f x`. -/
theorem verticalIntegral_mul_cpow_neg_eq_mellinInv (c : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    verticalIntegral c (fun s ↦ f s * (x : ℂ) ^ (-s)) = mellinInv c f x := by
  rw [mellinInv_eq_verticalIntegral]
  exact verticalIntegral_congr fun _ ↦ mul_comm _ _

end VerticalIntegral

section GammaResidues

/-- Iterated functional-equation identity isolating the simple pole of `Complex.Gamma` at `-n`:
whenever `z + k ≠ 0` for all `k ≤ n`,
`(z + n) * Gamma z = Gamma (z + n + 1) / ∏ k ∈ Finset.range n, (z + k)`. -/
theorem Gamma_mul_add_natCast_eq (n : ℕ) {z : ℂ} (hz : ∀ k ≤ n, z + (k : ℂ) ≠ 0) :
    (z + (n : ℂ)) * Gamma z = Gamma (z + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (z + (k : ℂ)) := by
  induction n with
  | zero => simp [Gamma_add_one z (by simpa using hz 0 le_rfl)]
  | succ n ih =>
    have hzn : z + (n : ℂ) ≠ 0 := hz n (Nat.le_succ n)
    have hzn1 : z + ((n + 1 : ℕ) : ℂ) ≠ 0 := hz (n + 1) le_rfl
    have ih' := ih fun k hk ↦ hz k (hk.trans (Nat.le_succ n))
    rw [Finset.prod_range_succ, Gamma_add_one (z + ((n + 1 : ℕ) : ℂ)) hzn1,
      show Gamma (z + ((n + 1 : ℕ) : ℂ)) = Gamma (z + (n : ℂ) + 1) by congr 1; push_cast; ring]
    calc
      (z + ((n + 1 : ℕ) : ℂ)) * Gamma z
          = (z + ((n + 1 : ℕ) : ℂ)) * (((z + (n : ℂ)) * Gamma z) / (z + (n : ℂ))) := by
            rw [mul_div_cancel_left₀ _ hzn]
      _ = (z + ((n + 1 : ℕ) : ℂ)) *
            ((Gamma (z + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (z + (k : ℂ))) / (z + (n : ℂ))) := by
            rw [ih']
      _ = (z + ((n + 1 : ℕ) : ℂ)) * Gamma (z + (n : ℂ) + 1) /
            ((∏ k ∈ Finset.range n, (z + (k : ℂ))) * (z + (n : ℂ))) := by
            rw [div_div, mul_div_assoc]

private lemma prod_neg_natCast_add_range (n : ℕ) :
    (∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ))) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range n, (-(((n + 1 : ℕ) : ℂ)) + ((k + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hshift, ih, Nat.factorial_succ]; push_cast; ring

/-- Simple-pole residue limit of `Complex.Gamma` at the nonpositive integer `-(n : ℂ)`:
`(z + n) * Gamma z → (-1) ^ n / n!` as `z → -n` with `z ≠ -n`. -/
theorem tendsto_mul_Gamma_neg_natCast (n : ℕ) :
    Tendsto (fun z : ℂ ↦ (z + (n : ℂ)) * Gamma z)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hev : (fun z : ℂ ↦ Gamma (z + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (z + (k : ℂ)))
      =ᶠ[𝓝[≠] (-(n : ℂ))] fun z : ℂ ↦ (z + (n : ℂ)) * Gamma z := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (-(n : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with z hz_ball hz_ne
    symm
    refine Gamma_mul_add_natCast_eq n fun k hk ↦ ?_
    rcases hk.eq_or_lt with rfl | hlt
    · have hz_ne' : z ≠ -(k : ℂ) := hz_ne
      exact fun h0 ↦ hz_ne' (by linear_combination h0)
    · intro h0
      have hdist : ‖z - (-(n : ℂ))‖ < 1 / 2 := by simpa [Complex.dist_eq] using hz_ball
      have hge : (1 : ℝ) ≤ ‖(n : ℂ) - (k : ℂ)‖ := by
        rw [← Nat.cast_sub hlt.le, Complex.norm_natCast]
        exact_mod_cast Nat.sub_pos_of_lt hlt
      rw [show z - (-(n : ℂ)) = (n : ℂ) - (k : ℂ) by linear_combination h0] at hdist
      linarith
  refine Tendsto.congr' hev ?_
  have hnum : Tendsto (fun z : ℂ ↦ Gamma (z + (n : ℂ) + 1)) (𝓝 (-(n : ℂ))) (𝓝 1) := by
    have h1 : (-(n : ℂ)) + (n : ℂ) + 1 = 1 := by ring
    have hcont : ContinuousAt (fun z : ℂ ↦ Gamma (z + (n : ℂ) + 1)) (-(n : ℂ)) :=
      ContinuousAt.comp (g := Gamma) (by rw [h1]; exact continuousAt_Gamma_one) (by fun_prop)
    simpa [ContinuousAt, h1, Gamma_one] using hcont
  have hden : Tendsto (fun z : ℂ ↦ ∏ k ∈ Finset.range n, (z + (k : ℂ)))
      (𝓝 (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n * (n.factorial : ℂ))) := by
    rw [← prod_neg_natCast_add_range n]
    exact Continuous.tendsto (by fun_prop) (-(n : ℂ))
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden_ne : (-1 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) hfac_ne
  have hlim : (1 : ℂ) / ((-1 : ℂ) ^ n * (n.factorial : ℂ)) = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
    rw [div_eq_div_iff hden_ne hfac_ne, one_mul]
    calc
      (n.factorial : ℂ) = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (n.factorial : ℂ) := by
        rw [← mul_pow]; norm_num
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (n.factorial : ℂ)) := by ring
  rw [← hlim]
  exact (hnum.div hden hden_ne).mono_left nhdsWithin_le_nhds

/-- The reciprocal Gamma function `w ↦ (Complex.Gamma w)⁻¹` is complex-analytic at every `z ∈ ℂ`. -/
theorem analyticAt_inv_Gamma (z : ℂ) : AnalyticAt ℂ (fun w ↦ (Gamma w)⁻¹) z :=
  differentiable_one_div_Gamma.analyticAt z

end GammaResidues

section ContourShift

/-- Pole-free vertical contour shift: if `f` is complex-differentiable on the closed strip
`a ≤ z.re ≤ b`, vertically integrable along `a + ℝ * I` and `b + ℝ * I`, and its horizontal-edge
norm integrals `∫ x in a..b, (‖f (x + Y * I)‖ + ‖f (x - Y * I)‖)` vanish as `Y → ∞`, then
`verticalIntegral a f = verticalIntegral b f`. -/
theorem verticalIntegral_eq_of_differentiableOn_strip {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | z.re ∈ Icc a b})
    (hf_int_a : Integrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)))
    (hf_int_b : Integrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)))
    (hf_decay : Tendsto
      (fun Y : ℝ ↦ ∫ x in a..b, (‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖))
      atTop (𝓝 0)) :
    verticalIntegral a f = verticalIntegral b f := by
  have hrect_tendsto : Tendsto
      (fun Y : ℝ ↦ (∫ y in (-Y)..Y, f ((b : ℂ) + (y : ℂ) * I)) -
        ∫ y in (-Y)..Y, f ((a : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hf_decay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    let z : ℂ := (a : ℂ) - (Y : ℂ) * I
    let w : ℂ := (b : ℂ) + (Y : ℂ) * I
    have hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ {ζ : ℂ | ζ.re ∈ Icc a b} := fun ζ hζ ↦ by
      simpa [z, w, uIcc_of_le hab] using hζ.1
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn f z w (hf_diff.mono hsub)
    simp only [z, w, sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, sub_zero, sub_im, add_im, mul_im, zero_add, zero_sub, smul_eq_mul,
      ofReal_neg, neg_mul] at hrect
    have hbot_eq : (∫ x in a..b, f ((x : ℂ) + -((Y : ℂ) * I))) =
        ∫ x in a..b, f ((x : ℂ) - (Y : ℂ) * I) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [sub_eq_add_neg]
    rw [hbot_eq] at hrect
    have hdiff_eq : (∫ y in (-Y)..Y, f ((b : ℂ) + (y : ℂ) * I)) -
          (∫ y in (-Y)..Y, f ((a : ℂ) + (y : ℂ) * I)) =
        -I * ((∫ x in a..b, f ((x : ℂ) + (Y : ℂ) * I)) -
          ∫ x in a..b, f ((x : ℂ) - (Y : ℂ) * I)) := by
      calc
        (∫ y in (-Y)..Y, f ((b : ℂ) + (y : ℂ) * I)) -
            (∫ y in (-Y)..Y, f ((a : ℂ) + (y : ℂ) * I))
            = (-I) * (I * ((∫ y in (-Y)..Y, f ((b : ℂ) + (y : ℂ) * I)) -
                ∫ y in (-Y)..Y, f ((a : ℂ) + (y : ℂ) * I))) := by simp [← mul_assoc]
        _ = -I * ((∫ x in a..b, f ((x : ℂ) + (Y : ℂ) * I)) -
              ∫ x in a..b, f ((x : ℂ) - (Y : ℂ) * I)) := by congr 1; linear_combination hrect
    rw [hdiff_eq, norm_mul, norm_neg, norm_I, one_mul]
    have hcont_edge : ∀ s : ℝ, ContinuousOn (fun x : ℝ ↦ ‖f ((x : ℂ) + (s : ℂ) * I)‖) (uIcc a b) :=
      fun s ↦ by
        rw [uIcc_of_le hab]
        exact continuous_norm.comp_continuousOn
          (hf_diff.continuousOn.comp (by fun_prop) fun x hx ↦ by simpa using hx)
    have hcont_bot : ContinuousOn (fun x : ℝ ↦ ‖f ((x : ℂ) - (Y : ℂ) * I)‖) (uIcc a b) := by
      simpa [sub_eq_add_neg, neg_mul] using hcont_edge (-Y)
    calc
      ‖(∫ x in a..b, f ((x : ℂ) + (Y : ℂ) * I)) - ∫ x in a..b, f ((x : ℂ) - (Y : ℂ) * I)‖
          ≤ ‖∫ x in a..b, f ((x : ℂ) + (Y : ℂ) * I)‖ +
              ‖∫ x in a..b, f ((x : ℂ) - (Y : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ (∫ x in a..b, ‖f ((x : ℂ) + (Y : ℂ) * I)‖) +
            ∫ x in a..b, ‖f ((x : ℂ) - (Y : ℂ) * I)‖ :=
          add_le_add (intervalIntegral.norm_integral_le_integral_norm hab)
            (intervalIntegral.norm_integral_le_integral_norm hab)
      _ = ∫ x in a..b, (‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖) :=
          (intervalIntegral.integral_add (hcont_edge Y).intervalIntegrable
            hcont_bot.intervalIntegrable).symm
  have hlim_b := intervalIntegral_tendsto_integral hf_int_b tendsto_neg_atTop_atBot tendsto_id
  have hlim_a := intervalIntegral_tendsto_integral hf_int_a tendsto_neg_atTop_atBot tendsto_id
  simp only [verticalIntegral,
    sub_eq_zero.mp (tendsto_nhds_unique (hlim_b.sub hlim_a) hrect_tendsto)]

private def poleKernel (p : ℂ) (A : ℝ) (w : ℂ) : ℂ :=
  (w - p)⁻¹ - (w - (A : ℂ))⁻¹

private lemma poleKernel_eq_div {p : ℂ} {A : ℝ} {w : ℂ} (hwp : w - p ≠ 0)
    (hwA : w - (A : ℂ) ≠ 0) :
    poleKernel p A w = (p - (A : ℂ)) / ((w - p) * (w - (A : ℂ))) := by
  simp only [poleKernel, inv_eq_one_div]; rw [div_sub_div _ _ hwp hwA]; ring

private lemma vertical_sub_ne_zero {c : ℝ} {q : ℂ} (hc : c ≠ q.re) (y : ℝ) :
    (c : ℂ) + (y : ℂ) * I - q ≠ 0 := fun h0 ↦
  sub_ne_zero.mpr hc (by simpa using congrArg Complex.re h0)

private lemma one_add_abs_le_const_mul_norm_vertical_sub {c : ℝ} {q : ℂ} (hc : c ≠ q.re) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 1 + |y| ≤ K * ‖(c : ℂ) + (y : ℂ) * I - q‖ := by
  have hd : 0 < |c - q.re| := abs_pos.mpr (sub_ne_zero.mpr hc)
  refine ⟨2 * ((1 + |q.im|) / |c - q.re| + 1), by positivity, fun y ↦ ?_⟩
  have hre : |c - q.re| ≤ ‖(c : ℂ) + (y : ℂ) * I - q‖ := by
    simpa using Complex.abs_re_le_norm ((c : ℂ) + (y : ℂ) * I - q)
  have him : |y - q.im| ≤ ‖(c : ℂ) + (y : ℂ) * I - q‖ := by
    simpa using Complex.abs_im_le_norm ((c : ℂ) + (y : ℂ) * I - q)
  have htri : |y| ≤ |q.im| + |y - q.im| := by simpa using abs_add_le q.im (y - q.im)
  set K₀ : ℝ := (1 + |q.im|) / |c - q.re| + 1
  have hK₀_pos : 1 ≤ K₀ := by
    dsimp [K₀]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 1 + |q.im|) hd.le]
  have hK₀_mul : 1 + |q.im| ≤ K₀ * |c - q.re| := by
    dsimp [K₀]; rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]; linarith
  nlinarith

private lemma integrable_poleKernel_vertical {c A : ℝ} {p : ℂ} (hcp : c ≠ p.re) (hcA : c ≠ A) :
    Integrable (fun y : ℝ ↦ poleKernel p A ((c : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨K₁, hK₁, hb₁⟩ := one_add_abs_le_const_mul_norm_vertical_sub hcp
  obtain ⟨K₂, hK₂, hb₂⟩ := one_add_abs_le_const_mul_norm_vertical_sub (q := (A : ℂ)) (by simpa)
  have hcont : Continuous (fun y : ℝ ↦ poleKernel p A ((c : ℂ) + (y : ℂ) * I)) :=
    (Continuous.inv₀ (by fun_prop) (vertical_sub_ne_zero hcp)).sub
      (Continuous.inv₀ (by fun_prop) (vertical_sub_ne_zero (by simpa)))
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (‖p - (A : ℂ)‖ * (K₁ * K₂)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hwp := vertical_sub_ne_zero hcp y
  have hwA := vertical_sub_ne_zero (q := (A : ℂ)) (by simpa) y
  rw [poleKernel_eq_div hwp hwA, norm_div, norm_mul]
  have hprod : 1 + y ^ 2 ≤ (K₁ * K₂) *
      (‖(c : ℂ) + (y : ℂ) * I - p‖ * ‖(c : ℂ) + (y : ℂ) * I - (A : ℂ)‖) := by
    calc
      1 + y ^ 2 ≤ (1 + |y|) * (1 + |y|) := by nlinarith [abs_nonneg y, sq_abs y]
      _ ≤ (K₁ * ‖(c : ℂ) + (y : ℂ) * I - p‖) * (K₂ * ‖(c : ℂ) + (y : ℂ) * I - (A : ℂ)‖) :=
          mul_le_mul (hb₁ y) (hb₂ y) (by positivity) (by positivity)
      _ = (K₁ * K₂) *
            (‖(c : ℂ) + (y : ℂ) * I - p‖ * ‖(c : ℂ) + (y : ℂ) * I - (A : ℂ)‖) := by ring
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hwp) (norm_pos_iff.mpr hwA))]
  calc
    ‖p - (A : ℂ)‖ = ‖p - (A : ℂ)‖ * (1 + y ^ 2)⁻¹ * (1 + y ^ 2) := by
      rw [inv_mul_cancel_right₀ (by positivity)]
    _ ≤ ‖p - (A : ℂ)‖ * (1 + y ^ 2)⁻¹ *
          ((K₁ * K₂) * (‖(c : ℂ) + (y : ℂ) * I - p‖ * ‖(c : ℂ) + (y : ℂ) * I - (A : ℂ)‖)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ‖p - (A : ℂ)‖ * (K₁ * K₂) * (1 + y ^ 2)⁻¹ *
          (‖(c : ℂ) + (y : ℂ) * I - p‖ * ‖(c : ℂ) + (y : ℂ) * I - (A : ℂ)‖) := by ring

private lemma continuous_poleKernel_horiz {A y : ℝ} {p : ℂ} (hy : |p.im| < |y|) :
    Continuous (fun x : ℝ ↦ poleKernel p A ((x : ℂ) + (y : ℂ) * I)) := by
  refine Continuous.sub (Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_)
    (Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_)
  · have him : y - p.im = 0 := by simpa using congrArg Complex.im h0
    rw [sub_eq_zero.mp him] at hy; exact lt_irrefl _ hy
  · have him : y = 0 := by simpa using congrArg Complex.im h0
    simp [him] at hy; linarith [abs_nonneg p.im]

private lemma norm_poleKernel_horiz_le {A x y : ℝ} {p : ℂ} (hy : |p.im| < |y|) :
    ‖poleKernel p A ((x : ℂ) + (y : ℂ) * I)‖ ≤ ‖p - (A : ℂ)‖ / ((|y| - |p.im|) * |y|) := by
  have hy_sub : 0 < |y| - |p.im| := sub_pos.mpr hy
  have hy_pos : 0 < |y| := lt_of_le_of_lt (abs_nonneg p.im) hy
  have him_p : |y| - |p.im| ≤ ‖(x : ℂ) + (y : ℂ) * I - p‖ :=
    (abs_sub_abs_le_abs_sub y p.im).trans
      (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I - p))
  have him_A : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I - (A : ℂ)‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I - (A : ℂ))
  rw [poleKernel_eq_div (norm_pos_iff.mp (hy_sub.trans_le him_p))
    (norm_pos_iff.mp (hy_pos.trans_le him_A)), norm_div, norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hy_sub hy_pos)
    (mul_le_mul him_p him_A hy_pos.le (hy_sub.trans_le him_p).le)

private lemma tendsto_horizontal_norm_poleKernel {a b A : ℝ} (hab : a ≤ b) (p : ℂ) :
    Tendsto (fun Y : ℝ ↦ ∫ x in a..b,
      (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ + ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun Y : ℝ ↦ (b - a) * (2 * ‖p - (A : ℂ)‖ / ((Y - |p.im|) * Y)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_atTop_add_const_right atTop (-|p.im|) tendsto_id).atTop_mul_atTop₀
      tendsto_id
    simpa [sub_eq_add_neg] using (tendsto_const_nhds.div_atTop h1).const_mul (b - a)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (|p.im| + 1)] with Y _
    exact intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
  · filter_upwards [eventually_gt_atTop (|p.im| + 1)] with Y hY
    have hY_pos : 0 < Y := by linarith [abs_nonneg p.im]
    have hY_abs : |p.im| < |Y| := by rw [abs_of_pos hY_pos]; linarith
    have hcont_top := (continuous_poleKernel_horiz (A := A) hY_abs).norm
    have hcont_bot : Continuous (fun x : ℝ ↦ ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖) := by
      simpa [sub_eq_add_neg, neg_mul] using
        (continuous_poleKernel_horiz (A := A) (y := -Y) (by rwa [abs_neg])).norm
    have hcont_sum : Continuous (fun x : ℝ ↦
        ‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ + ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖) :=
      hcont_top.add hcont_bot
    have hint_le : (∫ x in a..b,
        (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ + ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖)) ≤
        ∫ _x in a..b, (2 * ‖p - (A : ℂ)‖ / ((Y - |p.im|) * Y)) :=
      intervalIntegral.integral_mono_on (μ := volume) hab
        (hcont_sum.continuousOn.intervalIntegrable_of_Icc hab) intervalIntegrable_const fun x _ ↦ by
          have hb1 := norm_poleKernel_horiz_le (A := A) (x := x) hY_abs
          have hb2 : ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖ ≤
              ‖p - (A : ℂ)‖ / ((|Y| - |p.im|) * |Y|) := by
            simpa [sub_eq_add_neg, neg_mul] using
              norm_poleKernel_horiz_le (A := A) (x := x) (y := -Y) (by rwa [abs_neg])
          rw [abs_of_pos hY_pos] at hb1 hb2
          exact (add_le_add hb1 hb2).trans_eq (by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    exact hint_le

private lemma integrable_div_sq_add_sq {δ : ℝ} (hδ : δ ≠ 0) :
    Integrable (fun y : ℝ ↦ δ / (δ ^ 2 + y ^ 2)) := by
  have hrew : (fun y : ℝ ↦ δ / (δ ^ 2 + y ^ 2)) = fun y : ℝ ↦ δ⁻¹ * (1 + (δ⁻¹ * y) ^ 2)⁻¹ := by
    ext y; field_simp
  rw [hrew]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hδ)).const_mul δ⁻¹

private lemma integral_div_sq_add_sq {δ : ℝ} (hδ : δ ≠ 0) :
    (∫ y : ℝ, δ / (δ ^ 2 + y ^ 2)) = if 0 < δ then Real.pi else -Real.pi := by
  have hrew : (fun y : ℝ ↦ δ / (δ ^ 2 + y ^ 2)) = fun y : ℝ ↦ δ⁻¹ * (1 + (δ⁻¹ * y) ^ 2)⁻¹ := by
    ext y; field_simp
  rw [hrew, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv]
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hδ)]; field_simp

private lemma verticalIntegral_poleKernel_eq_ofReal {c A : ℝ} {p : ℂ}
    (hcp : c ≠ p.re) (hcA : c ≠ A) :
    verticalIntegral c (poleKernel p A) = verticalIntegral c (poleKernel (p.re : ℂ) A) := by
  have hint1 := integrable_poleKernel_vertical hcp hcA
  have hint2 := integrable_poleKernel_vertical (p := (p.re : ℂ)) (by simpa using hcp) hcA
  suffices hzero : (∫ y : ℝ, (poleKernel p A ((c : ℂ) + (y : ℂ) * I) -
      poleKernel (p.re : ℂ) A ((c : ℂ) + (y : ℂ) * I))) = 0 by
    simp only [verticalIntegral]
    rw [← sub_eq_zero, ← mul_sub, ← integral_sub hint1 hint2, hzero, mul_zero]
  let g : ℝ → ℂ := fun u ↦ (((c - p.re : ℝ) : ℂ) + (u : ℂ) * I)⁻¹
  have hg_cont : Continuous g := Continuous.inv₀ (by fun_prop) fun u h0 ↦
    sub_ne_zero.mpr hcp (by simpa using congrArg Complex.re h0)
  have hdiff_eq : (fun y : ℝ ↦ poleKernel p A ((c : ℂ) + (y : ℂ) * I) -
      poleKernel (p.re : ℂ) A ((c : ℂ) + (y : ℂ) * I)) = fun y ↦ g (y - p.im) - g y := by
    ext y; dsimp [poleKernel, g]
    have h1 : (c : ℂ) + (y : ℂ) * I - p = ((c - p.re : ℝ) : ℂ) + ((y - p.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have h2 : (c : ℂ) + (y : ℂ) * I - (p.re : ℂ) = ((c - p.re : ℝ) : ℂ) + (y : ℂ) * I := by
      push_cast; ring
    rw [h1, h2]; ring
  have hint_diff : Integrable (fun y : ℝ ↦ g (y - p.im) - g y) := hdiff_eq ▸ hint1.sub hint2
  have hlim1 := intervalIntegral_tendsto_integral hint_diff tendsto_neg_atTop_atBot tendsto_id
  have hlim0 : Tendsto (fun Y : ℝ ↦ ∫ y in (-Y)..Y, (g (y - p.im) - g y)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun Y : ℝ ↦ 2 * |p.im| / (Y - |p.im|)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (-|p.im|) tendsto_id)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_gt_atTop (|p.im| + 1)] with Y hY
    have hY_sub : 0 < Y - |p.im| := by linarith [abs_nonneg p.im]
    have hg_shift_cont : Continuous fun y : ℝ ↦ g (y - p.im) := by fun_prop
    rw [intervalIntegral.integral_sub (hg_shift_cont.intervalIntegrable (-Y) Y)
      (hg_cont.intervalIntegrable (-Y) Y), intervalIntegral.integral_comp_sub_right g p.im]
    have hadj : (∫ u in (-Y - p.im)..(Y - p.im), g u) - (∫ u in (-Y)..Y, g u) =
        (∫ u in (-Y - p.im)..(-Y), g u) - ∫ u in (Y - p.im)..Y, g u := by
      have hA := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-Y - p.im) (-Y))
        (hg_cont.intervalIntegrable (μ := volume) (-Y) (Y - p.im))
      have hB := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-Y) (Y - p.im))
        (hg_cont.intervalIntegrable (μ := volume) (Y - p.im) Y)
      linear_combination -hA + hB
    rw [hadj]
    have hnorm_g : ∀ u : ℝ, Y - |p.im| ≤ |u| → ‖g u‖ ≤ (Y - |p.im|)⁻¹ := fun u hu ↦ by
      dsimp [g]; rw [norm_inv]
      exact inv_anti₀ hY_sub
        (hu.trans (by simpa using Complex.abs_im_le_norm (((c - p.re : ℝ) : ℂ) + (u : ℂ) * I)))
    have hb_right : ‖∫ u in (Y - p.im)..Y, g u‖ ≤ |p.im| / (Y - |p.im|) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Y - |p.im|)⁻¹)
        (f := g) (a := Y - p.im) (b := Y) fun u hu ↦ hnorm_g u (by
          rcases Set.mem_uIoc.mp hu with ⟨hu1, _⟩ | ⟨hu1, _⟩
          · rw [abs_of_pos (lt_of_le_of_lt (by linarith [le_abs_self p.im]) hu1)]
            linarith [le_abs_self p.im]
          · rw [abs_of_pos (lt_trans (by linarith [abs_nonneg p.im]) hu1)]
            linarith [abs_nonneg p.im])
      rwa [show |Y - (Y - p.im)| = |p.im| by ring_nf, inv_mul_eq_div] at hle
    have hb_left : ‖∫ u in (-Y - p.im)..(-Y), g u‖ ≤ |p.im| / (Y - |p.im|) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Y - |p.im|)⁻¹)
        (f := g) (a := -Y - p.im) (b := -Y) fun u hu ↦ hnorm_g u (by
          rcases Set.mem_uIoc.mp hu with ⟨_, hu2⟩ | ⟨_, hu2⟩
          · rw [abs_of_neg (lt_of_le_of_lt hu2 (by linarith [abs_nonneg p.im]))]
            linarith [abs_nonneg p.im]
          · rw [abs_of_nonpos (hu2.trans (by linarith [neg_le_abs p.im]))]
            linarith [neg_le_abs p.im])
      rwa [show |-Y - (-Y - p.im)| = |p.im| by ring_nf, inv_mul_eq_div] at hle
    exact (norm_sub_le _ _).trans ((add_le_add hb_left hb_right).trans_eq (by ring))
  rw [hdiff_eq]; exact tendsto_nhds_unique hlim1 hlim0

private lemma verticalIntegral_poleKernel_ofReal {c r A : ℝ} (hcr : c ≠ r) (hcA : c ≠ A) :
    verticalIntegral c (poleKernel (r : ℂ) A) =
      (((if 0 < c - r then (1 : ℝ) else -1) - (if 0 < c - A then (1 : ℝ) else -1)) / 2 : ℝ) := by
  have hint := integrable_poleKernel_vertical (p := (r : ℂ)) (by simpa using hcr) hcA
  set δ₁ : ℝ := c - r
  set δ₂ : ℝ := c - A
  have hδ₁ : δ₁ ≠ 0 := sub_ne_zero.mpr hcr
  have hδ₂ : δ₂ ≠ 0 := sub_ne_zero.mpr hcA
  have hpt : ∀ y : ℝ, poleKernel (r : ℂ) A ((c : ℂ) + (y : ℂ) * I) =
      (((δ₁ / (δ₁ ^ 2 + y ^ 2) - δ₂ / (δ₂ ^ 2 + y ^ 2) : ℝ) : ℂ)) +
      (((-(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2)) : ℝ) : ℂ)) * I := fun y ↦ by
    have hinv : ∀ (δ : ℝ), δ ≠ 0 → (((δ : ℂ) + (y : ℂ) * I))⁻¹ =
        ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) * I := fun δ hδ ↦ by
      have hsq_pos : (0 : ℝ) < δ ^ 2 + y ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (sq_nonneg y)
      have hne : ((δ : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 ↦ hδ (by simpa using congrArg Complex.re h0)
      have hsq_ne' : (δ : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hsq_pos.ne'
      rw [inv_eq_one_div, div_eq_iff hne]
      calc
        (1 : ℂ) = ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) :=
          (div_self hsq_ne').symm
        _ = (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) * I) *
              ((δ : ℂ) + (y : ℂ) * I) := by
          push_cast; field_simp [hsq_ne']; linear_combination (y : ℂ) ^ 2 * I_mul_I
    dsimp [poleKernel]
    have hd1 : (c : ℂ) + (y : ℂ) * I - (r : ℂ) = (δ₁ : ℂ) + (y : ℂ) * I := by
      dsimp [δ₁]; push_cast; ring
    have hd2 : (c : ℂ) + (y : ℂ) * I - (A : ℂ) = (δ₂ : ℂ) + (y : ℂ) * I := by
      dsimp [δ₂]; push_cast; ring
    rw [hd1, hd2, hinv δ₁ hδ₁, hinv δ₂ hδ₂]
    push_cast; ring
  have him_int : Integrable (fun y : ℝ ↦ -(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2))) := by
    refine (Complex.imCLM.integrable_comp hint).congr (Eventually.of_forall fun y ↦ ?_)
    change (poleKernel (r : ℂ) A ((c : ℂ) + (y : ℂ) * I)).im = _
    rw [hpt y]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
      zero_add]
  have him_zero : (∫ y : ℝ, -(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2))) = 0 := by
    let q : ℝ → ℝ := fun y ↦ -(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2))
    have h1 : (∫ y : ℝ, q y) = -(∫ y : ℝ, q y) := calc
      (∫ y : ℝ, q y) = ∫ y : ℝ, q (-y) := (integral_neg_eq_self q volume).symm
      _ = ∫ y : ℝ, -q y := integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [q]; ring)
      _ = -(∫ y : ℝ, q y) := integral_neg q
    linarith
  have hre1 := integrable_div_sq_add_sq hδ₁
  have hre2 := integrable_div_sq_add_sq hδ₂
  have hre_int := hre1.sub hre2
  have hre_intC :
      Integrable (fun y : ℝ ↦ ((δ₁ / (δ₁ ^ 2 + y ^ 2) - δ₂ / (δ₂ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hre_int
  have him_intC :
      Integrable (fun y : ℝ ↦ ((-(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp him_int
  have hre_comm : (∫ y : ℝ, ((δ₁ / (δ₁ ^ 2 + y ^ 2) - δ₂ / (δ₂ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
      Complex.ofReal (∫ y : ℝ, (δ₁ / (δ₁ ^ 2 + y ^ 2) - δ₂ / (δ₂ ^ 2 + y ^ 2))) := by
    simpa using Complex.ofRealCLM.integral_comp_comm hre_int
  have him_comm : (∫ y : ℝ, ((-(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2)) : ℝ) : ℂ)) =
      Complex.ofReal (∫ y : ℝ, -(y / (δ₁ ^ 2 + y ^ 2) - y / (δ₂ ^ 2 + y ^ 2))) := by
    simpa using Complex.ofRealCLM.integral_comp_comm him_int
  simp only [verticalIntegral]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hre_intC (him_intC.mul_const I),
    integral_mul_const, hre_comm, him_comm, him_zero, ofReal_zero, zero_mul, add_zero,
    integral_sub hre1 hre2, integral_div_sq_add_sq hδ₁, integral_div_sq_add_sq hδ₂]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> push_cast <;> field_simp [hpi_ne]

private lemma verticalIntegral_poleKernel_right {c A : ℝ} {p : ℂ}
    (hp : p.re < c) (hcA : c < A) :
    verticalIntegral c (poleKernel p A) = 1 := by
  rw [verticalIntegral_poleKernel_eq_ofReal hp.ne' hcA.ne,
    verticalIntegral_poleKernel_ofReal hp.ne' hcA.ne,
    ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hp) h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_neg.mpr hcA).le)]
  norm_num

private lemma verticalIntegral_poleKernel_left {c A : ℝ} {p : ℂ}
    (hcp : c < p.re) (hcA : c < A) :
    verticalIntegral c (poleKernel p A) = 0 := by
  rw [verticalIntegral_poleKernel_eq_ofReal hcp.ne hcA.ne,
    verticalIntegral_poleKernel_ofReal hcp.ne hcA.ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_neg.mpr hcp).le),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_neg.mpr hcA).le)]
  norm_num

private lemma exists_differentiableOn_strip_of_finset_isLittleO {a b : ℝ} (R : Finset ℂ)
    (hR : ∀ p ∈ R, a < p.re ∧ p.re < b) {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h ({z : ℂ | z.re ∈ Icc a b} \ (R : Set ℂ)))
    (hh_lo : ∀ p ∈ R, (fun z : ℂ ↦ h z - h p) =o[𝓝[≠] p] fun z ↦ (z - p)⁻¹) :
    ∃ h' : ℂ → ℂ, DifferentiableOn ℂ h' {z : ℂ | z.re ∈ Icc a b} ∧
      ∀ z : ℂ, z ∉ (R : Set ℂ) → h' z = h z := by
  classical
  induction R using Finset.induction_on generalizing h with
  | empty => exact ⟨h, by simpa using hh_diff, fun _ _ ↦ rfl⟩
  | @insert p s hp ih =>
    have hp_re := hR p (Finset.mem_insert_self p s)
    let U : Set ℂ := {z : ℂ | z.re ∈ Icc a b}
    have hU_nhds : U ∈ 𝓝 p := Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_re).mem_nhds hp_re) fun _ hz ↦ Ioo_subset_Icc_self hz
    have hUs_nhds : U \ (s : Set ℂ) ∈ 𝓝 p := Filter.inter_mem hU_nhds
      ((s.finite_toSet.isClosed.isOpen_compl).mem_nhds (by simpa using hp))
    have hsdiff_eq : (U \ (s : Set ℂ)) \ {p} = U \ ((insert p s : Finset ℂ) : Set ℂ) := by
      ext z; simp [U, and_assoc, and_comm, and_left_comm]
    let h₁ : ℂ → ℂ := update h p (limUnder (𝓝[≠] p) h)
    have hh₁_diff : DifferentiableOn ℂ h₁ (U \ (s : Set ℂ)) :=
      differentiableOn_update_limUnder_of_isLittleO hUs_nhds (hsdiff_eq ▸ hh_diff)
        (hh_lo p (Finset.mem_insert_self p s))
    have hh₁_lo : ∀ q ∈ s, (fun z : ℂ ↦ h₁ z - h₁ q) =o[𝓝[≠] q] fun z ↦ (z - q)⁻¹ := fun q hq ↦ by
      have hqp : q ≠ p := fun heq ↦ hp (heq ▸ hq)
      have hq_val : h₁ q = h q := update_of_ne hqp _ _
      have hev : (fun z : ℂ ↦ h₁ z - h₁ q) =ᶠ[𝓝[≠] q] fun z ↦ h z - h q := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hqp)] with z hz
        simp [h₁, update_of_ne hz, hq_val]
      exact (hh_lo q (Finset.mem_insert_of_mem hq)).congr' hev.symm EventuallyEq.rfl
    obtain ⟨h', hh'_diff, hh'_eq⟩ :=
      ih (fun q hq ↦ hR q (Finset.mem_insert_of_mem hq)) hh₁_diff hh₁_lo
    refine ⟨h', hh'_diff, fun z hz ↦ ?_⟩
    rw [hh'_eq z fun hmem ↦ hz (by simp [hmem])]
    exact update_of_ne (fun heq ↦ hz (by simp [heq])) _ _

/-- Vertical-line contour shift across finitely many complex simple poles in an open strip:
if `f` is complex-differentiable on `{z | a ≤ z.re ≤ b} \ S` where every `p ∈ S` satisfies
`a < p.re < b`, has simple-pole residue `res p` at each `p ∈ S`, is vertically integrable on
`a + ℝ * I` and `b + ℝ * I`, and satisfies horizontal-edge norm decay as `Y → ∞`, then
`verticalIntegral b f - verticalIntegral a f = ∑ p ∈ S, res p`. -/
theorem verticalIntegral_sub_eq_sum_residues_complex {a b : ℝ} (hab : a < b)
    (S : Finset ℂ) (hS : ∀ p ∈ S, a < p.re ∧ p.re < b) (res : ℂ → ℂ) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f ({z : ℂ | z.re ∈ Icc a b} \ (S : Set ℂ)))
    (hf_res : ∀ p ∈ S, Tendsto (fun z : ℂ ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 (res p)))
    (hf_int_a : Integrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)))
    (hf_int_b : Integrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)))
    (hf_decay : Tendsto
      (fun Y : ℝ ↦ ∫ x in a..b, (‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖))
      atTop (𝓝 0)) :
    verticalIntegral b f - verticalIntegral a f = ∑ p ∈ S, res p := by
  classical
  let A : ℝ := b + 1
  have hbA : b < A := by dsimp [A]; linarith
  have haA : a < A := hab.trans hbA
  let Ksum : ℂ → ℂ := fun z ↦ ∑ p ∈ S, res p * poleKernel p A z
  let g : ℂ → ℂ := fun z ↦ f z - Ksum z
  have hg_diff : DifferentiableOn ℂ g ({z : ℂ | z.re ∈ Icc a b} \ (S : Set ℂ)) := by
    refine hf_diff.sub (DifferentiableOn.fun_sum fun p hp ↦ ?_)
    refine DifferentiableOn.const_mul (fun z hz ↦ ?_) (res p)
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun heq ↦ hz.2 (heq ▸ hp)
    have hzA : z - (A : ℂ) ≠ 0 := fun h0 ↦ by
      have hre : z.re = A := by simpa using congrArg Complex.re (sub_eq_zero.mp h0)
      linarith [hz.1.2]
    exact ((differentiableAt_id.sub (differentiableAt_const p)).inv hzp |>.sub
      ((differentiableAt_id.sub (differentiableAt_const (A : ℂ))).inv hzA)).differentiableWithinAt
  have hg_lo : ∀ p ∈ S, (fun z : ℂ ↦ g z - g p) =o[𝓝[≠] p] fun z ↦ (z - p)⁻¹ := fun p hp ↦ by
    rw [isLittleO_iff_tendsto']
    · have hmul_eq : (fun z : ℂ ↦ (g z - g p) / (z - p)⁻¹) =ᶠ[𝓝[≠] p]
          fun z ↦ (z - p) * f z - res p * (1 - (z - p) * (z - (A : ℂ))⁻¹) -
            (∑ q ∈ S.erase p, (z - p) * (res q * poleKernel q A z)) - (z - p) * g p := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz
        rw [div_inv_eq_mul, mul_comm _ (z - p)]
        dsimp [g, Ksum, poleKernel]
        have hcancel : (z - p) * (res p * ((z - p)⁻¹ - (z - (A : ℂ))⁻¹)) =
            res p * (1 - (z - p) * (z - (A : ℂ))⁻¹) := calc
          (z - p) * (res p * ((z - p)⁻¹ - (z - (A : ℂ))⁻¹))
              = res p * ((z - p) * (z - p)⁻¹ - (z - p) * (z - (A : ℂ))⁻¹) := by ring
          _ = res p * (1 - (z - p) * (z - (A : ℂ))⁻¹) := by rw [mul_inv_cancel₀ hzp]
        rw [← Finset.add_sum_erase S (fun q ↦ res q * ((z - q)⁻¹ - (z - (A : ℂ))⁻¹)) hp,
          mul_sub, mul_sub, mul_add, Finset.mul_sum, hcancel]
        ring
      refine Tendsto.congr' hmul_eq.symm ?_
      have hpA : p - (A : ℂ) ≠ 0 := fun h0 ↦ by
        have hre : p.re = A := by simpa using congrArg Complex.re (sub_eq_zero.mp h0)
        linarith [(hS p hp).2]
      have ht1 : Tendsto (fun z : ℂ ↦ res p * (1 - (z - p) * (z - (A : ℂ))⁻¹))
          (𝓝[≠] p) (𝓝 (res p)) := by
        have hc : ContinuousAt (fun z : ℂ ↦ res p * (1 - (z - p) * (z - (A : ℂ))⁻¹)) p :=
          (continuousAt_const.sub ((by fun_prop : ContinuousAt (fun z ↦ z - p) p).mul
            (ContinuousAt.inv₀ (by fun_prop) hpA))).const_mul _
        simpa [ContinuousAt] using hc.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun z : ℂ ↦ ∑ q ∈ S.erase p, (z - p) * (res q * poleKernel q A z))
          (𝓝[≠] p) (𝓝 0) := by
        rw [show (0 : ℂ) = ∑ _q ∈ S.erase p, (0 : ℂ) by simp]
        refine tendsto_finsetSum _ fun q hq ↦ ?_
        have hqp : p - q ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm
        have hc : ContinuousAt (fun z : ℂ ↦ (z - p) * (res q * poleKernel q A z)) p := by
          dsimp [poleKernel]
          exact ContinuousAt.mul (by fun_prop) (ContinuousAt.const_mul
            (((continuousAt_id.sub continuousAt_const).inv₀ hqp).sub
              ((continuousAt_id.sub continuousAt_const).inv₀ hpA)) _)
        simpa [ContinuousAt] using hc.mono_left nhdsWithin_le_nhds
      have ht3 : Tendsto (fun z : ℂ ↦ (z - p) * g p) (𝓝[≠] p) (𝓝 0) := by
        simpa [ContinuousAt] using
          (by fun_prop : ContinuousAt (fun z : ℂ ↦ (z - p) * g p) p).mono_left nhdsWithin_le_nhds
      simpa using ((hf_res p hp).sub ht1).sub ht2 |>.sub ht3
    · filter_upwards [self_mem_nhdsWithin] with z hz hinv
      exact (hz (sub_eq_zero.mp (inv_eq_zero.mp hinv))).elim
  obtain ⟨h, hh_diff, hh_eq⟩ := exists_differentiableOn_strip_of_finset_isLittleO S hS hg_diff hg_lo
  have hK_int_a :
      ∀ p ∈ S, Integrable (fun y : ℝ ↦ res p * poleKernel p A ((a : ℂ) + (y : ℂ) * I)) :=
    fun p hp ↦ (integrable_poleKernel_vertical (hS p hp).1.ne haA.ne).const_mul (res p)
  have hK_int_b :
      ∀ p ∈ S, Integrable (fun y : ℝ ↦ res p * poleKernel p A ((b : ℂ) + (y : ℂ) * I)) :=
    fun p hp ↦ (integrable_poleKernel_vertical (hS p hp).2.ne' hbA.ne).const_mul (res p)
  have ha_eq : ∀ y : ℝ, h ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I) := fun y ↦
    hh_eq _ fun hmem ↦ lt_irrefl a (by simpa using (hS _ hmem).1)
  have hb_eq : ∀ y : ℝ, h ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I) := fun y ↦
    hh_eq _ fun hmem ↦ lt_irrefl b (by simpa using (hS _ hmem).2)
  have hh_int_a : Integrable (fun y : ℝ ↦ h ((a : ℂ) + (y : ℂ) * I)) :=
    (hf_int_a.sub (integrable_finsetSum S hK_int_a)).congr
      (Eventually.of_forall fun y ↦ (ha_eq y).symm)
  have hh_int_b : Integrable (fun y : ℝ ↦ h ((b : ℂ) + (y : ℂ) * I)) :=
    (hf_int_b.sub (integrable_finsetSum S hK_int_b)).congr
      (Eventually.of_forall fun y ↦ (hb_eq y).symm)
  have hh_decay : Tendsto
      (fun Y : ℝ ↦ ∫ x in a..b, (‖h ((x : ℂ) + (Y : ℂ) * I)‖ + ‖h ((x : ℂ) - (Y : ℂ) * I)‖))
      atTop (𝓝 0) := by
    have hK_decay : Tendsto (fun Y : ℝ ↦ ∑ p ∈ S, ‖res p‖ * ∫ x in a..b,
        (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ + ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _p ∈ S, (0 : ℝ) by simp]
      exact tendsto_finsetSum S fun p _ ↦ by
        simpa using (tendsto_horizontal_norm_poleKernel hab.le p).const_mul ‖res p‖
    refine squeeze_zero' ?_ ?_ (by simpa using hf_decay.add hK_decay)
    · filter_upwards with Y
      exact intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
    · filter_upwards [eventually_gt_atTop (1 + ∑ p ∈ S, |p.im|)] with Y hY
      have hp_im_lt : ∀ p ∈ S, |p.im| < Y := fun p hp ↦
        lt_of_le_of_lt
          (Finset.single_le_sum (f := fun q : ℂ ↦ |q.im|) (fun q _ ↦ abs_nonneg q.im) hp)
          (by linarith)
      have hnot_mem : ∀ s : ℝ, Y ≤ |s| → ∀ x : ℝ, (x : ℂ) + (s : ℂ) * I ∉ (S : Set ℂ) :=
        fun s hs x hmem ↦ not_lt_of_ge hs (by simpa using hp_im_lt _ hmem)
      have hnot_bot : ∀ x : ℝ, (x : ℂ) - (Y : ℂ) * I ∉ (S : Set ℂ) := fun x ↦ by
        simpa [sub_eq_add_neg, neg_mul] using
          hnot_mem (-Y) (by rw [abs_neg]; exact le_abs_self Y) x
      have hh_top_eq : ∀ x : ℝ, h ((x : ℂ) + (Y : ℂ) * I) = g ((x : ℂ) + (Y : ℂ) * I) :=
        fun x ↦ hh_eq _ (hnot_mem Y (le_abs_self Y) x)
      have hh_bot_eq : ∀ x : ℝ, h ((x : ℂ) - (Y : ℂ) * I) = g ((x : ℂ) - (Y : ℂ) * I) :=
        fun x ↦ hh_eq _ (hnot_bot x)
      have hcont_h : ContinuousOn (fun x : ℝ ↦
          ‖h ((x : ℂ) + (Y : ℂ) * I)‖ + ‖h ((x : ℂ) - (Y : ℂ) * I)‖) (Icc a b) :=
        (continuous_norm.comp_continuousOn
          (hh_diff.continuousOn.comp (by fun_prop) fun x hx ↦ by simpa using hx)).add
        (continuous_norm.comp_continuousOn
          (hh_diff.continuousOn.comp (by fun_prop) fun x hx ↦ by simpa using hx))
      have hcont_f : ContinuousOn (fun x : ℝ ↦
          ‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖) (Icc a b) :=
        (continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp (by fun_prop) fun x hx ↦
          ⟨by simpa using hx, hnot_mem Y (le_abs_self Y) x⟩)).add
        (continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp (by fun_prop) fun x hx ↦
          ⟨by simpa using hx, hnot_bot x⟩))
      have hcont_p : ∀ p ∈ S, ContinuousOn (fun x : ℝ ↦ ‖res p‖ *
          (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ +
            ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖)) (Icc a b) := fun p hp ↦ by
        have hY_abs : |p.im| < |Y| := (hp_im_lt p hp).trans_le (le_abs_self Y)
        have hbot : Continuous (fun x : ℝ ↦ ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖) := by
          simpa [sub_eq_add_neg, neg_mul] using
            (continuous_poleKernel_horiz (A := A) (y := -Y) (by rwa [abs_neg])).norm
        exact (((continuous_poleKernel_horiz (A := A) hY_abs).norm.add hbot).const_mul
          _).continuousOn
      have hpt_le : ∀ x ∈ Icc a b,
          ‖h ((x : ℂ) + (Y : ℂ) * I)‖ + ‖h ((x : ℂ) - (Y : ℂ) * I)‖ ≤
            (‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖) +
              ∑ p ∈ S, ‖res p‖ * (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ +
                ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖) := fun x _ ↦ by
        have hbz : ∀ z : ℂ, ‖g z‖ ≤ ‖f z‖ + ∑ p ∈ S, ‖res p‖ * ‖poleKernel p A z‖ := fun z ↦
          (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le S _).trans_eq
            (by simp_rw [norm_mul])) _)
        rw [hh_top_eq x, hh_bot_eq x]
        have hsum_split : (∑ p ∈ S, ‖res p‖ * (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ +
            ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖)) =
            (∑ p ∈ S, ‖res p‖ * ‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖) +
              ∑ p ∈ S, ‖res p‖ * ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        linarith [hbz ((x : ℂ) + (Y : ℂ) * I), hbz ((x : ℂ) - (Y : ℂ) * I)]
      have hcont_sum : ContinuousOn (fun x : ℝ ↦ ∑ p ∈ S, ‖res p‖ *
          (‖poleKernel p A ((x : ℂ) + (Y : ℂ) * I)‖ +
            ‖poleKernel p A ((x : ℂ) - (Y : ℂ) * I)‖)) (Icc a b) :=
        continuousOn_finsetSum S hcont_p
      have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hab.le
        (hcont_h.intervalIntegrable_of_Icc hab.le)
        ((hcont_f.add hcont_sum).intervalIntegrable_of_Icc hab.le) hpt_le
      dsimp only [Pi.add_apply] at hint_mono
      rw [intervalIntegral.integral_add (hcont_f.intervalIntegrable_of_Icc hab.le)
        (hcont_sum.intervalIntegrable_of_Icc hab.le),
        intervalIntegral.integral_finsetSum
          fun p hp ↦ (hcont_p p hp).intervalIntegrable_of_Icc hab.le] at hint_mono
      refine hint_mono.trans (add_le_add_right (Finset.sum_le_sum fun p _ ↦ ?_) _)
      rw [intervalIntegral.integral_const_mul]
  have hh_shift := verticalIntegral_eq_of_differentiableOn_strip hab.le hh_diff hh_int_a hh_int_b
    hh_decay
  have hva : verticalIntegral a h = verticalIntegral a f - verticalIntegral a Ksum := by
    rw [verticalIntegral_congr ha_eq]
    exact verticalIntegral_sub hf_int_a (integrable_finsetSum S hK_int_a)
  have hvb : verticalIntegral b h = verticalIntegral b f - verticalIntegral b Ksum := by
    rw [verticalIntegral_congr hb_eq]
    exact verticalIntegral_sub hf_int_b (integrable_finsetSum S hK_int_b)
  have hKa : verticalIntegral a Ksum = 0 := by
    rw [verticalIntegral_finset_sum S a _ hK_int_a]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [verticalIntegral_const_mul, verticalIntegral_poleKernel_left (hS p hp).1 haA, mul_zero]
  have hKb : verticalIntegral b Ksum = ∑ p ∈ S, res p := by
    rw [verticalIntegral_finset_sum S b _ hK_int_b]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [verticalIntegral_const_mul, verticalIntegral_poleKernel_right (hS p hp).2 hbA, mul_one]
  rw [hva, hvb, hKa, hKb] at hh_shift
  linear_combination -hh_shift

/-- Vertical-line contour shift across finitely many real simple poles in `(a, b)`:
if `f` is complex-differentiable on `{z | a ≤ z.re ≤ b}` outside the real poles `S ⊆ (a, b)`,
has simple-pole residue `res p` at each `p ∈ S`, is vertically integrable on `a + ℝ * I` and
`b + ℝ * I`, and satisfies horizontal-edge norm decay as `Y → ∞`, then
`verticalIntegral b f - verticalIntegral a f = ∑ p ∈ S, res p`. -/
theorem verticalIntegral_sub_eq_sum_residues {a b : ℝ} (hab : a < b)
    (S : Finset ℝ) (hS : ∀ p ∈ S, a < p ∧ p < b) (res : ℝ → ℂ) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f
      ({z : ℂ | z.re ∈ Icc a b} \ ((fun p : ℝ ↦ (p : ℂ)) '' (S : Set ℝ))))
    (hf_res : ∀ p ∈ S,
      Tendsto (fun z : ℂ ↦ (z - (p : ℂ)) * f z) (𝓝[≠] (p : ℂ)) (𝓝 (res p)))
    (hf_int_a : Integrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)))
    (hf_int_b : Integrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)))
    (hf_decay : Tendsto
      (fun Y : ℝ ↦ ∫ x in a..b, (‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖))
      atTop (𝓝 0)) :
    verticalIntegral b f - verticalIntegral a f = ∑ p ∈ S, res p := by
  let emb : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  have hset : (((S.map emb : Finset ℂ) : Set ℂ)) = (fun p : ℝ ↦ (p : ℂ)) '' (S : Set ℝ) := by
    simp [emb]
  have hmain := verticalIntegral_sub_eq_sum_residues_complex hab (S.map emb)
    (fun z hz ↦ by rcases Finset.mem_map.mp hz with ⟨p, hp, rfl⟩; simpa [emb] using hS p hp)
    (fun z ↦ res z.re) (hset.symm ▸ hf_diff)
    (fun z hz ↦ by rcases Finset.mem_map.mp hz with ⟨p, hp, rfl⟩; simpa [emb] using hf_res p hp)
    hf_int_a hf_int_b hf_decay
  simpa [emb] using hmain

/-- Single simple-pole vertical contour shift across a pole `p ∈ ℂ` with `a < p.re < b`. -/
theorem verticalIntegral_sub_eq_residue {a b : ℝ} {p r : ℂ} (hap : a < p.re) (hpb : p.re < b)
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f ({z : ℂ | z.re ∈ Icc a b} \ {p}))
    (hf_res : Tendsto (fun z : ℂ ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 r))
    (hf_int_a : Integrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)))
    (hf_int_b : Integrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)))
    (hf_decay : Tendsto
      (fun Y : ℝ ↦ ∫ x in a..b, (‖f ((x : ℂ) + (Y : ℂ) * I)‖ + ‖f ((x : ℂ) - (Y : ℂ) * I)‖))
      atTop (𝓝 0)) :
    verticalIntegral b f - verticalIntegral a f = r := by
  simpa using verticalIntegral_sub_eq_sum_residues_complex (hap.trans hpb) {p}
    (by simp [hap, hpb]) (fun _ ↦ r) (by simpa using hf_diff) (by simpa using hf_res)
    hf_int_a hf_int_b hf_decay

end ContourShift

section CahenMellin

private lemma continuous_Gamma_vertical {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n) :
    Continuous (fun y : ℝ ↦ Gamma ((c : ℂ) + (y : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun y ↦
    (differentiableAt_Gamma _ fun m hm ↦
      hc m (by simpa using congrArg Complex.re hm)).continuousAt.comp (by fun_prop)

private lemma exists_vertical_Gamma_mul_one_add_abs_exp_bound {c θ : ℝ} (hc : ∀ n : ℕ, c ≠ -n)
    (hθ : θ < Real.pi / 2) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ y : ℝ,
      ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) * Real.exp (θ * |y|) ≤
        C * Real.exp (-(ε * |y|)) := by
  let ε : ℝ := (Real.pi / 2 - θ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont : Continuous (fun y : ℝ ↦
      ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) * Real.exp ((θ + ε) * |y|)) :=
    ((continuous_Gamma_vertical hc).norm.mul (by fun_prop)).mul (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hcont.continuousOn
  obtain ⟨_, c₂, _, hc₂, hstirl⟩ := exists_vertical_Gamma_bounds c
  let m : ℕ := ⌈max (c - 1 / 2) 0⌉₊ + 1
  let C : ℝ := max M₁ 1 + 2 * c₂ * ((m.factorial : ℝ) / ε ^ m)
  refine ⟨C, ε, by positivity, hε, fun y ↦ ?_⟩
  rcases le_total |y| 1 with hy1 | hy1
  · have hb : ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) * Real.exp ((θ + ε) * |y|) ≤ M₁ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₁ y (abs_le.mp hy1))
    have hC_ge : M₁ ≤ C := (le_max_left M₁ 1).trans (le_add_of_nonneg_right (by positivity))
    have hrew : Real.exp (θ * |y|) = Real.exp ((θ + ε) * |y|) * Real.exp (-(ε * |y|)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hrew, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.trans hC_ge) (Real.exp_pos _).le
  · have hΓ := (hstirl y hy1).2
    have h1y : 1 + |y| ≤ 2 * |y| := by linarith
    have hy_pos : 0 < |y| := lt_of_lt_of_le one_pos hy1
    have hexp_le : c - 1 / 2 + 1 ≤ (m : ℝ) := by
      dsimp [m]; push_cast; linarith [le_max_left (c - 1 / 2) 0, Nat.le_ceil (max (c - 1 / 2) 0)]
    have hrpow : |y| ^ (c - 1 / 2) * |y| ≤ ((m.factorial : ℝ) / ε ^ m) * Real.exp (ε * |y|) := by
      have h1 : |y| ^ (c - 1 / 2) * |y| ≤ |y| ^ m := by
        calc
          |y| ^ (c - 1 / 2) * |y| = |y| ^ (c - 1 / 2) * |y| ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = |y| ^ (c - 1 / 2 + 1) := (Real.rpow_add hy_pos _ _).symm
          _ ≤ |y| ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hexp_le
          _ = |y| ^ m := Real.rpow_natCast |y| m
      have hfac := Real.pow_div_factorial_le_exp (ε * |y|) (by positivity) m
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)] at hfac
      exact h1.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε m)]; linarith)
    have hC_ge : 2 * c₂ * ((m.factorial : ℝ) / ε ^ m) ≤ C :=
      le_add_of_nonneg_left (by positivity)
    have hexp_eq : Real.exp (ε * |y|) * Real.exp (-Real.pi * |y| / 2) * Real.exp (θ * |y|) =
        Real.exp (-(ε * |y|)) := by
      rw [← Real.exp_add, ← Real.exp_add]; dsimp [ε]; ring_nf
    calc
      ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) * Real.exp (θ * |y|)
          ≤ (c₂ * |y| ^ (c - 1 / 2) * Real.exp (-Real.pi * |y| / 2)) * (2 * |y|) *
              Real.exp (θ * |y|) := by gcongr
      _ = 2 * c₂ * (|y| ^ (c - 1 / 2) * |y|) *
            (Real.exp (-Real.pi * |y| / 2) * Real.exp (θ * |y|)) := by ring
      _ ≤ 2 * c₂ * (((m.factorial : ℝ) / ε ^ m) * Real.exp (ε * |y|)) *
            (Real.exp (-Real.pi * |y| / 2) * Real.exp (θ * |y|)) := by gcongr
      _ = 2 * c₂ * ((m.factorial : ℝ) / ε ^ m) *
            (Real.exp (ε * |y|) * Real.exp (-Real.pi * |y| / 2) * Real.exp (θ * |y|)) := by ring
      _ = 2 * c₂ * ((m.factorial : ℝ) / ε ^ m) * Real.exp (-(ε * |y|)) := by rw [hexp_eq]
      _ ≤ C * Real.exp (-(ε * |y|)) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le

private lemma norm_cpow_neg_vertical_le {z : ℂ} (hz0 : z ≠ 0) {r₁ R₁ θ : ℝ} (hr₁ : 0 < r₁)
    (hz_lo : r₁ ≤ ‖z‖) (hz_hi : ‖z‖ ≤ R₁) (hz_arg : |z.arg| ≤ θ) (a y : ℝ) :
    ‖z ^ (-((a : ℂ) + (y : ℂ) * I))‖ ≤
      Real.exp (max (-a * Real.log r₁) (-a * Real.log R₁)) * Real.exp (θ * |y|) := by
  rw [norm_cpow_of_ne_zero hz0]
  have hre : (-((a : ℂ) + (y : ℂ) * I)).re = -a := by simp
  have him : (-((a : ℂ) + (y : ℂ) * I)).im = -y := by simp
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg, show -(z.arg * -y) = z.arg * y by ring]
  have hlog_lo : Real.log r₁ ≤ Real.log ‖z‖ := Real.log_le_log hr₁ hz_lo
  have hlog_hi : Real.log ‖z‖ ≤ Real.log R₁ := Real.log_le_log (hr₁.trans_le hz_lo) hz_hi
  have hrpow : ‖z‖ ^ (-a) ≤ Real.exp (max (-a * Real.log r₁) (-a * Real.log R₁)) := by
    rw [Real.rpow_def_of_pos (hr₁.trans_le hz_lo), mul_comm]
    refine Real.exp_le_exp.mpr ?_
    rcases le_total 0 (-a) with ha | ha
    · exact (mul_le_mul_of_nonneg_left hlog_hi ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hlog_lo ha).trans (le_max_left _ _)
  have hexp : Real.exp (z.arg * y) ≤ Real.exp (θ * |y|) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hz_arg (abs_nonneg y))))
  exact mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.exp_pos _).le

/-- Vertical integrability of the Cahen-Mellin integrand `y ↦ Γ(c + y * I) * z ^ (-(c + y * I))`
along any pole-free vertical line `c ∉ -ℕ` for `z ∈ ℂ` with `0 < z.re`. -/
theorem integrable_Gamma_mul_cpow_neg_vertical {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n)
    {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun y : ℝ ↦ Gamma ((c : ℂ) + (y : ℂ) * I) * z ^ (-((c : ℂ) + (y : ℂ) * I))) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have harg : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  obtain ⟨C, ε, _, hε, hbound⟩ := exists_vertical_Gamma_mul_one_add_abs_exp_bound hc harg
  let K : ℝ := Real.exp (max (-c * Real.log ‖z‖) (-c * Real.log ‖z‖))
  have hcont : Continuous
      (fun y : ℝ ↦ Gamma ((c : ℂ) + (y : ℂ) * I) * z ^ (-((c : ℂ) + (y : ℂ) * I))) := by
    refine (continuous_Gamma_vertical hc).mul ?_
    simp_rw [cpow_def_of_ne_zero hz0]; fun_prop
  refine ((TauCeti.integrable_exp_neg_mul_abs hε).const_mul (C * K)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  have hcp := norm_cpow_neg_vertical_le hz0 (norm_pos_iff.mpr hz0) le_rfl le_rfl le_rfl c y
  have h1 : ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ ≤ ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) :=
    le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg y])
  calc
    ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * ‖z ^ (-((c : ℂ) + (y : ℂ) * I))‖
        ≤ (‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|)) * (K * Real.exp (|z.arg| * |y|)) :=
          mul_le_mul h1 hcp (norm_nonneg _) (by positivity)
    _ = K * (‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) * Real.exp (|z.arg| * |y|)) := by ring
    _ ≤ K * (C * Real.exp (-(ε * |y|))) := mul_le_mul_of_nonneg_left (hbound y) (by positivity)
    _ = C * K * Real.exp (-(ε * |y|)) := by ring

/-- Vertical integrability of the positive-real Cahen-Mellin integrand
`y ↦ Γ(c + y * I) * x ^ (-(c + y * I))` along `c ∉ -ℕ` for `0 < x`. -/
theorem integrable_Gamma_mul_ofReal_cpow_neg_vertical {c x : ℝ} (hc : ∀ n : ℕ, c ≠ -n)
    (hx : 0 < x) :
    Integrable (fun y : ℝ ↦
      Gamma ((c : ℂ) + (y : ℂ) * I) * (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))) :=
  integrable_Gamma_mul_cpow_neg_vertical hc (by simpa using hx)

/-- Classical Cahen-Mellin exponential integral on `(0, ∞)`: for `0 < c` and `0 < x`,
`(2 * π)⁻¹ * ∫ y : ℝ, Γ(c + y * I) * x ^ (-(c + y * I)) = exp (-x)`. -/
theorem verticalIntegral_Gamma_mul_cpow_neg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    verticalIntegral c (fun s : ℂ ↦ Gamma s * (x : ℂ) ^ (-s)) = Real.exp (-x) := by
  rw [verticalIntegral_mul_cpow_neg_eq_mellinInv, mellinInv_Gamma hc hx]

/-- Right-half-plane Cahen-Mellin exponential integral: for `0 < c` and `z ∈ ℂ` with `0 < z.re`,
`verticalIntegral c (fun s ↦ Gamma s * z ^ (-s)) = exp (-z)`. -/
theorem verticalIntegral_Gamma_mul_cpow_neg_complex {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : 0 < z.re) :
    verticalIntegral c (fun s : ℂ ↦ Gamma s * z ^ (-s)) = exp (-z) := by
  have hc_pole : ∀ n : ℕ, c ≠ -n := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hdiff_lhs : DifferentiableOn ℂ
      (fun w : ℂ ↦ verticalIntegral c (fun s : ℂ ↦ Gamma s * w ^ (-s))) U := by
    intro z₀ hz₀
    have hz₀_re : 0 < z₀.re := hz₀
    have hz₀_slit : z₀ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz₀_re)
    have harg₀ : |z₀.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₀_re)
    let θ : ℝ := (|z₀.arg| + Real.pi / 2) / 2
    have hθ_gt : |z₀.arg| < θ := by dsimp [θ]; linarith
    have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith
    let r₁ : ℝ := z₀.re / 2
    have hr₁ : 0 < r₁ := half_pos hz₀_re
    let R₁ : ℝ := ‖z₀‖ + 1
    let V : Set ℂ := {w : ℂ | r₁ < w.re ∧ ‖w‖ < R₁ ∧ |w.arg| < θ}
    have hV_nhds : V ∈ 𝓝 z₀ := Filter.inter_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz₀_re))
      (Filter.inter_mem
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖z₀‖))
        ((continuous_abs.continuousAt.comp (continuousAt_arg hz₀_slit)).eventually
          (gt_mem_nhds hθ_gt)))
    obtain ⟨C, ε, _, hε, hΓ_bound⟩ :=
      exists_vertical_Gamma_mul_one_add_abs_exp_bound hc_pole hθ_lt
    let K : ℝ := Real.exp (max (-(c + 1) * Real.log r₁) (-(c + 1) * Real.log R₁))
    let F : ℂ → ℝ → ℂ := fun w y ↦
      Gamma ((c : ℂ) + (y : ℂ) * I) * w ^ (-((c : ℂ) + (y : ℂ) * I))
    let F' : ℂ → ℝ → ℂ := fun w y ↦
      Gamma ((c : ℂ) + (y : ℂ) * I) *
        (-((c : ℂ) + (y : ℂ) * I) * w ^ (-((c : ℂ) + (y : ℂ) * I) - 1))
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_re
    have hF'_cont : Continuous (F' z₀) := by
      refine (continuous_Gamma_vertical hc_pole).mul (Continuous.mul (by fun_prop) ?_)
      simp_rw [cpow_def_of_ne_zero hz₀_ne]; fun_prop
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun y : ℝ ↦ (C * (1 + |c|) * K) * Real.exp (-(ε * |y|))) hV_nhds
      (by
        filter_upwards [hV_nhds] with w hw
        exact (integrable_Gamma_mul_cpow_neg_vertical hc_pole
          (hr₁.trans hw.1)).aestronglyMeasurable)
      (integrable_Gamma_mul_cpow_neg_vertical hc_pole hz₀_re) hF'_cont.aestronglyMeasurable
      (Eventually.of_forall fun y w hw ↦ by
        have hw_re : 0 < w.re := hr₁.trans hw.1
        have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
        have hw_lo : r₁ ≤ ‖w‖ := hw.1.le.trans ((le_abs_self w.re).trans (abs_re_le_norm w))
        have hexp_eq : -((c : ℂ) + (y : ℂ) * I) - 1 = -(((c + 1 : ℝ) : ℂ) + (y : ℂ) * I) := by
          push_cast; ring
        have hcp := norm_cpow_neg_vertical_le hw_ne hr₁ hw_lo hw.2.1.le hw.2.2.le (c + 1) y
        have hnorm_s : ‖-((c : ℂ) + (y : ℂ) * I)‖ ≤ (1 + |c|) * (1 + |y|) := by
          have htri : ‖-((c : ℂ) + (y : ℂ) * I)‖ ≤ |c| + |y| := by
            rw [norm_neg]; exact (norm_add_le _ _).trans (by simp)
          nlinarith [abs_nonneg c, abs_nonneg y]
        dsimp [F']
        rw [norm_mul, norm_mul, hexp_eq]
        calc
          ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ *
              (‖-((c : ℂ) + (y : ℂ) * I)‖ * ‖w ^ (-(((c + 1 : ℝ) : ℂ) + (y : ℂ) * I))‖)
              ≤ ‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ *
                  (((1 + |c|) * (1 + |y|)) * (K * Real.exp (θ * |y|))) := by gcongr
          _ = (1 + |c|) * K *
                (‖Gamma ((c : ℂ) + (y : ℂ) * I)‖ * (1 + |y|) * Real.exp (θ * |y|)) := by ring
          _ ≤ (1 + |c|) * K * (C * Real.exp (-(ε * |y|))) :=
              mul_le_mul_of_nonneg_left (hΓ_bound y) (by positivity)
          _ = C * (1 + |c|) * K * Real.exp (-(ε * |y|)) := by ring)
      ((TauCeti.integrable_exp_neg_mul_abs hε).const_mul _)
      (Eventually.of_forall fun y w hw ↦ by
        have hw_slit : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (hr₁.trans hw.1))
        have hd := (hasDerivAt_id w).cpow_const (c := -((c : ℂ) + (y : ℂ) * I)) hw_slit
        rw [mul_one] at hd
        exact hd.const_mul (Gamma ((c : ℂ) + (y : ℂ) * I)))
    exact (hparam.2.differentiableAt.const_mul (2 * Real.pi : ℂ)⁻¹).differentiableWithinAt
  have han_lhs : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ verticalIntegral c (fun s : ℂ ↦ Gamma s * w ^ (-s))) U :=
    hdiff_lhs.analyticOnNhd hU_open
  have han_rhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ exp (-w)) U :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn.analyticOnNhd
      hU_open
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      verticalIntegral c (fun s : ℂ ↦ Gamma s * w ^ (-s)) = exp (-w) := by
    let u : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hu_lim : Tendsto u atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 1).comp
        (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))),
        Eventually.of_forall fun n heq ↦ by
          have h1 : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ = 1 := ofReal_injective heq
          linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
    refine fun hev ↦ ?_
    rcases (hu_lim.eventually hev).exists with ⟨n, hn⟩
    exact hn (by
      dsimp [u]
      rw [verticalIntegral_Gamma_mul_cpow_neg hc (by positivity), ← ofReal_neg, ofReal_exp])
  exact han_lhs.eqOn_of_preconnected_of_frequently_eq han_rhs
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq hz

/-- Generalized scaled Cahen-Mellin integral on `c < 0` for `0 < h`, `0 < ρ.re`, and `0 < x`
(Erdélyi et al., *Tables of Integral Transforms*, Vol. 1, Section 6.3):
`verticalIntegral c (fun s ↦ x ^ (-s) * h⁻¹ * ρ ^ (s / h) * Γ(-s / h)) = exp (-ρ * x ^ (-h))`. -/
theorem verticalIntegral_scaled_Gamma {h c x : ℝ} {ρ : ℂ} (hh : 0 < h) (hρ : 0 < ρ.re)
    (hc : c < 0) (hx : 0 < x) :
    verticalIntegral c
      (fun s : ℂ ↦ (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * ρ ^ (s / (h : ℂ)) * Gamma (-s / (h : ℂ))) =
      exp (-ρ * (x : ℂ) ^ (-(h : ℂ))) := by
  have hσ : 0 < -c / h := div_pos (neg_pos.mpr hc) hh
  have hr : 0 < x ^ (-h) := Real.rpow_pos_of_pos hx (-h)
  have hρ0 : ρ ≠ 0 := fun h0 ↦ by simp [h0] at hρ
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  let z : ℂ := ρ * ((x ^ (-h) : ℝ) : ℂ)
  have hcm := verticalIntegral_Gamma_mul_cpow_neg_complex hσ (z := z)
    (by simpa [z] using mul_pos hρ hr)
  have hscale := verticalIntegral_scale_var (c := c / h) (inv_pos.mpr hh)
    (fun w : ℂ ↦ Gamma w * z ^ (-w))
  rw [div_inv_eq_mul, div_mul_cancel₀ _ hh.ne', ofReal_inv, inv_inv, ← neg_div] at hscale
  have hrew : ∀ s : ℂ,
      (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * ρ ^ (s / (h : ℂ)) * Gamma (-s / (h : ℂ)) =
        (h : ℂ)⁻¹ * (Gamma (-(h : ℂ)⁻¹ * s) * z ^ (-(-(h : ℂ)⁻¹ * s))) := fun s ↦ by
    have hz0 : z ≠ 0 := mul_ne_zero hρ0 (ofReal_ne_zero.mpr hr.ne')
    have hxC0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hcpow : z ^ (s / (h : ℂ)) = (x : ℂ) ^ (-s) * ρ ^ (s / (h : ℂ)) := by
      rw [cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero hxC0, cpow_def_of_ne_zero hρ0, ← exp_add]
      congr 1
      rw [show z = ρ * ((x ^ (-h) : ℝ) : ℂ) from rfl, log_mul_ofReal _ hr _ hρ0,
        Real.log_rpow hx, ofReal_mul, ofReal_neg, ← ofReal_log hx.le]
      field_simp [hhC]
    rw [show -(-(h : ℂ)⁻¹ * s) = s / (h : ℂ) by ring,
      show -(h : ℂ)⁻¹ * s = -s / (h : ℂ) by ring, hcpow]
    ring
  calc
    verticalIntegral c
        (fun s : ℂ ↦ (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * ρ ^ (s / (h : ℂ)) * Gamma (-s / (h : ℂ)))
        = verticalIntegral c
            (fun s : ℂ ↦ (h : ℂ)⁻¹ * (Gamma (-(h : ℂ)⁻¹ * s) * z ^ (-(-(h : ℂ)⁻¹ * s)))) :=
          verticalIntegral_congr fun _ ↦ hrew _
    _ = (h : ℂ)⁻¹ * ((h : ℂ) * verticalIntegral (-c / h) (fun w ↦ Gamma w * z ^ (-w))) := by
          rw [verticalIntegral_const_mul, hscale]
    _ = exp (-z) := by rw [← mul_assoc, inv_mul_cancel₀ hhC, one_mul, hcm]
    _ = exp (-ρ * (x : ℂ) ^ (-(h : ℂ))) := by
          simp only [z, ofReal_cpow hx.le, ofReal_neg, neg_mul]

/-- Real-parameter scaled Cahen-Mellin integral on `c < 0` for `0 < h`, `0 < ρ`, and `0 < x`. -/
theorem verticalIntegral_scaled_Gamma_ofReal {h ρ c x : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hc : c < 0) (hx : 0 < x) :
    verticalIntegral c (fun s : ℂ ↦
      (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * (ρ : ℂ) ^ (s / (h : ℂ)) * Gamma (-s / (h : ℂ))) =
      Real.exp (-ρ * x ^ (-h)) := by
  rw [verticalIntegral_scaled_Gamma hh (by simpa using hρ) hc hx, ← ofReal_neg (h : ℝ),
    ← ofReal_cpow hx.le, ← ofReal_neg (ρ : ℝ), ← ofReal_mul, ofReal_exp]

/-- Inverted-parameter scaled Cahen-Mellin integral on `c < 0` with `ρ ^ (-s / h)` (`0 < h`,
`0 < ρ.re`, `0 < x`), evaluating to `exp (-ρ⁻¹ * x ^ (-h))`. -/
theorem verticalIntegral_scaled_Gamma_neg_div {h c x : ℝ} {ρ : ℂ} (hh : 0 < h)
    (hρ : 0 < ρ.re) (hc : c < 0) (hx : 0 < x) :
    verticalIntegral c
      (fun s : ℂ ↦ (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * ρ ^ (-s / (h : ℂ)) * Gamma (-s / (h : ℂ))) =
      exp (-ρ⁻¹ * (x : ℂ) ^ (-(h : ℂ))) := by
  have hρ0 : ρ ≠ 0 := fun h0 ↦ by simp [h0] at hρ
  have hinv_re : 0 < (ρ⁻¹).re := by rw [inv_re]; exact div_pos hρ (normSq_pos.mpr hρ0)
  have harg_ne : ρ.arg ≠ Real.pi := fun hpi ↦ by
    have hlt := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hρ)
    rw [hpi, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]
  rw [← verticalIntegral_scaled_Gamma hh hinv_re hc hx]
  refine verticalIntegral_congr fun y ↦ ?_
  have hinv_cpow : ∀ w : ℂ, ρ ^ (-w) = (ρ⁻¹) ^ w := fun w ↦ by
    rw [cpow_def_of_ne_zero hρ0, cpow_def_of_ne_zero (inv_ne_zero hρ0), log_inv ρ harg_ne,
      neg_mul, mul_neg]
  simp only [neg_div, hinv_cpow]

/-- Positive-abscissa scaled Cahen-Mellin integral (Erdélyi et al., *Tables of Integral Transforms*,
Vol. 1, eq. 6.3.16): for `0 < h`, `0 < ρ.re`, `0 < c`, and `0 < x`,
`verticalIntegral c (fun s ↦ x ^ (-s) * h⁻¹ * ρ ^ (-s / h) * Γ(s / h)) = exp (-ρ * x ^ h)`. -/
theorem verticalIntegral_scaled_Gamma_pos {h c x : ℝ} {ρ : ℂ} (hh : 0 < h) (hρ : 0 < ρ.re)
    (hc : 0 < c) (hx : 0 < x) :
    verticalIntegral c
      (fun s : ℂ ↦ (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * ρ ^ (-s / (h : ℂ)) * Gamma (s / (h : ℂ))) =
      exp (-ρ * (x : ℂ) ^ (h : ℂ)) := by
  have hx_inv : 0 < x⁻¹ := inv_pos.mpr hx
  have hneg := verticalIntegral_scaled_Gamma hh hρ (neg_lt_zero.mpr hc) hx_inv
  rw [← verticalIntegral_neg_var (-c), neg_neg] at hneg
  have hcongr : verticalIntegral c
      (fun s : ℂ ↦ (x : ℂ) ^ (-s) * (h : ℂ)⁻¹ * ρ ^ (-s / (h : ℂ)) * Gamma (s / (h : ℂ))) =
      verticalIntegral c (fun w : ℂ ↦
        ((x⁻¹ : ℝ) : ℂ) ^ (-(-w)) * (h : ℂ)⁻¹ * ρ ^ (-w / (h : ℂ)) * Gamma (-(-w) / (h : ℂ))) := by
    refine verticalIntegral_congr fun y ↦ ?_
    have hx_pow : ∀ s : ℂ, (x : ℂ) ^ (-s) = ((x⁻¹ : ℝ) : ℂ) ^ s := fun s ↦ by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx_inv.ne'),
        ← ofReal_log hx.le, ← ofReal_log hx_inv.le, Real.log_inv, ofReal_neg, neg_mul, mul_neg]
    simp only [neg_neg, hx_pow]
  rw [hcongr, hneg, ← ofReal_neg (h : ℝ), ← ofReal_cpow hx_inv.le, Real.inv_rpow hx.le,
    Real.rpow_neg hx.le, inv_inv, ofReal_cpow hx.le]

/-- Evaluation witness at `c = 1, x = 1`: `verticalIntegral 1 Gamma = Real.exp (-1)`. -/
theorem verticalIntegral_Gamma_one : verticalIntegral 1 Gamma = Real.exp (-1) := by
  simpa using verticalIntegral_Gamma_mul_cpow_neg one_pos one_pos

/-- Non-real right-half-plane Cahen-Mellin witness at `c = 1` and `z = 1 + I`:
`verticalIntegral 1 (fun s ↦ Gamma s * (1 + I) ^ (-s)) = exp (-(1 + I))`. -/
theorem verticalIntegral_Gamma_mul_one_add_I_cpow_neg :
    verticalIntegral 1 (fun s : ℂ ↦ Gamma s * (1 + I) ^ (-s)) = exp (-(1 + I)) :=
  verticalIntegral_Gamma_mul_cpow_neg_complex one_pos (by simp)

/-- Leftward contour-shift evaluation witness across the simple pole `s = 0` of `Complex.Gamma`:
`verticalIntegral (-1 / 2) Gamma = Real.exp (-1) - 1`. -/
theorem verticalIntegral_Gamma_neg_half :
    verticalIntegral (-1 / 2) Gamma = Real.exp (-1) - 1 := by
  have hshift : verticalIntegral 1 Gamma - verticalIntegral (-1 / 2) Gamma = 1 := by
    refine verticalIntegral_sub_eq_residue (p := 0) (r := 1) (by norm_num) (by norm_num) ?_ ?_ ?_
      ?_ ?_
    · intro z hz
      refine (differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
      rcases m with _ | m
      · exact hz.2 (by simpa using hm)
      · have hre : z.re = -((m + 1 : ℕ) : ℝ) := by simpa using congrArg Complex.re hm
        push_cast at hre; linarith [hz.1.1, show (0 : ℝ) ≤ m from m.cast_nonneg]
    · simpa using tendsto_mul_Gamma_neg_natCast 0
    · refine verticalIntegrable_Gamma fun n hn ↦ ?_
      rcases n with _ | m
      · norm_num at hn
      · push_cast at hn; linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]
    · exact verticalIntegrable_Gamma fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hcont_G : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 2)) (Icc (-1 / 2 : ℝ) 1) :=
        fun x hx ↦ (Real.differentiableAt_Gamma fun m _ ↦
          by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
            (by fun_prop) |>.continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_G
      have hupper : Tendsto (fun Y : ℝ ↦ (3 : ℝ) * max M 0 / Y ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      refine squeeze_zero' ?_ ?_ hupper
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y _
        exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
        have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY
        have hcont_pm : ∀ t : ℝ, t ≠ 0 →
            Continuous (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (t : ℂ) * I)‖) := fun t ht ↦
          continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.norm
            ((differentiableAt_Gamma _ fun m hm ↦ ht (by simpa using congrArg Complex.im hm)
              ).continuousAt.comp (by fun_prop))
        have hcont : ContinuousOn (fun x : ℝ ↦
            ‖Gamma ((x : ℂ) + (Y : ℂ) * I)‖ + ‖Gamma ((x : ℂ) - (Y : ℂ) * I)‖)
            (Icc (-1 / 2 : ℝ) 1) := by
          refine ((hcont_pm Y hY0.ne').add ?_).continuousOn
          simpa [sub_eq_add_neg, neg_mul] using hcont_pm (-Y) (neg_ne_zero.mpr hY0.ne')
        have hmono : (∫ x in (-1 / 2 : ℝ)..1,
            (‖Gamma ((x : ℂ) + (Y : ℂ) * I)‖ + ‖Gamma ((x : ℂ) - (Y : ℂ) * I)‖)) ≤
            ∫ _x in (-1 / 2 : ℝ)..1, (2 * (max M 0 / Y ^ 2)) :=
          intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
            (hcont.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const
            fun x hx ↦ by
              let s : ℂ := (x : ℂ) + (Y : ℂ) * I
              have hgb :=
                norm_Gamma_mul_prod_norm_le (s := s) (n := 2) (by simp [s]; linarith [hx.1])
              rw [Finset.prod_range_succ, Finset.prod_range_one] at hgb
              have hs_im : ∀ k : ℕ, Y ≤ ‖s + (k : ℕ)‖ := fun k ↦ by
                simpa [s, abs_of_pos hY0] using Complex.abs_im_le_norm (s + (k : ℕ))
              have hy2 : Y ^ 2 ≤ ‖s + (0 : ℕ)‖ * ‖s + (1 : ℕ)‖ := by
                rw [sq]; exact mul_le_mul (hs_im 0) (hs_im 1) hY0.le (norm_nonneg _)
              have hGM : Real.Gamma (s.re + (2 : ℕ)) ≤ max M 0 := by
                have hsre : s.re + (2 : ℕ) = x + 2 := by simp [s]
                rw [hsre]
                exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x hx)).trans
                  (le_max_left _ _)
              have hle : ‖Gamma s‖ ≤ max M 0 / Y ^ 2 := by
                rw [le_div_iff₀ (by positivity)]
                exact (mul_le_mul_of_nonneg_left hy2 (norm_nonneg _)).trans (hgb.trans hGM)
              change ‖Gamma s‖ + ‖Gamma ((x : ℂ) - (Y : ℂ) * I)‖ ≤ 2 * (max M 0 / Y ^ 2)
              rw [norm_Gamma_sub_mul_I x Y]; linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        exact hmono.trans_eq (by ring)
  rw [verticalIntegral_Gamma_one] at hshift
  linear_combination -hshift

end CahenMellin

end Complex
