module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Contour Shifts, Gaussian Smoothing, and Zero-Detection Identities for Dirichlet $L$-Functions

This module develops vertical contour-shift infrastructure, Gaussian-smoothed zero-detection
weights, truncated Möbius mollifiers, uniform polynomial vertical-strip bounds, and leftward
vertical contour shifts for complex Dirichlet $L$-functions used in Ingham's zero-density theorem.

## Main declarations

- `DirichletCharacter.inghamSmoothingWeight`: the Gaussian-damped Mellin weight
  `W(u) = (2π)⁻¹ ∫_{(2)} u^{-w} (exp(w^2) / w) dw`, with vertical-shift bounds at `Re w = δ`
  and `Re w = A ≥ 2`, plus the `1`-term identity `norm_inghamSmoothingWeight_inv_sub_one_le`.
- `DirichletCharacter.truncatedMoebiusMollifier`: the truncated Möbius Dirichlet polynomial
  `M_X(χ, s) = ∑_{1 ≤ m ≤ X} μ(m) χ(m) m^{-s}` and its convolution product identity with
  `χ.LFunction` in `Re s > 1`.
- `DirichletCharacter.exists_norm_LFunction_strip_bound_all`: uniform polynomial strip bounds
  covering both nonprincipal `χ` and `DirichletCharacter.LFunctionTrivChar₁`.
- `DirichletCharacter.norm_ingham_contour_left_integral_le_of_ne_one` and
  `DirichletCharacter.norm_ingham_contour_left_integral_le_one`: vertical contour shifts from
  `Re w = 2` to `Re w = 1 / 2 - Re ρ`, accounting for the `s = 1` pole when `χ = 1`.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory intervalIntegral
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: Vertical contour shifts and Gaussian kernels -/

/-- General vertical contour-shift identity via Cauchy–Goursat on rectangles for functions
continuous on `[a, b] × ℝ` and holomorphic off a countable set. -/
private lemma integral_vertical_eq_of_continuousOn_diff_off_countable
    {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) {S : Set ℂ} (hS : S.Countable)
    (hcont : ContinuousOn f (Set.Icc a b ×ℂ Set.univ))
    (hdiff : ∀ z ∈ (Set.Ioo a b ×ℂ Set.univ) \ S, DifferentiableAt ℂ f z)
    (hint_a : Integrable fun t : ℝ ↦ f ((a : ℂ) + (t : ℂ) * Complex.I))
    (hint_b : Integrable fun t : ℝ ↦ f ((b : ℂ) + (t : ℂ) * Complex.I))
    (hhor_pos : Tendsto (fun R : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + (R : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hhor_neg : Tendsto (fun R : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I) := by
  have hrect : ∀ R : ℝ,
      (∫ x in a..b, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in a..b, f ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-R)..R, f ((a : ℂ) + (t : ℂ) * Complex.I)) = 0 := fun R ↦ by
    set z : ℂ := (a : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set w : ℂ := (b : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = a := by simp [z]
    have hw_re : w.re = b := by simp [w]
    simpa only [hz_re, hw_re, show z.im = -R by simp [z], show w.im = R by simp [w],
      smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w S hS
        (hcont.mono fun u hu ↦ by
          rw [Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le hab] at hu
          exact Complex.mem_reProdIm.mpr ⟨hu.1, Set.mem_univ _⟩)
        (fun u hu ↦ hdiff u ⟨by
          have hu' := Complex.mem_reProdIm.mp hu.1
          rw [hz_re, hw_re, min_eq_left hab, max_eq_right hab] at hu'
          exact Complex.mem_reProdIm.mpr ⟨hu'.1, Set.mem_univ _⟩, hu.2⟩)
  have hVb := MeasureTheory.intervalIntegral_tendsto_integral hint_b
    tendsto_neg_atTop_atBot tendsto_id
  have hVa := MeasureTheory.intervalIntegral_tendsto_integral hint_a
    tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hhor_neg.sub hhor_pos).add
    ((tendsto_const_nhds (x := Complex.I)).mul hVb)).sub
    ((tendsto_const_nhds (x := Complex.I)).mul hVa)
  have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R ↦ (hrect R).symm)
  have hmul : Complex.I * ((∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
      ∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)) = 0 := by linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)

/-- Gaussian decay gives vanishing horizontal limits `∫ x in a..b, f(x + s R * I) → 0` as
`R → ∞` for `s ∈ {1, -1}` when dominated by `C * (1 + R)^B * exp(-α * R^2)`. -/
private lemma tendsto_horizontal_of_exp_neg_sq {f : ℂ → ℂ} {a b C B α R₀ s : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B) (hα : 0 < α) (_hs : s = 1 ∨ s = -1)
    (hbd : ∀ R : ℝ, R₀ ≤ R → ∀ x ∈ Set.Icc a b,
      ‖f ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)‖ ≤ C * (1 + R) ^ B * Real.exp (-α * R ^ 2)) :
    Tendsto (fun R : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  have hdom : Tendsto (fun R : ℝ ↦ ((b - a) * C * (2 : ℝ) ^ B) * (R ^ B * Real.exp (-α * R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B α hα).const_mul ((b - a) * C * (2 : ℝ) ^ B)
  have he : Tendsto (fun R : ℝ ↦ (b - a) * C * (1 + R) ^ B * Real.exp (-α * R ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _; positivity)
      ?_ hdom
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR_le : R ≤ R ^ 2 := by nlinarith
    have h1 : (1 + R) ^ B * Real.exp (-α * R ^ 2) ≤ (2 : ℝ) ^ B * R ^ B * Real.exp (-α * R) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) hB)
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
    calc (b - a) * C * (1 + R) ^ B * Real.exp (-α * R ^ 2)
        = (b - a) * C * ((1 + R) ^ B * Real.exp (-α * R ^ 2)) := by ring
      _ ≤ (b - a) * C * ((2 : ℝ) ^ B * R ^ B * Real.exp (-α * R)) := by gcongr
      _ = ((b - a) * C * (2 : ℝ) ^ B) * (R ^ B * Real.exp (-α * R)) := by ring
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop R₀] with R hR
  calc ‖∫ x in a..b, f ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)‖
      ≤ (C * (1 + R) ^ B * Real.exp (-α * R ^ 2)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [Set.uIoc_of_le hab] at hx; exact hbd R hR x ⟨hx.1.le, hx.2⟩
    _ = (b - a) * C * (1 + R) ^ B * Real.exp (-α * R ^ 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

private lemma ofReal_add_ofReal_mul_I_ne_zero {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 ↦
  hx (by simpa using congrArg Complex.re h0)

private lemma ofReal_add_ofReal_mul_I_im_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 ↦
  hy (by simpa using congrArg Complex.im h0)

/-- For `u > 0` and `w : ℂ`, `(u : ℂ) ^ (-w) = ((u⁻¹ : ℝ) : ℂ) ^ w`. -/
theorem ofReal_cpow_neg_eq_inv {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ (-w) = ((u⁻¹ : ℝ) : ℂ) ^ w := by
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hui_ne : ((u⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hu).ne'
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hui_ne,
    ← Complex.ofReal_log hu.le, ← Complex.ofReal_log (inv_pos.mpr hu).le, Real.log_inv]
  congr 1; push_cast; ring

private lemma twoDivKernel_two_integrable :
    Integrable fun t : ℝ ↦
      (2 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 2)) := by
  have hne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 2) ≠ 0 :=
    fun t ↦ mul_ne_zero (ofReal_add_ofReal_mul_I_ne_zero (by norm_num) t) (by
      rw [show (2 : ℂ) + (t : ℂ) * Complex.I + 2 = ((4 : ℝ) : ℂ) + (t : ℂ) * Complex.I by
        push_cast; ring]
      exact ofReal_add_ofReal_mul_I_ne_zero (by norm_num) t)
  have hcont : Continuous fun t : ℝ ↦
      (2 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 2)) :=
    Continuous.div continuous_const
      ((by fun_prop : Continuous fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I).mul
        ((by fun_prop : Continuous fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I).add
          continuous_const)) hne
  have hbd : ∀ t : ℝ,
      ‖(2 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 2))‖ ≤
        (1 / 2) * (1 + ((1 / 2 : ℝ) * t) ^ 2)⁻¹ := fun t ↦ by
    set z : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hz_sq : ‖z‖ ^ 2 = 4 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, pow_two]; norm_num
    have hz2_sq : ‖z + 2‖ ^ 2 = 16 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, pow_two]; norm_num
    have hle : ‖z‖ ≤ ‖z + 2‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hz_sq, hz2_sq]; linarith
    have hden : 4 + t ^ 2 ≤ ‖z‖ * ‖z + 2‖ := by
      rw [← hz_sq, pow_two]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    rw [norm_div, Complex.norm_ofNat, norm_mul,
      show (1 / 2 : ℝ) * (1 + ((1 / 2 : ℝ) * t) ^ 2)⁻¹ = 2 / (4 + t ^ 2) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  exact ((integrable_inv_one_add_mul_sq (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul
    (1 / 2)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbd)

/-- Evaluating `∫ t : ℝ, 2 / ((2 + t * I) * (2 + t * I + 2)) = 0` by even symmetry. -/
private lemma integral_two_div_mul_add_two_eq_zero :
    ∫ t : ℝ, (2 : ℂ) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 2)) = 0 := by
  let f : ℝ → ℂ := fun t ↦
    (2 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 2))
  have hf_int : Integrable f := twoDivKernel_two_integrable
  have hneg : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t := MeasureTheory.integral_neg_eq_self f volume
  have hsym : ∀ t : ℝ, f t + f (-t) =
      (((1 + ((1 / 2 : ℝ) * t) ^ 2)⁻¹ -
        (1 / 2 : ℝ) * (1 + ((1 / 4 : ℝ) * t) ^ 2)⁻¹ : ℝ) : ℂ) := fun t ↦ by
    rw [show (1 + ((1 / 2 : ℝ) * t) ^ 2)⁻¹ = 4 / (4 + t ^ 2) by field_simp; ring,
      show (1 / 2 : ℝ) * (1 + ((1 / 4 : ℝ) * t) ^ 2)⁻¹ = 8 / (16 + t ^ 2) by field_simp; ring]
    have ha : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 :=
      ofReal_add_ofReal_mul_I_ne_zero (by norm_num) t
    have hb : (2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 :=
      fun h ↦ by have := congrArg Complex.re h; simp at this
    have hc : (2 : ℂ) + (t : ℂ) * Complex.I + 2 ≠ 0 :=
      fun h ↦ by have := congrArg Complex.re h; simp at this
    have hd : (2 : ℂ) - (t : ℂ) * Complex.I + 2 ≠ 0 :=
      fun h ↦ by have := congrArg Complex.re h; simp at this
    have h4 : (4 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 4 + t ^ 2).ne'
    have h16 : (16 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 16 + t ^ 2).ne'
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    simp only [f]; push_cast
    rw [show (2 : ℂ) + -(t : ℂ) * Complex.I = (2 : ℂ) - (t : ℂ) * Complex.I by ring]
    field_simp [ha, hb, hc, hd, h4, h16]
    ring_nf; simp only [Complex.I_sq, hI4]; ring
  have hsum_zero : ∫ t : ℝ, (f t + f (-t)) = 0 := by
    simp_rw [hsym, integral_complex_ofReal]
    rw [MeasureTheory.integral_sub (integrable_inv_one_add_mul_sq (by norm_num))
        ((integrable_inv_one_add_mul_sq (by norm_num : (1 / 4 : ℝ) ≠ 0)).const_mul _),
      MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq,
      integral_univ_inv_one_add_mul_sq, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    norm_cast; ring
  have h2int : (2 : ℂ) * ∫ t : ℝ, f t = 0 := by
    calc (2 : ℂ) * ∫ t : ℝ, f t = (∫ t : ℝ, f t) + ∫ t : ℝ, f (-t) := by rw [two_mul, hneg]
      _ = ∫ t : ℝ, (f t + f (-t)) := (MeasureTheory.integral_add hf_int hf_int.comp_neg).symm
      _ = 0 := hsum_zero
  exact (mul_eq_zero.mp h2int).resolve_left (by norm_num)

/-- Pointwise Gaussian decay bound for the Mellin kernel `(exp(w^2) / w) * Y^w` on `Re w = c`. -/
theorem norm_gaussianMellinKernel_le {Y c : ℝ} (hY_pos : 0 < Y) (hc : c ≠ 0) (t : ℝ) :
    ‖(Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((c : ℂ) + (t : ℂ) * Complex.I)) *
      (Y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp (c ^ 2) * Y ^ c / |c|) * Real.exp (-t ^ 2) := by
  set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hnorm_ge : |c| ≤ ‖z‖ := by
    simpa only [show z.re = c by simp [z], Real.norm_eq_abs] using Complex.abs_re_le_norm z
  rw [norm_mul, norm_div, Complex.norm_exp,
    show (z ^ 2).re = c ^ 2 - t ^ 2 by rw [sq, Complex.mul_re]; simp [z]; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, show z.re = c by simp [z],
    show Real.exp (c ^ 2 - t ^ 2) = Real.exp (c ^ 2) * Real.exp (-t ^ 2) by
      rw [← Real.exp_add]; ring_nf]
  calc (Real.exp (c ^ 2) * Real.exp (-t ^ 2) / ‖z‖) * Y ^ c
      ≤ (Real.exp (c ^ 2) * Real.exp (-t ^ 2) / |c|) * Y ^ c :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hc)
          hnorm_ge) (Real.rpow_nonneg hY_pos.le c)
    _ = (Real.exp (c ^ 2) * Y ^ c / |c|) * Real.exp (-t ^ 2) := by ring

/-- Integrability of the Gaussian Mellin kernel `(exp(w^2) / w) * Y^w` on any vertical line
`Re w = c ≠ 0`. -/
theorem integrable_gaussianMellinKernel {Y c : ℝ} (hY_pos : 0 < Y) (hc : c ≠ 0) :
    Integrable fun t : ℝ ↦
      (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
  have hdom : Integrable fun t : ℝ ↦ (Real.exp (c ^ 2) * Y ^ c / |c|) * Real.exp (-t ^ 2) := by
    simpa only [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (c ^ 2) * Y ^ c / |c|)
  have hcont : Continuous fun t : ℝ ↦
      (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
    (Continuous.div (Complex.continuous_exp.comp
      ((by fun_prop : Continuous fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I)).pow 2))
      (by fun_prop) (ofReal_add_ofReal_mul_I_ne_zero hc)).mul
      (continuous_iff_continuousAt.mpr fun _ ↦
        (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hY_ne)).continuousAt.comp
          (by fun_prop))
  exact hdom.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_gaussianMellinKernel_le hY_pos hc))

private lemma integral_gaussianYKernel_eq {Y a b : ℝ} (hY_pos : 0 < Y) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t : ℝ, (Complex.exp (((b : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((b : ℂ) + (t : ℂ) * Complex.I)) * (Y : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, (Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((a : ℂ) + (t : ℂ) * Complex.I)) * (Y : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I) := by
  let f : ℂ → ℂ := fun w ↦ (Complex.exp (w ^ 2) / w) * (Y : ℂ) ^ w
  have hf_diff : ∀ w ∈ Set.Icc a b ×ℂ Set.univ, DifferentiableAt ℂ f w := fun w hw ↦
    ((Complex.differentiableAt_exp.comp w (differentiableAt_id.pow 2)).div differentiableAt_id
      fun h0 ↦ by
        rw [id_eq] at h0
        have h := (Complex.mem_reProdIm.mp hw).1.1; rw [h0, Complex.zero_re] at h; linarith).mul
      (DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr
        hY_pos.ne')))
  set C_bd : ℝ := Real.exp (max (a ^ 2) (b ^ 2)) * max (Y ^ a) (Y ^ b)
  have hhor : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := fun s hs ↦
    tendsto_horizontal_of_exp_neg_sq (C := C_bd) (B := 0) (α := 1) (R₀ := 1)
      hab (by positivity) le_rfl one_pos hs fun R hR x hx ↦ by
      have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      set z : ℂ := (x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I
      have hz_ge : 1 ≤ ‖z‖ := hR.trans ((by rcases hs with rfl | rfl <;>
        simp [abs_of_nonneg (by linarith : 0 ≤ R)] : R ≤ |s * R|).trans
        (by simpa [z] using Complex.abs_im_le_norm z))
      have hx2_le : x ^ 2 ≤ max (a ^ 2) (b ^ 2) :=
        ((sq_le_sq₀ (by linarith [hx.1]) (by linarith)).mpr hx.2).trans (le_max_right _ _)
      have hYx : Y ^ x ≤ max (Y ^ a) (Y ^ b) := by
        rcases le_or_gt 1 Y with hY1 | hY1
        · exact (Real.rpow_le_rpow_of_exponent_le hY1 hx.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hY_pos hY1.le hx.1).trans (le_max_left _ _)
      rw [show f z = (Complex.exp (z ^ 2) / z) * (Y : ℂ) ^ z from rfl, norm_mul, norm_div,
        Complex.norm_exp, show (z ^ 2).re = x ^ 2 - (s * R) ^ 2 by
          rw [sq, Complex.mul_re]; simp [z]; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, show z.re = x by simp [z],
        Real.rpow_zero, mul_one]
      have hexp : Real.exp (x ^ 2 - (s * R) ^ 2) ≤
          Real.exp (max (a ^ 2) (b ^ 2)) * Real.exp (-1 * R ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hx2_le, hs_sq])
      refine (mul_le_mul (div_le_self (Real.exp_pos _).le hz_ge) hYx
        (Real.rpow_nonneg hY_pos.le x) (Real.exp_pos _).le).trans ?_
      dsimp only [C_bd]; rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
  exact integral_vertical_eq_of_continuousOn_diff_off_countable hab Set.countable_empty
    (fun w hw ↦ (hf_diff w hw).continuousAt.continuousWithinAt)
    (fun z hz ↦ hf_diff z (Complex.mem_reProdIm.mpr
      ⟨Set.Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz.1).1, Set.mem_univ _⟩))
    (integrable_gaussianMellinKernel hY_pos ha.ne')
    (integrable_gaussianMellinKernel hY_pos (ha.trans_le hab).ne')
    (by simpa only [one_mul] using hhor 1 (Or.inl rfl))
    (by simpa only [neg_one_mul] using hhor (-1) (Or.inr rfl))

private lemma norm_inv_two_pi_mul_integral_exp_neg_sq_shift_le {f : ℝ → ℂ} {K c : ℝ}
    (hK : 0 ≤ K) (hf_int : Integrable f)
    (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ K * Real.exp (-(t + c) ^ 2)) :
    ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f t‖ ≤ K := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hgauss_int : Integrable fun t : ℝ ↦ Real.exp (-(t + c) ^ 2) := by
    simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).comp_add_right c
  have hgauss : ∫ t : ℝ, Real.exp (-(t + c) ^ 2) = Real.sqrt Real.pi := by
    rw [MeasureTheory.integral_add_right_eq_self (fun t : ℝ ↦ Real.exp (-t ^ 2)) c]
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hint_bd : ‖∫ t : ℝ, f t‖ ≤ K * Real.sqrt Real.pi :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono hf_int.norm (hgauss_int.const_mul K) hf_bd).trans_eq
        (by rw [MeasureTheory.integral_const_mul, hgauss]))
  have hsqrt_le : Real.sqrt Real.pi ≤ 2 * Real.pi := by
    have h1_pi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    linarith [Real.pi_pos, (Real.sqrt_le_sqrt (by nlinarith : Real.pi ≤ Real.pi ^ 2)).trans_eq
      (Real.sqrt_sq Real.pi_pos.le)]
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, f t‖
      ≤ K * (Real.sqrt Real.pi / (2 * Real.pi)) :=
        (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by ring)
    _ ≤ K := (mul_le_mul_of_nonneg_left ((div_le_one hpi_pos).mpr hsqrt_le) hK).trans_eq
        (mul_one K)

/-- Contour-evaluated `1`-term identity for the Gaussian smoothing kernel:
`‖(2π)⁻¹ ∫_{(2)} (exp(w^2) / w) * Y^w - 1‖ ≤ exp(1) * Y⁻¹` for `1 ≤ Y`. -/
private lemma one_term_contour_identity {Y : ℝ} (hY : 1 ≤ Y) :
    ‖(2 * (Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) - 1‖ ≤
      Real.exp 1 * Y⁻¹ := by
  have hY_pos : 0 < Y := by linarith
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
  let f₁ : ℂ → ℂ := fun w ↦ (Complex.exp (w ^ 2) / w) * (Y : ℂ) ^ w
  let K : ℂ → ℂ := fun w ↦ (2 : ℂ) / (w * (w + 2))
  let N : ℂ → ℂ := fun w ↦ Complex.exp (w ^ 2) * (Y : ℂ) ^ w - (2 : ℂ) / (w + 2)
  let h₀ : ℂ → ℂ := fun w ↦ f₁ w - K w
  let h : ℂ → ℂ := Function.update h₀ 0 (deriv N 0)
  have hY_diff : Differentiable ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w) := fun w ↦
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hY_ne)
  have hN_diff : DifferentiableAt ℂ N 0 :=
    ((Complex.differentiableAt_exp.comp 0 (differentiableAt_id.pow 2)).mul (hY_diff 0)).sub
      ((differentiableAt_const 2).div (differentiableAt_id.add_const 2) (by norm_num))
  have hh_cont_zero : ContinuousAt h 0 := by
    refine continuousAt_update_same.mpr (hN_diff.hasDerivAt.tendsto_slope.congr' ?_)
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw hne
    have hw2 : w + 2 ≠ 0 := fun h0 ↦ by
      have : ‖w‖ = 2 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_ofNat]
      have : ‖w‖ < 1 := by simpa only [dist_zero_right] using Metric.mem_ball.mp hw
      linarith
    rw [slope_def_field]; simp only [h₀, f₁, K, N, show N 0 = 0 by simp [N], sub_zero]
    field_simp [hne, hw2]
  have hh_diff_ne : ∀ w : ℂ, w ≠ 0 → w + 2 ≠ 0 → DifferentiableAt ℂ h w := fun w hw hw2 ↦ by
    have hh₀ : DifferentiableAt ℂ h₀ w :=
      (((Complex.differentiableAt_exp.comp w (differentiableAt_id.pow 2)).div
        differentiableAt_id hw).mul (hY_diff w)).sub
        ((differentiableAt_const 2).div (differentiableAt_id.mul (differentiableAt_id.add_const 2))
          (mul_ne_zero hw hw2))
    refine hh₀.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    exact Function.update_of_ne (Set.mem_ofPred.mp hu) ..
  have hw2_ne : ∀ w : ℂ, (-1 : ℝ) ≤ w.re → w + 2 ≠ 0 := fun w hw h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this; linarith
  have hh_cont : ContinuousOn h (Set.Icc (-1) 2 ×ℂ Set.univ) := fun w hw ↦
    if hw0 : w = 0 then hw0 ▸ hh_cont_zero.continuousWithinAt
    else (hh_diff_ne w hw0
      (hw2_ne w (Complex.mem_reProdIm.mp hw).1.1)).continuousAt.continuousWithinAt
  have hKm1_eq : ∀ t : ℝ,
      K (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = ((-2 * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) := fun t ↦ by
    have hden : (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I + 2) = -(1 + (t : ℂ) ^ 2) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    simp only [K, hden]; push_cast; rw [div_eq_mul_inv, inv_neg]; ring
  have hKm1_int : Integrable fun t : ℝ ↦ K (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    simp_rw [hKm1_eq]; exact (integrable_inv_one_add_sq.const_mul (-2)).ofReal
  have hh_int : ∀ c : ℝ, c ≠ 0 → Integrable (fun t : ℝ ↦ K ((c : ℂ) + (t : ℂ) * Complex.I)) →
      Integrable fun t : ℝ ↦ h ((c : ℂ) + (t : ℂ) * Complex.I) := fun c hc hK_int ↦ by
    rw [show (fun t : ℝ ↦ h ((c : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ ↦
        f₁ ((c : ℂ) + (t : ℂ) * Complex.I) - K ((c : ℂ) + (t : ℂ) * Complex.I) from funext fun t ↦
      Function.update_of_ne (ofReal_add_ofReal_mul_I_ne_zero hc t) _ _]
    exact (integrable_gaussianMellinKernel hY_pos hc).sub hK_int
  have hhor : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ ↦ ∫ x in (-1 : ℝ)..2, h ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := fun s hs ↦ by
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdom_f : Tendsto (fun R : ℝ ↦ 3 * (Real.exp 4 * Y ^ 2) * Real.exp (-R ^ 2))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ)
          (by norm_num : 2 ≠ 0)))).const_mul (3 * (Real.exp 4 * Y ^ 2))
    have hdom_K : Tendsto (fun R : ℝ ↦ 3 * (2 / R ^ 2)) atTop (𝓝 0) := by
      have h : Tendsto (fun R : ℝ ↦ (3 * 2 : ℝ) * (R ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))).const_mul (3 * 2 : ℝ)
      exact h.congr fun R ↦ by ring
    refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using hdom_f.add hdom_K)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hbd : ∀ x ∈ Set.uIoc (-1 : ℝ) 2,
        ‖h ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)‖ ≤
          Real.exp 4 * Y ^ 2 * Real.exp (-R ^ 2) + 2 / R ^ 2 := fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      set z : ℂ := (x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I
      have hR_le : R ≤ |s * R| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)]
      have hR1 : R ≤ ‖z‖ := hR_le.trans (by simpa [z] using Complex.abs_im_le_norm z)
      have hR2 : R ≤ ‖z + 2‖ := hR_le.trans (by simpa [z] using Complex.abs_im_le_norm (z + 2))
      have hz0 : z ≠ 0 := ofReal_add_ofReal_mul_I_im_ne_zero x
        (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (by linarith))
      rw [show h z = f₁ z - K z from Function.update_of_ne hz0 _ _]
      have hf_bd : ‖f₁ z‖ ≤ Real.exp 4 * Y ^ 2 * Real.exp (-R ^ 2) := by
        rw [show f₁ z = (Complex.exp (z ^ 2) / z) * (Y : ℂ) ^ z from rfl, norm_mul, norm_div,
          Complex.norm_exp, show (z ^ 2).re = x ^ 2 - (s * R) ^ 2 by
            rw [sq, Complex.mul_re]; simp [z]; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, show z.re = x by simp [z], ← Real.rpow_two Y]
        have hexp_bd : Real.exp (x ^ 2 - (s * R) ^ 2) ≤ Real.exp 4 * Real.exp (-R ^ 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hs_sq])
        exact (mul_le_mul (div_le_self (Real.exp_pos _).le (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hY hx.2) (Real.rpow_nonneg hY_pos.le x)
          (Real.exp_pos _).le).trans ((mul_le_mul_of_nonneg_right hexp_bd (by positivity)).trans_eq
          (by ring))
      have hK_bd : ‖K z‖ ≤ 2 / R ^ 2 := by
        simp only [K, norm_div, Complex.norm_ofNat, norm_mul]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      exact (norm_sub_le _ _).trans (add_le_add hf_bd hK_bd)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
      (by rw [show |(2 : ℝ) - (-1)| = 3 by norm_num]; ring)
  have h2_int : Integrable fun t : ℝ ↦ K (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_ofNat] using twoDivKernel_two_integrable
  have hshift := integral_vertical_eq_of_continuousOn_diff_off_countable
    (by norm_num : (-1 : ℝ) ≤ 2) (Set.countable_singleton 0) hh_cont
    (fun z hz ↦ hh_diff_ne z hz.2 (hw2_ne z (Complex.mem_reProdIm.mp hz.1).1.1.le))
    (hh_int (-1) (by norm_num) hKm1_int) (hh_int 2 (by norm_num) h2_int)
    (by simpa only [one_mul] using hhor 1 (Or.inl rfl))
    (by simpa only [neg_one_mul] using hhor (-1) (Or.inr rfl))
  have h_vert : ∀ c : ℝ, c ≠ 0 → (fun t : ℝ ↦ h ((c : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ ↦
      f₁ ((c : ℂ) + (t : ℂ) * Complex.I) - K ((c : ℂ) + (t : ℂ) * Complex.I) := fun c hc ↦
    funext fun t ↦ Function.update_of_ne (ofReal_add_ofReal_mul_I_ne_zero hc t) _ _
  have h2_eq : ∫ t : ℝ, h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, f₁ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [h_vert 2 (by norm_num), MeasureTheory.integral_sub
      (integrable_gaussianMellinKernel hY_pos (c := 2) (by norm_num)) h2_int,
      show ∫ t : ℝ, K (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 by
        simpa only [K, Complex.ofReal_ofNat] using integral_two_div_mul_add_two_eq_zero, sub_zero]
  have hm1_eq : ∫ t : ℝ, h (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, f₁ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (2 * Real.pi : ℂ) := by
    have hKm1_val : ∫ t : ℝ, K (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -(2 * Real.pi : ℂ) := by
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hKm1_eq),
        integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
      push_cast; ring
    rw [h_vert (-1) (by norm_num), MeasureTheory.integral_sub
      (integrable_gaussianMellinKernel hY_pos (c := -1) (by norm_num))
      hKm1_int, hKm1_val, sub_neg_eq_add]
  have hid : (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, f₁ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1 =
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, f₁ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← h2_eq, hshift, hm1_eq, mul_add, inv_mul_cancel₀ (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))]; ring
  rw [show (∫ t : ℝ, (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
      ((2 : ℂ) + (t : ℂ) * Complex.I)) * (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, f₁ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) from
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp only [f₁, Complex.ofReal_ofNat]), hid]
  refine norm_inv_two_pi_mul_integral_exp_neg_sq_shift_le (c := 0) (by positivity)
    (integrable_gaussianMellinKernel hY_pos (c := -1) (by norm_num)) fun t ↦ by
      simpa only [f₁, neg_one_sq, Real.rpow_neg_one, abs_neg, abs_one, div_one, add_zero] using
        norm_gaussianMellinKernel_le hY_pos (c := -1) (by norm_num) t

/-! ### Section 2: Gaussian smoothing weight and truncated Möbius mollifier -/

/-- The Gaussian-damped Mellin smoothing weight
`W(u) = (2π)⁻¹ ∫_{-∞}^∞ (exp((2 + it)^2) / (2 + it)) u^{-(2 + it)} dt` for `u > 0`. -/
noncomputable def inghamSmoothingWeight (u : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ, (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
      ((2 : ℂ) + (t : ℂ) * Complex.I)) * (u : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))

/-- Definitional expansion of `DirichletCharacter.inghamSmoothingWeight`. -/
theorem inghamSmoothingWeight_def (u : ℝ) :
    inghamSmoothingWeight u = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((2 : ℂ) + (t : ℂ) * Complex.I)) * (u : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) :=
  (rfl)

/-- Rewrites `W(u)` for `u > 0` by substituting `u^{-w} = (u⁻¹)^w`. -/
theorem inghamSmoothingWeight_eq_integral_inv {u : ℝ} (hu : 0 < u) :
    inghamSmoothingWeight u = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((2 : ℂ) + (t : ℂ) * Complex.I)) * ((u⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  rw [inghamSmoothingWeight_def]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; rw [ofReal_cpow_neg_eq_inv hu ((2 : ℂ) + (t : ℂ) * Complex.I)])

private lemma norm_inghamSmoothingWeight_shift_le {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    ‖inghamSmoothingWeight u‖ ≤ Real.exp (c ^ 2) * (u⁻¹) ^ c / c := by
  have hui : 0 < u⁻¹ := inv_pos.mpr hu
  have hshift :
      (∫ t : ℝ, (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
        ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          ((u⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) *
          ((u⁻¹ : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
    rcases le_total c 2 with hc2 | h2c
    · simpa only [Complex.ofReal_ofNat] using integral_gaussianYKernel_eq hui hc hc2
    · simpa only [Complex.ofReal_ofNat] using
        (integral_gaussianYKernel_eq hui (by norm_num : (0 : ℝ) < 2) h2c).symm
  rw [inghamSmoothingWeight_eq_integral_inv hu, hshift]
  refine norm_inv_two_pi_mul_integral_exp_neg_sq_shift_le (c := 0) (by positivity)
    (integrable_gaussianMellinKernel hui hc.ne') fun t ↦ by
      simpa only [abs_of_pos hc, add_zero] using norm_gaussianMellinKernel_le hui hc.ne' t

/-- For `1 ≤ Y`, `‖W(Y⁻¹) - 1‖ ≤ exp(1) * Y⁻¹`. -/
theorem norm_inghamSmoothingWeight_inv_sub_one_le {Y : ℝ} (hY : 1 ≤ Y) :
    ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ Real.exp 1 * Y⁻¹ := by
  have hY_pos : 0 < Y := by linarith
  rw [inghamSmoothingWeight_eq_integral_inv (inv_pos.mpr hY_pos)]
  simpa only [inv_inv, Complex.ofReal_ofNat] using one_term_contour_identity hY

/-- Logarithmic bound for `W(n / Y)` obtained by shifting the contour to
`Re w = min 1 (log (2Y))⁻¹`. -/
theorem norm_inghamSmoothingWeight_div_le_log {Y : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hn : 1 ≤ n) :
    ‖inghamSmoothingWeight ((n : ℝ) / Y)‖ ≤ 2 * Real.exp 2 * Real.log (2 * Y) := by
  have hY_pos : 0 < Y := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 1 / 2 < Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    norm_num at h; linarith
  have hlog2Y_ge : 1 / 2 < Real.log (2 * Y) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlog2Y_pos : 0 < Real.log (2 * Y) := by linarith
  let δ : ℝ := min 1 (Real.log (2 * Y))⁻¹
  have hδ_pos : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hlog2Y_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_inv_le : δ⁻¹ ≤ 2 * Real.log (2 * Y) :=
    (inv_anti₀ (by positivity) (le_min ((inv_le_one₀ (by positivity)).mpr (by linarith))
      (inv_anti₀ hlog2Y_pos (by linarith)))).trans_eq (inv_inv _)
  have hYn_le : (((n : ℝ) / Y)⁻¹) ^ δ ≤ Real.exp 1 := by
    rw [inv_div]
    refine (Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le hn1) hδ_pos.le).trans ?_
    rw [Real.rpow_def_of_pos hY_pos]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      (Real.log_nonneg hY)).trans ((mul_le_mul_of_nonneg_right (Real.log_le_log hY_pos
        (by linarith)) (by positivity)).trans_eq (mul_inv_cancel₀ hlog2Y_pos.ne')))
  have hshift := norm_inghamSmoothingWeight_shift_le
    (div_pos (by exact_mod_cast hn : (0 : ℝ) < n) hY_pos) hδ_pos
  have hexp_δ : Real.exp (δ ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
  calc ‖inghamSmoothingWeight ((n : ℝ) / Y)‖
      ≤ Real.exp (δ ^ 2) * (((n : ℝ) / Y)⁻¹) ^ δ * δ⁻¹ := by
        simpa only [div_eq_mul_inv] using hshift
    _ ≤ Real.exp 1 * Real.exp 1 * (2 * Real.log (2 * Y)) := by gcongr
    _ = 2 * Real.exp 2 * Real.log (2 * Y) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring

/-- Right-contour tail bound for `W(n / Y)` obtained by shifting to `Re w = A ≥ 2`. -/
theorem norm_inghamSmoothingWeight_div_le_rpow {Y : ℝ} (hY : 0 < Y) {n : ℕ} (hn : 1 ≤ n)
    {A : ℝ} (hA : 2 ≤ A) :
    ‖inghamSmoothingWeight ((n : ℝ) / Y)‖ ≤ Real.exp (A ^ 2) * (Y / (n : ℝ)) ^ A := by
  have h1 := norm_inghamSmoothingWeight_shift_le
    (div_pos (by exact_mod_cast hn : (0 : ℝ) < n) hY) (by linarith : 0 < A)
  rw [inv_div] at h1; exact h1.trans (div_le_self (by positivity) (by linarith))

/-- Truncated Möbius mollifier `M_X(χ, s) = ∑_{1 ≤ m ≤ X} μ(m) χ(m) m^{-s}`. -/
noncomputable def truncatedMoebiusMollifier {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ)
    (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-s)

/-- Definitional expansion of `DirichletCharacter.truncatedMoebiusMollifier`. -/
theorem truncatedMoebiusMollifier_def {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) :
    truncatedMoebiusMollifier χ X s =
      ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-s) :=
  (rfl)

private lemma differentiable_truncatedMoebiusMollifier {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) : Differentiable ℂ (truncatedMoebiusMollifier χ X) := fun _ ↦ by
  rw [show truncatedMoebiusMollifier χ X = fun z ↦ ∑ m ∈ Finset.Icc 1 X,
      (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-z) from
    funext (truncatedMoebiusMollifier_def χ X)]
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
  exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).const_mul _

/-- Trivial bound `‖M_X(χ, s)‖ ≤ X` in the closed right half-plane `0 ≤ Re s`. -/
theorem norm_truncatedMoebiusMollifier_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖truncatedMoebiusMollifier χ X s‖ ≤ (X : ℝ) := by
  rw [truncatedMoebiusMollifier_def]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun m hm ↦ ?_).trans_eq (by simp))
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmu : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
  have hmp : ‖(m : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hm1),
      neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by linarith)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hmu (χ.norm_le_one m) (norm_nonneg _) (by positivity))
    hmp (norm_nonneg _) (by positivity) |>.trans_eq (by ring)

private lemma natCast_mul_dirichletCharacter_apply {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b : ℕ) : χ (a * b : ℕ) = χ a * χ b := by
  push_cast; exact map_mul χ (a : ZMod q) (b : ZMod q)

open scoped LSeries.notation in
/-- Convolution coefficients for `χ.LFunction s * M_X(χ, s) - 1`:
for `1 < s.re` and `1 ≤ X`, `χ.LFunction s * M_X(χ, s) - 1` equals the convergent Dirichlet series
`∑'_{n > X} (∑_{d ∣ n, d ≤ X} μ(d)) χ(n) n^{-s}`. -/
theorem LFunction_mul_truncatedMoebiusMollifier_sub_one_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℕ} (hX : 1 ≤ X) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s * truncatedMoebiusMollifier χ X s - 1 =
      ∑' n : ℕ, if X < n then
        (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) *
          χ n * (n : ℂ) ^ (-s) else 0 := by
  let f : ℕ → ℂ := fun n ↦ χ n
  let g : ℕ → ℂ := fun m ↦
    if 1 ≤ m ∧ m ≤ X then (ArithmeticFunction.moebius m : ℂ) * χ m else 0
  have hf_sum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun _ _ ↦ χ.norm_le_one _) hs
  have hzero_g : ∀ m ∉ Finset.Icc 1 X, LSeries.term g s m = 0 := fun m hm ↦ by
    have hnot : ¬ (1 ≤ m ∧ m ≤ X) := by simpa only [Finset.mem_Icc] using hm
    simp only [LSeries.term, g, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_div, ite_self]
  have hg_sum : LSeriesSummable g s := summable_of_ne_finset_zero hzero_g
  have hL_g : LSeries g s = truncatedMoebiusMollifier χ X s := by
    rw [LSeries, truncatedMoebiusMollifier_def, tsum_eq_sum hzero_g]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [LSeries.term_of_ne_zero (by linarith [(Finset.mem_Icc.mp hm).1] : m ≠ 0)]
    simp only [g, Finset.mem_Icc.mp hm, and_self, ↓reduceIte, div_eq_mul_inv, ← Complex.cpow_neg]
  have hconv : LSeries (f ⍟ g) s = χ.LFunction s * truncatedMoebiusMollifier χ X s := by
    rw [LSeries_convolution' hf_sum hg_sum, ← LFunction_eq_LSeries χ hs, hL_g]
  have hconv_sum : LSeriesSummable (f ⍟ g) s :=
    (LSeriesHasSum.convolution hf_sum.LSeriesHasSum hg_sum.LSeriesHasSum).summable
  have hterm_eq : ∀ n : ℕ, LSeries.term (f ⍟ g) s n =
      (if n = 1 then (1 : ℂ) else 0) + (if X < n then
        (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) *
          χ n * (n : ℂ) ^ (-s) else 0) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn0, LSeries.convolution_def, div_eq_mul_inv, ← Complex.cpow_neg]
      have hsum_div : (∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2) =
          (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) * χ n := by
        rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦ f x * g y)]
        have h1 : (∑ d ∈ n.divisors, f (n / d) * g d) = ∑ d ∈ n.divisors,
            (if d ≤ X then (ArithmeticFunction.moebius d : ℂ) * χ n else 0) :=
          Finset.sum_congr rfl fun d hd ↦ by
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
            simp only [f, g, hd1, true_and]
            split_ifs with hdX
            · have hmul : χ (n / d) * χ d = χ n := by
                rw [← natCast_mul_dirichletCharacter_apply,
                  Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
              calc χ (n / d) * ((ArithmeticFunction.moebius d : ℂ) * χ d)
                  = (ArithmeticFunction.moebius d : ℂ) * (χ (n / d) * χ d) := by ring
                _ = (ArithmeticFunction.moebius d : ℂ) * χ n := by rw [hmul]
            · rw [mul_zero]
        rw [h1, ← Finset.sum_filter, Finset.sum_mul]
      dsimp only; rw [hsum_div]
      rcases eq_or_ne n 1 with rfl | hn1
      · have hfilt : (1 : ℕ).divisors.filter (· ≤ X) = {1} := by
          ext d; simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hX⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hX), add_zero, hfilt,
          Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]; simp [map_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1, zero_add]
        rcases lt_or_ge X n with hlt | hle
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)]
          have hfilt : n.divisors.filter (· ≤ X) = n.divisors := by
            ext d; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            exact fun hd ↦ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
              (Nat.dvd_of_mem_divisors hd)).trans hle
          have hmu0 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
            have h := congrArg (fun φ : ArithmeticFunction ℤ ↦ φ n)
              ArithmeticFunction.moebius_mul_coe_zeta
            rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h hn1] at h
          have hmuC : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = 0 := by
            exact_mod_cast hmu0
          rw [hfilt, hmuC, zero_mul, zero_mul]
  let u : ℕ → ℂ := fun n ↦ if X < n then
    (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) *
      χ n * (n : ℂ) ^ (-s) else 0
  have h1_sum : Summable (fun n : ℕ ↦ if n = 1 then (1 : ℂ) else 0) :=
    (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
  have hu_sum : Summable u :=
    (hconv_sum.sub h1_sum).congr fun n ↦ (eq_sub_of_add_eq' (hterm_eq n).symm).symm
  have htsum_eq : ∑' n : ℕ, LSeries.term (f ⍟ g) s n = 1 + ∑' n : ℕ, u n := by
    rw [show LSeries.term (f ⍟ g) s = fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) + u n from
      funext hterm_eq, h1_sum.tsum_add hu_sum, tsum_ite_eq]
  rw [← hconv, LSeries, htsum_eq, add_sub_cancel_left]

/-- Uniform polynomial vertical-strip bound covering both nonprincipal characters `χ ≠ 1` and
`DirichletCharacter.LFunctionTrivChar₁` on any closed strip `[a, b]` with `1 / 2 ≤ a`. -/
theorem exists_norm_LFunction_strip_bound_all (a b : ℝ) (ha : 1 / 2 ≤ a) :
    ∃ C A B : ℝ, 0 < C ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (s : ℂ),
        a ≤ s.re → s.re ≤ b →
        (χ ≠ 1 → ‖χ.LFunction s‖ ≤ C * (l : ℝ) ^ A * (|s.im| + 4) ^ B) ∧
        ‖LFunctionTrivChar₁ l s‖ ≤ C * (l : ℝ) ^ A * (|s.im| + 4) ^ B := by
  obtain ⟨C₁, A₁, B₁, hC₁, hA₁, hB₁, hprim⟩ := exists_norm_LFunction_le_on_strip a b
  obtain ⟨A_cl, _, hcl⟩ := exists_norm_LFunction_changeLevel_le_rpow
    (δ := 1 / 2) (ε := 1) (by norm_num) zero_lt_one
  obtain ⟨A_pr, _, hpr⟩ := exists_norm_prod_one_sub_mul_prime_cpow_le_rpow
    (δ := 1 / 2) (ε := 1) (by norm_num) zero_lt_one
  obtain ⟨C_z, A_z, _, hA_z, hz₁⟩ := RiemannZeta.exists_norm_riemannZeta₁_le_on_strip a b
  let C : ℝ := max (A_cl * C₁) (A_pr * C_z) + 1
  let A : ℝ := max (A₁ + 1) 2
  let B : ℝ := max B₁ (max A_z 1)
  refine ⟨C, A, B, by positivity, le_trans (by norm_num) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _), fun {l} _ χ s hsa hsb ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hs_half : (1 / 2 : ℝ) ≤ s.re := ha.trans hsa
  have hbase_im : (1 : ℝ) ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
  constructor
  · intro hne
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim_ne : χ.primitiveCharacter ≠ 1 := fun h1 ↦
      hne (by rw [← χ.changeLevel_primitiveCharacter, h1, map_one])
    have hcond_le : (χ.conductor : ℝ) ≤ (l : ℝ) :=
      by exact_mod_cast Nat.le_of_dvd (NeZero.pos l) χ.conductor_dvd_level
    have hcl_bd := (hcl χ.conductor l χ.primitiveCharacter χ.conductor_dvd_level s hs_half
      (Or.inl hprim_ne)).1
    rw [χ.changeLevel_primitiveCharacter, Real.rpow_one] at hcl_bd
    have hprim_bd := hprim χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprim_ne s hsa hsb
    have hC_le : A_cl * C₁ ≤ C := (le_max_left _ _).trans (by dsimp only [C]; linarith)
    calc ‖χ.LFunction s‖
        ≤ A_cl * (l : ℝ) * ‖χ.primitiveCharacter.LFunction s‖ := hcl_bd
      _ ≤ A_cl * (l : ℝ) * (C₁ * (χ.conductor : ℝ) ^ A₁ * (|s.im| + 4) ^ B₁) := by gcongr
      _ ≤ A_cl * (l : ℝ) * (C₁ * (l : ℝ) ^ A₁ * (|s.im| + 4) ^ B₁) := by
          have := Real.rpow_le_rpow (by positivity) hcond_le (by linarith : 0 ≤ A₁); gcongr
      _ = (A_cl * C₁) * (l : ℝ) ^ (A₁ + 1) * (|s.im| + 4) ^ B₁ := by
          rw [Real.rpow_add_one (by linarith)]; ring
      _ ≤ C * (l : ℝ) ^ A * (|s.im| + 4) ^ B := by
          have := Real.rpow_le_rpow_of_exponent_le hl1 (le_max_left (A₁ + 1) 2)
          have := Real.rpow_le_rpow_of_exponent_le hbase_im (le_max_left B₁ (max A_z 1))
          gcongr
  · have htriv_eq : LFunctionTrivChar₁ l s =
        (∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta₁ s := by
      have hcont2 : Continuous fun z : ℂ ↦
          (∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta₁ z :=
        (continuous_finsetProd _ fun p hp ↦ by
          have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩; fun_prop).mul
          differentiable_riemannZeta₁.continuous
      refine congrFun ((differentiable_LFunctionTrivChar₁ l).continuous.ext_on
        (dense_compl_singleton 1) hcont2 fun z hz ↦ ?_) s
      have hz1 : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz
      rw [LFunctionTrivChar₁, Function.update_of_ne hz1, LFunctionTrivChar_eq_mul_riemannZeta hz1,
        riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have hprod_bd : ‖∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ A_pr * (l : ℝ) := by
      simpa only [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, Real.rpow_one] using
        (hpr 1 l (NeZero.ne l) (1 : DirichletCharacter ℂ 1) s hs_half).1
    have hzeta_bd : ‖riemannZeta₁ s‖ ≤ C_z * (2 + |s.im|) ^ A_z := hz₁ s hsa hsb
    have hC_le : A_pr * C_z ≤ C := (le_max_right _ _).trans (by dsimp only [C]; linarith)
    rw [htriv_eq, norm_mul]
    calc ‖∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta₁ s‖
        ≤ (A_pr * (l : ℝ)) * (C_z * (2 + |s.im|) ^ A_z) := by gcongr
      _ = (A_pr * C_z) * (l : ℝ) * (2 + |s.im|) ^ A_z := by ring
      _ ≤ C * (l : ℝ) ^ A * (|s.im| + 4) ^ B := by
          have him_pow : (2 + |s.im|) ^ A_z ≤ (|s.im| + 4) ^ B :=
            (Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) hA_z).trans
              (Real.rpow_le_rpow_of_exponent_le hbase_im
                ((le_max_left _ _).trans (le_max_right _ _)))
          have hl_pow : (l : ℝ) ≤ (l : ℝ) ^ A :=
            (Real.rpow_one (l : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hl1
              (le_trans (by norm_num) (le_max_right _ _)))
          gcongr

/-! ### Section 3: Leftward vertical contour shift with pole counterterm -/

private lemma integrable_one_add_abs_rpow_mul_exp_neg_sq (B : ℝ) :
    Integrable fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-y ^ 2) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * Real.exp (-y ^ 2) ≤
      (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k :=
      (Real.rpow_natCast _ k ▸ Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y])
        (Nat.le_ceil B))
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + (-y ^ 2) ≤ 2 + -(1 / 2) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y; nlinarith [sq_nonneg (|y| - 1)]
    calc (1 + |y|) ^ B * Real.exp (-y ^ 2)
        ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-y ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |y| + (-y ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * y ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
  have hcont : Continuous fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-y ^ 2) :=
    ((continuous_const.add continuous_abs).rpow_const fun y ↦ Or.inl (by
      simp only [Pi.add_apply]; linarith [abs_nonneg y])).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((k.factorial : ℝ) * Real.exp 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hdom y)

private lemma norm_LFunctionTrivChar₁_one_le (l : ℕ) [NeZero l] :
    ‖LFunctionTrivChar₁ l 1‖ ≤ 1 := by
  rw [LFunctionTrivChar₁, Function.update_self, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [show (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr (by linarith)))]
  linarith [inv_pos.mpr (by linarith : (0 : ℝ) < p)]

private lemma norm_ingham_integrand_le {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (X : ℕ) {Y : ℝ} (hY : 1 ≤ Y) {C₀ A₀ B₀ : ℝ} (hC₀ : 0 ≤ C₀) (hB₀ : 0 ≤ B₀)
    (hstrip : ∀ (χ : DirichletCharacter ℂ l) (s : ℂ), 1 / 2 ≤ s.re → s.re ≤ 3 →
      (χ ≠ 1 → ‖χ.LFunction s‖ ≤ C₀ * (l : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀) ∧
      ‖LFunctionTrivChar₁ l s‖ ≤ C₀ * (l : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀)
    {ρ z : ℂ} {c_bd d : ℝ} (hre : 1 / 2 ≤ (ρ + z).re ∧ (ρ + z).re ≤ 3)
    (hz_re2 : z.re ^ 2 ≤ 4) (hz_re_le : z.re ≤ 2) (hc_pos : 0 < c_bd) (hc_bd : c_bd ≤ ‖z‖)
    (hd_pos : 0 < d) (hd_bd : χ = 1 → d ≤ ‖ρ + z - 1‖) :
    ‖χ.LFunction (ρ + z) * truncatedMoebiusMollifier χ X (ρ + z) *
        (Complex.exp (z ^ 2) / z) * (Y : ℂ) ^ z‖ ≤
      (C₀ * (l : ℝ) ^ A₀ * (|ρ.im| + 4) ^ B₀ * max d⁻¹ 1 * (X : ℝ) *
        Real.exp 4 * Y ^ 2 / c_bd) * (1 + |z.im|) ^ B₀ * Real.exp (-(z.im ^ 2)) := by
  classical
  have hY_pos : 0 < Y := by linarith
  have him_le : |(ρ + z).im| + 4 ≤ (|ρ.im| + 4) * (1 + |z.im|) := by
    rw [Complex.add_im]; nlinarith [abs_add_le ρ.im z.im, abs_nonneg ρ.im, abs_nonneg z.im]
  have him_pow : (|(ρ + z).im| + 4) ^ B₀ ≤ (|ρ.im| + 4) ^ B₀ * (1 + |z.im|) ^ B₀ :=
    (Real.rpow_le_rpow (by positivity) him_le hB₀).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  have hL_raw : ‖χ.LFunction (ρ + z)‖ ≤
      C₀ * (l : ℝ) ^ A₀ * (|(ρ + z).im| + 4) ^ B₀ * max d⁻¹ 1 := by
    by_cases h1 : χ = 1
    · have hd_le := hd_bd h1
      have hne1 : ρ + z ≠ 1 := fun heq ↦ by rw [heq, sub_self, norm_zero] at hd_le; linarith
      have hL1 : χ.LFunction (ρ + z) = LFunctionTrivChar₁ l (ρ + z) / ((ρ + z) - 1) := by
        rw [h1, show (1 : DirichletCharacter ℂ l).LFunction = LFunctionTrivChar l from rfl,
          LFunctionTrivChar₁, Function.update_of_ne hne1]; field_simp [sub_ne_zero.mpr hne1]
      rw [hL1, norm_div, div_eq_mul_inv]
      exact mul_le_mul ((hstrip χ (ρ + z) hre.1 hre.2).2)
        ((inv_anti₀ hd_pos hd_le).trans (le_max_left _ _)) (inv_nonneg.mpr (norm_nonneg _))
        (by positivity)
    · exact (le_mul_of_one_le_right (by positivity) (le_max_right _ _)).trans'
        ((hstrip χ (ρ + z) hre.1 hre.2).1 h1)
  have hL_bd : ‖χ.LFunction (ρ + z)‖ ≤
      (C₀ * (l : ℝ) ^ A₀ * (|ρ.im| + 4) ^ B₀ * max d⁻¹ 1) * (1 + |z.im|) ^ B₀ :=
    (hL_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left him_pow (by positivity))
      (by positivity))).trans_eq (by ring)
  have hM_bd := norm_truncatedMoebiusMollifier_le χ X (s := ρ + z) (by linarith [hre.1])
  have hK_bd : ‖(Complex.exp (z ^ 2) / z) * (Y : ℂ) ^ z‖ ≤
      (Real.exp 4 * Y ^ 2 / c_bd) * Real.exp (-(z.im ^ 2)) := by
    have hz2_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    have hexp : Real.exp (z.re ^ 2 - z.im ^ 2) ≤ Real.exp 4 * Real.exp (-(z.im ^ 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [norm_mul, norm_div, Complex.norm_exp, hz2_re, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos,
      ← Real.rpow_two Y]
    refine ((mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le hc_pos hc_bd)
      (Real.rpow_le_rpow_of_exponent_le hY hz_re_le) (Real.rpow_nonneg hY_pos.le _)
      (by positivity)).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp
        hc_pos.le) (by positivity))).trans_eq (by ring)
  rw [mul_assoc (χ.LFunction (ρ + z) * truncatedMoebiusMollifier χ X (ρ + z)),
    norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul hL_bd hM_bd (norm_nonneg _) (by positivity)) hK_bd
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma ingham_g0_diff_at {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (X : ℕ)
    {Y : ℝ} (hY : 1 ≤ Y) (ρ w : ℂ) (hw0 : w ≠ 0) (hpol : χ = 1 → ρ + w ≠ 1) :
    DifferentiableAt ℂ (fun u ↦ χ.LFunction (ρ + u) * truncatedMoebiusMollifier χ X (ρ + u) *
      (Complex.exp (u ^ 2) / u) * (Y : ℂ) ^ u) w := by
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : 0 < Y).ne'
  have hL_d := (differentiableAt_LFunction χ (ρ + w) (by
    classical exact if h1 : χ = 1 then Or.inl (hpol h1) else Or.inr h1)).comp w
    (differentiableAt_id.const_add ρ)
  have hM_d := (differentiable_truncatedMoebiusMollifier χ X (ρ + w)).comp w
    (differentiableAt_id.const_add ρ)
  exact ((hL_d.mul hM_d).mul ((Complex.differentiableAt_exp.comp w
    (differentiableAt_id.pow 2)).div differentiableAt_id hw0)).mul
    (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hY_ne))

private lemma ingham_N0_diffAt_zero {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (X : ℕ)
    {Y : ℝ} (hY : 1 ≤ Y) (ρ : ℂ) (hpol : χ = 1 → ρ ≠ 1) :
    DifferentiableAt ℂ (fun u ↦ χ.LFunction (ρ + u) * truncatedMoebiusMollifier χ X (ρ + u) *
      Complex.exp (u ^ 2) * (Y : ℂ) ^ u) 0 := by
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : 0 < Y).ne'
  have hL_d := (differentiableAt_LFunction χ (ρ + 0) (by classical
    exact if h1 : χ = 1 then Or.inl (by simpa only [add_zero] using hpol h1)
      else Or.inr h1)).comp 0 (differentiableAt_id.const_add ρ)
  have hM_d := (differentiable_truncatedMoebiusMollifier χ X (ρ + 0)).comp 0
    (differentiableAt_id.const_add ρ)
  exact ((hL_d.mul hM_d).mul (Complex.differentiableAt_exp.comp 0
    (differentiableAt_id.pow 2))).mul (DifferentiableAt.const_cpow differentiableAt_id
    (Or.inl hY_ne))

private lemma integrable_LFunction_vertical_ingham {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) (X : ℕ) {Y c : ℝ} (hY : 1 ≤ Y) (hc : c ≠ 0)
    (hc_lo : -1 / 2 ≤ c) (hc_hi : c ≤ 2) {ρ : ℂ}
    (hca : 1 / 2 ≤ ρ.re + c) (hca_hi : ρ.re + c ≤ 3) (hpol : χ = 1 → c + ρ.re - 1 ≠ 0) :
    Integrable fun t : ℝ ↦
      χ.LFunction (ρ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
        truncatedMoebiusMollifier χ X (ρ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  obtain ⟨C₀, A₀, B₀, hC₀, _, _, hstrip⟩ :=
    exists_norm_LFunction_strip_bound_all (1 / 2) 3 (by norm_num)
  let w : ℝ → ℂ := fun t ↦ (c : ℂ) + (t : ℂ) * Complex.I
  have hne1 : ∀ t : ℝ, χ = 1 → ρ + w t ≠ 1 := fun t h1 heq ↦ by
    have := congrArg Complex.re heq
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.one_re] at this; exact hpol h1 (by linarith)
  have hcont : Continuous fun t : ℝ ↦
      χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) *
        (Complex.exp (w t ^ 2) / w t) * (Y : ℂ) ^ w t :=
    continuous_iff_continuousAt.mpr fun t ↦
      (ingham_g0_diff_at χ X hY ρ (w t) (ofReal_add_ofReal_mul_I_ne_zero hc t)
        (hne1 t)).continuousAt.comp (continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const)).continuousAt
  let d : ℝ := if χ = 1 then |c + ρ.re - 1| else 1
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h1; exacts [abs_pos.mpr (hpol h1), one_pos]
  let C_tot : ℝ := C₀ * (l : ℝ) ^ A₀ * (|ρ.im| + 4) ^ B₀ * max d⁻¹ 1 * (X : ℝ) *
    Real.exp 4 * Y ^ 2 / |c|
  refine ((integrable_one_add_abs_rpow_mul_exp_neg_sq B₀).const_mul C_tot).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hzw_re : (w t).re = c := by simp [w]
  have hbd := norm_ingham_integrand_le χ X hY hC₀.le (by positivity) (fun χ' s ↦ hstrip χ' s)
    (ρ := ρ) (z := w t) (c_bd := |c|) (d := d)
    ⟨by simp only [Complex.add_re, hzw_re]; exact hca,
     by simp only [Complex.add_re, hzw_re]; exact hca_hi⟩
    (by rw [hzw_re]; nlinarith) (by rw [hzw_re]; exact hc_hi) (abs_pos.mpr hc)
    (by simpa only [hzw_re, Real.norm_eq_abs] using Complex.abs_re_le_norm (w t)) hd_pos fun h1 ↦ by
      have hre_d : c + ρ.re - 1 = (ρ + w t - 1).re := by
        simp only [Complex.sub_re, Complex.add_re, hzw_re, Complex.one_re]; ring
      dsimp only [d]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, hre_d]
      exact Complex.abs_re_le_norm (ρ + w t - 1)
  rw [show (w t).im = t by simp [w]] at hbd; exact hbd.trans_eq (by dsimp only [C_tot]; ring)

private lemma ingham_g0_hor_bound {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (X : ℕ)
    {Y : ℝ} (hY : 1 ≤ Y) {C₀ A₀ B₀ : ℝ} (hC₀ : 0 ≤ C₀) (hB₀ : 0 ≤ B₀)
    (hstrip : ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (s : ℂ),
      1 / 2 ≤ s.re → s.re ≤ 3 →
      (χ ≠ 1 → ‖χ.LFunction s‖ ≤ C₀ * (l : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀) ∧
      ‖LFunctionTrivChar₁ l s‖ ≤ C₀ * (l : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀)
    {ρ : ℂ} (hρ_lo : 1 / 2 < ρ.re) (hρ_hi : ρ.re < 1) {s R x : ℝ} (hs : s = 1 ∨ s = -1)
    (hR : 1 ≤ R) (hx : x ∈ Set.Icc (1 / 2 - ρ.re) 2)
    (hd1 : χ = 1 → 1 ≤ ‖ρ + ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I) - 1‖) :
    ‖χ.LFunction (ρ + ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)) *
        truncatedMoebiusMollifier χ X (ρ + ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I) ^ 2) /
          ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)‖ ≤
      (C₀ * (l : ℝ) ^ A₀ * (|ρ.im| + 4) ^ B₀ * (X : ℝ) * Real.exp 4 * Y ^ 2) *
        (1 + R) ^ B₀ * Real.exp (-R ^ 2) := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  set z : ℂ := (x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I
  have hR_le : R ≤ |s * R| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)]
  have hbd := norm_ingham_integrand_le χ X hY hC₀ hB₀ (fun χ' s' ↦ hstrip χ' s')
    (ρ := ρ) (z := z) (c_bd := 1) (d := 1)
    ⟨by simp only [Complex.add_re, show z.re = x by simp [z]]; linarith [hx.1],
     by simp only [Complex.add_re, show z.re = x by simp [z]]; linarith [hx.2]⟩
    (by simp only [show z.re = x by simp [z]]; nlinarith [hx.1, hx.2])
    (by simp only [show z.re = x by simp [z]]; exact hx.2) one_pos
    (hR.trans (hR_le.trans (by simpa [z] using Complex.abs_im_le_norm z))) one_pos hd1
  rw [show |z.im| = R by
      rw [show z.im = s * R by simp [z], abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)],
    show z.im ^ 2 = R ^ 2 by rw [show z.im = s * R by simp [z], mul_pow, hs_sq, one_mul],
    inv_one, max_self, mul_one, div_one] at hbd
  exact hbd

/-- Leftward vertical contour shift for the Gaussian zero-detection integral from `Re w = 2` to
`Re w = 1 / 2 - Re ρ` when `χ ≠ 1`. -/
theorem norm_ingham_contour_left_integral_le_of_ne_one {l : ℕ} [NeZero l]
    {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1) (X : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    {ρ : ℂ} (hL : χ.LFunction ρ = 0) (hρ_lo : 1 / 2 < ρ.re) (hρ_hi : ρ.re < 1) :
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ,
          χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ,
          χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X
              (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let a : ℝ := 1 / 2 - ρ.re
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have ha2 : a ≤ 2 := by linarith
  let N₀ : ℂ → ℂ := fun w ↦ χ.LFunction (ρ + w) * truncatedMoebiusMollifier χ X (ρ + w) *
    Complex.exp (w ^ 2) * (Y : ℂ) ^ w
  let g₀ : ℂ → ℂ := fun w ↦ χ.LFunction (ρ + w) * truncatedMoebiusMollifier χ X (ρ + w) *
    (Complex.exp (w ^ 2) / w) * (Y : ℂ) ^ w
  let h : ℂ → ℂ := Function.update g₀ 0 (deriv N₀ 0)
  have hh_diff_ne : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ h w := fun w hw0 ↦
    (ingham_g0_diff_at χ X hY ρ w hw0 (fun h1 ↦ absurd h1 hχ)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
          exact Function.update_of_ne (Set.mem_ofPred.mp hu) ..)
  have hh_cont0 : ContinuousAt h 0 := by
    refine continuousAt_update_same.mpr
      ((ingham_N0_diffAt_zero χ X hY ρ (fun h1 ↦ absurd h1 hχ)).hasDerivAt.tendsto_slope.congr' ?_)
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun w hw ↦ ?_)
    rw [slope_def_field]; dsimp only [g₀]
    rw [add_zero, hL, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero]; field_simp [hw]
  have hh_cont : ContinuousOn h (Set.Icc a 2 ×ℂ Set.univ) := fun w _ ↦
    if hw0 : w = 0 then hw0 ▸ hh_cont0.continuousWithinAt
    else (hh_diff_ne w hw0).continuousAt.continuousWithinAt
  have hh_int_a : Integrable fun t : ℝ ↦ h ((a : ℂ) + (t : ℂ) * Complex.I) := by
    rw [show (fun t : ℝ ↦ h ((a : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ g₀ ((a : ℂ) + (t : ℂ) * Complex.I) from funext fun t ↦
      Function.update_of_ne (ofReal_add_ofReal_mul_I_ne_zero ha_neg.ne t) _ _]
    exact integrable_LFunction_vertical_ingham χ X hY (c := a) (ρ := ρ) ha_neg.ne
      (by dsimp only [a]; linarith) ha2 (by dsimp only [a]; linarith)
      (by dsimp only [a]; linarith) (fun h1 ↦ absurd h1 hχ)
  have hh_int_2 : Integrable fun t : ℝ ↦ h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [show (fun t : ℝ ↦ h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ g₀ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) from funext fun t ↦
      Function.update_of_ne (ofReal_add_ofReal_mul_I_ne_zero (by norm_num) t) _ _]
    exact integrable_LFunction_vertical_ingham χ X hY (c := 2) (ρ := ρ) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (fun h1 ↦ absurd h1 hχ)
  obtain ⟨C₀, A₀, B₀, hC₀, _, hB₀, hstrip⟩ :=
    exists_norm_LFunction_strip_bound_all (1 / 2) 3 (by norm_num)
  let C_h : ℝ := C₀ * (l : ℝ) ^ A₀ * (|ρ.im| + 4) ^ B₀ * (X : ℝ) * Real.exp 4 * Y ^ 2
  have hhor : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ ↦ ∫ x in a..2, h ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := fun s hs ↦
    tendsto_horizontal_of_exp_neg_sq (C := C_h) (B := B₀) (α := 1) (R₀ := 1) ha2
      (by dsimp only [C_h]; positivity) (by linarith) one_pos hs fun R hR x hx ↦ by
        have hz0 : (x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I ≠ 0 :=
          ofReal_add_ofReal_mul_I_im_ne_zero x
            (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (by linarith))
        rw [show h ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I) =
          g₀ ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I) from Function.update_of_ne hz0 _ _]
        simpa only [neg_one_mul] using ingham_g0_hor_bound χ X hY hC₀.le (by linarith) hstrip hρ_lo
          hρ_hi hs hR hx (fun h1 ↦ absurd h1 hχ)
  have hshift := integral_vertical_eq_of_continuousOn_diff_off_countable ha2
    (Set.countable_singleton 0) hh_cont
    (fun z hz ↦ hh_diff_ne z (fun h0 ↦ hz.2 (by simp [h0]))) hh_int_a hh_int_2
    (by simpa only [one_mul] using hhor 1 (Or.inl rfl))
    (by simpa only [neg_one_mul] using hhor (-1) (Or.inr rfl))
  have h2_eq : ∫ t : ℝ, h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, g₀ ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [h]; rw [Function.update_of_ne (ofReal_add_ofReal_mul_I_ne_zero (by norm_num) t)]
      simp only [Complex.ofReal_ofNat])
  have ha_eq : ∫ t : ℝ, h ((a : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [h]; exact Function.update_of_ne (ofReal_add_ofReal_mul_I_ne_zero ha_neg.ne t) _ _)
  rw [h2_eq.symm.trans (hshift.trans ha_eq)]

private lemma ingham_pole_counterterm_vert (R_res w₁ : ℂ) {c : ℝ}
    (hc_ge : 1 / 2 ≤ |c - w₁.re|) (hc2 : (c - w₁.re) ^ 2 ≤ 4) :
    let F : ℂ → ℂ := fun w ↦ R_res * (Complex.exp ((w - w₁) ^ 2) / (w - w₁))
    Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)) ∧
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * Real.exp 4 * ‖R_res‖ := by
  intro F
  have hbd : ∀ t : ℝ, ‖F ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * Real.exp 4 * ‖R_res‖ * Real.exp (-(t + (-w₁.im)) ^ 2) := fun t ↦ by
    set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hre_z : (z - w₁).re = c - w₁.re := by simp [z]
    have him_z : (z - w₁).im = t + (-w₁.im) := by simp [z]; ring
    have hden_ge : 1 / 2 ≤ ‖z - w₁‖ :=
      hc_ge.trans (by simpa only [hre_z, Real.norm_eq_abs] using Complex.abs_re_le_norm (z - w₁))
    rw [show F z = R_res * (Complex.exp ((z - w₁) ^ 2) / (z - w₁)) from rfl,
      norm_mul, norm_div, Complex.norm_exp,
      show ((z - w₁) ^ 2).re = (c - w₁.re) ^ 2 - (t + (-w₁.im)) ^ 2 by
        rw [sq, Complex.mul_re, hre_z, him_z]; ring,
      show Real.exp ((c - w₁.re) ^ 2 - (t + (-w₁.im)) ^ 2) =
        Real.exp ((c - w₁.re) ^ 2) * Real.exp (-(t + (-w₁.im)) ^ 2) by
        rw [← Real.exp_add]; ring_nf]
    have hexp : Real.exp ((c - w₁.re) ^ 2) ≤ Real.exp 4 := Real.exp_le_exp.mpr hc2
    have hdiv : Real.exp ((c - w₁.re) ^ 2) * Real.exp (-(t + (-w₁.im)) ^ 2) / ‖z - w₁‖ ≤
        2 * (Real.exp 4 * Real.exp (-(t + (-w₁.im)) ^ 2)) :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le)
        (by norm_num) hden_ge).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)).trans_eq (by ring)
  have hcont : Continuous fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.mul (Continuous.div (Complex.continuous_exp.comp
      (((by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I).sub
        continuous_const).pow 2))
      ((by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I).sub
        continuous_const) fun t h0 ↦ by
      have hc0 : c - w₁.re = 0 := by simpa using congrArg Complex.re h0
      rw [hc0, abs_zero] at hc_ge; linarith)
  have hint : Integrable fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I) := by
    refine Integrable.mono' ?_ hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    simpa only [neg_mul, one_mul] using
      ((integrable_exp_neg_mul_sq zero_lt_one).comp_add_right (-w₁.im)).const_mul
        (2 * Real.exp 4 * ‖R_res‖)
  exact ⟨hint, norm_inv_two_pi_mul_integral_exp_neg_sq_shift_le (c := -w₁.im) (by positivity)
    hint hbd⟩

/-- Leftward vertical contour shift for the Gaussian zero-detection integral from `Re w = 2` to
`Re w = 1 / 2 - Re ρ` when `χ = 1` and `1 ≤ |Im ρ|`, subtracting the simple pole counterterm at
`w = 1 - ρ` to leave an exponentially small error `O(X Y^{1/2} exp(-(Im ρ)^2))`. -/
theorem norm_ingham_contour_left_integral_le_one {l : ℕ} [NeZero l]
    (X : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    {ρ : ℂ} (hL : (1 : DirichletCharacter ℂ l).LFunction ρ = 0)
    (hρ_lo : 1 / 2 < ρ.re) (hρ_hi : ρ.re < 1) (hρ_im1 : 1 ≤ |ρ.im|) :
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ,
          (1 : DirichletCharacter ℂ l).LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier (1 : DirichletCharacter ℂ l) X
              (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ,
          (1 : DirichletCharacter ℂ l).LFunction
              (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier (1 : DirichletCharacter ℂ l) X
              (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
        4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) := by
  let χ₁ : DirichletCharacter ℂ l := 1
  have hY_pos : 0 < Y := by linarith
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
  let a : ℝ := 1 / 2 - ρ.re
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have ha2 : a ≤ 2 := by linarith
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hρ_hi; linarith
  let w₁ : ℂ := 1 - ρ
  have hw₁_ne0 : w₁ ≠ 0 := fun h ↦ hρ1 (sub_eq_zero.mp h).symm
  have hw₁_re : w₁.re = 1 - ρ.re := by simp [w₁]
  have hw₁_im : w₁.im = -ρ.im := by simp [w₁]
  let N₀ : ℂ → ℂ := fun w ↦ χ₁.LFunction (ρ + w) * truncatedMoebiusMollifier χ₁ X (ρ + w) *
    Complex.exp (w ^ 2) * (Y : ℂ) ^ w
  let g₀ : ℂ → ℂ := fun w ↦ χ₁.LFunction (ρ + w) * truncatedMoebiusMollifier χ₁ X (ρ + w) *
    (Complex.exp (w ^ 2) / w) * (Y : ℂ) ^ w
  let K₁ : ℂ → ℂ := fun w ↦ LFunctionTrivChar₁ l (ρ + w) *
    truncatedMoebiusMollifier χ₁ X (ρ + w) * (Complex.exp (w ^ 2) / w) * (Y : ℂ) ^ w
  let R_res : ℂ := K₁ w₁
  let F_pole : ℂ → ℂ := fun w ↦ R_res * (Complex.exp ((w - w₁) ^ 2) / (w - w₁))
  let N₁ : ℂ → ℂ := fun w ↦ K₁ w - R_res * Complex.exp ((w - w₁) ^ 2)
  let h₀ : ℂ → ℂ := fun w ↦ g₀ w - F_pole w
  let h : ℂ → ℂ :=
    Function.update (Function.update h₀ 0 (deriv N₀ 0 - F_pole 0)) w₁ (deriv N₁ w₁)
  have hF_diff : ∀ w : ℂ, w ≠ w₁ → DifferentiableAt ℂ F_pole w := fun w hw ↦
    ((Complex.differentiableAt_exp.comp w ((differentiableAt_id.sub_const w₁).pow 2)).div
      (differentiableAt_id.sub_const w₁) (sub_ne_zero.mpr hw)).const_mul R_res
  have hh_diff_ne : ∀ w : ℂ, w ≠ 0 → w ≠ w₁ → DifferentiableAt ℂ h w := fun w hw0 hw1 ↦ by
    have hg_d := ingham_g0_diff_at χ₁ X hY ρ w hw0 (fun _ heq ↦ hw1 (by linear_combination heq))
    refine (hg_d.sub (hF_diff w hw1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hw0, hw1⟩] with u hu
    dsimp only [h]; rw [Function.update_of_ne hu.2, Function.update_of_ne hu.1]; rfl
  have hh_cont0 : ContinuousAt h 0 := by
    have hinner : ContinuousAt (Function.update h₀ 0 (deriv N₀ 0 - F_pole 0)) 0 := by
      refine continuousAt_update_same.mpr
        (((ingham_N0_diffAt_zero χ₁ X hY ρ (fun _ ↦ hρ1)).hasDerivAt.tendsto_slope.sub
        ((hF_diff 0 hw₁_ne0.symm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_)
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [isOpen_ne.mem_nhds hw₁_ne0.symm] with w _ hw_mem
      have hne0 : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw_mem
      have hslope : g₀ w = slope (fun u ↦ χ₁.LFunction (ρ + u) *
          truncatedMoebiusMollifier χ₁ X (ρ + u) * Complex.exp (u ^ 2) * (Y : ℂ) ^ u) 0 w := by
        rw [slope_def_field]; dsimp only [g₀]
        rw [add_zero, hL, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero]
        field_simp [hne0]
      simp only [h₀, hslope]
    refine hinner.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw₁_ne0.symm] with w hw
    exact (Function.update_of_ne hw ..).symm
  have hh_cont1 : ContinuousAt h w₁ := by
    have hK₁_diff : DifferentiableAt ℂ K₁ w₁ :=
      (((differentiable_LFunctionTrivChar₁ l (ρ + w₁)).comp w₁
        (differentiableAt_id.const_add ρ)).mul
        ((differentiable_truncatedMoebiusMollifier χ₁ X (ρ + w₁)).comp w₁
          (differentiableAt_id.const_add ρ))).mul
        ((Complex.differentiableAt_exp.comp w₁ (differentiableAt_id.pow 2)).div
          differentiableAt_id hw₁_ne0) |>.mul
        (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hY_ne))
    have hN₁_diff : DifferentiableAt ℂ N₁ w₁ :=
      hK₁_diff.sub ((Complex.differentiableAt_exp.comp w₁
        ((differentiableAt_id.sub_const w₁).pow 2)).const_mul R_res)
    refine continuousAt_update_same.mpr (hN₁_diff.hasDerivAt.tendsto_slope.congr' ?_)
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [isOpen_ne.mem_nhds hw₁_ne0] with w hw0 hw_mem
    have hw1 : w ≠ w₁ := Set.mem_compl_singleton_iff.mp hw_mem
    have hg_eq : g₀ w = K₁ w / (w - w₁) := by
      have hne1 : ρ + w ≠ 1 := fun heq ↦ hw1 (by linear_combination heq)
      have htriv : χ₁.LFunction (ρ + w) = LFunctionTrivChar₁ l (ρ + w) / (w - w₁) := by
        rw [show χ₁.LFunction = LFunctionTrivChar l from rfl, LFunctionTrivChar₁,
          Function.update_of_ne hne1, show (ρ + w) - 1 = w - w₁ by dsimp only [w₁]; ring]
        field_simp [sub_ne_zero.mpr hw1]
      simp only [g₀, K₁, htriv]; ring
    rw [Function.update_of_ne hw0, slope_def_field, show N₁ w₁ = 0 by simp [N₁, R_res], sub_zero]
    simp only [h₀, hg_eq, F_pole, N₁]; field_simp [sub_ne_zero.mpr hw1]
  have hh_cont : ContinuousOn h (Set.Icc a 2 ×ℂ Set.univ) := fun w _ ↦
    if hw0 : w = 0 then hw0 ▸ hh_cont0.continuousWithinAt
    else if hw1 : w = w₁ then hw1 ▸ hh_cont1.continuousWithinAt
    else (hh_diff_ne w hw0 hw1).continuousAt.continuousWithinAt
  have hg_int_a := integrable_LFunction_vertical_ingham χ₁ X hY (c := a) (ρ := ρ) ha_neg.ne
    (by dsimp only [a]; linarith) ha2 (by dsimp only [a]; linarith)
    (by dsimp only [a]; linarith) (fun _ ↦ by dsimp only [a]; linarith)
  have hg_int_2 := integrable_LFunction_vertical_ingham χ₁ X hY (c := 2) (ρ := ρ) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (fun _ ↦ by linarith)
  obtain ⟨hF_int_a, hFa_bd⟩ := ingham_pole_counterterm_vert R_res w₁ (c := a)
    (by dsimp only [a]; rw [hw₁_re]; norm_num) (by dsimp only [a]; rw [hw₁_re]; norm_num)
  obtain ⟨hF_int_2, hF2_bd⟩ := ingham_pole_counterterm_vert R_res w₁ (c := 2)
    (by rw [hw₁_re, abs_of_nonneg (by linarith)]; linarith) (by rw [hw₁_re]; nlinarith)
  have h_vert_eq : ∀ c : ℝ, c ≠ 0 → c ≠ w₁.re →
      (fun t : ℝ ↦ h ((c : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ ↦
        g₀ ((c : ℂ) + (t : ℂ) * Complex.I) - F_pole ((c : ℂ) + (t : ℂ) * Complex.I) :=
    fun c hc0 hcw ↦ funext fun t ↦ by
      have hz0 : (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := ofReal_add_ofReal_mul_I_ne_zero hc0 t
      have hz1 : (c : ℂ) + (t : ℂ) * Complex.I ≠ w₁ := fun heq ↦ by
        have := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at this
        exact hcw this
      dsimp only [h, h₀]; rw [Function.update_of_ne hz1, Function.update_of_ne hz0]
  have ha_sub : ∫ t : ℝ, h ((a : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I)) -
        ∫ t : ℝ, F_pole ((a : ℂ) + (t : ℂ) * Complex.I) := by
    rw [h_vert_eq a ha_neg.ne (by dsimp only [a]; rw [hw₁_re]; linarith)]
    exact MeasureTheory.integral_sub hg_int_a hF_int_a
  have h2_sub : ∫ t : ℝ, h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, g₀ ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        ∫ t : ℝ, F_pole ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [h_vert_eq 2 (by norm_num) (by rw [hw₁_re]; linarith)]
    exact MeasureTheory.integral_sub (by simpa only [Complex.ofReal_ofNat] using hg_int_2)
      (by simpa only [Complex.ofReal_ofNat] using hF_int_2)
  obtain ⟨C₀, A₀, B₀, hC₀, _, hB₀, hstrip⟩ :=
    exists_norm_LFunction_strip_bound_all (1 / 2) 3 (by norm_num)
  let C_g : ℝ := C₀ * (l : ℝ) ^ A₀ * (|ρ.im| + 4) ^ B₀ * (X : ℝ) * Real.exp 4 * Y ^ 2
  let C_h : ℝ := C_g + ‖R_res‖ * Real.exp (4 + w₁.im ^ 2)
  have hhor_bd : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ R : ℝ, |w₁.im| + 1 ≤ R → ∀ x ∈ Set.Icc a 2,
      ‖h ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I)‖ ≤
        C_h * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) := fun s hs R hR x hx ↦ by
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hR1 : 1 ≤ R := by linarith [abs_nonneg w₁.im]
    set z : ℂ := (x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I
    have hz_im : z.im = s * R := by simp [z]
    have hz_re : z.re = x := by simp [z]
    have hz0 : z ≠ 0 := ofReal_add_ofReal_mul_I_im_ne_zero x
      (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (by linarith))
    have hz1_im : 1 ≤ |(z - w₁).im| := by
      have h1 : |z.im| - |w₁.im| ≤ |z.im - w₁.im| := abs_sub_abs_le_abs_sub _ _
      rw [hz_im, abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)] at h1
      rw [Complex.sub_im, hz_im]; linarith
    have hz1 : z ≠ w₁ := fun heq ↦ by
      rw [heq, sub_self, Complex.zero_im, abs_zero] at hz1_im; linarith
    have hzw1_ge1 : 1 ≤ ‖z - w₁‖ := hz1_im.trans (Complex.abs_im_le_norm _)
    have hh_eq : h z = g₀ z - F_pole z := by
      dsimp only [h, h₀]; rw [Function.update_of_ne hz1, Function.update_of_ne hz0]
    have hg_bd := ingham_g0_hor_bound χ₁ X hY hC₀.le (by linarith [hB₀]) hstrip hρ_lo hρ_hi hs
      hR1 hx (fun _ ↦ by rwa [show ρ + z - 1 = z - w₁ by dsimp only [w₁]; ring])
    have hexp_h : Real.exp (-R ^ 2) ≤ Real.exp (-(1 / 2) * R ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg R])
    have hg_bd' : ‖g₀ z‖ ≤ C_g * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) :=
      hg_bd.trans (mul_le_mul_of_nonneg_left hexp_h
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg hC₀.le (by positivity)) (by positivity)) (Nat.cast_nonneg X))
          (Real.exp_pos 4).le) (sq_nonneg Y))
          (Real.rpow_nonneg (by linarith only [hR1]) _)))
    have hF_bd : ‖F_pole z‖ ≤
        (‖R_res‖ * Real.exp (4 + w₁.im ^ 2)) * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) := by
      have hxw1 : (x - w₁.re) ^ 2 ≤ 4 := by
        rw [hw₁_re]; dsimp only [a] at hx; nlinarith only [hx.1, hx.2, hρ_lo, hρ_hi]
      have hzw2_re : ((z - w₁) ^ 2).re = (x - w₁.re) ^ 2 - (s * R - w₁.im) ^ 2 := by
        rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, hz_re, hz_im]; ring
      have hquad : (x - w₁.re) ^ 2 - (s * R - w₁.im) ^ 2 ≤
          (4 + w₁.im ^ 2) + -(1 / 2) * R ^ 2 := by
        have h1 : (s * R - w₁.im) ^ 2 + w₁.im ^ 2 - (1 / 2) * R ^ 2 =
            1 / 2 * (s * R - 2 * w₁.im) ^ 2 := by nlinarith only [hs_sq]
        linarith only [hxw1, h1, sq_nonneg (s * R - 2 * w₁.im)]
      have h1RB : (1 : ℝ) ≤ (1 + R) ^ B₀ :=
        Real.one_le_rpow (by linarith only [hR1]) (zero_le_one.trans hB₀)
      rw [show F_pole z = R_res * (Complex.exp ((z - w₁) ^ 2) / (z - w₁)) from rfl,
        norm_mul, norm_div, Complex.norm_exp, hzw2_re]
      calc ‖R_res‖ * (Real.exp ((x - w₁.re) ^ 2 - (s * R - w₁.im) ^ 2) / ‖z - w₁‖)
          ≤ ‖R_res‖ * Real.exp ((x - w₁.re) ^ 2 - (s * R - w₁.im) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hzw1_ge1) (norm_nonneg _)
        _ ≤ ‖R_res‖ * Real.exp ((4 + w₁.im ^ 2) + -(1 / 2) * R ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (norm_nonneg _)
        _ = (‖R_res‖ * Real.exp (4 + w₁.im ^ 2)) * 1 * Real.exp (-(1 / 2) * R ^ 2) := by
            rw [Real.exp_add]; ring
        _ ≤ (‖R_res‖ * Real.exp (4 + w₁.im ^ 2)) * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1RB (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
              (Real.exp_pos _).le
    rw [hh_eq]
    calc ‖g₀ z - F_pole z‖ ≤ ‖g₀ z‖ + ‖F_pole z‖ := norm_sub_le _ _
      _ ≤ C_g * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) +
          (‖R_res‖ * Real.exp (4 + w₁.im ^ 2)) * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) :=
          add_le_add hg_bd' hF_bd
      _ = C_h * (1 + R) ^ B₀ * Real.exp (-(1 / 2) * R ^ 2) := by dsimp only [C_h]; ring
  have hh_int_a : Integrable fun t : ℝ ↦ h ((a : ℂ) + (t : ℂ) * Complex.I) := by
    rw [h_vert_eq a ha_neg.ne (by dsimp only [a]; rw [hw₁_re]; linarith only)]
    exact hg_int_a.sub hF_int_a
  have hh_int_2 : Integrable fun t : ℝ ↦ h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [h_vert_eq 2 (by norm_num) (by rw [hw₁_re]; linarith only [hρ_lo, hρ_hi])]
    exact (hg_int_2.sub hF_int_2).congr (Filter.Eventually.of_forall fun t ↦ by
      simp only [Pi.sub_apply, Complex.ofReal_ofNat, g₀, F_pole])
  have hCh_nn : 0 ≤ C_h := by dsimp only [C_h, C_g]; positivity
  have hhor : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ ↦ ∫ x in a..2, h ((x : ℂ) + ((s * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := fun s hs ↦
    tendsto_horizontal_of_exp_neg_sq ha2 hCh_nn (zero_le_one.trans hB₀) (by norm_num) hs
      (hhor_bd s hs)
  have hshift := integral_vertical_eq_of_continuousOn_diff_off_countable ha2
    ((Set.countable_singleton 0).union (Set.countable_singleton w₁)) hh_cont
    (fun z hz ↦ hh_diff_ne z (fun h0 ↦ hz.2 (by simp [h0])) (fun h1 ↦ hz.2 (by simp [h1])))
    hh_int_a hh_int_2
    (by simpa only [one_mul] using hhor 1 (Or.inl rfl))
    (by simpa only [neg_one_mul] using hhor (-1) (Or.inr rfl))
  have hR_bd : ‖R_res‖ ≤ (X : ℝ) * Real.exp 1 * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) := by
    have hL1 := norm_LFunctionTrivChar₁_one_le l
    have hM1 := norm_truncatedMoebiusMollifier_le χ₁ X (s := 1) (by norm_num)
    have hw1_ge : 1 ≤ ‖w₁‖ :=
      hρ_im1.trans (by simpa only [hw₁_im, abs_neg] using Complex.abs_im_le_norm w₁)
    have hw1_sq : (w₁ ^ 2).re = (1 - ρ.re) ^ 2 - ρ.im ^ 2 := by
      rw [sq, Complex.mul_re, hw₁_re, hw₁_im]; ring
    have hexp1 : ‖Complex.exp (w₁ ^ 2) / w₁‖ ≤ Real.exp 1 * Real.exp (-ρ.im ^ 2) := by
      rw [norm_div, Complex.norm_exp, hw1_sq, ← Real.exp_add]
      exact (div_le_self (Real.exp_pos _).le hw1_ge).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hρ_lo, hρ_hi]))
    have hYw1 : ‖(Y : ℂ) ^ w₁‖ ≤ Y ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hw₁_re]
      exact Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hρ_lo])
    rw [show R_res = LFunctionTrivChar₁ l (ρ + w₁) * truncatedMoebiusMollifier χ₁ X (ρ + w₁) *
        (Complex.exp (w₁ ^ 2) / w₁) * (Y : ℂ) ^ w₁ from rfl,
      show ρ + w₁ = 1 by dsimp only [w₁]; ring, norm_mul, norm_mul, norm_mul]
    calc ‖LFunctionTrivChar₁ l 1‖ * ‖truncatedMoebiusMollifier χ₁ X 1‖ *
          ‖Complex.exp (w₁ ^ 2) / w₁‖ * ‖(Y : ℂ) ^ w₁‖
        ≤ 1 * (X : ℝ) * (Real.exp 1 * Real.exp (-ρ.im ^ 2)) * Y ^ (1 / 2 : ℝ) := by gcongr
      _ = (X : ℝ) * Real.exp 1 * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) := by ring
  have hid : (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, g₀ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I)) +
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F_pole ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F_pole ((a : ℂ) + (t : ℂ) * Complex.I))) := by
    have hraw : (∫ t : ℝ, g₀ ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, F_pole ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, F_pole ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      simpa only [Complex.ofReal_ofNat] using h2_sub.symm.trans (hshift.trans ha_sub)
    linear_combination (2 * (Real.pi : ℂ))⁻¹ * hraw
  have hexp5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by
    rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]
  have hF2' : ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F_pole ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      2 * Real.exp 4 * ‖R_res‖ := by simpa only [Complex.ofReal_ofNat, F_pole] using hF2_bd
  have hFa' : ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F_pole ((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      2 * Real.exp 4 * ‖R_res‖ := by simpa only [F_pole] using hFa_bd
  calc ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, g₀ ((2 : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I))‖ +
          (‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F_pole ((2 : ℂ) + (t : ℂ) * Complex.I))‖ +
            ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F_pole ((a : ℂ) + (t : ℂ) * Complex.I))‖) := by
        rw [hid]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I))‖ +
          (2 * Real.exp 4 * ‖R_res‖ + 2 * Real.exp 4 * ‖R_res‖) :=
        add_le_add le_rfl (add_le_add hF2' hFa')
    _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, g₀ ((a : ℂ) + (t : ℂ) * Complex.I))‖ +
          4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) := by
        have h4r : 2 * Real.exp 4 * ‖R_res‖ + 2 * Real.exp 4 * ‖R_res‖ ≤
            4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) := by
          rw [hexp5]; nlinarith only [hR_bd, Real.exp_pos 4]
        linarith only [h4r]

end DirichletCharacter
