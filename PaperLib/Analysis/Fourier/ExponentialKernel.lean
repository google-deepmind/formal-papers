module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier Inversion and Positive Definiteness of the Exponential Kernel

This module establishes the Cauchy–Lorentz Fourier inversion identity for the one-dimensional
two-sided exponential kernel `t ↦ Real.exp (-(a * |t|))` (`a > 0`) and deduces its positive
definiteness for arbitrary finite point sets and complex or real weights:

1. **Lorentzian integrability**: for `0 < a`, any `AEStronglyMeasurable` bounded function
   `g : ℝ → ℂ` satisfies `Integrable (fun t ↦ g t / ((t ^ 2 + a ^ 2 : ℝ) : ℂ))`.
2. **Fourier inversion of `exp (-(a * |t|))`**: applying `Continuous.fourierInv_fourier_eq` to
   `TauCeti.fourier_exp_neg_mul_abs` and rescaling `x = 2 * π * ξ` yields
   `(Real.exp (-(a * |t|)) : ℂ) = (a / π) * ∫ x, exp (i * x * t) / (x ^ 2 + a ^ 2)`,
   with the specialization `(Real.exp (-|t|) : ℂ) = π⁻¹ * ∫ x, exp (i * x * t) / (1 + x ^ 2)` at
   `a = 1`.
3. **Spectral integral representation and positive definiteness**: for any finite index set
   `s : Finset ι`, nodes `x : ι → ℝ`, complex weights `c : ι → ℂ`, and `0 < a`,
   `∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * exp (-(a * |x j - x i|))` equals
   `(a / π) * ∫ t, ‖∑ i ∈ s, c i * exp (i * t * x i)‖ ^ 2 / (t ^ 2 + a ^ 2)`,
   whose imaginary part vanishes and whose real part is nonnegative (and likewise for real weights
   `d : ι → ℝ`).

## Main declarations

* `Fourier.integrable_div_sq_add_sq_of_bounded`: integrability of a bounded measurable function
  against the Lorentzian weight `(t ^ 2 + a ^ 2)⁻¹` for `0 < a`.
* `Fourier.exp_neg_mul_abs_eq_integral`: Cauchy–Lorentz Fourier inversion representation of
  `Real.exp (-(a * |t|))` for `0 < a`.
* `Fourier.exp_neg_abs_eq_integral`: unit-scale (`a = 1`) specialization for `Real.exp (-|t|)`.
* `Fourier.sum_mul_exp_neg_mul_abs_eq_integral`: spectral integral identity for finite
  exponential-kernel Hermitian quadratic forms.
* `Fourier.im_sum_mul_exp_neg_mul_abs_eq_zero`: vanishing of the imaginary part of the Hermitian
  exponential-kernel quadratic form.
* `Fourier.re_sum_mul_exp_neg_mul_abs_nonneg`: nonnegativity of the real part for complex weights.
* `Fourier.sum_mul_exp_neg_mul_abs_nonneg`: nonnegativity for real weights.

## References

* Xianchi Tian, Jiawei Wang, Xianfeng Zhao, *Commuting analytic and co-analytic Toeplitz
  operators on the harmonic Bergman space*, arXiv:2609.14635 (2026) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace

namespace Fourier

/-! ### Lorentzian Integrability and Fourier Inversion -/

section Inversion

/-- For `0 < a` and any `AEStronglyMeasurable` function `g : ℝ → ℂ` uniformly bounded by
`‖g t‖ ≤ M`, the Lorentzian-weighted quotient `t ↦ g t / (t ^ 2 + a ^ 2)` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_div_sq_add_sq_of_bounded {a : ℝ} (ha : 0 < a) {M : ℝ} (g : ℝ → ℂ)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∀ t : ℝ, ‖g t‖ ≤ M) :
    Integrable (fun t : ℝ ↦ g t / ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
  have hinv : Integrable (fun t : ℝ ↦ (t ^ 2 + a ^ 2)⁻¹) :=
    TauCeti.integrable_inv_sq_add_sq ha.ne'
  have hmaj : Integrable (fun t : ℝ ↦ M * (t ^ 2 + a ^ 2)⁻¹) := hinv.const_mul M
  have hmeas_inv : Continuous (fun t : ℝ ↦ ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp ((continuous_id.pow 2).add continuous_const)).inv₀ fun t ↦
      (Complex.ofReal_ne_zero.mpr (by positivity : 0 < t ^ 2 + a ^ 2).ne')
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g t / ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) volume := by
    simp_rw [div_eq_mul_inv]
    exact hg_meas.mul hmeas_inv.aestronglyMeasurable
  refine hmaj.mono' hmeas (.of_forall fun t ↦ ?_)
  have hden : 0 < t ^ 2 + a ^ 2 := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hg_bd t) (inv_nonneg.mpr hden.le)

/-- **Fourier inversion representation of the exponential kernel**: for `0 < a` and every `t : ℝ`,
`(Real.exp (-(a * |t|)) : ℂ) = ((a / Real.pi : ℝ) : ℂ) * ∫ x, exp (I * x * t) / (x ^ 2 + a ^ 2)`.
-/
theorem exp_neg_mul_abs_eq_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (Real.exp (-(a * |t|)) : ℂ) =
      ((a / Real.pi : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) / ((x ^ 2 + a ^ 2 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-(a * |x|)) : ℂ)
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf_int : Integrable f := (TauCeti.integrable_exp_neg_mul_abs ha).ofReal
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFf_int : Integrable (𝓕 f) := by
    have h1 : Integrable (fun ξ : ℝ ↦ (2 * a : ℝ) * ((2 * Real.pi * ξ) ^ 2 + a ^ 2)⁻¹) :=
      ((TauCeti.integrable_inv_sq_add_sq ha.ne').comp_mul_left' h2pi).const_mul (2 * a)
    have h2 : Integrable (fun ξ : ℝ ↦ 2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
      refine h1.congr (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [div_eq_mul_inv, add_comm]
    refine h2.ofReal.congr (.of_forall fun ξ ↦ ?_)
    exact (TauCeti.fourier_exp_neg_mul_abs ha ξ).symm
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
  rw [Real.fourierInv_eq'] at hinv
  let H : ℝ → ℂ := fun x ↦
    ((2 * a : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) / ((x ^ 2 + a ^ 2 : ℝ) : ℂ))
  have hrew :
      (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪ξ, t⟫) * Complex.I)) • 𝓕 f ξ) =
        ∫ ξ : ℝ, H (2 * Real.pi * ξ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [f, H]
    rw [smul_eq_mul, TauCeti.fourier_exp_neg_mul_abs ha ξ, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, Complex.ofReal_div, Complex.ofReal_add]
    have hexp :
        ((2 * Real.pi * (t * ξ) : ℝ) : ℂ) * Complex.I =
          Complex.I * (((2 * Real.pi * ξ) * t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp]
    push_cast
    ring
  rw [hrew, Measure.integral_comp_mul_left H (2 * Real.pi),
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul] at hinv
  have hconst :
      ∫ x : ℝ, H x =
        ((2 * a : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) / ((x ^ 2 + a ^ 2 : ℝ) : ℂ) :=
    integral_const_mul _ _
  rw [hconst] at hinv
  have hcoeff : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * a : ℝ) : ℂ) = ((a / Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [Real.pi_ne_zero]
  calc
    (Real.exp (-(a * |t|)) : ℂ) = f t := rfl
    _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * a : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) /
            ((x ^ 2 + a ^ 2 : ℝ) : ℂ)) := hinv.symm
    _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * a : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) /
            ((x ^ 2 + a ^ 2 : ℝ) : ℂ) := by ring
    _ = ((a / Real.pi : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) /
            ((x ^ 2 + a ^ 2 : ℝ) : ℂ) := by rw [hcoeff]

/-- Specialization of `Fourier.exp_neg_mul_abs_eq_integral` at unit scale `a = 1`:
`(Real.exp (-|t|) : ℂ) = (Real.pi : ℂ)⁻¹ * ∫ x, exp (I * x * t) / (1 + x ^ 2)`. -/
theorem exp_neg_abs_eq_integral (t : ℝ) :
    (Real.exp (-|t|) : ℂ) =
      (Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) / ((1 + x ^ 2 : ℝ) : ℂ) := by
  simpa [add_comm (1 : ℝ)] using exp_neg_mul_abs_eq_integral zero_lt_one t

end Inversion

/-! ### Spectral Integral Identity and Positive Definiteness -/

section PositiveDefiniteness

private lemma integrable_star_mul_exp_div {a : ℝ} (ha : 0 < a) (α : ℂ) (δ : ℝ) :
    Integrable (fun t : ℝ ↦
      α * (Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ)) / ((t ^ 2 + a ^ 2 : ℝ) : ℂ))) := by
  have hrew :
      (fun t : ℝ ↦
        α * (Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ)) / ((t ^ 2 + a ^ 2 : ℝ) : ℂ))) =
      fun t : ℝ ↦
        (α * Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ))) / ((t ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    ext t
    ring
  rw [hrew]
  refine integrable_div_sq_add_sq_of_bounded ha (M := ‖α‖) _ ?_ fun t ↦ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · have hexp : Complex.I * ((t * δ : ℝ) : ℂ) = ((t * δ : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_sum_sq_div_eq_double_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    (a t : ℝ) :
    ((‖∑ i ∈ s, c i * Complex.exp (Complex.I * ((t * x i : ℝ) : ℂ))‖ ^ 2 /
        (t ^ 2 + a ^ 2) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        star (c i) * c j *
          (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
            ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
  set z : ℂ := ∑ i ∈ s, c i * Complex.exp (Complex.I * ((t * x i : ℝ) : ℂ))
  have hz :
      ((‖z‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s,
          star (c i) * c j * Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, Complex.star_def]
    dsimp only [z]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hmul :
        Complex.exp (-Complex.I * ((t * x i : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((t * x j : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (starRingEnd ℂ (c i) * Complex.exp (-Complex.I * ↑(t * x i))) *
          (c j * Complex.exp (Complex.I * ↑(t * x j)))
        = starRingEnd ℂ (c i) * c j *
            (Complex.exp (-Complex.I * ((t * x i : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((t * x j : ℝ) : ℂ))) := by ring
      _ = star (c i) * c j * Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) := by
          rw [hmul, Complex.star_def]
  rw [Complex.ofReal_div, hz, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Spectral integral identity for finite exponential-kernel quadratic forms**: for `0 < a`, any
finite index set `s : Finset ι`, nodes `x : ι → ℝ`, and complex weights `c : ι → ℂ`,
`∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * exp (-(a * |x j - x i|))` equals
`(a / π) * ∫ t, ‖∑ i ∈ s, c i * exp (i * t * x i)‖ ^ 2 / (t ^ 2 + a ^ 2)`. -/
theorem sum_mul_exp_neg_mul_abs_eq_integral {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) :
    ∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (Real.exp (-(a * |x j - x i|)) : ℂ) =
      ((a / Real.pi : ℝ) : ℂ) *
        ∫ t : ℝ, ((‖∑ i ∈ s, c i * Complex.exp (Complex.I * ((t * x i : ℝ) : ℂ))‖ ^ 2 /
          (t ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have hint (i j : ι) :
      Integrable (fun t : ℝ ↦
        star (c i) * c j *
          (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
            ((t ^ 2 + a ^ 2 : ℝ) : ℂ))) :=
    integrable_star_mul_exp_div ha (star (c i) * c j) (x j - x i)
  calc
    ∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (Real.exp (-(a * |x j - x i|)) : ℂ)
      = ∑ i ∈ s, ∑ j ∈ s,
          ((a / Real.pi : ℝ) : ℂ) *
            ∫ t : ℝ, star (c i) * c j *
              (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
                ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [exp_neg_mul_abs_eq_integral ha (x j - x i), mul_left_comm, ← integral_const_mul]
    _ = ((a / Real.pi : ℝ) : ℂ) *
          ∑ i ∈ s, ∑ j ∈ s,
            ∫ t : ℝ, star (c i) * c j *
              (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
                ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
        simp_rw [← Finset.mul_sum]
    _ = ((a / Real.pi : ℝ) : ℂ) *
          ∫ t : ℝ, ∑ i ∈ s, ∑ j ∈ s,
            star (c i) * c j *
              (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
                ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
        congr 1
        have hinner (i : ι) :
            ∑ j ∈ s, ∫ t : ℝ, star (c i) * c j *
                (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
                  ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) =
              ∫ t : ℝ, ∑ j ∈ s, star (c i) * c j *
                (Complex.exp (Complex.I * ((t * (x j - x i) : ℝ) : ℂ)) /
                  ((t ^ 2 + a ^ 2 : ℝ) : ℂ)) :=
          (integral_finsetSum s fun j _ ↦ hint i j).symm
        simp_rw [hinner]
        exact (integral_finsetSum s fun i _ ↦ integrable_finsetSum s fun j _ ↦ hint i j).symm
    _ = ((a / Real.pi : ℝ) : ℂ) *
          ∫ t : ℝ, ((‖∑ i ∈ s, c i * Complex.exp (Complex.I * ((t * x i : ℝ) : ℂ))‖ ^ 2 /
            (t ^ 2 + a ^ 2) : ℝ) : ℂ) := by
        congr 1
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        exact (norm_sum_sq_div_eq_double_sum s x c a t).symm

/-- The Hermitian quadratic form `∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * exp (-(a * |x j - x i|))`
has zero imaginary part for `0 < a`. -/
theorem im_sum_mul_exp_neg_mul_abs_eq_zero {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (Real.exp (-(a * |x j - x i|)) : ℂ)).im = 0 := by
  rw [sum_mul_exp_neg_mul_abs_eq_integral s x c ha, integral_complex_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- **Positive definiteness of the exponential kernel (complex coefficients)**: for `0 < a`, any
finite index set `s : Finset ι`, nodes `x : ι → ℝ`, and complex weights `c : ι → ℂ`,
`0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * exp (-(a * |x j - x i|))).re`. -/
theorem re_sum_mul_exp_neg_mul_abs_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (Real.exp (-(a * |x j - x i|)) : ℂ)).re := by
  rw [sum_mul_exp_neg_mul_abs_eq_integral s x c ha, integral_complex_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  refine mul_nonneg (div_nonneg ha.le Real.pi_pos.le) (integral_nonneg fun t ↦ ?_)
  positivity

/-- **Positive definiteness of the exponential kernel (real coefficients)**: for `0 < a`, any
finite index set `s : Finset ι`, nodes `x : ι → ℝ`, and real weights `d : ι → ℝ`,
`0 ≤ ∑ i ∈ s, ∑ j ∈ s, d i * d j * exp (-(a * |x j - x i|))`. -/
theorem sum_mul_exp_neg_mul_abs_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) (d : ι → ℝ)
    {a : ℝ} (ha : 0 < a) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, d i * d j * Real.exp (-(a * |x j - x i|)) := by
  have hre := re_sum_mul_exp_neg_mul_abs_nonneg s x (fun i ↦ (d i : ℂ)) ha
  have hcast :
      (∑ i ∈ s, ∑ j ∈ s, star ((d i : ℂ)) * (d j : ℂ) * (Real.exp (-(a * |x j - x i|)) : ℂ)) =
        ((∑ i ∈ s, ∑ j ∈ s, d i * d j * Real.exp (-(a * |x j - x i|)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rwa [hcast, Complex.ofReal_re] at hre

end PositiveDefiniteness

end Fourier

end
