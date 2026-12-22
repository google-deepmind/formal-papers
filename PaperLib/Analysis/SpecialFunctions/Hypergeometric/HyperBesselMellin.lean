module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBessel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Mellin–Barnes U-Contour Representation and Vertical Suppression for Hyper-Bessel Functions

Develops the Mellin–Barnes contour representation of the regularized hyper-Bessel function
`(∏ j, Γ(σ j + 1))⁻¹ * normHyperBessel σ x` (`x > 0`, `∀ j, -1 < σ j`) avoiding negative-real
Gamma poles by pairing the Euler reflection factor `π / sin(π u)` with the entire reciprocal
Gamma product:

1. **Hyper-Bessel Mellin kernel** (`Hypergeometric.hyperBesselMellinKernel`):
   `K(u) = (π / sin(π u)) * (Γ(u + 1) * ∏ j, Γ(σ j + 1 + u))⁻¹ * (x / (m + 1)) ^ ((m + 1) u)`,
   together with Schwarz reflection `K(star u) = star (K u)` for `x > 0` and trigonometric lower
   bounds `sinh(π |Im u|) ≤ ‖sin(π u)‖` and `|sin(π Re u)| ≤ ‖sin(π u)‖`.
2. **Residues, horizontal ray integrability, and right vertical decay**:
   simple-pole Cauchy rectangle telescope across `u = k : ℕ` via `dslope`, horizontal ray
   `IntegrableOn` along `Ici c ± i S` (`S ≠ 0`), vanishing of the right vertical segment at
   `Re u = N + 1 / 2` as `N → ∞`, and the residue series representation
   `Hypergeometric.regularizedHyperBessel_eq_tsum`.
3. **Exact U-contour representation**:
   two-ray complex identity `Hypergeometric.regularizedHyperBessel_eq_twoRay_uContour` and its
   Schwarz-folded imaginary-part form `Hypergeometric.regularizedHyperBessel_eq_uContour` (along
   with the real-valued corollary `Hypergeometric.real_regularizedHyperBessel_eq_uContour`) for any
   `c ∈ (-1, 0)` and `S > 0`.
4. **Exponential suppression of the vertical segment for `m ≥ 2`**:
   trigonometric inequality `sin θ * (π / 2 - θ) < cos θ` on `(0, π / 2)` (`κ = m + 1 ≥ 3`), and
   sectorial Stirling bounds along `Re u = c ∈ (-1, 0)` (`|Im u| ≤ (x / κ) sin(π / κ)`) yielding
   `O(x^A * exp((cos(π / κ) - η) * x))` with explicit `η > 0`, hence
   `o(x^(-m / 2) * exp(x * cos(π / κ)))` as `x → ∞`.

## Main declarations

* Kernel & reflection: `Hypergeometric.hyperBesselMellinKernel`,
  `Hypergeometric.hyperBesselMellinKernel_def`, `Hypergeometric.hyperBesselMellinKernel_apply`,
  `Hypergeometric.hyperBesselMellinKernel_conj`, `Hypergeometric.norm_sin_pi_mul_ge_sinh`,
  `Hypergeometric.norm_sin_pi_mul_ge_abs_sin`.
* Residues & contour bounds: `Hypergeometric.hasSum_regularizedHyperBessel`,
  `Hypergeometric.regularizedHyperBessel_eq_tsum`,
  `Hypergeometric.integral_boundary_rect_hyperBesselMellinKernel_step`,
  `Hypergeometric.integral_boundary_rect_hyperBesselMellinKernel_telescope`,
  `Hypergeometric.tendsto_rightVerticalIntegral_hyperBesselMellinKernel`,
  `Hypergeometric.intervalIntegrable_hyperBesselMellinKernel_horizontal`,
  `Hypergeometric.integrableOn_hyperBesselMellinKernel_horizontal`,
  `Hypergeometric.intervalIntegrable_hyperBesselMellinKernel_vertical`,
  `Hypergeometric.im_verticalIntegral_hyperBesselMellinKernel_eq_zero`.
* U-contour representations: `Hypergeometric.regularizedHyperBessel_eq_twoRay_uContour`,
  `Hypergeometric.regularizedHyperBessel_eq_uContour`,
  `Hypergeometric.real_regularizedHyperBessel_eq_uContour`.
* Vertical suppression (`m ≥ 2`): `Hypergeometric.sin_mul_pi_div_two_sub_lt_cos`,
  `Hypergeometric.sin_pi_div_mul_pi_div_two_sub_lt_cos`,
  `Hypergeometric.norm_verticalIntegral_hyperBesselMellinKernel_le_of_pos`,
  `Hypergeometric.isLittleO_verticalIntegral_hyperBesselMellinKernel_of_pos`,
  `Hypergeometric.norm_verticalIntegral_hyperBesselMellinKernel_le`,
  `Hypergeometric.exists_isLittleO_verticalIntegral_hyperBesselMellinKernel`.

## References

* R B Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel
  functions*, arXiv:2102.02663 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory Set
open scoped ComplexConjugate Interval Nat Real Topology

namespace Hypergeometric

/-! ### 1. Hyper-Bessel Mellin Kernel and Trigonometric Bounds -/

/-- Mellin–Barnes kernel for the regularized hyper-Bessel function:
`(π / sin (π u)) * (Γ (u + 1) * ∏ j, Γ (σ j + 1 + u))⁻¹ * (x / (m + 1)) ^ ((m + 1) u)`. -/
def hyperBesselMellinKernel {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) (u : ℂ) : ℂ :=
  ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)) *
    (Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ *
    (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u))

/-- Function-level unfolding of `Hypergeometric.hyperBesselMellinKernel`. -/
theorem hyperBesselMellinKernel_def {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    hyperBesselMellinKernel σ x = fun u : ℂ ↦
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)) *
        (Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ *
        (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)) := by rfl

/-- Pointwise evaluation of `Hypergeometric.hyperBesselMellinKernel`. -/
@[simp] theorem hyperBesselMellinKernel_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) (u : ℂ) :
    hyperBesselMellinKernel σ x u =
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)) *
        (Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ *
        (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)) := by rfl

/-- Schwarz reflection symmetry `hyperBesselMellinKernel σ x (star u) =
star (hyperBesselMellinKernel σ x u)` for real `σ` and `0 < x`. -/
theorem hyperBesselMellinKernel_conj {m : ℕ} (σ : Fin m → ℝ) {x : ℝ} (hx : 0 < x) (u : ℂ) :
    hyperBesselMellinKernel σ x (star u) = star (hyperBesselMellinKernel σ x u) := by
  have hpos : 0 < x / ((m : ℝ) + 1) := div_pos hx (by positivity)
  have hne : ((x / ((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hyperBesselMellinKernel_apply, hyperBesselMellinKernel_apply, Complex.star_def]
  simp only [map_mul, map_div₀, map_inv₀, map_prod, Complex.conj_ofReal,
    map_add, map_one, ← Complex.sin_conj, ← Complex.Gamma_conj]
  have hpow : ((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * (starRingEnd ℂ) u) =
      (starRingEnd ℂ) (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)) := by
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_conj,
      map_mul, map_mul, ← Complex.ofReal_log hpos.le, Complex.conj_ofReal, map_add,
      Complex.conj_natCast, map_one]
  rw [hpow]

private lemma sq_norm_sin_pi_mul (u : ℂ) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ^ 2 =
      Real.sin (Real.pi * u.re) ^ 2 + Real.sinh (Real.pi * u.im) ^ 2 := by
  have hu : (Real.pi : ℂ) * u =
      ((Real.pi * u.re : ℝ) : ℂ) + ((Real.pi * u.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hsin : Complex.sin ((Real.pi : ℂ) * u) =
      ((Real.sin (Real.pi * u.re) * Real.cosh (Real.pi * u.im) : ℝ) : ℂ) +
        ((Real.cos (Real.pi * u.re) * Real.sinh (Real.pi * u.im) : ℝ) : ℂ) * Complex.I := by
    rw [hu, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [hsin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 : Real.cosh (Real.pi * u.im) ^ 2 = 1 + Real.sinh (Real.pi * u.im) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * u.im)]
  have h2 : Real.cos (Real.pi * u.re) ^ 2 = 1 - Real.sin (Real.pi * u.re) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u.re)]
  nlinarith

/-- Hyperbolic lower bound `Real.sinh (Real.pi * |u.im|) ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖`. -/
theorem norm_sin_pi_mul_ge_sinh (u : ℂ) :
    Real.sinh (Real.pi * |u.im|) ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  have hsq : Real.sinh (Real.pi * |u.im|) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖ ^ 2 := by
    rw [sq_norm_sin_pi_mul]
    have habs : Real.sinh (Real.pi * |u.im|) ^ 2 = Real.sinh (Real.pi * u.im) ^ 2 := by
      rcases le_or_gt 0 u.im with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_neg hu, mul_neg, Real.sinh_neg, neg_sq]
    rw [habs]
    linarith [sq_nonneg (Real.sin (Real.pi * u.re))]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Real-part lower bound `|Real.sin (Real.pi * u.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖`. -/
theorem norm_sin_pi_mul_ge_abs_sin (u : ℂ) :
    |Real.sin (Real.pi * u.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  have hsq : |Real.sin (Real.pi * u.re)| ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖ ^ 2 := by
    rw [sq_abs, sq_norm_sin_pi_mul]
    linarith [sq_nonneg (Real.sinh (Real.pi * u.im))]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma sin_pi_mul_ne_zero_of_im_ne_zero {u : ℂ} (hu : u.im ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * u) ≠ 0 := by
  intro h0
  have hge := norm_sin_pi_mul_ge_sinh u
  rw [h0, norm_zero] at hge
  have hpos : 0 < Real.sinh (Real.pi * |u.im|) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr hu))
  linarith

private lemma sin_pi_mul_ne_zero_of_re_not_int {u : ℂ} (hu : ∀ n : ℤ, u.re ≠ n) :
    Complex.sin ((Real.pi : ℂ) * u) ≠ 0 := by
  intro h0
  have hge := norm_sin_pi_mul_ge_abs_sin u
  rw [h0, norm_zero, abs_nonpos_iff, Real.sin_eq_zero_iff] at hge
  obtain ⟨n, hn⟩ := hge
  exact hu n (mul_left_cancel₀ Real.pi_ne_zero (hn.symm.trans (mul_comm _ _)))

/-! ### 2. Residue Series, Cauchy Rectangle Telescope, Vertical Vanishing, and Ray Integrability -/

/-- `HasSum` series representation of the regularized hyper-Bessel function under non-resonance. -/
theorem hasSum_regularizedHyperBessel {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, ∀ k : ℕ, σ j + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
        ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k)))
      ((∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBessel σ x : ℂ) := by
  have hnr := nonResonantLower_ofReal_of_forall hσ
  have hprod_ne : (∏ j : Fin m, Real.Gamma (σ j + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ Real.Gamma_ne_zero fun k hk ↦ hσ j k (by rw [hk]; ring)
  let B : Multiset ℂ := Multiset.ofList (List.ofFn fun j : Fin m ↦ (σ j : ℂ) + 1)
  let w : ℂ := -(((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (m + 1))
  have hC := complexNormHyperBessel_eq_regularizedHGFun hnr (x : ℂ)
  have hofReal : complexNormHyperBessel (fun j : Fin m ↦ (σ j : ℂ)) (x : ℂ) =
      (normHyperBessel σ x : ℂ) := complexNormHyperBessel_ofReal σ x
  have hgam_eq : (∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1)) =
      ((∏ j : Fin m, Real.Gamma (σ j + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact prod_congr rfl fun j _ ↦ by
      rw [← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_one]
  have harg : -(((x : ℂ) / ((m : ℂ) + 1)) ^ (m + 1)) = w := by dsimp [w]; push_cast; rfl
  rw [hofReal, hgam_eq, harg] at hC
  have hreg : ((∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBessel σ x : ℂ) =
      Complex.regularizedHGFun 0 B w := by
    have hprodC : ((∏ j : Fin m, Real.Gamma (σ j + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hprod_ne
    have hmul : ((∏ j : Fin m, Real.Gamma (σ j + 1) : ℝ) : ℂ) * Complex.regularizedHGFun 0 B w =
        (normHyperBessel σ x : ℂ) := by simpa [B] using hC.symm
    rw [Complex.ofReal_inv, ← hmul, ← mul_assoc, inv_mul_cancel₀ hprodC, one_mul]
  rw [hreg]
  refine (Complex.hasSum_regularizedHGFun (a := 0) (b := B) (by simp) w).congr_fun fun k ↦ ?_
  have hB_prod : (B.map fun b ↦ Complex.Gamma (b + (k : ℂ))).prod =
      ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k) := by
    simp [B, Multiset.map_coe, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  have hw_pow : w ^ k = (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) := by
    dsimp [w]; rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, one_div, hB_prod,
    hw_pow]
  ring

/-- Infinite-series representation of the regularized hyper-Bessel function under non-resonance. -/
theorem regularizedHyperBessel_eq_tsum {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, ∀ k : ℕ, σ j + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    ((∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBessel σ x : ℂ) =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
        ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k)) :=
  (hasSum_regularizedHyperBessel hσ x).tsum_eq.symm

private lemma integral_odd_real_eq_zero (r : ℝ) (g : ℝ → ℝ) (hg : ∀ t : ℝ, g (-t) = -g t) :
    ∫ t in (-r)..r, g t = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg g (a := -r) (b := r)
  rw [neg_neg] at hcomp
  have hneg : (∫ t in (-r)..r, g (-t)) = -∫ t in (-r)..r, g t := by
    simp_rw [hg, intervalIntegral.integral_neg]
  linarith

private lemma integral_boundary_rect_inv_sub_nat {k : ℕ} {c₁ c₂ S : ℝ}
    (hc₁ : c₁ < (k : ℝ)) (hc₂ : (k : ℝ) < c₂) (hS : 0 < S) :
    (∫ t in c₁..c₂, ((t : ℂ) + (-S : ℝ) * Complex.I - (k : ℂ))⁻¹) -
      (∫ t in c₁..c₂, ((t : ℂ) + (S : ℝ) * Complex.I - (k : ℂ))⁻¹) +
      Complex.I * (∫ t in (-S)..S, (((c₂ : ℂ) + (t : ℂ) * Complex.I) - (k : ℂ))⁻¹) -
      Complex.I * (∫ t in (-S)..S, (((c₁ : ℂ) + (t : ℂ) * Complex.I) - (k : ℂ))⁻¹) =
      2 * Real.pi * Complex.I := by
  let a : ℝ := c₁ - k
  let b : ℝ := c₂ - k
  have ha : a < 0 := sub_neg.mpr hc₁
  have hb : 0 < b := sub_pos.mpr hc₂
  have hinv_split (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) :
      ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    push_cast
    have hsq : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hxy.ne'
    field_simp [hsq]
    linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
  have hhor (y : ℝ) (hy : y ≠ 0) :
      (∫ t in c₁..c₂, ((t : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹) =
        ((∫ τ in a..b, τ / (τ ^ 2 + y ^ 2) : ℝ) : ℂ) -
          ((Real.arctan (b / y) - Real.arctan (a / y) : ℝ) : ℂ) * Complex.I := by
    have hshift :
        (∫ t in c₁..c₂, ((t : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹) =
          ∫ τ in a..b, ((τ : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun τ : ℝ ↦ ((τ : ℂ) + (y : ℂ) * Complex.I)⁻¹) (k : ℝ) (a := c₁) (b := c₂)
      exact (intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring).trans h1
    have hc1 : Continuous (fun τ : ℝ ↦ ((τ / (τ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun τ ↦ by positivity [hy])
    have hc2 : Continuous (fun τ : ℝ ↦ ((y / (τ ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun τ ↦ by positivity [hy])).mul continuous_const
    rw [hshift, intervalIntegral.integral_congr fun τ _ ↦ hinv_split τ y (by positivity [hy]),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
    congr 2; congr 1
    have hderiv (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / y)) (y / (τ ^ 2 + y ^ 2)) τ := by
      refine (((hasDerivAt_id τ).div_const y).arctan).congr_deriv ?_
      simp only [id_eq]
      have hpos : y ^ 2 + τ ^ 2 ≠ 0 := by positivity [hy]
      field_simp [hy, hpos]; ring
    have hcont : Continuous (fun τ : ℝ ↦ y / (τ ^ 2 + y ^ 2)) :=
      continuous_const.div (by fun_prop) fun τ ↦ by positivity [hy]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
      (hcont.intervalIntegrable _ _)
  have hvert (c : ℝ) (hc : c ≠ 0) :
      (∫ t in (-S)..S, ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
        ((2 * Real.arctan (S / c) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun t : ℝ ↦ ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun t ↦ by positivity [hc])
    have hc2 : Continuous (fun t : ℝ ↦ ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) fun t ↦ by positivity [hc])).mul continuous_const
    rw [intervalIntegral.integral_congr fun t _ ↦ hinv_split c t (by positivity [hc]),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal,
      integral_odd_real_eq_zero S (fun t ↦ t / (c ^ 2 + t ^ 2)) fun t ↦ by ring,
      Complex.ofReal_zero, zero_mul, sub_zero]
    congr 1
    have hderiv (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ Real.arctan (τ / c)) (c / (c ^ 2 + t ^ 2)) t := by
      refine (((hasDerivAt_id t).div_const c).arctan).congr_deriv ?_
      simp only [id_eq]
      have hpos : c ^ 2 + t ^ 2 ≠ 0 := by positivity [hc]
      field_simp [hc, hpos]
    have hcont : Continuous (fun t : ℝ ↦ c / (c ^ 2 + t ^ 2)) :=
      continuous_const.div (by fun_prop) fun t ↦ by positivity [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable _ _), neg_div, Real.arctan_neg, sub_neg_eq_add]
    ring
  have hv2 : (∫ t in (-S)..S, (((c₂ : ℂ) + (t : ℂ) * Complex.I) - (k : ℂ))⁻¹) =
      ∫ t in (-S)..S, ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    intervalIntegral.integral_congr fun t _ ↦ by congr 1; dsimp [b]; push_cast; ring
  have hv1 : (∫ t in (-S)..S, (((c₁ : ℂ) + (t : ℂ) * Complex.I) - (k : ℂ))⁻¹) =
      ∫ t in (-S)..S, ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    intervalIntegral.integral_congr fun t _ ↦ by congr 1; dsimp [a]; push_cast; ring
  have hreal_even : (∫ τ in a..b, τ / (τ ^ 2 + (-S) ^ 2)) = ∫ τ in a..b, τ / (τ ^ 2 + S ^ 2) :=
    intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hhor (-S) (neg_ne_zero.mpr hS.ne'), hhor S hS.ne', hv2, hv1,
    hvert b hb.ne', hvert a ha.ne, hreal_even]
  have hb_c : (Real.arctan (b / S) : ℂ) + (Real.arctan (S / b) : ℂ) = (Real.pi : ℂ) / 2 := by
    have h1 := Real.arctan_inv_of_pos (div_pos hb hS)
    rw [inv_div] at h1
    exact_mod_cast (by linarith : Real.arctan (b / S) + Real.arctan (S / b) = Real.pi / 2)
  have ha_c : (Real.arctan (-a / S) : ℂ) + (Real.arctan (S / (-a)) : ℂ) = (Real.pi : ℂ) / 2 := by
    have h1 := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hS)
    rw [inv_div] at h1
    exact_mod_cast (by linarith : Real.arctan (-a / S) + Real.arctan (S / (-a)) = Real.pi / 2)
  rw [div_neg, div_neg, Real.arctan_neg, Real.arctan_neg,
    show S / a = -(S / (-a)) by rw [div_neg, neg_neg], Real.arctan_neg,
    show a / S = -(-a / S) by rw [neg_div, neg_neg], Real.arctan_neg]
  push_cast
  linear_combination (2 * Complex.I) * hb_c + (2 * Complex.I) * ha_c

private def mellinSinSlope (k : ℕ) (u : ℂ) : ℂ :=
  dslope (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) (k : ℂ) u

private lemma differentiable_mellinSinSlope (k : ℕ) : Differentiable ℂ (mellinSinSlope k) := by
  have hsin : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) univ :=
    (Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))).differentiableOn
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (univ_mem)).mpr hsin

private lemma mellinSinSlope_at_nat (k : ℕ) :
    mellinSinSlope k (k : ℂ) = (Real.pi : ℂ) * (-1 : ℂ) ^ k := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z))
      ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (k : ℂ))) (k : ℂ) := by
    refine (((hasDerivAt_id (k : ℂ)).const_mul (Real.pi : ℂ)).csin).congr_deriv ?_
    simp only [id_eq]; ring
  rw [mellinSinSlope, dslope_same, hd.deriv, mul_comm (Real.pi : ℂ) (k : ℂ),
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  push_cast; rfl

private lemma mellinSinSlope_ne_zero_of_mem {k : ℕ} {u : ℂ}
    (hu : u ∈ {w : ℂ | (k : ℝ) - 1 < w.re ∧ w.re < (k : ℝ) + 1}) :
    mellinSinSlope k u ≠ 0 := by
  by_cases huk : u = (k : ℂ)
  · rw [huk, mellinSinSlope_at_nat]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
  · rw [mellinSinSlope, dslope_of_ne _ huk, slope_def_field]
    have hk0 : Complex.sin ((Real.pi : ℂ) * (k : ℂ)) = 0 := by
      rw [mul_comm, Complex.sin_nat_mul_pi]
    rw [hk0, sub_zero]
    refine div_ne_zero ?_ (sub_ne_zero.mpr huk)
    intro h0
    have hge := norm_sin_pi_mul_ge_sinh u
    rw [h0, norm_zero] at hge
    have him0 : u.im = 0 := by
      by_contra him
      have hpos : 0 < Real.sinh (Real.pi * |u.im|) :=
        Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr him))
      linarith
    have hge2 := norm_sin_pi_mul_ge_abs_sin u
    rw [h0, norm_zero, abs_nonpos_iff, Real.sin_eq_zero_iff] at hge2
    obtain ⟨n, hn⟩ := hge2
    have hre : u.re = (n : ℝ) :=
      mul_left_cancel₀ Real.pi_ne_zero (hn.symm.trans (mul_comm _ _))
    have hnk : n = (k : ℤ) := by
      have h1 : (k : ℤ) - 1 < n := by
        exact_mod_cast (by simpa [hre] using hu.1 : ((k : ℤ) : ℝ) - 1 < n)
      have h2 : n < (k : ℤ) + 1 := by
        exact_mod_cast (by simpa [hre] using hu.2 : (n : ℝ) < (k : ℤ) + 1)
      omega
    exact huk (Complex.ext (by simp [hre, hnk]) (by simp [him0]))

private def mellinKernelNum {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) (k : ℕ) (u : ℂ) : ℂ :=
  ((Real.pi : ℂ) / mellinSinSlope k u) *
    (Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ *
    (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u))

private lemma mellinKernelNum_differentiableOn {m : ℕ} (σ : Fin m → ℝ) {x : ℝ} (hx : 0 < x)
    (k : ℕ) :
    DifferentiableOn ℂ (mellinKernelNum σ x k)
      {u : ℂ | (k : ℝ) - 1 < u.re ∧ u.re < (k : ℝ) + 1} := by
  intro u hu
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) / mellinSinSlope k z) u :=
    (differentiableAt_const _).div (differentiable_mellinSinSlope k u)
      (mellinSinSlope_ne_zero_of_mem hu)
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) u :=
    (Complex.differentiable_one_div_Gamma _).comp u
      (differentiableAt_id.add (differentiableAt_const _))
  have h3 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∏ j : Fin m, (Complex.Gamma ((σ j : ℂ) + 1 + z))⁻¹) u :=
    DifferentiableAt.fun_finsetProd fun j _ ↦
      (Complex.differentiable_one_div_Gamma _).comp u
        ((differentiableAt_const _).add differentiableAt_id)
  have h4 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * z)) u := by
    have hpos : 0 < x / ((m : ℝ) + 1) := div_pos hx (by positivity)
    exact ((differentiableAt_id.const_mul ((m : ℂ) + 1)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
  have heq : mellinKernelNum σ x k = fun z : ℂ ↦
      ((Real.pi : ℂ) / mellinSinSlope k z) *
        ((Complex.Gamma (z + 1))⁻¹ * ∏ j : Fin m, (Complex.Gamma ((σ j : ℂ) + 1 + z))⁻¹) *
        (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * z)) := by
    ext z; dsimp [mellinKernelNum]; rw [mul_inv, ← Finset.prod_inv_distrib]
  rw [heq]
  exact ((h1.mul (h2.mul h3)).mul h4).differentiableWithinAt

private lemma mellinKernelNum_at_nat {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) (k : ℕ) :
    mellinKernelNum σ x k (k : ℂ) =
      (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
        ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv_neg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by rw [← inv_pow]; congr 1; norm_num
  have hsin : (Real.pi : ℂ) / mellinSinSlope k (k : ℂ) = (-1 : ℂ) ^ k := by
    rw [mellinSinSlope_at_nat, div_mul_eq_div_div, div_self hpi, one_div, hinv_neg1]
  have hcpow : (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * (k : ℂ))) =
      (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) := by
    rw [← Complex.cpow_natCast]; congr 1; push_cast; ring
  dsimp [mellinKernelNum]
  rw [hsin, Complex.Gamma_nat_eq_factorial k, hcpow]
  simp only [div_eq_mul_inv]; ring

private lemma mellinKernelNum_div_eq {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) (k : ℕ) {u : ℂ}
    (hu : u ≠ (k : ℂ)) :
    mellinKernelNum σ x k u / (u - (k : ℂ)) = hyperBesselMellinKernel σ x u := by
  have hk0 : Complex.sin ((Real.pi : ℂ) * (k : ℂ)) = 0 := by
    rw [mul_comm, Complex.sin_nat_mul_pi]
  have hslope : mellinSinSlope k u = Complex.sin ((Real.pi : ℂ) * u) / (u - (k : ℂ)) := by
    rw [mellinSinSlope, dslope_of_ne _ hu, slope_def_field, hk0, sub_zero]
  dsimp [mellinKernelNum]
  rw [hyperBesselMellinKernel_apply, hslope, div_div_eq_mul_div]
  have hsub : u - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hu
  calc ((Real.pi : ℂ) * (u - (k : ℂ)) / Complex.sin ((Real.pi : ℂ) * u)) *
        (Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ *
        (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)) / (u - (k : ℂ))
      = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)) *
          (Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ *
          (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)) *
          ((u - (k : ℂ)) / (u - (k : ℂ))) := by ring
    _ = _ := by rw [div_self hsub, mul_one]

private lemma continuousAt_hyperBesselMellinKernel {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {u : ℂ} (hsin_ne : Complex.sin ((Real.pi : ℂ) * u) ≠ 0) :
    ContinuousAt (hyperBesselMellinKernel σ x) u := by
  have h1 : ContinuousAt (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) u :=
    continuousAt_const.div
      (Complex.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id))
      hsin_ne
  have h2 : ContinuousAt (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) u :=
    (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp
      (continuousAt_id.add continuousAt_const)
  have h3 : ContinuousAt
      (fun z : ℂ ↦ ∏ j : Fin m, (Complex.Gamma ((σ j : ℂ) + 1 + z))⁻¹) u :=
    tendsto_finsetProd Finset.univ fun j _ ↦
      (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp
        (continuousAt_const.add continuousAt_id)
  have hpos : 0 < x / ((m : ℝ) + 1) := div_pos hx (by positivity)
  have h4 : ContinuousAt
      (fun z : ℂ ↦ ((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * z)) u :=
    (continuousAt_const.mul continuousAt_id).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
  have heq : hyperBesselMellinKernel σ x = fun z : ℂ ↦
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
        ((Complex.Gamma (z + 1))⁻¹ * ∏ j : Fin m, (Complex.Gamma ((σ j : ℂ) + 1 + z))⁻¹) *
        (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * z)) := by
    ext z; rw [hyperBesselMellinKernel_apply, mul_inv, ← Finset.prod_inv_distrib]
  rw [heq]
  exact ((h1.mul (h2.mul h3)).mul h4)

private lemma continuous_hyperBesselMellinKernel_horizontal {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {S : ℝ} (hS : S ≠ 0) :
    Continuous (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_hyperBesselMellinKernel σ hx
      (sin_pi_mul_ne_zero_of_im_ne_zero (by simpa using hS))).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (s : ℂ) + (S : ℂ) * Complex.I).continuousAt

private lemma continuous_hyperBesselMellinKernel_vertical {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : ∀ n : ℤ, c ≠ n) :
    Continuous (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_hyperBesselMellinKernel σ hx
      (sin_pi_mul_ne_zero_of_re_not_int (by simpa using hc))).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (c : ℂ) + (s : ℂ) * Complex.I).continuousAt

/-- Horizontal interval integrability of `hyperBesselMellinKernel` along `t + S * I` for `S ≠ 0`
and `0 < x`. -/
theorem intervalIntegrable_hyperBesselMellinKernel_horizontal {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {S : ℝ} (hS : S ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I))
      volume a b :=
  (continuous_hyperBesselMellinKernel_horizontal σ hx hS).intervalIntegrable a b

/-- Vertical interval integrability of `hyperBesselMellinKernel` along `c + t * I` for
non-integer `c` and `0 < x`. -/
theorem intervalIntegrable_hyperBesselMellinKernel_vertical {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : ∀ n : ℤ, c ≠ n) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I))
      volume a b :=
  (continuous_hyperBesselMellinKernel_vertical σ hx hc).intervalIntegrable a b

/-- Single-pole rectangular Cauchy residue step for `hyperBesselMellinKernel` around `u = k : ℕ`
on `[c₁, c₂] × [-S, S]` (`k - 1 < c₁ < k < c₂ < k + 1`, `0 < S`, `0 < x`). -/
theorem integral_boundary_rect_hyperBesselMellinKernel_step {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {c₁ c₂ S : ℝ}
    (hc₁ : c₁ ∈ Set.Ioo ((k : ℝ) - 1) (k : ℝ))
    (hc₂ : c₂ ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) (hS : 0 < S) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ((∫ t in c₁..c₂, hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) -
        (∫ t in c₁..c₂, hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-S)..S,
          hyperBesselMellinKernel σ x ((c₂ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-S)..S,
          hyperBesselMellinKernel σ x ((c₁ : ℂ) + (t : ℂ) * Complex.I))) =
      (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
        ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k)) := by
  let U_k : Set ℂ := {u : ℂ | (k : ℝ) - 1 < u.re ∧ u.re < (k : ℝ) + 1}
  let r_k : ℂ := (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
    ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k))
  let Q : ℂ → ℂ := dslope (mellinKernelNum σ x k) (k : ℂ)
  have hU_open : IsOpen U_k :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hk_mem : (k : ℂ) ∈ U_k := by
    simp only [U_k, Set.mem_ofPred_eq, Complex.natCast_re]
    constructor <;> linarith
  have hQ_diff : DifferentiableOn ℂ Q U_k :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds hk_mem)).mpr
      (mellinKernelNum_differentiableOn σ hx k)
  have hQ_eq {u : ℂ} (hu : u ≠ (k : ℂ)) :
      Q u = hyperBesselMellinKernel σ x u - r_k * (u - (k : ℂ))⁻¹ := by
    rw [show Q u = (mellinKernelNum σ x k u - mellinKernelNum σ x k (k : ℂ)) / (u - (k : ℂ)) from
        (dslope_of_ne _ hu).trans (slope_def_field _ _ _),
      sub_div, mellinKernelNum_div_eq σ x k hu, mellinKernelNum_at_nat, div_eq_mul_inv]
  have hrect_zero :
      (∫ t in c₁..c₂, Q ((t : ℂ) + (-S : ℝ) * Complex.I)) -
        (∫ t in c₁..c₂, Q ((t : ℂ) + (S : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-S)..S, Q ((c₂ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-S)..S, Q ((c₁ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    let z : ℂ := (c₁ : ℂ) + (-S : ℝ) * Complex.I
    let w : ℂ := (c₂ : ℂ) + (S : ℝ) * Complex.I
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U_k := by
      rintro u ⟨hure, _⟩
      have hzr : z.re = c₁ := by simp [z]
      have hwr : w.re = c₂ := by simp [w]
      rw [hzr, hwr, Set.uIcc_of_le (by linarith [hc₁.2, hc₂.1])] at hure
      exact ⟨by linarith [hure.1, hc₁.1], by linarith [hure.2, hc₂.2]⟩
    simpa [z, w, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn Q z w (hQ_diff.mono hsub)
  have hc₁_nint : ∀ n : ℤ, c₁ ≠ n := fun n hn ↦ by
    have h1 : (k : ℤ) - 1 < n := by
      exact_mod_cast (by simpa [hn] using hc₁.1 : ((k : ℤ) : ℝ) - 1 < n)
    have h2 : n < (k : ℤ) := by exact_mod_cast (by simpa [hn] using hc₁.2 : (n : ℝ) < (k : ℤ))
    omega
  have hc₂_nint : ∀ n : ℤ, c₂ ≠ n := fun n hn ↦ by
    have h1 : (k : ℤ) < n := by exact_mod_cast (by simpa [hn] using hc₂.1 : ((k : ℤ) : ℝ) < n)
    have h2 : n < (k : ℤ) + 1 := by
      exact_mod_cast (by simpa [hn] using hc₂.2 : (n : ℝ) < (k : ℤ) + 1)
    omega
  have hH_split (y : ℝ) (hy : y ≠ 0) :
      (∫ t in c₁..c₂, Q ((t : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ t in c₁..c₂, hyperBesselMellinKernel σ x ((t : ℂ) + (y : ℂ) * Complex.I)) -
          r_k * (∫ t in c₁..c₂, ((t : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹) := by
    have hi1 := intervalIntegrable_hyperBesselMellinKernel_horizontal σ hx hy c₁ c₂
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ r_k * ((t : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹) volume c₁ c₂ :=
      (continuousOn_of_forall_continuousAt fun t _ ↦ ContinuousAt.mul continuousAt_const
        (ContinuousAt.inv₀ (by fun_prop) fun h0 ↦
          hy (by simpa using congrArg Complex.im h0))).intervalIntegrable
    have hne (t : ℝ) : (t : ℂ) + (y : ℂ) * Complex.I ≠ (k : ℂ) :=
      fun h0 ↦ hy (by simpa using congrArg Complex.im h0)
    rw [intervalIntegral.integral_congr (fun t _ ↦ hQ_eq (hne t)),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hV_split (c : ℝ) (hc_nint : ∀ n : ℤ, c ≠ n) (hck : c ≠ (k : ℝ)) :
      (∫ t in (-S)..S, Q ((c : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in (-S)..S, hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)) -
          r_k * (∫ t in (-S)..S, ((c : ℂ) + (t : ℂ) * Complex.I - (k : ℂ))⁻¹) := by
    have hi1 := intervalIntegrable_hyperBesselMellinKernel_vertical σ hx hc_nint (-S) S
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ r_k * ((c : ℂ) + (t : ℂ) * Complex.I - (k : ℂ))⁻¹) volume (-S) S :=
      (continuousOn_of_forall_continuousAt fun t _ ↦ ContinuousAt.mul continuousAt_const
        (ContinuousAt.inv₀ (by fun_prop) fun h0 ↦
          hck (sub_eq_zero.mp (by simpa using congrArg Complex.re h0)))).intervalIntegrable
    have hne (t : ℝ) : (c : ℂ) + (t : ℂ) * Complex.I ≠ (k : ℂ) :=
      fun h0 ↦ hck (by simpa using congrArg Complex.re h0)
    rw [intervalIntegral.integral_congr (fun t _ ↦ hQ_eq (hne t)),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  rw [hH_split (-S) (neg_ne_zero.mpr hS.ne'), hH_split S hS.ne',
    hV_split c₂ hc₂_nint hc₂.1.ne', hV_split c₁ hc₁_nint hc₁.2.ne] at hrect_zero
  have h2pi := integral_boundary_rect_inv_sub_nat hc₁.2 hc₂.1 hS
  have hsub_rew :
      (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) + ((-S : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I) := by
    ext t; congr 2; push_cast; ring
  rw [hsub_rew] at hrect_zero
  have hmain :
      (∫ t in c₁..c₂, hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) -
        (∫ t in c₁..c₂, hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-S)..S,
          hyperBesselMellinKernel σ x ((c₂ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-S)..S,
          hyperBesselMellinKernel σ x ((c₁ : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi * Complex.I) * r_k := by
    linear_combination hrect_zero + r_k * h2pi
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hmain, inv_mul_cancel_left₀ h2piI]

/-- Telescoping Cauchy rectangle boundary integral across `k = 0, ..., N` from `c ∈ (-1, 0)` to
`N + 1 / 2`. -/
theorem integral_boundary_rect_hyperBesselMellinKernel_telescope {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {c S : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 0) (hS : 0 < S) (N : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ((∫ t in c..((N : ℝ) + 1 / 2),
          hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) -
        (∫ t in c..((N : ℝ) + 1 / 2),
          hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-S)..S,
          hyperBesselMellinKernel σ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-S)..S,
          hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I))) =
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
          ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k)) := by
  induction N with
  | zero =>
    simpa using integral_boundary_rect_hyperBesselMellinKernel_step σ hx 0
      (c₁ := c) (c₂ := (0 : ℝ) + 1 / 2) (by simpa using hc) (by constructor <;> norm_num) hS
  | succ N ih =>
    have hstep := integral_boundary_rect_hyperBesselMellinKernel_step σ hx (N + 1)
      (c₁ := (N : ℝ) + 1 / 2) (c₂ := ((N + 1 : ℕ) : ℝ) + 1 / 2)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ hS
    have hcont_m : Continuous
        (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) := by
      refine (continuous_hyperBesselMellinKernel_horizontal σ hx (neg_ne_zero.mpr hS.ne')).congr
        fun t ↦ ?_
      have hneg : (t : ℂ) + ((-S : ℝ) : ℂ) * Complex.I = (t : ℂ) - (S : ℂ) * Complex.I := by
        push_cast; ring
      rw [hneg]
    have hm_add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_m.intervalIntegrable c ((N : ℝ) + 1 / 2))
      (hcont_m.intervalIntegrable ((N : ℝ) + 1 / 2) (((N + 1 : ℕ) : ℝ) + 1 / 2))
    have hp_add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (intervalIntegrable_hyperBesselMellinKernel_horizontal σ hx hS.ne' c ((N : ℝ) + 1 / 2))
      (intervalIntegrable_hyperBesselMellinKernel_horizontal σ hx hS.ne'
        ((N : ℝ) + 1 / 2) (((N + 1 : ℕ) : ℝ) + 1 / 2))
    rw [Finset.sum_range_succ, ← ih, ← hstep, ← hm_add, ← hp_add]
    ring

private lemma norm_sin_pi_mul_nat_add_half (N : ℕ) (t : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ =
      Real.cosh (Real.pi * t) := by
  have hsq : ‖Complex.sin
      ((Real.pi : ℂ) * ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 =
      Real.cosh (Real.pi * t) ^ 2 := by
    rw [sq_norm_sin_pi_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hsin_eq : Real.sin (Real.pi * ((N : ℝ) + 1 / 2)) ^ 2 = 1 := by
      rw [mul_add, ← mul_div_assoc, mul_one, Real.sin_add_pi_div_two, mul_comm Real.pi N,
        Real.cos_nat_mul_pi, ← pow_mul, mul_comm N 2, pow_mul, neg_one_sq, one_pow]
    rw [hsin_eq]
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp hsq

/-- Vanishing of the right vertical segment `∫ t in (-S)..S, K(N + 1 / 2 + t * I)` as `N → ∞`. -/
theorem tendsto_rightVerticalIntegral_hyperBesselMellinKernel {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun N : ℕ ↦
      ∫ t in (-S)..S,
        hyperBesselMellinKernel σ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  let Kσ : ℕ := 1 + Finset.univ.sup fun j : Fin m ↦ ⌈1 - (σ j + 3 / 2)⌉₊
  let κ : ℝ := (m : ℝ) + 1
  have hκ_pos : 0 < κ := by positivity
  let r : ℝ := x / κ
  have hr_pos : 0 < r := div_pos hx hκ_pos
  let f_bd : ℝ → ℝ := fun t : ℝ ↦
    Real.pi * ‖(Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ *
      ∏ j : Fin m, ‖(Complex.Gamma (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I))⁻¹‖
  have hf_cont : Continuous f_bd :=
    (continuous_const.mul ((Complex.differentiable_one_div_Gamma.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm)).mul
      (continuous_finsetProd _ fun j _ ↦ (Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm)
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf_cont.continuousOn (s := Icc (-S) S))
  let M₀ : ℝ := max M 0
  let C₀ : ℝ := (2 * S) * M₀ * r ^ (κ / 2)
  have hbound : Tendsto (fun N : ℕ ↦ C₀ * ((r ^ κ) ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop (r ^ κ)).const_mul C₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop Kσ] with N hNK
  have hpt : ∀ t ∈ Icc (-S) S,
      ‖hyperBesselMellinKernel σ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M₀ * r ^ (κ / 2) * ((r ^ κ) ^ N / (N.factorial : ℝ)) := by
    intro t ht
    let u : ℂ := (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hsin_ge : (1 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
      rw [show u = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I from rfl,
        norm_sin_pi_mul_nat_add_half]
      exact Real.one_le_cosh (Real.pi * t)
    have hsin_bd : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi := by
      rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
      exact div_le_self Real.pi_pos.le hsin_ge
    have hu1_eq : u + 1 = (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (N : ℂ) := by
      dsimp [u]; push_cast; ring
    have hG0 : ‖(Complex.Gamma (u + 1))⁻¹‖ ≤
        ‖(Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ / (N.factorial : ℝ) := by
      rw [hu1_eq]; exact Complex.norm_inv_Gamma_add_natCast_le (by norm_num) N
    have hGj : ∀ j : Fin m,
        ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
          ‖(Complex.Gamma (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ := by
      intro j
      have hre : 1 ≤ (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
        have hsup : ⌈1 - (σ j + 3 / 2)⌉₊ ≤ Finset.univ.sup fun i : Fin m ↦ ⌈1 - (σ i + 3 / 2)⌉₊ :=
          Finset.le_sup (f := fun i : Fin m ↦ ⌈1 - (σ i + 3 / 2)⌉₊) (Finset.mem_univ j)
        have hceil : 1 - (σ j + 3 / 2) ≤ (Kσ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hsup.trans (Nat.le_add_left _ 1))
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        linarith
      have hueq : (σ j : ℂ) + 1 + u =
          (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + ((N - Kσ : ℕ) : ℂ) := by
        dsimp [u]; rw [Nat.cast_sub hNK]; push_cast; ring
      rw [hueq]
      exact (Complex.norm_inv_Gamma_add_natCast_le hre (N - Kσ)).trans
        (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos (N - Kσ)))
    have hGprod : ‖(Complex.Gamma (u + 1) *
        ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
        (‖(Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ *
          ∏ j : Fin m, ‖(Complex.Gamma (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I))⁻¹‖) / (N.factorial : ℝ) := by
      rw [mul_inv, ← Finset.prod_inv_distrib, norm_mul, Complex.norm_prod]
      have hprod_le : ∏ j : Fin m, ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
          ∏ j : Fin m, ‖(Complex.Gamma (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I))⁻¹‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hGj j
      exact (mul_le_mul hG0 hprod_le (by positivity) (by positivity)).trans_eq
        (div_mul_eq_mul_div _ _ _)
    have hpow : ‖((r : ℂ) ^ (((m : ℂ) + 1) * u))‖ = r ^ (κ / 2) * (r ^ κ) ^ N := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]
      have hre_exp : (((m : ℂ) + 1) * u).re = κ * (N : ℝ) + κ / 2 := by
        dsimp [u, κ]; simp; ring
      rw [hre_exp, Real.rpow_add hr_pos, Real.rpow_mul hr_pos.le, Real.rpow_natCast, mul_comm]
    have hf_le : f_bd t ≤ M₀ :=
      (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM t ht)).trans (le_max_left _ _)
    have hrpow_nn : 0 ≤ r ^ (κ / 2) * ((r ^ κ) ^ N / (N.factorial : ℝ)) := by positivity
    rw [hyperBesselMellinKernel_apply, norm_mul, norm_mul, hpow]
    calc ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)‖ *
          ‖(Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ *
          (r ^ (κ / 2) * (r ^ κ) ^ N)
        ≤ Real.pi * ((‖(Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ *
            ∏ j : Fin m, ‖(Complex.Gamma (((σ j + 3 / 2 + (Kσ : ℝ) : ℝ) : ℂ) +
              (t : ℂ) * Complex.I))⁻¹‖) / (N.factorial : ℝ)) *
            (r ^ (κ / 2) * (r ^ κ) ^ N) := by gcongr
      _ = f_bd t * (r ^ (κ / 2) * ((r ^ κ) ^ N / (N.factorial : ℝ))) := by
          dsimp [f_bd]; ring
      _ ≤ M₀ * r ^ (κ / 2) * ((r ^ κ) ^ N / (N.factorial : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_right hf_le hrpow_nn]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S)
    (f := fun t : ℝ ↦ hyperBesselMellinKernel σ x
      ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    (C := M₀ * r ^ (κ / 2) * ((r ^ κ) ^ N / (N.factorial : ℝ))) fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht; exact hpt t (Ioc_subset_Icc_self ht)
  refine hint.trans_eq ?_
  rw [show S - (-S) = 2 * S by ring, abs_of_pos (by positivity : 0 < 2 * S)]
  dsimp [C₀]; ring

private lemma log_norm_Gamma_stirling_ge {w : ℂ} (hw : 1 ≤ w.re) :
    (w.re - 1 / 2) * Real.log ‖w‖ - (Real.pi / 2) * |w.im| - w.re - 2 ≤
      Real.log ‖Complex.Gamma w‖ := by
  have hw_pos : 0 < w.re := lt_of_lt_of_le zero_lt_one hw
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hnorm1 : 1 ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)]
  have hst := (abs_le.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := Real.pi / 2)
    (by positivity) harg hw_ne).le).1
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  rw [hsin] at hst
  have herr : 1 / (12 * (1 / 2 : ℝ) * ‖w‖) ≤ 2 := by
    rw [show 12 * (1 / 2 : ℝ) * ‖w‖ = 6 * ‖w‖ by ring]
    exact div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
  have hang : w.im * w.arg ≤ (Real.pi / 2) * |w.im| :=
    (le_abs_self _).trans <| (abs_mul w.im w.arg).trans_le <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

private lemma norm_inv_Gamma_le_exp_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ Real.exp ((Real.pi / 2) * |w.im| + w.re + 2) := by
  have hw_pos : 0 < w.re := lt_of_lt_of_le zero_lt_one hw
  have hGw_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw_pos)
  have hlog_nn : 0 ≤ (w.re - 1 / 2) * Real.log ‖w‖ :=
    mul_nonneg (by linarith) (Real.log_nonneg (hw.trans (Complex.re_le_norm w)))
  rw [norm_inv, ← Real.exp_log hGw_pos, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith [log_norm_Gamma_stirling_ge hw])

private lemma norm_inv_Gamma_le_superexp_of_two_le_re {w : ℂ} (hw : 2 ≤ w.re) :
    ‖(Complex.Gamma w)⁻¹‖ ≤
      Real.exp (-(w.re - 1 / 2) * Real.log w.re + (Real.pi / 2) * |w.im| + w.re + 2) := by
  have hw_pos : 0 < w.re := by linarith
  have hGw_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw_pos)
  have hlog_ge : (w.re - 1 / 2) * Real.log w.re ≤ (w.re - 1 / 2) * Real.log ‖w‖ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hw_pos (Complex.re_le_norm w)) (by linarith)
  rw [norm_inv, ← Real.exp_log hGw_pos, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith [log_norm_Gamma_stirling_ge (by linarith : 1 ≤ w.re)])

/-- Horizontal ray integrability of `hyperBesselMellinKernel σ x` on `Set.Ici c` for EVERY
`c : ℝ`, `σ : Fin m → ℝ`, `0 < x`, and `S ≠ 0`. -/
theorem integrableOn_hyperBesselMellinKernel_horizontal {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) (c : ℝ) {S : ℝ} (hS : S ≠ 0) :
    IntegrableOn
      (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I))
      (Set.Ici c) := by
  let κ : ℝ := (m : ℝ) + 1
  have hκ_pos : 0 < κ := by positivity
  let r : ℝ := x / κ
  have hr_pos : 0 < r := div_pos hx hκ_pos
  let A : ℝ := κ * |Real.log r| + (m : ℝ) + 2
  let M_σ : ℝ := ∑ j : Fin m, |σ j|
  let T₁ : ℝ := max c (max 2 (max (Real.exp (A + 2)) (M_σ + 1)))
  have hT₁_ge_c : c ≤ T₁ := le_max_left _ _
  have hT₁_ge_2 : 2 ≤ T₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT₁_ge_exp : Real.exp (A + 2) ≤ T₁ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hT₁_ge_M : M_σ + 1 ≤ T₁ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hint_comp : IntegrableOn
      (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I))
      (Set.Icc c T₁) :=
    (continuous_hyperBesselMellinKernel_horizontal σ hx hS).continuousOn.integrableOn_Icc
  have hsin_pos : 0 < Real.sinh (Real.pi * |S|) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr hS))
  let C_tail : ℝ :=
    (Real.pi / Real.sinh (Real.pi * |S|)) *
      Real.exp ((m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) + ∑ j : Fin m, σ j)
  have htail_bd : ∀ t ∈ Set.Ioi T₁,
      ‖hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)‖ ≤ C_tail * Real.exp (-t) := by
    intro t (ht : T₁ < t)
    have ht_pos : 0 < t := by linarith
    let u : ℂ := (t : ℂ) + (S : ℂ) * Complex.I
    have hsin_bd : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)‖ ≤
        Real.pi / Real.sinh (Real.pi * |S|) := by
      rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hsin_pos
        (by simpa [u] using norm_sin_pi_mul_ge_sinh u)
    have hu1_re : 2 ≤ (u + 1).re := by
      have : (u + 1).re = t + 1 := by simp [u]
      linarith
    have hG0 := norm_inv_Gamma_le_superexp_of_two_le_re hu1_re
    have hu1_re_eq : (u + 1).re = t + 1 := by simp [u]
    have hu1_im_eq : |(u + 1).im| = |S| := by simp [u]
    rw [hu1_re_eq, hu1_im_eq] at hG0
    have hGj : ∀ j : Fin m,
        ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
          Real.exp ((Real.pi / 2) * |S| + (σ j + 1 + t) + 2) := by
      intro j
      have hj_le : -σ j ≤ M_σ := (neg_le_abs _).trans
        (Finset.single_le_sum (f := fun i : Fin m ↦ |σ i|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j))
      have hre : 1 ≤ ((σ j : ℂ) + 1 + u).re := by
        have : ((σ j : ℂ) + 1 + u).re = σ j + 1 + t := by simp [u]
        linarith
      simpa [u] using norm_inv_Gamma_le_exp_of_one_le_re hre
    have hGprod_exp :
        ‖(Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
          Real.exp (-(t + 1 / 2) * Real.log (t + 1) +
            (m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) + (m + 1 : ℝ) * t +
            ∑ j : Fin m, σ j) := by
      rw [mul_inv, ← Finset.prod_inv_distrib, norm_mul, Complex.norm_prod]
      have hprod_le : ∏ j : Fin m, ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
          Real.exp (∑ j : Fin m, ((Real.pi / 2) * |S| + (σ j + 1 + t) + 2)) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hGj j
      have hmul_le := (mul_le_mul hG0 hprod_le (by positivity) (by positivity)).trans_eq
        (Real.exp_add _ _).symm
      refine hmul_le.trans (Real.exp_le_exp.mpr ?_)
      have hsum_eq : ∑ j : Fin m, ((Real.pi / 2) * |S| + (σ j + 1 + t) + 2) =
          (m : ℝ) * ((Real.pi / 2) * |S| + 3) + (m : ℝ) * t + ∑ j : Fin m, σ j := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [hsum_eq]; linarith
    have hpow : ‖((r : ℂ) ^ (((m : ℂ) + 1) * u))‖ ≤ Real.exp (κ * |Real.log r| * t) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, Real.rpow_def_of_pos hr_pos]
      have hre : (((m : ℂ) + 1) * u).re = κ * t := by dsimp [u, κ]; simp
      rw [hre]
      exact Real.exp_le_exp.mpr
        (by nlinarith [le_abs_self (Real.log r), show (0 : ℝ) ≤ κ * t by positivity])
    have hlog_ge : A + 2 ≤ Real.log (t + 1) :=
      (Real.log_exp (A + 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) (by linarith))
    have hhalf : (t + 1 / 2) * Real.log (t + 1) ≥ (A + 2) * t := by
      have hA2_pos : 0 ≤ A + 2 := by dsimp [A]; positivity
      nlinarith
    have hexp_tot :
        -(t + 1 / 2) * Real.log (t + 1) + (m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) +
          (m + 1 : ℝ) * t + ∑ j : Fin m, σ j + κ * |Real.log r| * t ≤
        (m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) + ∑ j : Fin m, σ j - t := by
      have : A * t = κ * |Real.log r| * t + ((m : ℝ) + 2) * t := by dsimp [A]; ring
      linarith
    rw [hyperBesselMellinKernel_apply, norm_mul, norm_mul]
    calc ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)‖ *
          ‖(Complex.Gamma (u + 1) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ *
          ‖((r : ℂ) ^ (((m : ℂ) + 1) * u))‖
        ≤ (Real.pi / Real.sinh (Real.pi * |S|)) *
            Real.exp (-(t + 1 / 2) * Real.log (t + 1) +
              (m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) + (m + 1 : ℝ) * t +
              ∑ j : Fin m, σ j) * Real.exp (κ * |Real.log r| * t) := by gcongr
      _ = (Real.pi / Real.sinh (Real.pi * |S|)) *
            Real.exp (-(t + 1 / 2) * Real.log (t + 1) +
              (m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) + (m + 1 : ℝ) * t +
              ∑ j : Fin m, σ j + κ * |Real.log r| * t) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (Real.pi / Real.sinh (Real.pi * |S|)) *
            Real.exp ((m + 1 : ℝ) * ((Real.pi / 2) * |S| + 3) + ∑ j : Fin m, σ j - t) := by gcongr
      _ = C_tail * Real.exp (-t) := by
          dsimp [C_tail]; rw [sub_eq_add_neg, Real.exp_add]; ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ C_tail * Real.exp (-t)) (Set.Ioi T₁) :=
    ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) T₁).congr_fun
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi).const_mul C_tail
  have hint_tail : IntegrableOn
      (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I))
      (Set.Ioi T₁) :=
    hint_exp.mono' (continuous_hyperBesselMellinKernel_horizontal σ hx hS).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact htail_bd t ht)
  rw [← Set.Icc_union_Ioi_eq_Ici hT₁_ge_c]
  exact hint_comp.union hint_tail

/-- Imaginary part of the vertical integral `∫ t in (-S)..S, K(c + t * I)` vanishes for real `σ`
and `0 < x` by Schwarz reflection symmetry. -/
theorem im_verticalIntegral_hyperBesselMellinKernel_eq_zero {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) (c S : ℝ) :
    (∫ t in (-S)..S,
      hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)).im = 0 := by
  let g : ℝ → ℂ := fun t ↦ hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)
  have hconj (t : ℝ) : starRingEnd ℂ (g t) = g (-t) := by
    dsimp [g]
    rw [← Complex.star_def, ← hyperBesselMellinKernel_conj σ hx]
    congr 2; simp
  have hstar_int : starRingEnd ℂ (∫ t in (-S)..S, g t) = ∫ t in (-S)..S, g t := by
    rw [← intervalIntegral.intervalIntegral_conj,
      intervalIntegral.integral_congr fun t _ ↦ hconj t]
    simp [neg_neg]
  exact Complex.conj_eq_iff_im.mp hstar_int

/-! ### 3. Exact U-Contour Representation -/

private lemma integrableOn_hyperBesselMellinKernel_Ioi_neg {m : ℕ} (σ : Fin m → ℝ)
    {x : ℝ} (hx : 0 < x) (c : ℝ) {S : ℝ} (hS : S ≠ 0) :
    IntegrableOn
      (fun t : ℝ ↦ hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I))
      (Set.Ioi c) :=
  ((integrableOn_hyperBesselMellinKernel_horizontal σ hx c
    (neg_ne_zero.mpr hS)).mono_set Ioi_subset_Ici_self).congr_fun
    (fun t _ ↦ by
      rw [show (t : ℂ) - (S : ℂ) * Complex.I = (t : ℂ) + ((-S : ℝ) : ℂ) * Complex.I by
        push_cast; ring])
    measurableSet_Ioi

/-- Exact two-ray complex U-contour representation of the regularized hyper-Bessel function for
any `m : ℕ`, `σ` with `∀ j, -1 < σ j`, `0 < x`, `c ∈ (-1, 0)`, and `0 < S`. -/
theorem regularizedHyperBessel_eq_twoRay_uContour {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : 0 < x) {c S : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 0) (hS : 0 < S) :
    ((∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBessel σ x : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ t in Set.Ioi c, hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) -
          ∫ t in Set.Ioi c, hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) -
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ t in (-S)..S, hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I) := by
  have hσ_nz : ∀ j : Fin m, ∀ k : ℕ, σ j + 1 + (k : ℝ) ≠ 0 :=
    fun j k ↦ by linarith [hσ j, show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hsum := ((hasSum_regularizedHyperBessel hσ_nz x).tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  have htel_eq : (fun N : ℕ ↦
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ k * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ ((m + 1) * k)) /
          ((k.factorial : ℂ) * ∏ j : Fin m, Complex.Gamma ((σ j : ℂ) + 1 + k))) =
      fun N : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ t in c..((N : ℝ) + 1 / 2),
            hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) -
          (∫ t in c..((N : ℝ) + 1 / 2),
            hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) +
          Complex.I * (∫ t in (-S)..S,
            hyperBesselMellinKernel σ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t in (-S)..S,
            hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I))) := by
    ext N; exact (integral_boundary_rect_hyperBesselMellinKernel_telescope σ hx hc hS N).symm
  have hint_pos :=
    (integrableOn_hyperBesselMellinKernel_horizontal σ hx c hS.ne').mono_set Ioi_subset_Ici_self
  have hint_neg := integrableOn_hyperBesselMellinKernel_Ioi_neg σ hx c hS.ne'
  have hb_top : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim_neg := MeasureTheory.intervalIntegral_tendsto_integral_Ioi c hint_neg hb_top
  have hlim_pos := MeasureTheory.intervalIntegral_tendsto_integral_Ioi c hint_pos hb_top
  have hlim_vert := tendsto_rightVerticalIntegral_hyperBesselMellinKernel σ hx hS
  let V : ℂ := Complex.I *
    ∫ t in (-S)..S, hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)
  have hlim_lhs := ((((hlim_neg.sub hlim_pos).add
    (hlim_vert.const_mul Complex.I)).sub (tendsto_const_nhds (x := V))).const_mul
    (2 * Real.pi * Complex.I)⁻¹)
  have heq := tendsto_nhds_unique (hsum.congr (fun N ↦ congrFun htel_eq N)) hlim_lhs
  have hcoeff : (2 * Real.pi * Complex.I : ℂ)⁻¹ * Complex.I = (2 * Real.pi : ℂ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
  dsimp [V] at heq
  rw [heq, mul_zero, add_zero, mul_sub, ← mul_assoc, mul_comm (2 * Real.pi * Complex.I : ℂ)⁻¹ _,
    ← hcoeff]

/-- **Exact U-contour representation** of the regularized hyper-Bessel function:
for any `m : ℕ`, `σ` with `∀ j, -1 < σ j`, `0 < x`, `c ∈ (-1, 0)`, and `0 < S`,
`((∏ j, Γ(σ j + 1))⁻¹ * normHyperBessel σ x : ℂ) =
  -(π⁻¹ * ∫ t > c, Im (hyperBesselMellinKernel σ x (t + S * I))) -
  (2π)⁻¹ * ∫ t in (-S)..S, hyperBesselMellinKernel σ x (c + t * I)`. -/
theorem regularizedHyperBessel_eq_uContour {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : 0 < x) {c S : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 0) (hS : 0 < S) :
    ((∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBessel σ x : ℂ) =
      -((Real.pi : ℂ)⁻¹ *
        ((∫ t in Set.Ioi c,
          (hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)).im : ℝ) : ℂ)) -
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ t in (-S)..S, hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rw [regularizedHyperBessel_eq_twoRay_uContour hσ hx hc hS]
  have hint_pos :=
    (integrableOn_hyperBesselMellinKernel_horizontal σ hx c hS.ne').mono_set Ioi_subset_Ici_self
  have hint_neg := integrableOn_hyperBesselMellinKernel_Ioi_neg σ hx c hS.ne'
  have hsub_int :
      (∫ t in Set.Ioi c, hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I)) -
        (∫ t in Set.Ioi c, hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) =
      (-2 : ℂ) * Complex.I *
        ((∫ t in Set.Ioi c,
          (hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)).im : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_sub hint_neg hint_pos]
    have hsub_star (z : ℂ) : starRingEnd ℂ z - z = (-2 : ℂ) * Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp; ring
    have hpt : (fun t : ℝ ↦
        hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I) -
          hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) =
        fun t : ℝ ↦ (-2 : ℂ) * Complex.I *
          ((hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)).im : ℂ) := by
      ext t
      have hconj : hyperBesselMellinKernel σ x ((t : ℂ) - (S : ℂ) * Complex.I) =
          starRingEnd ℂ (hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)) := by
        rw [show (t : ℂ) - (S : ℂ) * Complex.I = star ((t : ℂ) + (S : ℂ) * Complex.I) by
          apply Complex.ext <;> simp, hyperBesselMellinKernel_conj σ hx, Complex.star_def]
      rw [hconj, hsub_star]
    rw [hpt, MeasureTheory.integral_const_mul, _root_.integral_complex_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hsub_int, ← mul_assoc]
  congr 1
  field_simp [hpi, Complex.I_ne_zero]

/-- Real-valued U-contour identity obtained by taking real parts of
`Hypergeometric.regularizedHyperBessel_eq_uContour`. -/
theorem real_regularizedHyperBessel_eq_uContour {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : 0 < x) {c S : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 0) (hS : 0 < S) :
    (∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBessel σ x =
      -(Real.pi⁻¹ *
          ∫ t in Set.Ioi c,
            (hyperBesselMellinKernel σ x ((t : ℂ) + (S : ℂ) * Complex.I)).im) -
        (2 * Real.pi)⁻¹ *
          (∫ t in (-S)..S,
            hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)).re := by
  have hre := congrArg Complex.re (regularizedHyperBessel_eq_uContour hσ hx hc hS)
  have hre_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.sub_re, Complex.neg_re,
    show (Real.pi : ℂ)⁻¹ = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re,
    show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl, hre_mul] at hre
  exact hre

/-! ### 4. Vertical-Segment Exponential Suppression for `m ≥ 2` (`κ = m + 1 ≥ 3`) -/

/-- Trigonometric inequality `sin θ * (π / 2 - θ) < cos θ` on `(0, π / 2)`. -/
theorem sin_mul_pi_div_two_sub_lt_cos {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    Real.sin θ * (Real.pi / 2 - θ) < Real.cos θ := by
  let psi : ℝ := Real.pi / 2 - θ
  have hpsi0 : 0 < psi := sub_pos.mpr hθπ
  have hpsiπ : psi < Real.pi / 2 := by dsimp [psi]; linarith
  have htan := Real.lt_tan hpsi0 hpsiπ
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, show Real.sin psi = Real.cos θ from Real.sin_pi_div_two_sub θ,
    show Real.cos psi = Real.sin θ from Real.cos_pi_div_two_sub θ, lt_div_iff₀ hsin_θ] at htan
  simpa [psi, mul_comm] using htan

/-- Specialization of `Hypergeometric.sin_mul_pi_div_two_sub_lt_cos` at `θ = π / κ` for `κ ≥ 3`. -/
theorem sin_pi_div_mul_pi_div_two_sub_lt_cos {κ : ℝ} (hκ : 3 ≤ κ) :
    Real.sin (Real.pi / κ) * (Real.pi / 2 - Real.pi / κ) < Real.cos (Real.pi / κ) :=
  sin_mul_pi_div_two_sub_lt_cos (div_pos Real.pi_pos (by linarith))
    (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))

private lemma norm_pi_div_sin_pi_mul_add_le {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 0) :
    ∃ C > 0, ∀ t : ℝ,
      ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * Real.exp (-Real.pi * |t|) := by
  have hsin_c_pos : 0 < |Real.sin (Real.pi * c)| :=
    abs_pos.mpr (ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg Real.pi_pos hc.2) (by nlinarith [Real.pi_pos, hc.1])))
  let C : ℝ := max (3 * Real.pi) (Real.pi * Real.exp Real.pi / |Real.sin (Real.pi * c)|)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ↦ ?_⟩
  rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
  rcases le_or_gt |t| 1 with ht | ht
  · have hsin_ge := norm_sin_pi_mul_ge_abs_sin ((c : ℂ) + (t : ℂ) * Complex.I)
    rw [show ((c : ℂ) + (t : ℂ) * Complex.I).re = c by simp] at hsin_ge
    have hexp_ge : (1 : ℝ) ≤ Real.exp Real.pi * Real.exp (-Real.pi * |t|) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ Real.pi / |Real.sin (Real.pi * c)| :=
          div_le_div_of_nonneg_left Real.pi_pos.le hsin_c_pos hsin_ge
      _ ≤ (Real.pi / |Real.sin (Real.pi * c)|) * (Real.exp Real.pi * Real.exp (-Real.pi * |t|)) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = (Real.pi * Real.exp Real.pi / |Real.sin (Real.pi * c)|) * Real.exp (-Real.pi * |t|) := by
          ring
      _ ≤ C * Real.exp (-Real.pi * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hy : 1 ≤ Real.pi * |t| := by nlinarith [Real.two_le_pi]
    have hexp2 : 3 ≤ Real.exp (2 * (Real.pi * |t|)) :=
      calc (3 : ℝ) = 2 + 1 := by norm_num
        _ ≤ Real.exp 2 := Real.add_one_le_exp 2
        _ ≤ Real.exp (2 * (Real.pi * |t|)) := Real.exp_le_exp.mpr (by linarith)
    have hsinh_ge : Real.exp (Real.pi * |t|) / 3 ≤ Real.sinh (Real.pi * |t|) := by
      rw [Real.sinh_eq]
      have hneg : Real.exp (-(Real.pi * |t|)) ≤ Real.exp (Real.pi * |t|) / 3 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        calc 1 * 3 = 3 := one_mul 3
          _ ≤ Real.exp (2 * (Real.pi * |t|)) := hexp2
          _ = Real.exp (Real.pi * |t|) * Real.exp (Real.pi * |t|) := by rw [← Real.exp_add]; ring_nf
      linarith
    have hsin_ge : Real.exp (Real.pi * |t|) / 3 ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ :=
      hsinh_ge.trans (by simpa using norm_sin_pi_mul_ge_sinh ((c : ℂ) + (t : ℂ) * Complex.I))
    calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ Real.pi / (Real.exp (Real.pi * |t|) / 3) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin_ge
      _ = (3 * Real.pi) * Real.exp (-Real.pi * |t|) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring
      _ ≤ C * Real.exp (-Real.pi * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma norm_inv_Gamma_add_mul_I_le {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ max 1 a, ∀ t : ℝ, |t| ≤ x →
      ‖(Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
        C * x ^ B * Real.exp ((Real.pi / 2) * |t|) := by
  let B : ℝ := max 0 (1 / 2 - a)
  let K₀ : ℝ := max ((1 / 2 - a) * Real.log 2) ((1 / 2 - a) * Real.log a)
  let C : ℝ := Real.exp (K₀ + a + 2 / a)
  refine ⟨C, Real.exp_pos _, B, le_max_left _ _, fun x hx t ht ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 a).trans hx
  let w : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = a := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hw_pos : 0 < w.re := by rwa [hw_re]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hGw_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw_pos)
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)]
  have hst := (abs_le.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := Real.pi / 2)
    (by positivity) harg hw_ne).le).1
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  rw [hsin, hw_re, hw_im] at hst
  have hnorm_ge : a ≤ ‖w‖ := by simpa [hw_re] using Complex.re_le_norm w
  have hnorm_le : ‖w‖ ≤ 2 * x := by
    have h1 : ‖w‖ ≤ |a| + |t| :=
      (Complex.norm_le_abs_re_add_abs_im w).trans_eq (by rw [hw_re, hw_im])
    rw [abs_of_pos ha] at h1
    linarith [(le_max_right 1 a).trans hx]
  have herr : 1 / (12 * (1 / 2 : ℝ) * ‖w‖) ≤ 2 / a := by
    rw [show 12 * (1 / 2 : ℝ) * ‖w‖ = 6 * ‖w‖ by ring]
    exact div_le_div₀ zero_le_two (by norm_num) ha (by linarith)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
  have hang : t * w.arg ≤ (Real.pi / 2) * |t| :=
    (le_abs_self _).trans <| (abs_mul t w.arg).trans_le <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hlog_bd : (1 / 2 - a) * Real.log ‖w‖ ≤ K₀ + B * Real.log x := by
    rcases le_or_gt 0 (1 / 2 - a) with hb | hb
    · have hB : B = 1 / 2 - a := max_eq_right hb
      have hlog_le : Real.log ‖w‖ ≤ Real.log 2 + Real.log x := by
        have h := Real.log_le_log (lt_of_lt_of_le ha hnorm_ge) hnorm_le
        rwa [Real.log_mul two_ne_zero (by linarith : x ≠ 0)] at h
      have hK₀ : (1 / 2 - a) * Real.log 2 ≤ K₀ := le_max_left _ _
      calc (1 / 2 - a) * Real.log ‖w‖
          ≤ (1 / 2 - a) * (Real.log 2 + Real.log x) := mul_le_mul_of_nonneg_left hlog_le hb
        _ = (1 / 2 - a) * Real.log 2 + B * Real.log x := by rw [hB]; ring
        _ ≤ K₀ + B * Real.log x := by linarith
    · have hB : B = 0 := max_eq_left hb.le
      have hK₀ : (1 / 2 - a) * Real.log a ≤ K₀ := le_max_right _ _
      calc (1 / 2 - a) * Real.log ‖w‖
          ≤ (1 / 2 - a) * Real.log a :=
            mul_le_mul_of_nonpos_left (Real.log_le_log ha hnorm_ge) hb.le
        _ = (1 / 2 - a) * Real.log a + B * Real.log x := by rw [hB, zero_mul, add_zero]
        _ ≤ K₀ + B * Real.log x := by linarith
  have hneg_log : -Real.log ‖Complex.Gamma w‖ ≤
      K₀ + a + 2 / a + B * Real.log x + (Real.pi / 2) * |t| := by linarith
  rw [norm_inv, ← Real.exp_log hGw_pos, ← Real.exp_neg]
  calc Real.exp (-Real.log ‖Complex.Gamma w‖)
      ≤ Real.exp (K₀ + a + 2 / a + B * Real.log x + (Real.pi / 2) * |t|) :=
        Real.exp_le_exp.mpr hneg_log
    _ = C * x ^ B * Real.exp ((Real.pi / 2) * |t|) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < x), Real.exp_add, Real.exp_add,
          mul_comm (Real.log x)]

/-- Exponential suppression of the vertical contour segment `(2π)⁻¹ ∫_{-S}^S K(c + t I) dt`
for `m ≥ 2` (`κ = m + 1 ≥ 3`) at `S = (x / κ) * sin(π / κ)` and any `c ∈ (-1, 0)` satisfying
`∀ j, 0 < σ j + 1 + c`. -/
theorem norm_verticalIntegral_hyperBesselMellinKernel_le_of_pos {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 0)
    (hcσ : ∀ j : Fin m, 0 < σ j + 1 + c) :
    let κ : ℝ := (m : ℝ) + 1
    let η : ℝ :=
      Real.cos (Real.pi / κ) - Real.sin (Real.pi / κ) * (Real.pi / 2 - Real.pi / κ)
    0 < η ∧ ∃ x₀ ≥ 1, ∃ C > 0, ∃ A : ℝ, ∀ x ≥ x₀,
      ‖(2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (-((x / κ) * Real.sin (Real.pi / κ)))..((x / κ) * Real.sin (Real.pi / κ)),
          hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * x ^ A * Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
  intro κ η
  have hκ3 : 3 ≤ κ := by dsimp [κ]; exact_mod_cast (by omega : 3 ≤ m + 1)
  have hκ_pos : 0 < κ := by linarith
  have hη : 0 < η := sub_pos.mpr (sin_pi_div_mul_pi_div_two_sub_lt_cos hκ3)
  have hs₀_le : Real.sin (Real.pi / κ) ≤ 1 := Real.sin_le_one _
  have hs₀_nn : 0 ≤ Real.sin (Real.pi / κ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (div_pos Real.pi_pos hκ_pos).le (div_le_self Real.pi_pos.le (by linarith))
  obtain ⟨C_sin, hC_sin, hsin_bd⟩ := norm_pi_div_sin_pi_mul_add_le hc
  obtain ⟨C₀, hC₀, B₀, _, hG0_bd⟩ := norm_inv_Gamma_add_mul_I_le (a := 1 + c) (by linarith [hc.1])
  let Cj : Fin m → ℝ := fun j ↦ (norm_inv_Gamma_add_mul_I_le (hcσ j)).choose
  have hCj_pos : ∀ j : Fin m, 0 < Cj j :=
    fun j ↦ (norm_inv_Gamma_add_mul_I_le (hcσ j)).choose_spec.1
  let Bj : Fin m → ℝ := fun j ↦ (norm_inv_Gamma_add_mul_I_le (hcσ j)).choose_spec.2.choose
  have hGj_bd : ∀ j : Fin m, ∀ x ≥ max 1 (σ j + 1 + c), ∀ t : ℝ, |t| ≤ x →
      ‖(Complex.Gamma (((σ j + 1 + c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
        Cj j * x ^ Bj j * Real.exp ((Real.pi / 2) * |t|) := fun j ↦
    (norm_inv_Gamma_add_mul_I_le (hcσ j)).choose_spec.2.choose_spec.2
  let x₀ : ℝ := max (max 1 (1 + c))
    (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin m ↦ max 1 (σ j + 1 + c))
  have hx₀_ge1 : 1 ≤ x₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  let C : ℝ := Real.pi⁻¹ * C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))
  have hC : 0 < C := by
    have hprod_pos : 0 < ∏ j : Fin m, Cj j := Finset.prod_pos fun j _ ↦ hCj_pos j
    have hκp : 0 < κ ^ (-(κ * c)) := Real.rpow_pos_of_pos hκ_pos _
    positivity
  let A : ℝ := B₀ + (∑ j : Fin m, Bj j) + κ * c + 1
  refine ⟨hη, x₀, hx₀_ge1, C, hC, A, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hx₀_ge1.trans hx
  have hx_pos : 0 < x := by linarith
  let S : ℝ := (x / κ) * Real.sin (Real.pi / κ)
  have hS_nn : 0 ≤ S := mul_nonneg (div_nonneg hx_pos.le hκ_pos.le) hs₀_nn
  have hS_le_x : S ≤ x :=
    (mul_le_mul_of_nonneg_left hs₀_le (div_nonneg hx_pos.le hκ_pos.le)).trans
      ((mul_one _).trans_le (div_le_self hx_pos.le (by linarith)))
  have hx_ge_1c : max 1 (1 + c) ≤ x := le_trans (le_max_left _ _) hx
  have hx_ge_σ : ∀ j : Fin m, max 1 (σ j + 1 + c) ≤ x := fun j ↦
    le_trans (Finset.le_sup' (fun j : Fin m ↦ max 1 (σ j + 1 + c)) (Finset.mem_univ j))
      (le_trans (le_max_right _ _) hx)
  have hpt : ∀ t ∈ Icc (-S) S,
      ‖hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
          x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) *
          Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
    intro t ht
    have htabs : |t| ≤ S := abs_le.mpr ht
    have htx : |t| ≤ x := htabs.trans hS_le_x
    let u : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have h2 : ‖(Complex.Gamma (u + 1))⁻¹‖ ≤ C₀ * x ^ B₀ * Real.exp ((Real.pi / 2) * |t|) := by
      have hu1 : u + 1 = (((1 + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        dsimp [u]; push_cast; ring
      rw [hu1]; exact hG0_bd x hx_ge_1c t htx
    have h3 : ∏ j : Fin m, ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
        (∏ j : Fin m, Cj j) * x ^ (∑ j : Fin m, Bj j) *
          Real.exp ((m : ℝ) * ((Real.pi / 2) * |t|)) := by
      have hprod_le : ∏ j : Fin m, ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖ ≤
          ∏ j : Fin m, (Cj j * x ^ Bj j * Real.exp ((Real.pi / 2) * |t|)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        have huj : (σ j : ℂ) + 1 + u = (((σ j + 1 + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
          dsimp [u]; push_cast; ring
        rw [huj]; exact hGj_bd j x (hx_ge_σ j) t htx
      refine hprod_le.trans_eq ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Real.rpow_sum_of_pos hx_pos, ← Real.exp_nsmul, nsmul_eq_mul]
    have hpow : ‖((x / κ : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)‖ = κ ^ (-(κ * c)) * x ^ (κ * c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx_pos hκ_pos)]
      have hre : (((m : ℂ) + 1) * u).re = κ * c := by dsimp [u, κ]; simp
      rw [hre, Real.div_rpow hx_pos.le hκ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hκ_pos.le,
        mul_comm]
    have hexp_t :
        Real.exp (-Real.pi * |t|) * Real.exp ((Real.pi / 2) * |t|) *
          Real.exp ((m : ℝ) * ((Real.pi / 2) * |t|)) ≤
          Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm1_nn : 0 ≤ ((m : ℝ) - 1) * (Real.pi / 2) := by
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [Real.pi_pos]
      have hS_eq : ((m : ℝ) - 1) * (Real.pi / 2) * S = (Real.cos (Real.pi / κ) - η) * x := by
        have hmκ : (m : ℝ) - 1 = κ - 2 := by dsimp [κ]; ring
        have hκ_ne : κ ≠ 0 := hκ_pos.ne'
        dsimp [η, S]; rw [hmκ]; field_simp [hκ_ne]; ring
      rw [show -Real.pi * |t| + (Real.pi / 2) * |t| + (m : ℝ) * ((Real.pi / 2) * |t|) =
        ((m : ℝ) - 1) * (Real.pi / 2) * |t| by ring]
      exact (mul_le_mul_of_nonneg_left htabs hm1_nn).trans_eq hS_eq
    have h1 := hsin_bd t
    rw [hyperBesselMellinKernel_apply, norm_mul, norm_mul, mul_inv, ← Finset.prod_inv_distrib,
      norm_mul, Complex.norm_prod, hpow]
    calc ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u)‖ *
          (‖(Complex.Gamma (u + 1))⁻¹‖ * ∏ j : Fin m, ‖(Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹‖) *
          (κ ^ (-(κ * c)) * x ^ (κ * c))
        ≤ (C_sin * Real.exp (-Real.pi * |t|)) *
            ((C₀ * x ^ B₀ * Real.exp ((Real.pi / 2) * |t|)) *
              ((∏ j : Fin m, Cj j) * x ^ (∑ j : Fin m, Bj j) *
                Real.exp ((m : ℝ) * ((Real.pi / 2) * |t|)))) *
            (κ ^ (-(κ * c)) * x ^ (κ * c)) := by gcongr
      _ = (C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
            (x ^ B₀ * x ^ (∑ j : Fin m, Bj j) * x ^ (κ * c)) *
            (Real.exp (-Real.pi * |t|) * Real.exp ((Real.pi / 2) * |t|) *
              Real.exp ((m : ℝ) * ((Real.pi / 2) * |t|))) := by ring
      _ = (C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
            x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) *
            (Real.exp (-Real.pi * |t|) * Real.exp ((Real.pi / 2) * |t|) *
              Real.exp ((m : ℝ) * ((Real.pi / 2) * |t|))) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      _ ≤ _ := by
          have h1 : 0 ≤ ∏ j : Fin m, Cj j := Finset.prod_nonneg fun j _ ↦ (hCj_pos j).le
          have h2 : 0 ≤ κ ^ (-(κ * c)) := (Real.rpow_pos_of_pos hκ_pos _).le
          exact mul_le_mul_of_nonneg_left hexp_t (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S)
    (f := fun t : ℝ ↦ hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I))
    (C := (C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
      x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) * Real.exp ((Real.cos (Real.pi / κ) - η) * x))
    fun t ht ↦ by
      rw [uIoc_of_le (by linarith [hS_nn])] at ht
      exact hpt t (Ioc_subset_Icc_self ht)
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_inv, h2pi_norm]
  have hnn : 0 ≤ (C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
      x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) * Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
    have h1 : 0 ≤ ∏ j : Fin m, Cj j := Finset.prod_nonneg fun j _ ↦ (hCj_pos j).le
    have h2 : 0 ≤ κ ^ (-(κ * c)) := (Real.rpow_pos_of_pos hκ_pos _).le
    positivity
  have hlen : |S - (-S)| ≤ 2 * x := by
    rw [show S - (-S) = 2 * S by ring, abs_of_nonneg (mul_nonneg zero_le_two hS_nn)]; linarith
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t in (-S)..S, hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ *
          ((C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
            x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) *
            Real.exp ((Real.cos (Real.pi / κ) - η) * x) * |S - (-S)|) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ *
          ((C_sin * C₀ * (∏ j : Fin m, Cj j) * κ ^ (-(κ * c))) *
            x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) *
            Real.exp ((Real.cos (Real.pi / κ) - η) * x) * (2 * x)) := by gcongr
    _ = C * (x ^ (B₀ + (∑ j : Fin m, Bj j) + κ * c) * x) *
          Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
          dsimp [C]; field_simp [Real.pi_ne_zero]
    _ = C * x ^ A * Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
          rw [← Real.rpow_add_one hx_pos.ne']

/-- Little-o suppression of the vertical contour integral relative to
`x ^ (-m / 2 : ℝ) * Real.exp (x * Real.cos (Real.pi / (m + 1)))` as `x → ∞`, for any
`c ∈ (-1, 0)` satisfying `∀ j, 0 < σ j + 1 + c`. -/
theorem isLittleO_verticalIntegral_hyperBesselMellinKernel_of_pos {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 0)
    (hcσ : ∀ j : Fin m, 0 < σ j + 1 + c) :
    (fun x : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ t in (-((x / ((m : ℝ) + 1)) * Real.sin (Real.pi / ((m : ℝ) + 1))))..
          ((x / ((m : ℝ) + 1)) * Real.sin (Real.pi / ((m : ℝ) + 1))),
        hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I))
      =o[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) := by
  let κ : ℝ := (m : ℝ) + 1
  let η : ℝ := Real.cos (Real.pi / κ) - Real.sin (Real.pi / κ) * (Real.pi / 2 - Real.pi / κ)
  obtain ⟨hη, x₀, hx₀, C, _, A, hle⟩ :=
    norm_verticalIntegral_hyperBesselMellinKernel_le_of_pos hm hc hcσ
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (A + (m : ℝ) / 2) * Real.exp (-η * x)) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A + (m : ℝ) / 2) η hη).const_mul C
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop x₀, eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp hlim).2 ε hε] with x hx hx_pos hε_bd
  have h_eq : C * x ^ A * Real.exp ((Real.cos (Real.pi / κ) - η) * x) =
      (C * x ^ (A + (m : ℝ) / 2) * Real.exp (-η * x)) *
        ‖x ^ (-(m : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / κ))‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    have hrpow : x ^ (A + (m : ℝ) / 2) * x ^ (-(m : ℝ) / 2) = x ^ A := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hexp : Real.exp (-η * x) * Real.exp (x * Real.cos (Real.pi / κ)) =
        Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc C * x ^ A * Real.exp ((Real.cos (Real.pi / κ) - η) * x)
        = C * (x ^ (A + (m : ℝ) / 2) * x ^ (-(m : ℝ) / 2)) *
            (Real.exp (-η * x) * Real.exp (x * Real.cos (Real.pi / κ))) := by rw [hrpow, hexp]
      _ = _ := by ring
  refine (hle x hx).trans ?_
  rw [h_eq]
  exact mul_le_mul_of_nonneg_right hε_bd.le (norm_nonneg _)

private lemma exists_good_abscissa {m : ℕ} (hm : 2 ≤ m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    ∃ c ∈ Set.Ioo (-1 : ℝ) 0, ∀ j : Fin m, 0 < σ j + 1 + c := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let μ_min : ℝ := Finset.univ.inf' hne fun j : Fin m ↦ σ j + 1
  have hμ_pos : 0 < μ_min := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ by linarith [hσ j]
  let c : ℝ := -(1 / 2 : ℝ) * min 1 μ_min
  have h1 : 0 < min 1 μ_min := lt_min zero_lt_one hμ_pos
  have h2 : min 1 μ_min ≤ 1 := min_le_left 1 μ_min
  refine ⟨c, ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩, fun j ↦ ?_⟩
  have hmin : min 1 μ_min ≤ σ j + 1 :=
    (min_le_right 1 μ_min).trans (Finset.inf'_le _ (Finset.mem_univ j))
  dsimp [c]; linarith [hσ j]

/-- Vertical-segment exponential suppression bound for `m ≥ 2` and `∀ j, -1 < σ j`:
there exist `c ∈ (-1, 0)`, `x₀ ≥ 1`, `C > 0`, and `A : ℝ` such that for
`η := cos(π/κ) - sin(π/κ) * (π/2 - π/κ) > 0` and `x ≥ x₀`, the vertical segment integral is
bounded by `C * x ^ A * exp ((cos(π/κ) - η) * x)`. -/
theorem norm_verticalIntegral_hyperBesselMellinKernel_le {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    let κ : ℝ := (m : ℝ) + 1
    let η : ℝ :=
      Real.cos (Real.pi / κ) - Real.sin (Real.pi / κ) * (Real.pi / 2 - Real.pi / κ)
    0 < η ∧ ∃ c ∈ Set.Ioo (-1 : ℝ) 0, ∃ x₀ ≥ 1, ∃ C > 0, ∃ A : ℝ, ∀ x ≥ x₀,
      ‖(2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (-((x / κ) * Real.sin (Real.pi / κ)))..((x / κ) * Real.sin (Real.pi / κ)),
          hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * x ^ A * Real.exp ((Real.cos (Real.pi / κ) - η) * x) := by
  obtain ⟨c, hc_mem, hcσ⟩ := exists_good_abscissa hm hσ
  obtain ⟨hη, x₀, hx₀, C, hC, A, hle⟩ :=
    norm_verticalIntegral_hyperBesselMellinKernel_le_of_pos hm hc_mem hcσ
  exact ⟨hη, c, hc_mem, x₀, hx₀, C, hC, A, hle⟩

/-- Existence of a contour abscissa `c ∈ (-1, 0)` for which the vertical segment integral is
`o(x ^ (-m / 2 : ℝ) * Real.exp (x * Real.cos (Real.pi / (m + 1))))` as `x → ∞`. -/
theorem exists_isLittleO_verticalIntegral_hyperBesselMellinKernel {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    ∃ c ∈ Set.Ioo (-1 : ℝ) 0,
      (fun x : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (-((x / ((m : ℝ) + 1)) * Real.sin (Real.pi / ((m : ℝ) + 1))))..
            ((x / ((m : ℝ) + 1)) * Real.sin (Real.pi / ((m : ℝ) + 1))),
          hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I))
        =o[atTop]
        (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) :=
  let ⟨c, hc_mem, hcσ⟩ := exists_good_abscissa hm hσ
  ⟨c, hc_mem, isLittleO_verticalIntegral_hyperBesselMellinKernel_of_pos hm hc_mem hcσ⟩

end Hypergeometric
