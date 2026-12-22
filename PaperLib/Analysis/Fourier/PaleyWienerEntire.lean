module

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc

import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Entire Paley–Wiener Theorem, Analytic Decay Obstruction, and Nyquist Sampling

This module develops the classical entire-function Paley–Wiener theory on $\mathbb{R}$ in
angular-frequency normalization, connecting `MeasureTheory.IsBandLimited` (from
`PaperLib.Analysis.Fourier.BandLimited`) and `PaperLib.Complex.sinc` (from
`PaperLib.Analysis.SpecialFunctions.ComplexSinc`) to exponential-type entire extensions,
exponential-decay vanishing obstructions, and Whittaker–Shannon–Nyquist cardinal series
reconstruction:

1. **Complex sinc strip bounds and spectral integral**:
   $\mathrm{sinc}(w) = \frac{1}{2} \int_{-1}^1 e^{i u w}\,\mathrm{d}u$, the global bound
   $|\mathrm{sinc}(w)| \le e^{|\mathrm{Im}\,w|}$, the quadratic origin estimate
   $|\mathrm{sinc}(w) - 1| \le |w|^2$ for $|w| \le 1$, and the
   $O((1 + |w|)^{-1} e^{|\mathrm{Im}\,w|})$ decay estimate via
   `PaperLib.Complex.norm_sin_le_cosh_im`.
2. **Angular-frequency Fourier transforms and $L^2$ equivalence**:
   `MeasureTheory.angularInvFourier`, `MeasureTheory.angularFourierScaled` (with the
   $(2\pi)^{-1}$ normalization matching Trefethen's angular-frequency convention, avoiding
   collision with the unnormalized `MeasureTheory.angularFourier` of `WeylFourier`), and
   `MeasureTheory.angularFourierL2`, together with bridges to `bochnerFourier`, `bochnerFourierInv`,
   and `Lp.bochnerPlancherelEquiv`.
3. **Forward and converse entire Paley–Wiener theorems**:
   `MeasureTheory.IsBandLimited.exists_entire_exp_bound`,
   `MeasureTheory.isBandLimited_of_differentiable_exp_bound` (via `PaperLib.Complex.sinc (δ z)^2`
   mollification, lower-half-plane contour vanishing, and $L^2$-to-a.e. subsequential passage),
   `MeasureTheory.eq_angularInvFourier_of_differentiable_exp_bound`, and the full characterization
   `MeasureTheory.isBandLimited_continuous_iff_exists_entire_exp_bound`.
4. **Analytic Fourier obstruction to exponential spatial decay**:
   `MeasureTheory.eq_zero_ae_of_isBandLimited_of_exp_decay` and
   `MeasureTheory.eq_zero_of_isBandLimited_of_continuous_of_exp_decay` via holomorphic extension to
   the strip $\{k \in \mathbb{C} : |\mathrm{Im}\,k| < c\}$ and the identity principle.
5. **Whittaker–Shannon–Nyquist sampling reconstruction**:
   `MeasureTheory.hasSum_nyquist_sampling_of_isBandLimited` via `hasSum_fourier_series_L2` on
   `AddCircle (2 * σ)` and inner-product duality.
6. **Positive and sharpness witnesses**:
   `MeasureTheory.angularInvFourier_half_indicator_eq_sinc`,
   `MeasureTheory.angularFourierL2_sinc_ae_eq`, and
   `MeasureTheory.exists_entire_exp_bound_not_isBandLimited`.

## Main declarations

* `Complex.sinc_eq_half_integral_exp`, `Complex.norm_sinc_le_exp_im`,
  `Complex.norm_sinc_sub_one_le`, `Complex.norm_sinc_le_inv_mul_exp_im`,
  `Complex.exists_norm_sinc_le_inv_add_one_mul_exp_im`
* `MeasureTheory.angularInvFourier`, `MeasureTheory.angularInvFourier_def`,
  `MeasureTheory.angularInvFourier_apply`,
  `MeasureTheory.angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv`
* `MeasureTheory.angularFourierScaled`, `MeasureTheory.angularFourierScaled_def`,
  `MeasureTheory.angularFourierScaled_apply`,
  `MeasureTheory.angularFourierScaled_eq_inv_sqrt_two_pi_mul_bochnerFourier`
* `MeasureTheory.angularFourierL2`, `MeasureTheory.angularFourierL2_def`,
  `MeasureTheory.angularFourierL2_apply`, `MeasureTheory.angularFourierL2_symm_apply`,
  `MeasureTheory.coeFn_angularFourierL2_toLp`, `MeasureTheory.coeFn_angularFourierL2_symm_toLp`
* `MeasureTheory.differentiable_angularInvFourier_of_support`,
  `MeasureTheory.norm_angularInvFourier_le_of_support`,
  `MeasureTheory.isBandLimited_angularInvFourier_of_support`,
  `MeasureTheory.IsBandLimited.exists_entire_exp_bound`
* `MeasureTheory.isBandLimited_of_differentiable_exp_bound`,
  `MeasureTheory.eq_angularInvFourier_of_differentiable_exp_bound`,
  `MeasureTheory.isBandLimited_continuous_iff_exists_entire_exp_bound`
* `MeasureTheory.eq_zero_ae_of_isBandLimited_of_exp_decay`,
  `MeasureTheory.eq_zero_of_isBandLimited_of_continuous_of_exp_decay`
* `MeasureTheory.hasSum_nyquist_sampling_of_isBandLimited`
* `MeasureTheory.angularInvFourier_half_indicator_eq_sinc`,
  `MeasureTheory.angularFourierL2_sinc_ae_eq`,
  `MeasureTheory.exists_entire_exp_bound_not_isBandLimited`

## References

* Lloyd N. Trefethen, *Unbounded growth of band-limited functions*, arXiv:2501.00901 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Complex

/-! ### 1. Complex Sinc Integral Representation and Strip Bounds -/

/-- Spectral exponential integral representation of `PaperLib.Complex.sinc`:
`PaperLib.Complex.sinc w = (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * u * w)`. -/
theorem sinc_eq_half_integral_exp (w : ℂ) :
    PaperLib.Complex.sinc w =
      (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * u * w) := by
  by_cases hw : w = 0
  · subst hw
    simp only [PaperLib.Complex.sinc_zero, mul_zero, exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add]
    norm_num
  · have hiw : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    let G : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (u : ℂ) * w) / (Complex.I * w)
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G (Complex.exp (Complex.I * (u : ℂ) * w)) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * w) (Complex.I * w) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).mul_const w
      simpa [G, mul_div_cancel_right₀ _ hiw] using hlin.cexp.div_const (Complex.I * w)
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * w))
        volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      PaperLib.Complex.sinc_of_ne_zero hw]
    dsimp only [G]
    have harg1 : Complex.I * ((1 : ℝ) : ℂ) * w = w * Complex.I := by push_cast; ring
    have harg2 : Complex.I * ((-1 : ℝ) : ℂ) * w = (-w) * Complex.I := by push_cast; ring
    rw [← sub_div, harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    have hnum : (Complex.cos w + Complex.sin w * Complex.I) -
        (Complex.cos w + -Complex.sin w * Complex.I) = 2 * Complex.sin w * Complex.I := by ring
    rw [hnum]
    field_simp [hw, Complex.I_ne_zero]

/-- Global exponential strip bound `‖PaperLib.Complex.sinc w‖ ≤ Real.exp |w.im|` on `ℂ`. -/
theorem norm_sinc_le_exp_im (w : ℂ) : ‖PaperLib.Complex.sinc w‖ ≤ Real.exp |w.im| := by
  rw [sinc_eq_half_integral_exp, norm_mul, norm_inv, Complex.norm_ofNat]
  have hint : ‖∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * w)‖ ≤
      Real.exp |w.im| * |1 - (-1 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * (u : ℂ) * w).re = -(u * w.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    calc -(u * w.im) ≤ |-(u * w.im)| := le_abs_self _
      _ = |u| * |w.im| := by rw [abs_neg, abs_mul]
      _ ≤ 1 * |w.im| := mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
      _ = |w.im| := one_mul _
  have habs : |1 - (-1 : ℝ)| = 2 := by norm_num
  rw [habs] at hint
  calc (2 : ℝ)⁻¹ * ‖∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * w)‖
      ≤ (2 : ℝ)⁻¹ * (Real.exp |w.im| * 2) := by gcongr
    _ = Real.exp |w.im| := by ring

private lemma six_mul_four_pow_le_factorial (k : ℕ) : 6 * 4 ^ k ≤ Nat.factorial (2 * k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by ring
    have h4 : 4 ≤ (2 * k + 3 + 2) * (2 * k + 3 + 1) := by nlinarith
    have hmul : 4 * (6 * 4 ^ k) ≤ (2 * k + 3 + 2) * (2 * k + 3 + 1) * Nat.factorial (2 * k + 3) :=
      Nat.le_trans (Nat.mul_le_mul_right _ h4) (Nat.mul_le_mul_left _ ih)
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ]
    calc 6 * 4 ^ (k + 1) = 4 * (6 * 4 ^ k) := by ring
      _ ≤ (2 * k + 3 + 2) * (2 * k + 3 + 1) * Nat.factorial (2 * k + 3) := hmul
      _ = (2 * k + 3 + 1 + 1) * ((2 * k + 3 + 1) * Nat.factorial (2 * k + 3)) := by ring

/-- Quadratic remainder bound near the origin: `‖PaperLib.Complex.sinc w - 1‖ ≤ ‖w‖ ^ 2` for
`‖w‖ ≤ 1`. -/
theorem norm_sinc_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖PaperLib.Complex.sinc w - 1‖ ≤ ‖w‖ ^ 2 := by
  have htail := (hasSum_nat_add_iff' 1).mpr (PaperLib.Complex.hasSum_sinc w)
  have hf0 : ∑ i ∈ Finset.range 1,
      (-1 : ℂ) ^ i * w ^ (2 * i) / (Nat.factorial (2 * i + 1) : ℂ) = 1 := by
    simp
  rw [hf0] at htail
  let g : ℕ → ℝ := fun k ↦ ‖w‖ ^ 2 * ((1 / 6 : ℝ) * (1 / 4 : ℝ) ^ k)
  have hg_sum : Summable g :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 6)).mul_left (‖w‖ ^ 2)
  have hterm_le : ∀ k : ℕ,
      ‖(-1 : ℂ) ^ (k + 1) * w ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1) + 1) : ℂ)‖ ≤
        g k := fun k ↦ by
    have hfac : (6 * 4 ^ k : ℝ) ≤ (Nat.factorial (2 * k + 3) : ℝ) := by
      exact_mod_cast six_mul_four_pow_le_factorial k
    have hfac_eq : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    have hw2k : ‖w‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    have hpow : ‖w‖ ^ (2 * (k + 1)) = ‖w‖ ^ 2 * ‖w‖ ^ (2 * k) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast, hfac_eq, hpow]
    calc ‖w‖ ^ 2 * ‖w‖ ^ (2 * k) / (Nat.factorial (2 * k + 3) : ℝ)
        ≤ (‖w‖ ^ 2 * 1) / (6 * 4 ^ k : ℝ) := by gcongr
      _ = g k := by
          simp only [g, one_div, inv_pow]
          ring
  have hnorm_sum : Summable (fun k : ℕ ↦
      ‖(-1 : ℂ) ^ (k + 1) * w ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1) + 1) : ℂ)‖) :=
    hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hsum_le := (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum hterm_le hg_sum)
  rw [htail.tsum_eq] at hsum_le
  have hgeo : ∑' k : ℕ, g k = ‖w‖ ^ 2 * (2 / 9 : ℝ) := by
    dsimp only [g]
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    ring
  rw [hgeo] at hsum_le
  nlinarith [sq_nonneg ‖w‖]

/-- Decay estimate away from the origin: `‖PaperLib.Complex.sinc w‖ ≤ ‖w‖⁻¹ * Real.exp |w.im|`
for `w ≠ 0`. -/
theorem norm_sinc_le_inv_mul_exp_im {w : ℂ} (hw : w ≠ 0) :
    ‖PaperLib.Complex.sinc w‖ ≤ ‖w‖⁻¹ * Real.exp |w.im| := by
  rw [PaperLib.Complex.sinc_of_ne_zero hw, norm_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg w))
  have hcosh : Real.cosh w.im ≤ Real.exp |w.im| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
    have h2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
    linarith
  exact (PaperLib.Complex.norm_sin_le_cosh_im w).trans hcosh

/-- Combined decay and strip growth bound for `PaperLib.Complex.sinc`:
`∃ C > 0, ∀ w : ℂ, ‖PaperLib.Complex.sinc w‖ ≤ C * (1 + ‖w‖)⁻¹ * Real.exp |w.im|`. -/
theorem exists_norm_sinc_le_inv_add_one_mul_exp_im :
    ∃ C > 0, ∀ w : ℂ, ‖PaperLib.Complex.sinc w‖ ≤ C * (1 + ‖w‖)⁻¹ * Real.exp |w.im| := by
  refine ⟨2, by norm_num, fun w ↦ ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · have h1 : (1 : ℝ) ≤ 2 * (1 + ‖w‖)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + ‖w‖)]
      linarith
    calc ‖PaperLib.Complex.sinc w‖
        ≤ 1 * Real.exp |w.im| := by simpa using norm_sinc_le_exp_im w
      _ ≤ (2 * (1 + ‖w‖)⁻¹) * Real.exp |w.im| := by gcongr
  · have hlt : 1 < ‖w‖ := lt_of_not_ge hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have h2 : ‖w‖⁻¹ ≤ 2 * (1 + ‖w‖)⁻¹ := by
      rw [← one_div, div_le_iff₀ (by positivity : 0 < ‖w‖), ← div_eq_mul_inv,
        div_mul_eq_mul_div, one_le_div (by positivity : 0 < 1 + ‖w‖)]
      linarith
    calc ‖PaperLib.Complex.sinc w‖
        ≤ ‖w‖⁻¹ * Real.exp |w.im| := norm_sinc_le_inv_mul_exp_im hw0
      _ ≤ (2 * (1 + ‖w‖)⁻¹) * Real.exp |w.im| := by gcongr

end Complex

namespace MeasureTheory

/-! ### 2. Angular-Frequency Fourier Transforms and $L^2$ Equivalence -/

section AngularTransforms

/-- Angular-frequency inverse Fourier transform evaluated at complex argument `z : ℂ`:
`angularInvFourier F z = ∫ k : ℝ, F k * Complex.exp (Complex.I * k * z)`. -/
def angularInvFourier (F : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ k : ℝ, F k * Complex.exp (Complex.I * (k : ℂ) * z)

/-- Definitional unfolding of `angularInvFourier`. -/
theorem angularInvFourier_def (F : ℝ → ℂ) (z : ℂ) :
    angularInvFourier F z = ∫ k : ℝ, F k * Complex.exp (Complex.I * (k : ℂ) * z) := rfl

/-- Evaluation formula for `angularInvFourier`. -/
@[simp, grind =]
theorem angularInvFourier_apply (F : ℝ → ℂ) (z : ℂ) :
    angularInvFourier F z = ∫ k : ℝ, F k * Complex.exp (Complex.I * (k : ℂ) * z) := rfl

private lemma rpow_neg_half_finrank_self :
    (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [Module.finrank_self ℝ, Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

/-- On the real axis, `angularInvFourier F (x : ℂ)` equals `√(2π) * bochnerFourierInv F x`. -/
theorem angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv (F : ℝ → ℂ) (x : ℝ) :
    angularInvFourier F (x : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) * bochnerFourierInv F x := by
  rw [angularInvFourier_def, bochnerFourierInv_def, rpow_neg_half_finrank_self, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne', Complex.ofReal_one, one_mul]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (F k), RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- Normalized `(2π)⁻¹` angular-frequency Fourier transform on `ℝ`:
`angularFourierScaled f k = (2 * π)⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * k * x)`. -/
def angularFourierScaled (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `angularFourierScaled`. -/
theorem angularFourierScaled_def (f : ℝ → ℂ) (k : ℝ) :
    angularFourierScaled f k =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := rfl

/-- Evaluation formula for `angularFourierScaled`. -/
@[simp, grind =]
theorem angularFourierScaled_apply (f : ℝ → ℂ) (k : ℝ) :
    angularFourierScaled f k =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := rfl

/-- Exact bridge between `angularFourierScaled` and `bochnerFourier`:
`angularFourierScaled f k = (√(2π))⁻¹ * bochnerFourier f k`. -/
theorem angularFourierScaled_eq_inv_sqrt_two_pi_mul_bochnerFourier (f : ℝ → ℂ) (k : ℝ) :
    angularFourierScaled f k = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * bochnerFourier f k := by
  rw [angularFourierScaled_def, bochnerFourier_def, rpow_neg_half_finrank_self, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt Real.two_pi_pos.le, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (f x), RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- Normalized `L²` angular-frequency Fourier equivalence on `ℝ`, obtained by scaling
`Lp.bochnerPlancherelEquiv ℝ ℂ` by `(√(2π))⁻¹` with inverse `√(2π) • (bochnerPlancherelEquiv)⁻¹`. -/
def angularFourierL2 : Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ f
  invFun F := (Real.sqrt (2 * Real.pi) : ℂ) • (Lp.bochnerPlancherelEquiv ℝ ℂ).symm F
  left_inv f := by
    dsimp only
    rw [map_smul, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'),
      one_smul]
  right_inv F := by
    dsimp only
    rw [map_smul, (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'),
      one_smul]
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm, RingHom.id_apply]
  continuous_toFun :=
    (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous.const_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  continuous_invFun :=
    (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.continuous.const_smul (Real.sqrt (2 * Real.pi) : ℂ)

/-- Definitional unfolding of `angularFourierL2`. -/
theorem angularFourierL2_def (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierL2 f = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ f :=
  rfl

/-- Evaluation formula for `angularFourierL2`. -/
@[simp, grind =]
theorem angularFourierL2_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierL2 f = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ f :=
  rfl

/-- Inverse evaluation formula for `angularFourierL2`. -/
@[simp, grind =]
theorem angularFourierL2_symm_apply (F : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierL2.symm F =
      (Real.sqrt (2 * Real.pi) : ℂ) • (Lp.bochnerPlancherelEquiv ℝ ℂ).symm F :=
  rfl

/-- On `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `angularFourierL2` agrees almost everywhere with
`angularFourierScaled`. -/
theorem coeFn_angularFourierL2_toLp {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    (⇑(angularFourierL2 (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume] angularFourierScaled f := by
  rw [angularFourierL2_apply]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
    (Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f)),
    hf₁.coeFn_bochnerPlancherelEquiv_toLp hf₂] with k hk1 hk2
  rw [hk1, Pi.smul_apply, smul_eq_mul, hk2,
    angularFourierScaled_eq_inv_sqrt_two_pi_mul_bochnerFourier]

/-- On `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `angularFourierL2.symm` agrees almost everywhere with the real
restriction of `angularInvFourier`. -/
theorem coeFn_angularFourierL2_symm_toLp {F : ℝ → ℂ} (hF₁ : Integrable F volume)
    (hF₂ : MemLp F 2 volume) :
    (⇑(angularFourierL2.symm (hF₂.toLp F)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ angularInvFourier F (x : ℂ) := by
  rw [angularFourierL2_symm_apply]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 * Real.pi) : ℂ)
    ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hF₂.toLp F)),
    hF₁.coeFn_bochnerPlancherelEquiv_symm_toLp hF₂] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2,
    angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv]

private theorem isBandLimited_lp_iff_angularFourierL2 {σ : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.IsBandLimited σ f ↔ ∀ᵐ k ∂volume, σ < |k| → (angularFourierL2 f) k = 0 := by
  rw [Lp.isBandLimited_iff]
  have hne : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have hcoe := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) (Lp.bochnerPlancherelEquiv ℝ ℂ f)
  constructor
  · intro hf
    filter_upwards [hf, hcoe] with k hk1 hk2 hlt
    rw [angularFourierL2_apply, hk2, Pi.smul_apply, smul_eq_mul, hk1 (by simpa using hlt),
      mul_zero]
  · intro hf
    filter_upwards [hf, hcoe] with k hk1 hk2 hlt
    have hmul : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) k = 0 := by
      have h0 := hk1 (by simpa using hlt)
      rwa [angularFourierL2_apply, hk2, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp hmul).resolve_left hne

end AngularTransforms

/-! ### 3. Forward Paley–Wiener Theorem -/

section ForwardPaleyWiener

private lemma norm_cexp_I_mul_le {R : ℝ} {k : ℝ} (hk : |k| ≤ R) (z : ℂ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * z)‖ ≤ Real.exp (R * |z.im|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Complex.I * (k : ℂ) * z).re = -(k * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc -(k * z.im) ≤ |-(k * z.im)| := le_abs_self _
    _ = |k| * |z.im| := by rw [abs_neg, abs_mul]
    _ ≤ R * |z.im| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)

/-- **Forward Paley–Wiener holomorphy**: if `F ∈ L¹(ℝ, ℂ)` vanishes a.e. on `{k : ℝ | σ < |k|}`,
then `angularInvFourier F` is entire on `ℂ`. -/
theorem differentiable_angularInvFourier_of_support {σ : ℝ} {F : ℝ → ℂ} (hF : Integrable F volume)
    (hsupp : ∀ᵐ k ∂volume, σ < |k| → F k = 0) :
    Differentiable ℂ (angularInvFourier F) := by
  intro z₀
  let R : ℝ := max σ 0
  let G : ℂ → ℝ → ℂ := fun z k ↦ F k * Complex.exp (Complex.I * (k : ℂ) * z)
  let G' : ℂ → ℝ → ℂ :=
    fun z k ↦ F k * (Complex.exp (Complex.I * (k : ℂ) * z) * (Complex.I * (k : ℂ)))
  have hG_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) volume :=
    Eventually.of_forall fun z ↦
      hF.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  have hG_int : Integrable (G z₀) volume := by
    refine (hF.norm.const_mul (Real.exp (R * |z₀.im|))).mono'
      (hF.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    filter_upwards [hsupp] with k hk
    by_cases hle : |k| ≤ σ
    · rw [norm_mul, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (norm_cexp_I_mul_le (hle.trans (le_max_left σ 0)) z₀) (norm_nonneg _)
    · simp only [G, hk (lt_of_not_ge hle), zero_mul, norm_zero]
      positivity
  have hG'_meas : AEStronglyMeasurable (G' z₀) volume :=
    hF.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  let C : ℝ := R * Real.exp (R * (‖z₀‖ + 1))
  have hC_nonneg : 0 ≤ C := mul_nonneg (le_max_right σ 0) (Real.exp_pos _).le
  have h_bound : ∀ᵐ k ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖G' z k‖ ≤ C * ‖F k‖ := by
    filter_upwards [hsupp] with k hk z hz
    by_cases hle : |k| ≤ σ
    · have hkR : |k| ≤ R := hle.trans (le_max_left σ 0)
      have hzim : |z.im| ≤ ‖z₀‖ + 1 := by
        have hd : dist z z₀ < 1 := Metric.mem_ball.mp hz
        calc |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
          _ = dist z 0 := (dist_zero_right z).symm
          _ ≤ dist z z₀ + dist z₀ 0 := dist_triangle z z₀ 0
          _ ≤ ‖z₀‖ + 1 := by rw [dist_zero_right]; linarith
      have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * z)‖ ≤ Real.exp (R * (‖z₀‖ + 1)) :=
        (norm_cexp_I_mul_le hkR z).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzim (le_max_right σ 0)))
      have hk_norm : ‖Complex.I * (k : ℂ)‖ = |k| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [G', C]
      rw [norm_mul, norm_mul, hk_norm]
      calc ‖F k‖ * (‖Complex.exp (Complex.I * (k : ℂ) * z)‖ * |k|)
          ≤ ‖F k‖ * (Real.exp (R * (‖z₀‖ + 1)) * R) := by gcongr
        _ = R * Real.exp (R * (‖z₀‖ + 1)) * ‖F k‖ := by ring
    · simp only [G', hk (lt_of_not_ge hle), zero_mul, norm_zero]
      positivity
  have h_diff : ∀ᵐ k ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (G · k) (G' z k) z :=
    Eventually.of_forall fun k z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (k : ℂ) * w) (Complex.I * (k : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (Complex.I * (k : ℂ))
      exact hlin.cexp.const_mul (F k)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hG_meas hG_int hG'_meas h_bound (hF.norm.const_mul C) h_diff).2).differentiableAt

/-- **Forward Paley–Wiener exponential-type bound**: if `F ∈ L¹(ℝ, ℂ)` vanishes a.e. on
`{k : ℝ | σ < |k|}`, then `‖angularInvFourier F z‖ ≤ (∫ k : ℝ, ‖F k‖) * Real.exp (σ * |z.im|)`. -/
theorem norm_angularInvFourier_le_of_support {σ : ℝ} {F : ℝ → ℂ} (hF : Integrable F volume)
    (hsupp : ∀ᵐ k ∂volume, σ < |k| → F k = 0) (z : ℂ) :
    ‖angularInvFourier F z‖ ≤ (∫ k : ℝ, ‖F k‖) * Real.exp (σ * |z.im|) := by
  rw [angularInvFourier_apply, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_
    (hF.norm.mul_const _) ?_)
  · refine (hF.norm.const_mul (Real.exp (max σ 0 * |z.im|))).mono'
      ((hF.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable).norm) ?_
    filter_upwards [hsupp] with k hk
    rw [norm_norm, norm_mul, mul_comm (Real.exp _)]
    by_cases hle : |k| ≤ σ
    · exact mul_le_mul_of_nonneg_left
        (norm_cexp_I_mul_le (hle.trans (le_max_left σ 0)) z) (norm_nonneg _)
    · simp only [hk (lt_of_not_ge hle), norm_zero, zero_mul]
      positivity
  · filter_upwards [hsupp] with k hk
    by_cases hle : |k| ≤ σ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_cexp_I_mul_le hle z) (norm_nonneg _)
    · simp only [hk (lt_of_not_ge hle), zero_mul, norm_zero]
      positivity

/-- If `F ∈ L²(ℝ, ℂ)` vanishes a.e. on `{k : ℝ | σ < |k|}`, then `x ↦ angularInvFourier F (x : ℂ)`
is `σ`-band-limited (`IsBandLimited σ`). -/
theorem isBandLimited_angularInvFourier_of_support {σ : ℝ} {F : ℝ → ℂ} (hF₂ : MemLp F 2 volume)
    (hsupp : ∀ᵐ k ∂volume, σ < |k| → F k = 0) :
    IsBandLimited σ (fun x : ℝ ↦ angularInvFourier F (x : ℂ)) := by
  have hsupp_norm : ∀ᵐ k ∂volume, σ < ‖k‖ → (hF₂.toLp F) k = 0 := by
    filter_upwards [hsupp, hF₂.coeFn_toLp] with k hk1 hk2 hlt
    rw [hk2]
    exact hk1 (by simpa [Real.norm_eq_abs] using hlt)
  have hF₁ : Integrable F volume :=
    (Lp.integrable_of_ae_eq_zero_of_lt_norm (hF₂.toLp F) hsupp_norm).congr hF₂.coeFn_toLp
  let g : ℝ → ℂ := fun x ↦ angularInvFourier F (x : ℂ)
  let gLp : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2.symm (hF₂.toLp F)
  have hae : (gLp : ℝ → ℂ) =ᵐ[volume] g := coeFn_angularFourierL2_symm_toLp hF₁ hF₂
  have hg₂ : MemLp g 2 volume := (Lp.memLp gLp).ae_eq hae
  refine (isBandLimited_iff_lp hg₂).mpr ?_
  have hto : hg₂.toLp g = gLp := Lp.ext (hg₂.coeFn_toLp.trans hae.symm)
  rw [hto, isBandLimited_lp_iff_angularFourierL2, angularFourierL2.apply_symm_apply]
  filter_upwards [hsupp, hF₂.coeFn_toLp] with k hk1 hk2 hlt
  rw [hk2]
  exact hk1 hlt

/-- **Forward Paley–Wiener theorem**: for `0 ≤ σ`, every `σ`-band-limited function `f : ℝ → ℂ`
agrees a.e. with an entire function `F : ℂ → ℂ` satisfying `‖F z‖ ≤ C * Real.exp (σ * |z.im|)`,
and agrees everywhere when `f` is continuous. -/
theorem IsBandLimited.exists_entire_exp_bound {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf : IsBandLimited σ f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C ≥ 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|)) ∧
      (f =ᵐ[volume] fun x : ℝ ↦ F (x : ℂ)) ∧
      (Continuous f → ∀ x : ℝ, F (x : ℂ) = f x) := by
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let fHat : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 fLp
  have hsupp : ∀ᵐ k ∂volume, σ < |k| → (fHat : ℝ → ℂ) k = 0 :=
    (isBandLimited_lp_iff_angularFourierL2 fLp).mp hf.lp_isBandLimited
  have hsupp_norm : ∀ᵐ k ∂volume, σ < ‖k‖ → fHat k = 0 := by
    filter_upwards [hsupp] with k hk hlt
    exact hk (by simpa [Real.norm_eq_abs] using hlt)
  have hfHat_int : Integrable (fHat : ℝ → ℂ) volume :=
    Lp.integrable_of_ae_eq_zero_of_lt_norm fHat hsupp_norm
  let F : ℂ → ℂ := angularInvFourier (fHat : ℝ → ℂ)
  have hF_diff : Differentiable ℂ F := differentiable_angularInvFourier_of_support hfHat_int hsupp
  have hC_bd : ∀ z : ℂ,
      ‖F z‖ ≤ Real.sqrt (2 * σ) * ‖fHat‖ * Real.exp (σ * |z.im|) := by
    intro z
    have hbd := norm_angularInvFourier_le_of_support hfHat_int hsupp z
    have heq_int : ∫ k : ℝ, ‖fHat k‖ = ∫ k in Icc (-σ) σ, ‖fHat k‖ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hsupp] with k hk
      by_cases hmem : k ∈ Icc (-σ) σ
      · simp [hmem]
      · rw [Set.indicator_of_notMem hmem]
        rw [mem_Icc, ← abs_le, not_le] at hmem
        rw [hk hmem, norm_zero]
    let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
    have hfin : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hcs : ∫ k in Icc (-σ) σ, ‖fHat k‖ ≤ Real.sqrt (2 * σ) * ‖fHat‖ := by
      have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _)
        (by simpa using memLp_const (μ := μ) (p := 2) (1 : ℝ))
        (by simpa using (Lp.memLp fHat).norm.restrict (Icc (-σ) σ))
      simp only [one_mul, one_rpow, integral_const, smul_eq_mul, mul_one] at hH
      have hμ : μ.real univ = 2 * σ := by
        simp only [μ, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_real_Icc]
        rw [max_eq_left (by linarith)]
        ring
      rw [hμ, ← Real.sqrt_eq_rpow] at hH
      have hsq_le : ∫ k in Icc (-σ) σ, ‖fHat k‖ ^ (2 : ℝ) ≤ ‖fHat‖ ^ 2 := by
        have hcast : (fun k : ℝ ↦ ‖fHat k‖ ^ (2 : ℝ)) = fun k : ℝ ↦ ‖fHat k‖ ^ 2 := by
          ext k; exact Real.rpow_two ‖fHat k‖
        rw [hcast]
        have hnorm : ‖fHat‖ ^ 2 = ∫ k : ℝ, ‖fHat k‖ ^ 2 := by
          have hre : ‖fHat‖ ^ 2 = RCLike.re ⟪fHat, fHat⟫_ℂ :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) fHat).symm
          rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner fHat fHat)]
          exact integral_congr_ae (.of_forall fun k ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (fHat k))
        rw [hnorm]
        exact setIntegral_le_integral (Lp.memLp fHat).norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)
      calc ∫ k in Icc (-σ) σ, ‖fHat k‖
          ≤ Real.sqrt (2 * σ) * (∫ k in Icc (-σ) σ, ‖fHat k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hH
        _ ≤ Real.sqrt (2 * σ) * (‖fHat‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
        _ = Real.sqrt (2 * σ) * ‖fHat‖ := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg fHat)]
    rw [heq_int] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le)
  have h_ae : f =ᵐ[volume] fun x : ℝ ↦ F (x : ℂ) := by
    have hsymm := coeFn_angularFourierL2_symm_toLp hfHat_int (Lp.memLp fHat)
    rw [Lp.toLp_coeFn fHat (Lp.memLp fHat), angularFourierL2.symm_apply_apply] at hsymm
    exact hf.memLp_two.coeFn_toLp.symm.trans hsymm
  have h_cont : Continuous f → ∀ x : ℝ, F (x : ℂ) = f x := fun hfc x ↦ by
    have hF_real_cont : Continuous fun t : ℝ ↦ F (t : ℂ) :=
      hF_diff.continuous.comp Complex.continuous_ofReal
    exact congrFun ((hF_real_cont.ae_eq_iff_eq volume hfc).mp h_ae.symm) x
  exact ⟨F, hF_diff, ⟨Real.sqrt (2 * σ) * ‖fHat‖, by positivity, hC_bd⟩, h_ae, h_cont⟩

end ForwardPaleyWiener

/-! ### 4. Converse Paley–Wiener Theorem and Full Characterization -/

section ConversePaleyWiener

private lemma lp_norm_sq_eq_integral {g : Lp ℂ 2 (volume : Measure ℝ)} :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma mollified_entire_properties {σ C δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_mem : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 volume)
    (hbd : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|)) :
    let fδ : ℂ → ℂ := fun z ↦ f z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2
    Differentiable ℂ fδ ∧
      (∃ D ≥ 0, ∀ z : ℂ,
        ‖fδ z‖ ≤ D * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((σ + 2 * δ) * |z.im|)) ∧
      Integrable (fun x : ℝ ↦ fδ (x : ℂ)) volume ∧
      MemLp (fun x : ℝ ↦ fδ (x : ℂ)) 2 volume := by
  intro fδ
  have hC : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hbd 0)
  have hfδ_diff : Differentiable ℂ fδ :=
    hf_diff.mul ((PaperLib.Complex.differentiable_sinc.comp
      (differentiable_id.const_mul (δ : ℂ))).pow 2)
  obtain ⟨Cs, hCs, hCs_bd⟩ := Complex.exists_norm_sinc_le_inv_add_one_mul_exp_im
  let m : ℝ := min δ 1
  have hm_pos : 0 < m := lt_min hδ zero_lt_one
  let D : ℝ := C * (Cs * m⁻¹) ^ 2
  have hD : 0 ≤ D := by positivity
  have hfδ_bd : ∀ z : ℂ, ‖fδ z‖ ≤ D * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((σ + 2 * δ) * |z.im|) := by
    intro z
    have hnorm_δz : ‖(δ : ℂ) * z‖ = δ * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have him_δz : |((δ : ℂ) * z).im| = δ * |z.im| := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_pos hδ]
    have hm_le : m * (1 + ‖z‖) ≤ 1 + ‖(δ : ℂ) * z‖ := by
      rw [hnorm_δz]
      have h1 : m ≤ 1 := min_le_right δ 1
      have h2 : m ≤ δ := min_le_left δ 1
      nlinarith [norm_nonneg z]
    have hinv_le : (1 + ‖(δ : ℂ) * z‖)⁻¹ ≤ m⁻¹ * (1 + ‖z‖)⁻¹ := by
      rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + ‖(δ : ℂ) * z‖)]
      calc (1 : ℝ)
          = m⁻¹ * (1 + ‖z‖)⁻¹ * (m * (1 + ‖z‖)) := by
            field_simp [hm_pos.ne', (by positivity : 1 + ‖z‖ ≠ 0)]
        _ ≤ m⁻¹ * (1 + ‖z‖)⁻¹ * (1 + ‖(δ : ℂ) * z‖) := by gcongr
    have hsinc1 : ‖PaperLib.Complex.sinc ((δ : ℂ) * z)‖ ≤
        Cs * m⁻¹ * (1 + ‖z‖)⁻¹ * Real.exp (δ * |z.im|) := by
      calc ‖PaperLib.Complex.sinc ((δ : ℂ) * z)‖
          ≤ Cs * (1 + ‖(δ : ℂ) * z‖)⁻¹ * Real.exp |((δ : ℂ) * z).im| := hCs_bd ((δ : ℂ) * z)
        _ ≤ Cs * (m⁻¹ * (1 + ‖z‖)⁻¹) * Real.exp (δ * |z.im|) := by
            rw [him_δz]; gcongr
        _ = Cs * m⁻¹ * (1 + ‖z‖)⁻¹ * Real.exp (δ * |z.im|) := by ring
    have hsinc2 : ‖PaperLib.Complex.sinc ((δ : ℂ) * z) ^ 2‖ ≤
        (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp (2 * δ * |z.im|) := by
      rw [norm_pow]
      calc ‖PaperLib.Complex.sinc ((δ : ℂ) * z)‖ ^ 2
          ≤ (Cs * m⁻¹ * (1 + ‖z‖)⁻¹ * Real.exp (δ * |z.im|)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsinc1 2
        _ = (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖)⁻¹ ^ 2) * (Real.exp (δ * |z.im|) ^ 2) := by ring
        _ = (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp (2 * δ * |z.im|) := by
            rw [← inv_pow, ← exp_natCast_mul]
            congr 2
            push_cast
            ring
    calc ‖fδ z‖
        = ‖f z‖ * ‖PaperLib.Complex.sinc ((δ : ℂ) * z) ^ 2‖ := norm_mul _ _
      _ ≤ (C * Real.exp (σ * |z.im|)) *
            ((Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp (2 * δ * |z.im|)) :=
          mul_le_mul (hbd z) hsinc2 (norm_nonneg _) (by positivity)
      _ = D * ((1 + ‖z‖) ^ 2)⁻¹ * (Real.exp (σ * |z.im|) * Real.exp (2 * δ * |z.im|)) := by
          dsimp only [D]; ring
      _ = D * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((σ + 2 * δ) * |z.im|) := by
          rw [← Real.exp_add]; congr 2; ring
  have hfδ_int : Integrable (fun x : ℝ ↦ fδ (x : ℂ)) volume := by
    have hdom : Integrable (fun x : ℝ ↦ D * (1 + ‖x‖) ^ (-2 : ℝ)) volume :=
      (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul D
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ fδ (x : ℂ)) volume :=
      (hfδ_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
    have hbx := hfδ_bd (x : ℂ)
    simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at hbx
    have hpos : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa [Real.norm_eq_abs] using hbx
  have hfδ_mem : MemLp (fun x : ℝ ↦ fδ (x : ℂ)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ fδ (x : ℂ)) volume :=
      (hfδ_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    refine hf_mem.mono hmeas (.of_forall fun x ↦ ?_)
    have hsinc_le : ‖PaperLib.Complex.sinc ((δ : ℂ) * (x : ℂ))‖ ≤ 1 := by
      have h1 := Complex.norm_sinc_le_exp_im ((δ : ℂ) * (x : ℂ))
      have him : ((δ : ℂ) * (x : ℂ)).im = 0 := by
        rw [← Complex.ofReal_mul, Complex.ofReal_im]
      simpa [him] using h1
    calc ‖fδ (x : ℂ)‖ = ‖f (x : ℂ)‖ * ‖PaperLib.Complex.sinc ((δ : ℂ) * (x : ℂ))‖ ^ 2 := by
          simp [fδ, norm_pow]
      _ ≤ ‖f (x : ℂ)‖ * 1 ^ 2 := by
          gcongr
      _ = ‖f (x : ℂ)‖ := by ring
  exact ⟨hfδ_diff, ⟨D, hD, hfδ_bd⟩, hfδ_int, hfδ_mem⟩

private lemma mollified_angularFourierScaled_eq_zero {σ C δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_mem : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 volume)
    (hbd : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|)) {k : ℝ} (hk : σ + 2 * δ < |k|) :
    angularFourierScaled
      (fun x : ℝ ↦ f (x : ℂ) * (PaperLib.Complex.sinc ((δ : ℂ) * (x : ℂ))) ^ 2) k = 0 := by
  let fδ : ℂ → ℂ := fun z ↦ f z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2
  obtain ⟨hfδ_diff, ⟨D, hD, hfδ_bd⟩, hfδ_int, -⟩ :=
    mollified_entire_properties hδ hf_diff hf_mem hbd
  rw [angularFourierScaled_apply]
  suffices hint0 : (∫ x : ℝ, fδ (x : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) = 0 by
    rw [hint0, mul_zero]
  rcases lt_abs.mp hk with hk_pos | hk_neg
  · have heq : (∫ x : ℝ, fδ (x : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * fδ (x : ℂ) :=
      integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    rw [heq]
    refine PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound
      (g := fun ζ : ℂ ↦ Complex.exp (-Complex.I * (k : ℂ) * ζ) * fδ ζ) hD
      (fun ζ _ ↦ DifferentiableAt.mul
        ((differentiable_id.const_mul (-Complex.I * (k : ℂ))).cexp.differentiableAt (x := ζ))
        (hfδ_diff ζ)) ?_ fun ζ hζ ↦ ?_
    · have hmeas : AEStronglyMeasurable
          (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * fδ (x : ℂ)) volume :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
          (hfδ_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      refine (hfδ_int.norm).mono' hmeas (.of_forall fun x ↦ ?_)
      have hexp1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show -Complex.I * (k : ℂ) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, one_mul]
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * (k : ℂ) * ζ).re = k * ζ.im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hexp : Real.exp (k * ζ.im) * Real.exp ((σ + 2 * δ) * |ζ.im|) ≤ 1 := by
        rw [abs_of_nonpos hζ, ← Real.exp_add, Real.exp_le_one_iff]
        have hf : k * ζ.im + (σ + 2 * δ) * -ζ.im = (k - (σ + 2 * δ)) * ζ.im := by ring
        rw [hf]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk_pos.le) hζ
      calc Real.exp (k * ζ.im) * ‖fδ ζ‖
          ≤ Real.exp (k * ζ.im) *
              (D * ((1 + ‖ζ‖) ^ 2)⁻¹ * Real.exp ((σ + 2 * δ) * |ζ.im|)) :=
            mul_le_mul_of_nonneg_left (hfδ_bd ζ) (Real.exp_nonneg _)
        _ = D * ((1 + ‖ζ‖) ^ 2)⁻¹ *
              (Real.exp (k * ζ.im) * Real.exp ((σ + 2 * δ) * |ζ.im|)) := by ring
        _ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
            simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹)
  · have heq : (∫ x : ℝ, fδ (x : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * fδ (-(x : ℂ)) := by
      rw [← integral_neg_eq_self (fun x : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * fδ (-(x : ℂ)))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Complex.ofReal_neg, neg_neg]
      rw [mul_comm (fδ (x : ℂ))]
      congr 2
      ring
    rw [heq]
    refine PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound
      (g := fun ζ : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * ζ) * fδ (-ζ)) hD
      (fun ζ _ ↦ DifferentiableAt.mul
        ((differentiable_id.const_mul (Complex.I * (k : ℂ))).cexp.differentiableAt (x := ζ))
        ((hfδ_diff.comp differentiable_neg) ζ))
      ?_ fun ζ hζ ↦ ?_
    · have hmeas : AEStronglyMeasurable
          (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * fδ (-(x : ℂ))) volume :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
          (hfδ_diff.continuous.comp Complex.continuous_ofReal.neg).aestronglyMeasurable
      refine (hfδ_int.comp_neg.norm).mono' hmeas (.of_forall fun x ↦ ?_)
      have hexp1 : ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, one_mul, Complex.ofReal_neg]
    · rw [norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (k : ℂ) * ζ).re = -(k * ζ.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hbd_neg := hfδ_bd (-ζ)
      simp only [norm_neg, Complex.neg_im, abs_neg] at hbd_neg
      have hexp : Real.exp (-(k * ζ.im)) * Real.exp ((σ + 2 * δ) * |ζ.im|) ≤ 1 := by
        rw [abs_of_nonpos hζ, ← Real.exp_add, Real.exp_le_one_iff]
        have hf : -(k * ζ.im) + (σ + 2 * δ) * -ζ.im = (-k - (σ + 2 * δ)) * ζ.im := by ring
        rw [hf]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hζ
      calc Real.exp (-(k * ζ.im)) * ‖fδ (-ζ)‖
          ≤ Real.exp (-(k * ζ.im)) *
              (D * ((1 + ‖ζ‖) ^ 2)⁻¹ * Real.exp ((σ + 2 * δ) * |ζ.im|)) :=
            mul_le_mul_of_nonneg_left hbd_neg (Real.exp_nonneg _)
        _ = D * ((1 + ‖ζ‖) ^ 2)⁻¹ *
              (Real.exp (-(k * ζ.im)) * Real.exp ((σ + 2 * δ) * |ζ.im|)) := by ring
        _ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
            simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹)

/-- **Converse Paley–Wiener theorem**: if `0 ≤ σ` and an entire function `f : ℂ → ℂ` satisfies
`f|_ℝ ∈ L²(ℝ)` and the exponential-type bound `‖f z‖ ≤ C * Real.exp (σ * |z.im|)`, then `f|_ℝ`
is `σ`-band-limited (`IsBandLimited σ`). -/
theorem isBandLimited_of_differentiable_exp_bound {σ C : ℝ} (hσ : 0 ≤ σ) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_mem : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 volume)
    (hbd : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|)) :
    IsBandLimited σ (fun x : ℝ ↦ f (x : ℂ)) := by
  have hbd' : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (max σ 0 * |z.im|) := fun z ↦
    (hbd z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left σ 0) (abs_nonneg _)))
      (by simpa using (norm_nonneg (f 0)).trans (hbd 0)))
  rw [← max_eq_left hσ]
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  let g : ℕ → ℝ → ℂ := fun n x ↦ f (x : ℂ) * (PaperLib.Complex.sinc ((δ n : ℂ) * (x : ℂ))) ^ 2
  have hg_props : ∀ n : ℕ, Integrable (g n) volume ∧ MemLp (g n) 2 volume := fun n ↦ by
    obtain ⟨-, -, h1, h2⟩ := mollified_entire_properties (hδ_pos n) hf_diff hf_mem hbd'
    exact ⟨h1, h2⟩
  let gLp : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hg_props n).2.toLp (g n)
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf_mem.toLp (fun x : ℝ ↦ f (x : ℂ))
  have h_tendsto_g : Tendsto gLp atTop (𝓝 fLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun n : ℕ ↦ ‖gLp n - fLp‖ ^ 2) atTop (𝓝 0) := by
      have heq_int : ∀ n : ℕ, ‖gLp n - fLp‖ ^ 2 = ∫ x : ℝ, ‖g n x - f (x : ℂ)‖ ^ 2 := fun n ↦ by
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (gLp n) fLp, (hg_props n).2.coeFn_toLp,
          hf_mem.coeFn_toLp] with x hsub hgn hfcoe
        rw [hsub, Pi.sub_apply, hgn, hfcoe]
      simp_rw [heq_int]
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x : ℝ ↦ ‖g n x - f (x : ℂ)‖ ^ 2) volume :=
        fun n ↦ (((hg_props n).2.aestronglyMeasurable.sub hf_mem.aestronglyMeasurable).norm.pow 2)
      have hdom_int : Integrable (fun x : ℝ ↦ 4 * ‖f (x : ℂ)‖ ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem).const_mul 4
      have hbound : ∀ n : ℕ, ∀ᵐ x ∂volume,
          ‖‖g n x - f (x : ℂ)‖ ^ 2‖ ≤ 4 * ‖f (x : ℂ)‖ ^ 2 := fun n ↦
        .of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsinc_le : ‖PaperLib.Complex.sinc ((δ n : ℂ) * (x : ℂ))‖ ≤ 1 := by
            have h1 := Complex.norm_sinc_le_exp_im ((δ n : ℂ) * (x : ℂ))
            have him : ((δ n : ℂ) * (x : ℂ)).im = 0 := by
              rw [← Complex.ofReal_mul, Complex.ofReal_im]
            simpa [him] using h1
          have hsub_le : ‖g n x - f (x : ℂ)‖ ≤ 2 * ‖f (x : ℂ)‖ := by
            have hfac : g n x - f (x : ℂ) =
                f (x : ℂ) * ((PaperLib.Complex.sinc ((δ n : ℂ) * (x : ℂ))) ^ 2 - 1) := by
              dsimp only [g]; ring
            rw [hfac, norm_mul]
            have h2 : ‖(PaperLib.Complex.sinc ((δ n : ℂ) * (x : ℂ))) ^ 2 - 1‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by
                rw [norm_pow, norm_one]
                nlinarith [norm_nonneg (PaperLib.Complex.sinc ((δ n : ℂ) * (x : ℂ)))])
            linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (f (x : ℂ)))]
          calc ‖g n x - f (x : ℂ)‖ ^ 2
              ≤ (2 * ‖f (x : ℂ)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub_le 2
            _ = 4 * ‖f (x : ℂ)‖ ^ 2 := by ring
      have hpt : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ ‖g n x - f (x : ℂ)‖ ^ 2) atTop (𝓝 0) :=
        .of_forall fun x ↦ by
          have h0 : Tendsto δ atTop (𝓝 0) := by
            simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hδx : Tendsto (fun n : ℕ ↦ (δ n : ℂ) * (x : ℂ)) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul_const (x : ℂ)
          have hsinc_lim :
              Tendsto (fun n : ℕ ↦ PaperLib.Complex.sinc ((δ n : ℂ) * (x : ℂ))) atTop (𝓝 1) := by
            have hc := (PaperLib.Complex.continuous_sinc.tendsto 0).comp hδx
            simpa only [Function.comp_def, PaperLib.Complex.sinc_zero] using hc
          have hg_lim : Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 (f (x : ℂ))) := by
            simpa [g] using ((hsinc_lim.pow 2).const_mul (f (x : ℂ)))
          have hsub_lim := ((hg_lim.sub_const (f (x : ℂ))).norm).pow 2
          simpa [sub_self] using hsub_lim
      simpa using tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 4 * ‖f (x : ℂ)‖ ^ 2)
        hmeas hdom_int hbound hpt
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have h_tendsto_F : Tendsto (fun n : ℕ ↦ angularFourierL2 (gLp n)) atTop
      (𝓝 (angularFourierL2 fLp)) :=
    (angularFourierL2.continuous.tendsto fLp).comp h_tendsto_g
  obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto_F).exists_seq_tendsto_ae
  have hae_van : ∀ n : ℕ, ∀ᵐ k ∂volume,
      max σ 0 + 2 * δ n < |k| → (angularFourierL2 (gLp n)) k = 0 := fun n ↦ by
    filter_upwards [coeFn_angularFourierL2_toLp (hg_props n).1 (hg_props n).2] with k hk hlt
    rw [hk]
    exact mollified_angularFourierScaled_eq_zero (hδ_pos n) hf_diff hf_mem hbd' hlt
  have hae_all : ∀ᵐ k ∂volume, ∀ n : ℕ,
      max σ 0 + 2 * δ n < |k| → (angularFourierL2 (gLp n)) k = 0 :=
    ae_all_iff.mpr hae_van
  refine (isBandLimited_iff_lp hf_mem).mpr ((isBandLimited_lp_iff_angularFourierL2 fLp).mpr ?_)
  filter_upwards [hae_lim, hae_all] with k hlim hvan hlt
  have hδ_tend : Tendsto (fun i : ℕ ↦ max σ 0 + 2 * δ (ns i)) atTop (𝓝 (max σ 0)) := by
    have h0' : Tendsto δ atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h0 : Tendsto (fun i : ℕ ↦ δ (ns i)) atTop (𝓝 0) := h0'.comp hns.tendsto_atTop
    simpa using tendsto_const_nhds.add (h0.const_mul 2)
  have hev_zero : ∀ᶠ i in atTop, (angularFourierL2 (gLp (ns i))) k = 0 := by
    filter_upwards [hδ_tend.eventually (gt_mem_nhds hlt)] with i hi
    exact hvan (ns i) hi
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev_zero.mono fun _ hi ↦ hi.symm))

/-- **Global Paley–Wiener representation**: any entire function `f : ℂ → ℂ` with `f|_ℝ ∈ L²(ℝ)`
and `‖f z‖ ≤ C * Real.exp (σ * |z.im|)` (`0 ≤ σ`) equals `angularInvFourier (angularFourierL2 f)`
everywhere on `ℂ`. -/
theorem eq_angularInvFourier_of_differentiable_exp_bound {σ C : ℝ} (hσ : 0 ≤ σ) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_mem : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 volume)
    (hbd : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|)) (z : ℂ) :
    f z = angularInvFourier (angularFourierL2 (hf_mem.toLp (fun x : ℝ ↦ f (x : ℂ))) : ℝ → ℂ) z := by
  have hbl : IsBandLimited σ (fun x : ℝ ↦ f (x : ℂ)) :=
    isBandLimited_of_differentiable_exp_bound hσ hf_diff hf_mem hbd
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf_mem.toLp (fun x : ℝ ↦ f (x : ℂ))
  let fHat : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 fLp
  have hsupp : ∀ᵐ k ∂volume, σ < |k| → (fHat : ℝ → ℂ) k = 0 :=
    (isBandLimited_lp_iff_angularFourierL2 fLp).mp hbl.lp_isBandLimited
  have hsupp_norm : ∀ᵐ k ∂volume, σ < ‖k‖ → fHat k = 0 := by
    filter_upwards [hsupp] with k hk hlt
    exact hk (by simpa [Real.norm_eq_abs] using hlt)
  have hfHat_int : Integrable (fHat : ℝ → ℂ) volume :=
    Lp.integrable_of_ae_eq_zero_of_lt_norm fHat hsupp_norm
  let G : ℂ → ℂ := angularInvFourier (fHat : ℝ → ℂ)
  have hG_diff : Differentiable ℂ G := differentiable_angularInvFourier_of_support hfHat_int hsupp
  have hae_real : (fun x : ℝ ↦ f (x : ℂ)) =ᵐ[volume] fun x : ℝ ↦ G (x : ℂ) := by
    have hsymm := coeFn_angularFourierL2_symm_toLp hfHat_int (Lp.memLp fHat)
    rw [Lp.toLp_coeFn fHat (Lp.memLp fHat), angularFourierL2.symm_apply_apply] at hsymm
    exact hf_mem.coeFn_toLp.symm.trans hsymm
  have heq_real : ∀ x : ℝ, f (x : ℂ) = G (x : ℂ) := fun x ↦ by
    have hc1 : Continuous fun t : ℝ ↦ f (t : ℂ) :=
      hf_diff.continuous.comp Complex.continuous_ofReal
    have hc2 : Continuous fun t : ℝ ↦ G (t : ℂ) :=
      hG_diff.continuous.comp Complex.continuous_ofReal
    exact congrFun ((hc1.ae_eq_iff_eq volume hc2).mp hae_real) x
  exact congrFun (hf_diff.eq_of_ofReal_eq hG_diff heq_real) z

/-- **Full Paley–Wiener characterization for continuous functions**: for `0 ≤ σ` and continuous
`f : ℝ → ℂ`, `IsBandLimited σ f` holds iff `f ∈ L²(ℝ)` and `f` extends to an entire function
`F : ℂ → ℂ` satisfying `‖F z‖ ≤ C * Real.exp (σ * |z.im|)` for some `C ≥ 0`. -/
theorem isBandLimited_continuous_iff_exists_entire_exp_bound {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℝ → ℂ} (hf_cont : Continuous f) :
    IsBandLimited σ f ↔
      MemLp f 2 volume ∧ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F (x : ℂ) = f x) ∧
        ∃ C ≥ 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|) := by
  constructor
  · intro hbl
    obtain ⟨F, hF_diff, ⟨C, hC, hbd⟩, -, hF_eq⟩ := hbl.exists_entire_exp_bound hσ
    exact ⟨hbl.memLp_two, F, hF_diff, hF_eq hf_cont, C, hC, hbd⟩
  · rintro ⟨hf_mem, F, hF_diff, hF_eq, C, _, hbd⟩
    have hF_mem : MemLp (fun x : ℝ ↦ F (x : ℂ)) 2 volume :=
      hf_mem.ae_eq (.of_forall fun x ↦ (hF_eq x).symm)
    have hblF := isBandLimited_of_differentiable_exp_bound hσ hF_diff hF_mem hbd
    exact hblF.of_ae_eq (.of_forall hF_eq)

end ConversePaleyWiener

/-! ### 5. Analytic Fourier Obstruction to Exponential Spatial Decay -/

section AnalyticObstruction

private lemma differentiableOn_strip_angularFourierScaled {c M : ℝ} {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hdec : ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-c * |x|)) :
    DifferentiableOn ℂ
      (fun k : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * k * (x : ℂ)))
      {k : ℂ | |k.im| < c} := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (f 0)).trans (hdec 0)
  intro k₀ hk₀
  have hk₀' : |k₀.im| < c := hk₀
  let r : ℝ := (c - |k₀.im|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hk₀')
  let c' : ℝ := (|k₀.im| + c) / 2
  let η : ℝ := c - c'
  have hη_pos : 0 < η := by dsimp only [η, c']; linarith
  let F : ℂ → ℝ → ℂ := fun k x ↦ f x * Complex.exp (-Complex.I * k * (x : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun k x ↦ f x * (Complex.exp (-Complex.I * k * (x : ℂ)) * (-Complex.I * (x : ℂ)))
  have hF_meas : ∀ᶠ k in 𝓝 k₀, AEStronglyMeasurable (F k) volume :=
    Eventually.of_forall fun k ↦
      hf_meas.mul (by fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (F k₀) volume := by
    refine (TauCeti.integrable_exp_neg_mul_abs hη_pos |>.const_mul M).mono'
      (hf_meas.mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    have hexp0 : ‖Complex.exp (-Complex.I * k₀ * (x : ℂ))‖ ≤ Real.exp (c' * |x|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-Complex.I * k₀ * (x : ℂ)).re = k₀.im * x := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc k₀.im * x ≤ |k₀.im * x| := le_abs_self _
        _ = |k₀.im| * |x| := abs_mul _ _
        _ ≤ c' * |x| := mul_le_mul_of_nonneg_right (by dsimp only [c']; linarith) (abs_nonneg _)
    rw [norm_mul]
    calc ‖f x‖ * ‖Complex.exp (-Complex.I * k₀ * (x : ℂ))‖
        ≤ (M * Real.exp (-c * |x|)) * Real.exp (c' * |x|) :=
          mul_le_mul (hdec x) hexp0 (norm_nonneg _) (by positivity)
      _ = M * (Real.exp (-c * |x|) * Real.exp (c' * |x|)) := by ring
      _ = M * Real.exp (-(η * |x|)) := by rw [← Real.exp_add]; congr 2; dsimp only [η]; ring
  have hF'_meas : AEStronglyMeasurable (F' k₀) volume :=
    hf_meas.mul (by fun_prop : Continuous _).aestronglyMeasurable
  let B : ℝ := M * (η / 2)⁻¹
  have hB_int : Integrable (fun x : ℝ ↦ B * Real.exp (-(η / 2 * |x|))) volume :=
    (TauCeti.integrable_exp_neg_mul_abs (half_pos hη_pos)).const_mul B
  have h_bound : ∀ᵐ x ∂volume, ∀ k ∈ Metric.ball k₀ r,
      ‖F' k x‖ ≤ B * Real.exp (-(η / 2 * |x|)) := .of_forall fun x k hk ↦ by
    have hk_im : |k.im| ≤ c' := by
      have hd : ‖k - k₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hk
      have hsub : |k.im| - |k₀.im| ≤ |(k - k₀).im| := by
        rw [Complex.sub_im]; exact abs_sub_abs_le_abs_sub k.im k₀.im
      have him : |(k - k₀).im| ≤ ‖k - k₀‖ := Complex.abs_im_le_norm (k - k₀)
      dsimp only [c', r] at *; linarith
    have hexp : ‖Complex.exp (-Complex.I * k * (x : ℂ))‖ ≤ Real.exp (c' * |x|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-Complex.I * k * (x : ℂ)).re = k.im * x := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc k.im * x ≤ |k.im * x| := le_abs_self _
        _ = |k.im| * |x| := abs_mul _ _
        _ ≤ c' * |x| := mul_le_mul_of_nonneg_right hk_im (abs_nonneg _)
    have hlin_bd : |x| * Real.exp (-(η / 2 * |x|)) ≤ (η / 2)⁻¹ := by
      have h1 : η / 2 * |x| + 1 ≤ Real.exp (η / 2 * |x|) := Real.add_one_le_exp (η / 2 * |x|)
      have h2 : η / 2 * |x| ≤ Real.exp (η / 2 * |x|) := by linarith
      have h3 : (η / 2 * |x|) * Real.exp (-(η / 2 * |x|)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h2
      calc |x| * Real.exp (-(η / 2 * |x|))
          = (η / 2)⁻¹ * ((η / 2 * |x|) * Real.exp (-(η / 2 * |x|))) := by
            field_simp [hη_pos.ne']
        _ ≤ (η / 2)⁻¹ * 1 := by gcongr
        _ = (η / 2)⁻¹ := mul_one _
    have hx_norm : ‖-Complex.I * (x : ℂ)‖ = |x| := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp_split : Real.exp (-c * |x|) * Real.exp (c' * |x|) =
        Real.exp (-(η / 2 * |x|)) * Real.exp (-(η / 2 * |x|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [η]
      ring
    dsimp only [F', B]
    rw [norm_mul, norm_mul, hx_norm]
    calc ‖f x‖ * (‖Complex.exp (-Complex.I * k * (x : ℂ))‖ * |x|)
        ≤ (M * Real.exp (-c * |x|)) * (Real.exp (c' * |x|) * |x|) :=
          mul_le_mul (hdec x) (mul_le_mul_of_nonneg_right hexp (abs_nonneg x))
            (by positivity) (by positivity)
      _ = M * (Real.exp (-c * |x|) * Real.exp (c' * |x|)) * |x| := by ring
      _ = M * (|x| * Real.exp (-(η / 2 * |x|))) * Real.exp (-(η / 2 * |x|)) := by
          rw [hexp_split]; ring
      _ ≤ M * (η / 2)⁻¹ * Real.exp (-(η / 2 * |x|)) := by gcongr
  have h_diff : ∀ᵐ x ∂volume, ∀ k ∈ Metric.ball k₀ r, HasDerivAt (F · x) (F' k x) k :=
    Eventually.of_forall fun x k _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w * (x : ℂ))
          (-Complex.I * (x : ℂ)) k := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hasDerivAt_id k).const_mul (-Complex.I * (x : ℂ))
      exact hlin.cexp.const_mul (f x)
  have hd_at := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds k₀ hr)
    hF_meas hF_int hF'_meas h_bound hB_int h_diff).2
  exact (hd_at.const_mul (2 * (Real.pi : ℂ))⁻¹).differentiableAt.differentiableWithinAt

/-- **Analytic Fourier obstruction (a.e. form)**: a `σ`-band-limited function `f : ℝ → ℂ` decaying
exponentially as `‖f x‖ ≤ M * Real.exp (-c * |x|)` for some `0 < c` vanishes almost everywhere. -/
theorem eq_zero_ae_of_isBandLimited_of_exp_decay {σ c M : ℝ} (hc : 0 < c) {f : ℝ → ℂ}
    (hf : IsBandLimited σ f) (hdec : ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-c * |x|)) :
    f =ᵐ[volume] 0 := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (f 0)).trans (hdec 0)
  have hf_int : Integrable f volume := by
    have hdom : Integrable (fun x : ℝ ↦ M * Real.exp (-(c * |x|))) volume :=
      (TauCeti.integrable_exp_neg_mul_abs hc).const_mul M
    refine hdom.mono' hf.memLp_two.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simpa [neg_mul] using hdec x
  let S : Set ℂ := {k : ℂ | |k.im| < c}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    intro k₁ hk₁ k₂ hk₂ a b ha hb hab
    have hk₁' : |k₁.im| < c := hk₁
    have hk₂' : |k₂.im| < c := hk₂
    simp only [S, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc |a * k₁.im + b * k₂.im|
        ≤ |a * k₁.im| + |b * k₂.im| := abs_add_le _ _
      _ = a * |k₁.im| + b * |k₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * c + b * c := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; simpa using hk₂'
          · have h1 : a * |k₁.im| < a * c := mul_lt_mul_of_pos_left hk₁' ha_pos
            have h2 : b * |k₂.im| ≤ b * c := mul_le_mul_of_nonneg_left hk₂'.le hb
            linarith
      _ = c := by rw [← add_mul, hab, one_mul]
  let Φ : ℂ → ℂ := fun k ↦
    (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * k * (x : ℂ))
  have hΦ_diff : DifferentiableOn ℂ Φ S :=
    differentiableOn_strip_angularFourierScaled hf.memLp_two.aestronglyMeasurable hdec
  have hΦ_ana : AnalyticOnNhd ℂ Φ S := hΦ_diff.analyticOnNhd hS_open
  have hΦ_real : ∀ k : ℝ, Φ (k : ℂ) = angularFourierScaled f k := fun _ ↦ rfl
  have hvan_ae : ∀ᵐ k ∂volume, σ < |k| → angularFourierScaled f k = 0 := by
    have hbl := (isBandLimited_lp_iff_angularFourierL2 (hf.memLp_two.toLp f)).mp hf.lp_isBandLimited
    filter_upwards [hbl, coeFn_angularFourierL2_toLp hf_int hf.memLp_two] with k hk1 hk2 hlt
    rw [← hk2]
    exact hk1 hlt
  let k₀ : ℝ := max σ 0 + 1
  have hk₀_mem : (k₀ : ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
    exact hc
  have hfreq : ∃ᶠ z in 𝓝[≠] (k₀ : ℂ), Φ z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨U, hU_open, hk₀U, hUV⟩ := hV
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open (k₀ : ℂ) hk₀U
    let a : ℝ := k₀
    let b : ℝ := k₀ + δ
    have hab : a < b := by dsimp only [a, b]; linarith
    have hpos_meas : 0 < volume (Ioo a b) := isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by
      constructor <;> linarith⟩
    have h_not_null : ¬ (Ioo a b ⊆ {k : ℝ | angularFourierScaled f k = 0}ᶜ) := fun hsub ↦
      hpos_meas.ne' (measure_mono_null (fun k hk ↦ by
        have hmem := hsub hk
        simp only [mem_compl_iff, mem_ofPred_eq] at hmem
        intro h_imp
        apply hmem
        refine h_imp ?_
        have hk_gt : k₀ < k := hk.1
        have hk_pos : 0 < k := by dsimp only [k₀] at hk_gt; linarith [le_max_right σ 0]
        rw [abs_of_pos hk_pos]
        dsimp only [k₀] at hk_gt
        linarith [le_max_left σ 0]) (ae_iff.mp hvan_ae))
    obtain ⟨k, hk_Ioo, hk_not_compl⟩ := Set.not_subset.mp h_not_null
    rw [mem_compl_iff, mem_ofPred_eq, not_not] at hk_not_compl
    have hk_U : (k : ℂ) ∈ U := hδ_sub (by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hk_Ioo.1)]
      exact sub_lt_iff_lt_add'.mpr hk_Ioo.2)
    have hk_ne : (k : ℂ) ∈ ({(k₀ : ℂ)}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      exact hk_Ioo.1.ne'
    exact ⟨(k : ℂ), hUV ⟨hk_U, hk_ne⟩, (hΦ_real k).trans hk_not_compl⟩
  have hΦ_zero : EqOn Φ 0 S :=
    hΦ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hS_conv.isPreconnected hk₀_mem hfreq
  have hae_flp0 : angularFourierL2 (hf.memLp_two.toLp f) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_angularFourierL2_toLp hf_int hf.memLp_two,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with k hk1 hk0
    rw [hk1, hk0, ← hΦ_real k]
    exact hΦ_zero (by simp [S, hc])
  have hflp0 : hf.memLp_two.toLp f = 0 := angularFourierL2.injective (by
    rw [map_zero]; exact hae_flp0)
  filter_upwards [hf.memLp_two.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx1 hx0
  rw [← hx1, hflp0, hx0]

/-- **Analytic Fourier obstruction (continuous form)**: a continuous `σ`-band-limited function
`f : ℝ → ℂ` decaying exponentially as `‖f x‖ ≤ M * Real.exp (-c * |x|)` (`0 < c`) vanishes
identically on `ℝ`. -/
theorem eq_zero_of_isBandLimited_of_continuous_of_exp_decay {σ c M : ℝ} (hc : 0 < c) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f)
    (hdec : ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-c * |x|)) : f = 0 :=
  (hf_cont.ae_eq_iff_eq volume continuous_zero).mp
    (eq_zero_ae_of_isBandLimited_of_exp_decay hc hf hdec)

end AnalyticObstruction

/-! ### 6. Whittaker–Shannon–Nyquist Sampling Reconstruction -/

section NyquistSampling

private lemma intervalIntegral_cexp_I_mul_eq_sinc {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    ((2 * σ : ℝ) : ℂ)⁻¹ *
        ∫ k in (-σ)..σ, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) =
      (Real.sinc (σ * y) : ℂ) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) hσ.ne' (a := -1) (b := 1)
  simp only [mul_one, mul_neg_one] at hsub
  have heq : (fun u : ℝ ↦ Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ) * (y : ℂ))) =
      fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * ((σ * y : ℝ) : ℂ)) := by
    ext u; congr 1; push_cast; ring
  rw [heq, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hmul := congrArg ((σ : ℂ) * ·) hsub
  rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul] at hmul
  calc ((2 * σ : ℝ) : ℂ)⁻¹ * ∫ k in (-σ)..σ, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))
      = ((2 * σ : ℝ) : ℂ)⁻¹ * ((σ : ℂ) * ∫ u in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (u : ℂ) * ((σ * y : ℝ) : ℂ))) := by rw [← hmul]
    _ = (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (u : ℂ) * ((σ * y : ℝ) : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc]
        congr 1
        field_simp [hσc]
    _ = PaperLib.Complex.sinc ((σ * y : ℝ) : ℂ) := (Complex.sinc_eq_half_integral_exp _).symm
    _ = (Real.sinc (σ * y) : ℂ) := PaperLib.Complex.sinc_ofReal (σ * y)

private lemma nyquist_circle_basis_inner {σ x : ℝ} (hσ : 0 < σ) :
    let T : ℝ := 2 * σ
    let _ : Fact (0 < T) := ⟨by positivity⟩
    let eFun : ℝ → ℂ := fun k ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
    let E₀ : AddCircle T → ℂ := AddCircle.liftIoc T (-σ) eFun
    ∀ (hE₀_mem : MemLp E₀ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ),
      ⟪hE₀_mem.toLp E₀, AddCircle.fourierLp (T := T) 2 (-n)⟫_ℂ =
        (Real.sinc (σ * x - (n : ℝ) * Real.pi) : ℂ) := by
  intro T hT_fact eFun E₀ hE₀_mem n
  have hσ_add : -σ + T = σ := by dsimp only [T]; ring
  rw [L2.inner_def]
  have h_int : ∫ t : AddCircle T, ⟪(hE₀_mem.toLp E₀) t, (AddCircle.fourierLp (T := T) 2 (-n)) t⟫_ℂ
        ∂AddCircle.haarAddCircle =
      ∫ t : AddCircle T, star (E₀ t) * AddCircle.fourier (-n) t ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hE₀_mem.coeFn_toLp, AddCircle.coeFn_fourierLp (T := T) 2 (-n)] with t hE hf
    rw [hE, hf, RCLike.inner_apply, mul_comm, ← Complex.star_def]
  rw [h_int, AddCircle.integral_haarAddCircle, Complex.real_smul, Complex.ofReal_inv]
  have h_lift : ∫ t : AddCircle T, star (E₀ t) * AddCircle.fourier (-n) t =
      ∫ k in (-σ)..σ,
        Complex.exp (Complex.I * (k : ℂ) * (((x - (n : ℝ) * Real.pi / σ : ℝ) : ℂ))) := by
    have h_eq_lift : (fun t : AddCircle T ↦ star (E₀ t) * AddCircle.fourier (-n) t) =
        AddCircle.liftIoc T (-σ)
          (fun k : ℝ ↦ star (eFun k) * AddCircle.fourier (-n) (k : AddCircle T)) := by
      ext t
      dsimp only [E₀, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
      congr 1
      exact congrArg (AddCircle.fourier (-n)) (AddCircle.coe_equivIoc (y := t)).symm
    rw [h_eq_lift, AddCircle.integral_liftIoc_eq_intervalIntegral, hσ_add]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have hstar : star (eFun k) = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
      dsimp only [eFun]
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hstar, AddCircle.fourier_coe_apply, ← Complex.exp_add]
    congr 1
    dsimp only [T]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσc]
    ring
  rw [h_lift]
  have hsinc := intervalIntegral_cexp_I_mul_eq_sinc hσ (x - (n : ℝ) * Real.pi / σ)
  have harg : σ * (x - (n : ℝ) * Real.pi / σ) = σ * x - (n : ℝ) * Real.pi := by
    field_simp [hσ.ne']
  rwa [harg] at hsinc

/-- **Whittaker–Shannon–Nyquist sampling reconstruction**: for `0 < σ`, any continuous
`σ`-band-limited function `f : ℝ → ℂ` satisfies
`HasSum (fun n : ℤ ↦ f (n * π / σ) * (Real.sinc (σ * x - n * π) : ℂ)) (f x)` at every `x : ℝ`. -/
theorem hasSum_nyquist_sampling_of_isBandLimited {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_bl : IsBandLimited σ f) (x : ℝ) :
    HasSum (fun n : ℤ ↦ f ((n : ℝ) * Real.pi / σ) * (Real.sinc (σ * x - (n : ℝ) * Real.pi) : ℂ))
      (f x) := by
  let T : ℝ := 2 * σ
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT_fact : Fact (0 < T) := ⟨hT_pos⟩
  have hσ_add : -σ + T = σ := by dsimp only [T]; ring
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf_bl.memLp_two.toLp f
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 fLp
  have hsupp : ∀ᵐ k ∂volume, σ < |k| → (F : ℝ → ℂ) k = 0 :=
    (isBandLimited_lp_iff_angularFourierL2 fLp).mp hf_bl.lp_isBandLimited
  have hsupp_norm : ∀ᵐ k ∂volume, σ < ‖k‖ → F k = 0 := by
    filter_upwards [hsupp] with k hk hlt
    exact hk (by simpa [Real.norm_eq_abs] using hlt)
  have hF_int : Integrable (F : ℝ → ℂ) volume :=
    Lp.integrable_of_ae_eq_zero_of_lt_norm F hsupp_norm
  have hF_mem : MemLp (F : ℝ → ℂ) 2 volume := Lp.memLp F
  have hF_eq : ∀ t : ℝ, f t = angularInvFourier (F : ℝ → ℂ) (t : ℂ) := fun t ↦ by
    have hae : f =ᵐ[volume] fun u : ℝ ↦ angularInvFourier (F : ℝ → ℂ) (u : ℂ) := by
      have hsymm := coeFn_angularFourierL2_symm_toLp hF_int hF_mem
      rw [Lp.toLp_coeFn F hF_mem, angularFourierL2.symm_apply_apply] at hsymm
      exact hf_bl.memLp_two.coeFn_toLp.symm.trans hsymm
    have hcont_inv : Continuous fun u : ℝ ↦ angularInvFourier (F : ℝ → ℂ) (u : ℂ) :=
      (differentiable_angularInvFourier_of_support hF_int hsupp).continuous.comp
        Complex.continuous_ofReal
    exact congrFun ((hf_cont.ae_eq_iff_eq volume hcont_inv).mp hae) t
  have hF_Icc_eq : ∀ t : ℝ, f t = ∫ k in (-σ)..σ, (F : ℝ → ℂ) k *
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [hF_eq t, angularInvFourier_apply, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with k hk
    by_cases hk_mem : k ∈ Icc (-σ) σ
    · rw [Set.indicator_of_mem hk_mem]
    · rw [Set.indicator_of_notMem hk_mem]
      rw [mem_Icc, ← abs_le, not_le] at hk_mem
      rw [hk hk_mem, zero_mul]
  have hF_Ioc_mem : MemLp (F : ℝ → ℂ) 2 (volume.restrict (Ioc (-σ) (-σ + T))) := by
    rw [hσ_add]
    exact hF_mem.restrict (Ioc (-σ) σ)
  let G₀ : AddCircle T → ℂ := AddCircle.liftIoc T (-σ) (F : ℝ → ℂ)
  have hG₀_mem : MemLp G₀ 2 (AddCircle.haarAddCircle (T := T)) :=
    hF_Ioc_mem.memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := hG₀_mem.toLp G₀
  let eFun : ℝ → ℂ := fun k ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  let E₀ : AddCircle T → ℂ := AddCircle.liftIoc T (-σ) eFun
  have heFun_mem : MemLp eFun 2 (volume.restrict (Ioc (-σ) (-σ + T))) := by
    have : Fact (volume (Ioc (-σ) (-σ + T)) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine MemLp.of_bound (by fun_prop : Continuous eFun).aestronglyMeasurable 1
      (.of_forall fun k ↦ ?_)
    have hexp1 : ‖eFun k‖ = 1 := by
      dsimp only [eFun]
      rw [show -Complex.I * (k : ℂ) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1]
  have hE₀_mem : MemLp E₀ 2 (AddCircle.haarAddCircle (T := T)) :=
    heFun_mem.memLp_liftIoc.haarAddCircle
  let Ex : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := hE₀_mem.toLp E₀
  have h_sum_L2 : HasSum (fun n : ℤ ↦ AddCircle.fourierCoeff G n • AddCircle.fourierLp 2 n) G :=
    AddCircle.hasSum_fourier_series_L2 G
  have h_sum_inner := (innerSL ℂ Ex).hasSum h_sum_L2
  have h_LHS : ⟪Ex, G⟫_ℂ = ((T : ℂ)⁻¹) * f x := by
    rw [L2.inner_def]
    have h_int : ∫ t : AddCircle T, ⟪Ex t, G t⟫_ℂ ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle T, star (E₀ t) * G₀ t ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hE₀_mem.coeFn_toLp, hG₀_mem.coeFn_toLp] with t hE hG
      rw [hE, hG, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rw [h_int, AddCircle.integral_haarAddCircle, Complex.real_smul, Complex.ofReal_inv]
    have h_lift : ∫ t : AddCircle T, star (E₀ t) * G₀ t =
        ∫ k in (-σ)..σ, (F : ℝ → ℂ) k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
      have h_eq_lift : (fun t : AddCircle T ↦ star (E₀ t) * G₀ t) =
          AddCircle.liftIoc T (-σ) (fun k : ℝ ↦ star (eFun k) * (F : ℝ → ℂ) k) := by
        ext t
        dsimp only [E₀, G₀, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
      rw [h_eq_lift, AddCircle.integral_liftIoc_eq_intervalIntegral, hσ_add]
      refine intervalIntegral.integral_congr fun k _ ↦ ?_
      have hstar : star (eFun k) = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
        dsimp only [eFun]
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [hstar, mul_comm]
    rw [h_lift, ← hF_Icc_eq x]
  have h_coeff : ∀ n : ℤ, AddCircle.fourierCoeff G (-n) = ((T : ℂ)⁻¹) * f ((n : ℝ) * Real.pi / σ) :=
    fun n ↦ by
      rw [AddCircle.fourierCoeff_congr_ae hG₀_mem.coeFn_toLp, AddCircle.fourierCoeff_liftIoc_eq,
        AddCircle.fourierCoeffOn_eq_integral, hσ_add]
      have h1div : ((1 / (σ - -σ) : ℝ) •
            ∫ k in (-σ)..σ,
              AddCircle.fourier (-(-n)) (k : AddCircle (σ - -σ)) • (F : ℝ → ℂ) k) =
          ((T : ℂ)⁻¹) * ∫ k in (-σ)..σ, (F : ℝ → ℂ) k *
            Complex.exp (Complex.I * (k : ℂ) * (((n : ℝ) * Real.pi / σ : ℝ) : ℂ)) := by
        rw [Complex.real_smul, show σ - -σ = T by dsimp only [T]; ring, one_div,
          Complex.ofReal_inv]
        congr 1
        refine intervalIntegral.integral_congr fun k _ ↦ ?_
        rw [neg_neg, smul_eq_mul, AddCircle.fourier_coe_apply, mul_comm _ ((F : ℝ → ℂ) k)]
        congr 2
        dsimp only [T]
        have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
        push_cast
        field_simp [hσc]
      rw [h1div, ← hF_Icc_eq ((n : ℝ) * Real.pi / σ)]
  have h_basis_inner : ∀ n : ℤ,
      ⟪Ex, AddCircle.fourierLp (T := T) 2 (-n)⟫_ℂ = (Real.sinc (σ * x - (n : ℝ) * Real.pi) : ℂ) :=
    fun n ↦ nyquist_circle_basis_inner hσ hE₀_mem n
  have h_neg := (Equiv.neg ℤ).hasSum_iff.mpr h_sum_inner
  simp only [innerSL_apply_apply] at h_neg
  rw [h_LHS] at h_neg
  have h_terms : (fun n : ℤ ↦ ⟪Ex, AddCircle.fourierCoeff G (-n) • AddCircle.fourierLp 2 (-n)⟫_ℂ) =
      fun n : ℤ ↦ ((T : ℂ)⁻¹) *
        (f ((n : ℝ) * Real.pi / σ) * (Real.sinc (σ * x - (n : ℝ) * Real.pi) : ℂ)) := by
    ext n
    rw [inner_smul_right, h_coeff n, h_basis_inner n]
    ring
  rw [show (fun y : ℤ ↦ ⟪Ex, AddCircle.fourierCoeff G y • AddCircle.fourierLp 2 y⟫_ℂ) ∘
      ⇑(Equiv.neg ℤ) =
      fun n : ℤ ↦ ⟪Ex, AddCircle.fourierCoeff G (-n) • AddCircle.fourierLp 2 (-n)⟫_ℂ from rfl,
    h_terms] at h_neg
  have h_mul := h_neg.mul_left (T : ℂ)
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
  simpa [mul_left_comm, ← mul_assoc, mul_inv_cancel₀ hT_ne] using h_mul

end NyquistSampling

/-! ### 7. Positive and Sharpness Witnesses -/

section Witnesses

/-- Exact spectral realization of `PaperLib.Complex.sinc`:
`angularInvFourier (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (2 : ℂ)⁻¹)) z` equals
`PaperLib.Complex.sinc z`. -/
theorem angularInvFourier_half_indicator_eq_sinc (z : ℂ) :
    angularInvFourier (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (2 : ℂ)⁻¹)) z =
      PaperLib.Complex.sinc z := by
  rw [angularInvFourier_apply]
  have hint_eq : (fun k : ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2 : ℂ)⁻¹) k *
          Complex.exp (Complex.I * (k : ℂ) * z)) =
      (Set.Icc (-1 : ℝ) 1).indicator
        (fun k : ℝ ↦ (2 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * z)) := by
    ext k; by_cases hk : k ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hk]
  rw [hint_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, ← Complex.sinc_eq_half_integral_exp z]

/-- Exact `L²` angular Fourier transform of `Real.sinc`:
`angularFourierL2` maps `x ↦ (Real.sinc x : ℂ)` a.e. to `2⁻¹ * 1_{[-1, 1]}`. -/
theorem angularFourierL2_sinc_ae_eq :
    (⇑(angularFourierL2 (isBandLimited_sinc.memLp_two.toLp (fun x : ℝ ↦ (Real.sinc x : ℂ)))) :
        ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (2 : ℂ)⁻¹) := by
  let F : ℝ → ℂ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (2 : ℂ)⁻¹)
  have hF_int : Integrable F volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hF_sq : Integrable (fun k : ℝ ↦ ‖F k‖ ^ 2) volume := by
    have hconst : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ ((2 : ℝ)⁻¹) ^ 2))
        volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine hconst.congr (.of_forall fun k ↦ ?_)
    by_cases hk : k ∈ Set.Icc (-1 : ℝ) 1
    · simp [F, hk]
    · simp [F, hk]
  have hF_mem : MemLp F 2 volume :=
    (memLp_two_iff_integrable_sq_norm hF_int.aestronglyMeasurable).mpr hF_sq
  have hsymm : angularFourierL2.symm (hF_mem.toLp F) =
      isBandLimited_sinc.memLp_two.toLp (fun x : ℝ ↦ (Real.sinc x : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_angularFourierL2_symm_toLp hF_int hF_mem,
      isBandLimited_sinc.memLp_two.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, angularInvFourier_half_indicator_eq_sinc, PaperLib.Complex.sinc_ofReal]
  have hfwd : angularFourierL2 (isBandLimited_sinc.memLp_two.toLp (fun x : ℝ ↦ (Real.sinc x : ℂ))) =
      hF_mem.toLp F := by
    rw [← hsymm, angularFourierL2.apply_symm_apply]
  rw [hfwd]
  exact hF_mem.coeFn_toLp

/-- Sharpness witness for the `MemLp _ 2` hypothesis in the converse Paley–Wiener theorem:
`z ↦ Complex.exp (Complex.I * z)` is entire of exponential type `1`, yet not band-limited at any
bandwidth `σ : ℝ` because it does not lie in `L²(ℝ)`. -/
theorem exists_entire_exp_bound_not_isBandLimited :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∃ C ≥ 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (1 * |z.im|)) ∧
      ∀ σ : ℝ, ¬ IsBandLimited σ (fun x : ℝ ↦ f (x : ℂ)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
  refine ⟨f, by fun_prop, ⟨1, zero_le_one, fun z ↦ ?_⟩, fun σ hbl ↦ ?_⟩
  · dsimp only [f]
    rw [one_mul, one_mul, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]
    rw [hre]
    exact neg_le_abs z.im
  · have hmem : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 volume := hbl.memLp_two
    have hsq : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
      refine hsq.congr (.of_forall fun x ↦ ?_)
      dsimp only [f]
      have hx : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
      rw [hx, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hlt : volume (Set.univ : Set ℝ) < ⊤ := by
      have hfin := hconst.measure_ge_lt_top (ε := 1) zero_lt_one
      simp at hfin
    simp at hlt

end Witnesses

end MeasureTheory
