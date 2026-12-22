module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Weighted-Hermite Bochner–Fourier Transforms and Gaussian Density Convolution

This module establishes the weighted-Hermite angular-frequency Bochner–Fourier transform formula
(Kim 2014, Lemma 2.1) together with its standard-normal specializations, the Bochner–Fourier
transform of a centered
Gaussian density, and the exact 1D Gaussian density convolution identity.

## Main declarations

* `MeasureTheory.integrable_exp_neg_mul_sq_mul_hermite`,
  `ProbabilityTheory.integrable_gaussianPDFReal_mul_hermite`: Lebesgue integrability of
  Gaussian-weighted probabilists' Hermite polynomials `Polynomial.hermite`.
* `MeasureTheory.bochnerFourier_exp_neg_mul_sq_mul_hermite`: Kim's general weighted-Hermite
  Bochner–Fourier identity for `u ↦ exp (-(c * u ^ 2 / 2)) * H_k(a * u)` (`0 < c < a ^ 2`).
* `MeasureTheory.bochnerFourier_gaussianPDFReal_zero_one_mul_hermite`,
  `MeasureTheory.bochnerFourier_gaussianPDFReal_mul_hermite_two_div_sqrt_three`,
  `MeasureTheory.bochnerFourier_gaussianPDFReal_sqrt_three_div_two_mul_hermite`: standard normal
  weighted-Hermite Bochner–Fourier formula and the explicit `(1, 2 / √3)` and `(√(3 / 2), 3 / √5)`
  specializations.
* `MeasureTheory.bochnerFourier_gaussianPDFReal_zero`: Bochner–Fourier transform of the centered
  Gaussian density `gaussianPDFReal 0 v` for `v ≠ 0`.
* `ProbabilityTheory.integral_gaussianPDFReal_mul_sub`,
  `ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub`: exact 1D Gaussian density convolution
  identities for positive variances `v₁ ≠ 0`, `v₂ ≠ 0`.
* `MeasureTheory.bochnerFourier_exp_neg_mul_sq_mul_hermite_zero`,
  `MeasureTheory.bochnerFourier_gaussianPDFReal_zero_one_eq_self`,
  `MeasureTheory.bochnerFourier_exp_neg_mul_sq_mul_hermite_boundary_ne`,
  `MeasureTheory.bochnerFourier_gaussianPDFReal_zero_var_ne`,
  `ProbabilityTheory.integral_gaussianPDFReal_zero_var_left_ne`: non-vacuity recovery at `k = 0`
  and sharpness witnesses at `c = a ^ 2` and `v₁ = 0` / `v = 0`.

## References

* Arlene K. H. Kim, Adityanand Guntuboyina, *Minimax bounds for estimating multivariate Gaussian
  location mixtures*, arXiv:2012.00444 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MeasureTheory

section Integrability

private lemma integrable_exp_neg_mul_sq_mul_eval {c : ℝ} (hc : 0 < c) (q : Polynomial ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-(c * u ^ 2 / 2)) * q.eval u) := by
  have hw_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hw_ne : c⁻¹.toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le.mpr hw_pos]
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 q (w := c⁻¹.toNNReal) hw_ne
  refine h.congr (.of_forall fun u ↦ ?_)
  dsimp only
  have hcoe : ((c⁻¹.toNNReal : ℝ≥0) : ℝ) = c⁻¹ := Real.coe_toNNReal _ hw_pos.le
  rw [sub_zero, hcoe, mul_comm]
  congr 2
  field_simp [hc.ne']

/-- A Gaussian-weighted probabilists' Hermite polynomial `u ↦ exp (-(c * u ^ 2 / 2)) * H_k(a * u)`
is Lebesgue-integrable on `ℝ` for every `0 < c`, `a : ℝ`, and `k : ℕ`. -/
theorem integrable_exp_neg_mul_sq_mul_hermite {c : ℝ} (hc : 0 < c) (a : ℝ) (k : ℕ) :
    Integrable (fun u : ℝ ↦
      Real.exp (-(c * u ^ 2 / 2)) * Polynomial.aeval (a * u) (Polynomial.hermite k)) := by
  let q : Polynomial ℝ := ((Polynomial.hermite k).map (Int.castRingHom ℝ)).comp
    (Polynomial.C a * Polynomial.X)
  have h := integrable_exp_neg_mul_sq_mul_eval hc q
  refine h.congr (.of_forall fun u ↦ ?_)
  dsimp only [q]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_map, Polynomial.aeval_def]
  rfl

end Integrability

section WeightedHermiteFourier

private lemma integrable_cexp_neg_mul_I_mul_exp_eval {c : ℝ} (hc : 0 < c) (t : ℝ)
    (q : Polynomial ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(c * u ^ 2 / 2)) * q.eval u : ℝ) : ℂ)) := by
  have hbase : Integrable (fun u : ℝ ↦ ‖Real.exp (-(c * u ^ 2 / 2)) * q.eval u‖) :=
    (integrable_exp_neg_mul_sq_mul_eval hc q).norm
  refine hbase.mono' (by fun_prop) (.of_forall fun u ↦ ?_)
  rw [norm_mul, show (-((u * t : ℝ) : ℂ) * Complex.I) = (((-(u * t) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

private lemma bochnerFourier_real_eq (f : ℝ → ℂ) (t : ℝ) :
    bochnerFourier f t =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) * f u := by
  rw [bochnerFourier_def, Module.finrank_self]
  congr 1
  · norm_num
  · refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring

private lemma bochnerFourier_const_mul_real (r : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (r : ℂ) * f u) t = (r : ℂ) * bochnerFourier f t := by
  rw [bochnerFourier_real_eq, bochnerFourier_real_eq]
  have hint :
      ∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) * ((r : ℂ) * f u) =
        (r : ℂ) * ∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) * f u := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    ring
  rw [hint, Complex.real_smul, Complex.real_smul]
  ring

private lemma bochnerFourier_exp_neg_mul_sq_mul_hermite_base_zero {c : ℝ} (hc : 0 < c)
    (a t : ℝ) :
    bochnerFourier (fun u : ℝ ↦
      (Real.exp (-(c * u ^ 2 / 2)) * Polynomial.aeval (a * u) (Polynomial.hermite 0) : ℂ)) t =
      ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.exp (-(t ^ 2 / (2 * c))) : ℝ) : ℂ) := by
  rw [bochnerFourier_real_eq]
  simp only [Polynomial.hermite_zero, map_one, Complex.ofReal_one, mul_one]
  have hrew :
      (∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-(c * u ^ 2 / 2)) : ℂ)) =
        ∫ u : ℝ, Complex.exp (Complex.I * (-t : ℂ) * (u : ℂ)) *
          Complex.exp (-((c / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have hre : (0 : ℝ) < ((c / 2 : ℝ) : ℂ).re := by simpa using half_pos hc
  have hfg := fourierIntegral_gaussian hre (-t : ℂ)
  rw [hrew, hfg, Complex.real_smul]
  have hratio : (Real.pi : ℂ) / ((c / 2 : ℝ) : ℂ) = ((2 * Real.pi / c : ℝ) : ℂ) := by
    push_cast
    field_simp [hc.ne']
  have hpi_c : 0 < 2 * Real.pi / c := div_pos (mul_pos two_pos Real.pi_pos) hc
  have hpow :
      ((Real.pi : ℂ) / ((c / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (((2 * Real.pi) ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hratio, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpi_c.le]
    congr 1
    rw [Real.div_rpow (mul_pos two_pos Real.pi_pos).le hc.le, div_eq_mul_inv,
      ← Real.rpow_neg hc.le]
  have hexp :
      Complex.exp (-(-t : ℂ) ^ 2 / (4 * ((c / 2 : ℝ) : ℂ))) =
        ((Real.exp (-(t ^ 2 / (2 * c))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hc.ne']
    ring
  rw [hpow, hexp, ← mul_assoc, ← Complex.ofReal_mul]
  have hpi_cancel : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ((2 * Real.pi) ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ))) = c ^ (-(1 / 2 : ℝ)) := by
    rw [← mul_assoc, ← Real.rpow_add (mul_pos two_pos Real.pi_pos)]
    norm_num
  rw [hpi_cancel]

private lemma bochnerFourier_exp_neg_mul_sq_mul_hermite_ibp_step {c : ℝ} (hc : 0 < c)
    (a t : ℝ) (m : ℕ) :
    bochnerFourier (fun u : ℝ ↦
      (Real.exp (-(c * u ^ 2 / 2)) *
        Polynomial.aeval (a * u) (Polynomial.hermite (m + 1)) : ℂ)) t =
      (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) *
          bochnerFourier (fun u : ℝ ↦
            (Real.exp (-(c * u ^ 2 / 2)) *
              Polynomial.aeval (a * u) (Polynomial.hermite m) : ℂ)) t +
        (((a ^ 2 - c) / c : ℝ) : ℂ) * (m : ℂ) *
          bochnerFourier (fun u : ℝ ↦
            (Real.exp (-(c * u ^ 2 / 2)) *
              Polynomial.aeval (a * u) (Polynomial.hermite (m - 1)) : ℂ)) t := by
  let pm : Polynomial ℝ := ((Polynomial.hermite m).map (Int.castRingHom ℝ)).comp
    (Polynomial.C a * Polynomial.X)
  let pm1 : Polynomial ℝ := ((Polynomial.hermite (m - 1)).map (Int.castRingHom ℝ)).comp
    (Polynomial.C a * Polynomial.X)
  have hpm_eval (u : ℝ) : pm.eval u = Polynomial.aeval (a * u) (Polynomial.hermite m) := by
    dsimp only [pm]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  have hpm1_eval (u : ℝ) :
      pm1.eval u = Polynomial.aeval (a * u) (Polynomial.hermite (m - 1)) := by
    dsimp only [pm1]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  let F : ℝ → ℂ := fun u ↦
    Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(c * u ^ 2 / 2)) * pm.eval u : ℝ) : ℂ)
  let T1 : ℝ → ℂ := fun u ↦
    Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(c * u ^ 2 / 2)) * pm.eval u : ℝ) : ℂ)
  let T2 : ℝ → ℂ := fun u ↦
    Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(c * u ^ 2 / 2)) * (Polynomial.X * pm).eval u : ℝ) : ℂ)
  let T3 : ℝ → ℂ := fun u ↦
    Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(c * u ^ 2 / 2)) * pm1.eval u : ℝ) : ℂ)
  let F' : ℝ → ℂ := fun u ↦
    (-Complex.I * (t : ℂ)) * T1 u - (c : ℂ) * T2 u + ((a * (m : ℝ) : ℝ) : ℂ) * T3 u
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have h_phase :
        HasDerivAt (fun v : ℝ ↦ Complex.exp (-((v * t : ℝ) : ℂ) * Complex.I))
          ((-Complex.I * (t : ℂ)) * Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I)) u := by
      have hlin0 : HasDerivAt (fun v : ℝ ↦ -(v : ℂ) * (t : ℂ) * Complex.I)
          (-(1 : ℂ) * (t : ℂ) * Complex.I) u :=
        (((hasDerivAt_id u).ofReal_comp.neg).mul_const (t : ℂ)).mul_const Complex.I
      have hlin : HasDerivAt (fun v : ℝ ↦ -((v * t : ℝ) : ℂ) * Complex.I)
          (-Complex.I * (t : ℂ)) u := by
        refine (hlin0.congr_of_eventuallyEq (.of_forall fun v ↦ ?_)).congr_deriv (by ring)
        push_cast
        ring
      exact (hlin.cexp.congr_deriv (by ring))
    have h_gauss :
        HasDerivAt (fun v : ℝ ↦ Real.exp (-(c * v ^ 2 / 2)))
          (-(c * u) * Real.exp (-(c * u ^ 2 / 2))) u := by
      have hpow : HasDerivAt (fun v : ℝ ↦ -(c * v ^ 2 / 2)) (-(c * u)) u := by
        have h2 := (((hasDerivAt_pow 2 u).const_mul c).div_const 2).neg
        convert h2 using 1
        ring
      convert hpow.exp using 1
      ring
    have h_herm :
        HasDerivAt (fun v : ℝ ↦ Polynomial.aeval (a * v) (Polynomial.hermite m))
          (a * ((m : ℝ) * Polynomial.aeval (a * u) (Polynomial.hermite (m - 1)))) u := by
      have hmul : HasDerivAt (fun v : ℝ ↦ a * v) a u := by
        simpa using (hasDerivAt_id u).const_mul a
      have hcomp := ((Polynomial.hermite m).hasDerivAt_aeval (a * u)).comp u hmul
      rw [Polynomial.derivative_hermite m, map_mul, map_natCast] at hcomp
      exact (hcomp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have h_real :
        HasDerivAt (fun v : ℝ ↦ Real.exp (-(c * v ^ 2 / 2)) * pm.eval v)
          (-(c * u) * Real.exp (-(c * u ^ 2 / 2)) * pm.eval u +
            Real.exp (-(c * u ^ 2 / 2)) * (a * ((m : ℝ) * pm1.eval u))) u := by
      have h_eq : (fun v : ℝ ↦ Real.exp (-(c * v ^ 2 / 2)) * pm.eval v) =
          fun v : ℝ ↦ Real.exp (-(c * v ^ 2 / 2)) *
            Polynomial.aeval (a * v) (Polynomial.hermite m) := by
        funext v
        rw [hpm_eval]
      rw [h_eq, hpm_eval, hpm1_eval]
      exact h_gauss.mul h_herm
    convert h_phase.mul h_real.ofReal_comp using 1
    dsimp only [F', T1, T2, T3]
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    push_cast
    ring
  have hT1 : Integrable T1 := integrable_cexp_neg_mul_I_mul_exp_eval hc t pm
  have hT2 : Integrable T2 := integrable_cexp_neg_mul_I_mul_exp_eval hc t (Polynomial.X * pm)
  have hT3 : Integrable T3 := integrable_cexp_neg_mul_I_mul_exp_eval hc t pm1
  have hF'_int : Integrable F' :=
    ((hT1.const_mul _).sub (hT2.const_mul _)).add (hT3.const_mul _)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv hF'_int hT1
  have hsplit :
      ∫ u : ℝ, F' u =
        (-Complex.I * (t : ℂ)) * (∫ u : ℝ, T1 u) - (c : ℂ) * (∫ u : ℝ, T2 u) +
          ((a * (m : ℝ) : ℝ) : ℂ) * (∫ u : ℝ, T3 u) := by
    have h12 : Integrable (fun u : ℝ ↦ (-Complex.I * (t : ℂ)) * T1 u - (c : ℂ) * T2 u) :=
      (hT1.const_mul _).sub (hT2.const_mul _)
    have h3 : Integrable (fun u : ℝ ↦ ((a * (m : ℝ) : ℝ) : ℂ) * T3 u) := hT3.const_mul _
    dsimp only [F']
    rw [integral_add h12 h3, integral_sub (hT1.const_mul _) (hT2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit] at hzero
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hJ2 :
      ∫ u : ℝ, T2 u =
        (-Complex.I * (t : ℂ) / (c : ℂ)) * (∫ u : ℝ, T1 u) +
          (((a * (m : ℝ) / c : ℝ) : ℂ)) * (∫ u : ℝ, T3 u) := by
    have hlin : (c : ℂ) * (∫ u : ℝ, T2 u) =
        (-Complex.I * (t : ℂ)) * (∫ u : ℝ, T1 u) + ((a * (m : ℝ) : ℝ) : ℂ) * (∫ u : ℝ, T3 u) := by
      linear_combination -hzero
    calc
      ∫ u : ℝ, T2 u = ((c : ℂ) * (∫ u : ℝ, T2 u)) / (c : ℂ) := by
        field_simp [hc_ne]
      _ = ((-Complex.I * (t : ℂ)) * (∫ u : ℝ, T1 u) +
            ((a * (m : ℝ) : ℝ) : ℂ) * (∫ u : ℝ, T3 u)) / (c : ℂ) := by rw [hlin]
      _ = (-Complex.I * (t : ℂ) / (c : ℂ)) * (∫ u : ℝ, T1 u) +
            (((a * (m : ℝ) / c : ℝ) : ℂ)) * (∫ u : ℝ, T3 u) := by
        push_cast
        field_simp [hc_ne]
  have hsucc_eq :
      (fun u : ℝ ↦ Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-(c * u ^ 2 / 2)) *
            Polynomial.aeval (a * u) (Polynomial.hermite (m + 1)) : ℂ)) =
        fun u : ℝ ↦ (a : ℂ) * T2 u - (m : ℂ) * T3 u := by
    funext u
    dsimp only [T2, T3]
    rw [Polynomial.hermite_succ m, Polynomial.derivative_hermite m, map_sub, map_mul,
      Polynomial.aeval_X, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_X,
      hpm_eval, hpm1_eval]
    push_cast
    ring
  rw [bochnerFourier_real_eq, bochnerFourier_real_eq, bochnerFourier_real_eq]
  have hI_succ :
      ∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-(c * u ^ 2 / 2)) *
            Polynomial.aeval (a * u) (Polynomial.hermite (m + 1)) : ℂ) =
        (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) * (∫ u : ℝ, T1 u) +
          (((a ^ 2 - c) / c : ℝ) : ℂ) * (m : ℂ) * (∫ u : ℝ, T3 u) := by
    rw [hsucc_eq, integral_sub (hT2.const_mul _) (hT3.const_mul _),
      integral_const_mul, integral_const_mul, hJ2]
    push_cast
    field_simp [hc_ne]
    ring
  have hT1_eq :
      (∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-(c * u ^ 2 / 2)) *
            Polynomial.aeval (a * u) (Polynomial.hermite m) : ℂ)) =
        ∫ u : ℝ, T1 u := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [T1]
    rw [hpm_eval]
    push_cast
    rfl
  have hT3_eq :
      (∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-(c * u ^ 2 / 2)) *
            Polynomial.aeval (a * u) (Polynomial.hermite (m - 1)) : ℂ)) =
        ∫ u : ℝ, T3 u := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [T3]
    rw [hpm1_eval]
    push_cast
    rfl
  rw [hI_succ, hT1_eq, hT3_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  ring

/-- **Weighted-Hermite Bochner–Fourier transform** (Kim 2014, Lemma 2.1): for `0 < c < a ^ 2`,
`k : ℕ`, and `t : ℝ`,
`bochnerFourier (u ↦ exp (-c u² / 2) * H_k(a u)) t` equals
`(-i)^k * ((a² - c) / c)^{k/2} * c^{-1/2} * exp (-t² / (2c)) * H_k(a t / √(c(a² - c)))`. -/
theorem bochnerFourier_exp_neg_mul_sq_mul_hermite {c a : ℝ} (hc : 0 < c) (hca : c < a ^ 2)
    (k : ℕ) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (Real.exp (-(c * u ^ 2 / 2)) *
      Polynomial.aeval (a * u) (Polynomial.hermite k) : ℂ)) t =
      (-Complex.I) ^ k * ((((a ^ 2 - c) / c) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-(t ^ 2 / (2 * c))) *
          Polynomial.aeval (a * t / Real.sqrt (c * (a ^ 2 - c)))
            (Polynomial.hermite k) : ℝ) : ℂ) := by
  have hdiff_pos : 0 < a ^ 2 - c := sub_pos.mpr hca
  have halpha_pos : 0 < (a ^ 2 - c) / c := div_pos hdiff_pos hc
  let y : ℝ := a * t / Real.sqrt (c * (a ^ 2 - c))
  let α : ℝ := (a ^ 2 - c) / c
  have h_alpha_half : α ^ (1 / 2 : ℝ) * y = a * t / c := by
    dsimp only [α, y]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hdiff_pos.le,
      Real.sqrt_mul hc.le]
    have hs1 : Real.sqrt c ≠ 0 := by positivity
    have hs2 : Real.sqrt (a ^ 2 - c) ≠ 0 := by positivity
    field_simp [hs1, hs2]
    rw [Real.sq_sqrt hc.le]
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [bochnerFourier_exp_neg_mul_sq_mul_hermite_base_zero hc a t]
    simp [Polynomial.hermite_zero]
  | one =>
    rw [bochnerFourier_exp_neg_mul_sq_mul_hermite_ibp_step hc a t 0,
      bochnerFourier_exp_neg_mul_sq_mul_hermite_base_zero hc a t]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_one, Polynomial.hermite_one,
      Polynomial.aeval_X, Nat.cast_one]
    change (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) *
        (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.exp (-(t ^ 2 / (2 * c))) : ℝ) : ℂ)) =
      (-Complex.I) * ((α ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-(t ^ 2 / (2 * c))) * y : ℝ) : ℂ)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    calc
      (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) *
          (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.exp (-(t ^ 2 / (2 * c))) : ℝ) : ℂ)) =
        (-Complex.I) * (((a * t / c : ℝ) : ℂ)) * ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) : ℝ) : ℂ) := by
        push_cast
        field_simp [hc_ne]
      _ = (-Complex.I) * ((α ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) * y : ℝ) : ℂ) := by
        rw [← h_alpha_half]
        push_cast
        ring
  | more n ih0 ih1 =>
    rw [bochnerFourier_exp_neg_mul_sq_mul_hermite_ibp_step hc a t (n + 1)]
    simp only [Nat.add_sub_cancel]
    rw [ih1, ih0]
    have hpow_succ1 :
        α ^ (((n + 2 : ℕ) : ℝ) / 2) = α ^ (1 / 2 : ℝ) * α ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add halpha_pos]
      congr 1
      push_cast
      ring
    have hpow_succ2 : α ^ (((n + 2 : ℕ) : ℝ) / 2) = α * α ^ ((n : ℝ) / 2) := by
      conv_lhs => rw [show ((n + 2 : ℕ) : ℝ) / 2 = 1 + (n : ℝ) / 2 by push_cast; ring]
      rw [Real.rpow_add halpha_pos, Real.rpow_one]
    have hI2 : (-Complex.I) ^ (n + 2) = -((-Complex.I) ^ n) := by
      rw [pow_add, pow_two]
      simp
    have hI1 : (-Complex.I) ^ (n + 2) = (-Complex.I) * (-Complex.I) ^ (n + 1) := by
      rw [pow_succ']
    rw [Polynomial.hermite_add_two n, map_sub, map_mul, Polynomial.aeval_X, map_mul, map_add,
      map_natCast, map_one, ← Nat.cast_add_one]
    change (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) *
        ((-Complex.I) ^ (n + 1) * ((α ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) *
            Polynomial.aeval y (Polynomial.hermite (n + 1)) : ℝ) : ℂ)) +
      ((α : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        ((-Complex.I) ^ n * ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) * Polynomial.aeval y (Polynomial.hermite n) : ℝ) : ℂ)) =
      (-Complex.I) ^ (n + 2) * ((α ^ (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-(t ^ 2 / (2 * c))) *
          (y * Polynomial.aeval y (Polynomial.hermite (n + 1)) -
            ((n + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.hermite n)) : ℝ) : ℂ)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hsub_split :
        (-Complex.I) ^ (n + 2) * ((α ^ (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) *
            (y * Polynomial.aeval y (Polynomial.hermite (n + 1)) -
              ((n + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.hermite n)) : ℝ) : ℂ) =
        (-Complex.I) ^ (n + 2) * ((α ^ (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) *
            (y * Polynomial.aeval y (Polynomial.hermite (n + 1))) : ℝ) : ℂ) -
        (-Complex.I) ^ (n + 2) * ((α ^ (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) *
            (((n + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.hermite n)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsub_split]
    have hterm1 :
        (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) *
          ((-Complex.I) ^ (n + 1) * ((α ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((Real.exp (-(t ^ 2 / (2 * c))) *
              Polynomial.aeval y (Polynomial.hermite (n + 1)) : ℝ) : ℂ)) =
        (-Complex.I) ^ (n + 2) * ((α ^ (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) *
            (y * Polynomial.aeval y (Polynomial.hermite (n + 1))) : ℝ) : ℂ) := by
      rw [hI1, hpow_succ1]
      have h_eq : ((a : ℂ) * (t : ℂ) / (c : ℂ)) = ((α ^ (1 / 2 : ℝ) * y : ℝ) : ℂ) := by
        rw [h_alpha_half]
        push_cast
        rfl
      calc
        (-Complex.I * (a : ℂ) * (t : ℂ) / (c : ℂ)) *
            ((-Complex.I) ^ (n + 1) * ((α ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Real.exp (-(t ^ 2 / (2 * c))) *
                Polynomial.aeval y (Polynomial.hermite (n + 1)) : ℝ) : ℂ)) =
          (-Complex.I) * ((a : ℂ) * (t : ℂ) / (c : ℂ)) *
            ((-Complex.I) ^ (n + 1) * ((α ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Real.exp (-(t ^ 2 / (2 * c))) *
                Polynomial.aeval y (Polynomial.hermite (n + 1)) : ℝ) : ℂ)) := by
          field_simp [hc_ne]
        _ = (-Complex.I) * ((α ^ (1 / 2 : ℝ) * y : ℝ) : ℂ) *
            ((-Complex.I) ^ (n + 1) * ((α ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Real.exp (-(t ^ 2 / (2 * c))) *
                Polynomial.aeval y (Polynomial.hermite (n + 1)) : ℝ) : ℂ)) := by rw [h_eq]
        _ = _ := by
          push_cast
          ring
    have hterm2 :
        ((α : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
          ((-Complex.I) ^ n * ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((Real.exp (-(t ^ 2 / (2 * c))) *
              Polynomial.aeval y (Polynomial.hermite n) : ℝ) : ℂ)) =
        -((-Complex.I) ^ (n + 2) * ((α ^ (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(t ^ 2 / (2 * c))) *
            (((n + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.hermite n)) : ℝ) : ℂ)) := by
      rw [hI2, hpow_succ2]
      push_cast
      ring
    rw [hterm1, hterm2]
    ring

/-- General `gaussianPDFReal 0 1` weighted-Hermite Bochner–Fourier transform: for `0 < s`,
`s ^ 2 < a ^ 2`, `k : ℕ`, and `t : ℝ`,
`bochnerFourier (u ↦ gaussianPDFReal 0 1 (s * u) * H_k(a * u)) t` equals
`(-i)^k * ((a² - s²) / s²)^{k/2} * s⁻¹ * gaussianPDFReal 0 1 (t / s) *`
`H_k(a t / (s √(a² - s²)))`. -/
theorem bochnerFourier_gaussianPDFReal_zero_one_mul_hermite {s a : ℝ} (hs : 0 < s)
    (hsa : s ^ 2 < a ^ 2) (k : ℕ) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 1 (s * u) *
      Polynomial.aeval (a * u) (Polynomial.hermite k) : ℂ)) t =
      (-Complex.I) ^ k * ((((a ^ 2 - s ^ 2) / s ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((s⁻¹ : ℝ) : ℂ) *
        ((gaussianPDFReal 0 1 (t / s) *
          Polynomial.aeval (a * t / (s * Real.sqrt (a ^ 2 - s ^ 2)))
            (Polynomial.hermite k) : ℝ) : ℂ) := by
  have hreal (u : ℝ) :
      gaussianPDFReal 0 1 (s * u) * Polynomial.aeval (a * u) (Polynomial.hermite k) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(s ^ 2 * u ^ 2 / 2)) *
            Polynomial.aeval (a * u) (Polynomial.hermite k)) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc]
    congr 2
    congr 2
    ring
  have hfun :
      (fun u : ℝ ↦ (gaussianPDFReal 0 1 (s * u) *
        Polynomial.aeval (a * u) (Polynomial.hermite k) : ℂ)) =
      fun u : ℝ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (Real.exp (-(s ^ 2 * u ^ 2 / 2)) *
          Polynomial.aeval (a * u) (Polynomial.hermite k) : ℂ) := by
    funext u
    have hc := congrArg (Complex.ofReal) (hreal u)
    simpa only [Complex.ofReal_mul] using hc
  rw [hfun, bochnerFourier_const_mul_real,
    bochnerFourier_exp_neg_mul_sq_mul_hermite (sq_pos_of_pos hs) hsa k t]
  have hs2_pow : (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  have hsqrt_eq : Real.sqrt (s ^ 2 * (a ^ 2 - s ^ 2)) = s * Real.sqrt (a ^ 2 - s ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hpdf : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / (2 * s ^ 2))) =
      gaussianPDFReal 0 1 (t / s) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    ring
  rw [hs2_pow, hsqrt_eq, ← hpdf]
  push_cast
  ring

/-- Specialization at `s = 1` and `a = 2 / √3`:
`bochnerFourier (u ↦ gaussianPDFReal 0 1 u * H_k((2 / √3) u)) t` equals
`(-i)^k * 3^{-k/2} * gaussianPDFReal 0 1 t * H_k(2 t)`. -/
theorem bochnerFourier_gaussianPDFReal_mul_hermite_two_div_sqrt_three (k : ℕ) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 1 u *
      Polynomial.aeval (2 / Real.sqrt 3 * u) (Polynomial.hermite k) : ℂ)) t =
      (-Complex.I) ^ k * (((3 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        ((gaussianPDFReal 0 1 t * Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) := by
  have hsa : (1 : ℝ) ^ 2 < (2 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := bochnerFourier_gaussianPDFReal_zero_one_mul_hermite zero_lt_one hsa k t
  simp only [one_mul, inv_one, one_pow, div_one, Complex.ofReal_one, mul_one] at h
  have hratio : (2 / Real.sqrt 3) ^ 2 - 1 = (3 : ℝ)⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpow : ((2 / Real.sqrt 3) ^ 2 - 1) ^ ((k : ℝ) / 2) = (3 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [hratio, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have harg : (2 / Real.sqrt 3) * t / Real.sqrt ((2 / Real.sqrt 3) ^ 2 - 1) = 2 * t := by
    rw [hratio, Real.sqrt_inv]
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsqrt3]
  rw [h, hpow, harg]

/-- Specialization at `s = √(3 / 2)` and `a = 3 / √5`:
`bochnerFourier (u ↦ gaussianPDFReal 0 1 (√(3/2) u) * H_k((3 / √5) u)) t` equals
`(-i)^k * 5^{-k/2} * √(2/3) * gaussianPDFReal 0 1 (√(2/3) t) * H_k(2 t)`. -/
theorem bochnerFourier_gaussianPDFReal_sqrt_three_div_two_mul_hermite (k : ℕ) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 1 (Real.sqrt (3 / 2) * u) *
      Polynomial.aeval (3 / Real.sqrt 5 * u) (Polynomial.hermite k) : ℂ)) t =
      (-Complex.I) ^ k * (((5 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        ((gaussianPDFReal 0 1 (Real.sqrt (2 / 3) * t) *
          Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) := by
  have hs : 0 < Real.sqrt (3 / 2) := by positivity
  have hsa : (Real.sqrt (3 / 2)) ^ 2 < (3 / Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := bochnerFourier_gaussianPDFReal_zero_one_mul_hermite hs hsa k t
  have hratio : ((3 / Real.sqrt 5) ^ 2 - (Real.sqrt (3 / 2)) ^ 2) / (Real.sqrt (3 / 2)) ^ 2 =
      (5 : ℝ)⁻¹ := by
    rw [Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpow :
      (((3 / Real.sqrt 5) ^ 2 - (Real.sqrt (3 / 2)) ^ 2) / (Real.sqrt (3 / 2)) ^ 2) ^
        ((k : ℝ) / 2) = (5 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [hratio, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hinv : (Real.sqrt (3 / 2))⁻¹ = Real.sqrt (2 / 3) := by
    rw [← Real.sqrt_inv]
    norm_num
  have hdiv : t / Real.sqrt (3 / 2) = Real.sqrt (2 / 3) * t := by
    rw [div_eq_inv_mul, hinv]
  have harg :
      (3 / Real.sqrt 5) * t /
        (Real.sqrt (3 / 2) * Real.sqrt ((3 / Real.sqrt 5) ^ 2 - (Real.sqrt (3 / 2)) ^ 2)) =
      2 * t := by
    have hsub : (3 / Real.sqrt 5) ^ 2 - (Real.sqrt (3 / 2)) ^ 2 = 3 / 10 := by
      rw [Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsub, ← Real.sqrt_mul (by norm_num)]
    have hprod : (3 / 2 : ℝ) * (3 / 10) = (3 / (2 * Real.sqrt 5)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hprod, Real.sqrt_sq (by positivity)]
    have hsqrt5 : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hsqrt5]
  rw [h, hpow, hinv, hdiv, harg]

/-- The Bochner–Fourier transform of the centered Gaussian density `gaussianPDFReal 0 v` (`v ≠ 0`)
is `t ↦ (2π)^{-1/2} * exp (-v t² / 2)`. -/
theorem bochnerFourier_gaussianPDFReal_zero {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 v u : ℂ)) t =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-((v : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [bochnerFourier_real_eq]
  have hint :
      ∫ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) * Complex.I) * (gaussianPDFReal 0 v u : ℂ) =
        ∫ u : ℝ, Complex.exp (((-t : ℝ) : ℂ) * (u : ℂ) * Complex.I) ∂(gaussianReal 0 v) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
    congr 2
    push_cast
    ring
  have hcf :
      ∫ u : ℝ, Complex.exp (((-t : ℝ) : ℂ) * (u : ℂ) * Complex.I) ∂(gaussianReal 0 v) =
        charFun (gaussianReal 0 v) (-t) := by
    rw [charFun_apply_real]
  rw [hint, hcf, charFun_gaussianReal, Complex.real_smul]
  have hexp :
      Complex.exp (((-t : ℝ) : ℂ) * (0 : ℝ) * Complex.I - (v : ℂ) * ((-t : ℝ) : ℂ) ^ 2 / 2) =
        ((Real.exp (-((v : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, ← Complex.ofReal_mul]

end WeightedHermiteFourier

end MeasureTheory

namespace ProbabilityTheory

section Integrability

/-- A centered Gaussian density evaluated at `s * u` times a probabilists' Hermite polynomial at
`a * u` is Lebesgue-integrable on `ℝ` whenever `v ≠ 0` and `s ≠ 0`. -/
theorem integrable_gaussianPDFReal_mul_hermite {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : s ≠ 0)
    (a : ℝ) (k : ℕ) :
    Integrable (fun u : ℝ ↦
      gaussianPDFReal 0 v (s * u) * Polynomial.aeval (a * u) (Polynomial.hermite k)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc : 0 < s ^ 2 / (v : ℝ) := div_pos (sq_pos_of_ne_zero hs) hv_pos
  have h := (MeasureTheory.integrable_exp_neg_mul_sq_mul_hermite hc a k).const_mul
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  refine h.congr (.of_forall fun u ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  rw [← mul_assoc]
  congr 2
  congr 1
  field_simp [hv_pos.ne']

end Integrability

section Convolution

/-- **One-dimensional Gaussian density convolution**: for `v₁ ≠ 0` and `v₂ ≠ 0`,
`∫ u, gaussianPDFReal m₁ v₁ (x - u) * gaussianPDFReal m₂ v₂ u` equals
`gaussianPDFReal (m₁ + m₂) (v₁ + v₂) x`. -/
theorem integral_gaussianPDFReal_mul_sub (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (x : ℝ) :
    ∫ u : ℝ, gaussianPDFReal m₁ v₁ (x - u) * gaussianPDFReal m₂ v₂ u =
      gaussianPDFReal (m₁ + m₂) (v₁ + v₂) x := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hv_sum_pos : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos hv₁_pos hv₂_pos
  let a : ℝ := ((v₁ : ℝ) + v₂) / (2 * (v₁ : ℝ) * (v₂ : ℝ))
  let c : ℝ := ((v₂ : ℝ) * (x - m₁) + (v₁ : ℝ) * m₂) / ((v₁ : ℝ) + v₂)
  let K : ℝ := (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ *
    Real.exp (-(x - (m₁ + m₂)) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))
  have hrew :
      (fun u : ℝ ↦ gaussianPDFReal m₁ v₁ (x - u) * gaussianPDFReal m₂ v₂ u) =
        fun u : ℝ ↦ K * Real.exp (-a * (u - c) ^ 2) := by
    funext u
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only [K]
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (_ * _), ← Real.exp_add]
    congr 2
    dsimp only [a, c]
    field_simp [hv₁_pos.ne', hv₂_pos.ne', hv_sum_pos.ne']
    ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-a * z ^ 2)) c,
    integral_gaussian a]
  rw [gaussianPDFReal_def]
  dsimp only [K, a]
  have hsqrt_a :
      Real.sqrt (Real.pi / (((v₁ : ℝ) + v₂) / (2 * (v₁ : ℝ) * (v₂ : ℝ)))) =
        Real.sqrt (2 * Real.pi * (v₁ : ℝ)) * Real.sqrt (2 * Real.pi * (v₂ : ℝ)) /
          Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)) := by
    have harg :
        Real.pi / (((v₁ : ℝ) + v₂) / (2 * (v₁ : ℝ) * (v₂ : ℝ))) =
          (2 * Real.pi * (v₁ : ℝ)) * (2 * Real.pi * (v₂ : ℝ)) /
            (2 * Real.pi * ((v₁ : ℝ) + v₂)) := by
      field_simp [hv₁_pos.ne', hv₂_pos.ne', hv_sum_pos.ne', Real.pi_pos.ne']
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hs1 : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) ≠ 0 := by positivity
  have hs2 : Real.sqrt (2 * Real.pi * (v₂ : ℝ)) ≠ 0 := by positivity
  rw [hsqrt_a, NNReal.coe_add]
  field_simp [hs1, hs2]

/-- Zero-mean specialization of `ProbabilityTheory.integral_gaussianPDFReal_mul_sub`: for
`v₁ ≠ 0` and `v₂ ≠ 0`,
`∫ u, gaussianPDFReal 0 v₁ (x - u) * gaussianPDFReal 0 v₂ u = gaussianPDFReal 0 (v₁ + v₂) x`. -/
theorem integral_gaussianPDFReal_zero_mul_sub {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (x : ℝ) :
    ∫ u : ℝ, gaussianPDFReal 0 v₁ (x - u) * gaussianPDFReal 0 v₂ u =
      gaussianPDFReal 0 (v₁ + v₂) x := by
  simpa only [zero_add] using integral_gaussianPDFReal_mul_sub 0 0 hv₁ hv₂ x

end Convolution

section Witnesses

/-- Sharpness witness for `integral_gaussianPDFReal_mul_sub`: when `v₁ = 0`, the left-hand side
vanishes identically while the right-hand side is strictly positive for any `v₂ ≠ 0`. -/
theorem integral_gaussianPDFReal_zero_var_left_ne (m₁ m₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0)
    (x : ℝ) :
    ∫ u : ℝ, gaussianPDFReal m₁ 0 (x - u) * gaussianPDFReal m₂ v₂ u ≠
      gaussianPDFReal (m₁ + m₂) (0 + v₂) x := by
  have hlhs : ∫ u : ℝ, gaussianPDFReal m₁ 0 (x - u) * gaussianPDFReal m₂ v₂ u = 0 := by
    simp [gaussianPDFReal_zero_var]
  have hrhs : 0 < gaussianPDFReal (m₁ + m₂) (0 + v₂) x := by
    rw [zero_add]
    exact gaussianPDFReal_pos (m₁ + m₂) v₂ x hv₂
  rw [hlhs]
  exact hrhs.ne

end Witnesses

end ProbabilityTheory

namespace MeasureTheory

section Witnesses

/-- Non-vacuity witness at `k = 0` (`H_0 = 1`): `bochnerFourier_exp_neg_mul_sq_mul_hermite`
recovers the explicit Bochner–Fourier transform of `u ↦ exp (-(c * u ^ 2 / 2))` for every
`0 < c`. -/
theorem bochnerFourier_exp_neg_mul_sq_mul_hermite_zero {c : ℝ} (hc : 0 < c) (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (Real.exp (-(c * u ^ 2 / 2)) : ℂ)) t =
      ((c ^ (-(1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / (2 * c))) : ℝ) : ℂ) := by
  have ha : c < (Real.sqrt (c + 1)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have h := bochnerFourier_exp_neg_mul_sq_mul_hermite hc ha 0 t
  simpa [Polynomial.hermite_zero] using h

/-- Non-vacuity recovery witness at `k = 0`: the `(1, 2 / √3)` weighted-Hermite specialization
recovers the self-Fourier fixed-point property of the standard normal density
`gaussianPDFReal 0 1`. -/
theorem bochnerFourier_gaussianPDFReal_zero_one_eq_self (t : ℝ) :
    bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 1 u : ℂ)) t =
      (gaussianPDFReal 0 1 t : ℂ) := by
  have h := bochnerFourier_gaussianPDFReal_mul_hermite_two_div_sqrt_three 0 t
  simpa [Polynomial.hermite_zero] using h

/-- Sharpness witness for `c < a ^ 2` in `bochnerFourier_exp_neg_mul_sq_mul_hermite`: at the
boundary `c = a ^ 2 = 1`, `k = 1`, and `t = 1`, the Bochner–Fourier transform equals
`-i * exp (-1 / 2) ≠ 0`, whereas the right-hand side formula evaluates to `0`. -/
theorem bochnerFourier_exp_neg_mul_sq_mul_hermite_boundary_ne :
    bochnerFourier (fun u : ℝ ↦
      (Real.exp (-((1 : ℝ) * u ^ 2 / 2)) *
        Polynomial.aeval ((1 : ℝ) * u) (Polynomial.hermite 1) : ℂ)) 1 ≠
      (-Complex.I) ^ 1 * ((((((1 : ℝ) ^ 2 - 1) / 1) ^ ((1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
        (((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-((1 : ℝ) ^ 2 / (2 * 1))) *
          Polynomial.aeval ((1 : ℝ) * 1 / Real.sqrt (1 * ((1 : ℝ) ^ 2 - 1)))
            (Polynomial.hermite 1) : ℝ) : ℂ)) := by
  have h_ibp := bochnerFourier_exp_neg_mul_sq_mul_hermite_ibp_step zero_lt_one 1 1 0
  have h0 := bochnerFourier_exp_neg_mul_sq_mul_hermite_base_zero zero_lt_one 1 1
  have hlhs_val :
      bochnerFourier (fun u : ℝ ↦
        (Real.exp (-((1 : ℝ) * u ^ 2 / 2)) *
          Polynomial.aeval ((1 : ℝ) * u) (Polynomial.hermite 1) : ℂ)) 1 =
        (-Complex.I) * ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [h_ibp, h0]
    simp
  have hrhs_val :
      (-Complex.I) ^ 1 * ((((((1 : ℝ) ^ 2 - 1) / 1) ^ ((1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
        (((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-((1 : ℝ) ^ 2 / (2 * 1))) *
          Polynomial.aeval ((1 : ℝ) * 1 / Real.sqrt (1 * ((1 : ℝ) ^ 2 - 1)))
            (Polynomial.hermite 1) : ℝ) : ℂ)) = 0 := by
    norm_num
  rw [hlhs_val, hrhs_val]
  refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- Sharpness witness for `hv : v ≠ 0` in `bochnerFourier_gaussianPDFReal_zero`: at `v = 0` and
`t = 0`, the left-hand side vanishes while the right-hand side is `(2π)^{-1/2} ≠ 0`. -/
theorem bochnerFourier_gaussianPDFReal_zero_var_ne :
    bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 0 u : ℂ)) 0 ≠
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(((0 : ℝ≥0) : ℝ) * (0 : ℝ) ^ 2 / 2)) : ℝ) : ℂ) := by
  have hlhs : bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 0 u : ℂ)) 0 = 0 := by
    simp [gaussianPDFReal_zero_var]
  have hrhs_pos :
      0 < (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(((0 : ℝ≥0) : ℝ) * (0 : ℝ) ^ 2 / 2)) := by
    positivity
  rw [hlhs]
  exact Ne.symm (Complex.ofReal_ne_zero.mpr hrhs_pos.ne')

end Witnesses

end MeasureTheory
