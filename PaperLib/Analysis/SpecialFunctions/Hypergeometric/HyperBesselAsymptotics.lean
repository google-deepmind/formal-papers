module

public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBesselMellin

import PaperLib.Analysis.Asymptotics.SteepestDescent2D
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import PaperLib.Analysis.SpecialFunctions.ShiftedSectorialStirling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Large-Argument Saddle-Point Asymptotics for Hyper-Bessel Functions

Establishes the leading large-argument asymptotic expansion of `Hypergeometric.hyperBessel` and
`Hypergeometric.normHyperBessel` for every order `m ≥ 2` and `∀ j, -1 < σ j`, together with
order-`1` consistency against classical Hankel asymptotics and phase-sign sharpness witnesses.

## Main declarations

* `Hypergeometric.hyperBesselAsympTheta`, `Hypergeometric.hyperBesselAsympTheta_def`,
  `Hypergeometric.hyperBesselAsympTheta_apply`, `Hypergeometric.hyperBesselAsympTheta_finOne`.
* `Hypergeometric.hyperBesselAsympLeading`, `Hypergeometric.hyperBesselAsympLeading_def`,
  `Hypergeometric.hyperBesselAsympLeading_apply`,
  `Hypergeometric.normHyperBesselAsympLeading`, `Hypergeometric.normHyperBesselAsympLeading_def`,
  `Hypergeometric.normHyperBesselAsympLeading_apply`,
  `Hypergeometric.hyperBesselAsympLeading_eq_mul_normHyperBesselAsympLeading`,
  `Hypergeometric.normHyperBesselAsympLeading_eq_mul_hyperBesselAsympLeading`.
* `Hypergeometric.hyperBesselAsympLeading_finOne`,
  `Hypergeometric.isBigO_hyperBessel_sub_hyperBesselAsympLeading_finOne`,
  `Hypergeometric.isLittleO_hyperBessel_sub_hyperBesselAsympLeading_finOne`.
* `Hypergeometric.isBigO_normHyperBessel_sub_normHyperBesselAsympLeading`,
  `Hypergeometric.isLittleO_normHyperBessel_sub_normHyperBesselAsympLeading`,
  `Hypergeometric.isBigO_hyperBessel_sub_hyperBesselAsympLeading`,
  `Hypergeometric.isLittleO_hyperBessel_sub_hyperBesselAsympLeading`.
* `Hypergeometric.not_hyperBesselAsymp_sign_plus_sum`,
  `Hypergeometric.not_hyperBesselAsymp_sign_plus_sum_finOne`.

## References

* R B Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel
  functions*, arXiv:2102.02663 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory Set
open scoped ComplexConjugate Interval Nat Real Topology

namespace Hypergeometric

/-! ### 1. Leading Asymptotic Models and Algebraic Relations -/

/-- Phase parameter `θ(σ) = -m / 2 - ∑ j, σ j` appearing in the large-argument cosine phase
of the hyper-Bessel function `J_σ^{(m)}`. -/
def hyperBesselAsympTheta {m : ℕ} (σ : Fin m → ℝ) : ℝ :=
  -((m : ℝ) / 2) - ∑ j : Fin m, σ j

/-- Function-level unfolding of `Hypergeometric.hyperBesselAsympTheta`. -/
theorem hyperBesselAsympTheta_def (m : ℕ) :
    (hyperBesselAsympTheta (m := m)) = fun σ : Fin m → ℝ ↦
      -((m : ℝ) / 2) - ∑ j : Fin m, σ j := by rfl

/-- Pointwise evaluation of `Hypergeometric.hyperBesselAsympTheta`. -/
theorem hyperBesselAsympTheta_apply {m : ℕ} (σ : Fin m → ℝ) :
    hyperBesselAsympTheta σ = -((m : ℝ) / 2) - ∑ j : Fin m, σ j := by rfl

/-- Order-`1` specialization of `Hypergeometric.hyperBesselAsympTheta`. -/
theorem hyperBesselAsympTheta_finOne (ν : ℝ) :
    hyperBesselAsympTheta ![ν] = -(1 / 2 : ℝ) - ν := by
  simp only [hyperBesselAsympTheta_apply, Nat.cast_one, Fin.sum_univ_one, Matrix.cons_val_zero]

/-- Leading large-argument asymptotic approximation of `Hypergeometric.hyperBessel σ x`. -/
def hyperBesselAsympLeading {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
    (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2) *
    Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
    Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
      Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1))

/-- Function-level unfolding of `Hypergeometric.hyperBesselAsympLeading`. -/
theorem hyperBesselAsympLeading_def {m : ℕ} (σ : Fin m → ℝ) :
    hyperBesselAsympLeading σ = fun x : ℝ ↦
      (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
        (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
        Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
          Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1)) := by rfl

/-- Pointwise evaluation of `Hypergeometric.hyperBesselAsympLeading`. -/
@[simp] theorem hyperBesselAsympLeading_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    hyperBesselAsympLeading σ x =
      (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
        (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
        Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
          Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1)) := by rfl

/-- Leading large-argument asymptotic approximation of `Hypergeometric.normHyperBessel σ x`. -/
def normHyperBesselAsympLeading {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
    (∏ j : Fin m, Real.Gamma (σ j + 1)) *
    (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j) *
    Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
    Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
      Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1))

/-- Function-level unfolding of `Hypergeometric.normHyperBesselAsympLeading`. -/
theorem normHyperBesselAsympLeading_def {m : ℕ} (σ : Fin m → ℝ) :
    normHyperBesselAsympLeading σ = fun x : ℝ ↦
      (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
        (∏ j : Fin m, Real.Gamma (σ j + 1)) *
        (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
        Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
          Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1)) := by rfl

/-- Pointwise evaluation of `Hypergeometric.normHyperBesselAsympLeading`. -/
@[simp] theorem normHyperBesselAsympLeading_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    normHyperBesselAsympLeading σ x =
      (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
        (∏ j : Fin m, Real.Gamma (σ j + 1)) *
        (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
        Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
          Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1)) := by rfl

/-- Proportionality between `Hypergeometric.hyperBesselAsympLeading` and
`Hypergeometric.normHyperBesselAsympLeading` for `0 < x` and `∀ j, -1 < σ j`. -/
theorem hyperBesselAsympLeading_eq_mul_normHyperBesselAsympLeading {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : 0 < x) :
    hyperBesselAsympLeading σ x =
      ((x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) / ∏ j : Fin m, Real.Gamma (σ j + 1)) *
        normHyperBesselAsympLeading σ x := by
  have hpos : 0 < x / ((m : ℝ) + 1) := div_pos hx (by positivity)
  have hgam_ne : (∏ j : Fin m, Real.Gamma (σ j + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ (Real.Gamma_pos_of_pos (by linarith [hσ j])).ne'
  rw [hyperBesselAsympLeading_apply, normHyperBesselAsympLeading_apply,
    show (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2) = (x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) *
      (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j) from by
      rw [← Real.rpow_add hpos]; congr 1; ring]
  field_simp [hgam_ne]

/-- Inverse proportionality expressing `Hypergeometric.normHyperBesselAsympLeading` in terms of
`Hypergeometric.hyperBesselAsympLeading` for `0 < x` and `∀ j, -1 < σ j`. -/
theorem normHyperBesselAsympLeading_eq_mul_hyperBesselAsympLeading {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : 0 < x) :
    normHyperBesselAsympLeading σ x =
      (∏ j : Fin m, Real.Gamma (σ j + 1)) * (x / ((m : ℝ) + 1)) ^ (-∑ j : Fin m, σ j) *
        hyperBesselAsympLeading σ x := by
  have hpos : 0 < x / ((m : ℝ) + 1) := div_pos hx (by positivity)
  have hgam_ne : (∏ j : Fin m, Real.Gamma (σ j + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ (Real.Gamma_pos_of_pos (by linarith [hσ j])).ne'
  rw [hyperBesselAsympLeading_eq_mul_normHyperBesselAsympLeading hσ hx]
  field_simp [hgam_ne]
  rw [mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]

/-! ### 2. Consistency at `m = 1` with Classical Bessel Asymptotics -/

/-- Exact evaluation of `Hypergeometric.hyperBesselAsympLeading` at `m = 1` in terms of
`Real.hankelPhase`. -/
theorem hyperBesselAsympLeading_finOne (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    hyperBesselAsympLeading ![ν] x =
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (Real.hankelPhase ν x) := by
  rw [hyperBesselAsympLeading_apply, hyperBesselAsympTheta_finOne]
  norm_num only
  rw [Real.cos_pi_div_two, mul_zero, Real.exp_zero, mul_one, Real.sin_pi_div_two, mul_one,
    show x + Real.pi * (-(1 / 2 : ℝ) - ν) / 2 = Real.hankelPhase ν x by
      rw [Real.hankelPhase_def]; ring]
  congr 1; refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  have hrpow (a : ℝ) (ha : 0 < a) : (a ^ (-(1 / 2 : ℝ))) ^ 2 = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [mul_pow, div_pow, mul_pow, hrpow _ (by positivity), hrpow _ (by positivity),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hx.ne']

private lemma isLittleO_rpow_mul_exp_of_lt {a b r : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a * Real.exp (x * r)) =o[atTop]
      (fun x : ℝ ↦ x ^ b * Real.exp (x * r)) := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (a - b)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).2 ε hε] with x hx hεx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    show x ^ a = x ^ (a - b) * x ^ b by rw [← Real.rpow_add hx]; congr 1; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_right hεx.le (by positivity)

/-- Order-`1` remainder bound `J_ν(x) - √(2/(πx)) cos(x - νπ/2 - π/4) = O(x^(-3/2))` for
`-1 / 2 < ν`. -/
theorem isBigO_hyperBessel_sub_hyperBesselAsympLeading_finOne {ν : ℝ} (hν : -1 / 2 < ν) :
    (fun x : ℝ ↦ hyperBessel ![ν] x - hyperBesselAsympLeading ![ν] x) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨C₁, hC₁, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  have hν_nr (k : ℕ) : ν + 1 + (k : ℝ) ≠ 0 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine isBigO_iff.mpr ⟨C₁ + Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [hyperBessel_finOne hν_nr x, hyperBesselAsympLeading_finOne ν hx0, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hrem₁ : |Real.besselJ ν x - Real.hankelCosApprox ν 1 x| ≤ C₁ * x ^ (-(3 / 2 : ℝ)) :=
    (hbd x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hC₁)
  have hsqrt : Real.sqrt (2 / (Real.pi * x)) * x⁻¹ =
      Real.sqrt (2 / Real.pi) * x ^ (-(3 / 2 : ℝ)) := by
    rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx0.le, mul_assoc,
      ← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 2; norm_num
  have hrem₂ : |Real.hankelCosApprox ν 1 x -
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (Real.hankelPhase ν x)| ≤
      (Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by
    rw [show Real.hankelCosApprox ν 1 x -
          Real.sqrt (2 / (Real.pi * x)) * Real.cos (Real.hankelPhase ν x) =
        -(Real.sqrt (2 / (Real.pi * x)) * Real.sin (Real.hankelPhase ν x) *
          Real.hankelCoeff ν 1 * x⁻¹) by
      rw [Real.hankelCosApprox_def, Real.hankelEvenPoly_def, Real.hankelOddPoly_def]
      simp [Real.hankelCoeff_zero]; ring, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (inv_nonneg.mpr hx0.le)]
    calc _ ≤ Real.sqrt (2 / (Real.pi * x)) * 1 * |Real.hankelCoeff ν 1| * x⁻¹ := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by
          rw [mul_one, mul_right_comm _ _ x⁻¹, hsqrt]; ring
  exact (abs_sub_le _ _ _).trans ((add_le_add hrem₁ hrem₂).trans_eq (by ring))

/-- Little-o order-`1` remainder bound relative to the `x^(-1/2)` envelope for `-1 / 2 < ν`. -/
theorem isLittleO_hyperBessel_sub_hyperBesselAsympLeading_finOne {ν : ℝ} (hν : -1 / 2 < ν) :
    (fun x : ℝ ↦ hyperBessel ![ν] x - hyperBesselAsympLeading ![ν] x) =o[atTop]
      (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) :=
  (isBigO_hyperBessel_sub_hyperBesselAsympLeading_finOne hν).trans_isLittleO (by
    simpa [mul_zero, Real.exp_zero, mul_one] using
      isLittleO_rpow_mul_exp_of_lt (r := 0) (by norm_num : -(3 / 2 : ℝ) < -(1 / 2 : ℝ)))

/-! ### 3. Upper-Ray Factorization and Uniform Stirling Error Bounds -/

private lemma add_I_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

private lemma add_I_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

private lemma norm_le_two_of_sub_one_le_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1) : ‖z‖ ≤ 2 := by
  have h := (norm_add_le (z - 1) 1).trans_eq (by rw [norm_one]); rw [sub_add_cancel] at h; linarith


private lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) {f : ι → ℂ} {ε : ℝ} (hε1 : ε ≤ 1)
    (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ ε) : ‖∏ i ∈ s, f i - 1‖ ≤ ((2 : ℝ) ^ s.card - 1) * ε := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show f a * ∏ i ∈ s, f i - 1 = f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) by ring]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have ht1 : ‖f a * (∏ i ∈ s, f i - 1)‖ ≤ 2 * (((2 : ℝ) ^ s.card - 1) * ε) := by
      rw [norm_mul]; exact mul_le_mul (norm_le_two_of_sub_one_le_one (ha1.trans hε1))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ha1).trans_eq (by rw [pow_succ]; ring))

private def hbPhi (κ : ℝ) (w : ℂ) : ℂ :=
  (κ : ℂ) * w * (1 - Complex.log w) + (Real.pi : ℂ) * Complex.I * w

private def hbPrefactor (m : ℕ) (σ : Fin m → ℝ) (x : ℝ) : ℂ :=
  (-2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (-(((m : ℝ) + 1) / 2)) *
    (x / ((m : ℝ) + 1)) ^ (-(((m : ℝ) + 1) / 2) - ∑ j : Fin m, σ j) : ℝ) : ℂ)

private def hbModel (m : ℕ) (σ : Fin m → ℝ) (x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((x / ((m : ℝ) + 1) : ℝ) : ℂ) * hbPhi ((m : ℝ) + 1) w) *
    Complex.exp (-(((((m : ℝ) + 1) / 2 + ∑ j : Fin m, σ j : ℝ) : ℂ)) * Complex.log w)

private def hbRayErr {m : ℕ} (σ : Fin m → ℝ) (u : ℂ) : ℂ :=
  (1 - Complex.exp (2 * Real.pi * Complex.I * u))⁻¹ * Complex.shiftedStirlingRatio 1 u *
    ∏ j : Fin m, Complex.shiftedStirlingRatio (σ j + 1) u

private lemma re_two_pi_I_mul (u : ℂ) :
    (2 * (Real.pi : ℂ) * Complex.I * u).re = -(2 * Real.pi * u.im) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * u = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * u) by
    push_cast; ring, Complex.re_ofReal_mul]; simp

private lemma sin_pi_mul_eq_sub_exp {u : ℂ} (hu : 0 < u.im) :
    (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u) = (-2 * Real.pi * Complex.I) *
      Complex.exp (Real.pi * Complex.I * u) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * u))⁻¹ := by
  let e := Complex.exp (Real.pi * Complex.I * u)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have he2 : Complex.exp (2 * Real.pi * Complex.I * u) = e * e := by
    rw [← Complex.exp_add]; congr 1; ring
  have h1ne : 1 - e * e ≠ 0 := fun h0 ↦ by
    have hnorm : ‖e * e‖ < 1 := by
      rw [← he2, Complex.norm_exp, re_two_pi_I_mul]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hu])
    rw [← sub_eq_zero.mp h0, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hsin : Complex.sin ((Real.pi : ℂ) * u) = e⁻¹ * (1 - e * e) * Complex.I / 2 := by
    rw [Complex.sin, show -((Real.pi : ℂ) * u) * Complex.I = -(Real.pi * Complex.I * u) by ring,
      show (Real.pi : ℂ) * u * Complex.I = Real.pi * Complex.I * u by ring, Complex.exp_neg]
    change (e⁻¹ - e) * Complex.I / 2 = _; field_simp [he0]
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * u) ≠ 0 := by
    rw [hsin]; simp [he0, h1ne, Complex.I_ne_zero]
  rw [div_eq_iff hsin_ne, hsin, he2, show (-2 * (Real.pi : ℂ) * Complex.I) * e *
      (1 - e * e)⁻¹ * (e⁻¹ * (1 - e * e) * Complex.I / 2) = (Real.pi : ℂ) * (e * e⁻¹) *
      ((1 - e * e)⁻¹ * (1 - e * e)) * (-(Complex.I * Complex.I)) by ring,
    mul_inv_cancel₀ he0, inv_mul_cancel₀ h1ne, Complex.I_mul_I]; ring

private lemma hyperBesselMellinKernel_upper_ray_eq {m : ℕ} (σ : Fin m → ℝ) {x : ℝ} (hx : 0 < x)
    {ξ s₀ : ℝ} (hs₀ : 0 < s₀) : let κ : ℝ := (m : ℝ) + 1; let X : ℝ := x / κ
    let w : ℂ := (ξ : ℂ) + (s₀ : ℂ) * Complex.I
    hyperBesselMellinKernel σ x ((X : ℂ) * w) =
      hbPrefactor m σ x * hbModel m σ x w * hbRayErr σ ((X : ℂ) * w) := by
  intro κ X w; have hX : 0 < X := div_pos hx (by positivity); let u : ℂ := (X : ℂ) * w
  have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [w] at this; linarith
  have hu_im : 0 < u.im := by dsimp [u, w]; simp [mul_pos hX hs₀]
  let L (a : ℝ) : ℂ := (u + (a : ℂ) - 1 / 2) * Complex.log u - u + (Real.log (2 * Real.pi) / 2 : ℝ)
  have hG_inv (a : ℝ) :
      (Complex.Gamma (u + (a : ℂ)))⁻¹ = Complex.exp (-L a) * Complex.shiftedStirlingRatio a u := by
    have ha : Complex.Gamma (u + (a : ℂ)) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
      have := congrArg Complex.im hk; simp at this; linarith
    rw [Complex.shiftedStirlingRatio_apply]; dsimp [L]; rw [Complex.exp_neg]; field_simp [ha]
  have hGj (j : Fin m) : (Complex.Gamma ((σ j : ℂ) + 1 + u))⁻¹ =
      Complex.exp (-L (σ j + 1)) * Complex.shiftedStirlingRatio (σ j + 1) u := by
    rw [show (σ j : ℂ) + 1 + u = u + ((σ j + 1 : ℝ) : ℂ) by push_cast; ring]; exact hG_inv _
  rw [hyperBesselMellinKernel_apply, show (X : ℂ) * w = u from rfl, sin_pi_mul_eq_sub_exp hu_im,
    mul_inv, ← Finset.prod_inv_distrib, show (Complex.Gamma (u + 1))⁻¹ =
      Complex.exp (-L 1) * Complex.shiftedStirlingRatio 1 u by simpa using hG_inv 1]
  simp_rw [hGj, Finset.prod_mul_distrib]
  rw [show (((x / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (((m : ℂ) + 1) * u)) =
      Complex.exp ((Real.log X : ℂ) * ((κ : ℂ) * u)) by
    rw [show x / ((m : ℝ) + 1) = X from rfl, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hX.ne'), ← Complex.ofReal_log hX.le]; congr 1
    dsimp [κ]; push_cast; ring]
  have hexp_all : Complex.exp (Real.pi * Complex.I * u) * Complex.exp (-L 1) *
        (∏ j : Fin m, Complex.exp (-L (σ j + 1))) * Complex.exp ((Real.log X : ℂ) * ((κ : ℂ) * u)) =
      (((2 * Real.pi) ^ (-(((m : ℝ) + 1) / 2)) *
        X ^ (-(((m : ℝ) + 1) / 2) - ∑ j : Fin m, σ j) : ℝ) : ℂ) * hbModel m σ x w := by
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Complex.ofReal_mul, Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi),
      Real.rpow_def_of_pos hX, Complex.ofReal_exp, Complex.ofReal_exp]
    dsimp [hbModel]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [show ∑ j : Fin m, -L (σ j + 1) = -(m : ℂ) * u * Complex.log u - ((m : ℂ) / 2 +
        ∑ j : Fin m, (σ j : ℂ)) * Complex.log u + (m : ℂ) * u - (m : ℂ) *
        (Real.log (2 * Real.pi) / 2 : ℝ) by
      simp_rw [show ∀ j : Fin m, -L (σ j + 1) = (-u * Complex.log u - (1 / 2 : ℂ) * Complex.log u +
          u - (Real.log (2 * Real.pi) / 2 : ℝ)) - (σ j : ℂ) * Complex.log u from fun j ↦ by
        dsimp [L]; push_cast; ring, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]; ring]
    dsimp [L, hbPhi, u, X, κ]; rw [Complex.log_ofReal_mul hX hw0]
    push_cast; field_simp [Nat.cast_add_one_ne_zero m]; ring
  rw [show (-2 * (Real.pi : ℂ) * Complex.I) * Complex.exp (Real.pi * Complex.I * u) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * u))⁻¹ * (Complex.exp (-L 1) *
      Complex.shiftedStirlingRatio 1 u * ((∏ j : Fin m, Complex.exp (-L (σ j + 1))) *
        ∏ j : Fin m, Complex.shiftedStirlingRatio (σ j + 1) u)) *
      Complex.exp ((Real.log X : ℂ) * ((κ : ℂ) * u)) = (-2 * (Real.pi : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * Complex.I * u) * Complex.exp (-L 1) * (∏ j : Fin m,
        Complex.exp (-L (σ j + 1))) * Complex.exp ((Real.log X : ℂ) * ((κ : ℂ) * u))) *
      hbRayErr σ u by dsimp [hbRayErr]; ring, hexp_all]; dsimp [hbPrefactor]; ring

private lemma exists_norm_hbRayErr_sub_one_le {m : ℕ} {σ : Fin m → ℝ} {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 0) (hcσ : ∀ j : Fin m, 0 < σ j + 1 + c) : ∃ S₀ ≥ 1, ∃ C_E ≥ 0,
      ∀ u : ℂ, c ≤ u.re → S₀ ≤ u.im → ‖hbRayErr σ u - 1‖ ≤ C_E / u.im ∧ ‖hbRayErr σ u‖ ≤ 2 := by
  obtain ⟨R_base, hR_base, C_base, hC_base, hbd_base⟩ :=
    Complex.exists_norm_shiftedStirlingRatio_sub_one_le 1
  choose Rj hRj Cj hCj hbdj using fun j : Fin m ↦
    Complex.exists_norm_shiftedStirlingRatio_sub_one_le (σ j + 1)
  let C_max : ℝ := max (max 1 C_base) (∑ j : Fin m, Cj j)
  have hC_max : 1 ≤ C_max := le_trans (le_max_left _ _) (le_max_left _ _)
  let K_tot : ℝ := 1 + 2 * C_max + 4 * (((2 : ℝ) ^ m - 1) * C_max)
  have hK_nn : 0 ≤ K_tot := by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ m - 1) * C_max :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_two_pow)) (by positivity); positivity
  have hRj_nn : 0 ≤ ∑ j : Fin m, Rj j := Finset.sum_nonneg fun j _ ↦ by linarith [hRj j]
  refine ⟨2 + R_base + (∑ j : Fin m, Rj j) + 2 * C_max + K_tot, by linarith, K_tot, hK_nn, ?_⟩
  intro u huc huS; have hu_im : 0 < u.im := by linarith
  have hu_norm : u.im ≤ ‖u‖ := (le_abs_self u.im).trans (Complex.abs_im_le_norm u)
  let e := Complex.exp (2 * Real.pi * Complex.I * u)
  have hsin_err : ‖(1 - e)⁻¹ - 1‖ ≤ 1 / u.im := by
    have hnorm_e : ‖e‖ = Real.exp (-(2 * Real.pi * u.im)) := by
      dsimp [e]; rw [Complex.norm_exp, re_two_pi_I_mul]
    have hexp_inv : Real.exp (-(2 * Real.pi * u.im)) ≤ (2 * Real.pi * u.im)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      linarith [Real.add_one_le_exp (2 * Real.pi * u.im)]
    have h1_ge : 1 / 2 ≤ ‖1 - e‖ := by
      have hexp_le : Real.exp (-(2 * Real.pi * u.im)) ≤ 1 / 2 := hexp_inv.trans
        (((inv_le_inv₀ (by positivity) two_pos).mpr
          (by nlinarith [Real.two_le_pi])).trans_eq (by norm_num))
      have h1 := norm_sub_norm_le 1 e; rw [norm_one, hnorm_e] at h1; linarith
    rw [show (1 - e)⁻¹ - 1 = e / (1 - e) by
      field_simp [norm_pos_iff.mp (by linarith)]; ring, norm_div, hnorm_e]
    refine (div_le_div₀ (by positivity) hexp_inv (by norm_num) h1_ge).trans ?_
    rw [show (2 * Real.pi * u.im)⁻¹ / (1 / 2) = (Real.pi * u.im)⁻¹ by ring, one_div,
      inv_le_inv₀ (mul_pos Real.pi_pos hu_im) hu_im]; nlinarith [Real.two_le_pi]
  have hbase_err : ‖Complex.shiftedStirlingRatio 1 u - 1‖ ≤ C_max / u.im :=
    (hbd_base u hu_im (by simp; linarith [hc.1]) (by linarith)).trans (div_le_div₀ (by positivity)
      (le_trans (le_max_right _ _) (le_max_left _ _)) hu_im hu_norm)
  have hj_err : ∀ j ∈ Finset.univ,
      ‖Complex.shiftedStirlingRatio (σ j + 1) u - 1‖ ≤ C_max / u.im := fun j _ ↦
    (hbdj j u hu_im (by simp; linarith [hcσ j]) (by
      have := Finset.single_le_sum (fun i _ ↦ (by linarith [hRj i] : 0 ≤ Rj i)) (Finset.mem_univ j)
      linarith)).trans (div_le_div₀ (by positivity) ((Finset.single_le_sum (fun i _ ↦ hCj i)
      (Finset.mem_univ j)).trans (le_max_right _ _)) hu_im hu_norm)
  have hCmax_le : C_max / u.im ≤ 1 / 2 := (div_le_iff₀ hu_im).mpr (by linarith)
  have hprod_err : ‖(∏ j : Fin m, Complex.shiftedStirlingRatio (σ j + 1) u) - 1‖ ≤
      (((2 : ℝ) ^ m - 1) * C_max) / u.im := by
    simpa [Finset.card_univ, Fintype.card_fin, mul_div_assoc] using
      norm_prod_sub_one_le Finset.univ (hCmax_le.trans (by norm_num)) hj_err
  let p₁ : ℂ := (1 - e)⁻¹; let p₂ : ℂ := Complex.shiftedStirlingRatio 1 u
  let p₃ : ℂ := ∏ j : Fin m, Complex.shiftedStirlingRatio (σ j + 1) u
  have hp₁ := norm_le_two_of_sub_one_le_one
    (hsin_err.trans (div_le_one_of_le₀ (by linarith) hu_im.le))
  have hp₂ := norm_le_two_of_sub_one_le_one (hbase_err.trans (hCmax_le.trans (by norm_num)))
  have herr : ‖hbRayErr σ u - 1‖ ≤ K_tot / u.im := by
    rw [show hbRayErr σ u - 1 = p₁ * p₂ * (p₃ - 1) + p₁ * (p₂ - 1) + (p₁ - 1) by
      dsimp [hbRayErr, p₁, p₂, p₃, e]; ring]
    have h3 : ‖p₁ * p₂ * (p₃ - 1)‖ ≤ 4 * (((2 : ℝ) ^ m - 1) * C_max) / u.im := by
      rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hp₁ hp₂ (norm_nonneg _)
        (by positivity)) hprod_err (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : ‖p₁ * (p₂ - 1)‖ ≤ 2 * C_max / u.im := by
      rw [norm_mul]
      exact (mul_le_mul hp₁ hbase_err (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add h3 h2) hsin_err).trans_eq (by dsimp [K_tot]; ring))
  exact ⟨herr, norm_le_two_of_sub_one_le_one
    (herr.trans (div_le_one_of_le₀ (by linarith) hu_im.le))⟩

/-! ### 4. Saddle-Point Phase Geometry and Local Gaussian Integrals -/

private lemma saddle_trig_bounds {κ : ℝ} (hκ : 3 ≤ κ) :
    let θ := Real.pi / κ; let t₀ := Real.cos θ; let s₀ := Real.sin θ
    let w₀ : ℂ := (t₀ : ℂ) + (s₀ : ℂ) * Complex.I
    1 / 2 ≤ t₀ ∧ t₀ < 1 ∧ 0 < s₀ ∧ s₀ < 1 ∧ ‖w₀‖ = 1 ∧
      Complex.log w₀ = (θ : ℂ) * Complex.I ∧ hbPhi κ w₀ = (κ : ℂ) * w₀ := by
  intro θ t₀ s₀ w₀; have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hκ
  have hθ_lt : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have ht₀_ge : 1 / 2 ≤ t₀ := Real.cos_pi_div_three ▸ Real.strictAntiOn_cos.antitoneOn
    ⟨hθ_pos.le, hθ_lt.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
  have hw₀_exp : w₀ = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [w₀, t₀, s₀]; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hw₀_log : Complex.log w₀ = (θ : ℂ) * Complex.I :=
    hw₀_exp ▸ Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith)
  refine ⟨ht₀_ge, Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos, Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt,
    by nlinarith [ht₀_ge, Real.sin_sq_add_cos_sq θ], by rw [hw₀_exp, Complex.norm_exp]; simp,
    hw₀_log, by dsimp [hbPhi]; rw [hw₀_log]; dsimp [θ]; push_cast
                field_simp [Complex.ofReal_ne_zero.mpr (by linarith : κ ≠ 0)]; ring⟩

private lemma hb_w0_inv_re (κ : ℝ) :
    (((Real.cos (Real.pi / κ) : ℂ) + (Real.sin (Real.pi / κ) : ℂ) * Complex.I)⁻¹).re =
      Real.cos (Real.pi / κ) := by
  rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, show Complex.normSq ((Real.cos (Real.pi / κ) : ℂ) +
      (Real.sin (Real.pi / κ) : ℂ) * Complex.I) = 1 by
      rw [Complex.normSq_apply, add_I_re, add_I_im, ← sq, ← sq, Real.cos_sq_add_sin_sq],
    inv_one, mul_one, add_I_re]

private lemma hb_quad_coeff_re (κ y : ℝ) :
    ((κ : ℂ) / (2 * ((Real.cos (Real.pi / κ) : ℂ) +
        (Real.sin (Real.pi / κ) : ℂ) * Complex.I)) * (y : ℂ) ^ 2).re =
      (κ * Real.cos (Real.pi / κ) / 2) * y ^ 2 := by
  rw [show (κ : ℂ) / (2 * ((Real.cos (Real.pi / κ) : ℂ) +
        (Real.sin (Real.pi / κ) : ℂ) * Complex.I)) * (y : ℂ) ^ 2 = ((κ / 2 * y ^ 2 : ℝ) : ℂ) *
      (((Real.cos (Real.pi / κ) : ℂ) + (Real.sin (Real.pi / κ) : ℂ) * Complex.I)⁻¹) by
    push_cast; rw [div_eq_mul_inv, mul_inv]; ring, Complex.re_ofReal_mul, hb_w0_inv_re]; ring

private lemma hasDerivAt_hbPhi (κ : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (hbPhi κ) (-(κ : ℂ) * Complex.log z + (Real.pi : ℂ) * Complex.I) z := by
  refine ((((hasDerivAt_id z).const_mul (κ : ℂ)).mul
    (by simpa using (Complex.hasDerivAt_log hz).const_sub 1)).add
    ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) * Complex.I))).congr_deriv ?_
  simp only [id_eq]; field_simp [Complex.slitPlane_ne_zero hz]; ring

private lemma hasDerivAt_hbPhi_re_ray (κ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (hbPhi κ ((t : ℂ) + (s₀ : ℂ) * Complex.I)).re)
      (-(κ / 2) * Real.log (ξ ^ 2 + s₀ ^ 2)) ξ := by
  let w : ℂ := (ξ : ℂ) + (s₀ : ℂ) * Complex.I
  have hslit : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [add_I_im]; exact hs₀.ne'))
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ (by simpa using
    ((hasDerivAt_hbPhi κ hslit).comp (ξ : ℂ) ((hasDerivAt_id (ξ : ℂ)).add_const
      ((s₀ : ℂ) * Complex.I))).comp_ofReal)).congr_deriv ?_
  have hlog : Real.log (ξ ^ 2 + s₀ ^ 2) = 2 * Real.log ‖w‖ := by
    have h1 := Complex.sq_norm_sub_sq_re w; rw [add_I_re, add_I_im] at h1
    rw [show ξ ^ 2 + s₀ ^ 2 = ‖w‖ ^ 2 by linarith, Real.log_pow]; norm_num
  rw [Complex.reCLM_apply]; simp [Complex.log_re, hlog]; ring

private lemma hbPhi_re_outer_bounds {κ : ℝ} (hκ : 3 ≤ κ) :
    let t₀ := Real.cos (Real.pi / κ); let s₀ := Real.sin (Real.pi / κ); let δ := t₀ / 4
    (∃ η_L > 0, ∀ ξ ∈ Icc (-t₀) (t₀ - δ),
      (hbPhi κ ((ξ : ℂ) + (s₀ : ℂ) * Complex.I)).re ≤ κ * t₀ - η_L) ∧
    (∃ η_R > 0, ∃ γ > 0, ∀ ξ ≥ t₀ + δ,
      (hbPhi κ ((ξ : ℂ) + (s₀ : ℂ) * Complex.I)).re ≤ κ * t₀ - η_R - γ * (ξ - (t₀ + δ))) := by
  intro t₀ s₀ δ; obtain ⟨ht₀_ge, _, hs₀_pos, _, _, _, hphi₀⟩ := saddle_trig_bounds hκ
  have ht₀_nn : 0 ≤ t₀ := by linarith [ht₀_ge]
  let f (ξ : ℝ) := (hbPhi κ ((ξ : ℂ) + (s₀ : ℂ) * Complex.I)).re
  let f' (ξ : ℝ) := -(κ / 2) * Real.log (ξ ^ 2 + s₀ ^ 2)
  have hf_d (ξ : ℝ) : HasDerivAt f (f' ξ) ξ := hasDerivAt_hbPhi_re_ray κ hs₀_pos ξ
  have hsq_id : t₀ ^ 2 + s₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / κ)
  have hft₀ : f t₀ = κ * t₀ := by dsimp [f]; rw [hphi₀, Complex.re_ofReal_mul, add_I_re]
  have hmvt {a b : ℝ} (hab : a < b) : ∃ ζ ∈ Ioo a b, f' ζ = (f b - f a) / (b - a) :=
    exists_hasDerivAt_eq_slope f f' hab (continuous_iff_continuousAt.mpr fun ξ ↦
      (hf_d ξ).continuousAt).continuousOn fun t _ ↦ hf_d t
  have hinc {a b : ℝ} (ha : -t₀ ≤ a) (hab : a < b) (hb : b ≤ t₀) : f a < f b := by
    obtain ⟨ζ, hζ, hs⟩ := hmvt hab
    have := Real.log_neg (by positivity : 0 < ζ ^ 2 + s₀ ^ 2) (by nlinarith [hζ.1, hζ.2])
    have : 0 < f' ζ := by dsimp [f']; nlinarith
    rw [hs, lt_div_iff₀ (sub_pos.mpr hab)] at this; linarith
  have hηL : 0 < κ * t₀ - f (t₀ - δ) := by
    have := hinc (by dsimp [δ]; linarith) (by dsimp [δ]; linarith : t₀ - δ < t₀) le_rfl; linarith
  have hηR : 0 < κ * t₀ - f (t₀ + δ) := by
    obtain ⟨ζ, hζ, hs⟩ := hmvt (by dsimp [δ]; linarith : t₀ < t₀ + δ)
    have : 1 < ζ ^ 2 + s₀ ^ 2 := by dsimp [δ] at hζ; nlinarith [hζ.1, ht₀_nn, hsq_id]
    have := Real.log_pos this; have : f' ζ < 0 := by dsimp [f']; nlinarith
    rw [hs, hft₀, show t₀ + δ - t₀ = δ by ring, div_lt_iff₀ (by dsimp [δ]; linarith)] at this
    linarith
  have hγ : 0 < (κ / 2) * Real.log ((t₀ + δ) ^ 2 + s₀ ^ 2) := by
    have := Real.log_pos (by dsimp [δ]; nlinarith [ht₀_nn, hsq_id] : 1 < (t₀ + δ) ^ 2 + s₀ ^ 2)
    nlinarith
  refine ⟨⟨κ * t₀ - f (t₀ - δ), hηL, fun ξ hξ ↦ hξ.2.eq_or_lt.elim (fun h ↦ by rw [h]; linarith)
      fun hLt ↦ by linarith [hinc hξ.1 hLt (by dsimp [δ]; linarith)]⟩,
    ⟨κ * t₀ - f (t₀ + δ), hηR, (κ / 2) * Real.log ((t₀ + δ) ^ 2 + s₀ ^ 2), hγ, fun ξ hξ ↦ ?_⟩⟩
  rcases eq_or_lt_of_le hξ with rfl | hLt; · linarith
  obtain ⟨ζ, hζ, hs⟩ := hmvt hLt
  have hlog_le : Real.log ((t₀ + δ) ^ 2 + s₀ ^ 2) ≤ Real.log (ζ ^ 2 + s₀ ^ 2) :=
    Real.log_le_log (by positivity) (by dsimp [δ] at hζ ⊢; nlinarith [hζ.1, ht₀_nn])
  have hf'_le : f' ζ ≤ -((κ / 2) * Real.log ((t₀ + δ) ^ 2 + s₀ ^ 2)) := by dsimp [f']; nlinarith
  rw [hs, div_le_iff₀ (sub_pos.mpr hLt)] at hf'_le; linarith

private lemma hbPhi_inner_quadratic_error {κ : ℝ} (hκ : 3 ≤ κ)
    {y : ℝ} (hy : |y| ≤ Real.cos (Real.pi / κ) / 4) :
    let t₀ := Real.cos (Real.pi / κ); let s₀ := Real.sin (Real.pi / κ)
    let w₀ : ℂ := (t₀ : ℂ) + (s₀ : ℂ) * Complex.I
    ‖hbPhi κ (w₀ + (y : ℂ)) - ((κ : ℂ) * w₀ - ((κ : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2)‖ ≤
      κ * |y| ^ 3 ∧ (hbPhi κ (w₀ + (y : ℂ))).re ≤ κ * t₀ - (κ / 8) * y ^ 2 := by
  intro t₀ s₀ w₀
  obtain ⟨ht₀_ge, _, hs₀_pos, _, hw₀_norm, hw₀_log, hphi₀⟩ := saddle_trig_bounds hκ
  let G (s : ℝ) := hbPhi κ (w₀ + (s : ℂ)) - (κ : ℂ) * w₀ + ((κ : ℂ) / (2 * w₀)) * (s : ℂ) ^ 2
  let G' (s : ℝ) := -(κ : ℂ) * (Complex.log (w₀ + (s : ℂ)) - Complex.log w₀ - (s : ℂ) / w₀)
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hslit (r : ℝ) : w₀ + (r : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr
    (by rw [Complex.add_im, add_I_im, Complex.ofReal_im, add_zero]; exact hs₀_pos.ne'))
  have hG_deriv (s : ℝ) : HasDerivAt G (G' s) s := by
    refine (((((hasDerivAt_hbPhi κ (hslit s)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add
      w₀)).comp_ofReal.sub_const ((κ : ℂ) * w₀)).add
      ((((hasDerivAt_id (s : ℂ)).pow 2).const_mul ((κ : ℂ) / (2 * w₀))).comp_ofReal))).congr_deriv
      ?_
    have hlog0 : -(κ : ℂ) * Complex.log w₀ + (Real.pi : ℂ) * Complex.I = 0 := by
      have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : κ ≠ 0)
      rw [hw₀_log]; push_cast; field_simp [hκc]; ring
    simp only [id_eq, Nat.cast_ofNat, mul_one, Nat.add_one_sub_one, pow_one]; dsimp [G']
    rw [show (-(κ : ℂ) * Complex.log (w₀ + ↑s) + ↑Real.pi * Complex.I) + (κ : ℂ) / (2 * w₀) *
        (2 * ↑s) = -(κ : ℂ) * (Complex.log (w₀ + ↑s) - Complex.log w₀ - ↑s / w₀) +
        (-(κ : ℂ) * Complex.log w₀ + ↑Real.pi * Complex.I) by
      rw [sub_sub, mul_sub]; field_simp [hw₀_ne]; ring, hlog0, add_zero]
  have hG'_cont : Continuous G' := continuous_const.mul (((continuous_iff_continuousAt.mpr fun s ↦
    (((Complex.hasDerivAt_log (hslit s)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add
      w₀)).comp_ofReal).continuousAt).sub continuous_const).sub
    (Complex.continuous_ofReal.div_const _))
  have hint : (∫ s in (0 : ℝ)..y, G' s) = G y := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
      (hG'_cont.intervalIntegrable 0 y)
    rwa [show G 0 = 0 by dsimp [G]; simp only [add_zero]; rw [hphi₀]; ring, sub_zero] at h
  have hnorm_G : ‖G y‖ ≤ κ * |y| ^ 3 := hint ▸ (intervalIntegral.norm_integral_le_of_norm_le_const
    fun s hs ↦ by
      have hs_abs : |s| ≤ |y| := le_or_gt 0 y |>.elim
        (fun h0 ↦ by rw [uIoc_of_le h0] at hs; rw [abs_of_pos hs.1, abs_of_nonneg h0]; exact hs.2)
        (fun h0 ↦ by
          rw [uIoc_of_ge h0.le] at hs; rw [abs_of_nonpos hs.2, abs_of_neg h0]; linarith [hs.1])
      have hs_q : |s| ≤ 1 / 4 := hs_abs.trans (hy.trans (by linarith))
      have hdiv : ‖(s : ℂ) / w₀‖ = |s| :=
        by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hw₀_norm, div_one]
      have hinv : (1 - |s|)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      have hlog_s : ‖Complex.log (1 + (s : ℂ) / w₀) - (s : ℂ) / w₀‖ ≤ |y| ^ 2 := by
        have h0 := hdiv ▸ Complex.norm_log_one_add_sub_self_le
          (by rw [hdiv]; linarith : ‖(s : ℂ) / w₀‖ < 1)
        nlinarith [sq_nonneg |s|, pow_le_pow_left₀ (abs_nonneg s) hs_abs 2]
      dsimp [G']; rw [Complex.log_add_ofReal_sub_log (by rw [add_I_im]; exact hs₀_pos)
        (by rw [hw₀_norm]; linarith), norm_mul, norm_neg, Complex.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hlog_s (by linarith)).trans_eq (by rw [sub_zero]; ring)
  have hre : (hbPhi κ (w₀ + (y : ℂ))).re ≤ κ * t₀ - (κ / 8) * y ^ 2 := by
    have hG_re : (G y).re ≤ ‖G y‖ := Complex.re_le_norm _
    have hGre : (G y).re = (hbPhi κ (w₀ + (y : ℂ))).re - κ * t₀ + (κ * t₀ / 2) * y ^ 2 := by
      dsimp [G]; rw [Complex.re_ofReal_mul, add_I_re, hb_quad_coeff_re]
    have hcube : κ * |y| ^ 3 ≤ κ * (t₀ / 4) * y ^ 2 := by
      rw [show κ * |y| ^ 3 = κ * |y| * y ^ 2 by rw [← sq_abs]; ring]; gcongr
    nlinarith [mul_nonneg (by linarith : 0 ≤ κ) (sq_nonneg y), ht₀_ge]
  exact ⟨(by dsimp [G]; ring : hbPhi κ (w₀ + (y : ℂ)) -
    ((κ : ℂ) * w₀ - ((κ : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2) = G y) ▸ hnorm_G, hre⟩

private lemma integral_neg_self_even_le {f f₀ g : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf_cont : Continuous f) (hf_even : ∀ y, f (-y) = f y) (hf_eq : ∀ y, 0 < y → f y = f₀ y)
    (hf₀_cont : Continuous f₀) (hg : ∀ y, HasDerivAt g (f₀ y) y) (hgδ : g δ ≤ 0) :
    ∫ y in (-δ)..δ, f y ≤ -2 * g 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-δ) 0)
      (hf_cont.intervalIntegrable 0 δ), show (∫ y in (-δ)..0, f y) = ∫ y in (0 : ℝ)..δ, f y by
      simpa [hf_even] using (intervalIntegral.integral_comp_neg f (a := 0) (b := δ)).symm,
    intervalIntegral.integral_congr_ae (a := 0) (b := δ) (f := f) (g := f₀)
      (ae_of_all _ fun y hy ↦ hf_eq y ((uIoc_of_le hδ) ▸ hy).1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg y)
      (hf₀_cont.intervalIntegrable 0 δ)]
  linarith

private lemma hasDerivAt_sq_real (y : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

private lemma integral_neg_self_abs_mul_exp_neg_mul_sq {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    ∫ y in (-δ)..δ, |y| * Real.exp (-α * y ^ 2) ≤ α⁻¹ :=
  (integral_neg_self_even_le hδ (by fun_prop) (fun y ↦ by simp) (fun y hy ↦ by rw [abs_of_pos hy])
    (by fun_prop) (fun y ↦ (((hasDerivAt_sq_real y).const_mul (-α)).exp.const_mul
      (-(2 * α)⁻¹)).congr_deriv (by field_simp [hα.ne']))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Real.exp_pos _).le)).trans_eq (by simp; field_simp [hα.ne'])

private lemma integral_neg_self_abs_cube_mul_exp_neg_mul_sq {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    ∫ y in (-δ)..δ, |y| ^ 3 * Real.exp (-α * y ^ 2) ≤ α⁻¹ ^ 2 := by
  have hg (y : ℝ) : HasDerivAt
      (fun t ↦ (-(2 * α)⁻¹ * t ^ 2 - (2 * α ^ 2)⁻¹) * Real.exp (-α * t ^ 2))
      (y ^ 3 * Real.exp (-α * y ^ 2)) y :=
    ((((hasDerivAt_sq_real y).const_mul (-(2 * α)⁻¹)).sub_const (2 * α ^ 2)⁻¹).mul
      ((hasDerivAt_sq_real y).const_mul (-α)).exp).congr_deriv (by field_simp [hα.ne']; ring)
  refine (integral_neg_self_even_le hδ (by fun_prop) (fun y ↦ by simp)
    (fun y hy ↦ by rw [abs_of_pos hy]) (by fun_prop) hg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (sq_nonneg δ)) (by positivity))) (Real.exp_pos _).le)).trans_eq ?_
  simp [inv_pow]; ring

/-! ### 5. Upper-Ray Saddle-Point Estimate and Main Asymptotic Theorems (`m ≥ 2`) -/

private lemma hbKappa3 {m : ℕ} (hm : 2 ≤ m) : 3 ≤ (m : ℝ) + 1 := by
  exact_mod_cast (by omega : 3 ≤ m + 1)

private def hbPt (κ ξ : ℝ) : ℂ := (ξ : ℂ) + (Real.sin (Real.pi / κ) : ℂ) * Complex.I

private lemma hbPt_re (κ ξ : ℝ) : (hbPt κ ξ).re = ξ := by rw [hbPt, add_I_re]

private lemma hbPt_im (κ ξ : ℝ) : (hbPt κ ξ).im = Real.sin (Real.pi / κ) := by rw [hbPt, add_I_im]

private lemma hbPt_norm_bounds {κ ξ : ℝ} (hs₀ : 0 < Real.sin (Real.pi / κ)) :
    Real.sin (Real.pi / κ) ≤ ‖hbPt κ ξ‖ ∧ ‖hbPt κ ξ‖ ≤ |ξ| + Real.sin (Real.pi / κ) :=
  ⟨(hbPt_im κ ξ) ▸ (le_abs_self _).trans (Complex.abs_im_le_norm _),
   (Complex.norm_le_abs_re_add_abs_im _).trans_eq (by rw [hbPt_re, hbPt_im, abs_of_pos hs₀])⟩

private def hbIntegrand (m : ℕ) (σ : Fin m → ℝ) (x ξ : ℝ) : ℂ :=
  hbModel m σ x (hbPt ((m : ℝ) + 1) ξ) *
    hbRayErr σ (((x / ((m : ℝ) + 1) : ℝ) : ℂ) * hbPt ((m : ℝ) + 1) ξ)

private def hbQuadModel (m : ℕ) (σ : Fin m → ℝ) (x y : ℝ) : ℂ :=
  let κ := (m : ℝ) + 1
  let w₀ : ℂ := (Real.cos (Real.pi / κ) : ℂ) + (Real.sin (Real.pi / κ) : ℂ) * Complex.I
  Complex.exp (((x / κ : ℝ) : ℂ) * ((κ : ℂ) * w₀ - ((κ : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2)) *
    Complex.exp (-(((κ / 2 + ∑ j : Fin m, σ j : ℝ) : ℂ)) * Complex.log w₀)

private lemma norm_cexp_neg_mul_log_eq (r : ℝ) {w : ℂ} (hw : 0 < ‖w‖) :
    ‖Complex.exp (-(r : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-r) := by
  rw [Complex.norm_exp, show (-(r : ℂ) * Complex.log w).re = -r * Real.log ‖w‖ by
    simp [Complex.mul_re, Complex.log_re], mul_comm (-r), ← Real.rpow_def_of_pos hw]

private lemma norm_cexp_neg_mul_log_le {r a b : ℝ} {w : ℂ} (ha : 0 < a) (haw : a ≤ ‖w‖)
    (hwb : ‖w‖ ≤ b) : ‖Complex.exp (-(r : ℂ) * Complex.log w)‖ ≤ max (a ^ (-r)) (b ^ (-r)) := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le ha haw; rw [norm_cexp_neg_mul_log_eq r hw_pos]
  exact le_or_gt 0 (-r) |>.elim
    (fun hr ↦ (Real.rpow_le_rpow hw_pos.le hwb hr).trans (le_max_right _ _))
    (fun hr ↦ (Real.rpow_le_rpow_of_nonpos ha haw hr.le).trans (le_max_left _ _))

private lemma hbRay_left_outer_norm_le {m : ℕ} (hm : 2 ≤ m) (σ : Fin m → ℝ) {c : ℝ}
    (hc0 : c < 0) (hm12 : -(1 / 2 : ℝ) ≤ c) {S₀ : ℝ}
    (hRay : ∀ u : ℂ, c ≤ u.re → S₀ ≤ u.im → ‖hbRayErr σ u‖ ≤ 2) :
    let κ := (m : ℝ) + 1; let t₀ := Real.cos (Real.pi / κ)
    let s₀ := Real.sin (Real.pi / κ); let δ := t₀ / 4
    ∃ η_L > 0, ∃ C_L ≥ 0, ∀ x ≥ κ * max 1 (S₀ / s₀),
      ‖∫ ξ in Ioc (c / (x / κ)) (t₀ - δ), hbIntegrand m σ x ξ‖ ≤
        C_L * Real.exp (x * t₀ - (η_L / κ) * x) := by
  intro κ t₀ s₀ δ; have hκ3 : 3 ≤ κ := hbKappa3 hm
  obtain ⟨ht₀_ge, ht₀_lt, hs₀_pos, _, _, _, _⟩ := saddle_trig_bounds hκ3
  obtain ⟨⟨η_L, hη_L, hphi_L⟩, _⟩ := hbPhi_re_outer_bounds hκ3
  let r₀ := κ / 2 + ∑ j : Fin m, σ j; let C_w := max (s₀ ^ (-r₀)) ((2 : ℝ) ^ (-r₀))
  refine ⟨η_L, hη_L, 4 * C_w, by positivity, fun x hx ↦ ?_⟩
  let X := x / κ
  have hX_ge : max 1 (S₀ / s₀) ≤ X := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hX_ge)
  have hc_le : c ≤ c / X := (le_div_iff₀ hX_pos).mpr (by nlinarith [(le_max_left _ _).trans hX_ge])
  have hle_end : c / X ≤ t₀ - δ := by
    have : c / X < 0 := div_neg_of_neg_of_pos hc0 hX_pos; dsimp [δ]; linarith
  have hbd : ∀ ξ ∈ uIoc (c / X) (t₀ - δ),
      ‖hbIntegrand m σ x ξ‖ ≤ 2 * C_w * Real.exp (x * t₀ - (η_L / κ) * x) := fun ξ hξ ↦ by
    rw [uIoc_of_le hle_end] at hξ
    obtain ⟨hw_lo, hw_hi'⟩ := hbPt_norm_bounds hs₀_pos (κ := κ) (ξ := ξ)
    have hexp_phi : ‖Complex.exp ((X : ℂ) * hbPhi κ (hbPt κ ξ))‖ ≤
        Real.exp (x * t₀ - (η_L / κ) * x) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hphi_L ξ ⟨by linarith [hξ.1], hξ.2⟩)
        hX_pos.le).trans_eq (by dsimp [X, t₀]; field_simp [(by linarith : κ ≠ 0)]))
    have hξ_abs : |ξ| ≤ 1 := abs_le.mpr
      ⟨by linarith [hξ.1, hc_le, hm12], by dsimp [δ] at hξ; linarith [hξ.2, ht₀_ge, ht₀_lt]⟩
    have hlog_bd := norm_cexp_neg_mul_log_le hs₀_pos hw_lo
      (hw_hi'.trans (by linarith) : ‖hbPt κ ξ‖ ≤ 2) (r := r₀)
    have huc : c ≤ ((X : ℂ) * hbPt κ ξ).re := by
      rw [Complex.re_ofReal_mul, hbPt_re]; linarith [(div_le_iff₀ hX_pos).mp hξ.1.le]
    have hS₀ : S₀ ≤ ((X : ℂ) * hbPt κ ξ).im := by
      rw [Complex.im_ofReal_mul, hbPt_im]
      exact (div_le_iff₀ hs₀_pos).mp ((le_max_right _ _).trans hX_ge)
    dsimp [hbIntegrand, hbModel]; rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul hexp_phi hlog_bd (norm_nonneg _) (by positivity))
      (hRay _ huc hS₀) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← intervalIntegral.integral_of_le hle_end]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ((mul_le_mul_of_nonneg_left
    (show |(t₀ - δ) - c / X| ≤ 2 by
      rw [abs_of_nonneg (by linarith)]; dsimp [δ]; linarith [hc_le, hm12, ht₀_lt])
    (by positivity)).trans_eq (by ring))

private lemma hbRay_right_outer_norm_le {m : ℕ} (hm : 2 ≤ m) (σ : Fin m → ℝ) {c : ℝ}
    (hc0 : c < 0) {S₀ : ℝ} (hRay : ∀ u : ℂ, c ≤ u.re → S₀ ≤ u.im → ‖hbRayErr σ u‖ ≤ 2) :
    let κ := (m : ℝ) + 1; let t₀ := Real.cos (Real.pi / κ)
    let s₀ := Real.sin (Real.pi / κ); let δ := t₀ / 4
    ∃ η_R > 0, ∃ C_R ≥ 0, ∀ x ≥ κ * max 1 (S₀ / s₀),
      IntegrableOn (hbIntegrand m σ x) (Ioi (t₀ + δ)) →
      ‖∫ ξ in Ioi (t₀ + δ), hbIntegrand m σ x ξ‖ ≤ C_R * Real.exp (x * t₀ - (η_R / κ) * x) := by
  intro κ t₀ s₀ δ; have hκ3 : 3 ≤ κ := hbKappa3 hm
  obtain ⟨ht₀_ge, _, hs₀_pos, _, _, _, _⟩ := saddle_trig_bounds hκ3
  obtain ⟨_, ⟨η_R, hη_R, γ, hγ, hphi_R⟩⟩ := hbPhi_re_outer_bounds hκ3
  let r₀ := κ / 2 + ∑ j : Fin m, σ j; let k := Nat.ceil (max 0 (-r₀))
  let B_w := (t₀ + δ + 1) ^ k * ((k ! : ℝ) * (2 / γ) ^ k * Real.exp (γ / 2))
  let C_w := max (s₀ ^ (-r₀)) B_w
  have hCw_nn : 0 ≤ C_w := le_trans (Real.rpow_nonneg hs₀_pos.le _) (le_max_left _ _)
  refine ⟨η_R, hη_R, 4 * C_w / γ, by positivity, fun x hx hint ↦ ?_⟩
  let X := x / κ
  have hX_ge : max 1 (S₀ / s₀) ≤ X := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX_ge; have hX_pos : 0 < X := by linarith
  let K_exp := 2 * C_w * Real.exp (x * t₀ - (η_R / κ) * x) * Real.exp ((γ / 2) * (t₀ + δ))
  have hpt : ∀ ξ ∈ Ioi (t₀ + δ), ‖hbIntegrand m σ x ξ‖ ≤ K_exp * Real.exp (-(γ / 2) * ξ) := by
    intro ξ (hξ : t₀ + δ < ξ); let w := hbPt κ ξ; let u := ξ - (t₀ + δ)
    have hξ0 : 0 < ξ := (by dsimp [δ] at hξ; linarith)
    have hu0 : 0 ≤ u := (by dsimp [u]; linarith)
    obtain ⟨hw_lo, hw_hi'⟩ := hbPt_norm_bounds hs₀_pos (κ := κ) (ξ := ξ)
    have hw_log : ‖Complex.exp (-(r₀ : ℂ) * Complex.log w)‖ ≤ C_w * Real.exp ((γ / 2) * u) := by
      rw [norm_cexp_neg_mul_log_eq r₀ (lt_of_lt_of_le hs₀_pos hw_lo)]
      rcases le_or_gt (-r₀) 0 with hr | hr
      · exact (Real.rpow_le_rpow_of_nonpos hs₀_pos hw_lo hr).trans ((le_max_left _ _).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
      · have hpow : ‖w‖ ^ (-r₀) ≤ (ξ + 1) ^ k := (Real.rpow_le_rpow (by positivity)
          (hw_hi'.trans (by rw [abs_of_pos hξ0]; linarith)) hr.le).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_right 0 (-r₀)).trans
          (Nat.le_ceil _))).trans_eq (Real.rpow_natCast _ k))
        have hfac := Real.pow_div_factorial_le_exp ((γ / 2) * (1 + u)) (by positivity) k
        rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (k ! : ℝ)), mul_add, mul_one,
          Real.exp_add] at hfac
        have h1u : (1 + u) ^ k ≤
            ((k ! : ℝ) * (2 / γ) ^ k * Real.exp (γ / 2)) * Real.exp ((γ / 2) * u) := by
          have h := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ ((γ / 2) ^ k)⁻¹)
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (by positivity)), one_mul] at h
          exact h.trans_eq (by rw [← inv_pow, inv_div]; ring)
        have hxi_le : ξ + 1 ≤ (t₀ + δ + 1) * (1 + u) := by
          dsimp [u]; nlinarith [ht₀_ge, show 0 ≤ δ by dsimp [δ]; linarith]
        have hbw : (ξ + 1) ^ k ≤ B_w * Real.exp ((γ / 2) * u) :=
          ((pow_le_pow_left₀ (by linarith) hxi_le k).trans_eq (mul_pow _ _ k)).trans
            ((mul_le_mul_of_nonneg_left h1u (by dsimp [δ]; positivity)).trans_eq
              (by dsimp [B_w]; ring))
        exact (hpow.trans hbw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hexp_phi : ‖Complex.exp ((X : ℂ) * hbPhi κ w)‖ * Real.exp ((γ / 2) * u) ≤
        Real.exp (x * t₀ - (η_R / κ) * x) * Real.exp ((γ / 2) * (t₀ + δ)) *
          Real.exp (-(γ / 2) * ξ) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre' := mul_le_mul_of_nonneg_left (hphi_R ξ hξ.le) hX_pos.le
      have hXκ : X * (κ * t₀ - η_R - γ * u) = x * t₀ - (η_R / κ) * x - γ * X * u := by
        dsimp [X]; field_simp [(by linarith : κ ≠ 0)]
      have hXγ : γ * u ≤ γ * X * u := by
        rw [mul_right_comm]; exact le_mul_of_one_le_right (mul_nonneg hγ.le hu0) hX1
      dsimp [w, hbPt, t₀, δ, u] at hre' hXκ hXγ ⊢; linarith
    have huc : c ≤ ((X : ℂ) * w).re := by
      rw [Complex.re_ofReal_mul, hbPt_re]; linarith [mul_nonneg hX_pos.le hξ0.le]
    have hS₀ : S₀ ≤ ((X : ℂ) * w).im := by
      rw [Complex.im_ofReal_mul, hbPt_im]
      exact (div_le_iff₀ hs₀_pos).mp ((le_max_right _ _).trans hX_ge)
    have hnorm_pt : ‖hbIntegrand m σ x ξ‖ ≤
        2 * C_w * (‖Complex.exp ((X : ℂ) * hbPhi κ w)‖ * Real.exp ((γ / 2) * u)) := by
      dsimp [hbIntegrand, hbModel]; rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hw_log (norm_nonneg _)) (hRay _ huc hS₀)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact hnorm_pt.trans
      ((mul_le_mul_of_nonneg_left hexp_phi (by positivity)).trans_eq (by dsimp [K_exp]; ring))
  have hval : ∫ ξ in Ioi (t₀ + δ), K_exp * Real.exp (-(γ / 2) * ξ) =
      4 * C_w / γ * Real.exp (x * t₀ - (η_R / κ) * x) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(γ / 2) < 0),
      neg_div_neg_eq, neg_mul, Real.exp_neg]; dsimp [K_exp]
    field_simp [(Real.exp_pos _).ne', hγ.ne']; ring
  exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm
    ((integrableOn_exp_mul_Ioi (by linarith : -(γ / 2) < 0) (t₀ + δ)).const_mul K_exp)
    measurableSet_Ioi hpt).trans_eq hval)

private lemma hbRay_dom_integral_le {α δ c₁ c₂ c₃ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    ∫ y in (-δ)..δ, (c₁ * Real.exp (-α * y ^ 2) +
        c₂ * (|y| ^ 3 * Real.exp (-α * y ^ 2)) + c₃ * (|y| * Real.exp (-α * y ^ 2))) ≤
      c₁ * Real.sqrt (Real.pi / α) + c₂ * α⁻¹ ^ 2 + c₃ * α⁻¹ := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume (-δ) δ :=
    hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral (integrable_exp_neg_mul_sq hα)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_eq (integral_gaussian α)) hc₁)
    (mul_le_mul_of_nonneg_left (integral_neg_self_abs_cube_mul_exp_neg_mul_sq hα hδ) hc₂))
    (mul_le_mul_of_nonneg_left (integral_neg_self_abs_mul_exp_neg_mul_sq hα hδ) hc₃)

private lemma hbQuadExp_norm (κ x y : ℝ) (hκ : 0 < κ) :
    let w₀ : ℂ := (Real.cos (Real.pi / κ) : ℂ) + (Real.sin (Real.pi / κ) : ℂ) * Complex.I
    ‖Complex.exp (((x / κ : ℝ) : ℂ) * ((κ : ℂ) * w₀ - ((κ : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2))‖ =
      Real.exp (x * Real.cos (Real.pi / κ)) *
        Real.exp (-(x * Real.cos (Real.pi / κ) / 2) * y ^ 2) := by
  intro w₀; rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul,
    add_I_re, hb_quad_coeff_re, show (x / κ) * (κ * Real.cos (Real.pi / κ) -
      κ * Real.cos (Real.pi / κ) / 2 * y ^ 2) = x * Real.cos (Real.pi / κ) +
      -(x * Real.cos (Real.pi / κ) / 2) * y ^ 2 by field_simp [hκ.ne']; ring, Real.exp_add]

private lemma hbRay_inner_norm_le {m : ℕ} (hm : 2 ≤ m) (σ : Fin m → ℝ) {c : ℝ}
    (hc0 : c < 0) {S₀ C_E : ℝ} (hCE : 0 ≤ C_E)
    (hRay : ∀ u : ℂ, c ≤ u.re → S₀ ≤ u.im →
      ‖hbRayErr σ u - 1‖ ≤ C_E / u.im ∧ ‖hbRayErr σ u‖ ≤ 2) :
    let κ := (m : ℝ) + 1; let t₀ := Real.cos (Real.pi / κ)
    let s₀ := Real.sin (Real.pi / κ); let δ := t₀ / 4
    ∃ C_I ≥ 0, ∀ x ≥ κ * max 1 (S₀ / s₀),
      IntegrableOn (hbIntegrand m σ x) (Ioc (t₀ - δ) (t₀ + δ)) →
      ‖(∫ ξ in Ioc (t₀ - δ) (t₀ + δ), hbIntegrand m σ x ξ) - ∫ y : ℝ, hbQuadModel m σ x y‖ ≤
        C_I * x⁻¹ * Real.exp (x * t₀) := by
  intro κ t₀ s₀ δ; have hκ3 : 3 ≤ κ := hbKappa3 hm
  obtain ⟨ht₀_ge, ht₀_lt, hs₀_pos, _, hw₀_norm, _, _⟩ := saddle_trig_bounds hκ3
  have hκ_pos : 0 < κ := (by linarith); have hδ_pos : 0 < δ := (by dsimp [δ]; linarith)
  let w₀ : ℂ := (t₀ : ℂ) + (s₀ : ℂ) * Complex.I; let r₀ := κ / 2 + ∑ j : Fin m, σ j
  let C_w := max (s₀ ^ (-r₀)) ((2 : ℝ) ^ (-r₀)); let F₀ := Complex.exp (-(r₀ : ℂ) * Complex.log w₀)
  let C_log := ‖F₀‖ * (|r₀| * (3 / 2 : ℝ) * Real.exp |r₀|)
  let B_E := C_w * (C_E * κ / s₀) * Real.sqrt (8 * Real.pi)
  let C_D := ‖F₀‖ * (8 / δ ^ 2) * Real.sqrt (8 * Real.pi)
  let C_I := B_E + 64 * C_w + 8 * C_log + C_D
  have hCw_nn : 0 ≤ C_w := le_trans (Real.rpow_nonneg hs₀_pos.le _) (le_max_left _ _)
  refine ⟨C_I, by dsimp [C_I, B_E, C_D, C_log]; positivity, fun x hx hint_in ↦ ?_⟩
  let X := x / κ; have hX_ge : max 1 (S₀ / s₀) ≤ X := (le_div_iff₀ hκ_pos).mpr (by linarith)
  have hx_ge_κ : κ ≤ x := by linarith [(le_div_iff₀ hκ_pos).mp ((le_max_left _ _).trans hX_ge)]
  have hx_pos : 0 < x := (by linarith); have hX_pos : 0 < X := div_pos hx_pos hκ_pos
  have hXS₀ : S₀ ≤ X * s₀ := (div_le_iff₀ hs₀_pos).mp ((le_max_right _ _).trans hX_ge)
  have hint_shift : IntervalIntegrable (fun y ↦ hbIntegrand m σ x (y + t₀)) volume (-δ) δ := by
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hint_in).comp_add_right t₀
  have hquad_norm (y : ℝ) :
      ‖hbQuadModel m σ x y‖ = ‖F₀‖ * Real.exp (x * t₀) * Real.exp (-(x * t₀ / 2) * y ^ 2) := by
    dsimp [hbQuadModel]; rw [norm_mul, hbQuadExp_norm κ x y hκ_pos]; change _ * ‖F₀‖ = _; ring
  have hq_cont : Continuous (hbQuadModel m σ x) := by
    change Continuous fun y ↦ _; dsimp [hbQuadModel]; fun_prop
  have hint_quad : Integrable (hbQuadModel m σ x) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < x * t₀ / 2)).const_mul _).mono'
      hq_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by rw [hquad_norm y])
  have hgauss_set (s : Set ℝ) : ∫ y in s, Real.exp (-(x / 8) * y ^ 2) ≤ Real.sqrt (8 * Real.pi) :=
    (setIntegral_le_integral (integrable_exp_neg_mul_sq (b := x / 8) (by positivity))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans ((integral_gaussian (x / 8)).symm
      ▸ Real.sqrt_le_sqrt (by rw [div_div_eq_mul_div, div_le_iff₀ hx_pos]; nlinarith [Real.pi_pos]))
  have hint_in_le : ‖∫ y in (-δ)..δ, hbIntegrand m σ x (y + t₀) - hbQuadModel m σ x y‖ ≤
      (B_E + 64 * C_w + 8 * C_log) * x⁻¹ * Real.exp (x * t₀) := by
    let c₁ := C_w * (C_E / (X * s₀)); let c₂ := C_w * x; let c₃ := C_log
    have hpt (y : ℝ) (hy : y ∈ Icc (-δ) δ) : ‖hbIntegrand m σ x (y + t₀) - hbQuadModel m σ x y‖ ≤
        Real.exp (x * t₀) * (c₁ * Real.exp (-(x / 8) * y ^ 2) + c₂ * (|y| ^ 3 *
          Real.exp (-(x / 8) * y ^ 2)) + c₃ * (|y| * Real.exp (-(x / 8) * y ^ 2))) := by
      have hy_abs : |y| ≤ t₀ / 4 := abs_le.mpr hy
      have hy_q : |y| ≤ 1 / 4 := hy_abs.trans (by linarith [ht₀_lt])
      let w : ℂ := w₀ + (y : ℂ)
      have hw_eq : hbPt κ (y + t₀) = w := by dsimp [hbPt, w, w₀]; rw [Complex.ofReal_add]; ring
      have hw_im : w.im = s₀ := (by simp [w, w₀]); have hw_re : w.re = t₀ + y := (by simp [w, w₀])
      have hw_log_bd := norm_cexp_neg_mul_log_le hs₀_pos
        (hw_im ▸ (le_abs_self _).trans (Complex.abs_im_le_norm w) : s₀ ≤ ‖w‖)
        ((norm_add_le w₀ (y : ℂ)).trans (by
          rw [hw₀_norm, Complex.norm_real, Real.norm_eq_abs]; linarith) : ‖w‖ ≤ 2) (r := r₀)
      have hRay_u := hRay ((X : ℂ) * w)
        (by
          rw [Complex.re_ofReal_mul, hw_re]; dsimp [δ] at hy
          nlinarith [hc0, hX_pos, ht₀_ge, hy.1])
        (by rw [Complex.im_ofReal_mul, hw_im]; exact hXS₀)
      rw [Complex.im_ofReal_mul, hw_im] at hRay_u
      obtain ⟨hPhi_err, hPhi_re⟩ := hbPhi_inner_quadratic_error hκ3 hy_abs
      let Q : ℂ := (κ : ℂ) * w₀ - ((κ : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2
      let E₀ := Complex.exp ((X : ℂ) * Q); let E₁ := Complex.exp ((X : ℂ) * hbPhi κ w)
      let F₁ := Complex.exp (-(r₀ : ℂ) * Complex.log w)
      have hE₀_norm : ‖E₀‖ = Real.exp (x * t₀) * Real.exp (-(x * t₀ / 2) * y ^ 2) :=
        hbQuadExp_norm κ x y hκ_pos
      have hE₀_le : ‖E₀‖ ≤ Real.exp (x * t₀) * Real.exp (-(x / 8) * y ^ 2) :=
        hE₀_norm ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [ht₀_ge, mul_nonneg hx_pos.le (sq_nonneg y)])) (Real.exp_pos _).le
      have hE₁_norm : ‖E₁‖ ≤ Real.exp (x * t₀) * Real.exp (-(x / 8) * y ^ 2) := by
        rw [Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hPhi_re hX_pos.le
        have : X * (κ * t₀ - κ / 8 * y ^ 2) = x * t₀ + -(x / 8) * y ^ 2 := by
          dsimp [X]; field_simp [hκ_pos.ne']; ring
        linarith
      have htermA : ‖E₁ * F₁ * (hbRayErr σ ((X : ℂ) * w) - 1)‖ ≤
          Real.exp (x * t₀) * (c₁ * Real.exp (-(x / 8) * y ^ 2)) := by
        rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hE₁_norm hw_log_bd (norm_nonneg _)
          (by positivity)) hRay_u.1 (norm_nonneg _) (by positivity)).trans_eq (by dsimp [c₁]; ring)
      have htermB : ‖(E₁ - E₀) * F₁‖ ≤
          Real.exp (x * t₀) * (c₂ * (|y| ^ 3 * Real.exp (-(x / 8) * y ^ 2))) := by
        have hnorm : ‖(X : ℂ) * (hbPhi κ w - Q)‖ ≤ x * |y| ^ 3 := by
          rw [norm_mul, Complex.norm_of_nonneg hX_pos.le]
          exact (mul_le_mul_of_nonneg_left hPhi_err hX_pos.le).trans_eq
            (by dsimp [X]; field_simp [hκ_pos.ne'])
        have hre_bd : ((X : ℂ) * (hbPhi κ w - Q)).re ≤ x * (t₀ / 4) * y ^ 2 :=
          (Complex.re_le_norm _).trans (hnorm.trans (by
            rw [show x * |y| ^ 3 = x * |y| * |y| ^ 2 by ring, sq_abs]; gcongr))
        have hexp_d := (Complex.norm_cexp_sub_one_le _).trans (mul_le_mul hnorm
          (Real.exp_le_exp.mpr (max_le (by positivity) hre_bd)) (by positivity) (by positivity))
        rw [show E₁ - E₀ = E₀ * (Complex.exp ((X : ℂ) * (hbPhi κ w - Q)) - 1) by
          dsimp [E₁, E₀]; rw [mul_sub_one, ← Complex.exp_add]; congr 2; ring,
          norm_mul, norm_mul, hE₀_norm]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp_d (by positivity)) hw_log_bd
          (norm_nonneg _) (by positivity)).trans ?_
        rw [show Real.exp (x * t₀) * Real.exp (-(x * t₀ / 2) * y ^ 2) * (x * |y| ^ 3 *
            Real.exp (x * (t₀ / 4) * y ^ 2)) * C_w = Real.exp (x * t₀) * (c₂ * (|y| ^ 3 *
            Real.exp (-(x * t₀ / 2) * y ^ 2 + x * (t₀ / 4) * y ^ 2))) by
          rw [Real.exp_add]; dsimp [c₂]; ring]
        gcongr; nlinarith [ht₀_ge, mul_nonneg hx_pos.le (sq_nonneg y)]
      have htermC : ‖E₀ * (F₁ - F₀)‖ ≤
          Real.exp (x * t₀) * (c₃ * (|y| * Real.exp (-(x / 8) * y ^ 2))) := by
        have hdiv : ‖(y : ℂ) / w₀‖ = |y| := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hw₀_norm, div_one]
        have hzn : ‖-(r₀ : ℂ) * Complex.log (1 + (y : ℂ) / w₀)‖ ≤ |r₀| * (3 / 2) * |y| := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hdiv ▸ Complex.norm_log_one_add_half_le_self
            (by rw [hdiv]; linarith)) (abs_nonneg _)).trans_eq (by ring)
        have hre_F : (-(r₀ : ℂ) * Complex.log (1 + (y : ℂ) / w₀)).re ≤ |r₀| :=
          (Complex.re_le_norm _).trans (hzn.trans (by
            rw [mul_assoc]; exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)))
        have hexp_F : ‖Complex.exp (-(r₀ : ℂ) * Complex.log (1 + (y : ℂ) / w₀)) - 1‖ ≤
            |r₀| * (3 / 2) * Real.exp |r₀| * |y| :=
          (Complex.norm_cexp_sub_one_le _).trans ((mul_le_mul hzn
            (Real.exp_le_exp.mpr (max_le (abs_nonneg _) hre_F))
            (by positivity) (by positivity)).trans_eq (by ring))
        rw [show F₁ - F₀ = F₀ * (Complex.exp (-(r₀ : ℂ) * Complex.log (1 + (y : ℂ) / w₀)) - 1) by
          dsimp [F₁, F₀, w]; rw [mul_sub, mul_one, ← Complex.exp_add,
            ← Complex.log_add_ofReal_sub_log (by rw [add_I_im]; exact hs₀_pos : 0 < w₀.im)
              (by rw [hw₀_norm]; linarith)]
          congr 2; ring, norm_mul, norm_mul]
        exact (mul_le_mul hE₀_le (mul_le_mul_of_nonneg_left hexp_F (norm_nonneg _))
          (by positivity) (by positivity)).trans_eq (by dsimp [c₃, C_log]; ring)
      change ‖hbModel m σ x (hbPt κ (y + t₀)) * hbRayErr σ ((X : ℂ) * hbPt κ (y + t₀)) -
          hbQuadModel m σ x y‖ ≤ _
      rw [hw_eq, show hbModel m σ x w * hbRayErr σ ((X : ℂ) * w) - hbQuadModel m σ x y =
          E₁ * F₁ * (hbRayErr σ ((X : ℂ) * w) - 1) + ((E₁ - E₀) * F₁ + E₀ * (F₁ - F₀)) by
        change E₁ * F₁ * hbRayErr σ ((X : ℂ) * w) - E₀ * F₀ = _; ring]
      exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
        ((add_le_add htermA (add_le_add htermB htermC)).trans_eq (by ring))
    have h_int : ∫ y in (-δ)..δ, (c₁ * Real.exp (-(x / 8) * y ^ 2) + c₂ * (|y| ^ 3 *
          Real.exp (-(x / 8) * y ^ 2)) + c₃ * (|y| * Real.exp (-(x / 8) * y ^ 2))) ≤
        (B_E + 64 * C_w + 8 * C_log) * x⁻¹ := by
      have hc₃ : 0 ≤ c₃ := (by dsimp [c₃, C_log]; positivity)
      have hdom := hbRay_dom_integral_le (by positivity : 0 < x / 8) hδ_pos.le
        (mul_nonneg hCw_nn (div_nonneg hCE (mul_pos hX_pos hs₀_pos).le))
        (mul_nonneg hCw_nn hx_pos.le) hc₃
      rw [show (x / 8)⁻¹ = 8 * x⁻¹ by rw [inv_div]; ring] at hdom
      have hsqrt_le : Real.sqrt (Real.pi / (x / 8)) ≤ Real.sqrt (8 * Real.pi) := Real.sqrt_le_sqrt
        (by rw [div_div_eq_mul_div, div_le_iff₀ hx_pos]; nlinarith [Real.pi_pos, hx_ge_κ, hκ3])
      refine hdom.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsqrt_le
        (by positivity)) le_rfl) le_rfl).trans_eq ?_)
      dsimp [c₁, c₂, c₃, X, B_E, s₀]; field_simp [hκ_pos.ne', hs₀_pos.ne', hx_pos.ne']; ring
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (hint_shift.sub (hq_cont.intervalIntegrable _ _)).norm
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      (hmono.trans ((mul_le_mul_of_nonneg_left h_int (Real.exp_pos _).le).trans_eq (by ring)))
  have htail : ‖∫ y in (Ioc (-δ) δ)ᶜ, hbQuadModel m σ x y‖ ≤ C_D * x⁻¹ * Real.exp (x * t₀) := by
    have htail_pt : ∀ y ∈ (Ioc (-δ) δ)ᶜ, ‖hbQuadModel m σ x y‖ ≤
        (‖F₀‖ * Real.exp (x * t₀) * Real.exp (-(x / 8) * δ ^ 2)) *
          Real.exp (-(x / 8) * y ^ 2) := fun y hy ↦ by
      rw [mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      have hy_sq : δ ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; gcongr
        exact hy.elim (fun h1 ↦ (le_neg.mp h1).trans (neg_le_abs y)) (·.le.trans (le_abs_self y))
      have hexp : Real.exp (-(x * t₀ / 2) * y ^ 2) ≤
          Real.exp (-(x / 8) * δ ^ 2) * Real.exp (-(x / 8) * y ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [mul_nonneg (by linarith [ht₀_ge] : 0 ≤ t₀ / 2 - 1 / 4)
            (mul_nonneg hx_pos.le (sq_nonneg y)),
            mul_le_mul_of_nonneg_left hy_sq (by positivity : 0 ≤ x / 8)])
      exact (hquad_norm y ▸ mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
    have hmono := setIntegral_mono_on hint_quad.norm.integrableOn
      (((integrable_exp_neg_mul_sq (b := x / 8) (by positivity)).const_mul _).integrableOn)
      measurableSet_Ioc.compl htail_pt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hexp_inv : Real.exp (-(x / 8) * δ ^ 2) ≤ (8 / δ ^ 2) * x⁻¹ := by
      rw [show -(x / 8) * δ ^ 2 = -((x / 8) * δ ^ 2) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by positivity),
        show (8 / δ ^ 2 * x⁻¹)⁻¹ = (x / 8) * δ ^ 2 by field_simp [hx_pos.ne', hδ_pos.ne'] ]
      linarith [Real.add_one_le_exp ((x / 8) * δ ^ 2)]
    exact (norm_integral_le_integral_norm _).trans (hmono.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hexp_inv (by positivity)) (hgauss_set (Ioc (-δ) δ)ᶜ)
      (by positivity) (by positivity)).trans_eq (by dsimp [C_D]; ring)))
  rw [show (∫ ξ in Ioc (t₀ - δ) (t₀ + δ), hbIntegrand m σ x ξ) - ∫ y : ℝ, hbQuadModel m σ x y =
      (∫ y in (-δ)..δ, hbIntegrand m σ x (y + t₀) - hbQuadModel m σ x y) -
        ∫ y in (Ioc (-δ) δ)ᶜ, hbQuadModel m σ x y by
    rw [intervalIntegral.integral_sub hint_shift (hq_cont.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right _ t₀, neg_add_eq_sub, add_comm δ t₀,
      intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_add_compl
        (s := Ioc (-δ) δ) measurableSet_Ioc hint_quad,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]; ring]
  exact (norm_sub_le _ _).trans ((add_le_add hint_in_le htail).trans_eq (by dsimp [C_I]; ring))

private lemma hbModel_quad_integral_eq {m : ℕ} (hm : 2 ≤ m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : 0 < x) :
    -(Real.pi⁻¹ * (((x / ((m : ℝ) + 1) : ℝ) : ℂ) * hbPrefactor m σ x *
      ∫ y : ℝ, hbQuadModel m σ x y).im) =
      (∏ j : Fin m, Real.Gamma (σ j + 1))⁻¹ * normHyperBesselAsympLeading σ x := by
  let κ := (m : ℝ) + 1; let θ := Real.pi / κ; let t₀ := Real.cos θ; let s₀ := Real.sin θ
  let w₀ : ℂ := (t₀ : ℂ) + (s₀ : ℂ) * Complex.I; let X := x / κ; let r₀ := κ / 2 + ∑ j, σ j
  have hκ3 : 3 ≤ κ := hbKappa3 hm; obtain ⟨ht₀_ge, _, _, _, _, hw₀_log, _⟩ := saddle_trig_bounds hκ3
  have hκ_pos : 0 < κ := (by linarith); have hX_pos : 0 < X := div_pos hx hκ_pos
  have hw₀_exp : w₀ = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [w₀, t₀, s₀]; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hw₀_ne : w₀ ≠ 0 := hw₀_exp ▸ Complex.exp_ne_zero _
  have hquad_eq (y : ℝ) : hbQuadModel m σ x y = Complex.exp ((x : ℂ) * w₀ -
      (r₀ : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp (-((x : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2) := by
    dsimp [hbQuadModel]; rw [← Complex.exp_add, ← Complex.exp_add]
    change Complex.exp (((x / κ : ℝ) : ℂ) * ((κ : ℂ) * w₀ - ((κ : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2)
      + -(((κ / 2 + ∑ j : Fin m, σ j : ℝ) : ℂ)) * Complex.log w₀) = _
    rw [hw₀_log, Complex.ofReal_div]
    congr 1; dsimp [r₀]; field_simp [Complex.ofReal_ne_zero.mpr hκ_pos.ne', hw₀_ne]; ring
  simp_rw [hquad_eq, MeasureTheory.integral_const_mul]
  have hb_neg : (-((x : ℂ) / (2 * w₀))).re < 0 := by
    rw [show -((x : ℂ) / (2 * w₀)) = -(((x / 2 : ℝ) : ℂ) * w₀⁻¹) by
      push_cast; rw [div_eq_mul_inv, mul_inv]; ring, Complex.neg_re, Complex.re_ofReal_mul,
      hb_w0_inv_re κ]; nlinarith [ht₀_ge]
  have hint_g : ∫ y : ℝ, Complex.exp (-((x : ℂ) / (2 * w₀)) * (y : ℂ) ^ 2) =
      ((Real.pi : ℂ) / ((x : ℂ) / (2 * w₀))) ^ (1 / 2 : ℂ) := by
    simpa only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero,
      mul_one, neg_neg] using integral_cexp_quadratic hb_neg 0 0
  let w_sq : ℂ :=
    ((Real.sqrt (2 * Real.pi / x) : ℝ) : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hw_sq_eq : w_sq ^ 2 = (Real.pi : ℂ) / ((x : ℂ) / (2 * w₀)) := by
    dsimp [w_sq]; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      ← Complex.exp_natCast_mul, show (2 : ℕ) * (((θ / 2 : ℝ) : ℂ) * Complex.I) =
        (θ : ℂ) * Complex.I by push_cast; ring, ← hw₀_exp]; push_cast; field_simp [hx.ne', hw₀_ne]
  have hw_sq_re : 0 < w_sq.re := by
    have hθ2_lt : θ / 2 < Real.pi / 2 := by
      have := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 3) hκ3
      dsimp [θ]; linarith [Real.pi_pos]
    rw [show w_sq.re = Real.sqrt (2 * Real.pi / x) * Real.cos (θ / 2) by
      dsimp [w_sq]; rw [Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, add_I_re] ]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hκ_pos], hθ2_lt⟩)
  rw [hint_g, (Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos hw_sq_eq hw_sq_re).symm]
  let ph := x * s₀ + Real.pi * hyperBesselAsympTheta σ / κ
  let R :=
    (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt κ) * X ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j)
  have hreal_pow : (2 * Real.pi) * (2 * Real.pi) ^ (-κ / 2) * X *
      X ^ (-κ / 2 - ∑ j : Fin m, σ j) * Real.sqrt (2 * Real.pi / x) = Real.pi * R := by
    have h1 : (2 * Real.pi) ^ (-κ / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) =
        (2 * Real.pi) ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; dsimp [κ]; ring
    have h2 : X * X ^ (-κ / 2 - ∑ j, σ j) * X ^ (-(1 / 2 : ℝ)) = X ^ (-(m : ℝ) / 2 - ∑ j, σ j) := by
      nth_rw 1 [← Real.rpow_one X]; rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      congr 1; dsimp [κ]; ring
    rw [show x = κ * X by dsimp [X]; field_simp [hκ_pos.ne'], Real.sqrt_div (by positivity),
      Real.sqrt_mul hκ_pos.le, Real.sqrt_eq_rpow (2 * Real.pi), Real.sqrt_eq_rpow X,
      div_eq_mul_inv (_ ^ _), mul_inv_rev, ← Real.rpow_neg hX_pos.le,
      show (2 * Real.pi) * (2 * Real.pi) ^ (-κ / 2) * X * X ^ (-κ / 2 - ∑ j, σ j) *
          ((2 * Real.pi) ^ (1 / 2 : ℝ) * (X ^ (-(1 / 2 : ℝ)) * (Real.sqrt κ)⁻¹)) =
        (2 * Real.pi) * ((2 * Real.pi) ^ (-κ / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ)) *
          (X * X ^ (-κ / 2 - ∑ j, σ j) * X ^ (-(1 / 2 : ℝ))) * (Real.sqrt κ)⁻¹ by ring,
      h1, h2]; dsimp [R]; ring
  have hprod_eq : (X : ℂ) * hbPrefactor m σ x * (Complex.exp ((x : ℂ) * w₀ -
      (r₀ : ℂ) * (θ : ℂ) * Complex.I) * w_sq) =
      ((Real.pi * (R * Real.exp (x * t₀)) : ℝ) : ℂ) *
        (-Complex.I * Complex.exp ((ph : ℂ) * Complex.I)) := by
    have hph : x * s₀ - r₀ * θ + θ / 2 = ph := by dsimp [ph, r₀, θ, hyperBesselAsympTheta, κ]; ring
    rw [show (X : ℂ) * hbPrefactor m σ x *
          (Complex.exp ((x : ℂ) * w₀ - (r₀ : ℂ) * (θ : ℂ) * Complex.I) * w_sq) =
        (((2 * Real.pi) * (2 * Real.pi) ^ (-κ / 2) * X * X ^ (-κ / 2 - ∑ j : Fin m, σ j) *
          Real.sqrt (2 * Real.pi / x) : ℝ) : ℂ) * (-Complex.I * (Complex.exp ((x : ℂ) * w₀ -
            (r₀ : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I))) by
        dsimp [hbPrefactor, w_sq, X]
        rw [show -(((m : ℝ) + 1) / 2) = -κ / 2 by dsimp [κ]; ring]; push_cast; ring,
      ← Complex.exp_add, show (x : ℂ) * w₀ - (r₀ : ℂ) * (θ : ℂ) * Complex.I +
        (((θ / 2 : ℝ) : ℂ) * Complex.I) = ((x * t₀ : ℝ) : ℂ) + ((ph : ℝ) : ℂ) * Complex.I by
        rw [← hph]; dsimp [w₀]; push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, hreal_pow]
    push_cast; ring
  have him_exp : (-Complex.I * Complex.exp ((ph : ℂ) * Complex.I)).im = -Real.cos ph := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul, Complex.neg_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, add_I_re, add_I_im]; ring
  have hgam_ne : (∏ j : Fin m, Real.Gamma (σ j + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ (Real.Gamma_pos_of_pos (by linarith [hσ j])).ne'
  rw [show ((x / ((m : ℝ) + 1) : ℝ) : ℂ) = (X : ℂ) from rfl, hprod_eq, Complex.im_ofReal_mul,
    him_exp, normHyperBesselAsympLeading_apply, show x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
      Real.pi * hyperBesselAsympTheta σ / ((m : ℝ) + 1) = ph from rfl]
  dsimp [R, X, t₀, κ]; field_simp [Real.pi_ne_zero, hgam_ne]; ring

private lemma eventually_rpow_mul_exp_neg_lt_one (C B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, C * x ^ B * Real.exp (-η * x) < 1 :=
  (tendsto_order.mp (by simpa [mul_assoc, mul_zero] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B η hη).const_mul C)).2 1 zero_lt_one

/-- Leading asymptotic error bound for `Hypergeometric.normHyperBessel` for all `m ≥ 2` and
`∀ j, -1 < σ j`:
`normHyperBessel σ x - normHyperBesselAsympLeading σ x =
  O(x ^ (-m / 2 - ∑ j, σ j - 1 / 2) * exp(x cos(π / (m + 1))))`. -/
theorem isBigO_normHyperBessel_sub_normHyperBesselAsympLeading {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    (fun x : ℝ ↦ normHyperBessel σ x - normHyperBesselAsympLeading σ x) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j - 1 / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) := by
  let κ := (m : ℝ) + 1; let t₀ := Real.cos (Real.pi / κ); let s₀ := Real.sin (Real.pi / κ)
  let δ := t₀ / 4; have hκ3 : 3 ≤ κ := hbKappa3 hm; have hκ_pos : 0 < κ := by linarith
  obtain ⟨_, _, hs₀_pos, _, _, _, _⟩ := saddle_trig_bounds hκ3
  let μ_min := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin m ↦ σ j + 1
  have hμ_pos : 0 < μ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ by linarith [hσ j]
  let c := -(1 / 2 : ℝ) * min 1 μ_min
  have hc : c ∈ Ioo (-1 : ℝ) 0 :=
    ⟨by dsimp [c]; linarith [min_le_left 1 μ_min],
      by dsimp [c]; linarith [lt_min zero_lt_one hμ_pos]⟩
  have hcσ : ∀ j : Fin m, 0 < σ j + 1 + c := fun j ↦ by
    have := (min_le_right 1 μ_min).trans (Finset.inf'_le _ (Finset.mem_univ j))
    dsimp [c]; linarith [hσ j]
  obtain ⟨hη_V, x₀_V, _, C_V, _, A_V, hvert_bd⟩ :=
    norm_verticalIntegral_hyperBesselMellinKernel_le_of_pos hm hc hcσ
  obtain ⟨S₀, _, C_E, hCE, hRay⟩ := exists_norm_hbRayErr_sub_one_le hc hcσ
  obtain ⟨η_L, hη_L, C_L, _, hL_bd⟩ := hbRay_left_outer_norm_le hm σ hc.2
    (by dsimp [c]; linarith [min_le_left 1 μ_min]) fun u h1 h2 ↦ (hRay u h1 h2).2
  obtain ⟨η_R, hη_R, C_R, _, hR_bd⟩ :=
    hbRay_right_outer_norm_le hm σ hc.2 fun u h1 h2 ↦ (hRay u h1 h2).2
  obtain ⟨C_I, _, hI_bd⟩ := hbRay_inner_norm_le hm σ hc.2 hCE hRay
  let G_gam := ∏ j : Fin m, Real.Gamma (σ j + 1); let r₀ := κ / 2 + ∑ j : Fin m, σ j
  have hG_pos : 0 < G_gam := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hσ j])
  let C_pre := 2 * Real.pi * (2 * Real.pi) ^ (-κ / 2) * κ ^ (r₀ - 1)
  let B_V := A_V + ((m : ℝ) / 2 + ∑ j : Fin m, σ j + 1 / 2)
  refine isBigO_iff.mpr ⟨G_gam * (Real.pi⁻¹ * (C_pre * C_I + 2) + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (max x₀_V (κ * max 1 (S₀ / s₀))),
    eventually_ge_atTop (1 : ℝ), eventually_rpow_mul_exp_neg_lt_one C_V B_V hη_V,
    eventually_rpow_mul_exp_neg_lt_one (C_pre * C_L) 1 (div_pos hη_L hκ_pos),
    eventually_rpow_mul_exp_neg_lt_one (C_pre * C_R) 1 (div_pos hη_R hκ_pos)] with
    x hx _ hx_V hx_L hx_R
  let X := x / κ; have hx_pos : 0 < x := by linarith
  have hX_pos : 0 < X := div_pos hx_pos hκ_pos; have hS_pos : 0 < X * s₀ := mul_pos hX_pos hs₀_pos
  let g : ℝ → ℂ := fun t ↦ hyperBesselMellinKernel σ x ((t : ℂ) + ((X * s₀ : ℝ) : ℂ) * Complex.I)
  have hint_ray : IntegrableOn g (Ioi c) := (integrableOn_hyperBesselMellinKernel_horizontal σ
    hx_pos c hS_pos.ne').mono_set Ioi_subset_Ici_self
  have hcomp_mul : ∫ t in Ioi c, g t = (X : ℂ) * ∫ ξ in Ioi (c / X), g (X * ξ) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi g (c / X) hX_pos
    rw [mul_div_cancel₀ _ hX_pos.ne'] at h1; rw [h1, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hX_pos.ne', Complex.ofReal_one, one_mul]
  have hg_eq (ξ : ℝ) : g (X * ξ) = hbPrefactor m σ x * hbIntegrand m σ x ξ := by
    dsimp [g, hbIntegrand, hbPt]; rw [show (((X * ξ : ℝ) : ℂ) + ((X * s₀ : ℝ) : ℂ) * Complex.I) =
      (X : ℂ) * ((ξ : ℂ) + (s₀ : ℂ) * Complex.I) by push_cast; ring,
      hyperBesselMellinKernel_upper_ray_eq σ hx_pos hs₀_pos, mul_assoc]
  have hint_f : IntegrableOn (hbIntegrand m σ x) (Ioi (c / X)) := by
    have hpre_ne : hbPrefactor m σ x ≠ 0 := mul_ne_zero (by
      dsimp [hbPrefactor]; simp [Real.pi_ne_zero, Complex.I_ne_zero])
      (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [show hbIntegrand m σ x = fun ξ ↦ (hbPrefactor m σ x)⁻¹ * g (X * ξ) by
      ext ξ; rw [hg_eq, inv_mul_cancel_left₀ hpre_ne] ]
    exact ((integrableOn_Ioi_comp_mul_left_iff g (c / X) hX_pos).mpr
      (by rwa [mul_div_cancel₀ _ hX_pos.ne'])).const_mul _
  have hcX_le : c / X ≤ t₀ - δ :=
    by have : c / X < 0 := div_neg_of_neg_of_pos hc.2 hX_pos; dsimp [δ]; linarith
  have ht_le : t₀ - δ ≤ t₀ + δ := (by dsimp [δ]; linarith)
  have hint_L := hint_f.mono_set fun _ (h : _ ∈ Ioc (c / X) (t₀ - δ)) ↦ h.1
  have hint_in := hint_f.mono_set fun _ (h : _ ∈ Ioc (t₀ - δ) (t₀ + δ)) ↦ hcX_le.trans_lt h.1
  have hint_R := hint_f.mono_set (Ioi_subset_Ioi (hcX_le.trans ht_le))
  let I_L := ∫ ξ in Ioc (c / X) (t₀ - δ), hbIntegrand m σ x ξ
  let I_in := ∫ ξ in Ioc (t₀ - δ) (t₀ + δ), hbIntegrand m σ x ξ
  let I_R := ∫ ξ in Ioi (t₀ + δ), hbIntegrand m σ x ξ; let I_Q := ∫ y : ℝ, hbQuadModel m σ x y
  let I_V := ∫ t in (-(X * s₀))..(X * s₀),
    hyperBesselMellinKernel σ x ((c : ℂ) + (t : ℂ) * Complex.I)
  have hdisj : Disjoint (Ioc (c / X) (t₀ - δ)) (Ioc (t₀ - δ) (t₀ + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl _)
  have hsplit_ray : ∫ ξ in Ioi (c / X), hbIntegrand m σ x ξ = I_L + I_in + I_R := by
    rw [← Ioc_union_Ioi_eq_Ioi (hcX_le.trans ht_le), setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (Ioc_union_Ioc_eq_Ioc hcX_le ht_le ▸ hint_L.union hint_in) hint_R,
      ← Ioc_union_Ioc_eq_Ioc hcX_le ht_le, setIntegral_union hdisj measurableSet_Ioc hint_L hint_in]
  have hpre_norm : ‖(X : ℂ) * hbPrefactor m σ x‖ =
      C_pre * x ^ (-(m : ℝ) / 2 + 1 / 2 - ∑ j : Fin m, σ j) := by
    have hpow : X * X ^ (-r₀) = κ ^ (r₀ - 1) * x ^ (-(m : ℝ) / 2 + 1 / 2 - ∑ j, σ j) := by
      nth_rw 1 [← Real.rpow_one X]; rw [← Real.rpow_add hX_pos, show (1 : ℝ) + -r₀ =
          -(m : ℝ) / 2 + 1 / 2 - ∑ j, σ j by dsimp [r₀, κ]; ring,
        Real.div_rpow hx_pos.le hκ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hκ_pos.le, mul_comm]
      congr 2; dsimp [r₀, κ]; ring
    dsimp [hbPrefactor, C_pre]; rw [show (x / ((m : ℝ) + 1) : ℝ) = X from rfl,
      show -(((m : ℝ) + 1) / 2) = -κ / 2 by dsimp [κ]; ring,
      show -κ / 2 - ∑ j, σ j = -r₀ by dsimp [r₀]; ring, norm_mul, norm_mul,
      Complex.norm_of_nonneg hX_pos.le, Complex.norm_of_nonneg (by positivity),
      show ‖(-2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by simp [abs_of_pos Real.pi_pos] ]
    linear_combination 2 * Real.pi * (2 * Real.pi) ^ (-κ / 2) * hpow
  let E_env := x ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j - 1 / 2) * Real.exp (x * t₀)
  have hE_pos : 0 < E_env := mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.exp_pos _)
  have h_outer {C_O η_O : ℝ} {s : Set ℝ}
      (hxO : C_pre * C_O * x ^ (1 : ℝ) * Real.exp (-(η_O / κ) * x) < 1)
      (hbdO : ‖∫ ξ in s, hbIntegrand m σ x ξ‖ ≤ C_O * Real.exp (x * t₀ - (η_O / κ) * x)) :
      ‖(X : ℂ) * hbPrefactor m σ x‖ * ‖∫ ξ in s, hbIntegrand m σ x ξ‖ ≤ E_env := by
    refine (mul_le_mul_of_nonneg_left hbdO (norm_nonneg _)).trans ?_
    rw [hpre_norm, show C_pre * x ^ (-(m : ℝ) / 2 + 1 / 2 - ∑ j, σ j) *
        (C_O * Real.exp (x * t₀ - (η_O / κ) * x)) =
        (C_pre * C_O * x ^ (1 : ℝ) * Real.exp (-(η_O / κ) * x)) * E_env by
      rw [show x ^ (-(m : ℝ) / 2 + 1 / 2 - ∑ j, σ j) = x ^ (1 : ℝ) *
          x ^ (-(m : ℝ) / 2 - ∑ j, σ j - 1 / 2) by rw [← Real.rpow_add hx_pos]; congr 1; ring,
        show Real.exp (x * t₀ - (η_O / κ) * x) = Real.exp (-(η_O / κ) * x) * Real.exp (x * t₀) by
          rw [← Real.exp_add]; congr 1; ring]; dsimp [E_env]; ring]
    exact (mul_le_mul_of_nonneg_right hxO.le hE_pos.le).trans_eq (one_mul _)
  have hx_K : κ * max 1 (S₀ / s₀) ≤ x := (le_max_right _ _).trans hx
  have hray_norm : ‖(∫ t in Ioi c, g t) - (X : ℂ) * hbPrefactor m σ x * I_Q‖ ≤
      (C_pre * C_I + 2) * E_env := by
    have hI : ‖(X : ℂ) * hbPrefactor m σ x‖ * ‖I_in - I_Q‖ ≤ (C_pre * C_I) * E_env := by
      refine (mul_le_mul_of_nonneg_left (hI_bd x hx_K hint_in) (norm_nonneg _)).trans_eq ?_
      rw [hpre_norm, show x ^ (-(m : ℝ) / 2 + 1 / 2 - ∑ j, σ j) =
        x ^ (-(m : ℝ) / 2 - ∑ j, σ j - 1 / 2) * x from by
        nth_rw 3 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos]; congr 1; ring]
      dsimp [E_env, t₀, κ]; field_simp [hx_pos.ne']
    rw [hcomp_mul]; simp_rw [hg_eq]; rw [MeasureTheory.integral_const_mul, hsplit_ray,
      show (X : ℂ) * (hbPrefactor m σ x * (I_L + I_in + I_R)) -
        (X : ℂ) * hbPrefactor m σ x * I_Q =
        ((X : ℂ) * hbPrefactor m σ x) * (I_L + (I_in - I_Q) + I_R) by ring, norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) (norm_nonneg _)).trans ?_
    rw [mul_add, mul_add]; exact (add_le_add (add_le_add (h_outer hx_L (hL_bd x hx_K)) hI)
      (h_outer hx_R (hR_bd x hx_K hint_R))).trans_eq (by ring)
  have hV_term : |(2 * Real.pi)⁻¹ * I_V.re| ≤ E_env := by
    let η_V := Real.cos (Real.pi / κ) - Real.sin (Real.pi / κ) * (Real.pi / 2 - Real.pi / κ)
    rw [show (2 * Real.pi)⁻¹ * I_V.re = ((2 * Real.pi : ℂ)⁻¹ * I_V).re by
      rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul] ]
    refine ((Complex.abs_re_le_norm _).trans (hvert_bd x ((le_max_left _ _).trans hx))).trans ?_
    rw [show C_V * x ^ A_V * Real.exp ((t₀ - η_V) * x) =
        (C_V * x ^ B_V * Real.exp (-η_V * x)) * E_env by
      rw [show x ^ A_V = x ^ B_V * x ^ (-(m : ℝ) / 2 - ∑ j, σ j - 1 / 2) by
          rw [← Real.rpow_add hx_pos]; congr 1; dsimp [B_V]; ring,
        show Real.exp ((t₀ - η_V) * x) = Real.exp (-η_V * x) * Real.exp (x * t₀) by
          rw [← Real.exp_add]; congr 1; ring]; dsimp [E_env]; ring]
    exact (mul_le_mul_of_nonneg_right hx_V.le hE_pos.le).trans_eq (one_mul _)
  have hdiff_id : normHyperBessel σ x - normHyperBesselAsympLeading σ x = G_gam *
      (-Real.pi⁻¹ * ((∫ t in Ioi c, g t) - (X : ℂ) * hbPrefactor m σ x * I_Q).im -
        (2 * Real.pi)⁻¹ * I_V.re) := by
    have hu' : G_gam⁻¹ * normHyperBessel σ x =
        -Real.pi⁻¹ * (∫ t in Ioi c, g t).im - (2 * Real.pi)⁻¹ * I_V.re := by
      dsimp [G_gam, I_V]; rw [real_regularizedHyperBessel_eq_uContour hσ hx_pos hc hS_pos,
        show (∫ t in Ioi c, (hyperBesselMellinKernel σ x ((t : ℂ) +
          ((X * s₀ : ℝ) : ℂ) * Complex.I)).im) = (∫ t in Ioi c, g t).im by
          simpa only [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm hint_ray]; ring
    have hq' : G_gam⁻¹ * normHyperBesselAsympLeading σ x =
        -Real.pi⁻¹ * ((X : ℂ) * hbPrefactor m σ x * I_Q).im := by
      dsimp [G_gam]; rw [← hbModel_quad_integral_eq hm hσ hx_pos, neg_mul]
    rw [← mul_inv_cancel_left₀ hG_pos.ne' (normHyperBessel σ x),
      ← mul_inv_cancel_left₀ hG_pos.ne' (normHyperBesselAsympLeading σ x),
      ← mul_sub, hu', hq', Complex.sub_im]; ring
  have him_bd : |-Real.pi⁻¹ * ((∫ t in Ioi c, g t) - (X : ℂ) * hbPrefactor m σ x * I_Q).im| ≤
      Real.pi⁻¹ * ((C_pre * C_I + 2) * E_env) := by
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hray_norm) (by positivity)
  rw [hdiff_id, Real.norm_eq_abs, abs_mul, abs_of_pos hG_pos,
    show ‖x ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j - 1 / 2) *
      Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))‖ = E_env from
      Real.norm_of_nonneg hE_pos.le]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add him_bd hV_term))
    hG_pos.le).trans_eq (by ring)

/-- Little-o leading asymptotic error bound for `Hypergeometric.normHyperBessel` for all
`m ≥ 2` and `∀ j, -1 < σ j`. -/
theorem isLittleO_normHyperBessel_sub_normHyperBesselAsympLeading {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    (fun x : ℝ ↦ normHyperBessel σ x - normHyperBesselAsympLeading σ x) =o[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2 - ∑ j : Fin m, σ j) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) :=
  (isBigO_normHyperBessel_sub_normHyperBesselAsympLeading hm hσ).trans_isLittleO
    (isLittleO_rpow_mul_exp_of_lt (by linarith))

/-- Leading asymptotic error bound for `Hypergeometric.hyperBessel` for all `m ≥ 2` and
`∀ j, -1 < σ j`:
`hyperBessel σ x - hyperBesselAsympLeading σ x =
  O(x ^ (-m / 2 - 1 / 2) * exp(x cos(π / (m + 1))))`. -/
theorem isBigO_hyperBessel_sub_hyperBesselAsympLeading {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    (fun x : ℝ ↦ hyperBessel σ x - hyperBesselAsympLeading σ x) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2 - 1 / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) := by
  let κ := (m : ℝ) + 1; let C_fac := κ ^ (-∑ j : Fin m, σ j) / ∏ j : Fin m, Real.Gamma (σ j + 1)
  obtain ⟨C, hC_bd⟩ := isBigO_iff.mp (isBigO_normHyperBessel_sub_normHyperBesselAsympLeading hm hσ)
  refine isBigO_iff.mpr ⟨|C_fac| * C, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hC_bd] with x hx hx_bd
  rw [show hyperBessel σ x - hyperBesselAsympLeading σ x = C_fac * x ^ (∑ j, σ j) *
      (normHyperBessel σ x - normHyperBesselAsympLeading σ x) by
    dsimp [C_fac, κ]; rw [hyperBessel_eq_mul_normHyperBessel,
      hyperBesselAsympLeading_eq_mul_normHyperBesselAsympLeading hσ hx,
      Real.div_rpow hx.le (by positivity : 0 ≤ (m : ℝ) + 1),
      Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + 1)]; ring,
    norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le,
    mul_assoc, ← show x ^ (∑ j, σ j) * ‖x ^ (-(m : ℝ) / 2 - ∑ j, σ j - 1 / 2) *
      Real.exp (x * Real.cos (Real.pi / κ))‖ = ‖x ^ (-(m : ℝ) / 2 - 1 / 2) *
      Real.exp (x * Real.cos (Real.pi / κ))‖ by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← Real.rpow_add hx]; congr 2; ring]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_bd (by positivity))
    (abs_nonneg _)).trans_eq (by ring)

/-- Little-o leading asymptotic error bound for `Hypergeometric.hyperBessel` for all `m ≥ 2` and
`∀ j, -1 < σ j`. -/
theorem isLittleO_hyperBessel_sub_hyperBesselAsympLeading {m : ℕ} (hm : 2 ≤ m)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    (fun x : ℝ ↦ hyperBessel σ x - hyperBesselAsympLeading σ x) =o[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) :=
  (isBigO_hyperBessel_sub_hyperBesselAsympLeading hm hσ).trans_isLittleO
    (isLittleO_rpow_mul_exp_of_lt (by linarith))

/-! ### 6. Phase-Sign Sharpness Witnesses -/

private lemma not_isLittleO_sub_of_seq {f g h env₀ env : ℝ → ℝ} (seq : ℕ → ℝ) {c : ℝ}
    (hgood : (fun x ↦ f x - g x) =o[atTop] env₀) (hc : 0 < c) (htend : Tendsto seq atTop atTop)
    (hprop : ∀ᶠ n : ℕ in atTop, ‖env₀ (seq n)‖ = ‖env (seq n)‖ ∧ 0 < ‖env (seq n)‖ ∧
      c * ‖env (seq n)‖ ≤ |g (seq n) - h (seq n)|) : ¬ ((fun x ↦ f x - h x) =o[atTop] env) := by
  intro hbad
  obtain ⟨n, ⟨⟨hgn, hbn⟩, hn0, _, hdiff⟩⟩ := (((htend.eventually ((isLittleO_iff.mp hgood)
    (by positivity : 0 < c / 4))).and (htend.eventually ((isLittleO_iff.mp hbad)
    (by positivity : 0 < c / 4)))).and hprop).exists
  have htri : |g (seq n) - h (seq n)| ≤ |f (seq n) - g (seq n)| + |f (seq n) - h (seq n)| := by
    simpa [sub_sub_sub_cancel_left] using
      (abs_sub (f (seq n) - h (seq n)) (f (seq n) - g (seq n))).trans_eq (add_comm _ _)
  rw [Real.norm_eq_abs] at hgn hbn; rw [hn0] at hgn; nlinarith

/-- Phase-sign sharpness witness at `m = 1`: replacing `-∑ j, σ j` by `+∑ j, σ j` in
`Hypergeometric.hyperBesselAsympTheta` produces the wrong cosine phase for `J_1(x)` (`σ = ![1]`)
and violates the `o(x ^ (-1 / 2))` asymptotic relation. -/
theorem not_hyperBesselAsymp_sign_plus_sum_finOne :
    ¬ ((fun x : ℝ ↦ hyperBessel (![1] : Fin 1 → ℝ) x -
        (2 * (2 * Real.pi) ^ (-(1 : ℝ) / 2) / Real.sqrt ((1 : ℝ) + 1)) *
          (x / ((1 : ℝ) + 1)) ^ (-(1 : ℝ) / 2) *
          Real.exp (x * Real.cos (Real.pi / ((1 : ℝ) + 1))) *
          Real.cos (x * Real.sin (Real.pi / ((1 : ℝ) + 1)) +
            Real.pi * (-((1 : ℝ) / 2) + ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j) / ((1 : ℝ) + 1)))
      =o[atTop]
      (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / ((1 : ℝ) + 1))))) := by
  let seq : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) + 3 * Real.pi / 4
  refine not_isLittleO_sub_of_seq seq
    (isLittleO_hyperBessel_sub_hyperBesselAsympLeading_finOne (ν := 1) (by norm_num))
    (by positivity : 0 < 2 * Real.sqrt (2 / Real.pi)) (tendsto_atTop_add_const_right atTop _
      (Tendsto.const_mul_atTop Real.two_pi_pos tendsto_natCast_atTop_atTop)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx0 : 0 < seq n := by dsimp [seq]; positivity
  have hπ2 : Real.pi / ((1 : ℝ) + 1) = Real.pi / 2 := by norm_num
  have hlead : hyperBesselAsympLeading ![1] (seq n) =
      Real.sqrt (2 / Real.pi) * (seq n) ^ (-(1 : ℝ) / 2) := by
    rw [hyperBesselAsympLeading_finOne 1 hx0, Real.hankelPhase_def,
      show seq n - 1 * Real.pi / 2 - Real.pi / 4 = (n : ℝ) * (2 * Real.pi) by dsimp [seq]; ring,
      Real.cos_nat_mul_two_pi, mul_one, show 2 / (Real.pi * seq n) = (2 / Real.pi) * (seq n)⁻¹ by
        rw [div_eq_mul_inv, mul_inv]; ring, Real.sqrt_mul (by positivity), Real.sqrt_inv,
      Real.sqrt_eq_rpow (seq n), ← Real.rpow_neg hx0.le, ← neg_div]
  have hpre : (2 * (2 * Real.pi) ^ (-(1 : ℝ) / 2) / Real.sqrt ((1 : ℝ) + 1)) *
      (seq n / ((1 : ℝ) + 1)) ^ (-(1 : ℝ) / 2) *
      Real.exp (seq n * Real.cos (Real.pi / ((1 : ℝ) + 1))) =
      hyperBesselAsympLeading ![1] (seq n) := by
    rw [hyperBesselAsympLeading_apply, hyperBesselAsympTheta_finOne, Nat.cast_one, hπ2,
      Real.sin_pi_div_two, mul_one, show seq n + Real.pi * (-(1 / 2 : ℝ) - 1) / ((1 : ℝ) + 1) =
        (n : ℝ) * (2 * Real.pi) by dsimp [seq]; ring, Real.cos_nat_mul_two_pi, mul_one, neg_div]
  have henv : 0 < (seq n) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have heq : ‖(seq n) ^ (-(1 : ℝ) / 2) * Real.exp (seq n * Real.cos (Real.pi / ((1 : ℝ) + 1)))‖ =
      (seq n) ^ (-(1 : ℝ) / 2) := by
    rw [hπ2, Real.cos_pi_div_two, mul_zero, Real.exp_zero, mul_one, Real.norm_of_nonneg henv.le]
  refine ⟨by rw [heq, Real.norm_eq_abs, ← neg_div, abs_of_pos henv], by rwa [heq], ?_⟩
  have hcos : Real.cos (seq n * Real.sin (Real.pi / ((1 : ℝ) + 1)) + Real.pi *
      (-((1 : ℝ) / 2) + ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j) / ((1 : ℝ) + 1)) = -1 := by
    rw [hπ2, Real.sin_pi_div_two, Fin.sum_univ_one, Matrix.cons_val_zero, show seq n * 1 +
      Real.pi * (-((1 : ℝ) / 2) + 1) / ((1 : ℝ) + 1) = (n : ℝ) * (2 * Real.pi) + Real.pi by
        dsimp [seq]; ring, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  rw [heq, hcos, hpre, hlead, show Real.sqrt (2 / Real.pi) * (seq n) ^ (-(1 : ℝ) / 2) -
    Real.sqrt (2 / Real.pi) * (seq n) ^ (-(1 : ℝ) / 2) * -1 =
    2 * Real.sqrt (2 / Real.pi) * (seq n) ^ (-(1 : ℝ) / 2) by ring, abs_of_pos (by positivity)]

/-- Phase-sign sharpness witness at `m = 2`: replacing `-∑ j, σ j` by `+∑ j, σ j` in
`Hypergeometric.hyperBesselAsympTheta` produces the wrong cosine phase for `σ = ![1, 0]` and
violates the `o(x ^ (-1) * exp(x cos(π / 3)))` asymptotic relation. -/
theorem not_hyperBesselAsymp_sign_plus_sum :
    ¬ ((fun x : ℝ ↦ hyperBessel (![1, 0] : Fin 2 → ℝ) x -
        (2 * (2 * Real.pi) ^ (-(2 : ℝ) / 2) / Real.sqrt ((2 : ℝ) + 1)) *
          (x / ((2 : ℝ) + 1)) ^ (-(2 : ℝ) / 2) *
          Real.exp (x * Real.cos (Real.pi / ((2 : ℝ) + 1))) *
          Real.cos (x * Real.sin (Real.pi / ((2 : ℝ) + 1)) +
            Real.pi * (-((2 : ℝ) / 2) + ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j) / ((2 : ℝ) + 1)))
      =o[atTop]
      (fun x : ℝ ↦ x ^ (-(2 : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / ((2 : ℝ) + 1))))) := by
  have hs3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let seq : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) / Real.sin (Real.pi / 3)
  let c₀ := 3 * (2 * (2 * Real.pi) ^ (-1 : ℝ) / Real.sqrt 3)
  refine not_isLittleO_sub_of_seq seq (isLittleO_hyperBessel_sub_hyperBesselAsympLeading (m := 2)
      (by norm_num) (σ := ![1, 0]) fun j ↦ by fin_cases j <;> norm_num)
    (by dsimp [c₀]; positivity : 0 < 3 / 2 * c₀) (Tendsto.atTop_div_const hs3
      (Tendsto.const_mul_atTop Real.two_pi_pos tendsto_natCast_atTop_atTop)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx0 : 0 < seq n := div_pos (mul_pos Real.two_pi_pos (Nat.cast_pos.mpr hn)) hs3
  let env := (seq n) ^ (-(2 : ℝ) / 2) * Real.exp (seq n * Real.cos (Real.pi / ((2 : ℝ) + 1)))
  have henv : 0 < env := mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _)
  have hpre : (2 * (2 * Real.pi) ^ (-(2 : ℝ) / 2) / Real.sqrt ((2 : ℝ) + 1)) *
      (seq n / ((2 : ℝ) + 1)) ^ (-(2 : ℝ) / 2) *
      Real.exp (seq n * Real.cos (Real.pi / ((2 : ℝ) + 1))) = c₀ * env := by
    rw [show (seq n / ((2 : ℝ) + 1)) ^ (-(2 : ℝ) / 2) = 3 * (seq n) ^ (-(2 : ℝ) / 2) by
      rw [show (2 : ℝ) + 1 = 3 by norm_num, show -(2 : ℝ) / 2 = -1 by norm_num,
        Real.rpow_neg_one, Real.rpow_neg_one, inv_div]; ring]; dsimp [c₀, env]; norm_num; ring
  have hsin : seq n * Real.sin (Real.pi / ((2 : ℝ) + 1)) = (n : ℝ) * (2 * Real.pi) := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num]; dsimp [seq]; field_simp [hs3.ne']
  have heq : ‖env‖ = env := Real.norm_of_nonneg henv.le
  refine ⟨rfl, by rwa [heq], ?_⟩
  have hsin_z : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  have hcos₁ : Real.cos (seq n * Real.sin (Real.pi / ((2 : ℝ) + 1)) +
      Real.pi * hyperBesselAsympTheta (![1, 0] : Fin 2 → ℝ) / ((2 : ℝ) + 1)) = -(1 / 2 : ℝ) := by
    rw [show hyperBesselAsympTheta (![1, 0] : Fin 2 → ℝ) = -2 by
        simp [hyperBesselAsympTheta_apply]; norm_num,
      show seq n * Real.sin (Real.pi / ((2 : ℝ) + 1)) + Real.pi * (-2 : ℝ) / ((2 : ℝ) + 1) =
        (n : ℝ) * (2 * Real.pi) - (Real.pi - Real.pi / 3) by rw [hsin]; ring,
      Real.cos_sub, Real.cos_nat_mul_two_pi, hsin_z, one_mul, zero_mul, add_zero,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos₂ : Real.cos (seq n * Real.sin (Real.pi / ((2 : ℝ) + 1)) + Real.pi *
      (-((2 : ℝ) / 2) + ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j) / ((2 : ℝ) + 1)) = 1 := by
    rw [show ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j = 1 by simp, show seq n * Real.sin (Real.pi /
        ((2 : ℝ) + 1)) + Real.pi * (-((2 : ℝ) / 2) + 1) / ((2 : ℝ) + 1) = (n : ℝ) * (2 * Real.pi)
        by rw [hsin]; ring, Real.cos_nat_mul_two_pi]
  rw [heq, hyperBesselAsympLeading_apply, show ((2 : ℕ) : ℝ) = 2 by norm_num, hpre, hcos₁, hcos₂,
    show c₀ * env * -(1 / 2 : ℝ) - c₀ * env * 1 = -(3 / 2 * c₀ * env) by ring, abs_neg,
    abs_of_pos (by dsimp [c₀]; positivity)]

end Hypergeometric
