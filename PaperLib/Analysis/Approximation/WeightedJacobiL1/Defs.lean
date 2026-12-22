module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted $L^p$ Spaces and Weighted Sobolev Spaces for Jacobi Weights

Foundational definitions and API for weighted $L^p$ norms on $[-1, 1]$, the boundary-weight
factor $\varphi(t) = \sqrt{1 - t^2}$ (`Polynomial.jacobiPhi`), locally absolutely continuous
functions on $(-1, 1)$ (`Polynomial.ACOnOpenUnitInterval`), and weighted Sobolev spaces
$W_r^p(w)$ (`Polynomial.MemWeightedSobolev`, `Polynomial.weightedSobolevNorm`).

## Main declarations

* Boundary factor: `Polynomial.jacobiPhi`, `Polynomial.jacobiPhi_def`, `Polynomial.jacobiPhi_apply`,
  `Polynomial.jacobiPhi_nonneg`, `Polynomial.jacobiPhi_pos`, `Polynomial.jacobiPhi_sq`,
  `Polynomial.jacobiPhi_neg`, `Polynomial.jacobiPhi_zero`, `Polynomial.jacobiPhi_one`,
  `Polynomial.jacobiPhi_neg_one`, `Polynomial.jacobiPhi_cos`, `Polynomial.jacobiPhi_cos_of_mem_Icc`,
  `Polynomial.continuous_jacobiPhi`, `Polynomial.jacobiPhi_eq_jacobiWeight_half`,
  `Polynomial.jacobiPhi_rpow_mul_jacobiWeight`, `Polynomial.jacobiPhi_pow_mul_jacobiWeight`,
  `Polynomial.ae_jacobiPhi_rpow_mul_jacobiWeight_Ioc`,
  `Polynomial.ae_jacobiPhi_pow_mul_jacobiWeight_Ioc`.
* Weighted $L^p$ and $L^1$ spaces: `Polynomial.weightedLpNorm`, `Polynomial.weightedLpNorm_def`,
  `Polynomial.weightedL1Norm`, `Polynomial.weightedL1Norm_def`, `Polynomial.weightedLpNorm_one`,
  `Polynomial.weightedLpNorm_nonneg`, `Polynomial.weightedL1Norm_nonneg`,
  `Polynomial.weightedL1Norm_zero`, `Polynomial.weightedL1Norm_fun_zero`,
  `Polynomial.weightedLpNorm_zero`, `Polynomial.weightedLpNorm_fun_zero`,
  `Polynomial.weightedLpNorm_neg`, `Polynomial.weightedL1Norm_neg`,
  `Polynomial.weightedLpNorm_sub_comm`, `Polynomial.weightedL1Norm_sub_comm`,
  `Polynomial.weightedLpNorm_smul`, `Polynomial.weightedL1Norm_smul`,
  `Polynomial.weightedLpNorm_congr_ae`, `Polynomial.weightedL1Norm_congr_ae`,
  `Polynomial.MemWeightedLp`, `Polynomial.memWeightedLp_iff`, `Polynomial.MemWeightedL1`,
  `Polynomial.memWeightedL1_iff`, `Polynomial.memWeightedL1_iff_integrableOn`,
  `Polynomial.memWeightedL1_iff_integrableOn_Ioo`, `Polynomial.MemWeightedL1.aestronglyMeasurable`,
  `Polynomial.MemWeightedL1.intervalIntegrable_abs`,
  `Polynomial.memWeightedL1_iff_memWeightedLp_one`, `Polynomial.MemWeightedL1.memWeightedLp_one`,
  `Polynomial.memWeightedLp_iff_memLp`, `Polynomial.MemWeightedLp.weightedLpNorm_eq_lpNorm`,
  `Polynomial.MemWeightedLp.zero`, `Polynomial.MemWeightedL1.zero`,
  `Polynomial.MemWeightedLp.neg`, `Polynomial.MemWeightedL1.neg`,
  `Polynomial.MemWeightedLp.add`, `Polynomial.MemWeightedL1.add`, `Polynomial.MemWeightedLp.sub`,
  `Polynomial.MemWeightedL1.sub`, `Polynomial.MemWeightedLp.smul`, `Polynomial.MemWeightedL1.smul`,
  `Polynomial.MemWeightedLp.congr_ae`, `Polynomial.MemWeightedL1.congr_ae`,
  `Polynomial.MemWeightedLp.congr_weight_ae`, `Polynomial.MemWeightedL1.congr_weight_ae`,
  `Polynomial.weightedLpNorm_add_le`, `Polynomial.weightedLpNorm_sub_le`,
  `Polynomial.weightedL1Norm_add_le`, `Polynomial.weightedL1Norm_sub_le`,
  `Polynomial.memWeightedL1_jacobiWeight_of_continuousOn`, `Polynomial.weightedL1Norm_poly_mem`,
  `Polynomial.memWeightedLp_poly_jacobiWeight`, `Polynomial.MemWeightedLp.mul_jacobiPhi_pow`,
  `Polynomial.MemWeightedL1.mul_jacobiPhi_pow`.
* Local AC and weighted Sobolev spaces: `Polynomial.ACOnOpenUnitInterval`,
  `Polynomial.acOnOpenUnitInterval_iff`, `Polynomial.ACOnOpenUnitInterval.continuousOn`,
  `Polynomial.ACOnOpenUnitInterval.zero`, `Polynomial.ACOnOpenUnitInterval.const`,
  `Polynomial.ACOnOpenUnitInterval.add`, `Polynomial.ACOnOpenUnitInterval.neg`,
  `Polynomial.ACOnOpenUnitInterval.sub`, `Polynomial.ACOnOpenUnitInterval.smul`,
  `Polynomial.ACOnOpenUnitInterval.congr_on`, `Polynomial.ACOnOpenUnitInterval.ae_differentiableAt`,
  `Polynomial.ACOnOpenUnitInterval.intervalIntegrable_deriv`,
  `Polynomial.ACOnOpenUnitInterval.integral_deriv_eq_sub`,
  `Polynomial.ContinuousOn.acOnOpenUnitInterval_of_hasDerivAt`,
  `Polynomial.ContDiffOn.acOnOpenUnitInterval`, `Polynomial.ACOnOpenUnitInterval.comp_neg`,
  `Polynomial.MemWeightedSobolev`, `Polynomial.memWeightedSobolev_iff`,
  `Polynomial.memWeightedSobolev_one_iff`, `Polynomial.MemWeightedSobolev.one_le`,
  `Polynomial.MemWeightedSobolev.memWeightedLp`, `Polynomial.MemWeightedSobolev.memWeightedL1`,
  `Polynomial.MemWeightedSobolev.contDiffOn`, `Polynomial.MemWeightedSobolev.acOnOpenUnitInterval`,
  `Polynomial.MemWeightedSobolev.memWeightedLp_iteratedDeriv`, `Polynomial.weightedSobolevNorm`,
  `Polynomial.weightedSobolevNorm_def`, `Polynomial.weightedSobolevNorm_nonneg`,
  `Polynomial.MemWeightedSobolev.zero`, `Polynomial.MemWeightedSobolev.neg`,
  `Polynomial.MemWeightedSobolev.smul`, `Polynomial.MemWeightedSobolev.add`,
  `Polynomial.MemWeightedSobolev.sub`, `Polynomial.MemWeightedSobolev.congr_weight_ae`,
  `Polynomial.weightedSobolevNorm_add_le`, `Polynomial.weightedSobolevNorm_smul`,
  `Polynomial.MemWeightedSobolev.contDiffOn_mem`, `Polynomial.MemWeightedSobolev.contDiff_mem`,
  `Polynomial.MemWeightedSobolev.poly`, `Polynomial.memWeightedL1_Ioo_neg_one_zero_of_ac`,
  `Polynomial.memWeightedL1_of_ac_deriv`,
  `Polynomial.MemWeightedSobolev.memWeightedL1_iteratedDeriv_of_le`,
  `Polynomial.MemWeightedSobolev.deriv`, `Polynomial.MemWeightedSobolev.deriv_jacobiWeight`.

## References

* Z. Ditzian and V. Totik, *Moduli of Smoothness*, Springer, 1987.
* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Real Topology

namespace Polynomial

/-! ### The boundary factor $\varphi(t) = \sqrt{1 - t^2}$ -/

/-- The Jacobi boundary factor $\varphi(t) = \sqrt{1 - t^2}$. -/
def jacobiPhi (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

/-- Definitional unfolding of `Polynomial.jacobiPhi`. -/
theorem jacobiPhi_def (t : ℝ) : jacobiPhi t = Real.sqrt (1 - t ^ 2) := rfl

/-- Pointwise evaluation formula for `Polynomial.jacobiPhi`. -/
@[grind =] theorem jacobiPhi_apply (t : ℝ) : jacobiPhi t = Real.sqrt (1 - t ^ 2) := rfl

/-- Nonnegativity of `Polynomial.jacobiPhi`. -/
theorem jacobiPhi_nonneg (t : ℝ) : 0 ≤ jacobiPhi t := Real.sqrt_nonneg _

/-- Strict positivity of `Polynomial.jacobiPhi` on `(-1, 1)`. -/
theorem jacobiPhi_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < jacobiPhi t :=
  Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])

/-- Squaring identity `jacobiPhi t ^ 2 = 1 - t ^ 2` for `t ∈ [-1, 1]`. -/
theorem jacobiPhi_sq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : jacobiPhi t ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (by nlinarith [ht.1, ht.2])

/-- Evenness of `Polynomial.jacobiPhi`. -/
@[simp, grind =] theorem jacobiPhi_neg (t : ℝ) : jacobiPhi (-t) = jacobiPhi t := by
  simp [jacobiPhi_def]

/-- Evaluation `jacobiPhi 0 = 1`. -/
@[simp, grind =] theorem jacobiPhi_zero : jacobiPhi 0 = 1 := by simp [jacobiPhi_def]

/-- Evaluation `jacobiPhi 1 = 0`. -/
@[simp, grind =] theorem jacobiPhi_one : jacobiPhi 1 = 0 := by simp [jacobiPhi_def]

/-- Evaluation `jacobiPhi (-1) = 0`. -/
@[grind =] theorem jacobiPhi_neg_one : jacobiPhi (-1) = 0 := by simp [jacobiPhi_def]

/-- Trigonometric evaluation `jacobiPhi (Real.cos θ) = |Real.sin θ|`. -/
@[simp, grind =] theorem jacobiPhi_cos (θ : ℝ) : jacobiPhi (Real.cos θ) = |Real.sin θ| := by
  rw [jacobiPhi_def, ← Real.sin_sq, Real.sqrt_sq_eq_abs]

/-- Trigonometric evaluation `jacobiPhi (Real.cos θ) = Real.sin θ` on `[0, π]`. -/
theorem jacobiPhi_cos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    jacobiPhi (Real.cos θ) = Real.sin θ := by
  rw [jacobiPhi_cos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]

/-- Continuity of `Polynomial.jacobiPhi` on `ℝ`. -/
@[fun_prop] theorem continuous_jacobiPhi : Continuous jacobiPhi :=
  (continuous_const.sub (continuous_id.pow 2)).sqrt

/-- Expression of `jacobiPhi` as the Jacobi weight `(1 / 2, 1 / 2)` on `[-1, 1]`. -/
theorem jacobiPhi_eq_jacobiWeight_half {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    jacobiPhi t = jacobiWeight (1 / 2) (1 / 2) t := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [jacobiPhi_def, jacobiWeight_def, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.sqrt_mul h1, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Real-power multiplication of `jacobiPhi` with `jacobiWeight` on `(-1, 1)`. -/
theorem jacobiPhi_rpow_mul_jacobiWeight (α β r : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    jacobiPhi t ^ r * jacobiWeight α β t = jacobiWeight (α + r / 2) (β + r / 2) t := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht.2
  have h2 : 0 < 1 + t := by linarith [ht.1]
  rw [jacobiPhi_eq_jacobiWeight_half (Ioo_subset_Icc_self ht), jacobiWeight_def,
    Real.mul_rpow (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _),
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le, jacobiWeight_def, jacobiWeight_def]
  rw [show (1 / 2 : ℝ) * r = r / 2 by ring, mul_mul_mul_comm,
    ← Real.rpow_add h1, ← Real.rpow_add h2, add_comm (r / 2) α, add_comm (r / 2) β]

/-- Natural-power multiplication of `jacobiPhi` with `jacobiWeight` on `(-1, 1)`. -/
theorem jacobiPhi_pow_mul_jacobiWeight (α β : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    jacobiPhi t ^ k * jacobiWeight α β t =
      jacobiWeight (α + (k : ℝ) / 2) (β + (k : ℝ) / 2) t := by
  simpa [Real.rpow_natCast] using jacobiPhi_rpow_mul_jacobiWeight α β (k : ℝ) ht

/-- Almost-everywhere equality of `jacobiPhi ^ r * jacobiWeight α β` and
`jacobiWeight (α + r / 2) (β + r / 2)` on `Ioc (-1) 1`. -/
theorem ae_jacobiPhi_rpow_mul_jacobiWeight_Ioc (α β r : ℝ) :
    (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
      jacobiWeight (α + r / 2) (β + r / 2) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ jacobiPhi_rpow_mul_jacobiWeight α β r ht

/-- Almost-everywhere equality of `jacobiPhi ^ k * jacobiWeight α β` and
`jacobiWeight (α + k / 2) (β + k / 2)` on `Ioc (-1) 1`. -/
theorem ae_jacobiPhi_pow_mul_jacobiWeight_Ioc (α β : ℝ) (k : ℕ) :
    (fun t ↦ jacobiPhi t ^ k * jacobiWeight α β t) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
      jacobiWeight (α + (k : ℝ) / 2) (β + (k : ℝ) / 2) := by
  simpa [Real.rpow_natCast] using ae_jacobiPhi_rpow_mul_jacobiWeight_Ioc α β (k : ℝ)

/-! ### Weighted $L^p$ and $L^1$ spaces on `[-1, 1]` -/

/-- Weighted $L^p([-1, 1])$ norm `‖f‖_{L^p_w} = (∫_{-1}^1 |f(t) w(t)|^p dt)^{1/p}`. -/
def weightedLpNorm (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (-1 : ℝ)..1, |f t * w t| ^ p) ^ (1 / p)

/-- Definitional unfolding of `Polynomial.weightedLpNorm`. -/
theorem weightedLpNorm_def (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) :
    weightedLpNorm w p f = (∫ t in (-1 : ℝ)..1, |f t * w t| ^ p) ^ (1 / p) := rfl

/-- Weighted $L^1([-1, 1])$ norm `‖f‖_{L^1_w} = ∫_{-1}^1 |f(t) w(t)| dt`. -/
def weightedL1Norm (w : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, |f t * w t|

/-- Definitional unfolding of `Polynomial.weightedL1Norm`. -/
theorem weightedL1Norm_def (w : ℝ → ℝ) (f : ℝ → ℝ) :
    weightedL1Norm w f = ∫ t in (-1 : ℝ)..1, |f t * w t| := rfl

/-- Specialization `weightedLpNorm w 1 f = weightedL1Norm w f`. -/
@[simp, grind =] theorem weightedLpNorm_one (w : ℝ → ℝ) (f : ℝ → ℝ) :
    weightedLpNorm w 1 f = weightedL1Norm w f := by
  simp [weightedLpNorm_def, weightedL1Norm_def]

/-- Nonnegativity of `Polynomial.weightedLpNorm`. -/
theorem weightedLpNorm_nonneg (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) : 0 ≤ weightedLpNorm w p f :=
  Real.rpow_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) _

/-- Nonnegativity of `Polynomial.weightedL1Norm`. -/
theorem weightedL1Norm_nonneg (w : ℝ → ℝ) (f : ℝ → ℝ) : 0 ≤ weightedL1Norm w f := by
  simpa using weightedLpNorm_nonneg w 1 f

/-- Zero function has `weightedL1Norm w 0 = 0`. -/
@[simp, grind =] theorem weightedL1Norm_zero (w : ℝ → ℝ) : weightedL1Norm w 0 = 0 := by
  simp [weightedL1Norm_def]

/-- Zero function `fun _ ↦ 0` has `weightedL1Norm w (fun _ ↦ 0) = 0`. -/
@[simp, grind =] theorem weightedL1Norm_fun_zero (w : ℝ → ℝ) :
    weightedL1Norm w (fun _ ↦ 0) = 0 := by
  simp [weightedL1Norm_def]

/-- Zero function has `weightedLpNorm w p 0 = 0` for `0 < p`. -/
theorem weightedLpNorm_zero {p : ℝ} (hp : 0 < p) (w : ℝ → ℝ) : weightedLpNorm w p 0 = 0 := by
  rw [weightedLpNorm_def]
  simp only [Pi.zero_apply, zero_mul, abs_zero, Real.zero_rpow hp.ne',
    intervalIntegral.integral_zero, one_div, Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Zero function `fun _ ↦ 0` has `weightedLpNorm w p (fun _ ↦ 0) = 0` for `0 < p`. -/
theorem weightedLpNorm_fun_zero {p : ℝ} (hp : 0 < p) (w : ℝ → ℝ) :
    weightedLpNorm w p (fun _ ↦ 0) = 0 :=
  weightedLpNorm_zero hp w

/-- Negation invariance of `Polynomial.weightedLpNorm`. -/
@[simp, grind =] theorem weightedLpNorm_neg (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) :
    weightedLpNorm w p (-f) = weightedLpNorm w p f := by
  simp [weightedLpNorm_def]

/-- Negation invariance of `Polynomial.weightedL1Norm`. -/
@[simp, grind =] theorem weightedL1Norm_neg (w : ℝ → ℝ) (f : ℝ → ℝ) :
    weightedL1Norm w (-f) = weightedL1Norm w f := by
  simp [weightedL1Norm_def]

/-- Symmetry of `weightedLpNorm w p (f - g)`. -/
theorem weightedLpNorm_sub_comm (w : ℝ → ℝ) (p : ℝ) (f g : ℝ → ℝ) :
    weightedLpNorm w p (f - g) = weightedLpNorm w p (g - f) := by
  rw [← weightedLpNorm_neg, neg_sub]

/-- Symmetry of `weightedL1Norm w (f - g)`. -/
theorem weightedL1Norm_sub_comm (w : ℝ → ℝ) (f g : ℝ → ℝ) :
    weightedL1Norm w (f - g) = weightedL1Norm w (g - f) := by
  rw [← weightedL1Norm_neg, neg_sub]

/-- Positive homogeneity of `Polynomial.weightedLpNorm` for `0 < p`. -/
theorem weightedLpNorm_smul {p : ℝ} (hp : 0 < p) (w : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    weightedLpNorm w p (c • f) = |c| * weightedLpNorm w p f := by
  rw [weightedLpNorm_def, weightedLpNorm_def]
  have heq : (fun t : ℝ ↦ |(c • f) t * w t| ^ p) = fun t : ℝ ↦ |c| ^ p * |f t * w t| ^ p := by
    ext t
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, abs_mul]
    exact Real.mul_rpow (abs_nonneg c) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hint_nn : 0 ≤ ∫ t in (-1 : ℝ)..1, |f t * w t| ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [heq, intervalIntegral.integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hint_nn, one_div,
    Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

/-- Homogeneity of `Polynomial.weightedL1Norm` under scalar multiplication. -/
theorem weightedL1Norm_smul (w : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    weightedL1Norm w (c • f) = |c| * weightedL1Norm w f := by
  simpa using weightedLpNorm_smul one_pos w c f

/-- Almost-everywhere congruence on `Ioc (-1) 1` for `Polynomial.weightedLpNorm`. -/
theorem weightedLpNorm_congr_ae {w : ℝ → ℝ} {p : ℝ} {f g : ℝ → ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = g t) :
    weightedLpNorm w p f = weightedLpNorm w p g := by
  rw [weightedLpNorm_def, weightedLpNorm_def, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioc] at h
  filter_upwards [h] with t ht hmem
  rw [ht hmem]

/-- Almost-everywhere congruence on `Ioc (-1) 1` for `Polynomial.weightedL1Norm`. -/
theorem weightedL1Norm_congr_ae {w : ℝ → ℝ} {f g : ℝ → ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = g t) :
    weightedL1Norm w f = weightedL1Norm w g := by
  simpa using weightedLpNorm_congr_ae (p := 1) h

/-- Weighted $L^p([-1, 1])$ membership: `1 ≤ p`, strong a.e. measurability of `t ↦ f t * w t` on
`(-1, 1]`, and interval integrability of `|f t * w t| ^ p` on `[-1, 1]`. -/
def MemWeightedLp (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) : Prop :=
  1 ≤ p ∧
    AEStronglyMeasurable (fun t ↦ f t * w t) (volume.restrict (Ioc (-1 : ℝ) 1)) ∧
    IntervalIntegrable (fun t ↦ |f t * w t| ^ p) volume (-1) 1

/-- Definitional characterization of `Polynomial.MemWeightedLp`. -/
theorem memWeightedLp_iff (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) :
    MemWeightedLp w p f ↔ 1 ≤ p ∧
      AEStronglyMeasurable (fun t ↦ f t * w t) (volume.restrict (Ioc (-1 : ℝ) 1)) ∧
      IntervalIntegrable (fun t ↦ |f t * w t| ^ p) volume (-1) 1 :=
  Iff.rfl

/-- Weighted $L^1([-1, 1])$ membership: interval integrability of `t ↦ f t * w t` on `[-1, 1]`. -/
def MemWeightedL1 (w : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun t ↦ f t * w t) volume (-1) 1

/-- Definitional characterization of `Polynomial.MemWeightedL1`. -/
theorem memWeightedL1_iff (w : ℝ → ℝ) (f : ℝ → ℝ) :
    MemWeightedL1 w f ↔ IntervalIntegrable (fun t ↦ f t * w t) volume (-1) 1 := Iff.rfl

/-- Bridge between `MemWeightedL1` and `IntegrableOn` on `Ioc (-1) 1`. -/
theorem memWeightedL1_iff_integrableOn (w : ℝ → ℝ) (f : ℝ → ℝ) :
    MemWeightedL1 w f ↔ IntegrableOn (fun t ↦ f t * w t) (Ioc (-1 : ℝ) 1) volume := by
  rw [memWeightedL1_iff, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]

/-- Bridge between `MemWeightedL1` and `IntegrableOn` on `Ioo (-1) 1`. -/
theorem memWeightedL1_iff_integrableOn_Ioo (w : ℝ → ℝ) (f : ℝ → ℝ) :
    MemWeightedL1 w f ↔ IntegrableOn (fun t ↦ f t * w t) (Ioo (-1 : ℝ) 1) volume := by
  rw [memWeightedL1_iff_integrableOn, IntegrableOn, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Extraction of `AEStronglyMeasurable` from `MemWeightedL1`. -/
theorem MemWeightedL1.aestronglyMeasurable {w : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    AEStronglyMeasurable (fun t ↦ f t * w t) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
  (memWeightedL1_iff_integrableOn w f).mp hf |>.aestronglyMeasurable

/-- Extraction of `IntervalIntegrable (fun t ↦ |f t * w t|)` from `MemWeightedL1`. -/
theorem MemWeightedL1.intervalIntegrable_abs {w : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    IntervalIntegrable (fun t ↦ |f t * w t|) volume (-1) 1 :=
  IntervalIntegrable.abs hf

/-- Equivalence between `MemWeightedL1 w f` and `MemWeightedLp w 1 f`. -/
theorem memWeightedL1_iff_memWeightedLp_one (w : ℝ → ℝ) (f : ℝ → ℝ) :
    MemWeightedL1 w f ↔ MemWeightedLp w 1 f := by
  constructor
  · intro hf
    exact ⟨le_rfl, hf.aestronglyMeasurable, by simpa using hf.intervalIntegrable_abs⟩
  · rintro ⟨_, hm, hint⟩
    rw [memWeightedL1_iff_integrableOn]
    have hint' : Integrable (fun t ↦ ‖f t * w t‖) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (by simpa using hint)
    exact (integrable_norm_iff hm).mp hint'

/-- `MemWeightedL1` implies `MemWeightedLp w 1`. -/
theorem MemWeightedL1.memWeightedLp_one {w : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    MemWeightedLp w 1 f :=
  (memWeightedL1_iff_memWeightedLp_one w f).mp hf

/-- Bridge between `MemWeightedLp` and Mathlib's `MeasureTheory.MemLp` on `Ioc (-1) 1`. -/
theorem memWeightedLp_iff_memLp {w : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ} :
    MemWeightedLp w p f ↔
      1 ≤ p ∧ MemLp (fun t ↦ f t * w t) (ENNReal.ofReal p) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  refine and_congr_right fun hp ↦ ?_
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hl_eq : ∀ g : ℝ → ℝ, ∫⁻ t in Ioc (-1 : ℝ) 1, ‖|g t| ^ p‖ₑ =
      ∫⁻ t in Ioc (-1 : ℝ) 1, ‖g t‖ₑ ^ p := fun g ↦
    setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith), ← Real.eNorm_eq_ofReal_abs]
  constructor
  · rintro ⟨hm, hint⟩
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
      hp_real]
    have hf0 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num)).mp hint).hasFiniteIntegral
    rw [hasFiniteIntegral_def] at hf0
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((hl_eq fun t ↦ f t * w t).symm ▸ hf0).ne
  · intro hmem
    refine ⟨hmem.aestronglyMeasurable, ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmem.aestronglyMeasurable, hp_real,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr (by linarith))] at hlt
    refine ⟨(hmem.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable.congr
      (Eventually.of_forall fun _ ↦ rfl), ?_⟩
    rw [hasFiniteIntegral_def, hl_eq (fun t ↦ f t * w t)]; exact hlt

/-- For `MemWeightedLp w p f`, `weightedLpNorm w p f` equals `MeasureTheory.lpNorm` on
`volume.restrict (Ioc (-1) 1)`. -/
theorem MemWeightedLp.weightedLpNorm_eq_lpNorm {w : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedLp w p f) :
    weightedLpNorm w p f =
      lpNorm (fun t ↦ f t * w t) (ENNReal.ofReal p) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hf.1])
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.2.1,
    ENNReal.toReal_ofReal (by linarith [hf.1]), weightedLpNorm_def,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp_rw [Real.norm_eq_abs, one_div]

/-- `0 ∈ MemWeightedLp w p` for `1 ≤ p`. -/
theorem MemWeightedLp.zero {p : ℝ} (hp : 1 ≤ p) (w : ℝ → ℝ) : MemWeightedLp w p 0 :=
  memWeightedLp_iff_memLp.mpr ⟨hp, by simp⟩

/-- `0 ∈ MemWeightedL1 w`. -/
theorem MemWeightedL1.zero (w : ℝ → ℝ) : MemWeightedL1 w 0 := by simp [MemWeightedL1]

/-- Closure of `MemWeightedLp` under negation. -/
theorem MemWeightedLp.neg {w : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ} (hf : MemWeightedLp w p f) :
    MemWeightedLp w p (-f) := by
  rw [memWeightedLp_iff_memLp] at hf ⊢
  exact ⟨hf.1, by convert hf.2.neg using 1; ext t; simp [neg_mul]⟩

/-- Closure of `MemWeightedL1` under negation. -/
theorem MemWeightedL1.neg {w : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    MemWeightedL1 w (-f) := by
  rw [memWeightedL1_iff]
  convert IntervalIntegrable.neg hf using 1
  ext t; simp [neg_mul]

/-- Closure of `MemWeightedLp` under addition. -/
theorem MemWeightedLp.add {w : ℝ → ℝ} {p : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedLp w p f) (hg : MemWeightedLp w p g) :
    MemWeightedLp w p (f + g) := by
  rw [memWeightedLp_iff_memLp] at hf hg ⊢
  exact ⟨hf.1, by convert hf.2.add hg.2 using 1; ext t; simp [add_mul]⟩

/-- Closure of `MemWeightedL1` under addition. -/
theorem MemWeightedL1.add {w : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedL1 w f) (hg : MemWeightedL1 w g) : MemWeightedL1 w (f + g) := by
  rw [memWeightedL1_iff]
  convert IntervalIntegrable.add hf hg using 1
  ext t; simp [add_mul]

/-- Closure of `MemWeightedLp` under subtraction. -/
theorem MemWeightedLp.sub {w : ℝ → ℝ} {p : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedLp w p f) (hg : MemWeightedLp w p g) :
    MemWeightedLp w p (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemWeightedL1` under subtraction. -/
theorem MemWeightedL1.sub {w : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedL1 w f) (hg : MemWeightedL1 w g) : MemWeightedL1 w (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemWeightedLp` under scalar multiplication. -/
theorem MemWeightedLp.smul {w : ℝ → ℝ} {p : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemWeightedLp w p f) : MemWeightedLp w p (c • f) := by
  rw [memWeightedLp_iff_memLp] at hf ⊢
  exact ⟨hf.1, by convert hf.2.const_smul c using 1; ext t; simp [smul_eq_mul, mul_assoc]⟩

/-- Closure of `MemWeightedL1` under scalar multiplication. -/
theorem MemWeightedL1.smul (c : ℝ) {w : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    MemWeightedL1 w (c • f) := by
  rw [memWeightedL1_iff]
  convert IntervalIntegrable.const_mul hf c using 1
  ext t; simp [smul_eq_mul, mul_assoc]

/-- Almost-everywhere congruence on `Ioc (-1) 1` for `MemWeightedLp`. -/
theorem MemWeightedLp.congr_ae {w : ℝ → ℝ} {p : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedLp w p f) (h : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = g t) :
    MemWeightedLp w p g := by
  rw [memWeightedLp_iff_memLp] at hf ⊢
  refine ⟨hf.1, hf.2.ae_eq ?_⟩
  filter_upwards [h] with t ht; rw [ht]

/-- Almost-everywhere congruence on `Ioc (-1) 1` for `MemWeightedL1`. -/
theorem MemWeightedL1.congr_ae {w : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedL1 w f) (h : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = g t) :
    MemWeightedL1 w g :=
  (memWeightedL1_iff_memWeightedLp_one w g).mpr (hf.memWeightedLp_one.congr_ae h)

/-- Congruence in the weight on `Ioc (-1) 1` for `MemWeightedL1`. -/
theorem MemWeightedL1.congr_weight_ae {w₁ w₂ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedL1 w₁ f) (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    MemWeightedL1 w₂ f := by
  rw [memWeightedL1_iff_integrableOn] at hf ⊢
  exact hf.congr_fun_ae (by filter_upwards [hw] with t ht; rw [ht])

/-- **Minkowski triangle inequality** for `Polynomial.weightedLpNorm` on `MemWeightedLp`. -/
theorem weightedLpNorm_add_le {w : ℝ → ℝ} {p : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedLp w p f) (hg : MemWeightedLp w p g) :
    weightedLpNorm w p (f + g) ≤ weightedLpNorm w p f + weightedLpNorm w p g := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hf.1
  have hfg := hf.add hg
  rw [hf.weightedLpNorm_eq_lpNorm, hg.weightedLpNorm_eq_lpNorm, hfg.weightedLpNorm_eq_lpNorm]
  have hsum : (fun t ↦ (f + g) t * w t) = (fun t ↦ f t * w t) + fun t ↦ g t * w t := by
    ext t; simp [add_mul]
  rw [hsum]
  exact lpNorm_add_le (memWeightedLp_iff_memLp.mp hf).2 hp1

/-- Subadditivity of `Polynomial.weightedLpNorm` under subtraction. -/
theorem weightedLpNorm_sub_le {w : ℝ → ℝ} {p : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedLp w p f) (hg : MemWeightedLp w p g) :
    weightedLpNorm w p (f - g) ≤ weightedLpNorm w p f + weightedLpNorm w p g := by
  simpa [sub_eq_add_neg, weightedLpNorm_neg] using weightedLpNorm_add_le hf hg.neg

/-- Triangle inequality for `Polynomial.weightedL1Norm`. -/
theorem weightedL1Norm_add_le {w : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedL1 w f) (hg : MemWeightedL1 w g) :
    weightedL1Norm w (f + g) ≤ weightedL1Norm w f + weightedL1Norm w g := by
  simpa using weightedLpNorm_add_le hf.memWeightedLp_one hg.memWeightedLp_one

/-- Triangle inequality for `Polynomial.weightedL1Norm` under subtraction. -/
theorem weightedL1Norm_sub_le {w : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedL1 w f) (hg : MemWeightedL1 w g) :
    weightedL1Norm w (f - g) ≤ weightedL1Norm w f + weightedL1Norm w g := by
  simpa using weightedLpNorm_sub_le hf.memWeightedLp_one hg.memWeightedLp_one

/-- Every continuous function on `[-1, 1]` lies in `MemWeightedL1 (jacobiWeight α β)`
when `-1 < α` and `-1 < β`. -/
theorem memWeightedL1_jacobiWeight_of_continuousOn {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemWeightedL1 (jacobiWeight α β) f :=
  (intervalIntegrable_jacobiWeight_mul hα hβ hf).congr fun t _ ↦ by
    rw [jacobiWeight_def, mul_comm (f t)]

/-- Every polynomial belongs to `MemWeightedL1 (jacobiWeight α β)` for `-1 < α` and `-1 < β`. -/
theorem weightedL1Norm_poly_mem {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (P : ℝ[X]) :
    MemWeightedL1 (jacobiWeight α β) (fun t ↦ P.eval t) :=
  memWeightedL1_jacobiWeight_of_continuousOn hα hβ P.continuous.continuousOn

/-- Every polynomial belongs to `MemWeightedLp (jacobiWeight α β) p` when `1 ≤ p`,
`-1 < p * α`, and `-1 < p * β`. -/
theorem memWeightedLp_poly_jacobiWeight {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) (P : ℝ[X]) :
    MemWeightedLp (jacobiWeight α β) p (fun t ↦ P.eval t) := by
  have hm : AEStronglyMeasurable (fun t ↦ P.eval t * jacobiWeight α β t)
      (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (P.continuous.continuousOn.mul (continuousOn_jacobiWeight α β)).aestronglyMeasurable
      measurableSet_Ioo
  refine ⟨hp, hm, (intervalIntegrable_jacobiWeight_mul hα hβ (f := fun t ↦ |P.eval t| ^ p)
    (P.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn).congr_ae ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
  refine Eventually.of_forall fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  have hw := jacobiWeight_nonneg α β (Ioc_subset_Icc_self ht)
  rw [abs_mul, abs_of_nonneg hw, Real.mul_rpow (abs_nonneg _) hw, jacobiWeight_def,
    Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _), ← Real.rpow_mul h1,
    ← Real.rpow_mul h2, mul_comm α p, mul_comm β p]
  dsimp only; ring

/-- Multiplying the weight by `jacobiPhi ^ k` preserves `MemWeightedLp`. -/
theorem MemWeightedLp.mul_jacobiPhi_pow {w : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedLp w p f) (k : ℕ) :
    MemWeightedLp (fun t ↦ jacobiPhi t ^ k * w t) p f := by
  have heq : (fun t ↦ f t * (jacobiPhi t ^ k * w t)) = fun t ↦ jacobiPhi t ^ k * (f t * w t) := by
    ext t; ring
  have hm1 : AEStronglyMeasurable (fun t ↦ jacobiPhi t ^ k * (f t * w t))
      (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (continuous_jacobiPhi.pow k).aestronglyMeasurable.mul hf.2.1
  refine ⟨hf.1, heq ▸ hm1, hf.2.2.mono_fun ?_ ?_⟩
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show (fun t ↦ |f t * (jacobiPhi t ^ k * w t)| ^ p) =
        fun t ↦ |jacobiPhi t ^ k * (f t * w t)| ^ p from by ext t; rw [mul_left_comm]]
    exact (hm1.norm.aemeasurable.pow_const p).aestronglyMeasurable
  · change ∀ᵐ t ∂(volume.restrict (uIoc (-1 : ℝ) 1)),
      ‖|f t * (jacobiPhi t ^ k * w t)| ^ p‖ ≤ ‖|f t * w t| ^ p‖
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hphi : |jacobiPhi t ^ k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (jacobiPhi_nonneg t) k)]
      exact pow_le_one₀ (jacobiPhi_nonneg t)
        (by rw [jacobiPhi_def]; exact Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2]))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith [hf.1])
    rw [show f t * (jacobiPhi t ^ k * w t) = jacobiPhi t ^ k * (f t * w t) by ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hphi

/-- Multiplying the weight by `jacobiPhi ^ k` preserves `MemWeightedL1`. -/
theorem MemWeightedL1.mul_jacobiPhi_pow {w : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemWeightedL1 w f)
    (k : ℕ) : MemWeightedL1 (fun t ↦ jacobiPhi t ^ k * w t) f :=
  (memWeightedL1_iff_memWeightedLp_one _ _).mpr (hf.memWeightedLp_one.mul_jacobiPhi_pow k)

/-! ### Local absolute continuity on `(-1, 1)` and weighted Sobolev spaces $W_r^p(w)$ -/

/-- A function `g : ℝ → ℝ` is locally absolutely continuous on `(-1, 1)` if it is absolutely
continuous on every closed subinterval `[a, b] ⊂ (-1, 1)`. -/
def ACOnOpenUnitInterval (g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, -1 < a → a ≤ b → b < 1 → AbsolutelyContinuousOnInterval g a b

/-- Definitional characterization of `Polynomial.ACOnOpenUnitInterval`. -/
theorem acOnOpenUnitInterval_iff (g : ℝ → ℝ) :
    ACOnOpenUnitInterval g ↔
      ∀ a b : ℝ, -1 < a → a ≤ b → b < 1 → AbsolutelyContinuousOnInterval g a b :=
  Iff.rfl

/-- Every `g` in `ACOnOpenUnitInterval` is continuous on `(-1, 1)`. -/
theorem ACOnOpenUnitInterval.continuousOn {g : ℝ → ℝ} (hg : ACOnOpenUnitInterval g) :
    ContinuousOn g (Ioo (-1 : ℝ) 1) := by
  intro x hx
  set a : ℝ := (-1 + x) / 2
  set b : ℝ := (x + 1) / 2
  have hax : a < x := by dsimp [a]; linarith [hx.1]
  have hxb : x < b := by dsimp [b]; linarith [hx.2]
  have hcont := (hg a b (by dsimp [a]; linarith [hx.1]) (hax.le.trans hxb.le)
    (by dsimp [b]; linarith [hx.2])).continuousOn
  rw [uIcc_of_le (hax.le.trans hxb.le)] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds hax hxb)).continuousWithinAt

/-- Constant zero belongs to `ACOnOpenUnitInterval`. -/
theorem ACOnOpenUnitInterval.zero : ACOnOpenUnitInterval (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun _ _ _ _ _ ↦ (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Constant functions belong to `ACOnOpenUnitInterval`. -/
theorem ACOnOpenUnitInterval.const (c : ℝ) : ACOnOpenUnitInterval (fun _ : ℝ ↦ c) :=
  fun _ _ _ _ _ ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Closure of `ACOnOpenUnitInterval` under addition. -/
theorem ACOnOpenUnitInterval.add {f g : ℝ → ℝ}
    (hf : ACOnOpenUnitInterval f) (hg : ACOnOpenUnitInterval g) :
    ACOnOpenUnitInterval (f + g) := fun a b ha hab hb ↦ (hf a b ha hab hb).add (hg a b ha hab hb)

/-- Closure of `ACOnOpenUnitInterval` under negation. -/
theorem ACOnOpenUnitInterval.neg {f : ℝ → ℝ} (hf : ACOnOpenUnitInterval f) :
    ACOnOpenUnitInterval (-f) := fun a b ha hab hb ↦ (hf a b ha hab hb).neg

/-- Closure of `ACOnOpenUnitInterval` under subtraction. -/
theorem ACOnOpenUnitInterval.sub {f g : ℝ → ℝ}
    (hf : ACOnOpenUnitInterval f) (hg : ACOnOpenUnitInterval g) :
    ACOnOpenUnitInterval (f - g) := fun a b ha hab hb ↦ (hf a b ha hab hb).sub (hg a b ha hab hb)

/-- Closure of `ACOnOpenUnitInterval` under scalar multiplication. -/
theorem ACOnOpenUnitInterval.smul (c : ℝ) {f : ℝ → ℝ} (hf : ACOnOpenUnitInterval f) :
    ACOnOpenUnitInterval (c • f) := fun a b ha hab hb ↦ (hf a b ha hab hb).const_smul c

/-- Congruence on `(-1, 1)` for `ACOnOpenUnitInterval`. -/
theorem ACOnOpenUnitInterval.congr_on {f g : ℝ → ℝ} (hf : ACOnOpenUnitInterval f)
    (hfg : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = g t) : ACOnOpenUnitInterval g := by
  intro a b ha hab hb
  refine (hf a b ha hab hb).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; exact hfg t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Almost-everywhere differentiability on `(-1, 1)` for `ACOnOpenUnitInterval`. -/
theorem ACOnOpenUnitInterval.ae_differentiableAt {g : ℝ → ℝ} (hg : ACOnOpenUnitInterval g) :
    ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), DifferentiableAt ℝ g t := by
  let a : ℕ → ℝ := fun n ↦ -1 + 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hcover : Ioo (-1 : ℝ) 1 ⊆ ⋃ n : ℕ, Ioo (a n) (b n) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (by linarith [ht.1] : 0 < t + 1)
      (by linarith [ht.2] : 0 < 1 - t))
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mem_iUnion.mpr ⟨n, by dsimp [a]; linarith [lt_min_iff.mp hn |>.1],
      by dsimp [b]; linarith [lt_min_iff.mp hn |>.2]⟩
  have hdiff_n : ∀ n : ℕ,
      ∀ᵐ t ∂(volume.restrict (Ioo (a n) (b n))), DifferentiableAt ℝ g t := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hab : a n ≤ b n := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [a, b]; linarith
    have hae := (hg (a n) (b n) (by dsimp [a]; linarith) hab
      (by dsimp [b]; linarith)).ae_differentiableAt
    rw [uIcc_of_le hab] at hae; rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht hmem; exact ht (Ioo_subset_Icc_self hmem)
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hnull : volume (⋃ n : ℕ, {t ∈ Ioo (a n) (b n) | ¬ DifferentiableAt ℝ g t}) = 0 :=
    measure_iUnion_null fun n ↦ by
      have h := hdiff_n n; rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h
      simpa [and_assoc] using h
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  have ht1 : t ∈ Ioo (-1 : ℝ) 1 := by_contra fun hnot ↦ ht (fun h ↦ absurd h hnot)
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover ht1)
  exact mem_iUnion.mpr ⟨n, hn, fun hd ↦ ht (fun _ ↦ hd)⟩

/-- Interval integrability of `deriv g` on `[a, b] ⊂ (-1, 1)` for `ACOnOpenUnitInterval g`. -/
theorem ACOnOpenUnitInterval.intervalIntegrable_deriv {g : ℝ → ℝ} (hg : ACOnOpenUnitInterval g)
    {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (deriv g) volume a b :=
  (hg a b ha hab hb).intervalIntegrable_deriv

/-- Fundamental theorem of calculus on `[a, b] ⊂ (-1, 1)` for `ACOnOpenUnitInterval g`. -/
theorem ACOnOpenUnitInterval.integral_deriv_eq_sub {g : ℝ → ℝ} (hg : ACOnOpenUnitInterval g)
    {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ t in a..b, deriv g t = g b - g a :=
  (hg a b ha hab hb).integral_deriv_eq_sub

/-- Every function `g` continuous on `(-1, 1)` with derivative `g'` everywhere on `(-1, 1)`
that is locally integrable on `(-1, 1)` belongs to `ACOnOpenUnitInterval`. -/
theorem ContinuousOn.acOnOpenUnitInterval_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo (-1 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' t) t)
    (hi : ∀ a b : ℝ, -1 < a → a ≤ b → b < 1 → IntervalIntegrable g' volume a b) :
    ACOnOpenUnitInterval g := by
  intro a b ha hab hb
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (s := (∅ : Set ℝ)) (f := g) (f' := g')
    (hg.mono fun t ht ↦ by
      rw [uIcc_of_le hab] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    countable_empty ?_ (hi a b ha hab hb)
  intro t ht; rw [min_eq_left hab, max_eq_right hab] at ht
  exact hd t ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩

/-- Every `C^1` function on `(-1, 1)` belongs to `ACOnOpenUnitInterval`. -/
theorem ContDiffOn.acOnOpenUnitInterval {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioo (-1 : ℝ) 1)) :
    ACOnOpenUnitInterval g := by
  refine ContinuousOn.acOnOpenUnitInterval_of_hasDerivAt (g' := deriv g) hg.continuousOn
    (fun t ht ↦ ((hg.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt)
    fun a b ha hab hb ↦ ?_
  exact (((hg.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn).mono
    fun t ht ↦ by rw [uIcc_of_le hab] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ).intervalIntegrable

private lemma contDiffOn_iteratedDeriv_Ioo {f : ℝ → ℝ} :
    ∀ k r : ℕ, k ≤ r → ContDiffOn ℝ r f (Ioo (-1 : ℝ) 1) →
      ContDiffOn ℝ (r - k : ℕ) (iteratedDeriv k f) (Ioo (-1 : ℝ) 1)
  | 0, r, _, hf => by simpa using hf
  | k + 1, r, hkr, hf => by
    have h1 : ContDiffOn ℝ (r - 1 : ℕ) (deriv f) (Ioo (-1 : ℝ) 1) :=
      hf.deriv_of_isOpen isOpen_Ioo (by norm_cast; omega)
    have hrec := contDiffOn_iteratedDeriv_Ioo (f := deriv f) k (r - 1) (by omega) h1
    rw [← iteratedDeriv_succ'] at hrec
    rwa [show r - (k + 1) = (r - 1) - k by omega]

/-- Weighted Sobolev space $W_r^p(w)$ on $(-1, 1)$: $r \ge 1$, $f \in L_w^p$,
$f$ is $C^{r-1}$ on $(-1, 1)$ with $f^{(r-1)} \in AC(-1, 1)$, and
$f^{(r)} \in L_{\varphi^r w}^p$. -/
def MemWeightedSobolev (w : ℝ → ℝ) (p : ℝ) (r : ℕ) (f : ℝ → ℝ) : Prop :=
  1 ≤ r ∧ MemWeightedLp w p f ∧ ContDiffOn ℝ (r - 1) f (Ioo (-1 : ℝ) 1) ∧
    ACOnOpenUnitInterval (iteratedDeriv (r - 1) f) ∧
    MemWeightedLp (fun t ↦ jacobiPhi t ^ r * w t) p (iteratedDeriv r f)

/-- Characterization of `Polynomial.MemWeightedSobolev`. -/
theorem memWeightedSobolev_iff (w : ℝ → ℝ) (p : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    MemWeightedSobolev w p r f ↔
      1 ≤ r ∧ MemWeightedLp w p f ∧ ContDiffOn ℝ (r - 1) f (Ioo (-1 : ℝ) 1) ∧
        ACOnOpenUnitInterval (iteratedDeriv (r - 1) f) ∧
        MemWeightedLp (fun t ↦ jacobiPhi t ^ r * w t) p (iteratedDeriv r f) :=
  Iff.rfl

/-- Simplified characterization at order `r = 1`: `W_1^p(w)` requires only `f ∈ L_w^p`,
`f ∈ AC(-1, 1)`, and `f' ∈ L_{\varphi w}^p`. -/
theorem memWeightedSobolev_one_iff (w : ℝ → ℝ) (p : ℝ) (f : ℝ → ℝ) :
    MemWeightedSobolev w p 1 f ↔
      MemWeightedLp w p f ∧ ACOnOpenUnitInterval f ∧
        MemWeightedLp (fun t ↦ jacobiPhi t * w t) p (deriv f) := by
  constructor
  · rintro ⟨_, hLp, _, hAC, hD⟩; exact ⟨hLp, by simpa using hAC, by simpa using hD⟩
  · rintro ⟨hLp, hAC, hD⟩
    exact ⟨le_rfl, hLp, by simpa using hAC.continuousOn, by simpa using hAC, by simpa using hD⟩

/-- Sobolev order condition `1 ≤ r` extracted from `MemWeightedSobolev`. -/
theorem MemWeightedSobolev.one_le {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) : 1 ≤ r := hf.1

/-- Weighted $L^p$ membership of `f` extracted from `MemWeightedSobolev`. -/
theorem MemWeightedSobolev.memWeightedLp {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) : MemWeightedLp w p f := hf.2.1

/-- Weighted $L^1$ membership of `f` extracted from `MemWeightedSobolev w 1 r f`. -/
theorem MemWeightedSobolev.memWeightedL1 {w : ℝ → ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w 1 r f) : MemWeightedL1 w f :=
  (memWeightedL1_iff_memWeightedLp_one w f).mpr hf.2.1

/-- Interior `C^{r-1}` regularity on `(-1, 1)` extracted from `MemWeightedSobolev`. -/
theorem MemWeightedSobolev.contDiffOn {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) : ContDiffOn ℝ (r - 1) f (Ioo (-1 : ℝ) 1) := hf.2.2.1

/-- Local absolute continuity of `f^{(r-1)}` on `(-1, 1)` extracted from `MemWeightedSobolev`. -/
theorem MemWeightedSobolev.acOnOpenUnitInterval {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) : ACOnOpenUnitInterval (iteratedDeriv (r - 1) f) :=
  hf.2.2.2.1

/-- Weighted $L^p_{\varphi^r w}$ membership of `f^{(r)}` extracted from `MemWeightedSobolev`. -/
theorem MemWeightedSobolev.memWeightedLp_iteratedDeriv {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) :
    MemWeightedLp (fun t ↦ jacobiPhi t ^ r * w t) p (iteratedDeriv r f) :=
  hf.2.2.2.2

/-- Weighted Sobolev norm `‖f‖_{W_r^p(w)} = ‖f‖_{L_w^p} + ‖f^{(r)}‖_{L_{\varphi^r w}^p}`. -/
def weightedSobolevNorm (w : ℝ → ℝ) (p : ℝ) (r : ℕ) (f : ℝ → ℝ) : ℝ :=
  weightedLpNorm w p f + weightedLpNorm (fun t ↦ jacobiPhi t ^ r * w t) p (iteratedDeriv r f)

/-- Definitional unfolding of `Polynomial.weightedSobolevNorm`. -/
theorem weightedSobolevNorm_def (w : ℝ → ℝ) (p : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    weightedSobolevNorm w p r f =
      weightedLpNorm w p f +
        weightedLpNorm (fun t ↦ jacobiPhi t ^ r * w t) p (iteratedDeriv r f) :=
  rfl

/-- Nonnegativity of `Polynomial.weightedSobolevNorm`. -/
theorem weightedSobolevNorm_nonneg (w : ℝ → ℝ) (p : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    0 ≤ weightedSobolevNorm w p r f :=
  add_nonneg (weightedLpNorm_nonneg w p f) (weightedLpNorm_nonneg _ p _)

private lemma ae_eq_iteratedDeriv_add {r : ℕ} (hr : 1 ≤ r) {f g : ℝ → ℝ}
    (hfC : ContDiffOn ℝ (r - 1) f (Ioo (-1 : ℝ) 1))
    (hgC : ContDiffOn ℝ (r - 1) g (Ioo (-1 : ℝ) 1))
    (hfAC : ACOnOpenUnitInterval (iteratedDeriv (r - 1) f))
    (hgAC : ACOnOpenUnitInterval (iteratedDeriv (r - 1) g)) :
    iteratedDeriv r (f + g) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
      iteratedDeriv r f + iteratedDeriv r g := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hmem := ae_restrict_mem (μ := volume) (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo
  filter_upwards [hfAC.ae_differentiableAt, hgAC.ae_differentiableAt, hmem] with t htf htg ht
  have heq_nhds : iteratedDeriv (r - 1) (f + g) =ᶠ[𝓝 t]
      iteratedDeriv (r - 1) f + iteratedDeriv (r - 1) g := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦ ?_
    exact iteratedDeriv_fun_add
      (hfC.contDiffAt (isOpen_Ioo.mem_nhds hx))
      (hgC.contDiffAt (isOpen_Ioo.mem_nhds hx))
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  rw [hr_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, Pi.add_apply,
    heq_nhds.deriv_eq]
  exact deriv_add htf htg

/-- Zero function belongs to `MemWeightedSobolev w p r` for `1 ≤ r` and `1 ≤ p`. -/
theorem MemWeightedSobolev.zero {p : ℝ} (hp : 1 ≤ p) {r : ℕ} (hr : 1 ≤ r) (w : ℝ → ℝ) :
    MemWeightedSobolev w p r 0 := by
  refine ⟨hr, MemWeightedLp.zero hp w, contDiffOn_const, ?_, ?_⟩
  · convert ACOnOpenUnitInterval.zero using 1; ext t; simp
  · convert MemWeightedLp.zero hp (fun t ↦ jacobiPhi t ^ r * w t) using 1
    ext t; simp

/-- Closure of `MemWeightedSobolev` under negation. -/
theorem MemWeightedSobolev.neg {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) : MemWeightedSobolev w p r (-f) := by
  refine ⟨hf.1, hf.2.1.neg, hf.2.2.1.neg, ?_, ?_⟩
  · exact hf.2.2.2.1.neg.congr_on fun _ _ ↦ by simp [iteratedDeriv_neg]
  · convert hf.2.2.2.2.neg using 1; ext t; simp [iteratedDeriv_neg]

/-- Closure of `MemWeightedSobolev` under scalar multiplication. -/
theorem MemWeightedSobolev.smul {w : ℝ → ℝ} {p : ℝ} {r : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) : MemWeightedSobolev w p r (c • f) := by
  refine ⟨hf.1, hf.2.1.smul c, hf.2.2.1.const_smul c, ?_, ?_⟩
  · exact (hf.2.2.2.1.smul c).congr_on fun _ _ ↦ by rw [iteratedDeriv_const_smul_field]; rfl
  · convert hf.2.2.2.2.smul c using 1; ext t; rw [iteratedDeriv_const_smul_field]; rfl

/-- Closure of `MemWeightedSobolev` under addition. -/
theorem MemWeightedSobolev.add {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f g : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) (hg : MemWeightedSobolev w p r g) :
    MemWeightedSobolev w p r (f + g) := by
  refine ⟨hf.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, ?_, ?_⟩
  · refine (hf.2.2.2.1.add hg.2.2.2.1).congr_on fun t ht ↦ ?_
    exact (iteratedDeriv_fun_add
      (hf.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hg.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds ht))).symm
  · exact (hf.2.2.2.2.add hg.2.2.2.2).congr_ae
      (ae_eq_iteratedDeriv_add hf.1 hf.2.2.1 hg.2.2.1 hf.2.2.2.1 hg.2.2.2.1).symm

/-- Closure of `MemWeightedSobolev` under subtraction. -/
theorem MemWeightedSobolev.sub {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f g : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) (hg : MemWeightedSobolev w p r g) :
    MemWeightedSobolev w p r (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Subadditivity of `Polynomial.weightedSobolevNorm` on `MemWeightedSobolev`. -/
theorem weightedSobolevNorm_add_le {w : ℝ → ℝ} {p : ℝ} {r : ℕ} {f g : ℝ → ℝ}
    (hf : MemWeightedSobolev w p r f) (hg : MemWeightedSobolev w p r g) :
    weightedSobolevNorm w p r (f + g) ≤
      weightedSobolevNorm w p r f + weightedSobolevNorm w p r g := by
  rw [weightedSobolevNorm_def, weightedSobolevNorm_def, weightedSobolevNorm_def]
  have h1 := weightedLpNorm_add_le hf.memWeightedLp hg.memWeightedLp
  have h2 := weightedLpNorm_add_le hf.memWeightedLp_iteratedDeriv hg.memWeightedLp_iteratedDeriv
  have heq : weightedLpNorm (fun t ↦ jacobiPhi t ^ r * w t) p (iteratedDeriv r (f + g)) =
      weightedLpNorm (fun t ↦ jacobiPhi t ^ r * w t) p
        (iteratedDeriv r f + iteratedDeriv r g) :=
    weightedLpNorm_congr_ae
      (ae_eq_iteratedDeriv_add hf.1 hf.2.2.1 hg.2.2.1 hf.2.2.2.1 hg.2.2.2.1)
  linarith

/-- Homogeneity of `Polynomial.weightedSobolevNorm` for `0 < p`. -/
theorem weightedSobolevNorm_smul {w : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (r : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    weightedSobolevNorm w p r (c • f) = |c| * weightedSobolevNorm w p r f := by
  rw [weightedSobolevNorm_def, weightedSobolevNorm_def, weightedLpNorm_smul hp]
  have heq : iteratedDeriv r (c • f) = c • iteratedDeriv r f := by
    ext t; exact iteratedDeriv_const_smul_field c f
  rw [heq, weightedLpNorm_smul hp]
  ring

/-- Every `f` with `ContDiffOn ℝ r f (Set.Icc (-1) 1)` belongs to
`MemWeightedSobolev (jacobiWeight α β) 1 r f` for `-1 < α`, `-1 < β`, `1 ≤ r`. -/
theorem MemWeightedSobolev.contDiffOn_mem {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ r f (Icc (-1 : ℝ) 1)) :
    MemWeightedSobolev (jacobiWeight α β) 1 r f := by
  have hf_open : ContDiffOn ℝ r f (Ioo (-1 : ℝ) 1) := hf.mono Ioo_subset_Icc_self
  have hAC : ACOnOpenUnitInterval (iteratedDeriv (r - 1) f) :=
    ContDiffOn.acOnOpenUnitInterval
      ((contDiffOn_iteratedDeriv_Ioo (r - 1) r (Nat.sub_le r 1) hf_open).of_le
        (m := 1) (by norm_cast; omega))
  have hD_within : MemWeightedL1 (jacobiWeight (α + (r : ℝ) / 2) (β + (r : ℝ) / 2))
      (iteratedDerivWithin r f (Icc (-1 : ℝ) 1)) :=
    memWeightedL1_jacobiWeight_of_continuousOn (by linarith [Nat.cast_nonneg (α := ℝ) r])
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
      (hf.continuousOn_iteratedDerivWithin rfl.le (uniqueDiffOn_Icc (by norm_num)))
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)),
      iteratedDerivWithin r f (Icc (-1 : ℝ) 1) t = iteratedDeriv r f t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num)) (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2))
      (Ioo_subset_Icc_self ht)
  exact ⟨hr, (memWeightedL1_jacobiWeight_of_continuousOn hα hβ hf.continuousOn).memWeightedLp_one,
    hf_open.of_le (by exact_mod_cast Nat.sub_le r 1 : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ r), hAC,
    ((hD_within.congr_ae hae_eq).congr_weight_ae
      (ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β r).symm).memWeightedLp_one⟩

/-- Every `ContDiff ℝ r f` function belongs to `MemWeightedSobolev (jacobiWeight α β) 1 r f`
for `-1 < α`, `-1 < β`, `1 ≤ r`. -/
theorem MemWeightedSobolev.contDiff_mem {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ} (hf : ContDiff ℝ r f) :
    MemWeightedSobolev (jacobiWeight α β) 1 r f :=
  MemWeightedSobolev.contDiffOn_mem hα hβ hr hf.contDiffOn

private lemma polynomial_contDiff (P : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t ↦ P.eval t) := by
  have hfun : (fun t ↦ P.eval t) = fun t ↦ ∑ i ∈ P.support, P.coeff i * t ^ i := by
    ext t; simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

/-- Every polynomial belongs to `MemWeightedSobolev (jacobiWeight α β) 1 r`
for `-1 < α`, `-1 < β`, `1 ≤ r`. -/
theorem MemWeightedSobolev.poly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} (hr : 1 ≤ r) (P : ℝ[X]) :
    MemWeightedSobolev (jacobiWeight α β) 1 r (fun t ↦ P.eval t) :=
  MemWeightedSobolev.contDiff_mem hα hβ hr (polynomial_contDiff P r)

private lemma memWeightedL1_Ioo_zero_one_of_ac {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) (deriv g)) :
    IntegrableOn (fun t ↦ g t * jacobiWeight γ δ t) (Ioo (0 : ℝ) 1) volume := by
  have hmeas_gw : AEStronglyMeasurable (fun t ↦ g t * jacobiWeight γ δ t)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((hgAC.continuousOn.mono (Ioo_subset_Ioo_left (by norm_num))).mul
      ((continuousOn_jacobiWeight γ δ).mono
        (Ioo_subset_Ioo_left (by norm_num)))).aestronglyMeasurable measurableSet_Ioo)
  set Cpos : ℝ := max 1 ((2 : ℝ) ^ δ)
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set cpos : ℝ := min 1 ((2 : ℝ) ^ (δ + 1 / 2))
  have hcpos : 0 < cpos := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  set I0 : ℝ := ∫ x in (-1 : ℝ)..1, |g 0| * jacobiWeight γ δ x
  set I1 : ℝ := ∫ s in (-1 : ℝ)..1, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)|
  set M : ℝ := I0 + Cpos / (γ + 1) * cpos⁻¹ * I1
  have h_unif : ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..b, |g x * jacobiWeight γ δ x| ≤ M := fun b hb ↦ by
    have hint_dg : IntervalIntegrable (deriv g) volume 0 b :=
      hgAC.intervalIntegrable_deriv (by norm_num) hb.1.le hb.2
    have hint_pow : IntervalIntegrable (fun x : ℝ ↦ Cpos * (1 - x) ^ γ) volume 0 b :=
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (by dsimp; linarith [hx.2, hb.2]))).mono
        Subset.rfl).intervalIntegrable_of_Icc hb.1.le
    let K : ℝ → ℝ → ℝ := fun x s ↦ if s ≤ x then (Cpos * (1 - x) ^ γ) * |deriv g s| else 0
    have hK_int : IntegrableOn (Function.uncurry K) (Ioc 0 b ×ˢ Ioc 0 b) volume := by
      have hK_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (Cpos * (1 - p.1) ^ γ) * |deriv g p.2|)
          (Ioc 0 b ×ˢ Ioc 0 b) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp hint_pow).mul_prod
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp hint_dg.abs)
      rw [show Function.uncurry K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p ↦ (Cpos * (1 - p.1) ^ γ) * |deriv g p.2|) by
        ext ⟨x, s⟩; simp [K, Set.indicator]]
      exact hK_prod.indicator (measurableSet_le measurable_snd measurable_fst)
    have hswap : ∫ x in (0 : ℝ)..b, ∫ s in (0 : ℝ)..b, K x s =
        ∫ s in (0 : ℝ)..b, ∫ x in (0 : ℝ)..b, K x s :=
      intervalIntegral_intervalIntegral_swap (by simpa [uIoc_of_le hb.1.le] using hK_int)
    have hL_row : ∀ x ∈ Ioc (0 : ℝ) b,
        (Cpos * (1 - x) ^ γ) * ∫ s in (0 : ℝ)..x, |deriv g s| = ∫ s in (0 : ℝ)..b, K x s := by
      intro x hx
      have hsub : IntervalIntegrable (fun s ↦ K x s) volume 0 b := by
        rw [show (fun s ↦ K x s) = Set.indicator (Iic x)
            (fun s ↦ (Cpos * (1 - x) ^ γ) * |deriv g s|) by ext s; simp [K, Set.indicator],
          intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp
          (hint_dg.abs.const_mul _)).indicator measurableSet_Iic
      have hsub_uIcc := uIcc_of_le hb.1.le
      have h1 : ∫ s in (0 : ℝ)..b, K x s = (∫ s in (0 : ℝ)..x, K x s) + ∫ s in x..b, K x s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hsub.mono_set (by
            rw [uIcc_of_le hx.1.le, hsub_uIcc]; exact Icc_subset_Icc le_rfl hx.2))
          (hsub.mono_set (by
            rw [uIcc_of_le hx.2, hsub_uIcc]; exact Icc_subset_Icc hx.1.le le_rfl))).symm
      have h2 : ∫ s in (0 : ℝ)..x, K x s =
          (Cpos * (1 - x) ^ γ) * ∫ s in (0 : ℝ)..x, |deriv g s| := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hx.1.le] at hs; simp [K, hs.2])
      have h3 : ∫ s in x..b, K x s = 0 := by
        rw [intervalIntegral.integral_congr_ae (f := fun s ↦ K x s) (g := fun _ ↦ (0 : ℝ)) ?_,
          intervalIntegral.integral_zero]
        rw [uIoc_of_le hx.2]
        exact Eventually.of_forall fun s hs ↦ by simp [K, not_le.mpr hs.1]
      rw [h1, h2, h3, add_zero]
    have hR_col : ∀ s ∈ Ioc (0 : ℝ) b,
        ∫ x in (0 : ℝ)..b, K x s = |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) := by
      intro s hs
      have hsub : IntervalIntegrable (fun x ↦ K x s) volume 0 b := by
        rw [show (fun x ↦ K x s) = Set.indicator (Ici s)
            (fun x ↦ (Cpos * (1 - x) ^ γ) * |deriv g s|) by ext x; simp [K, Set.indicator],
          intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp
          (hint_pow.mul_const _)).indicator measurableSet_Ici
      have hsub_uIcc := uIcc_of_le hb.1.le
      have h1 : ∫ x in (0 : ℝ)..b, K x s = (∫ x in (0 : ℝ)..s, K x s) + ∫ x in s..b, K x s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hsub.mono_set (by
            rw [uIcc_of_le hs.1.le, hsub_uIcc]; exact Icc_subset_Icc le_rfl hs.2))
          (hsub.mono_set (by
            rw [uIcc_of_le hs.2, hsub_uIcc]; exact Icc_subset_Icc hs.1.le le_rfl))).symm
      have h2 : ∫ x in (0 : ℝ)..s, K x s = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) _,
          intervalIntegral.integral_zero]
        rw [uIoc_of_le hs.1.le]
        filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ (x ≠ s)} = 0)] with x hxs hx
        simp [K, not_le.mpr (lt_of_le_of_ne hx.2 hxs)]
      have h3 : ∫ x in s..b, K x s = |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
          rw [uIoc_of_le hs.2] at hx; simp [K, hx.1.le, mul_comm])
      rw [h1, h2, zero_add, h3]
    have hR_eq : ∫ s in (0 : ℝ)..b, ∫ x in (0 : ℝ)..b, K x s =
        ∫ s in (0 : ℝ)..b, |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le hb.1.le] at hs; exact hR_col s hs)
    have hpt : ∀ x ∈ Ioc (0 : ℝ) b, |g x * jacobiWeight γ δ x| ≤
        |g 0| * jacobiWeight γ δ x + (Cpos * (1 - x) ^ γ) * ∫ s in (0 : ℝ)..x, |deriv g s| := by
      intro x hx
      have hxb : x < 1 := hx.2.trans_lt hb.2
      have hgx : |g x| ≤ |g 0| + ∫ s in (0 : ℝ)..x, |deriv g s| := by
        have h1 : |g x| ≤ |g 0| + |g x - g 0| := by
          simpa [sub_add_cancel] using abs_add_le (g 0) (g x - g 0)
        linarith [(hgAC.integral_deriv_eq_sub (by norm_num) hx.1.le hxb) ▸
          intervalIntegral.abs_integral_le_integral_abs hx.1.le]
      have hw_nn := jacobiWeight_nonneg γ δ (Ioo_subset_Icc_self ⟨by linarith [hx.1], hxb⟩)
      have h1x_le : (1 + x) ^ δ ≤ Cpos := by
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hxb]) hδ0).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) hδ0.le).trans
            (le_max_left _ _)
      have hw_le : jacobiWeight γ δ x ≤ Cpos * (1 - x) ^ γ := by
        rw [jacobiWeight_def, mul_comm]
        exact mul_le_mul_of_nonneg_right h1x_le (Real.rpow_nonneg (sub_nonneg.mpr hxb.le) _)
      rw [abs_mul, abs_of_nonneg hw_nn]
      calc |g x| * jacobiWeight γ δ x
          ≤ (|g 0| + ∫ s in (0 : ℝ)..x, |deriv g s|) * jacobiWeight γ δ x :=
            mul_le_mul_of_nonneg_right hgx hw_nn
        _ = |g 0| * jacobiWeight γ δ x + jacobiWeight γ δ x * ∫ s in (0 : ℝ)..x, |deriv g s| := by
            ring
        _ ≤ |g 0| * jacobiWeight γ δ x +
              (Cpos * (1 - x) ^ γ) * ∫ s in (0 : ℝ)..x, |deriv g s| := by
            gcongr; exact intervalIntegral.integral_nonneg hx.1.le fun _ _ ↦ abs_nonneg _
    have hint_g : IntervalIntegrable (fun x ↦ |g x * jacobiWeight γ δ x|) volume 0 b := by
      have hsub01 : Icc (0 : ℝ) b ⊆ Ioo (-1 : ℝ) 1 :=
        fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hb.2⟩
      exact (((hgAC.continuousOn.mono hsub01).mul
        ((continuousOn_jacobiWeight γ δ).mono hsub01)).abs).intervalIntegrable_of_Icc hb.1.le
    have hint_I0_full : IntervalIntegrable (fun x ↦ |g 0| * jacobiWeight γ δ x) volume (-1) 1 :=
      (intervalIntegrable_jacobiWeight_mul hγ hδ (f := fun _ ↦ |g 0|) continuousOn_const).congr
        fun x _ ↦ by rw [← jacobiWeight_def, mul_comm]
    have hint_I0 : IntervalIntegrable (fun x ↦ |g 0| * jacobiWeight γ δ x) volume 0 b :=
      hint_I0_full.mono_set (by
        rw [uIcc_of_le hb.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc (by norm_num) hb.2.le)
    have hK_prod' : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc (0 : ℝ) b)).prod (volume.restrict (Ioc (0 : ℝ) b))) := by
      simpa [IntegrableOn, Measure.prod_restrict, ← Measure.volume_eq_prod] using hK_int
    have hint_K_outer : IntervalIntegrable (fun x ↦ ∫ s in (0 : ℝ)..b, K x s) volume 0 b := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mpr
        hK_prod'.integral_prod_left).congr fun x _ ↦ ?_
      rw [intervalIntegral.integral_of_le hb.1.le]; rfl
    have hI0_le : ∫ x in (0 : ℝ)..b, |g 0| * jacobiWeight γ δ x ≤ I0 := by
      dsimp only [I0]
      rw [intervalIntegral.integral_of_le hb.1.le,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_I0_full) ?_
        ((Ioc_subset_Ioc_left (by norm_num)).trans
          (Ioc_subset_Ioc_right hb.2.le)).eventuallySubset
      change ∀ᵐ x ∂(volume.restrict (Ioc (-1 : ℝ) 1)), 0 ≤ |g 0| * jacobiWeight γ δ x
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun x hx ↦
        mul_nonneg (abs_nonneg _) (jacobiWeight_nonneg γ δ (Ioc_subset_Icc_self hx))
    have hint_lhs : IntervalIntegrable
        (fun s ↦ |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ)) volume 0 b := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mpr
        hK_prod'.integral_prod_right).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hb.1.le]
      refine Eventually.of_forall fun s hs ↦ ?_
      change ∫ x in Ioc 0 b, K x s = |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ)
      rw [← intervalIntegral.integral_of_le hb.1.le]; exact hR_col s hs
    have hR_le : ∫ s in (0 : ℝ)..b, |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) ≤
        Cpos / (γ + 1) * cpos⁻¹ * I1 := by
      have hint_rhs : IntervalIntegrable
          (fun s ↦ Cpos / (γ + 1) * cpos⁻¹ * |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)|)
          volume 0 b :=
        (hg'.abs.mono_set (by
          rw [uIcc_of_le hb.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact Icc_subset_Icc (by norm_num) hb.2.le)).const_mul _
      have hmono : ∫ s in (0 : ℝ)..b, |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) ≤
          ∫ s in (0 : ℝ)..b,
            Cpos / (γ + 1) * cpos⁻¹ * |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := by
        refine intervalIntegral.integral_mono_on hb.1.le hint_lhs hint_rhs fun s hs ↦ ?_
        have hs11 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans_lt hb.2⟩
        have h1s : 0 < 1 - s := sub_pos.mpr hs11.2
        have hftc : ∫ x in s..b, (Cpos * (1 - x) ^ γ) =
            Cpos / (γ + 1) * ((1 - s) ^ (γ + 1) - (1 - b) ^ (γ + 1)) := by
          let F : ℝ → ℝ := fun x ↦ -Cpos / (γ + 1) * (1 - x) ^ (γ + 1)
          have hderiv : ∀ x ∈ uIcc s b, HasDerivAt F (Cpos * (1 - x) ^ γ) x := fun x hx ↦ by
            rw [uIcc_of_le hs.2] at hx
            have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hb.2)
            have hrp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (γ + 1))
                ((γ + 1) * (1 - x) ^ γ * (-1)) x := by
              have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
                (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
              convert hsub.rpow_const (p := γ + 1) (Or.inl h1x.ne') using 1
              rw [show (γ + 1 : ℝ) - 1 = γ by ring]; ring
            refine (hrp.const_mul (-Cpos / (γ + 1))).congr_deriv ?_
            field_simp [show γ + 1 ≠ 0 by linarith]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_pow.mono_set (by
            rw [uIcc_of_le hs.2, uIcc_of_le hb.1.le]; exact Icc_subset_Icc hs.1 le_rfl))]
          dsimp only [F]; ring
        have hpow_int : ∫ x in s..b, (Cpos * (1 - x) ^ γ) ≤
            Cpos / (γ + 1) * (1 - s) ^ (γ + 1) := by
          rw [hftc]; have hbb : 0 ≤ (1 - b) ^ (γ + 1) := Real.rpow_nonneg (sub_pos.mpr hb.2).le _
          have hcoef : 0 ≤ Cpos / (γ + 1) := div_nonneg hCpos.le (by linarith); nlinarith
        have h1s_half : (1 - s) ^ (γ + 1) ≤ (1 - s) ^ (γ + 1 / 2) := by
          rw [show (1 - s) ^ (γ + 1) = (1 - s) ^ (1 / 2 : ℝ) * (1 - s) ^ (γ + 1 / 2) by
            rw [← Real.rpow_add h1s]; congr 1; ring]
          exact mul_le_of_le_one_left (Real.rpow_nonneg h1s.le _)
            (Real.rpow_le_one h1s.le (by linarith [hs.1]) (by norm_num))
        have hcpos_le : cpos ≤ (1 + s) ^ (δ + 1 / 2) := by
          dsimp [cpos]; rcases le_or_gt 0 (δ + 1 / 2) with hδ0 | hδ0
          · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [hs.1]) hδ0)
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs11.2]) hδ0.le)
        have hphi_w' : (1 - s) ^ (γ + 1 / 2) ≤ cpos⁻¹ * (jacobiPhi s * jacobiWeight γ δ s) := by
          rw [← Real.rpow_one (jacobiPhi s), jacobiPhi_rpow_mul_jacobiWeight γ δ 1 hs11,
            jacobiWeight_def]
          have h1 : cpos * (1 - s) ^ (γ + 1 / 2) ≤
              (1 - s) ^ (γ + 1 / 2) * (1 + s) ^ (δ + 1 / 2) := by
            rw [mul_comm cpos]; exact mul_le_mul_of_nonneg_left hcpos_le (Real.rpow_nonneg h1s.le _)
          simpa [inv_mul_cancel_left₀ hcpos.ne'] using
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcpos.le)
        calc |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ)
            ≤ |deriv g s| * (Cpos / (γ + 1) * (1 - s) ^ (γ + 1)) :=
              mul_le_mul_of_nonneg_left hpow_int (abs_nonneg _)
          _ ≤ |deriv g s| * (Cpos / (γ + 1) * (cpos⁻¹ * (jacobiPhi s * jacobiWeight γ δ s))) := by
              gcongr; exacts [div_nonneg hCpos.le (by linarith), h1s_half.trans hphi_w']
          _ = Cpos / (γ + 1) * cpos⁻¹ * |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := by
              rw [abs_mul, abs_of_pos (mul_pos (jacobiPhi_pos hs11) (jacobiWeight_pos γ δ hs11))]
              ring
      have hsub : ∫ s in (0 : ℝ)..b, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| ≤ I1 := by
        dsimp only [I1]
        rw [intervalIntegral.integral_of_le hb.1.le,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hg'.abs)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((Ioc_subset_Ioc_left (by norm_num)).trans
            (Ioc_subset_Ioc_right hb.2.le)).eventuallySubset
      calc ∫ s in (0 : ℝ)..b, |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ)
          ≤ ∫ s in (0 : ℝ)..b,
              Cpos / (γ + 1) * cpos⁻¹ * |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| := hmono
        _ = Cpos / (γ + 1) * cpos⁻¹ *
              ∫ s in (0 : ℝ)..b, |deriv g s * (jacobiPhi s * jacobiWeight γ δ s)| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Cpos / (γ + 1) * cpos⁻¹ * I1 :=
            mul_le_mul_of_nonneg_left hsub (mul_nonneg (div_nonneg hCpos.le (by linarith))
              (inv_nonneg.mpr hcpos.le))
    have hmain : ∫ x in (0 : ℝ)..b, |g x * jacobiWeight γ δ x| ≤
        ∫ x in (0 : ℝ)..b, (|g 0| * jacobiWeight γ δ x + ∫ s in (0 : ℝ)..b, K x s) := by
      refine intervalIntegral.integral_mono_on hb.1.le hint_g
        (hint_I0.add hint_K_outer) fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · have h0_le : 0 ≤ ∫ s in (0 : ℝ)..b, K 0 s :=
          intervalIntegral.integral_nonneg hb.1.le fun s _ ↦ by
            dsimp [K]; split_ifs
            · exact mul_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg (by norm_num) _))
                (abs_nonneg _)
            · exact le_rfl
        have hgw0 : |g 0 * jacobiWeight γ δ 0| = |g 0| * jacobiWeight γ δ 0 := by
          rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg γ δ ⟨by norm_num, by norm_num⟩)]
        linarith
      · have hpt_x := hpt x ⟨hx0, hx.2⟩; have hLeq_x := hL_row x ⟨hx0, hx.2⟩; linarith
    calc ∫ x in (0 : ℝ)..b, |g x * jacobiWeight γ δ x|
        ≤ ∫ x in (0 : ℝ)..b, (|g 0| * jacobiWeight γ δ x + ∫ s in (0 : ℝ)..b, K x s) := hmain
      _ = (∫ x in (0 : ℝ)..b, |g 0| * jacobiWeight γ δ x) +
            ∫ x in (0 : ℝ)..b, ∫ s in (0 : ℝ)..b, K x s :=
          intervalIntegral.integral_add hint_I0 hint_K_outer
      _ = (∫ x in (0 : ℝ)..b, |g 0| * jacobiWeight γ δ x) +
            ∫ s in (0 : ℝ)..b, |deriv g s| * ∫ x in s..b, (Cpos * (1 - x) ^ γ) := by
          rw [hswap, hR_eq]
      _ ≤ I0 + Cpos / (γ + 1) * cpos⁻¹ * I1 := add_le_add hI0_le hR_le
  let bseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, bseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [bseq]; linarith, by dsimp [bseq]; linarith⟩
  have hb_mono : Monotone bseq := fun m n hmn ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp [bseq]; linarith
  have hcover : Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Ioc (0 : ℝ) (bseq n) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mem_iUnion.mpr ⟨n, hx.1, by dsimp [bseq]; linarith⟩
  refine ⟨hmeas_gw, ?_⟩
  rw [hasFiniteIntegral_def]
  have h_iSup : ∫⁻ t in Ioo (0 : ℝ) 1, ‖g t * jacobiWeight γ δ t‖ₑ ≤
      ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖g t * jacobiWeight γ δ t‖ₑ := by
    have h_eq : (∫⁻ t in ⋃ n : ℕ, Ioc (0 : ℝ) (bseq n), ‖g t * jacobiWeight γ δ t‖ₑ) =
        ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖g t * jacobiWeight γ δ t‖ₑ := by
      simp_rw [← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc)]
      have hind_eq : Set.indicator (⋃ n : ℕ, Ioc (0 : ℝ) (bseq n))
          (fun t ↦ ‖g t * jacobiWeight γ δ t‖ₑ) =
          fun t ↦ ⨆ n : ℕ, Set.indicator (Ioc (0 : ℝ) (bseq n))
            (fun t ↦ ‖g t * jacobiWeight γ δ t‖ₑ) t := by
        ext t; by_cases ht : t ∈ ⋃ n : ℕ, Ioc (0 : ℝ) (bseq n)
        · obtain ⟨m, hm⟩ := mem_iUnion.mp ht
          rw [Set.indicator_of_mem ht]
          exact le_antisymm (le_iSup_of_le m (by rw [Set.indicator_of_mem hm]))
            (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
        · rw [Set.indicator_of_notMem ht]
          exact (iSup_eq_bot.mpr fun k ↦ by
            rw [Set.indicator_of_notMem fun hmk ↦ ht (mem_iUnion.mpr ⟨k, hmk⟩)]; rfl).symm
      rw [hind_eq, lintegral_iSup']
      · intro n; exact (aemeasurable_indicator_iff measurableSet_Ioc).mpr
          (hmeas_gw.mono_set (Ioc_subset_Ioo_right (hb_mem n).2)).eNorm
      · refine Eventually.of_forall fun t m n hmn ↦ ?_; dsimp only
        by_cases hm : t ∈ Ioc (0 : ℝ) (bseq m)
        · rw [Set.indicator_of_mem hm,
            Set.indicator_of_mem (⟨hm.1, hm.2.trans (hb_mono hmn)⟩ : t ∈ Ioc 0 (bseq n))]
        · rw [Set.indicator_of_notMem hm]; exact zero_le
    exact (lintegral_mono_set hcover).trans_eq h_eq
  have h_bd : ∀ n : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖g t * jacobiWeight γ δ t‖ₑ ≤ ENNReal.ofReal M := fun n ↦ by
    have hb := hb_mem n
    have hsub01 : Icc (0 : ℝ) (bseq n) ⊆ Ioo (-1 : ℝ) 1 :=
      fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hb.2⟩
    have hint_bn : IntegrableOn (fun x ↦ |g x * jacobiWeight γ δ x|) (Ioc 0 (bseq n)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp
        ((((hgAC.continuousOn.mono hsub01).mul
          ((continuousOn_jacobiWeight γ δ).mono hsub01)).abs).intervalIntegrable_of_Icc hb.1.le)
    have hl1 : ∫⁻ t in Ioc (0 : ℝ) (bseq n), ‖g t * jacobiWeight γ δ t‖ₑ =
        ∫⁻ t in Ioc (0 : ℝ) (bseq n), ENNReal.ofReal |g t * jacobiWeight γ δ t| :=
      setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.eNorm_eq_ofReal_abs _
    rw [hl1, ← ofReal_integral_eq_lintegral_ofReal hint_bn
        (Eventually.of_forall fun _ ↦ abs_nonneg _), ← intervalIntegral.integral_of_le hb.1.le]
    exact ENNReal.ofReal_le_ofReal (h_unif _ hb)
  exact (h_iSup.trans (iSup_le h_bd)).trans_lt ENNReal.ofReal_lt_top

/-- Congruence in the weight on `Ioc (-1) 1` for `MemWeightedLp`. -/
theorem MemWeightedLp.congr_weight_ae {w₁ w₂ : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedLp w₁ p f) (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    MemWeightedLp w₂ p f := by
  rw [memWeightedLp_iff_memLp] at hf ⊢
  exact ⟨hf.1, hf.2.ae_eq (by filter_upwards [hw] with t ht; rw [ht])⟩

/-- Congruence in the weight on `Ioc (-1) 1` for `MemWeightedSobolev`. -/
theorem MemWeightedSobolev.congr_weight_ae {w₁ w₂ : ℝ → ℝ} {p : ℝ} {r : ℕ} {f : ℝ → ℝ}
    (hf : MemWeightedSobolev w₁ p r f)
    (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    MemWeightedSobolev w₂ p r f :=
  ⟨hf.1, hf.2.1.congr_weight_ae hw, hf.2.2.1, hf.2.2.2.1,
    hf.2.2.2.2.congr_weight_ae (by filter_upwards [hw] with t ht; rw [ht])⟩

private lemma absolutelyContinuousOnInterval_comp_neg {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g (-b) (-a)) :
    AbsolutelyContinuousOnInterval (fun t ↦ g (-t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε; obtain ⟨δ, hδ, hE⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE_mem hE_len ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (-(E.2 i).1, -(E.2 i).2))
  have hE'_mem : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (-b) (-a) := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hE_mem.1 i hi
      simp only [E', uIcc, mem_Icc, min_neg_neg, max_neg_neg, min_comm, max_comm] at h1 h2 ⊢
      exact ⟨⟨neg_le_neg h1.2, neg_le_neg h1.1⟩, ⟨neg_le_neg h2.2, neg_le_neg h2.1⟩⟩
    · refine Set.disjoint_iff.mpr fun t ⟨hti, htj⟩ ↦ ?_
      simp only [E', uIoc, mem_Ioc, min_neg_neg, max_neg_neg] at hti htj
      have hmin : min (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2) ∈
          uIoc (E.2 i).1 (E.2 i).2 ∩ uIoc (E.2 j).1 (E.2 j).2 := by
        simp only [uIoc, mem_inter_iff, mem_Ioc]
        exact ⟨⟨lt_min (by linarith [hti.1, hti.2]) (by linarith [hti.1, htj.1, hti.2, htj.2]),
          min_le_left _ _⟩, ⟨lt_min (by linarith [hti.1, htj.1, hti.2, htj.2])
          (by linarith [htj.1, htj.2]), min_le_right _ _⟩⟩
      exact (Set.disjoint_left.mp (hE_mem.2 hi hj hij)) hmin.1 hmin.2
  simpa [E'] using hE E' hE'_mem (by simpa [E', dist_neg_neg] using hE_len)

/-- Reflection invariance of `ACOnOpenUnitInterval` under `t ↦ -t`. -/
theorem ACOnOpenUnitInterval.comp_neg {g : ℝ → ℝ} (hg : ACOnOpenUnitInterval g) :
    ACOnOpenUnitInterval (fun t ↦ g (-t)) := fun _ _ _ _ _ ↦
  absolutelyContinuousOnInterval_comp_neg (hg _ _ (by linarith) (by linarith) (by linarith))

/-- Integrability on `(-1, 0)` of `g * jacobiWeight γ δ` when `g ∈ AC(-1, 1)` and
`g' ∈ L¹(φ * jacobiWeight γ δ)` with `-1 < γ` and `-1 < δ`. -/
theorem memWeightedL1_Ioo_neg_one_zero_of_ac {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {g : ℝ → ℝ} (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) (deriv g)) :
    IntegrableOn (fun t ↦ g t * jacobiWeight γ δ t) (Ioo (-1 : ℝ) 0) volume := by
  let g_rev : ℝ → ℝ := fun t ↦ g (-t)
  have hjacobi_neg : ∀ t : ℝ, jacobiWeight γ δ (-t) = jacobiWeight δ γ t := fun t ↦ by
    rw [jacobiWeight_def, jacobiWeight_def, show 1 - -t = 1 + t by ring,
      show 1 + -t = 1 - t by ring, mul_comm]
  have hneg_int : IntervalIntegrable
      (fun t ↦ -(deriv g (-t) * (jacobiPhi (-t) * jacobiWeight γ δ (-t)))) volume (-1) 1 := by
    simpa only [neg_neg, Pi.neg_def] using ((IntervalIntegrable.iff_comp_neg).mp hg').symm.neg
  have hae_diff : ∀ᵐ t : ℝ ∂volume, -t ∈ Ioo (-1 : ℝ) 1 → DifferentiableAt ℝ g (-t) := by
    have h := hgAC.ae_differentiableAt
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)
      ).quasiMeasurePreserving.tendsto_ae.eventually h
  have hg_rev' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight δ γ t) (deriv g_rev) := by
    refine hneg_int.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
    have hae_open : ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (-1 : ℝ) 1 → t ∈ Ioo (-1 : ℝ) 1 := by
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 1)} = 0)] with t ht hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    filter_upwards [hae_diff, hae_open] with t htd hopen hmem
    have hmem' := hopen hmem
    have hd : HasDerivAt g_rev (deriv g (-t) * (-1)) t :=
      (htd ⟨by linarith [hmem'.2], by linarith [hmem'.1]⟩).hasDerivAt.comp t
        ((hasDerivAt_id t).neg)
    rw [hd.deriv, jacobiPhi_neg, hjacobi_neg]; ring
  have hpos := memWeightedL1_Ioo_zero_one_of_ac hδ hγ hgAC.comp_neg hg_rev'
  have hpre : (Homeomorph.neg ℝ) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
    ext x; change -x ∈ Ioo (-1 : ℝ) 0 ↔ x ∈ Ioo (0 : ℝ) 1; simp [mem_Ioo]; constructor <;> grind
  have hpos' : IntegrableOn (fun t ↦ (fun x ↦ g x * jacobiWeight γ δ x) (-t))
      ((Homeomorph.neg ℝ) ⁻¹' Ioo (-1 : ℝ) 0) volume := by
    rw [hpre]; simpa [g_rev, hjacobi_neg] using hpos
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mp hpos'

/-- If `g` is locally absolutely continuous on `(-1, 1)` and `g' ∈ L¹(φ * w^{γ,δ})`
for `-1 < γ`, `-1 < δ`, then `g ∈ L¹(w^{γ,δ})`. -/
theorem memWeightedL1_of_ac_deriv {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) {g : ℝ → ℝ}
    (hgAC : ACOnOpenUnitInterval g)
    (hg' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight γ δ t) (deriv g)) :
    MemWeightedL1 (jacobiWeight γ δ) g := by
  rw [memWeightedL1_iff_integrableOn_Ioo]
  refine ((memWeightedL1_Ioo_neg_one_zero_of_ac hγ hδ hgAC hg').union
    (memWeightedL1_Ioo_zero_one_of_ac hγ hδ hgAC hg')).congr_set_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 0)} = 0)] with t ht
  rw [mem_union, mem_Ioo, mem_Ioo, mem_Ioo]; constructor <;> grind

private lemma memWeightedSobolev_memWeightedL1_iteratedDeriv_aux {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {r : ℕ} {f : ℝ → ℝ} (hf : MemWeightedSobolev (jacobiWeight α β) 1 r f) :
    ∀ d k : ℕ, 1 ≤ k → k + d = r →
      MemWeightedL1 (fun t ↦ jacobiPhi t ^ k * jacobiWeight α β t) (iteratedDeriv k f)
  | 0, k, _, hkr => by
      subst hkr; exact (memWeightedL1_iff_memWeightedLp_one _ _).mpr hf.memWeightedLp_iteratedDeriv
  | d + 1, k, hk, hkr => by
      have ih := memWeightedSobolev_memWeightedL1_iteratedDeriv_aux hα hβ hf d (k + 1)
        (Nat.le_succ_of_le hk) (by omega)
      have hAC_k : ACOnOpenUnitInterval (iteratedDeriv k f) := by
        by_cases hlast : k = r - 1
        · rw [hlast]; exact hf.acOnOpenUnitInterval
        · have hcd := contDiffOn_iteratedDeriv_Ioo k (r - 1) (by have := hf.1; omega) hf.contDiffOn
          have h1 : (1 : WithTop ℕ∞) ≤ ((r - 1 - k : ℕ) : WithTop ℕ∞) := by
            have := hf.1; exact_mod_cast (by omega : 1 ≤ r - 1 - k)
          exact ContDiffOn.acOnOpenUnitInterval (hcd.of_le h1)
      have hw1 : (fun t ↦ jacobiPhi t ^ (k + 1) * jacobiWeight α β t) =ᵐ[
          volume.restrict (Ioc (-1 : ℝ) 1)]
          fun t ↦ jacobiPhi t * jacobiWeight (α + (k : ℝ) / 2) (β + (k : ℝ) / 2) t := by
        filter_upwards [ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β k] with t ht
        rw [← ht, pow_succ', mul_assoc]
      have ih_deriv : MemWeightedL1
          (fun t ↦ jacobiPhi t * jacobiWeight (α + (k : ℝ) / 2) (β + (k : ℝ) / 2) t)
          (deriv (iteratedDeriv k f)) := by
        have h1 := ih.congr_weight_ae hw1; rwa [iteratedDeriv_succ] at h1
      exact (memWeightedL1_of_ac_deriv (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) hAC_k ih_deriv).congr_weight_ae
        (ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β k).symm

/-- For `f ∈ W_r^1(w^{α,β})` with `-1 < α`, `-1 < β`, every intermediate derivative
`f^{(k)}` (`1 ≤ k ≤ r`) belongs to `L^1(φ^k w^{α,β})`. -/
theorem MemWeightedSobolev.memWeightedL1_iteratedDeriv_of_le {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℝ → ℝ}
    (hf : MemWeightedSobolev (jacobiWeight α β) 1 r f) :
    MemWeightedL1 (fun t ↦ jacobiPhi t ^ k * jacobiWeight α β t) (iteratedDeriv k f) :=
  memWeightedSobolev_memWeightedL1_iteratedDeriv_aux hα hβ hf (r - k) k hk (by omega)

/-- Derivative embedding $W_{r+1}^1(w^{\alpha,\beta}) \to W_r^1(\varphi w^{\alpha,\beta})$
for `-1 < α`, `-1 < β`, `1 ≤ r`. -/
theorem MemWeightedSobolev.deriv {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {r : ℕ}
    (hr : 1 ≤ r) {f : ℝ → ℝ} (hf : MemWeightedSobolev (jacobiWeight α β) 1 (r + 1) f) :
    MemWeightedSobolev (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 r (_root_.deriv f) := by
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · have h1 := hf.memWeightedL1_iteratedDeriv_of_le hα hβ le_rfl (by omega : 1 ≤ r + 1)
    simpa [iteratedDeriv_one] using h1.memWeightedLp_one
  · have hcd := contDiffOn_iteratedDeriv_Ioo 1 (r + 1 - 1) (by omega) hf.contDiffOn
    rw [show r + 1 - 1 - 1 = r - 1 by omega, iteratedDeriv_one] at hcd; exact hcd
  · have hAC := hf.acOnOpenUnitInterval
    rwa [show iteratedDeriv (r - 1) (_root_.deriv f) = iteratedDeriv ((r + 1) - 1) f by
      rw [Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.sub_add_cancel hr]]
  · have heq_w : (fun t ↦ jacobiPhi t ^ r * (jacobiPhi t * jacobiWeight α β t)) =
        fun t ↦ jacobiPhi t ^ (r + 1) * jacobiWeight α β t := by ext t; ring
    rw [← iteratedDeriv_succ', heq_w]; exact hf.memWeightedLp_iteratedDeriv

/-- Jacobi-weight shifted derivative embedding
$W_{r+1}^1(w^{\alpha,\beta}) \to W_r^1(w^{\alpha+1/2, \beta+1/2})$ for `-1 < α`, `-1 < β`,
`1 ≤ r`. -/
theorem MemWeightedSobolev.deriv_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {r : ℕ}
    (hr : 1 ≤ r) {f : ℝ → ℝ} (hf : MemWeightedSobolev (jacobiWeight α β) 1 (r + 1) f) :
    MemWeightedSobolev (jacobiWeight (α + 1 / 2) (β + 1 / 2)) 1 r (_root_.deriv f) :=
  (hf.deriv hα hβ hr).congr_weight_ae (by
    have h := ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1
    simp only [pow_one, Nat.cast_one] at h; exact h)

end Polynomial
end
