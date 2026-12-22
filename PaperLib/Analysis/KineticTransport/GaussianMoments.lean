/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PolynomialHeatOp
public import PaperLib.Probability.GaussianConvolution.HeatPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Normalized and Half-Range 1D Gaussian Moments

This module bridges `ProbabilityTheory.heatPoly` (`\Delta_k(v, \vartheta)`) with the polynomial
heat operator `KineticTransport.heatPolyOp` on $\mathbb{R}[X]$ and develops positive and negative
half-range Gaussian moments $\langle \xi^k \rangle^\pm(v, \vartheta)$ for one-dimensional
Gaussian densities of mean $v$ and variance $\vartheta > 0$, proved under standard Lean axioms.

## Main declarations

- `KineticTransport.gaussianMoment`, `KineticTransport.gaussianMoment_def`,
  `KineticTransport.gaussianMoment_eq_heatPoly`,
  `KineticTransport.gaussianMoment_zero`, `KineticTransport.gaussianMoment_one`,
  `KineticTransport.gaussianMoment_two`, `KineticTransport.gaussianMoment_three`,
  `KineticTransport.gaussianMoment_zero_var`, `KineticTransport.gaussianMoment_add_two`,
  `KineticTransport.gaussianMoment_eq_eval_heatPolyOp`
- `KineticTransport.hasDerivAt_gaussianMoment_center_zero`,
  `KineticTransport.hasDerivAt_gaussianMoment_center_succ`,
  `KineticTransport.hasDerivAt_gaussianMoment_var_zero`,
  `KineticTransport.hasDerivAt_gaussianMoment_var_one`,
  `KineticTransport.hasDerivAt_gaussianMoment_var_add_two`,
  `KineticTransport.contDiff_gaussianMoment`
- `KineticTransport.integrable_pow_mul_gaussianPDFReal`,
  `KineticTransport.integral_pow_mul_gaussianPDFReal`
- `KineticTransport.gaussianHalfMomentPos`, `KineticTransport.gaussianHalfMomentNeg`,
  `KineticTransport.gaussianHalfMomentPos_def`, `KineticTransport.gaussianHalfMomentNeg_def`,
  `KineticTransport.gaussianHalfMomentPos_eq_integral_Ici`,
  `KineticTransport.gaussianHalfMomentNeg_eq_integral_Iio`,
  `KineticTransport.gaussianHalfMomentPos_nonneg`
- `KineticTransport.gaussianHalfMomentPos_zero`,
  `KineticTransport.gaussianHalfMomentPos_zero_eq_erfc`,
  `KineticTransport.gaussianHalfMomentNeg_zero`,
  `KineticTransport.gaussianHalfMomentNeg_zero_eq_erfc`,
  `KineticTransport.gaussianHalfMomentPos_add_neg`
- `KineticTransport.gaussianHalfMomentPos_one`, `KineticTransport.gaussianHalfMomentNeg_one`,
  `KineticTransport.gaussianHalfMomentPos_add_two`,
  `KineticTransport.gaussianHalfMomentNeg_add_two`

## References

* Huang Qian, Chen Yihong, Yong Wen-An, *Discrete-velocity-direction models of BGK-type with
  minimum entropy: I. Basic idea*, arXiv:2206.00572 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KineticTransport

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Nat NNReal Topology

/-! ### Part A: Normalized 1D Gaussian Moments -/

private lemma factorial_two_mul_eq (j : ℕ) :
    (2 * j).factorial = ((2 * j - 1 : ℕ)‼) * (2 ^ j * j.factorial) := by
  cases j with
  | zero => simp
  | succ m =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, h, Nat.add_sub_cancel]
    have h2 : (2 * m + 1 + 1)‼ = 2 ^ (m + 1) * (m + 1).factorial := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul]
    rw [h2, mul_comm]

private lemma heatPoly_eq_eval_heatPolyOp (k : ℕ) (v ϑ : ℝ) :
    ProbabilityTheory.heatPoly k v ϑ = (heatPolyOp ϑ (X ^ k)).eval v := by
  rw [ProbabilityTheory.heatPoly_def, heatPolyOp_X_pow, Polynomial.eval_finsetSum]
  have hrhs_split := (Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
    (fun j ↦ 2 * j ≤ k)
    (fun j ↦ (C ((Nat.descFactorial k (2 * j) : ℝ) * ((ϑ / 2) ^ j / (j.factorial : ℝ))) *
      X ^ (k - 2 * j)).eval v)).symm
  have hrhs_zero : ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ ¬ 2 * j ≤ k),
      (C ((Nat.descFactorial k (2 * j) : ℝ) * ((ϑ / 2) ^ j / (j.factorial : ℝ))) *
        X ^ (k - 2 * j)).eval v = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [Nat.descFactorial_of_lt (Nat.lt_of_not_le hj.2)]
    simp
  rw [hrhs_split, hrhs_zero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hdesc : (k.descFactorial (2 * j) : ℝ) =
        (k.choose (2 * j) : ℝ) * (((2 * j - 1 : ℕ)‼ : ℝ) * ((2 : ℝ) ^ j * (j.factorial : ℝ))) := by
      have hnat : k.descFactorial (2 * j) = k.choose (2 * j) * (2 * j).factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      rw [hnat, factorial_two_mul_eq]
      push_cast
      ring
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pow : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    rw [hdesc, div_pow]
    field_simp

/-- The `k`-th normalized 1D Gaussian moment polynomial $\Delta_k(v, \vartheta)$, canonicalized as
the Rosenbloom–Widder heat polynomial `ProbabilityTheory.heatPoly k v ϑ`. -/
noncomputable abbrev gaussianMoment (k : ℕ) (v ϑ : ℝ) : ℝ :=
  ProbabilityTheory.heatPoly k v ϑ

/-- Bridge identity equating `gaussianMoment k v ϑ` with `ProbabilityTheory.heatPoly k v ϑ`. -/
theorem gaussianMoment_eq_heatPoly (k : ℕ) (v ϑ : ℝ) :
    gaussianMoment k v ϑ = ProbabilityTheory.heatPoly k v ϑ := rfl

/-- Polynomial-heat operator representation of `gaussianMoment`. -/
theorem gaussianMoment_def (k : ℕ) (v ϑ : ℝ) :
    gaussianMoment k v ϑ = (heatPolyOp ϑ (X ^ k)).eval v :=
  heatPoly_eq_eval_heatPolyOp k v ϑ

/-- The zeroth normalized Gaussian moment is `1`. -/
theorem gaussianMoment_zero (v ϑ : ℝ) : gaussianMoment 0 v ϑ = 1 :=
  ProbabilityTheory.heatPoly_zero v ϑ

/-- The first normalized Gaussian moment equals the mean `v`. -/
theorem gaussianMoment_one (v ϑ : ℝ) : gaussianMoment 1 v ϑ = v :=
  ProbabilityTheory.heatPoly_one v ϑ

/-- The second normalized Gaussian moment equals `v ^ 2 + ϑ`. -/
theorem gaussianMoment_two (v ϑ : ℝ) : gaussianMoment 2 v ϑ = v ^ 2 + ϑ :=
  ProbabilityTheory.heatPoly_two v ϑ

/-- The third normalized Gaussian moment equals `v ^ 3 + 3 * ϑ * v`. -/
theorem gaussianMoment_three (v ϑ : ℝ) : gaussianMoment 3 v ϑ = v ^ 3 + 3 * ϑ * v := by
  simpa only [mul_assoc, mul_comm v ϑ] using ProbabilityTheory.heatPoly_three v ϑ

/-- At zero variance, `gaussianMoment k v 0` reduces to the monomial `v ^ k`. -/
theorem gaussianMoment_zero_var (k : ℕ) (v : ℝ) : gaussianMoment k v 0 = v ^ k :=
  ProbabilityTheory.heatPoly_zero_var k v

/-- Three-term recurrence for normalized Gaussian moments:
$\Delta_{k+2}(v, \vartheta) =
v \Delta_{k+1}(v, \vartheta) + (k + 1)\vartheta \Delta_k(v, \vartheta)$. -/
theorem gaussianMoment_add_two (k : ℕ) (v ϑ : ℝ) :
    gaussianMoment (k + 2) v ϑ =
      v * gaussianMoment (k + 1) v ϑ + (k + 1 : ℝ) * ϑ * gaussianMoment k v ϑ := by
  have hderiv : Polynomial.derivative (X ^ (k + 1) : ℝ[X]) = C (k + 1 : ℝ) * X ^ k := by
    rw [Polynomial.derivative_X_pow]
    push_cast
    rfl
  rw [gaussianMoment_def, show k + 2 = 1 + (k + 1) by ring, pow_add, pow_one,
    heatPolyOp_X_mul, hderiv, ← Polynomial.smul_eq_C_mul (k + 1 : ℝ), LinearMap.map_smul,
    Polynomial.smul_eq_C_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
    ← gaussianMoment_def, ← gaussianMoment_def]
  ring

/-- Expanding `(heatPolyOp ϑ P).eval v` in the monomial moment basis `gaussianMoment k v ϑ`. -/
theorem gaussianMoment_eq_eval_heatPolyOp (P : ℝ[X]) (v ϑ : ℝ) :
    (heatPolyOp ϑ P).eval v =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * gaussianMoment k v ϑ := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, gaussianMoment_def]

/-- Spatial derivative of `x ↦ gaussianMoment 0 x ϑ` is `0`. -/
theorem hasDerivAt_gaussianMoment_center_zero (v ϑ : ℝ) :
    HasDerivAt (fun x ↦ gaussianMoment 0 x ϑ) 0 v := by
  simpa only [gaussianMoment_zero] using hasDerivAt_const v (1 : ℝ)

/-- Spatial derivative of `x ↦ gaussianMoment (k + 1) x ϑ` equals
`(k + 1 : ℝ) * gaussianMoment k v ϑ`. -/
theorem hasDerivAt_gaussianMoment_center_succ (k : ℕ) (v ϑ : ℝ) :
    HasDerivAt (fun x ↦ gaussianMoment (k + 1) x ϑ) ((k + 1 : ℝ) * gaussianMoment k v ϑ) v :=
  ProbabilityTheory.hasDerivAt_heatPoly_mean k v ϑ

/-- Variance derivative of `s ↦ gaussianMoment 0 v s` is `0`. -/
theorem hasDerivAt_gaussianMoment_var_zero (v ϑ : ℝ) :
    HasDerivAt (fun s ↦ gaussianMoment 0 v s) 0 ϑ := by
  simpa only [gaussianMoment_zero] using hasDerivAt_const ϑ (1 : ℝ)

/-- Variance derivative of `s ↦ gaussianMoment 1 v s` is `0`. -/
theorem hasDerivAt_gaussianMoment_var_one (v ϑ : ℝ) :
    HasDerivAt (fun s ↦ gaussianMoment 1 v s) 0 ϑ := by
  simpa only [gaussianMoment_one] using hasDerivAt_const ϑ v

/-- Variance derivative $\partial_\vartheta \Delta_{k+2}(v, \vartheta) =
\frac{(k+2)(k+1)}{2}\Delta_k(v, \vartheta)$, i.e., $\Delta_k$ solves the 1D heat equation. -/
theorem hasDerivAt_gaussianMoment_var_add_two (k : ℕ) (v ϑ : ℝ) :
    HasDerivAt (fun s ↦ gaussianMoment (k + 2) v s)
      (((k + 2 : ℝ) * (k + 1 : ℝ) / 2) * gaussianMoment k v ϑ) ϑ := by
  have h := ProbabilityTheory.hasDerivAt_heatPoly_var (k + 2) v ϑ
  rw [ProbabilityTheory.iteratedDeriv_two_heatPoly_mean] at h
  convert h using 1
  ring

/-- Joint real-analytic smoothness (`ContDiff ℝ ⊤`) of `(v, ϑ) ↦ gaussianMoment k v ϑ`. -/
theorem contDiff_gaussianMoment (k : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ gaussianMoment k p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ gaussianMoment k p.1 p.2) = fun p : ℝ × ℝ ↦
      ∑ j ∈ Finset.range (k / 2 + 1),
        ((Nat.choose k (2 * j) : ℝ) * ((2 * j - 1 : ℕ)‼ : ℝ)) *
          p.1 ^ (k - 2 * j) * p.2 ^ j := by
    ext p
    rw [gaussianMoment_eq_heatPoly, ProbabilityTheory.heatPoly_def]
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  exact ((contDiff_const.mul (contDiff_fst.pow (k - 2 * j))).mul (contDiff_snd.pow j))

/-- For nonzero variance `ϑ ≠ 0`, `x ↦ x ^ k * gaussianPDFReal v ϑ x` is Lebesgue integrable on
`ℝ`. -/
theorem integrable_pow_mul_gaussianPDFReal (v : ℝ) {ϑ : ℝ≥0} (hϑ : ϑ ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal v ϑ x) := by
  have hmem : MemLp (fun x : ℝ ↦ x) (k : ℝ≥0) (gaussianReal v ϑ) :=
    memLp_id_gaussianReal (μ := v) (v := ϑ) k
  have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal v ϑ) := hmem.integrable_norm_pow'
  have hpow : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal v ϑ) := by
    refine hnorm.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs]
  have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := v) (v := ϑ) hϑ (g := fun x : ℝ ↦ x ^ k)).mp hpow
  refine hsmul.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

private lemma toNNReal_ne_zero {ϑ : ℝ} (hϑ : 0 < ϑ) : ϑ.toNNReal ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero]
  exact not_le_of_gt hϑ

/-- For `ϑ > 0`, the raw `k`-th moment of the Gaussian density `gaussianPDFReal v ϑ.toNNReal`
equals `gaussianMoment k v ϑ`. -/
theorem integral_pow_mul_gaussianPDFReal (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (k : ℕ) :
    (∫ x : ℝ, x ^ k * gaussianPDFReal v ϑ.toNNReal x) = gaussianMoment k v ϑ := by
  have hϑ_ne : ϑ.toNNReal ≠ 0 := toNNReal_ne_zero hϑ
  have hint_eq : (∫ x : ℝ, x ^ k * gaussianPDFReal v ϑ.toNNReal x) =
      ∫ x : ℝ, x ^ k ∂gaussianReal v ϑ.toNNReal := by
    rw [integral_gaussianReal_eq_integral_smul (μ := v) (v := ϑ.toNNReal) (f := fun x ↦ x ^ k)
      hϑ_ne]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  have hlaw : gaussianReal v ϑ.toNNReal =
      Measure.map (fun z ↦ v + √ϑ * z) (gaussianReal 0 1) := by
    have hmap : Measure.map (fun z ↦ v + √ϑ * z) (gaussianReal 0 1) =
        Measure.map (fun y ↦ y + v) (Measure.map (fun z ↦ √ϑ * z) (gaussianReal 0 1)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      refine Measure.map_congr (Eventually.of_forall fun z ↦ by simp [add_comm])
    rw [hmap, ProbabilityTheory.gaussianReal_map_const_mul,
      ProbabilityTheory.gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hϑ.le, Real.coe_toNNReal ϑ hϑ.le]
  rw [hint_eq, hlaw, integral_map (by fun_prop) (by fun_prop)]
  exact (ProbabilityTheory.heatPoly_eq_integral k v hϑ.le).symm

/-! ### Part B: Half-Range Gaussian Moments -/

/-- The positive half-range Gaussian moment
$\langle \xi^k \rangle^+(v, \vartheta) = \int_0^\infty x^k g_{v,\vartheta}(x)\,dx$. -/
noncomputable def gaussianHalfMomentPos (k : ℕ) (v ϑ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ k * gaussianPDFReal v ϑ.toNNReal x

/-- The negative half-range Gaussian moment
$\langle \xi^k \rangle^-(v, \vartheta) = \int_{-\infty}^0 x^k g_{v,\vartheta}(x)\,dx$. -/
noncomputable def gaussianHalfMomentNeg (k : ℕ) (v ϑ : ℝ) : ℝ :=
  ∫ x in Set.Iic (0 : ℝ), x ^ k * gaussianPDFReal v ϑ.toNNReal x

/-- Explicit set-integral formula for `gaussianHalfMomentPos`. -/
@[simp]
theorem gaussianHalfMomentPos_def (k : ℕ) (v ϑ : ℝ) :
    gaussianHalfMomentPos k v ϑ =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k * gaussianPDFReal v ϑ.toNNReal x := by rfl

/-- Explicit set-integral formula for `gaussianHalfMomentNeg`. -/
@[simp]
theorem gaussianHalfMomentNeg_def (k : ℕ) (v ϑ : ℝ) :
    gaussianHalfMomentNeg k v ϑ =
      ∫ x in Set.Iic (0 : ℝ), x ^ k * gaussianPDFReal v ϑ.toNNReal x := by rfl

/-- `gaussianHalfMomentPos` agrees with the set integral over `Set.Ici 0`. -/
theorem gaussianHalfMomentPos_eq_integral_Ici (k : ℕ) (v ϑ : ℝ) :
    gaussianHalfMomentPos k v ϑ =
      ∫ x in Set.Ici (0 : ℝ), x ^ k * gaussianPDFReal v ϑ.toNNReal x := by
  rw [gaussianHalfMomentPos_def]
  exact setIntegral_congr_set Ioi_ae_eq_Ici

/-- `gaussianHalfMomentNeg` agrees with the set integral over `Set.Iio 0`. -/
theorem gaussianHalfMomentNeg_eq_integral_Iio (k : ℕ) (v ϑ : ℝ) :
    gaussianHalfMomentNeg k v ϑ =
      ∫ x in Set.Iio (0 : ℝ), x ^ k * gaussianPDFReal v ϑ.toNNReal x := by
  rw [gaussianHalfMomentNeg_def]
  exact setIntegral_congr_set Iio_ae_eq_Iic.symm

/-- Every positive half-range Gaussian moment is nonnegative. -/
theorem gaussianHalfMomentPos_nonneg (k : ℕ) (v ϑ : ℝ) :
    0 ≤ gaussianHalfMomentPos k v ϑ := by
  rw [gaussianHalfMomentPos_def]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  exact mul_nonneg (pow_nonneg hx.le k) (gaussianPDFReal_nonneg _ _ _)

/-- Zeroth positive half-range moment in terms of `TauCeti.Real.erf`:
$\langle 1 \rangle^+(v, \vartheta) = \frac{1}{2}(1 + \mathrm{erf}(v / \sqrt{2\vartheta}))$. -/
theorem gaussianHalfMomentPos_zero (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentPos 0 v ϑ = (1 + TauCeti.Real.erf (v / Real.sqrt (2 * ϑ))) / 2 := by
  have hϑ_coe : (ϑ.toNNReal : ℝ) = ϑ := Real.coe_toNNReal ϑ hϑ.le
  rw [gaussianHalfMomentPos_def]
  simp only [pow_zero, one_mul]
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf v (toNNReal_ne_zero hϑ) 0,
    sub_zero, hϑ_coe, TauCeti.Probability.cdf_gaussianReal_zero_one, div_div,
    Real.sqrt_mul zero_le_two, mul_comm (Real.sqrt ϑ)]

/-- Zeroth positive half-range moment in terms of `TauCeti.Real.erfc`:
$\langle 1 \rangle^+(v, \vartheta) = \frac{1}{2}\mathrm{erfc}(-v / \sqrt{2\vartheta})$. -/
theorem gaussianHalfMomentPos_zero_eq_erfc (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentPos 0 v ϑ = TauCeti.Real.erfc (-v / Real.sqrt (2 * ϑ)) / 2 := by
  rw [gaussianHalfMomentPos_zero v hϑ, TauCeti.Real.erfc_def, neg_div, TauCeti.Real.erf_neg]
  ring

/-- Zeroth negative half-range moment in terms of `TauCeti.Real.erf`:
$\langle 1 \rangle^-(v, \vartheta) = \frac{1}{2}(1 - \mathrm{erf}(v / \sqrt{2\vartheta}))$. -/
theorem gaussianHalfMomentNeg_zero (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentNeg 0 v ϑ = (1 - TauCeti.Real.erf (v / Real.sqrt (2 * ϑ))) / 2 := by
  have hϑ_coe : (ϑ.toNNReal : ℝ) = ϑ := Real.coe_toNNReal ϑ hϑ.le
  rw [gaussianHalfMomentNeg_def]
  simp only [pow_zero, one_mul]
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal v (toNNReal_ne_zero hϑ) 0, hϑ_coe,
    zero_sub, neg_div, TauCeti.Real.erf_neg, ← sub_eq_add_neg]

/-- Zeroth negative half-range moment in terms of `TauCeti.Real.erfc`:
$\langle 1 \rangle^-(v, \vartheta) = \frac{1}{2}\mathrm{erfc}(v / \sqrt{2\vartheta})$. -/
theorem gaussianHalfMomentNeg_zero_eq_erfc (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentNeg 0 v ϑ = TauCeti.Real.erfc (v / Real.sqrt (2 * ϑ)) / 2 := by
  rw [gaussianHalfMomentNeg_zero v hϑ, TauCeti.Real.erfc_def]

/-- Half-range splitting identity:
$\langle \xi^k \rangle^+(v, \vartheta) + \langle \xi^k \rangle^-(v, \vartheta) =
\Delta_k(v, \vartheta)$. -/
theorem gaussianHalfMomentPos_add_neg (k : ℕ) (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentPos k v ϑ + gaussianHalfMomentNeg k v ϑ = gaussianMoment k v ϑ := by
  have hint := integrable_pow_mul_gaussianPDFReal v (toNNReal_ne_zero hϑ) k
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [compl_Iic] at hsplit
  rw [gaussianHalfMomentPos_def, gaussianHalfMomentNeg_def, add_comm, hsplit,
    integral_pow_mul_gaussianPDFReal v hϑ k]

private lemma hasDerivAt_neg_var_mul_gaussianPDFReal (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (x : ℝ) :
    HasDerivAt (fun t ↦ -ϑ * gaussianPDFReal v ϑ.toNNReal t)
      (x * gaussianPDFReal v ϑ.toNNReal x - v * gaussianPDFReal v ϑ.toNNReal x) x := by
  have hϑ_coe : (ϑ.toNNReal : ℝ) = ϑ := Real.coe_toNNReal ϑ hϑ.le
  have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal v ϑ.toNNReal x).const_mul (-ϑ)
  rw [hϑ_coe] at hd
  convert hd using 1
  field_simp [hϑ.ne']

private lemma integrable_linear_sub_parts (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    Integrable (fun x ↦ v * gaussianPDFReal v ϑ.toNNReal x) ∧
      Integrable (fun x ↦ x * gaussianPDFReal v ϑ.toNNReal x) ∧
      Integrable (fun t ↦ -ϑ * gaussianPDFReal v ϑ.toNNReal t) ∧
      Integrable (fun x ↦
        x * gaussianPDFReal v ϑ.toNNReal x - v * gaussianPDFReal v ϑ.toNNReal x) := by
  have hϑ_ne := toNNReal_ne_zero hϑ
  have h0 : Integrable (fun x ↦ v * gaussianPDFReal v ϑ.toNNReal x) := by
    simpa only [pow_zero, one_mul] using (integrable_pow_mul_gaussianPDFReal v hϑ_ne 0).const_mul v
  have h1 : Integrable (fun x ↦ x * gaussianPDFReal v ϑ.toNNReal x) := by
    simpa only [pow_one] using integrable_pow_mul_gaussianPDFReal v hϑ_ne 1
  have hneg : Integrable (fun t ↦ -ϑ * gaussianPDFReal v ϑ.toNNReal t) := by
    simpa only [pow_zero, one_mul] using
      (integrable_pow_mul_gaussianPDFReal v hϑ_ne 0).const_mul (-ϑ)
  exact ⟨h0, h1, hneg, h1.sub h0⟩

private lemma hasDerivAt_neg_var_mul_pow_gaussianPDFReal (k : ℕ) (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (x : ℝ) :
    HasDerivAt (fun t ↦ -ϑ * t ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal t)
      (x ^ (k + 2) * gaussianPDFReal v ϑ.toNNReal x -
        v * (x ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal x) -
        (k + 1 : ℝ) * ϑ * (x ^ k * gaussianPDFReal v ϑ.toNNReal x)) x := by
  have hϑ_coe : (ϑ.toNNReal : ℝ) = ϑ := Real.coe_toNNReal ϑ hϑ.le
  have h1 : HasDerivAt (fun t : ℝ ↦ -ϑ * t ^ (k + 1)) (-ϑ * ((k + 1 : ℝ) * x ^ k)) x := by
    have hp := (hasDerivAt_pow (k + 1) x).const_mul (-ϑ)
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hp
  have h2 := TauCeti.Probability.hasDerivAt_gaussianPDFReal v ϑ.toNNReal x
  rw [hϑ_coe] at h2
  convert h1.mul h2 using 1
  field_simp [hϑ.ne']
  ring

private lemma integrable_rec_parts (k : ℕ) (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    Integrable (fun x ↦ (k + 1 : ℝ) * ϑ * (x ^ k * gaussianPDFReal v ϑ.toNNReal x)) ∧
      Integrable (fun x ↦ v * (x ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal x)) ∧
      Integrable (fun x ↦ x ^ (k + 2) * gaussianPDFReal v ϑ.toNNReal x) ∧
      Integrable (fun x ↦ x ^ (k + 2) * gaussianPDFReal v ϑ.toNNReal x -
        v * (x ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal x)) ∧
      Integrable (fun t ↦ -ϑ * t ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal t) ∧
      Integrable (fun x ↦
        x ^ (k + 2) * gaussianPDFReal v ϑ.toNNReal x -
          v * (x ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal x) -
          (k + 1 : ℝ) * ϑ * (x ^ k * gaussianPDFReal v ϑ.toNNReal x)) := by
  have hϑ_ne := toNNReal_ne_zero hϑ
  have h0 := (integrable_pow_mul_gaussianPDFReal v hϑ_ne k).const_mul ((k + 1 : ℝ) * ϑ)
  have h1 := (integrable_pow_mul_gaussianPDFReal v hϑ_ne (k + 1)).const_mul v
  have h2 := integrable_pow_mul_gaussianPDFReal v hϑ_ne (k + 2)
  have h21 : Integrable (fun x ↦ x ^ (k + 2) * gaussianPDFReal v ϑ.toNNReal x -
      v * (x ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal x)) := h2.sub h1
  have hf_int : Integrable (fun t ↦ -ϑ * t ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal t) := by
    refine ((integrable_pow_mul_gaussianPDFReal v hϑ_ne (k + 1)).const_mul (-ϑ)).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    ring
  exact ⟨h0, h1, h2, h21, hf_int, h21.sub h0⟩

/-- First positive half-range Gaussian moment formula. -/
theorem gaussianHalfMomentPos_one (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentPos 1 v ϑ =
      v * gaussianHalfMomentPos 0 v ϑ + ϑ * gaussianPDFReal v ϑ.toNNReal 0 := by
  obtain ⟨h0, h1, hf_int, hf'_int⟩ := integrable_linear_sub_parts v hϑ
  have htend : Tendsto (fun t ↦ -ϑ * gaussianPDFReal v ϑ.toNNReal t) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal v hϑ x)
      hf'_int.integrableOn hf_int.integrableOn
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal v hϑ x) hf'_int.integrableOn htend
  rw [integral_sub h1.integrableOn h0.integrableOn, integral_const_mul] at hibp
  have hm0 : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal v ϑ.toNNReal x =
      gaussianHalfMomentPos 0 v ϑ := by
    rw [gaussianHalfMomentPos_def]; simp only [pow_zero, one_mul]
  have hm1 : ∫ x in Set.Ioi (0 : ℝ), x * gaussianPDFReal v ϑ.toNNReal x =
      gaussianHalfMomentPos 1 v ϑ := by
    rw [gaussianHalfMomentPos_def]; simp only [pow_one]
  rw [hm0, hm1] at hibp
  linarith

/-- First negative half-range Gaussian moment formula. -/
theorem gaussianHalfMomentNeg_one (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentNeg 1 v ϑ =
      v * gaussianHalfMomentNeg 0 v ϑ - ϑ * gaussianPDFReal v ϑ.toNNReal 0 := by
  obtain ⟨h0, h1, hf_int, hf'_int⟩ := integrable_linear_sub_parts v hϑ
  have htend : Tendsto (fun t ↦ -ϑ * gaussianPDFReal v ϑ.toNNReal t) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal v hϑ x)
      hf'_int.integrableOn hf_int.integrableOn
  have hibp := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal v hϑ x) hf'_int.integrableOn htend
  rw [integral_sub h1.integrableOn h0.integrableOn, integral_const_mul] at hibp
  have hm0 : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal v ϑ.toNNReal x =
      gaussianHalfMomentNeg 0 v ϑ := by
    rw [gaussianHalfMomentNeg_def]; simp only [pow_zero, one_mul]
  have hm1 : ∫ x in Set.Iic (0 : ℝ), x * gaussianPDFReal v ϑ.toNNReal x =
      gaussianHalfMomentNeg 1 v ϑ := by
    rw [gaussianHalfMomentNeg_def]; simp only [pow_one]
  rw [hm0, hm1] at hibp
  linarith

/-- Higher-order positive half-range Gaussian moment recurrence:
$\langle \xi^{k+2} \rangle^+(v, \vartheta) = v \langle \xi^{k+1} \rangle^+(v, \vartheta) +
(k + 1)\vartheta \langle \xi^k \rangle^+(v, \vartheta)$. -/
theorem gaussianHalfMomentPos_add_two (k : ℕ) (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentPos (k + 2) v ϑ =
      v * gaussianHalfMomentPos (k + 1) v ϑ +
        (k + 1 : ℝ) * ϑ * gaussianHalfMomentPos k v ϑ := by
  obtain ⟨h0, h1, h2, h21, hf_int, hf'_int⟩ := integrable_rec_parts k v hϑ
  have htend : Tendsto (fun t ↦ -ϑ * t ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal t) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ ↦ hasDerivAt_neg_var_mul_pow_gaussianPDFReal k v hϑ x)
      hf'_int.integrableOn hf_int.integrableOn
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ hasDerivAt_neg_var_mul_pow_gaussianPDFReal k v hϑ x) hf'_int.integrableOn htend
  have hzero : (-ϑ * (0 : ℝ) ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal 0) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hzero, sub_zero, integral_sub h21.integrableOn h0.integrableOn,
    integral_sub h2.integrableOn h1.integrableOn, integral_const_mul, integral_const_mul,
    ← gaussianHalfMomentPos_def, ← gaussianHalfMomentPos_def,
    ← gaussianHalfMomentPos_def] at hibp
  linarith

/-- Higher-order negative half-range Gaussian moment recurrence:
$\langle \xi^{k+2} \rangle^-(v, \vartheta) = v \langle \xi^{k+1} \rangle^-(v, \vartheta) +
(k + 1)\vartheta \langle \xi^k \rangle^-(v, \vartheta)$. -/
theorem gaussianHalfMomentNeg_add_two (k : ℕ) (v : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    gaussianHalfMomentNeg (k + 2) v ϑ =
      v * gaussianHalfMomentNeg (k + 1) v ϑ +
        (k + 1 : ℝ) * ϑ * gaussianHalfMomentNeg k v ϑ := by
  obtain ⟨h0, h1, h2, h21, hf_int, hf'_int⟩ := integrable_rec_parts k v hϑ
  have htend : Tendsto (fun t ↦ -ϑ * t ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal t) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ ↦ hasDerivAt_neg_var_mul_pow_gaussianPDFReal k v hϑ x)
      hf'_int.integrableOn hf_int.integrableOn
  have hibp := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ hasDerivAt_neg_var_mul_pow_gaussianPDFReal k v hϑ x) hf'_int.integrableOn htend
  have hzero : (-ϑ * (0 : ℝ) ^ (k + 1) * gaussianPDFReal v ϑ.toNNReal 0) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hzero, sub_zero, integral_sub h21.integrableOn h0.integrableOn,
    integral_sub h2.integrableOn h1.integrableOn, integral_const_mul, integral_const_mul,
    ← gaussianHalfMomentNeg_def, ← gaussianHalfMomentNeg_def,
    ← gaussianHalfMomentNeg_def] at hibp
  linarith

end KineticTransport
