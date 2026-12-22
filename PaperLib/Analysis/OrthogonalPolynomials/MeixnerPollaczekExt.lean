module

public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczek
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SlitContinuation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SpecialFunctions.BarnesIntegral
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.MeasureTheory.Integral.OrthogonalSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Meixner–Pollaczek Polynomials: Generating Functions and Continuous Orthogonality

Generating-function, hypergeometric, weight-integrability, and continuous `L²` orthogonality theory
for the **Meixner–Pollaczek polynomials** `Polynomial.meixnerPollaczek` in `ℂ[X]`:
$$P_n^{(\lambda)}(X; \phi) = \frac{e^{i n \phi}}{n!} \sum_{k=0}^n \binom{n}{k} (-1)^k
  (2\lambda + k)_{n - k} (1 - e^{-2 i \phi})^k (\lambda + i X)_k.$$

## Main declarations
* `Polynomial.eval_meixnerPollaczek_eq_generalized`,
  `Polynomial.eval_meixnerPollaczek_eq_sum_pochhammer`.
* `Polynomial.hasSum_meixnerPollaczek_genFun`,
  `Polynomial.hasSum_meixnerPollaczek_confluent_genFun`,
  `Polynomial.hasSum_meixnerPollaczek_hypergeometric_genFun`.
* `Polynomial.meixnerPollaczekWeight` (`_def`, `_apply`, `_nonneg`, `_pos`, `continuous_...`,
  `integrable_exp_abs_mul_...`, `integrable_...`, `integrable_poly_mul_...`, `integral_...`),
  `Polynomial.integral_meixnerPollaczek_mul` (`_of_ne`, `_sq`, `integral_norm_sq_...`).
* `Polynomial.meixnerPollaczekPoly` and its compatibility corollaries forwarding to
  `Polynomial.meixnerPollaczek`.

## References

* Michael A. Baeder, Howard S. Cohl, Hans Volkmer, *Generalizations of generating functions for
  higher continuous hypergeometric orthogonal polynomials in the Askey scheme*, arXiv:1405.1918
  (2014) (source licensed under CC-PDDC).
-/

public section
noncomputable section
open Complex (I)
open Filter Finset MeasureTheory Metric Set Topology
open scoped ComplexConjugate FourierTransform Nat Real RealInnerProductSpace

namespace Polynomial
local notation "expC" => Complex.exp
local notation "expR" => Real.exp
local notation "pochC" => ascPochhammer ℂ
local notation "pochR" => ascPochhammer ℝ

/-! ### Private Algebraic & Power-Series Helpers -/
private lemma choose_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) : (n.choose k
    : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hc
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (Nat.cast_ne_zero.mpr (n
    - k).factorial_ne_zero))]; linear_combination hc

private lemma inv_fact_mul {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) : ((k ! : K)
    * ((n - k)! : K))⁻¹ = (n.choose k : K) / (n ! : K) := by
  rw [choose_div hkn, div_div_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

private lemma sum_tri {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) : ∑ m ∈ range (n + 1),
    ∑ j ∈ range (m + 1), f m j = ∑ j ∈ range (n + 1), ∑ r ∈ range (n - j + 1), f (j + r) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, eq_comm, sum_range_succ (fun j ↦ ∑ r ∈ range (n + 1 - j + 1), f (j +
      r) j) (n + 1)]
    simp only [Nat.sub_self, zero_add, range_one, sum_singleton]
    rw [eq_comm, sum_range_succ (fun j ↦ f (n + 1) j) (n + 1), ← add_assoc]
    congr 1; rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.succ_sub hjn, eq_comm, sum_range_succ, ← add_assoc, Nat.add_sub_of_le hjn]

private lemma hasSum_one_sub_neg (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) : HasSum (fun n : ℕ ↦ (pochC
    n).eval w / (n ! : ℂ) * t ^ n) ((1 - t) ^ (-w)) := by
  have hneg : ∀ m : ℕ, (-1 : ℂ) ^ m * Ring.choose (-w) m = (pochC m).eval w / (m ! : ℂ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hp := (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mp ih
      have hc : ((m + 1 : ℕ) : ℂ) * Ring.choose (-w) (m + 1) =
          Ring.choose (-w) m * (-w - (m : ℂ)) := by
        simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
          nsmul_eq_mul] using Ring.choose_smul_choose (-w) (Nat.le_add_right m 1)
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
      linear_combination (-1 : ℂ) ^ m * (m ! : ℂ) * (-hc) + (w + (m : ℂ)) * hp
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).hasSum (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr ht)
  rw [zero_add] at h; rw [Complex.cpow_neg, ← one_div]; refine h.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← hneg n, Ring.choose_neg,
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow, show (-1 :
    ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]

private lemma hasFPowerSeries_of_ball {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {δ : ℝ}
    (hδ : 0 < δ) (hsum : ∀ z : 𝕜, ‖z‖ < δ → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 c) 0
      (ENNReal.ofReal (δ / 2)) := by
  let r : NNReal := ⟨δ / 2, by positivity⟩
  have hn : Summable (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars 𝕜 c n‖ * (r : ℝ) ^ n) :=
    (summable_norm_iff.mpr (hsum ((r : ℝ) : 𝕜) (by
      rw [RCLike.norm_ofReal, NNReal.abs_eq]; change δ / 2 < δ; linarith)).summable).congr fun n ↦
        by rw [norm_mul, norm_pow, RCLike.norm_ofReal, NNReal.abs_eq,
        FormalMultilinearSeries.ofScalars_norm]
  have hrad : ENNReal.ofReal (δ / 2) ≤ (FormalMultilinearSeries.ofScalars 𝕜 c).radius := by
    have h1 := (FormalMultilinearSeries.ofScalars 𝕜 c).le_radius_of_summable_norm hn
    rwa [ENNReal.coe_nnreal_eq] at h1
  refine ⟨hrad, ENNReal.ofReal_pos.mpr (by positivity), fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy; rw [zero_add]
  have hy' : ‖y‖ < δ / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
  exact (hsum y (by linarith)).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-! ### Section 1: Hypergeometric and Cauchy–Binomial Representations -/

/-- Full `Hypergeometric.generalized` `₂F₁` representation of `meixnerPollaczek` whenever
`(2 * lam)_n ≠ 0`. -/
theorem eval_meixnerPollaczek_eq_generalized (lam phi x : ℂ) (n : ℕ)
    (h2lam : (ascPochhammer ℂ n).eval (2 * lam) ≠ 0) :
    (meixnerPollaczek lam phi n).eval x =
      (ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ) * Complex.exp (I * (n : ℂ) * phi) *
        Hypergeometric.generalized ![-(n : ℂ), lam + I * x] ![2 * lam]
          (1 - Complex.exp (-2 * I * phi)) := by
  rw [eval_meixnerPollaczek_eq_terminatingGeneralized lam phi x n h2lam,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-- **Cauchy–binomial representation** of `meixnerPollaczek` for all complex parameters. -/
theorem eval_meixnerPollaczek_eq_sum_pochhammer (lam phi x : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).eval x = ∑ k ∈ range (n + 1), (ascPochhammer ℂ k).eval (lam -
    I * x) / (k ! : ℂ) * ((ascPochhammer ℂ (n - k)).eval (lam + I * x) / ((n - k)! : ℂ)) *
    Complex.exp (I * phi * (2 * (k : ℂ) - (n : ℂ))) := by
  let a : ℂ := lam + I * x; let b : ℂ := lam - I * x; let z : ℂ := 1 - expC (-2 * I * phi)
  have hrhs : (∑ k ∈ range (n + 1), (pochC k).eval b / (k ! : ℂ) * ((pochC (n - k)).eval a / ((n -
    k)! : ℂ)) * expC (I * phi * (2 * (k : ℂ) - (n : ℂ)))) = (expC (I * (n : ℂ) * phi) / (n ! : ℂ))
    * ∑ m ∈ range (n + 1), (n.choose m : ℂ) * (pochC (n - m)).eval b * (pochC m).eval a * (1 - z)
    ^ m := by
    have hr := sum_range_reflect (fun k ↦ (pochC k).eval b / (k ! : ℂ) * ((pochC (n - k)).eval a /
      ((n - k)! : ℂ)) * expC (I * phi * (2 * (k : ℂ) - (n : ℂ)))) (n + 1)
    simp only [Nat.add_sub_cancel] at hr; rw [← hr, mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have h1z : 1 - z = expC (-2 * I * phi) := by dsimp only [z]; ring
    have he : expC (I * (n : ℂ) * phi) * expC (-2 * I * phi) ^ m = expC (I * phi * (2 * ((n - m :
      ℕ) : ℂ) - (n : ℂ))) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add, Nat.cast_sub hmn]; congr 1; ring
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hnmf : ((n - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Nat.sub_sub_self hmn, h1z, ← he, choose_div hmn]; field_simp [hmf, hnmf, hnf]
  rw [hrhs, eval_meixnerPollaczek]; congr 1
  have hex : (∑ m ∈ range (n + 1), (n.choose m : ℂ) * (pochC (n - m)).eval b * (pochC m).eval a *
    (1 - z) ^ m) = ∑ m ∈ range (n + 1), ∑ j ∈ range (m + 1), (n.choose m : ℂ) * (m.choose j : ℂ) *
    (-1 : ℂ) ^ j * z ^ j * (pochC (n - m)).eval b * (pochC m).eval a := by
    refine sum_congr rfl fun m _ ↦ ?_
    have hp : (1 - z) ^ m = ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j * z ^ j * (m.choose j : ℂ) := by
      rw [show (1 - z : ℂ) = -z + 1 by ring, add_pow]
      exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, neg_eq_neg_one_mul z, mul_pow]
    rw [hp, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hex, sum_tri]; refine sum_congr rfl fun j _ ↦ ?_
  have hin : (∑ r ∈ range (n - j + 1), (n.choose (j + r) : ℂ) * ((j + r).choose j : ℂ) * (-1 : ℂ)
    ^ j * z ^ j * (pochC (n - (j + r))).eval b * (pochC (j + r)).eval a) = (n.choose j : ℂ) * (-1
    : ℂ) ^ j * z ^ j * (pochC j).eval a * ∑ r ∈ range (n - j + 1), ((n - j).choose r : ℂ) * (pochC
    r).eval (a + (j : ℂ)) * (pochC (n - j - r)).eval b := by
    rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
    have hch : (n.choose (j + r) : ℂ) * ((j + r).choose j : ℂ) = (n.choose j : ℂ) * ((n -
      j).choose r : ℂ) := by
      exact_mod_cast (by rw [Nat.choose_mul (Nat.le_add_right j r), Nat.add_sub_cancel_left])
    rw [TauCeti.ascPochhammer_add_eval a j r, show n - (j + r) = n - j - r by omega]
    linear_combination (-1 : ℂ) ^ j * z ^ j * (pochC (n - j - r)).eval b * (pochC j).eval a *
      (pochC r).eval (a + (j : ℂ)) * hch
  rw [hin, ← ascPochhammer_eval_add_eq_sum (a + (j : ℂ)) b (n - j), show a + (j : ℂ) + b = 2 * lam
    + (j : ℂ) by dsimp only [a, b]; ring]; dsimp only [a, z]; ring

/-- Compatibility alias for `Polynomial.meixnerPollaczek`. -/
@[expose] def meixnerPollaczekPoly (lam phi : ℂ) (n : ℕ) : ℂ[X] :=
  meixnerPollaczek lam phi n

/-- Definitional expansion of `Polynomial.meixnerPollaczekPoly`. -/
theorem meixnerPollaczekPoly_def (lam phi : ℂ) (n : ℕ) : meixnerPollaczekPoly lam phi n = C
    (Complex.exp (I * (n : ℂ) * phi) / (n ! : ℂ)) * ∑ k ∈ range (n + 1), C ((n.choose k : ℂ) * (-1
    : ℂ) ^ k * (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) * (1 - Complex.exp (-2 * I *
    phi)) ^ k) * (ascPochhammer ℂ k).comp (C lam + C I * X) :=
  meixnerPollaczek_def lam phi n

/-- The degree-`0` Meixner–Pollaczek polynomial is `1`. -/
@[simp, grind =] theorem meixnerPollaczekPoly_zero (lam phi : ℂ) :
    meixnerPollaczekPoly lam phi 0 = 1 :=
  meixnerPollaczek_zero lam phi

/-- The degree-`1` Meixner–Pollaczek polynomial is `2 λ cos phi + 2 sin phi · X`. -/
theorem meixnerPollaczekPoly_one (lam phi : ℂ) : meixnerPollaczekPoly lam phi 1 = C (2 * lam *
    Complex.cos phi) + C (2 * Complex.sin phi) * X :=
  meixnerPollaczek_one lam phi

/-- The degree of `meixnerPollaczekPoly lam phi n` is at most `n`. -/
theorem degree_meixnerPollaczekPoly_le (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczekPoly lam phi n).degree ≤ n :=
  degree_meixnerPollaczek_le lam phi n

/-- The `natDegree` of `meixnerPollaczekPoly lam phi n` is at most `n`. -/
theorem natDegree_meixnerPollaczekPoly_le (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczekPoly lam phi n).natDegree ≤ n :=
  natDegree_meixnerPollaczek_le lam phi n

/-- The `X ^ n`-coefficient of `meixnerPollaczekPoly lam phi n` is `(2 * sin phi) ^ n / n!`. -/
theorem coeff_meixnerPollaczekPoly_self (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczekPoly lam phi n).coeff n = (2 * Complex.sin phi) ^ n / (n ! : ℂ) :=
  coeff_meixnerPollaczek_self lam phi n

/-- When `Complex.sin phi ≠ 0`, `meixnerPollaczekPoly lam phi n` has exact degree `n`. -/
theorem degree_meixnerPollaczekPoly (lam : ℂ) {phi : ℂ} (n : ℕ) (hphi : Complex.sin phi ≠ 0) :
    (meixnerPollaczekPoly lam phi n).degree = n :=
  degree_meixnerPollaczek lam hphi n

/-- When `Complex.sin phi ≠ 0`, `meixnerPollaczekPoly lam phi n` has exact `natDegree` `n`. -/
theorem natDegree_meixnerPollaczekPoly (lam : ℂ) {phi : ℂ} (n : ℕ) (hphi : Complex.sin phi ≠ 0) :
    (meixnerPollaczekPoly lam phi n).natDegree = n :=
  natDegree_meixnerPollaczek lam hphi n

/-- When `Complex.sin phi ≠ 0`, the leading coefficient of `meixnerPollaczekPoly lam phi n` is `(2
* sin phi) ^ n / n!`. -/
theorem leadingCoeff_meixnerPollaczekPoly (lam : ℂ) {phi : ℂ} (n : ℕ) (hphi : Complex.sin phi ≠ 0)
    : (meixnerPollaczekPoly lam phi n).leadingCoeff = (2 * Complex.sin phi) ^ n / (n ! : ℂ) :=
  leadingCoeff_meixnerPollaczek lam hphi n

/-- Pointwise evaluation formula for `meixnerPollaczekPoly lam phi n`. -/
theorem eval_meixnerPollaczekPoly (lam phi x : ℂ) (n : ℕ) : (meixnerPollaczekPoly lam phi n).eval
    x = (Complex.exp (I * (n : ℂ) * phi) / (n ! : ℂ)) * ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
    (-1 : ℂ) ^ k * (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) * (1 - Complex.exp (-2 * I *
    phi)) ^ k * (ascPochhammer ℂ k).eval (lam + I * x) :=
  eval_meixnerPollaczek lam phi x n

/-- Terminating `₂F₁` representation of `meixnerPollaczekPoly` when `(2 * lam)_n ≠ 0`. -/
theorem eval_meixnerPollaczekPoly_eq_terminatingGeneralized {lam : ℂ} (phi x : ℂ) {n : ℕ} (h2lam :
    (ascPochhammer ℂ n).eval (2 * lam) ≠ 0) : (meixnerPollaczekPoly lam phi n).eval x =
    (ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ) * Complex.exp (I * (n : ℂ) * phi) *
    Hypergeometric.terminatingGeneralized n ![-(n : ℂ), lam + I * x] ![2 * lam] (1 - Complex.exp
    (-2 * I * phi)) :=
  eval_meixnerPollaczek_eq_terminatingGeneralized lam phi x n h2lam

/-- Full `Hypergeometric.generalized` `₂F₁` representation of `meixnerPollaczekPoly` whenever `(2
* lam)_n ≠ 0`. -/
theorem eval_meixnerPollaczekPoly_eq_generalized {lam : ℂ} (phi x : ℂ) {n : ℕ} (h2lam :
    (ascPochhammer ℂ n).eval (2 * lam) ≠ 0) : (meixnerPollaczekPoly lam phi n).eval x =
    (ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ) * Complex.exp (I * (n : ℂ) * phi) *
    Hypergeometric.generalized ![-(n : ℂ), lam + I * x] ![2 * lam] (1 - Complex.exp (-2 * I *
    phi)) :=
  eval_meixnerPollaczek_eq_generalized lam phi x n h2lam

/-- **Cauchy–binomial representation** of `meixnerPollaczekPoly` for all complex parameters. -/
theorem eval_meixnerPollaczekPoly_eq_sum_pochhammer (lam phi x : ℂ) (n : ℕ) :
    (meixnerPollaczekPoly lam phi n).eval x = ∑ k ∈ range (n + 1), (ascPochhammer ℂ k).eval (lam -
    I * x) / (k ! : ℂ) * ((ascPochhammer ℂ (n - k)).eval (lam + I * x) / ((n - k)! : ℂ)) *
    Complex.exp (I * phi * (2 * (k : ℂ) - (n : ℂ))) :=
  eval_meixnerPollaczek_eq_sum_pochhammer lam phi x n

/-- For real parameters `lam phi x : ℝ`, `meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n` evaluated at
`(x : ℂ)` is invariant under complex conjugation. -/
theorem conj_eval_meixnerPollaczekPoly_ofReal (lam phi x : ℝ) (n : ℕ) : conj
    ((meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)) = (meixnerPollaczekPoly (lam : ℂ)
    (phi : ℂ) n).eval (x : ℂ) :=
  conj_eval_meixnerPollaczek lam phi x n

/-- For real `lam phi x : ℝ`, `(meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)` has zero
imaginary part. -/
@[simp] theorem im_eval_meixnerPollaczekPoly_ofReal (lam phi x : ℝ) (n : ℕ) :
    ((meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)).im = 0 :=
  im_eval_meixnerPollaczek_eq_zero lam phi x n

/-! ### Section 2: Generating Functions `(9.7.11)`, `(9.7.12)`, and `(9.7.13)` -/
/-- **Standard generating function** for `meixnerPollaczek` on `‖t‖ < 1`. -/
theorem hasSum_meixnerPollaczek_genFun (lam : ℂ) (phi : ℝ) (x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (meixnerPollaczek lam (phi : ℂ) n).eval x * t ^ n) ((1 - Complex.exp
    (I * (phi : ℂ)) * t) ^ (-lam + I * x) * (1 - Complex.exp (-I * (phi : ℂ)) * t) ^ (-lam - I *
    x)) := by
  have ht1 : ‖expC (I * (phi : ℂ)) * t‖ < 1 := by
    rwa [norm_mul, show I * (phi : ℂ) = (phi : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I,
      one_mul]
  have ht2 : ‖expC (-I * (phi : ℂ)) * t‖ < 1 := by
    rwa [norm_mul, show -I * (phi : ℂ) = ((-phi : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hf := hasSum_one_sub_neg (lam - I * x) ht1; have hg := hasSum_one_sub_neg (lam + I * x) ht2
  rw [show -(lam - I * x) = -lam + I * x by ring] at hf
  rw [show -(lam + I * x) = -lam - I * x by ring] at hg
  have hp := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr hf.summable)
    (summable_norm_iff.mpr hg.summable)
  rw [hf.tsum_eq, hg.tsum_eq] at hp; refine hp.congr_fun fun n ↦ ?_
  rw [eval_meixnerPollaczek_eq_sum_pochhammer, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have he : expC (I * (phi : ℂ)) ^ k * expC (-I * (phi : ℂ)) ^ (n - k) = expC (I * (phi : ℂ) * (2
    * (k : ℂ) - (n : ℂ))) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, Nat.cast_sub hkn]
    congr 1; ring
  rw [mul_pow, mul_pow, ← he, ← show t ^ k * t ^ (n - k) = t ^ n by
    rw [← pow_add, Nat.add_sub_of_le hkn]]; ring

/-- Compatibility wrapper for `hasSum_meixnerPollaczek_genFun` using `meixnerPollaczekPoly`. -/
theorem hasSum_meixnerPollaczekPoly_genFun (lam : ℂ) (phi : ℝ) (x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (meixnerPollaczekPoly lam (phi : ℂ) n).eval x * t ^ n) ((1 - Complex.exp
    (I * (phi : ℂ)) * t) ^ (-lam + I * x) * (1 - Complex.exp (-I * (phi : ℂ)) * t) ^ (-lam - I *
    x)) :=
  hasSum_meixnerPollaczek_genFun lam phi x ht

private lemma poch_ne_zero {u : ℂ} (hu : ∀ k : ℕ, u + (k : ℂ) ≠ 0) (m : ℕ) :
    (pochC m).eval u ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
  exact hu k (by linear_combination hk)

/-- **Confluent hypergeometric generating function** for `meixnerPollaczek` whenever `2 * lam
+ k ≠ 0` (`∀ k : ℕ`). -/
theorem hasSum_meixnerPollaczek_confluent_genFun {lam : ℂ} (phi : ℝ) (x t : ℂ) (h2lam : ∀ k :
    ℕ, 2 * lam + (k : ℂ) ≠ 0) : HasSum (fun n : ℕ ↦ (meixnerPollaczek lam (phi : ℂ) n).eval x
    / ((ascPochhammer ℂ n).eval (2 * lam) * Complex.exp (I * (n : ℂ) * (phi : ℂ))) * t ^ n)
    (Complex.exp t * Complex.kummerM (lam + I * x) (2 * lam) ((Complex.exp (-2 * I * (phi : ℂ)) -
    1) * t)) := by
  let z : ℂ := (expC (-2 * I * (phi : ℂ)) - 1) * t
  have hf : HasSum (fun m : ℕ ↦ t ^ m / (m ! : ℂ)) (expC t) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) t).hasSum
  have hg := Complex.hasSum_kummerM (lam + I * x) h2lam z
  have hp := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr hg.summable)
    (summable_norm_iff.mpr hf.summable)
  rw [hg.tsum_eq, hf.tsum_eq, mul_comm (Complex.kummerM _ _ _)] at hp
  refine hp.congr_fun fun n ↦ ?_; rw [eval_meixnerPollaczek]
  have h2ne := poch_ne_zero h2lam
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpr : ∀ S : ℂ, (expC (I * (n : ℂ) * (phi : ℂ)) / (n ! : ℂ) * S) / ((pochC n).eval (2 * lam)
    * expC (I * (n : ℂ) * (phi : ℂ))) * t ^ n = S / ((n ! : ℂ) * (pochC n).eval (2 * lam)) * t ^ n
    := fun S ↦ by
    have hcn := h2ne n; have hex := Complex.exp_ne_zero (I * (n : ℂ) * (phi : ℂ))
    field_simp [hex, hnf, hcn]
  rw [hpr, sum_div, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hs : (pochC k).eval (2 * lam) * (pochC (n - k)).eval (2 * lam + (k : ℂ)) =
      (pochC n).eval (2 * lam) := by
    have h := TauCeti.ascPochhammer_add_eval (2 * lam) k (n - k)
    rwa [Nat.add_sub_of_le hkn, eq_comm] at h
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hck := h2ne k; have hcnk := right_ne_zero_of_mul (hs.symm ▸ h2ne n)
  have hz : z ^ k = (-1 : ℂ) ^ k * (1 - expC (-2 * I * (phi : ℂ))) ^ k * t ^ k := by
    dsimp only [z]; rw [show expC (-2 * I * (phi : ℂ)) - 1 = (-1 : ℂ) * (1 - expC (-2 * I * (phi :
      ℂ))) by ring, mul_pow, mul_pow]
  rw [hz, choose_div hkn, ← hs, ← show t ^ k * t ^ (n - k) = t ^ n by
    rw [← pow_add, Nat.add_sub_of_le hkn]]; field_simp [hnf, hkf, hnkf, hck, hcnk]

/-- Compatibility wrapper for `hasSum_meixnerPollaczek_confluent_genFun` using
`meixnerPollaczekPoly`. -/
theorem hasSum_meixnerPollaczekPoly_confluent_genFun {lam : ℂ} (phi : ℝ) (x t : ℂ) (h2lam : ∀ k :
    ℕ, 2 * lam + (k : ℂ) ≠ 0) : HasSum (fun n : ℕ ↦ (meixnerPollaczekPoly lam (phi : ℂ) n).eval x
    / ((ascPochhammer ℂ n).eval (2 * lam) * Complex.exp (I * (n : ℂ) * (phi : ℂ))) * t ^ n)
    (Complex.exp t * Complex.kummerM (lam + I * x) (2 * lam) ((Complex.exp (-2 * I * (phi : ℂ)) -
    1) * t)) :=
  hasSum_meixnerPollaczek_confluent_genFun phi x t h2lam

private lemma norm_one_sub_exp_le (phi : ℝ) : ‖1 - expC (-2 * I * (phi : ℂ))‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by
    rw [norm_one, show -2 * I * (phi : ℂ) = ((-2 * phi : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]; norm_num)

private lemma summable_mp_hg_double {lam : ℂ} (γ x : ℂ) (phi : ℝ) {t : ℂ} (ht : ‖t‖ < 1 / 4)
    (h2lam : ∀ k : ℕ, 2 * lam + (k : ℂ) ≠ 0) : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖(pochC
    n).eval γ / ((pochC k).eval (2 * lam) * (k ! : ℂ) * ((n - k)! : ℂ)) * (-1 : ℂ) ^ k * (1 - expC
    (-2 * I * (phi : ℂ))) ^ k * (pochC k).eval (lam + I * x) * t ^ n‖) := by
  have hv : Summable (fun k : ℕ ↦ ‖(pochC k).eval (lam + I * x) / (pochC k).eval (2 * lam)‖ * (3 /
    4 : ℝ) ^ k) := ((ordinaryHypergeometricSeries ℂ (lam + I * x) 1 (2 * lam)).summable_norm_apply
    (x := (3 / 4 : ℂ)) (Metric.eball_subset_eball
    (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ _ 1 _) (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right]
          exact ENNReal.ofReal_lt_one.mpr (by norm_num)))).congr fun k ↦ by
      have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, show ‖(3 / 4 :
        ℂ)‖ = (3 / 4 : ℝ) by norm_num]
      congr 1; simp only [ascPochhammer_eval_one]; congr 1; field_simp [hkf]
  let M : ℝ := ∑' k : ℕ, ‖(pochC k).eval (lam + I * x) / (pochC k).eval (2 * lam)‖ *
    (3 / 4 : ℝ) ^ k
  let ρ : ℝ := (11 / 3 : ℝ) * ‖t‖; have hρ : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; dsimp only [ρ]
    linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_iff.mpr (hasSum_one_sub_neg γ hρ).summable).mul_left M)
  have hle : (∑ k ∈ range (n + 1), ‖(pochC n).eval γ / ((pochC k).eval (2 * lam) * (k ! : ℂ) * ((n
    - k)! : ℂ)) * (-1 : ℂ) ^ k * (1 - expC (-2 * I * (phi : ℂ))) ^ k * (pochC k).eval (lam + I *
    x) * t ^ n‖) ≤ ∑ k ∈ range (n + 1), M * (‖(pochC n).eval γ‖ / (n ! : ℝ)) * ‖t‖ ^ n *
    ((n.choose k : ℝ) * (8 / 3 : ℝ) ^ k * (1 : ℝ) ^ (n - k)) := by
    refine sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_natCast]
    have h2p : 0 < ‖(pochC k).eval (2 * lam)‖ := norm_pos_iff.mpr (poch_ne_zero h2lam k)
    have hr : ‖(pochC n).eval γ‖ / (‖(pochC k).eval (2 * lam)‖ * (k ! : ℝ) * ((n - k)! : ℝ)) * ‖1
      - expC (-2 * I * (phi : ℂ))‖ ^ k * ‖(pochC k).eval (lam + I * x)‖ * ‖t‖ ^ n = (‖(pochC
      n).eval γ‖ * ‖t‖ ^ n * ((k ! : ℝ) * ((n - k)! : ℝ))⁻¹) * ((‖(pochC k).eval (lam + I * x)‖ /
      ‖(pochC k).eval (2 * lam)‖) * ‖1 - expC (-2 * I * (phi : ℂ))‖ ^ k) := by
      field_simp [h2p.ne']
    have hrat : ‖(pochC k).eval (lam + I * x)‖ / ‖(pochC k).eval (2 * lam)‖ ≤ M * (4 / 3 : ℝ) ^ k
      := by
      rw [← norm_div, show (4 / 3 : ℝ) ^ k = ((3 / 4 : ℝ) ^ k)⁻¹ by rw [← inv_pow]; norm_num]
      exact (le_mul_inv_iff₀ (by positivity)).mpr (hv.le_tsum k fun _ _ ↦ by positivity)
    have hpk : (‖(pochC k).eval (lam + I * x)‖ / ‖(pochC k).eval (2 * lam)‖) * ‖1 - expC (-2 * I *
      (phi : ℂ))‖ ^ k ≤ M * (8 / 3 : ℝ) ^ k := (mul_le_mul hrat (pow_le_pow_left₀ (norm_nonneg _)
      (norm_one_sub_exp_le phi) k) (by positivity) (mul_nonneg (tsum_nonneg fun _ ↦ by positivity)
      (by positivity))).trans_eq (by rw [mul_assoc, ← mul_pow]; norm_num)
    rw [hr, inv_fact_mul (K := ℝ) hkn]
    exact (mul_le_mul_of_nonneg_left hpk (by positivity)).trans_eq (by ring)
  refine hle.trans (le_of_eq ?_)
  rw [← mul_sum, show (∑ k ∈ range (n + 1), (n.choose k : ℝ) * (8 / 3 : ℝ) ^ k * (1 : ℝ) ^ (n -
    k)) = (11 / 3 : ℝ) ^ n by
      rw [show (11 / 3 : ℝ) = 8 / 3 + 1 by norm_num, add_pow]
      exact sum_congr rfl fun k _ ↦ by ring, norm_mul, norm_div, Complex.norm_natCast, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ρ by positivity)]
  dsimp only [ρ]; rw [mul_pow]; ring

private lemma hasSum_mp_hg_small {lam : ℂ} (γ x : ℂ) (phi : ℝ) {t : ℂ} (ht : ‖t‖ < 1 / 4) (h2lam :
    ∀ k : ℕ, 2 * lam + (k : ℂ) ≠ 0) : HasSum (fun n : ℕ ↦ (pochC n).eval γ / (pochC n).eval (2 *
    lam) * ((meixnerPollaczek lam (phi : ℂ) n).eval x / expC (I * (n : ℂ) * (phi : ℂ))) * t ^
    n) ((1 - t) ^ (-γ) * Hypergeometric.generalizedSlit ![γ, lam + I * x] ![2 * lam] ((1 - expC
    (-2 * I * (phi : ℂ))) * t / (t - 1))) := by
  let α : ℂ := 1 - expC (-2 * I * (phi : ℂ)); let w : ℂ := α * t / (t - 1)
  let a : ℕ → ℕ → ℂ := fun n k ↦ (pochC n).eval γ / ((pochC k).eval (2 * lam) * (k ! : ℂ) * ((n -
    k)! : ℂ)) * (-1 : ℂ) ^ k * α ^ k * (pochC k).eval (lam + I * x) * t ^ n
  have ha := summable_mp_hg_double γ x phi ht h2lam
  have hrow : ∀ n : ℕ, ∑ k ∈ range (n + 1), a n k = (pochC n).eval γ / (pochC n).eval (2 * lam) *
    ((meixnerPollaczek lam (phi : ℂ) n).eval x / expC (I * (n : ℂ) * (phi : ℂ))) * t ^ n :=
    fun n ↦ by
    have h2ne := poch_ne_zero h2lam
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [eval_meixnerPollaczek]
    have hpr : ∀ S : ℂ, (pochC n).eval γ / (pochC n).eval (2 * lam) * ((expC (I * (n : ℂ) *
        (phi : ℂ)) / (n ! : ℂ) * S) / expC (I * (n : ℂ) * (phi : ℂ))) * t ^ n = (pochC n).eval γ /
        ((pochC n).eval (2 * lam) * (n ! : ℂ)) * S * t ^ n := fun S ↦ by
      have hcn := h2ne n; have hex := Complex.exp_ne_zero (I * (n : ℂ) * (phi : ℂ))
      field_simp [hex, hnf, hcn]
    rw [hpr, mul_sum, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hs : (pochC k).eval (2 * lam) * (pochC (n - k)).eval (2 * lam + (k : ℂ)) =
        (pochC n).eval (2 * lam) := by
      have h := TauCeti.ascPochhammer_add_eval (2 * lam) k (n - k)
      rwa [Nat.add_sub_of_le hkn, eq_comm] at h
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hck := h2ne k; have hcnk := right_ne_zero_of_mul (hs.symm ▸ h2ne n)
    dsimp only [a, α]; rw [choose_div hkn, ← hs]; field_simp [hnf, hkf, hnkf, hck, hcnk]
  have ht1 : ‖t‖ < 1 := by linarith
  have h1t : 1 - t ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h |>.symm, norm_one] at ht1; linarith
  have hw : ‖w‖ < 1 := by
    have hd : 3 / 4 < ‖t - 1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) t; rw [norm_one, norm_sub_rev] at htri; linarith
    dsimp only [w]; rw [norm_div, norm_mul, div_lt_one (by linarith)]
    exact (mul_le_mul (norm_one_sub_exp_le phi) ht.le (norm_nonneg _) (by positivity)).trans_lt
      (by linarith)
  have hbp : ∀ j : Fin 1, ∀ m : ℕ, (![2 * lam] : Fin 1 → ℂ) j + (m : ℂ) ≠ 0 := fun j m ↦ by
    fin_cases j; exact h2lam m
  have hcol : ∀ k : ℕ, ∑' m : ℕ, a (k + m) k = (1 - t) ^ (-γ) * Hypergeometric.generalizedCoeff
    ![γ, lam + I * x] ![2 * lam] w k := fun k ↦ by
    have hm : (fun m : ℕ ↦ a (k + m) k) = fun m : ℕ ↦ ((pochC k).eval γ * (pochC k).eval (lam + I
      * x) / ((k ! : ℂ) * (pochC k).eval (2 * lam)) * (-1 : ℂ) ^ k * α ^ k * t ^ k) * ((pochC
      m).eval (γ + (k : ℂ)) / (m ! : ℂ) * t ^ m) := by
      ext m; dsimp only [a]
      rw [Nat.add_sub_cancel_left, TauCeti.ascPochhammer_add_eval γ k m, pow_add]; ring
    rw [hm, tsum_mul_left, (hasSum_one_sub_neg (γ + (k : ℂ)) ht1).tsum_eq]
    have hcp : (1 - t) ^ (-(γ + (k : ℂ))) = (1 - t) ^ (-γ) * ((1 - t) ^ k)⁻¹ := by
      rw [show -(γ + (k : ℂ)) = -γ + -(k : ℂ) by ring, Complex.cpow_add _ _ h1t]
      congr 1; rw [Complex.cpow_neg, Complex.cpow_natCast]
    have hwp : w ^ k = (-1 : ℂ) ^ k * α ^ k * t ^ k * ((1 - t) ^ k)⁻¹ := by
      dsimp only [w]; rw [show t - 1 = -(1 - t) by ring, div_neg, neg_eq_neg_one_mul, mul_pow,
        div_pow, mul_pow, div_eq_mul_inv]; ring
    rw [hcp, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hwp]; ring
  have hhs := (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
    norm_sum_le _ _) ha)).hasSum
  rw [(MeasureTheory.tsum_sum_range_eq_tsum_add ha).2.2, tsum_congr hcol, tsum_mul_left, ←
    Hypergeometric.generalized_def,
    ← Hypergeometric.generalizedSlit_eq_generalized _ hbp hw] at hhs
  exact hhs.congr_fun fun n ↦ (hrow n).symm

/-- **Gauss hypergeometric generating function** for `meixnerPollaczek` on `‖t‖ < 1` for `phi :
ℝ` and `2 * lam + k ≠ 0` (`∀ k : ℕ`). -/
theorem hasSum_meixnerPollaczek_hypergeometric_genFun {lam : ℂ} (γ x : ℂ) (phi : ℝ) {t : ℂ}
    (ht : ‖t‖ < 1) (h2lam : ∀ k : ℕ, 2 * lam + (k : ℂ) ≠ 0) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval γ / (ascPochhammer ℂ n).eval (2 * lam) *
    ((meixnerPollaczek lam (phi : ℂ) n).eval x / Complex.exp (I * (n : ℂ) * (phi : ℂ))) * t ^
    n) ((1 - t) ^ (-γ) * Hypergeometric.generalizedSlit ![γ, lam + I * x] ![2 * lam] ((1 -
    Complex.exp (-2 * I * (phi : ℂ))) * t / (t - 1))) := by
  let F : ℂ → ℂ := fun z ↦ (1 - z) ^ (-γ) * Hypergeometric.generalizedSlit ![γ, lam + I * x] ![2 *
    lam] ((1 - expC (-2 * I * (phi : ℂ))) * z / (z - 1))
  let c : ℕ → ℂ := fun n ↦ (pochC n).eval γ / (pochC n).eval (2 * lam) * ((meixnerPollaczek
    lam (phi : ℂ) n).eval x / expC (I * (n : ℂ) * (phi : ℂ)))
  have hbp : ∀ j : Fin 1, ∀ m : ℕ, (![2 * lam] : Fin 1 → ℂ) j + (m : ℂ) ≠ 0 := fun j m ↦ by
    fin_cases j; exact h2lam m
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz1 : z - 1 ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h, norm_one] at hz; linarith
    have hslit : 1 - z ∈ Complex.slitPlane := by
      simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz)
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - u) ^ (-γ)) z := ((differentiableAt_const (1 :
      ℂ)).sub differentiableAt_id).cpow (differentiableAt_const (-γ)) hslit
    have hdm : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - expC (-2 * I * (phi : ℂ))) * u / (u - 1)) z :=
      ((differentiableAt_const _).mul differentiableAt_id).div (differentiableAt_id.sub
      (differentiableAt_const (1 : ℂ))) hz1
    have hd2 := (Hypergeometric.analyticOnNhd_generalizedSlit ![γ, lam + I * x] hbp _
      (Hypergeometric.one_sub_cexp_mul_div_sub_one_mem_cutPlane phi hz)).differentiableAt.comp z
      hdm
    exact (hd1.mul hd2).differentiableWithinAt
  let R : NNReal := ⟨(‖t‖ + 1) / 2, by positivity⟩
  have hRp : (0 : NNReal) < R := by exact_mod_cast (show (0 : ℝ) < (‖t‖ + 1) / 2 by positivity)
  have hc := (hdiff.mono fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; change ‖z‖ ≤ (‖t‖ + 1) / 2 at hz; linarith
    : DifferentiableOn ℂ F (Metric.closedBall 0 R)).hasFPowerSeriesOnBall hRp
  rw [hc.hasFPowerSeriesAt.eq_formalMultilinearSeries (hasFPowerSeries_of_ball (f := F) (c := c)
    (δ := 1 / 4) (by norm_num) fun z hz ↦ hasSum_mp_hg_small γ x phi hz h2lam).hasFPowerSeriesAt]
    at hc
  have htm : t ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (show ‖t‖ < (‖t‖ + 1) / 2 by
      linarith)
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hc.hasSum
    htm

/-- Compatibility wrapper for `hasSum_meixnerPollaczek_hypergeometric_genFun` using
`meixnerPollaczekPoly`. -/
theorem hasSum_meixnerPollaczekPoly_hypergeometric_genFun {lam : ℂ} (γ x : ℂ) (phi : ℝ) {t : ℂ}
    (ht : ‖t‖ < 1) (h2lam : ∀ k : ℕ, 2 * lam + (k : ℂ) ≠ 0) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval γ / (ascPochhammer ℂ n).eval (2 * lam) *
    ((meixnerPollaczekPoly lam (phi : ℂ) n).eval x / Complex.exp (I * (n : ℂ) * (phi : ℂ))) * t ^
    n) ((1 - t) ^ (-γ) * Hypergeometric.generalizedSlit ![γ, lam + I * x] ![2 * lam] ((1 -
    Complex.exp (-2 * I * (phi : ℂ))) * t / (t - 1))) :=
  hasSum_meixnerPollaczek_hypergeometric_genFun γ x phi ht h2lam

/-! ### Section 3: Weight, Exponential Moments, and the Cauchy–Meixner–Pollaczek Integral -/
/-- The Meixner–Pollaczek orthogonality weight on `ℝ`: `w(x; lam, phi) = exp ((2 * phi - π) * x) *
‖Γ(lam + i x)‖ ^ 2`. -/
def meixnerPollaczekWeight (lam phi x : ℝ) : ℝ :=
  Real.exp ((2 * phi - Real.pi) * x) * ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2

/-- Unapplied definitional expansion of `Polynomial.meixnerPollaczekWeight`. -/
theorem meixnerPollaczekWeight_def (lam phi : ℝ) : meixnerPollaczekWeight lam phi = fun x ↦
    Real.exp ((2 * phi - Real.pi) * x) * ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 := by rfl

/-- Pointwise evaluation of `Polynomial.meixnerPollaczekWeight`. -/
@[simp, grind =] theorem meixnerPollaczekWeight_apply (lam phi x : ℝ) : meixnerPollaczekWeight
    lam phi x = Real.exp ((2 * phi - Real.pi) * x) * ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2
    := by rfl

/-- `meixnerPollaczekWeight` is nonnegative everywhere on `ℝ`. -/
theorem meixnerPollaczekWeight_nonneg (lam phi x : ℝ) : 0 ≤ meixnerPollaczekWeight lam phi x := by
  rw [meixnerPollaczekWeight_apply]; positivity

/-- When `0 < lam`, `meixnerPollaczekWeight lam phi x` is positive for all `phi x : ℝ`. -/
theorem meixnerPollaczekWeight_pos {lam : ℝ} (hlam : 0 < lam) (phi x : ℝ) : 0 <
    meixnerPollaczekWeight lam phi x := by
  rw [meixnerPollaczekWeight_apply]; exact mul_pos (Real.exp_pos _)
    (sq_pos_of_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [hlam]))))

/-- When `0 < lam`, `meixnerPollaczekWeight lam phi` is continuous on `ℝ`. -/
theorem continuous_meixnerPollaczekWeight {lam : ℝ} (hlam : 0 < lam) (phi : ℝ) : Continuous
    (meixnerPollaczekWeight lam phi) := by
  rw [meixnerPollaczekWeight_def]
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_iff_continuousAt.mpr fun x ↦ ?_).norm.pow 2)
  have hne : ∀ m : ℕ, (lam : ℂ) + I * (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ContinuousAt.comp (Complex.differentiableAt_Gamma _ hne).continuousAt
    (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))

private lemma pow_abs_le_exp {a : ℝ} (ha : 0 < a) (k : ℕ) (x : ℝ) : |x| ^ k ≤ ((k ! : ℝ) / a ^ k)
    * expR (a * |x|) := by
  have hp := Real.pow_div_factorial_le_exp (x := a * |x|) (by positivity) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hp
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < a ^ k)]; linarith

private lemma abs_two_sub_pi_lt {phi : ℝ} (hphi : phi ∈ Set.Ioo 0 π) : |2 * phi - π| < π :=
  abs_lt.mpr ⟨by linarith [hphi.1], by linarith [hphi.2]⟩

/-- **Exponential moment integrability** of `meixnerPollaczekWeight` for `0 < lam` and
`c < π - |2 * phi - π|`. -/
theorem integrable_exp_abs_mul_meixnerPollaczekWeight {lam phi c : ℝ} (hlam : 0 < lam)
    (hc : c < Real.pi - |2 * phi - Real.pi|) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|) * meixnerPollaczekWeight lam phi x) := by
  let g : ℝ → ℝ := fun x ↦ expR (c * |x|) * meixnerPollaczekWeight lam phi x
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
    (continuous_meixnerPollaczekWeight hlam phi)
  let η : ℝ := π - |2 * phi - π| - c; have hη : 0 < η := sub_pos.mpr hc
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Complex.exists_vertical_Gamma_bounds lam
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * lam - 1); let K : ℝ := c₂ ^ 2 * ((N ! : ℝ) / (η / 2) ^ N)
  have htail : ∀ x : ℝ, 1 ≤ |x| → g x ≤ K * expR (-(η / 2) * |x|) := fun x hx ↦ by
    have hΓ := (hbd x hx).2; rw [mul_comm (x : ℂ) I] at hΓ
    have hΓ2 : ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 ≤ c₂ ^ 2 * |x| ^ (2 * lam - 1) * expR
      (-π * |x|) := by
      have hrp : (|x| ^ (lam - 1 / 2)) ^ 2 = |x| ^ (2 * lam - 1) := by
        rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (lt_of_lt_of_le one_pos hx).le]
        congr 1; push_cast; ring
      have he2 : expR (-π * |x| / 2) ^ 2 = expR (-π * |x|) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) hΓ 2).trans_eq (by rw [mul_pow, mul_pow, hrp, he2])
    have hrN : |x| ^ (2 * lam - 1) ≤ ((N ! : ℝ) / (η / 2) ^ N) * expR ((η / 2) * |x|) :=
      ((Real.rpow_le_rpow_of_exponent_le hx hN).trans_eq (Real.rpow_natCast |x| N)).trans
      (pow_abs_le_exp (by positivity) N x)
    have hφ : expR ((2 * phi - π) * x) ≤ expR (|2 * phi - π| * |x|) := Real.exp_le_exp.mpr
      ((le_abs_self _).trans_eq (abs_mul _ _))
    dsimp only [g]; rw [meixnerPollaczekWeight_apply]
    calc expR (c * |x|) * (expR ((2 * phi - π) * x) * ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^
      2) ≤ expR (c * |x|) * (expR (|2 * phi - π| * |x|) * (c₂ ^ 2 * (((N ! : ℝ) / (η / 2) ^ N) *
      expR ((η / 2) * |x|)) * expR (-π * |x|))) := by gcongr; exact hΓ2.trans (by gcongr)
      _ = K * expR (-(η / 2) * |x|) := by
          dsimp only [K, η]; have he : expR (c * |x|) * expR (|2 * phi - π| * |x|) *
            expR ((π - |2 * phi - π| - c) / 2 * |x|) * expR (-π * |x|) =
            expR (-((π - |2 * phi - π| - c) / 2) * |x|) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← he]; ring
  have hexp : Integrable (fun x : ℝ ↦ expR (-(η / 2) * |x|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨(integrableOn_exp_mul_Iic (by positivity : 0 < η / 2) 0).congr_fun (fun x hx ↦ ?_)
      measurableSet_Iic, (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < η / 2))
      0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi⟩
    · rw [Set.mem_Iic] at hx; rw [abs_of_nonpos hx]; ring_nf
    · rw [Set.mem_Ioi] at hx; rw [abs_of_pos hx]
  have hmaj : Integrable (fun x : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator g x + K * expR (-(η / 2) *
    |x|)) := ((hgc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
    measurableSet_Icc).add (hexp.const_mul K)
  refine hmaj.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (meixnerPollaczekWeight_nonneg _ _ _))]
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    linarith [mul_nonneg (show 0 ≤ K by positivity) (Real.exp_pos (-(η / 2) * |x|)).le]
  · rw [Set.indicator_of_notMem hx, zero_add]; refine htail x ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- `meixnerPollaczekWeight lam phi` is integrable on `ℝ` for `0 < lam` and `phi ∈ (0, π)`. -/
theorem integrable_meixnerPollaczekWeight {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0
    Real.pi) : Integrable (meixnerPollaczekWeight lam phi) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    integrable_exp_abs_mul_meixnerPollaczekWeight (c := 0) hlam
      (sub_pos.mpr (abs_two_sub_pi_lt hphi))

/-- Every complex polynomial `p : ℂ[X]` is integrable against `meixnerPollaczekWeight lam phi` on
`ℝ` whenever `0 < lam` and `phi ∈ (0, π)`. -/
theorem integrable_poly_mul_meixnerPollaczekWeight {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈
    Set.Ioo 0 Real.pi) (p : ℂ[X]) : Integrable (fun x : ℝ ↦ p.eval (x : ℂ) *
    (meixnerPollaczekWeight lam phi x : ℂ)) := by
  let δ : ℝ := (π - |2 * phi - π|) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr (abs_two_sub_pi_lt hphi)) two_pos
  have hexp := integrable_exp_abs_mul_meixnerPollaczekWeight (lam := lam) (phi := phi) (c := δ)
    hlam (by have hp := sub_pos.mpr (abs_two_sub_pi_lt hphi); dsimp only [δ]; linarith)
  have ht : ∀ k : ℕ, Integrable (fun x : ℝ ↦ p.coeff k * (x : ℂ) ^ k * (meixnerPollaczekWeight lam
    phi x : ℂ)) := fun k ↦ by
    refine (hexp.const_mul (‖p.coeff k‖ * ((k ! : ℝ) / δ ^ k))).mono' (((continuous_const.mul
      (Complex.continuous_ofReal.pow k)).mul (Complex.continuous_ofReal.comp
      (continuous_meixnerPollaczekWeight hlam phi))).aestronglyMeasurable) (Eventually.of_forall
      fun x ↦ ?_)
    have hw := meixnerPollaczekWeight_nonneg lam phi x
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_abs_le_exp hδ k x)
      (norm_nonneg _)) hw).trans_eq (by ring)
  have hs : ∀ m : ℕ, Integrable (fun x : ℝ ↦ ∑ k ∈ range m, p.coeff k * (x : ℂ) ^ k *
    (meixnerPollaczekWeight lam phi x : ℂ)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => exact (ih.add (ht m)).congr (Eventually.of_forall fun x ↦ by
        simp [sum_range_succ])
  exact (hs (p.natDegree + 1)).congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [eval_eq_sum_range, sum_mul])

private lemma fourier_cosh_pow {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : Integrable (fun y : ℝ ↦ (2 *
    Real.cosh (y / 2)) ^ (-2 * lam)) ∧ ∫ y : ℝ, expC (I * (x : ℂ) * (y : ℂ)) * (((2 * Real.cosh (y
    / 2)) ^ (-2 * lam) : ℝ) : ℂ) = ((‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 / Real.Gamma (2
    * lam) : ℝ) : ℂ) := by
  let u : ℂ := (lam : ℂ) + I * (x : ℂ); let v : ℂ := (lam : ℂ) - I * (x : ℂ)
  have hu : 0 < u.re := by simp [u, hlam]
  have hv : 0 < v.re := by simp [v, hlam]
  have huv : u + v = 2 * (lam : ℂ) := by dsimp only [u, v]; ring
  have himg : expR '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  have hpull : ∀ y : ℝ, |expR y| • (((expR y : ℝ) : ℂ) ^ (u - 1) * (1 + ((expR y : ℝ) : ℂ)) ^ (-(u
    + v))) = expC (I * (x : ℂ) * (y : ℂ)) * (((2 * Real.cosh (y / 2)) ^ (-2 * lam) : ℝ) : ℂ) :=
    fun y ↦ by
    have hch : 2 * Real.cosh (y / 2) = expR (-y / 2) * (1 + expR y) := by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show -y / 2 + y = y / 2 by ring]
      ring_nf
    have hrp : (2 * Real.cosh (y / 2)) ^ (-2 * lam) = expR (lam * y) * (1 + expR y) ^ (-2 * lam)
      := by
      rw [hch, Real.mul_rpow (Real.exp_pos _).le (by positivity),
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 2; ring
    have h1 : ((expR y : ℝ) : ℂ) ^ (u - 1) = expC ((((lam - 1) * y : ℝ) : ℂ) + I * (x : ℂ) * (y :
      ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'), ←
        Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]; congr 1; dsimp only [u]; push_cast;
        ring
    have h2 : (1 + ((expR y : ℝ) : ℂ)) ^ (-(u + v)) = (((1 + expR y) ^ (-2 * lam) : ℝ) : ℂ) := by
      rw [huv, show (1 + ((expR y : ℝ) : ℂ)) = ((1 + expR y : ℝ) : ℂ) by push_cast; rfl, show -(2
        * (lam : ℂ)) = ((-2 * lam : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by
        positivity)]
    have hry : (((2 * Real.cosh (y / 2)) ^ (-2 * lam) : ℝ) : ℂ) = expC ((lam * y : ℝ) : ℂ) * (((1
      + expR y) ^ (-2 * lam) : ℝ) : ℂ) := by
      rw [hrp, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [abs_of_pos (Real.exp_pos y), Complex.real_smul, h1, h2, hry, Complex.ofReal_exp,
      Complex.exp_add, ← show expC (y : ℂ) * expC (((lam - 1) * y : ℝ) : ℂ) =
        expC ((lam * y : ℝ) : ℂ) by rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring_nf
  have hic : Integrable (fun y : ℝ ↦ expC (I * (x : ℂ) * (y : ℂ)) * (((2 * Real.cosh (y / 2)) ^
    (-2 * lam) : ℝ) : ℂ)) := by
    have hi := Complex.integrableOn_Ioi_cpow_mul_one_add_cpow hu hv
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ (fun y _ ↦
      (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn, integrableOn_univ] at hi
    exact hi.congr (Eventually.of_forall hpull)
  refine ⟨hic.norm.congr (Eventually.of_forall fun y ↦ by
    dsimp only; rw [norm_mul, show I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]), ?_⟩
  have hv' := Complex.integral_Ioi_cpow_mul_one_add_cpow hu hv
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun y _ ↦
    (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn,
    MeasureTheory.setIntegral_univ] at hv'
  have hlhs : (∫ y : ℝ, expC (I * (x : ℂ) * (y : ℂ)) * (((2 * Real.cosh (y / 2)) ^ (-2 * lam) : ℝ)
    : ℂ)) = Complex.betaIntegral u v := (integral_congr_ae (Eventually.of_forall fun y ↦ (hpull
    y).symm)).trans hv'
  rw [hlhs, Complex.betaIntegral_eq_Gamma_mul_div u v hu hv, huv,
    show v = conj u by dsimp only [u, v]; simp [sub_eq_add_neg], Complex.Gamma_conj,
    Complex.mul_conj', show (2 : ℂ) * (lam : ℂ) = ((2 * lam : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal]; push_cast; rfl

private lemma integral_fourier_norm_Gamma_real {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : ∫ x : ℝ, expC
    (-I * (x : ℂ) * (y : ℂ)) * ((‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) = ((2 * π
    * Real.Gamma (2 * lam) : ℝ) : ℂ) * (2 * Complex.cosh ((y : ℂ) / 2)) ^ (-(2 * (lam : ℂ))) := by
  let h : ℝ → ℂ := fun t ↦ (((2 * Real.cosh (t / 2)) ^ (-2 * lam) : ℝ) : ℂ)
  have hhc : Continuous h := Complex.continuous_ofReal.comp (((continuous_const.mul
    (Real.continuous_cosh.comp (continuous_id.div_const 2)))).rpow continuous_const fun t ↦ Or.inl
    (mul_pos two_pos (Real.cosh_pos _)).ne')
  have hFh : ∀ ξ : ℝ, 𝓕 h ξ = ((‖Complex.Gamma ((lam : ℂ) + I * ((-2 * π * ξ : ℝ) : ℂ))‖ ^ 2 /
    Real.Gamma (2 * lam) : ℝ) : ℂ) := fun ξ ↦ by
    rw [Real.fourier_eq']; exact (integral_congr_ae (Eventually.of_forall fun v ↦ by
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]; congr 2; push_cast; ring)).trans
      (fourier_cosh_pow hlam (-2 * π * ξ)).2
  have hFhi : Integrable (𝓕 h) := by
    have hw' : Integrable (fun x : ℝ ↦ ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2) :=
      (integrable_meixnerPollaczekWeight hlam (show π / 2 ∈ Set.Ioo 0 π from ⟨by positivity, by
      linarith [Real.pi_pos]⟩)).congr (Eventually.of_forall fun x ↦ by
          rw [meixnerPollaczekWeight_apply, show (2 * (π / 2) - π) * x = 0 by ring, Real.exp_zero,
            one_mul])
    exact (Complex.ofRealCLM.integrable_comp ((hw'.comp_mul_left' (mul_ne_zero
      (by norm_num : (-2 : ℝ) ≠ 0) Real.pi_ne_zero)).div_const (Real.Gamma (2 * lam)))).congr
      (Eventually.of_forall fun ξ ↦ (hFh ξ).symm)
  have hinv := congrFun (hhc.fourierInv_fourier_eq (Complex.ofRealCLM.integrable_comp
    (fourier_cosh_pow hlam 0).1) hFhi) y; rw [Real.fourierInv_eq'] at hinv
  have hchg := MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ ↦ expC (-I * (x : ℂ) * (y :
    ℂ)) * ((‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 / Real.Gamma (2 * lam) : ℝ) : ℂ)) (-2 *
    π)
  rw [abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos, Complex.real_smul] at hchg
  have hlhs : (∫ ξ : ℝ, expC (-I * ((-2 * π * ξ : ℝ) : ℂ) * (y : ℂ)) * ((‖Complex.Gamma ((lam : ℂ)
    + I * ((-2 * π * ξ : ℝ) : ℂ))‖ ^ 2 / Real.Gamma (2 * lam) : ℝ) : ℂ)) = h y :=
    (integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, hFh]; congr 2; push_cast; ring)).trans
        hinv
  have hpull : (∫ x : ℝ, expC (-I * (x : ℂ) * (y : ℂ)) * ((‖Complex.Gamma ((lam : ℂ) + I * (x :
    ℂ))‖ ^ 2 / Real.Gamma (2 * lam) : ℝ) : ℂ)) = (∫ x : ℝ, expC (-I * (x : ℂ) * (y : ℂ)) *
    ((‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) / (Real.Gamma (2 * lam) : ℂ) := by
    rw [← integral_div]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by push_cast; ring)
  have hy : h y = (2 * Complex.cosh ((y : ℂ) / 2)) ^ (-(2 * (lam : ℂ))) := by
    dsimp only [h]
    rw [show (2 : ℂ) * Complex.cosh ((y : ℂ) / 2) = ((2 * Real.cosh (y / 2) : ℝ) : ℂ) by
        rw [show ((y : ℂ) / 2) = ((y / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh]
        push_cast; rfl, show -(2 * (lam : ℂ)) = ((-2 * lam : ℝ) : ℂ) by push_cast; ring, ←
          Complex.ofReal_cpow (by positivity)]
  have hΓ : (Real.Gamma (2 * lam) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos
    (by positivity)).ne'
  rw [hlhs, hpull, hy, Complex.ofReal_inv] at hchg
  push_cast at hchg ⊢; field_simp [Real.pi_ne_zero, hΓ] at hchg ⊢; linear_combination -hchg

private lemma diffOn_norm_Gamma_fourier {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x : ℝ, expC (-I * (x : ℂ) * z) *
      ((‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) {z : ℂ | |z.im| < π} :=
  fun z₀ hz₀ ↦ by
  let w0 : ℝ → ℝ := fun x ↦ ‖Complex.Gamma ((lam : ℂ) + I * (x : ℂ))‖ ^ 2
  have hw0 : ∀ x : ℝ, w0 x = meixnerPollaczekWeight lam (π / 2) x := fun x ↦ by
    rw [meixnerPollaczekWeight_apply, show (2 * (π / 2) - π) * x = 0 by ring, Real.exp_zero,
      one_mul]
  have hw0c : Continuous w0 := _root_.funext hw0 ▸ continuous_meixnerPollaczekWeight hlam _
  have hpi2 : π - |2 * (π / 2) - π| = π := by
    rw [show 2 * (π / 2) - π = 0 by ring, abs_zero, sub_zero]
  have hz0 : |z₀.im| < π := hz₀
  let ε : ℝ := (π - |z₀.im|) / 3; have hε : 0 < ε := by dsimp only [ε]; linarith
  let bound : ℝ → ℝ := fun x ↦ ε⁻¹ * (expR ((|z₀.im| + 2 * ε) * |x|) * w0 x)
  have hcmp : |z₀.im| + 2 * ε < π - |2 * (π / 2) - π| := by rw [hpi2]; dsimp only [ε]; linarith
  have hbi : Integrable bound := ((integrable_exp_abs_mul_meixnerPollaczekWeight hlam
    hcmp).const_mul ε⁻¹).congr (Eventually.of_forall fun x ↦ by dsimp only [bound]; rw [hw0])
  let F : ℂ → ℝ → ℂ := fun z x ↦ expC (-I * (x : ℂ) * z) * (w0 x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z x ↦ (-I * (x : ℂ)) * expC (-I * (x : ℂ) * z) * (w0 x : ℂ)
  have hFm : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := Eventually.of_forall fun z ↦
    ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
    continuous_const)).mul (Complex.continuous_ofReal.comp hw0c)).aestronglyMeasurable
  have hFi : Integrable (F z₀) := by
    refine (integrable_exp_abs_mul_meixnerPollaczekWeight hlam (by rw [hpi2]; exact hz₀)).mono'
      hFm.self_of_nhds (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ w0 x), hw0]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (meixnerPollaczekWeight_nonneg _ _ _)
    rw [show (-I * (x : ℂ) * z₀).re = x * z₀.im by simp]
    exact (le_abs_self _).trans (by rw [abs_mul, mul_comm])
  have hF'm : AEStronglyMeasurable (F' z₀) volume := (((continuous_const.mul
    Complex.continuous_ofReal).mul (Complex.continuous_exp.comp ((continuous_const.mul
    Complex.continuous_ofReal).mul continuous_const))).mul (Complex.continuous_ofReal.comp
    hw0c)).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds z₀ hε) hFm hFi hF'm (Eventually.of_forall fun x z hz ↦ ?_) hbi
    (Eventually.of_forall fun x z _ ↦ ?_)
  · exact hd.2.differentiableAt.differentiableWithinAt
  · rw [Metric.mem_ball, Complex.dist_eq] at hz
    have him : |z.im| ≤ |z₀.im| + ε := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      have h2 : |z.im| - |z₀.im| ≤ |z.im - z₀.im| := abs_sub_abs_le_abs_sub _ _; linarith
    have hxl : |x| ≤ ε⁻¹ * expR (ε * |x|) := (le_inv_mul_iff₀ hε).mpr (by
      linarith [Real.add_one_le_exp (ε * |x|)])
    have hez : ‖expC (-I * (x : ℂ) * z)‖ ≤ expR ((|z₀.im| + ε) * |x|) := by
      rw [Complex.norm_exp, show (-I * (x : ℂ) * z).re = x * z.im by simp]
      exact Real.exp_le_exp.mpr (((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])).trans
        (mul_le_mul_of_nonneg_right him (abs_nonneg x)))
    dsimp only [F']; rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      positivity : 0 ≤ w0 x)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hxl hez (norm_nonneg _) (by positivity)) (by
      positivity)).trans_eq (by
        dsimp only [bound]; rw [mul_assoc ε⁻¹, ← Real.exp_add,
          show ε * |x| + (|z₀.im| + ε) * |x| = (|z₀.im| + 2 * ε) * |x| by ring]; ring)
  · dsimp only [F, F']; simpa only [id_eq, mul_one, mul_comm (expC _) (-I * (x : ℂ)),
      mul_assoc] using
      (((hasDerivAt_id z).const_mul (-I * (x : ℂ))).cexp).mul_const (w0 x : ℂ)

/-- **Cauchy–Meixner–Pollaczek total mass integral**: for `0 < lam` and `phi ∈ (0, π)`, `∫ x : ℝ,
meixnerPollaczekWeight lam phi x = 2 * π * Γ(2 * lam) / (2 * sin phi) ^ (2 * lam)`. -/
theorem integral_meixnerPollaczekWeight {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0
    Real.pi) : ∫ x : ℝ, meixnerPollaczekWeight lam phi x = 2 * Real.pi * Real.Gamma (2 * lam) / (2
    * Real.sin phi) ^ (2 * lam) := by
  let S : Set ℂ := {z : ℂ | |z.im| < π}
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hSc : Convex ℝ S := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    have h1 : |z₁.im| < π := hz₁; have h2 : |z₂.im| < π := hz₂; change |(a • z₁ + b • z₂).im| < π
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp only [zero_add] at hab; subst hab; simpa using h2
    · exact ((abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos hap, abs_of_nonneg hb])).trans_lt
        ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hap)
      (mul_le_mul_of_nonneg_left (le_of_lt h2) hb)).trans_eq (by rw [← add_mul, hab, one_mul]))
  let L : ℂ → ℂ := fun z ↦ ∫ x : ℝ, expC (-I * (x : ℂ) * z) * ((‖Complex.Gamma ((lam : ℂ) + I * (x
    : ℂ))‖ ^ 2 : ℝ) : ℂ)
  let R : ℂ → ℂ := fun z ↦ ((2 * π * Real.Gamma (2 * lam) : ℝ) : ℂ) * (2 * Complex.cosh (z / 2)) ^
    (-(2 * (lam : ℂ)))
  have hRd : DifferentiableOn ℂ R S := fun z hz ↦ by
    have him : z.im / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) := by
      have := abs_lt.mp (show |z.im| < π from hz); constructor <;> linarith
    have hsl : 2 * Complex.cosh (z / 2) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by
        have hre : (2 * Complex.cosh (z / 2)).re = 2 * (Real.cosh (z.re / 2) * Real.cos (z.im /
          2)) := by
          simp only [Complex.cosh, Complex.mul_re, zero_mul, sub_zero, Complex.add_re,
            Complex.div_ofNat_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
            Complex.div_ofNat_im,
            Real.cos_neg, Complex.re_ofNat, Complex.im_ofNat]
          rw [Real.cosh_eq]; ring
        rw [hre]; exact mul_pos two_pos (mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo
          him))))
    have hdc : DifferentiableAt ℂ (fun u : ℂ ↦ 2 * Complex.cosh (u / 2)) z := by
      rw [show (fun u : ℂ ↦ 2 * Complex.cosh (u / 2)) = fun u : ℂ ↦ expC (u / 2) + expC (-(u / 2))
        by ext u; rw [Complex.cosh]; ring]
      exact (differentiableAt_id.div_const 2).cexp.add (differentiableAt_id.div_const 2).neg.cexp
    exact ((differentiableAt_const _).mul (hdc.cpow (differentiableAt_const _)
      hsl)).differentiableWithinAt
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), L z = R z := by
    have ht : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ by
          simp only [Set.mem_compl_singleton_iff, Complex.ofReal_ne_zero]; positivity⟩
    exact ht.frequently ((Eventually.of_forall fun n : ℕ ↦ integral_fourier_norm_Gamma_real hlam
      (1 / ((n : ℝ) + 1))).frequently)
  have heq := ((diffOn_norm_Gamma_fourier hlam).analyticOnNhd
    hSo).eqOn_of_preconnected_of_frequently_eq (hRd.analyticOnNhd hSo) hSc.isPreconnected (show (0
    : ℂ) ∈ S by simp [S, Real.pi_pos]) hfr
  let zp : ℂ := I * ((2 * phi - π : ℝ) : ℂ)
  have hev := heq (show zp ∈ S by
    change |zp.im| < π; have hm : zp.im = 2 * phi - π := by simp [zp]
    rw [hm]; exact abs_two_sub_pi_lt hphi)
  have hlhs : L zp = ((∫ x : ℝ, meixnerPollaczekWeight lam phi x : ℝ) : ℂ) := by
    dsimp only [L]; change _ = Complex.ofRealCLM (∫ x : ℝ, meixnerPollaczekWeight lam phi x)
    rw [← Complex.ofRealCLM.integral_comp_comm (integrable_meixnerPollaczekWeight hlam hphi)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hex : -I * (x : ℂ) * zp = (((2 * phi - π) * x : ℝ) : ℂ) := by
      dsimp only [zp]; push_cast
      linear_combination (-(x : ℂ) * ((2 : ℂ) * (phi : ℂ) - (π : ℂ))) * Complex.I_mul_I
    dsimp only [Complex.ofRealCLM_apply]
    rw [hex, ← Complex.ofReal_exp, ← Complex.ofReal_mul, meixnerPollaczekWeight_apply]
  have hrhs : R zp =
      ((2 * π * Real.Gamma (2 * lam) / (2 * Real.sin phi) ^ (2 * lam) : ℝ) : ℂ) := by
    dsimp only [R]; have hch : Complex.cosh (zp / 2) = (Real.sin phi : ℂ) := by
      rw [show zp / 2 = (((phi - π / 2 : ℝ) : ℂ) * I) by dsimp only [zp]; push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos, show phi - π / 2 = -(π / 2 - phi) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    have hsp : 0 < Real.sin phi := Real.sin_pos_of_pos_of_lt_pi hphi.1 hphi.2
    rw [hch, show (2 : ℂ) * (Real.sin phi : ℂ) = ((2 * Real.sin phi : ℝ) : ℂ) by push_cast; rfl,
      show -(2 * (lam : ℂ)) = ((-2 * lam : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by
      positivity), show -2 * lam = -(2 * lam) by ring, Real.rpow_neg (by positivity),
      div_eq_mul_inv]; push_cast; rfl
  exact Complex.ofReal_injective (hlhs.symm.trans (hev.trans hrhs))

/-! ### Section 3D: Continuous Orthogonality and Squared Norm -/
private lemma eq_of_hasSum_ps {𝕜 : Type*} [RCLike 𝕜] (c₁ c₂ : ℕ → 𝕜) {f : 𝕜 → 𝕜} {δ : ℝ} (hδ : 0 <
    δ) (h₁ : ∀ z : 𝕜, ‖z‖ < δ → HasSum (fun n : ℕ ↦ c₁ n * z ^ n) (f z)) (h₂ : ∀ z : 𝕜, ‖z‖ < δ →
    HasSum (fun n : ℕ ↦ c₂ n * z ^ n) (f z)) (n : ℕ) : c₁ n = c₂ n := by
  have heq := (hasFPowerSeries_of_ball hδ h₁).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hasFPowerSeries_of_ball hδ h₂).hasFPowerSeriesAt
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, prod_const_one, one_pow, smul_eq_mul,
    mul_one, one_mul] using DFunLike.congr_fun (congrArg (fun p ↦ p n) heq) (fun _ ↦ 1)

private lemma poch_nonneg {w : ℝ} (hw : 0 ≤ w) (k : ℕ) : 0 ≤ (pochR k).eval w := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

private lemma norm_mp_le {lam : ℝ} (hlam : 0 ≤ lam) (phi x : ℝ) (m : ℕ) : ‖(meixnerPollaczek
    (lam : ℂ) (phi : ℂ) m).eval (x : ℂ)‖ ≤ (pochR m).eval (2 * lam + 2 * |x|) / (m ! : ℝ) := by
  have hp : ∀ (y : ℝ) (k : ℕ), ‖(pochC k).eval ((lam : ℂ) + I * (y : ℂ))‖ ≤ (pochR k).eval (lam +
    |y|) := by
    intro y k; induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
      have ht : ‖(lam : ℂ) + I * (y : ℂ) + (k : ℂ)‖ ≤ lam + |y| + (k : ℝ) := by
        rw [show (lam : ℂ) + I * (y : ℂ) + (k : ℂ) = ((lam + (k : ℝ) : ℝ) : ℂ) + I * (y : ℂ) by
          push_cast; ring]
        exact (norm_add_le _ _).trans_eq (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; ring)
      exact mul_le_mul ih ht (norm_nonneg _) (poch_nonneg (by positivity) k)
  rw [eval_meixnerPollaczek_eq_sum_pochhammer]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk ↦ ?_).trans_eq (by
    rw [← sum_div, ← ascPochhammer_eval_add_eq_sum (lam + |x|) (lam + |x|) m]; congr 2; ring))
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have he : ‖expC (I * (phi : ℂ) * (2 * (k : ℂ) - (m : ℂ)))‖ = 1 := by
    rw [show I * (phi : ℂ) * (2 * (k : ℂ) - (m : ℂ)) = ((phi * (2 * (k : ℝ) - (m : ℝ)) : ℝ) : ℂ) *
      I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hp1 : ‖(pochC k).eval ((lam : ℂ) - I * (x : ℂ))‖ ≤ (pochR k).eval (lam + |x|) := by
    simpa only [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, abs_neg] using hp (-x) k
  rw [norm_mul, he, mul_one, norm_mul, norm_div, norm_div, Complex.norm_natCast,
    Complex.norm_natCast]
  exact (mul_le_mul (div_le_div_of_nonneg_right hp1 (by positivity)) (div_le_div_of_nonneg_right
    (hp x (m - k)) (by positivity)) (by positivity) (div_nonneg (poch_nonneg (by positivity) k)
    (by positivity))).trans_eq (by
      rw [show (pochR k).eval (lam + |x|) / (k ! : ℝ) * ((pochR (m - k)).eval (lam + |x|) / ((m -
        k)! : ℝ)) = (pochR k).eval (lam + |x|) * (pochR (m - k)).eval (lam + |x|) * ((k ! : ℝ) *
        ((m - k)! : ℝ))⁻¹ by ring, inv_fact_mul (K := ℝ) hkm]; ring)

private lemma hasSum_poch_real (w : ℝ) {t : ℝ} (ht : |t| < 1) : HasSum (fun m : ℕ ↦ (pochR m).eval
    w / (m ! : ℝ) * t ^ m) ((1 - t) ^ (-w)) := by
  have hofR : ∀ k : ℕ, (((pochR k).eval w : ℝ) : ℂ) = (pochC k).eval (w : ℂ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
        Complex.ofReal_add, Complex.ofReal_natCast]
  have hre := Complex.reCLM.hasSum (hasSum_one_sub_neg (w : ℂ) (t := (t : ℂ)) (by
    rwa [Complex.norm_real, Real.norm_eq_abs]))
  rw [Complex.reCLM_apply, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, show -(w : ℂ)
    = ((-w : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by linarith [(abs_lt.mp ht).2]),
    Complex.ofReal_re] at hre
  refine hre.congr_fun fun m ↦ ?_
  rw [Complex.reCLM_apply, ← hofR, show ((((pochR m).eval w : ℝ) : ℂ) / (m ! : ℂ) * (t : ℂ) ^ m) =
    (((pochR m).eval w / (m ! : ℝ) * t ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

private lemma rpow_neg_split (lam x : ℝ) {a : ℝ} (ha : 0 < a) : a ^ (-(2 * lam + 2 * |x|)) = a ^
    (-2 * lam) * expR ((-2 * Real.log a) * |x|) := by
  rw [show -(2 * lam + 2 * |x|) = -2 * lam + (-2 * |x|) by ring, Real.rpow_add ha]
  congr 1; rw [Real.rpow_def_of_pos ha]; congr 1; ring

private lemma mp_ofReal_eq_re (lam phi x : ℝ) (m : ℕ) : (meixnerPollaczek (lam : ℂ) (phi : ℂ)
    m).eval (x : ℂ) = (((meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ)).re : ℂ) := by
  have h := (Complex.re_add_im ((meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ))).symm
  rwa [im_eval_meixnerPollaczek_eq_zero lam phi x m, Complex.ofReal_zero, zero_mul, add_zero]
    at h

private lemma hasSum_mp_genFun_real (lam phi x : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦ ((meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ)).re * r ^ m)
      (‖1 - (r : ℂ) * expC (I * (phi : ℂ))‖ ^ (-2 * lam) *
        expR (-2 * (1 - (r : ℂ) * expC (I * (phi : ℂ))).arg * x)) := by
  let u : ℂ := 1 - (r : ℂ) * expC (I * (phi : ℂ))
  have hpn : ‖(r : ℂ) * expC (I * (phi : ℂ))‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, show I * (phi : ℂ) = (phi : ℂ) * I by
      ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hur : 0 < u.re := by
    have h1 : u.re = 1 - ((r : ℂ) * expC (I * (phi : ℂ))).re := by simp [u]
    linarith [Complex.re_le_norm ((r : ℂ) * expC (I * (phi : ℂ)))]
  have hun : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hur; exact lt_irrefl 0 hur
  have hua : u.arg ≠ π := fun hpi ↦ by
    have hc := Complex.norm_mul_cos_arg u; rw [hpi, Real.cos_pi, mul_neg_one] at hc
    linarith [norm_nonneg u]
  have huc : conj u = 1 - expC (-I * (phi : ℂ)) * (r : ℂ) := by
    dsimp only [u]; rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hgen := hasSum_meixnerPollaczek_genFun (lam : ℂ) phi (x : ℂ) (t := (r : ℂ)) (by
    rwa [Complex.norm_real, Real.norm_eq_abs])
  have hval : (1 - expC (I * (phi : ℂ)) * (r : ℂ)) ^ (-(lam : ℂ) + I * (x : ℂ)) * (1 - expC (-I *
    (phi : ℂ)) * (r : ℂ)) ^ (-(lam : ℂ) - I * (x : ℂ)) = ((‖u‖ ^ (-2 * lam) * expR (-2 * u.arg *
    x) : ℝ) : ℂ) := by
    have hl : Complex.log u = (Real.log ‖u‖ : ℂ) + (u.arg : ℂ) * I := by
      have h := (Complex.re_add_im (Complex.log u)).symm
      rwa [Complex.log_re, Complex.log_im] at h
    rw [show 1 - expC (I * (phi : ℂ)) * (r : ℂ) = u by dsimp only [u]; ring, ← huc,
      Complex.cpow_def_of_ne_zero hun, Complex.cpow_def_of_ne_zero (by simpa using hun), ←
      Complex.exp_add, Complex.log_conj u hua, hl, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    have he : ((Real.log ‖u‖ : ℂ) + (u.arg : ℂ) * I) * (-(lam : ℂ) + I * (x : ℂ)) + ((Real.log ‖u‖
      : ℂ) + (u.arg : ℂ) * -I) * (-(lam : ℂ) - I * (x : ℂ)) = ((-2 * lam * Real.log ‖u‖ + -2 *
      u.arg * x : ℝ) : ℂ) := by
      push_cast; linear_combination (2 * (u.arg : ℂ) * (x : ℂ)) * Complex.I_mul_I
    rw [he, ← Complex.ofReal_exp, Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hun)]
    congr 3; ring
  have hre := Complex.reCLM.hasSum hgen; rw [hval, Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun m ↦ ?_
  have hp : (meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ) * (r : ℂ) ^ m =
    ((((meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ)).re * r ^ m : ℝ) : ℂ) := by
    conv_lhs => rw [mp_ofReal_eq_re]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  change _ = Complex.reCLM _; rw [hp, Complex.reCLM_apply, Complex.ofReal_re]

private lemma mp_polar_sin (phi r s : ℝ) : ‖1 - (r : ℂ) * expC (I * (phi : ℂ))‖ * ‖1 - (s : ℂ) *
    expC (I * (phi : ℂ))‖ * Real.sin (phi - (1 - (r : ℂ) * expC (I * (phi : ℂ))).arg - (1 - (s :
    ℂ) * expC (I * (phi : ℂ))).arg) = (1 - r * s) * Real.sin phi := by
  let u : ℝ → ℂ := fun t ↦ 1 - (t : ℂ) * expC (I * (phi : ℂ))
  have hc : ∀ t : ℝ, (‖u t‖ : ℂ) * expC (((-(u t).arg : ℝ) : ℂ) * I) = 1 - (t : ℂ) * expC (-I *
    (phi : ℂ)) := fun t ↦ by
    have h := congrArg conj (Complex.norm_mul_exp_arg_mul_I (u t))
    simp only [u, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I] at h
    convert h using 3; push_cast; ring
  have hprod : ((‖u r‖ * ‖u s‖ : ℝ) : ℂ) * expC (((phi - (u r).arg - (u s).arg : ℝ) : ℂ) * I) =
      expC ((phi : ℂ) * I) - (r : ℂ) - (s : ℂ) +
        ((r * s : ℝ) : ℂ) * expC (((-phi : ℝ) : ℂ) * I) := by
    have hlhs : ((‖u r‖ * ‖u s‖ : ℝ) : ℂ) * expC (((phi - (u r).arg - (u s).arg : ℝ) : ℂ) * I) =
      expC ((phi : ℂ) * I) * ((‖u r‖ : ℂ) * expC (((-(u r).arg : ℝ) : ℂ) * I)) * ((‖u s‖ : ℂ) *
      expC (((-(u s).arg : ℝ) : ℂ) * I)) := by
      push_cast; rw [show expC (((phi : ℂ) - ((u r).arg : ℂ) - ((u s).arg : ℂ)) * I) =
        expC ((phi : ℂ) * I) *
        expC (-((u r).arg : ℂ) * I) * expC (-((u s).arg : ℂ) * I) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring]; ring
    have hcan : expC ((phi : ℂ) * I) * expC (-I * (phi : ℂ)) = 1 := by
      rw [← Complex.exp_add, show (phi : ℂ) * I + -I * (phi : ℂ) = 0 by ring, Complex.exp_zero]
    rw [hlhs, hc r, hc s, show expC ((phi : ℂ) * I) * (1 - (r : ℂ) * expC (-I * (phi : ℂ))) * (1 -
      (s : ℂ) * expC (-I * (phi : ℂ))) = expC ((phi : ℂ) * I) - (r : ℂ) - (s : ℂ) + (r : ℂ) * (s :
      ℂ) * expC (-I * (phi : ℂ)) by
        linear_combination (-(r : ℂ) - (s : ℂ) + (r : ℂ) * (s : ℂ) * expC (-I * (phi : ℂ))) *
          hcan, show -I * (phi : ℂ) = ((-phi : ℝ) : ℂ) * I by push_cast; ring]; push_cast; ring
  have him := congrArg Complex.im hprod
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, Complex.sub_im, Complex.add_im, Real.sin_neg] at him
  dsimp only [u] at him; linarith

private lemma hasSum_int_mp_mul {lam phi t c C : ℝ} (hlam : 0 < lam) (ht : |t| < 1) (hc : (-2 *
    Real.log (1 - |t|)) + c < π - |2 * phi - π|) {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ x : ℝ,
    |g x| ≤ C * expR (c * |x|)) : HasSum (fun k : ℕ ↦ (∫ x : ℝ, ((meixnerPollaczek (lam : ℂ)
    (phi : ℂ) k).eval (x : ℂ)).re * g x * meixnerPollaczekWeight lam phi x) * t ^ k) (∫ x : ℝ, (‖1
    - (t : ℂ) * expC (I * (phi : ℂ))‖ ^ (-2 * lam) * expR (-2 * (1 - (t : ℂ) * expC (I * (phi :
    ℂ))).arg * x)) * g x * meixnerPollaczekWeight lam phi x) := by
  let P : ℕ → ℝ → ℝ := fun k x ↦ ((meixnerPollaczek (lam : ℂ) (phi : ℂ) k).eval (x : ℂ)).re
  let b : ℕ → ℝ → ℝ := fun k x ↦ ((pochR k).eval (2 * lam + 2 * |x|) / (k ! : ℝ) * |t| ^ k) * (C *
    expR (c * |x|) * meixnerPollaczekWeight lam phi x)
  have h1t : 0 < 1 - |t| := by linarith
  have hm : ∀ k : ℕ, AEStronglyMeasurable (fun x : ℝ ↦ (P k x * t ^ k) * g x *
    meixnerPollaczekWeight lam phi x) volume := fun k ↦ ((((Complex.continuous_re.comp
    ((meixnerPollaczek _ _ k).continuous.comp Complex.continuous_ofReal)).mul
    continuous_const).mul hgc).mul (continuous_meixnerPollaczekWeight hlam
    phi)).aestronglyMeasurable
  have hbl : ∀ k : ℕ, ∀ᵐ x : ℝ ∂volume, ‖(P k x * t ^ k) * g x * meixnerPollaczekWeight lam phi x‖
    ≤ b k x := fun k ↦ Eventually.of_forall fun x ↦ by
      have hw := meixnerPollaczekWeight_nonneg lam phi x
      have hP : |P k x| ≤ (pochR k).eval (2 * lam + 2 * |x|) / (k ! : ℝ) := by
        have h := norm_mp_le hlam.le phi x k
        rwa [mp_ofReal_eq_re, Complex.norm_real, Real.norm_eq_abs] at h
      have hmn : 0 ≤ (pochR k).eval (2 * lam + 2 * |x|) / (k ! : ℝ) * |t| ^ k := mul_nonneg
        (div_nonneg (poch_nonneg (by positivity) k) (by positivity)) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hP (by
        positivity)) (hg x) (abs_nonneg _) hmn) hw).trans_eq (by dsimp only [b]; ring)
  have hbs : ∀ x : ℝ, HasSum (fun k : ℕ ↦ b k x) (((1 - |t|) ^ (-2 * lam) * C) * (expR (((-2 *
    Real.log (1 - |t|)) + c) * |x|) * meixnerPollaczekWeight lam phi x)) := fun x ↦ by
      have hs := hasSum_poch_real (2 * lam + 2 * |x|) (t := |t|) (by rwa [abs_abs])
      rw [rpow_neg_split lam x h1t] at hs
      convert hs.mul_right (C * expR (c * |x|) * meixnerPollaczekWeight lam phi x) using 1
      rw [add_mul, Real.exp_add]; ring
  have hbi : Integrable (fun x : ℝ ↦ ∑' k : ℕ, b k x) :=
    ((integrable_exp_abs_mul_meixnerPollaczekWeight hlam hc).const_mul
      ((1 - |t|) ^ (-2 * lam) * C)).congr (Eventually.of_forall fun x ↦ (hbs x).tsum_eq.symm)
  have hlim : ∀ᵐ x : ℝ ∂volume, HasSum (fun k : ℕ ↦ (P k x * t ^ k) * g x * meixnerPollaczekWeight
    lam phi x) ((‖1 - (t : ℂ) * expC (I * (phi : ℂ))‖ ^ (-2 * lam) * expR (-2 * (1 - (t : ℂ) *
    expC (I * (phi : ℂ))).arg * x)) * g x * meixnerPollaczekWeight lam phi x) :=
    Eventually.of_forall fun x ↦ ((hasSum_mp_genFun_real lam phi x ht).mul_right (g x)).mul_right
    (meixnerPollaczekWeight lam phi x)
  refine (hasSum_integral_of_dominated_convergence b hm hbl (Eventually.of_forall fun x ↦ (hbs
    x).summable) hbi hlim).congr_fun fun k ↦ ?_
  rw [← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma integral_mp_genFun_mul {lam phi r s : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0 π)
    (hr : |r| < 1 / 2) (hs : |s| < 1 / 2) (hr_arg : |(1 - (r : ℂ) * expC (I * (phi : ℂ))).arg| <
    min phi (π - phi) / 3) (hs_arg : |(1 - (s : ℂ) * expC (I * (phi : ℂ))).arg| < min phi (π -
    phi) / 3) : ∫ x : ℝ, (‖1 - (r : ℂ) * expC (I * (phi : ℂ))‖ ^ (-2 * lam) * expR (-2 * (1 - (r :
    ℂ) * expC (I * (phi : ℂ))).arg * x)) * (‖1 - (s : ℂ) * expC (I * (phi : ℂ))‖ ^ (-2 * lam) *
    expR (-2 * (1 - (s : ℂ) * expC (I * (phi : ℂ))).arg * x)) * meixnerPollaczekWeight lam phi x =
    (2 * π * Real.Gamma (2 * lam) / (2 * Real.sin phi) ^ (2 * lam)) *
      (1 - r * s) ^ (-2 * lam) := by
  let u : ℝ → ℂ := fun t ↦ 1 - (t : ℂ) * expC (I * (phi : ℂ))
  have hup : ∀ t : ℝ, |t| < 1 / 2 → 0 < ‖u t‖ := fun t ht ↦ norm_pos_iff.mpr fun h0 ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * expC (I * (phi : ℂ)))
    change ‖(1 : ℂ)‖ - _ ≤ ‖u t‖ at htri
    rw [h0, norm_zero, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, show I * (phi : ℂ)
      = (phi : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
    linarith
  have hur := hup r hr; have hus := hup s hs; let ψ : ℝ := phi - (u r).arg - (u s).arg
  have hψ : ψ ∈ Set.Ioo 0 π := by
    have := min_le_left phi (π - phi); have := min_le_right phi (π - phi)
    have := abs_lt.mp hr_arg; have := abs_lt.mp hs_arg; dsimp only [ψ]; constructor <;> linarith
  have hfun : (fun x : ℝ ↦ (‖u r‖ ^ (-2 * lam) * expR (-2 * (u r).arg * x)) * (‖u s‖ ^ (-2 * lam)
    * expR (-2 * (u s).arg * x)) * meixnerPollaczekWeight lam phi x) = fun x : ℝ ↦ (‖u r‖ ^ (-2 *
    lam) * ‖u s‖ ^ (-2 * lam)) * meixnerPollaczekWeight lam ψ x := by
    ext x; dsimp only [ψ]; rw [meixnerPollaczekWeight_apply, meixnerPollaczekWeight_apply]
    have he : expR (-2 * (u r).arg * x) * expR (-2 * (u s).arg * x) * expR ((2 * phi - π) * x) =
      expR ((2 * (phi - (u r).arg - (u s).arg) - π) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← he]; ring
  change ∫ x : ℝ, (‖u r‖ ^ (-2 * lam) * expR (-2 * (u r).arg * x)) * (‖u s‖ ^ (-2 * lam) * expR
    (-2 * (u s).arg * x)) * meixnerPollaczekWeight lam phi x = _
  rw [hfun, integral_const_mul, integral_meixnerPollaczekWeight hlam hψ]
  have hsp := Real.sin_pos_of_pos_of_lt_pi hphi.1 hphi.2
  have hsψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  have h1rs : 0 < 1 - r * s := by
    have hrs : |r * s| < 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg s]
    linarith [le_abs_self (r * s)]
  have hcb : ‖u r‖ ^ (2 * lam) * ‖u s‖ ^ (2 * lam) * (2 * Real.sin ψ) ^ (2 * lam) = (1 - r * s) ^
    (2 * lam) * (2 * Real.sin phi) ^ (2 * lam) := by
    rw [← Real.mul_rpow hur.le hus.le, ← Real.mul_rpow (by positivity) (by positivity), ←
      Real.mul_rpow h1rs.le (by positivity)]; congr 1; linarith [mp_polar_sin phi r s]
  rw [show -2 * lam = -(2 * lam) by ring, Real.rpow_neg hur.le, Real.rpow_neg hus.le,
    Real.rpow_neg h1rs.le, div_eq_mul_inv, div_eq_mul_inv]
  calc (‖u r‖ ^ (2 * lam))⁻¹ * (‖u s‖ ^ (2 * lam))⁻¹ * (2 * π * Real.Gamma (2 * lam) * ((2 *
    Real.sin ψ) ^ (2 * lam))⁻¹) = 2 * π * Real.Gamma (2 * lam) * (‖u r‖ ^ (2 * lam) * ‖u s‖ ^ (2 *
    lam) * (2 * Real.sin ψ) ^ (2 * lam))⁻¹ := by
        rw [mul_inv, mul_inv]; ring
    _ = 2 * π * Real.Gamma (2 * lam) * ((2 * Real.sin phi) ^ (2 * lam))⁻¹ * ((1 - r * s) ^ (2 *
      lam))⁻¹ := by rw [hcb, mul_inv]; ring

/-- **Continuous orthogonality and squared norm** of `meixnerPollaczek`: for `0 < lam`, `phi ∈
(0, π)`, and `m n : ℕ`, `∫ x : ℝ, P_m^(lam)(x; phi) * P_n^(lam)(x; phi) * w(x; lam, phi) = if m =
n then 2 * π * Γ(n + 2 * lam) / ((2 * sin phi) ^ (2 * lam) * n!) else 0`. -/
theorem integral_meixnerPollaczek_mul {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0
    Real.pi) (m n : ℕ) : ∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ) *
    (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) * (meixnerPollaczekWeight lam phi x
    : ℂ) = if m = n then ((2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) / ((2 * Real.sin phi) ^ (2
    * lam) * (n ! : ℝ)) : ℝ) : ℂ) else 0 := by
  let P : ℕ → ℝ → ℝ := fun k x ↦ ((meixnerPollaczek (lam : ℂ) (phi : ℂ) k).eval (x : ℂ)).re
  let u : ℝ → ℂ := fun t ↦ 1 - (t : ℂ) * expC (I * (phi : ℂ))
  let G : ℝ → ℝ → ℝ := fun t x ↦ ‖u t‖ ^ (-2 * lam) * expR (-2 * (u t).arg * x)
  let η₀ : ℝ := π - |2 * phi - π|; have hη₀ : 0 < η₀ := sub_pos.mpr (abs_two_sub_pi_lt hphi)
  have hmp : 0 < min phi (π - phi) / 3 :=
    div_pos (lt_min hphi.1 (sub_pos.mpr hphi.2)) (by norm_num)
  have hac : ContinuousAt (fun t : ℝ ↦ |(u t).arg|) 0 := continuous_abs.continuousAt.comp
    ((Complex.continuousAt_arg (by
      show u 0 ∈ Complex.slitPlane; simp [u, Complex.mem_slitPlane_iff])).comp
      (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 2 ∧ |(u t).arg| < min phi (π - phi) / 3 ∧
      -2 * Real.log (1 - |t|) < η₀ / 3 :=
    (continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds (by simp))).and
      ((hac.tendsto.eventually (gt_mem_nhds (by simpa [u] using hmp))).and
      ((continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
      (continuousAt_const.sub continuous_abs.continuousAt))).tendsto.eventually
      (gt_mem_nhds (by simpa using div_pos hη₀ (by norm_num : (0 : ℝ) < 3)))))
  obtain ⟨δ, hδp, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hP_exp : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, |P k x| ≤ C * expR ((η₀ / 3) * |x|) := by
    intro k; let ρ : ℝ := δ / 2; have hρp : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨hρh, _, hρl⟩ := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρp]; dsimp only [ρ]; linarith)
    have h1ρ : 0 < 1 - ρ := by rw [abs_of_pos hρp] at hρh; linarith
    refine ⟨ρ ^ (-(k : ℝ)) * (1 - ρ) ^ (-2 * lam), fun x ↦ ?_⟩
    have hs := hasSum_poch_real (2 * lam + 2 * |x|) (t := ρ) (by linarith)
    have hlt := hs.summable.le_tsum k fun j _ ↦ mul_nonneg (div_nonneg (poch_nonneg (by
      positivity) j) (by positivity)) (by positivity)
    rw [hs.tsum_eq, rpow_neg_split lam x h1ρ] at hlt
    have hPk : |P k x| ≤ (pochR k).eval (2 * lam + 2 * |x|) / (k ! : ℝ) := by
      have h := norm_mp_le hlam.le phi x k
      rwa [mp_ofReal_eq_re, Complex.norm_real, Real.norm_eq_abs] at h
    rw [abs_of_pos hρp] at hρl
    have h1 : |P k x| * ρ ^ k ≤ (1 - ρ) ^ (-2 * lam) * expR ((η₀ / 3) * |x|) :=
      ((mul_le_mul_of_nonneg_right hPk (by positivity)).trans hlt).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hρl.le (abs_nonneg x))) (by positivity))
    have hρw : ρ ^ (-(k : ℝ)) * ρ ^ k = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hρp, neg_add_cancel, Real.rpow_zero]
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ρ ^ (-(k : ℝ)))
    rw [show ρ ^ (-(k : ℝ)) * (|P k x| * ρ ^ k) = |P k x| by
      linear_combination |P k x| * hρw] at hm
    exact hm.trans_eq (by ring)
  let I_r : ℕ → ℕ → ℝ := fun j k ↦ ∫ x : ℝ, P j x * P k x * meixnerPollaczekWeight lam phi x
  let J_s : ℕ → ℝ → ℝ := fun j s ↦ ∫ x : ℝ, P j x * G s x * meixnerPollaczekWeight lam phi x
  let K : ℝ := 2 * π * Real.Gamma (2 * lam) / (2 * Real.sin phi) ^ (2 * lam)
  have hin : ∀ (j : ℕ) (s : ℝ), ‖s‖ < δ → HasSum (fun k : ℕ ↦ I_r j k * s ^ k) (J_s j s) := fun j
    s hs ↦ by
      obtain ⟨hsh, _, hsl⟩ := hδ (by simpa [Real.dist_eq] using hs); obtain ⟨Cj, hCj⟩ := hP_exp j
      have ha := hasSum_int_mp_mul (t := s) (c := η₀ / 3) (g := P j) hlam (by linarith) (by
        change (-2 * Real.log (1 - |s|)) + η₀ / 3 < η₀; linarith) (Complex.continuous_re.comp
        ((meixnerPollaczek _ _ j).continuous.comp Complex.continuous_ofReal)) hCj
      have hl : (∫ x : ℝ, G s x * P j x * meixnerPollaczekWeight lam phi x) = J_s j s :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [G, u]; ring)
      rw [show (∫ x : ℝ, (‖1 - (s : ℂ) * expC (I * (phi : ℂ))‖ ^ (-2 * lam) * expR (-2 * (1 - (s :
        ℂ) * expC (I * (phi : ℂ))).arg * x)) * P j x * meixnerPollaczekWeight lam phi x) = J_s j s
        from hl] at ha
      exact ha.congr_fun fun k ↦ by
        dsimp only [I_r]; congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hout : ∀ (r s : ℝ), ‖r‖ < δ → ‖s‖ < δ → HasSum (fun j : ℕ ↦ J_s j s * r ^ j) (K * (1 - r *
    s) ^ (-2 * lam)) := fun r s hr hs ↦ by
    obtain ⟨hrh, hra, hrl⟩ := hδ (by simpa [Real.dist_eq] using hr)
    obtain ⟨hsh, hsa, _⟩ := hδ (by simpa [Real.dist_eq] using hs)
    have h2a : |-2 * (u s).arg| ≤ η₀ / 3 := by
      rw [abs_mul, abs_neg, abs_two]
      have hm2 : 2 * min phi (π - phi) ≤ η₀ := by
        dsimp only [η₀]; rcases le_total phi (π / 2) with h | h
        · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
      linarith
    have hGs : ∀ x : ℝ, |G s x| ≤ ‖u s‖ ^ (-2 * lam) * expR ((η₀ / 3) * |x|) := fun x ↦ by
      dsimp only [G]; rw [abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (((le_abs_self _).trans_eq (abs_mul _
        _)).trans (mul_le_mul_of_nonneg_right h2a (abs_nonneg x)))) (by positivity)
    have ha := hasSum_int_mp_mul (t := r) (c := η₀ / 3) hlam (by linarith) (by
      change (-2 * Real.log (1 - |r|)) + η₀ / 3 < η₀; linarith)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) hGs
    simpa only [G, u, K] using (integral_mp_genFun_mul hlam hphi hrh hsh hra hsa) ▸ ha
  have hJs : ∀ s : ℝ, ‖s‖ < δ → J_s m s = K * ((pochR m).eval (2 * lam) / (m ! : ℝ)) * s ^ m :=
    fun s hs ↦ eq_of_hasSum_ps (fun j ↦ J_s j s) (fun j ↦ K * ((pochR j).eval (2 * lam) / (j ! :
    ℝ)) * s ^ j) hδp (fun r hr ↦ hout r s hr hs) (fun r hr ↦ by
        have hrh := (hδ (by simpa [Real.dist_eq] using hr)).1
        have hsh := (hδ (by simpa [Real.dist_eq] using hs)).1
        have hrs : |r * s| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg s]
        have hsum := (hasSum_poch_real (2 * lam) hrs).mul_left K
        rw [show -(2 * lam) = -2 * lam by ring] at hsum
        exact hsum.congr_fun fun j ↦ by rw [mul_pow]; ring) m
  have hIr : I_r m n = if m = n then K * ((pochR m).eval (2 * lam) / (m ! : ℝ)) else 0 :=
    eq_of_hasSum_ps (fun k ↦ I_r m k) (fun k ↦ if m = k then K * ((pochR m).eval (2 * lam) /
      (m ! : ℝ)) else 0) hδp (fun s hs ↦ hJs s hs ▸ hin m s hs) (fun s _ ↦ (hasSum_ite_eq m
      (K * ((pochR m).eval (2 * lam) / (m ! : ℝ)) * s ^ m)).congr_fun fun k ↦ by
        by_cases hmk : m = k <;> simp [hmk, Ne.symm]) n
  have hpi : Integrable (fun x : ℝ ↦ P m x * P n x * meixnerPollaczekWeight lam phi x) :=
    (Complex.reCLM.integrable_comp (integrable_poly_mul_meixnerPollaczekWeight hlam hphi
    (meixnerPollaczek (lam : ℂ) (phi : ℂ) m * meixnerPollaczek (lam : ℂ) (phi : ℂ)
    n))).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_def, Complex.reCLM_apply]
      rw [eval_mul, mp_ofReal_eq_re lam phi x m, mp_ofReal_eq_re lam phi x n, ←
        Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re])
  have hic : (∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi : ℂ) m).eval (x : ℂ) *
    (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) * (meixnerPollaczekWeight lam phi x
    : ℂ)) = ((I_r m n : ℝ) : ℂ) := by
    change _ = Complex.ofRealCLM (I_r m n); rw [← Complex.ofRealCLM.integral_comp_comm hpi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
    conv_lhs => rw [mp_ofReal_eq_re lam phi x m, mp_ofReal_eq_re lam phi x n]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
  rw [hic, hIr]; split_ifs with hmn
  · subst hmn; congr 1; dsimp only [K]
    have hg : ∀ k : ℕ, Real.Gamma (2 * lam) * (pochR k).eval (2 * lam) = Real.Gamma ((k : ℝ) + 2 *
      lam) := by
      intro k; induction k with | zero => simp | succ k ih =>
        rw [ascPochhammer_succ_eval, ← mul_assoc, ih, Nat.cast_add, Nat.cast_one,
          show (k : ℝ) + 1 + 2 * lam = ((k : ℝ) + 2 * lam) + 1 by ring,
          Real.Gamma_add_one (by positivity : 0 < (k : ℝ) + 2 * lam).ne',
          show 2 * lam + (k : ℝ) = (k : ℝ) + 2 * lam by ring, mul_comm]
    rw [← hg m]; have hsp := Real.sin_pos_of_pos_of_lt_pi hphi.1 hphi.2
    have hd1 : (2 * Real.sin phi) ^ (2 * lam) ≠ 0 := by positivity
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero; field_simp [hd1, hmf]
  · simp

/-- Compatibility wrapper for `integral_meixnerPollaczek_mul` using `meixnerPollaczekPoly`. -/
theorem integral_meixnerPollaczekPoly_mul {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0
    Real.pi) (m n : ℕ) : ∫ x : ℝ, (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) m).eval (x : ℂ) *
    (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) * (meixnerPollaczekWeight lam phi x
    : ℂ) = if m = n then ((2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) / ((2 * Real.sin phi) ^ (2
    * lam) * (n ! : ℝ)) : ℝ) : ℂ) else 0 :=
  integral_meixnerPollaczek_mul hlam hphi m n

/-- Distinct Meixner–Pollaczek polynomials (`m ≠ n`) are orthogonal with respect to
`meixnerPollaczekWeight lam phi` on `ℝ` for `0 < lam` and `phi ∈ (0, π)`. -/
theorem integral_meixnerPollaczek_mul_of_ne {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈
    Set.Ioo 0 Real.pi) {m n : ℕ} (hmn : m ≠ n) : ∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi :
    ℂ) m).eval (x : ℂ) * (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) *
    (meixnerPollaczekWeight lam phi x : ℂ) = 0 := by
  rw [integral_meixnerPollaczek_mul hlam hphi m n, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]

/-- Compatibility wrapper for `integral_meixnerPollaczek_mul_of_ne` using
`meixnerPollaczekPoly`. -/
theorem integral_meixnerPollaczekPoly_mul_of_ne {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈
    Set.Ioo 0 Real.pi) {m n : ℕ} (hmn : m ≠ n) : ∫ x : ℝ, (meixnerPollaczekPoly (lam : ℂ) (phi :
    ℂ) m).eval (x : ℂ) * (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) *
    (meixnerPollaczekWeight lam phi x : ℂ) = 0 :=
  integral_meixnerPollaczek_mul_of_ne hlam hphi hmn

/-- Exact squared-integral norm of `meixnerPollaczek` against `meixnerPollaczekWeight lam phi`
on `ℝ` for `0 < lam` and `phi ∈ (0, π)`. -/
theorem integral_meixnerPollaczek_sq {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0
    Real.pi) (n : ℕ) : ∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) ^ 2 *
    (meixnerPollaczekWeight lam phi x : ℂ) = ((2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) / ((2
    * Real.sin phi) ^ (2 * lam) * (n ! : ℝ)) : ℝ) : ℂ) := by
  simpa only [sq, ite_true] using integral_meixnerPollaczek_mul hlam hphi n n

/-- Compatibility wrapper for `integral_meixnerPollaczek_sq` using `meixnerPollaczekPoly`. -/
theorem integral_meixnerPollaczekPoly_sq {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo 0
    Real.pi) (n : ℕ) : ∫ x : ℝ, (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) ^ 2 *
    (meixnerPollaczekWeight lam phi x : ℂ) = ((2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) / ((2
    * Real.sin phi) ^ (2 * lam) * (n ! : ℝ)) : ℝ) : ℂ) :=
  integral_meixnerPollaczek_sq hlam hphi n

/-- Real `L²` norm-squared evaluation for `meixnerPollaczek` against `meixnerPollaczekWeight
lam phi` on `ℝ` for `0 < lam` and `phi ∈ (0, π)`. -/
theorem integral_norm_sq_meixnerPollaczek {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo
    0 Real.pi) (n : ℕ) : ∫ x : ℝ, ‖(meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)‖ ^ 2
    * meixnerPollaczekWeight lam phi x = 2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) / ((2 *
    Real.sin phi) ^ (2 * lam) * (n ! : ℝ)) := by
  have hsq := congrArg Complex.re (integral_meixnerPollaczek_sq hlam hphi n)
  rw [Complex.ofReal_re] at hsq
  have hcm := Complex.reCLM.integral_comp_comm (integrable_poly_mul_meixnerPollaczekWeight hlam
    hphi (meixnerPollaczek (lam : ℂ) (phi : ℂ) n ^ 2))
  have hlhs : (∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) ^ 2 *
    (meixnerPollaczekWeight lam phi x : ℂ)).re = ∫ x : ℝ, ‖(meixnerPollaczek (lam : ℂ) (phi :
    ℂ) n).eval (x : ℂ)‖ ^ 2 * meixnerPollaczekWeight lam phi x := by
    have he1 : (∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) ^ 2 *
      (meixnerPollaczekWeight lam phi x : ℂ)) = ∫ x : ℝ, (meixnerPollaczek (lam : ℂ) (phi : ℂ)
      n ^ 2).eval (x : ℂ) * (meixnerPollaczekWeight lam phi x : ℂ) := integral_congr_ae
      (Eventually.of_forall fun x ↦ by dsimp only; rw [eval_pow])
    rw [he1, ← Complex.reCLM_apply, ← hcm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [eval_pow, mp_ofReal_eq_re lam phi x n, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hlhs.symm.trans hsq

/-- Compatibility wrapper for `integral_norm_sq_meixnerPollaczek` using
`meixnerPollaczekPoly`. -/
theorem integral_norm_sq_meixnerPollaczekPoly {lam phi : ℝ} (hlam : 0 < lam) (hphi : phi ∈ Set.Ioo
    0 Real.pi) (n : ℕ) : ∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)‖ ^ 2
    * meixnerPollaczekWeight lam phi x = 2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) / ((2 *
    Real.sin phi) ^ (2 * lam) * (n ! : ℝ)) :=
  integral_norm_sq_meixnerPollaczek hlam hphi n

/-! ### Section 4: Concrete Evaluation Witnesses -/
/-- Concrete polynomial witness at `lam = 1`, `phi = π / 2`, `n = 1`: `P₁⁽¹⁾(X; π/2) = 2 * X`. -/
example : meixnerPollaczek 1 ((Real.pi / 2 : ℝ) : ℂ) 1 = 2 * X := by
  rw [meixnerPollaczek_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; simp [map_ofNat]

/-- Concrete weight-integral witness at `lam = 1`, `phi = π / 2`: `∫ x : ℝ, meixnerPollaczekWeight
1 (π / 2) x = π / 2`. -/
example : ∫ x : ℝ, meixnerPollaczekWeight 1 (Real.pi / 2) x = Real.pi / 2 := by
  rw [integral_meixnerPollaczekWeight one_pos ⟨by positivity, by linarith [Real.pi_pos]⟩,
    Real.sin_pi_div_two]; norm_num [Real.Gamma_two]; ring

/-- Concrete squared-norm witness at `lam = 1`, `phi = π / 2`, `n = 1`: `∫ x : ℝ, P_1^(1)(x; π /
2) ^ 2 * meixnerPollaczekWeight 1 (π / 2) x = π`. -/
example :
    ∫ x : ℝ, (meixnerPollaczek 1 ((Real.pi / 2 : ℝ) : ℂ) 1).eval (x : ℂ) ^ 2 *
      (meixnerPollaczekWeight 1 (Real.pi / 2) x : ℂ) = (Real.pi : ℂ) := by
  have hphi : π / 2 ∈ Set.Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]; ring
  have h := integral_meixnerPollaczek_sq (lam := 1) one_pos hphi 1
  rw [Complex.ofReal_one] at h; rw [h, Real.sin_pi_div_two]; congr 1; norm_num [hG3]; ring

end Polynomial
