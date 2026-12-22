module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.Pretentious.HalaszMeanValue
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Dyadic Mean-Square and $L^1$ Bounds for Logarithmic Divisor Sums

Develops the dyadic $L^2$ and $L^1$ estimates for logarithmically weighted divisor sums
$$A_f(u) = \sum_{1 \le n \le u} \frac{f(n) \log n}{n}$$
of $1$-bounded completely multiplicative functions $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$,
proved under standard Lean axioms.

The module introduces the quadratic real-part defect
$$Q(f; y) = \sum_{p \le y} \frac{(1 - \mathrm{Re}\,f(p))^2}{p}$$
and establishes:
1. A uniform Mertens floor bound $1 \le C \log x \exp(-\frac{1}{2}\mathbb{D}^2(f, 1; x))$ for
   $x \ge 2$.
2. Trivial growth and local integrability bounds for $A_f(u)$.
3. A three-region Mellin–Plancherel dyadic $L^2$ estimate on $(e^{V/2}, e^V]$ retaining the
   quadratic defect term $e^{-Q(f; e^V)/8}$ in the low-frequency range.
4. A dyadic $L^1$ estimate on $(e^{V/2}, e^V]$ via Cauchy–Schwarz with weight
   $du / (u (\log u)^2)$.

## Main declarations

* `Pretentious.quadDefect`
* `Pretentious.quadDefect_def`
* `Pretentious.quadDefect_apply`
* `Pretentious.quadDefect_nonneg`
* `Pretentious.logDivSum`
* `Pretentious.logDivSum_def`
* `Pretentious.logDivSum_apply`
* `Pretentious.exists_one_le_log_mul_exp_neg_half_distanceSq`
* `Pretentious.norm_logDivSum_le`
* `Pretentious.integrableOn_norm_logDivSum_div`
* `Pretentious.exists_dyadic_L2_logDivSum_bound`
* `Pretentious.exists_dyadic_L1_logDivSum_bound`

## References

* Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson, *On the digits
  of the sum of proper divisors*, arXiv:2607.18981 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Pretentious

/-! ### Section 1: Pointwise complex inequalities and elementary bounds -/

section ElementaryBounds

private lemma one_sub_re_add_ge_half_add_sq {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) :
    (1 / 2 : ℝ) * (1 - z.re) + (1 / 16 : ℝ) * (1 - z.re) ^ 2 ≤
      (1 - (z * starRingEnd ℂ w).re) + (1 - w.re) := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq] at h
    have h1 : ‖z‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    nlinarith
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_apply w
    rw [Complex.normSq_eq_norm_sq, hw] at h
    nlinarith
  have hre_sum : (z * starRingEnd ℂ w).re + w.re = (1 + z.re) * w.re + z.im * w.im := by
    simp [Complex.mul_re]; ring
  set u : ℝ := 1 - z.re
  have hz_re_le : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have hu0 : 0 ≤ u := by linarith [(abs_le.mp hz_re_le).2]
  have hu2 : u ≤ 2 := by linarith [(abs_le.mp hz_re_le).1]
  have hcs : ((1 + z.re) * w.re + z.im * w.im) ^ 2 ≤
      ((1 + z.re) ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
    nlinarith [sq_nonneg ((1 + z.re) * w.im - z.im * w.re)]
  have hbound_sq : ((z * starRingEnd ℂ w).re + w.re) ^ 2 ≤ 4 * (1 - u / 2) := by
    rw [hre_sum]
    calc ((1 + z.re) * w.re + z.im * w.im) ^ 2
        ≤ ((1 + z.re) ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := hcs
      _ = (1 + z.re) ^ 2 + z.im ^ 2 := by rw [hw_sq, mul_one]
      _ ≤ 2 + 2 * z.re := by nlinarith
      _ = 4 * (1 - u / 2) := by dsimp only [u]; ring
  set s : ℝ := Real.sqrt (1 - u / 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - u / 2 := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg s, hs_sq, hu0]
  have hre_le : (z * starRingEnd ℂ w).re + w.re ≤ 2 * s := by
    have hsq : ((z * starRingEnd ℂ w).re + w.re) ^ 2 ≤ (2 * s) ^ 2 := by
      linarith [hbound_sq, show (2 * s) ^ 2 = 4 * (1 - u / 2) by nlinarith [hs_sq]]
    nlinarith [sq_nonneg ((z * starRingEnd ℂ w).re + w.re - 2 * s)]
  have hu_eq : u = 2 * (1 - s ^ 2) := by linarith [hs_sq]
  have halg : (2 - 2 * s) - ((1 / 2 : ℝ) * u + (1 / 16 : ℝ) * u ^ 2) =
      (1 / 4 : ℝ) * (1 - s) ^ 2 * (4 - (1 + s) ^ 2) := by
    rw [hu_eq]; ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * (1 - s) ^ 2 * (4 - (1 + s) ^ 2) := by
    have h4 : 0 ≤ 4 - (1 + s) ^ 2 := by nlinarith
    positivity
  linarith

/-- The quadratic real-part defect
$Q(f; y) = \sum_{p \le y} (1 - \mathrm{Re}\,f(p))^2 / p$. -/
noncomputable def quadDefect (f : ℕ → ℂ) (y : ℝ) : ℝ :=
  ∑ p ∈ primesInRange 0 y, (1 - (f p).re) ^ 2 / (p : ℝ)

/-- Definitional equation for `Pretentious.quadDefect`. -/
theorem quadDefect_def (f : ℕ → ℂ) :
    quadDefect f = fun y ↦ ∑ p ∈ primesInRange 0 y, (1 - (f p).re) ^ 2 / (p : ℝ) := by rfl

/-- Evaluation formula for `Pretentious.quadDefect`. -/
@[simp]
theorem quadDefect_apply (f : ℕ → ℂ) (y : ℝ) :
    quadDefect f y = ∑ p ∈ primesInRange 0 y, (1 - (f p).re) ^ 2 / (p : ℝ) := by rfl

/-- The quadratic defect `Pretentious.quadDefect f y` is nonnegative. -/
theorem quadDefect_nonneg (f : ℕ → ℂ) (y : ℝ) : 0 ≤ quadDefect f y :=
  Finset.sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)

private lemma distanceSq_add_archTwist_ge {f : ℕ → ℂ} (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1)
    (t y : ℝ) :
    (1 / 2 : ℝ) * distanceSq f (fun _ ↦ 1) y + (1 / 16 : ℝ) * quadDefect f y ≤
      distanceSq f (archTwist t) y + distanceSq (fun _ ↦ 1) (archTwist t) y := by
  rw [distanceSq_def, distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def,
    distanceSqOn_def, quadDefect_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpr : p.Prime := (mem_primesInRange.mp hp).1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hw : ‖archTwist t p‖ = 1 := norm_archTwist_of_ne_zero t hpr.ne_zero
  have hpt := one_sub_re_add_ge_half_add_sq (hf p hpr) hw
  have h1 : ((1 : ℂ) * starRingEnd ℂ (archTwist t p)).re = (archTwist t p).re := by
    rw [one_mul, Complex.conj_re]
  have h2 : (f p * starRingEnd ℂ (1 : ℂ)).re = (f p).re := by simp
  rw [h1, h2]
  have hdiv := div_le_div_of_nonneg_right hpt hp_pos.le
  calc (1 / 2 : ℝ) * ((1 - (f p).re) / (p : ℝ)) +
        (1 / 16 : ℝ) * ((1 - (f p).re) ^ 2 / (p : ℝ))
      = ((1 / 2 : ℝ) * (1 - (f p).re) + (1 / 16 : ℝ) * (1 - (f p).re) ^ 2) / (p : ℝ) := by ring
    _ ≤ ((1 - (f p * starRingEnd ℂ (archTwist t p)).re) + (1 - (archTwist t p).re)) / (p : ℝ) :=
        hdiv
    _ = (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) +
          (1 - (archTwist t p).re) / (p : ℝ) := by ring

private lemma one_add_re_ge_quarter_one_sub_re_sq {w : ℂ} (hw : ‖w‖ = 1) :
    (1 / 4 : ℝ) * (1 - (w ^ 2).re) ≤ 1 + w.re := by
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_apply w
    rw [Complex.normSq_eq_norm_sq, hw] at h
    nlinarith
  have hsq_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  nlinarith [sq_nonneg (1 + w.re)]

private lemma distanceSq_neg_one_archTwist_ge (t y : ℝ) :
    (1 / 4 : ℝ) * distanceSq (fun _ ↦ 1) (archTwist (2 * t)) y ≤
      distanceSq (fun _ ↦ -1) (archTwist t) y := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpr : p.Prime := (mem_primesInRange.mp hp).1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hw : ‖archTwist t p‖ = 1 := norm_archTwist_of_ne_zero t hpr.ne_zero
  have h2t : archTwist (2 * t) p = (archTwist t p) ^ 2 := by
    rw [two_mul, archTwist_add, sq]
  have h1 : ((1 : ℂ) * starRingEnd ℂ (archTwist (2 * t) p)).re = ((archTwist t p) ^ 2).re := by
    rw [one_mul, Complex.conj_re, h2t]
  have h2 : ((-1 : ℂ) * starRingEnd ℂ (archTwist t p)).re = -(archTwist t p).re := by
    rw [neg_mul, one_mul, Complex.neg_re, Complex.conj_re]
  rw [h1, h2]
  have hpt := one_add_re_ge_quarter_one_sub_re_sq hw
  have hdiv := div_le_div_of_nonneg_right hpt hp_pos.le
  calc (1 / 4 : ℝ) * ((1 - ((archTwist t p) ^ 2).re) / (p : ℝ))
      = ((1 / 4 : ℝ) * (1 - ((archTwist t p) ^ 2).re)) / (p : ℝ) := by ring
    _ ≤ (1 + (archTwist t p).re) / (p : ℝ) := hdiv
    _ = (1 - -((archTwist t p).re)) / (p : ℝ) := by ring

private lemma distanceSq_neg_one_eq_two_mertens_sub (f : ℕ → ℂ) {y : ℝ} (hy : 0 ≤ y) :
    distanceSq (fun _ ↦ -1) f y =
      2 * EulerProduct.mertensSecondSum y - distanceSq f (fun _ ↦ 1) y := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def,
    EulerProduct.mertensSecondSum_eq, primesInRange_zero_eq_filter_Icc hy,
    ← Nat.primesLE_eq_filter_Icc_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : ((-1 : ℂ) * starRingEnd ℂ (f p)).re = -(f p).re := by
    rw [neg_mul, one_mul, Complex.neg_re, Complex.conj_re]
  have h2 : (f p * starRingEnd ℂ (1 : ℂ)).re = (f p).re := by simp
  rw [h1, h2]; ring

private lemma distanceSq_le_two_mertens {f : ℕ → ℂ} (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    distanceSq f (fun _ ↦ 1) x ≤ 2 * EulerProduct.mertensSecondSum x := by
  have hnn : 0 ≤ distanceSq (fun _ ↦ -1) f x := by
    rw [distanceSq_def]
    exact distanceSqOn_nonneg (fun _ _ ↦ by simp) (fun p hp ↦ hf p (mem_primesInRange.mp hp).1)
  linarith [distanceSq_neg_one_eq_two_mertens_sub f hx]

/-- Uniform Mertens floor lower bound
$1 \le C \log x \exp(-\frac{1}{2}\mathbb{D}^2(f, 1; x))$ for every $1$-bounded sequence on primes
and every $x \ge 2$. -/
theorem exists_one_le_log_mul_exp_neg_half_distanceSq :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℕ → ℂ}, (∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) → ∀ {x : ℝ}, 2 ≤ x →
      1 ≤ C * Real.log x * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) := by
  let B : ℝ := |EulerProduct.meisselMertensConstant| + 30
  refine ⟨Real.exp B, Real.exp_pos B, fun {f} hf {x} hx ↦ ?_⟩
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx_gt : (1 / 2 : ℝ) < Real.log x := hlog2_gt.trans_le (Real.log_le_log two_pos hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hmert := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)).2
  have h15 : 15 / Real.log x ≤ 30 := by rw [div_le_iff₀ hlogx_pos]; linarith
  have hM2_le : EulerProduct.mertensSecondSum x ≤ Real.log (Real.log x) + B := by
    dsimp only [B]; linarith [le_abs_self EulerProduct.meisselMertensConstant]
  have hD_le : distanceSq f (fun _ ↦ 1) x ≤ 2 * Real.log (Real.log x) + 2 * B :=
    (distanceSq_le_two_mertens hf (by linarith)).trans (by linarith)
  have hexp_ge : Real.exp (-Real.log (Real.log x) - B) ≤
      Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) :=
    Real.exp_le_exp.mpr (by linarith)
  have hid : Real.exp B * Real.log x * Real.exp (-Real.log (Real.log x) - B) = 1 := by
    rw [show -Real.log (Real.log x) - B = (-Real.log (Real.log x)) + (-B) by ring,
      Real.exp_add (-Real.log (Real.log x)) (-B), Real.exp_neg, Real.exp_neg,
      Real.exp_log hlogx_pos]
    field_simp
  calc (1 : ℝ) = Real.exp B * Real.log x * Real.exp (-Real.log (Real.log x) - B) := hid.symm
    _ ≤ Real.exp B * Real.log x * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) := by gcongr

private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have h1 : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have h2 : Real.sqrt ((a + b) + c) ≤ Real.sqrt (a + b) + Real.sqrt c := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hc]
    nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg c]
  linarith

private lemma sum_Icc_one_div_le_log_add_one :
    ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1
  | 0, h => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := sum_Icc_one_div_le_log_add_one (m + 1) (Nat.succ_pos m)
    have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm2_pos hm_pos)
      rw [inv_div, Real.log_div hm2_pos.ne' hm_pos.ne'] at h1
      have hsub :
          1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    linarith

private lemma integral_inv_mul_log_pow_four_Ioc {V : ℝ} (hV : 2 ≤ V) :
    ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), (1 : ℝ) / (u * (Real.log u) ^ 4) =
      (7 / 3 : ℝ) * V ^ (-3 : ℤ) := by
  have hab : Real.exp (V / 2) ≤ Real.exp V := Real.exp_le_exp.mpr (by linarith)
  have ha1 : (1 : ℝ) < Real.exp (V / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc (Real.exp (V / 2)) (Real.exp V),
      HasDerivAt (fun r : ℝ ↦ -(1 / 3 : ℝ) * (Real.log r) ^ (-3 : ℤ))
        (1 / (u * (Real.log u) ^ 4)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := ha1.trans_le hu.1
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hlu_pos : 0 < Real.log u := Real.log_pos hu1
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (-3 : ℤ)) ((-3 : ℤ) * (Real.log u) ^ (-3 - 1 : ℤ))
        (Real.log u) := hasDerivAt_zpow (-3) (Real.log u) (Or.inl hlu_pos.ne')
    have hcomp := (hpow.comp u (Real.hasDerivAt_log hu_pos.ne')).const_mul (-(1 / 3 : ℝ))
    refine hcomp.congr_deriv ?_
    norm_num; ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (u * (Real.log u) ^ 4))
      (Set.uIcc (Real.exp (V / 2)) (Real.exp V)) := by
    refine continuousOn_const.div
      (continuousOn_id.mul ((Real.continuousOn_log.mono fun u hu ↦ ?_).pow 4)) fun u hu ↦ ?_
    · rw [Set.uIcc_of_le hab] at hu
      exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
    · rw [Set.uIcc_of_le hab] at hu
      have hu1 : 1 < u := ha1.trans_le hu.1
      exact mul_ne_zero (zero_lt_one.trans hu1).ne' (pow_ne_zero 4 (Real.log_pos hu1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_exp, Real.log_exp]
  have hVne : V ≠ 0 := by linarith
  simp only [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  field_simp; ring

end ElementaryBounds

/-! ### Section 2: Mean-square and dyadic $L^1$ bounds for $\sum_{n \le u} f(n) \log n / n$ -/

section MeanSquareBound

/-- The logarithmically weighted divisor sum
$A_f(u) = \sum_{1 \le n \le u} f(n) \log n / n$. -/
noncomputable def logDivSum (f : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)

/-- Definitional equation for `Pretentious.logDivSum`. -/
theorem logDivSum_def (f : ℕ → ℂ) :
    logDivSum f =
      fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ) := by rfl

/-- Evaluation formula for `Pretentious.logDivSum`. -/
@[simp]
theorem logDivSum_apply (f : ℕ → ℂ) (u : ℝ) :
    logDivSum f u =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ) := by rfl

private lemma measurable_logDivSum (f : ℕ → ℂ) : Measurable (logDivSum f) :=
  (measurable_of_countable (fun N : ℕ ↦
    ∑ n ∈ Finset.Icc 1 N, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ))).comp
    (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)

/-- Trivial upper bound `‖logDivSum f u‖ ≤ 3 * (Real.log u) ^ 2` for `1`-bounded `f` and
`u ≥ 2`. -/
theorem norm_logDivSum_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {u : ℝ} (hu : 2 ≤ u) :
    ‖logDivSum f u‖ ≤ 3 * (Real.log u) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hfl1 : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogu : (1 / 2 : ℝ) < Real.log u := hlog2.trans_le (Real.log_le_log two_pos hu)
  rw [logDivSum_apply]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ‖f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Real.log u * ((1 : ℝ) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff hu_pos.le).mp (Finset.mem_Icc.mp hn).2
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1),
          Complex.norm_natCast, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact (mul_le_of_le_one_left (Real.log_nonneg hn1) (hf n)).trans
          (Real.log_le_log (by linarith) hnu)
    _ = Real.log u * ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log u * (Real.log (⌊u⌋₊ : ℝ) + 1) := by
        gcongr; exact sum_Icc_one_div_le_log_add_one ⌊u⌋₊ hfl1
    _ ≤ Real.log u * (Real.log u + 1) := by
        gcongr; exact Nat.floor_le hu_pos.le
    _ ≤ 3 * (Real.log u) ^ 2 := by nlinarith

private lemma integral_norm_LSeries_vonMangoldt_div_sq_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {V : ℝ} (hV : 2 ≤ V) :
    let σ : ℝ := 1 + 1 / V
    let b : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
    Integrable (fun t : ℝ ↦
        ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
        volume ∧
      ∫ t : ℝ,
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
        Real.pi * (Real.log 4 + 4) ^ 2 * V := by
  intro σ b
  have hV_pos : 0 < V := by linarith
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  have hA_nn : 0 ≤ Real.log 4 + 4 := by positivity
  have hb_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖b k‖ ≤
      (Real.log 4 + 4) * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    have hpsi : ∑ k ∈ Finset.Icc 1 n, ‖b k‖ ≤ (Real.log 4 + 4) * (n : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 n, ‖b k‖
          ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum fun k _ ↦ by
              dsimp only [b]
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf k)
        _ ≤ ∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
              (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        _ = Chebyshev.psi (n : ℝ) := by
            rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        _ ≤ (Real.log 4 + 4) * (n : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
    have hlog_nn : 0 ≤ Real.log (max 1 (n : ℝ)) := Real.log_nonneg (le_max_left 1 _)
    calc ∑ k ∈ Finset.Icc 1 n, ‖b k‖
        ≤ (Real.log 4 + 4) * (n : ℝ) := hpsi
      _ ≤ (Real.log 4 + 4) * (n : ℝ) * (1 + Real.log (max 1 (n : ℝ))) :=
          le_mul_of_one_le_right (mul_nonneg hA_nn (Nat.cast_nonneg n)) (by linarith)
      _ = (Real.log 4 + 4) * (1 + Real.log (max 1 (n : ℝ))) * (n : ℝ) := by ring
  obtain ⟨hint, hplanch⟩ := mellin_plancherel_of_sum_le hA_nn hb_sum hσ_gt1
  refine ⟨hint, ?_⟩
  rw [hplanch]
  have hneg : -(2 / V) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun u : ℝ ↦ (Real.log 4 + 4) ^ 2 * Real.exp (-(2 / V) * u))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have hmeas_b : Measurable (fun u : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n) :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, b n)).comp
      ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp Real.measurable_exp)
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ^ 2 * Real.exp (-2 * σ * u) ≤
        (Real.log 4 + 4) ^ 2 * Real.exp (-(2 / V) * u) := fun u _ ↦ by
    have hsum_le : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ≤
        (Real.log 4 + 4) * Real.exp u := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, ‖b n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 0 ⌊Real.exp u⌋₊, ArithmeticFunction.vonMangoldt n := by
            refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
                fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            dsimp only [b]
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf k)
        _ = Chebyshev.psi (Real.exp u) := (Chebyshev.psi_eq_sum_Icc (Real.exp u)).symm
        _ ≤ (Real.log 4 + 4) * Real.exp u := Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le
    have hsq : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ^ 2 ≤
        (Real.log 4 + 4) ^ 2 * Real.exp (2 * u) := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ^ 2
          ≤ ((Real.log 4 + 4) * Real.exp u) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
        _ = (Real.log 4 + 4) ^ 2 * Real.exp (2 * u) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
    calc ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ^ 2 * Real.exp (-2 * σ * u)
        ≤ (Real.log 4 + 4) ^ 2 * Real.exp (2 * u) * Real.exp (-2 * σ * u) := by gcongr
      _ = (Real.log 4 + 4) ^ 2 * Real.exp (-(2 / V) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [σ]; ring
  have hint_lhs : IntegrableOn
      (fun u : ℝ ↦ ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ^ 2 * Real.exp (-2 * σ * u))
      (Set.Ioi (0 : ℝ)) volume :=
    hdom.mono' ((hmeas_b.norm.pow_const 2).mul
      (Real.measurable_exp.comp (measurable_const_mul _))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact hpt u hu)
  have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hdom measurableSet_Ioi hpt
  have heval : ∫ u in Set.Ioi (0 : ℝ), (Real.log 4 + 4) ^ 2 * Real.exp (-(2 / V) * u) =
      (Real.log 4 + 4) ^ 2 * (V / 2) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero]
    field_simp
  calc 2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ),
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, b n‖ ^ 2 * Real.exp (-2 * σ * u)
      ≤ 2 * Real.pi * ((Real.log 4 + 4) ^ 2 * (V / 2)) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Real.pi * (Real.log 4 + 4) ^ 2 * V := by ring

private lemma LSeries_logDiv_eq_logMul (f : ℕ → ℂ) (σ' t : ℝ) :
    LSeries (fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ))
        ((σ' : ℂ) + Complex.I * (t : ℂ)) =
      LSeries (fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ))
        (((1 + σ' : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
  simp only [LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term_zero]
  · simp only [LSeries.term_of_ne_zero hn0, div_div]
    congr 1
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [show (((1 + σ' : ℝ) : ℂ) + Complex.I * (t : ℂ)) =
        (1 : ℂ) + ((σ' : ℂ) + Complex.I * (t : ℂ)) by push_cast; ring,
      Complex.cpow_add (1 : ℂ) ((σ' : ℂ) + Complex.I * (t : ℂ)) hnc, Complex.cpow_one]

private lemma integrable_norm_LSeries_logMul_div_sigma' {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {V : ℝ} (hV : 2 ≤ V) :
    let σ' : ℝ := 1 / V
    let σ : ℝ := 1 + 1 / V
    let a_mul : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
    Integrable (fun t : ℝ ↦
        ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
        volume ∧
      Integrable (fun t : ℝ ↦
        ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
        volume := by
  intro σ' σ a_mul
  have hV_pos : 0 < V := by linarith
  have hσ'_pos : 0 < σ' := by positivity
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ_le2 : σ ≤ 2 := by
    dsimp only [σ]; linarith [(div_le_one hV_pos).mpr (by linarith : 1 ≤ V)]
  have ha_mul_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a_mul k‖ ≤
      1 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    calc ∑ k ∈ Finset.Icc 1 n, ‖a_mul k‖
        ≤ ∑ _ ∈ Finset.Icc 1 n, Real.log (max 1 (n : ℝ)) := Finset.sum_le_sum fun k hk ↦ by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkn : (k : ℝ) ≤ max 1 (n : ℝ) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (le_max_right 1 _)
          dsimp only [a_mul]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hk1)]
          exact (mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
            (Real.log_le_log (by positivity) hkn)
      _ = (n : ℝ) * Real.log (max 1 (n : ℝ)) := by simp
      _ ≤ 1 * (1 + Real.log (max 1 (n : ℝ))) * (n : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hF_int : Integrable (fun t : ℝ ↦
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
      volume := (mellin_plancherel_of_sum_le zero_le_one ha_mul_sum hσ_gt1).1
  refine ⟨?_, hF_int⟩
  have hG_cont : Continuous (fun t : ℝ ↦
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
    have habsc : LSeries.abscissaOfAbsConv a_mul ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦ ?_
      have hε : 0 < (x - 1) / 2 := by linarith
      refine Summable.of_norm_bounded
        ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + (x - 1) / 2)).mul_left
          (1 / ((x - 1) / 2))) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero, one_div]
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        simp only [LSeries.term_of_ne_zero hn0, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        have h1 : Real.log (n : ℝ) ≤ (1 / ((x - 1) / 2)) * (n : ℝ) ^ ((x - 1) / 2) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((x - 1) / 2))
          rw [Real.log_rpow hn_pos] at h; rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
        have ha_le : ‖a_mul n‖ ≤ Real.log (n : ℝ) := by
          dsimp only [a_mul]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0))]
          exact mul_le_of_le_one_left
            (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)) (hf n)
        have hpow : (n : ℝ) ^ x = (n : ℝ) ^ ((x - 1) / 2) * (n : ℝ) ^ (1 + (x - 1) / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hpow]
        exact (div_le_div_of_nonneg_right (ha_le.trans h1) (by positivity)).trans_eq (by
          have := (Real.rpow_pos_of_pos hn_pos ((x - 1) / 2)).ne'; field_simp)
    have hdiff : DifferentiableOn ℂ (LSeries a_mul) {s : ℂ | (1 : EReal) < s.re} :=
      (LSeries_differentiableOn a_mul).mono fun s hs ↦ lt_of_le_of_lt habsc hs
    have hnum : Continuous fun t : ℝ ↦ LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) :=
      hdiff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        change (1 : EReal) < (((σ : ℂ) + Complex.I * (t : ℂ)).re : EReal)
        rw [show ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ by simp]; exact_mod_cast hσ_gt1
    have hden_ne : ∀ t : ℝ, (σ' : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun t h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (hnum.div (by fun_prop) hden_ne).norm.pow 2
  have hmeas1 : MeasurableSet {t : ℝ | |t| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have h1 : IntegrableOn (fun t : ℝ ↦
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
      {t : ℝ | |t| ≤ 1} volume :=
    hG_cont.integrableOn_Icc (a := -1) (b := 1) |>.mono_set fun t ht ↦ abs_le.mp ht
  have h2 : IntegrableOn (fun t : ℝ ↦
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
      {t : ℝ | |t| ≤ 1}ᶜ volume := by
    refine (hF_int.const_mul 5).integrableOn.mono' hG_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem hmeas1.compl fun t ht ↦ ?_)
    have ht1 : 1 < |t| := not_le.mp ht
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, div_pow, norm_div, div_pow]
    have hnum : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hden : ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ' ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hrat :
        ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 / ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 ≤ 5 := by
      rw [hnum, hden, div_le_iff₀ (by positivity)]
      have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
      nlinarith [sq_nonneg σ']
    have hs_ne : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    calc ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
            ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2
        = (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 / ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) *
            (‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
              ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) := by field_simp
      _ ≤ 5 * (‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
            ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
  rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self {t : ℝ | |t| ≤ 1}]
  exact h1.union h2

private lemma region_one_bound {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {C₀ C₁ V : ℝ} (hC₀ : 0 < C₀) (hV : 2 ≤ V)
    (hL0 : ∀ t : ℝ, ‖LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))‖ ≤
      C₀ * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V)))
    (harch : ∀ t : ℝ, |t| ≤ 100 →
      |distanceSq (fun _ ↦ 1) (archTwist t) (Real.exp V) - Real.log (1 + |t| * V)| ≤ C₁) :
    let σ' : ℝ := 1 / V
    let σ : ℝ := 1 + 1 / V
    let y : ℝ := Real.exp V
    let a_mul : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
    ∫ t in {t : ℝ | |t| ≤ 100},
        ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      (4 * C₀ ^ 2 * Real.exp (2 * C₁) * 10004 * Real.pi * (Real.log 4 + 4) ^ 2) *
        (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)) := by
  intro σ' σ y a_mul
  have hV_pos : 0 < V := by linarith
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  have hσ_le2 : σ ≤ 2 := by
    dsimp only [σ]; linarith [(div_le_one hV_pos).mpr (by linarith : 1 ≤ V)]
  let b : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hG_int := (integrable_norm_LSeries_logMul_div_sigma' hf hV).1
  obtain ⟨hLam_int, hLam_le⟩ := integral_norm_LSeries_vonMangoldt_div_sq_le hf hV
  set M₁ : ℝ := 4 * C₀ ^ 2 * Real.exp (2 * C₁) * V ^ 4 *
    Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)
  have hS₁m : MeasurableSet {t : ℝ | |t| ≤ 100} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hpt1 : ∀ t ∈ {t : ℝ | |t| ≤ 100},
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
        (M₁ * 10004) *
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
    fun t ht ↦ by
      have hht : |t| ≤ 100 := ht
      have hs_re : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ_gt1
      have hfact := LSeries_logMul_eq_mul_vonMangoldt hf_cm hf hs_re
      have hL_f : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C₀ * V * Real.exp (-distanceSq f (archTwist t) y) := by simpa [σ, y] using hL0 t
      have hD_comb := distanceSq_add_archTwist_ge (fun p _ ↦ hf p) t y
      have hD_arch := (abs_le.mp (harch t hht)).2
      have h1t_pos : 0 < 1 + |t| * V := by positivity
      have hexp_f : Real.exp (-distanceSq f (archTwist t) y) ≤
          Real.exp C₁ * (1 + |t| * V) *
            Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y) := by
        calc Real.exp (-distanceSq f (archTwist t) y)
            ≤ Real.exp (C₁ + Real.log (1 + |t| * V) +
                (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp C₁ * (1 + |t| * V) *
                Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_log h1t_pos]
      have hden_ge : (1 + |t| * V) / (2 * V) ≤ ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ := by
        have h1 : σ' ≤ ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ := by
          simpa using Complex.re_le_norm ((σ' : ℂ) + Complex.I * (t : ℂ))
        have h2 : |t| ≤ ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm ((σ' : ℂ) + Complex.I * (t : ℂ))
        have : (1 + |t| * V) / (2 * V) = (σ' + |t|) / 2 := by dsimp only [σ']; field_simp
        linarith
      have hLf_div : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ /
          ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ≤
          2 * C₀ * Real.exp C₁ * V ^ 2 *
            Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y) := by
        have hnum_le : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            (C₀ * Real.exp C₁ * V *
              Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y)) *
              (1 + |t| * V) := by
          calc ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖
              ≤ C₀ * V * Real.exp (-distanceSq f (archTwist t) y) := hL_f
            _ ≤ C₀ * V * (Real.exp C₁ * (1 + |t| * V) *
                  Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y -
                    (1 / 16) * quadDefect f y)) :=
                mul_le_mul_of_nonneg_left hexp_f (by positivity)
            _ = _ := by ring
        calc ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ /
                ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖
            ≤ ((C₀ * Real.exp C₁ * V *
                Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y)) *
                (1 + |t| * V)) / ((1 + |t| * V) / (2 * V)) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 2 * C₀ * Real.exp C₁ * V ^ 2 *
                Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y) := by
              field_simp
      have hLf_sq : (‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ /
          ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖) ^ 2 ≤ M₁ := by
        calc (‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ /
                ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖) ^ 2
            ≤ (2 * C₀ * Real.exp C₁ * V ^ 2 *
                Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y -
                  (1 / 16) * quadDefect f y)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hLf_div 2
          _ = M₁ := by
              dsimp only [M₁]
              rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ←
                  Real.exp_natCast_mul]
              push_cast
              rw [show (2 : ℝ) * (-(1 / 2) * distanceSq f (fun _ ↦ 1) y -
                  (1 / 16) * quadDefect f y) =
                -distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y by ring]
              ring
      have hs_sq_le : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 ≤ 10004 := by
        have hns : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        have ht2 : t ^ 2 ≤ 10000 := by
          have : |t| ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) hht 2
          rw [sq_abs] at this; linarith
        have hσ2 : σ ^ 2 ≤ 4 := by nlinarith
        linarith
      have hs_ne : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ≠ 0 :=
        (norm_pos_iff.mpr fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this; linarith).ne'
      rw [hfact, norm_div, norm_mul, mul_div_right_comm, mul_pow]
      have hLam_eq : ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 =
          ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 *
            ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) /
              ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
        rw [norm_div, div_pow]; field_simp
      rw [hLam_eq]
      calc (‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ /
              ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖) ^ 2 *
            (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 *
              ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) /
                ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
          ≤ M₁ * (10004 * ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) /
              ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by gcongr
        _ = (M₁ * 10004) * ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) /
              ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by ring
  calc ∫ t in {t : ℝ | |t| ≤ 100},
          ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
      ≤ ∫ t in {t : ℝ | |t| ≤ 100}, (M₁ * 10004) *
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hG_int.integrableOn
          (hLam_int.const_mul (M₁ * 10004)).integrableOn hS₁m hpt1
    _ = (M₁ * 10004) * ∫ t in {t : ℝ | |t| ≤ 100},
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (M₁ * 10004) * ∫ t : ℝ,
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_le_integral hLam_int (.of_forall fun _ ↦ sq_nonneg _))
          (by positivity)
    _ ≤ (M₁ * 10004) * (Real.pi * (Real.log 4 + 4) ^ 2 * V) := by gcongr
    _ = (4 * C₀ ^ 2 * Real.exp (2 * C₁) * 10004 * Real.pi * (Real.log 4 + 4) ^ 2) *
          (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)) := by
        dsimp only [M₁]; ring

private lemma region_two_bound {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {C₀ V : ℝ} (hC₀ : 0 < C₀) (hV : 10000 ≤ V)
    (hL0 : ∀ t : ℝ, ‖LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))‖ ≤
      C₀ * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V)))
    (hrep : ∀ t : ℝ, 100 ≤ |t| → |t| ≤ V →
      (1 / 4 : ℝ) * Real.log V ≤ distanceSq (fun _ ↦ 1) (archTwist t) (Real.exp V)) :
    let σ' : ℝ := 1 / V
    let σ : ℝ := 1 + 1 / V
    let y : ℝ := Real.exp V
    let C_M : ℝ := |EulerProduct.meisselMertensConstant| + 1
    let a_mul : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
    ∫ t in {t : ℝ | 100 < |t| ∧ |t| ≤ Real.sqrt V},
        ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      (2 * C₀ ^ 2 * Real.exp (4 * C_M) * Real.pi * (Real.log 4 + 4) ^ 2) *
        (V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) := by
  intro σ' σ y C_M a_mul
  have hV_pos : 0 < V := by linarith
  have hV2 : 2 ≤ V := by linarith
  have hy2 : 2 ≤ y := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hlogy : Real.log y = V := Real.log_exp V
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  have hσ_le2 : σ ≤ 2 := by
    dsimp only [σ]; linarith [(div_le_one hV_pos).mpr (by linarith : 1 ≤ V)]
  let b : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hG_int := (integrable_norm_LSeries_logMul_div_sigma' hf hV2).1
  obtain ⟨hLam_int, hLam_le⟩ := integral_norm_LSeries_vonMangoldt_div_sq_le hf hV2
  have hmert_y : EulerProduct.mertensSecondSum y ≤ Real.log V + C_M := by
    have hm := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy2)).2
    rw [hlogy] at hm
    have h15 : 15 / V ≤ 1 := by rw [div_le_one hV_pos]; linarith
    dsimp only [C_M]; linarith [le_abs_self EulerProduct.meisselMertensConstant]
  set M₂ : ℝ := C₀ ^ 2 * Real.exp (4 * C_M) * V ^ (127 / 32 : ℝ) *
    Real.exp (-distanceSq f (fun _ ↦ 1) y)
  have hS₂m : MeasurableSet {t : ℝ | 100 < |t| ∧ |t| ≤ Real.sqrt V} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have h2U_le : 2 * Real.sqrt V ≤ V := by
    have hsq : (2 * Real.sqrt V) ^ 2 ≤ V ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hV_pos.le]; nlinarith
    nlinarith [sq_nonneg (V - 2 * Real.sqrt V), Real.sqrt_nonneg V]
  have hpt2 : ∀ t ∈ {t : ℝ | 100 < |t| ∧ |t| ≤ Real.sqrt V},
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
        (2 * M₂) *
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
    fun t ht ↦ by
      have ht100 : 100 < |t| := ht.1
      have htU : |t| ≤ Real.sqrt V := ht.2
      have h2t_ge : 100 ≤ |2 * t| := by rw [abs_mul, abs_of_pos two_pos]; linarith
      have h2t_le : |2 * t| ≤ V := by rw [abs_mul, abs_of_pos two_pos]; linarith
      have hrep2t := hrep (2 * t) h2t_ge h2t_le
      have hneg1 : (1 / 16 : ℝ) * Real.log V ≤ distanceSq (fun _ ↦ -1) (archTwist t) y :=
        (by linarith : (1 / 16 : ℝ) * Real.log V ≤
            (1 / 4 : ℝ) * distanceSq (fun _ ↦ 1) (archTwist (2 * t)) y).trans
          (distanceSq_neg_one_archTwist_ge t y)
      have htri := distance_triangle (f := fun _ ↦ -1) (g := f) (h := archTwist t) (x := y)
        (fun _ _ ↦ by simp) (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t p)
      have hsq_tri : distanceSq (fun _ ↦ -1) (archTwist t) y ≤
          2 * distanceSq (fun _ ↦ -1) f y + 2 * distanceSq f (archTwist t) y := by
        have h1 : (distance (fun _ ↦ -1) (archTwist t) y) ^ 2 =
            distanceSq (fun _ ↦ -1) (archTwist t) y := by
          rw [distance_def, distanceSq_def]
          exact sq_distanceOn (fun _ _ ↦ by simp) (fun p _ ↦ norm_archTwist_le_one t p)
        have h2 : (distance (fun _ ↦ -1) f y) ^ 2 = distanceSq (fun _ ↦ -1) f y := by
          rw [distance_def, distanceSq_def]
          exact sq_distanceOn (fun _ _ ↦ by simp) (fun p _ ↦ hf p)
        have h3 : (distance f (archTwist t) y) ^ 2 = distanceSq f (archTwist t) y := by
          rw [distance_def, distanceSq_def]
          exact sq_distanceOn (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t p)
        have hsq := pow_le_pow_left₀ (distance_nonneg _ _ _) htri 2
        nlinarith [sq_nonneg (distance (fun _ ↦ -1) f y - distance f (archTwist t) y)]
      have hDneg_eq := distanceSq_neg_one_eq_two_mertens_sub f (by linarith : 0 ≤ y)
      have hD_nn : 0 ≤ distanceSq f (archTwist t) y := by
        rw [distanceSq_def]
        exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t p)
      have h2D_low : distanceSq f (fun _ ↦ 1) y - (63 / 32 : ℝ) * Real.log V - 2 * C_M ≤
          2 * distanceSq f (archTwist t) y := by linarith
      have hLf_sq : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤ M₂ := by
        have hLf' : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C₀ * V * Real.exp (-distanceSq f (archTwist t) y) := by simpa [σ, y] using hL0 t
        have hpow : V ^ (2 : ℕ) * V ^ (63 / 32 : ℝ) = V ^ (127 / 32 : ℝ) := by
          rw [← Real.rpow_natCast V 2, ← Real.rpow_add hV_pos]; norm_num
        have hCM_nn : 0 ≤ C_M := by positivity
        calc ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
            ≤ (C₀ * V * Real.exp (-distanceSq f (archTwist t) y)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hLf' 2
          _ = C₀ ^ 2 * V ^ 2 * Real.exp (-2 * distanceSq f (archTwist t) y) := by
              rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; push_cast
              rw [show (2 : ℝ) * -distanceSq f (archTwist t) y =
                -2 * distanceSq f (archTwist t) y by ring]
          _ ≤ C₀ ^ 2 * V ^ 2 *
                Real.exp (2 * C_M + (63 / 32 : ℝ) * Real.log V -
                  distanceSq f (fun _ ↦ 1) y) := by gcongr; linarith
          _ = C₀ ^ 2 * Real.exp (2 * C_M) * (V ^ 2 * V ^ (63 / 32 : ℝ)) *
                Real.exp (-distanceSq f (fun _ ↦ 1) y) := by
              rw [show 2 * C_M + (63 / 32 : ℝ) * Real.log V - distanceSq f (fun _ ↦ 1) y =
                  2 * C_M + (63 / 32 : ℝ) * Real.log V + (-distanceSq f (fun _ ↦ 1) y) by ring,
                Real.exp_add (2 * C_M + _), Real.exp_add (2 * C_M),
                mul_comm (63 / 32 : ℝ) (Real.log V), ← Real.rpow_def_of_pos hV_pos]
              ring
          _ ≤ M₂ := by rw [hpow]; dsimp only [M₂]; gcongr; linarith
      have hnum : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hden : ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ' ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hrat2 : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 /
          ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 ≤ 2 := by
        rw [hnum, hden, div_le_iff₀ (by positivity)]
        have ht2 : 10000 ≤ t ^ 2 := by
          have : 100 ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) ht100.le 2
          rw [sq_abs] at this; linarith
        nlinarith [sq_nonneg σ']
      have hs_re : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ_gt1
      have hfact := LSeries_logMul_eq_mul_vonMangoldt hf_cm hf hs_re
      have hs_ne : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
      rw [hfact, norm_div, norm_mul, div_pow, mul_pow]
      have hrew : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 *
            ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
            ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 =
          (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 / ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) *
            ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 *
            ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) /
              ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
        rw [norm_div, div_pow]; field_simp
      rw [hrew]
      have hmul : (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 / ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) *
          ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤ 2 * M₂ :=
        mul_le_mul hrat2 hLf_sq (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  calc ∫ t in {t : ℝ | 100 < |t| ∧ |t| ≤ Real.sqrt V},
          ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
      ≤ ∫ t in {t : ℝ | 100 < |t| ∧ |t| ≤ Real.sqrt V}, (2 * M₂) *
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hG_int.integrableOn
          (hLam_int.const_mul (2 * M₂)).integrableOn hS₂m hpt2
    _ = (2 * M₂) * ∫ t in {t : ℝ | 100 < |t| ∧ |t| ≤ Real.sqrt V},
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * M₂) * ∫ t : ℝ,
          ‖LSeries b ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_le_integral hLam_int (.of_forall fun _ ↦ sq_nonneg _))
          (by positivity)
    _ ≤ (2 * M₂) * (Real.pi * (Real.log 4 + 4) ^ 2 * V) := by gcongr
    _ = (2 * C₀ ^ 2 * Real.exp (4 * C_M) * Real.pi * (Real.log 4 + 4) ^ 2) *
          (V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) := by
        dsimp only [M₂]
        have hpow : V ^ (127 / 32 : ℝ) * V = V ^ (159 / 32 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one V]
          rw [← Real.rpow_add hV_pos]; norm_num
        calc 2 * (C₀ ^ 2 * Real.exp (4 * C_M) * V ^ (127 / 32 : ℝ) *
              Real.exp (-distanceSq f (fun _ ↦ 1) y)) * (Real.pi * (Real.log 4 + 4) ^ 2 * V)
            = 2 * C₀ ^ 2 * Real.exp (4 * C_M) * Real.pi * (Real.log 4 + 4) ^ 2 *
                ((V ^ (127 / 32 : ℝ) * V) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) := by ring
          _ = _ := by rw [hpow]

private lemma region_three_bound {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {V : ℝ} (hV : 10000 ≤ V) :
    let σ' : ℝ := 1 / V
    let σ : ℝ := 1 + 1 / V
    let a_mul : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
    ∫ t in {t : ℝ | Real.sqrt V < |t|},
        ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      20096 * V ^ 2 := by
  intro σ' σ a_mul
  have hV_pos : 0 < V := by linarith
  have hV2 : 2 ≤ V := by linarith
  have hσ_le2 : σ ≤ 2 := by
    dsimp only [σ]; linarith [(div_le_one hV_pos).mpr (by linarith : 1 ≤ V)]
  set U : ℝ := Real.sqrt V
  have hU100 : 100 ≤ U := by rw [Real.le_sqrt (by norm_num) hV_pos.le]; linarith
  have hU_sq : U ^ 2 = V := Real.sq_sqrt hV_pos.le
  obtain ⟨hG_int, hF_int⟩ := integrable_norm_LSeries_logMul_div_sigma' hf hV2
  have hS₃m : MeasurableSet {t : ℝ | U < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpt3 : ∀ t ∈ {t : ℝ | U < |t|},
      ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
        2 * ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := fun t ht ↦ by
    have ht100 : 100 < |t| := lt_of_le_of_lt hU100 ht
    have hnum : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hden : ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ' ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hrat2 :
        ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 / ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 ≤ 2 := by
      rw [hnum, hden, div_le_iff₀ (by positivity)]
      have ht2 : 10000 ≤ t ^ 2 := by
        have : 100 ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) ht100.le 2
        rw [sq_abs] at this; linarith
      nlinarith [sq_nonneg σ']
    have hs_ne : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h ↦ by
        have := congrArg Complex.re h; simp only [add_re, ofReal_re, mul_re, I_re, zero_mul,
          I_im, ofReal_im, mul_zero, sub_self, add_zero, zero_re] at this
        dsimp only [σ] at this; linarith [show (0 : ℝ) < 1 / V by positivity]
    rw [norm_div, div_pow, norm_div, div_pow]
    calc ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
            ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2
        = (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 / ‖(σ' : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) *
            (‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
              ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) := by field_simp
      _ ≤ 2 * (‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
            ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hrat2 (by positivity)
  have htail := setIntegral_abs_gt_norm_LSeries_logMul_div_sq_le hf hV2 (by linarith : 1 / 2 ≤ U)
  calc ∫ t in {t : ℝ | U < |t|},
          ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
      ≤ ∫ t in {t : ℝ | U < |t|}, 2 * ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hG_int.integrableOn
          (hF_int.const_mul 2).integrableOn hS₃m hpt3
    _ = 2 * ∫ t in {t : ℝ | U < |t|}, ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := MeasureTheory.integral_const_mul _ _
    _ ≤ 2 * (2048 / U + 8000 * V ^ 3 / U ^ 2) := by gcongr
    _ ≤ 20096 * V ^ 2 := by
        rw [hU_sq]
        have h1 : 2048 / U ≤ 2048 * V ^ 2 := by
          have hU1 : 1 ≤ U := by linarith
          have hV1 : 1 ≤ V ^ 2 := by nlinarith
          calc 2048 / U ≤ 2048 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hU1
            _ = 2048 := by norm_num
            _ ≤ 2048 * V ^ 2 := by nlinarith
        have h2 : 8000 * V ^ 3 / V = 8000 * V ^ 2 := by field_simp
        linarith

/-- Dyadic $L^2$ mean-square bound for `Pretentious.logDivSum` on `(exp (V / 2), exp V]` with
quadratic defect saving in the main term. -/
theorem exists_dyadic_L2_logDivSum_bound :
    ∃ V₀ K : ℝ, 10000 ≤ V₀ ∧ 0 < K ∧
      ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ {V : ℝ}, V₀ ≤ V →
          let y := Real.exp V
          ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ ^ 2 / u ≤
            K * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
              V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ 2) := by
  obtain ⟨C₀, hC₀, hL0⟩ := exists_norm_LSeries_le_log_mul_exp_neg_distanceSq
  obtain ⟨C₁, hC₁, harch⟩ :=
    exists_abs_distanceSq_one_archTwist_sub_log_le (T := 100) (by norm_num)
  obtain ⟨X₀, hX₀, hrep⟩ := exists_quarter_log_log_le_distanceSq_one_archTwist_of_le_log_rpow 1
  set V₀ : ℝ := max 10000 (Real.log X₀)
  set C_M : ℝ := |EulerProduct.meisselMertensConstant| + 1
  set K₁ : ℝ := 4 * C₀ ^ 2 * Real.exp (2 * C₁) * 10004 * Real.pi * (Real.log 4 + 4) ^ 2
  set K₂ : ℝ := 2 * C₀ ^ 2 * Real.exp (4 * C_M) * Real.pi * (Real.log 4 + 4) ^ 2
  set Kmax : ℝ := max K₁ (max K₂ 20096)
  set K : ℝ := Real.exp 2 / (2 * Real.pi) * Kmax
  refine ⟨V₀, K, le_max_left _ _, by positivity, fun {f} hf_cm hf {V} hV ↦ ?_⟩
  intro y
  have hV10000 : 10000 ≤ V := (le_max_left _ _).trans hV
  have hV_pos : 0 < V := by linarith
  have hV2 : 2 ≤ V := by linarith
  have hy_ge_X₀ : X₀ ≤ y := by
    calc X₀ = Real.exp (Real.log X₀) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp V := Real.exp_le_exp.mpr ((le_max_right _ _).trans hV)
  have hy3 : 3 ≤ y := hX₀.trans hy_ge_X₀
  have hy2 : 2 ≤ y := by linarith
  have hlogy : Real.log y = V := Real.log_exp V
  set σ' : ℝ := 1 / V
  set σ : ℝ := 1 + 1 / V
  let a : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)
  let a_mul : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  set r : ℝ := 1 / (2 * V)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < σ' := by
    dsimp only [r, σ']; exact one_div_lt_one_div_of_lt hV_pos (by linarith)
  set M : ℝ := (2 / r + 1) * (2 / r)
  have hM_pos : 0 < M := by positivity
  have ha_bound : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ M * (n : ℝ) ^ r := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Order.lt_one_iff, Icc_eq_empty_of_lt, sum_empty, CharP.cast_eq_zero]; positivity
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlog_r : Real.log (n : ℝ) ≤ (2 / r) * (n : ℝ) ^ (r / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (r / 2))
        rw [Real.log_rpow hn_pos] at h1
        have hr2 : 0 < r / 2 := by positivity
        rw [show 2 / r = (r / 2)⁻¹ by field_simp, inv_mul_eq_div, le_div_iff₀ hr2]; linarith
      have hr2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (r / 2) := Real.one_le_rpow hn_ge1 (by positivity)
      have hsum_le : ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ) + 1) := by
        calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖
            ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (n : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
              dsimp only [a]
              rw [norm_div, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_nonneg hk1), Complex.norm_natCast, mul_one_div]
              exact div_le_div_of_nonneg_right
                ((mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
                  (Real.log_le_log (by linarith) hkn)) (by linarith)
          _ = Real.log (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one n hn1)
                (Real.log_nonneg hn_ge1)
      calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖
          ≤ Real.log (n : ℝ) * (Real.log (n : ℝ) + 1) := hsum_le
        _ ≤ ((2 / r) * (n : ℝ) ^ (r / 2)) * ((2 / r) * (n : ℝ) ^ (r / 2) + (n : ℝ) ^ (r / 2)) :=
            mul_le_mul hlog_r (by linarith) (by linarith [Real.log_nonneg hn_ge1]) (by positivity)
        _ = M * ((n : ℝ) ^ (r / 2) * (n : ℝ) ^ (r / 2)) := by dsimp only [M]; ring
        _ = M * (n : ℝ) ^ r := by rw [← Real.rpow_add hn_pos, show r / 2 + r / 2 = r by ring]
  have hplanch := integral_norm_LSeries_div_sq_eq hM_pos hr_pos.le hr_lt ha_bound
  let G : ℝ → ℝ := fun t ↦
    ‖LSeries a_mul ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  have hplanch' : ∫ t : ℝ, G t =
      2 * Real.pi * ∫ u in Set.Ioi (1 : ℝ), ‖logDivSum f u‖ ^ 2 / u ^ (2 * σ' + 1) := by
    have hcongr : (fun t : ℝ ↦
        ‖LSeries a ((σ' : ℂ) + Complex.I * (t : ℂ)) /
          ((σ' : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) = G := by
      ext t; dsimp only [G, a, a_mul, σ]; rw [LSeries_logDiv_eq_logMul f σ' t]
    rwa [hcongr] at hplanch
  have hG_int : Integrable G volume := (integrable_norm_LSeries_logMul_div_sigma' hf hV2).1
  set U : ℝ := Real.sqrt V
  have hU100 : 100 ≤ U := by rw [Real.le_sqrt (by norm_num) hV_pos.le]; linarith
  let S₁ : Set ℝ := {t : ℝ | |t| ≤ 100}
  let S₂ : Set ℝ := {t : ℝ | 100 < |t| ∧ |t| ≤ U}
  let S₃ : Set ℝ := {t : ℝ | U < |t|}
  have hS₁m : MeasurableSet S₁ := measurableSet_le continuous_abs.measurable measurable_const
  have hS₂m : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hsplit : ∫ t : ℝ, G t = (∫ t in S₁, G t) + (∫ t in S₂, G t) + ∫ t in S₃, G t := by
    have h12 : S₁ ∪ S₂ = {t : ℝ | |t| ≤ U} := by
      ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, S₁, S₂]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans hU100) (fun h2 ↦ h2.2),
        fun h ↦ (le_or_gt |t| 100).elim Or.inl fun hgt ↦ Or.inr ⟨hgt, h⟩⟩
    have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun t h1 h2 ↦ by
      change |t| ≤ 100 at h1; change 100 < |t| ∧ |t| ≤ U at h2; linarith [h1, h2.1]
    have hcompl : S₃ = (S₁ ∪ S₂)ᶜ := by rw [h12]; ext t; simp [S₃, not_le]
    rw [hcompl, ← MeasureTheory.integral_add_compl (hS₁m.union hS₂m) hG_int,
      MeasureTheory.setIntegral_union hdisj12 hS₂m hG_int.integrableOn hG_int.integrableOn]
  have hReg1 := region_one_bound hf_cm hf hC₀ hV2
    (fun t ↦ by have h := hL0 hf_cm.isMultiplicative hf hy2 t; rw [hlogy] at h; simpa using h)
    (fun t ht ↦ by have h := harch ht hy3; rwa [hlogy] at h)
  have hReg2 := region_two_bound hf_cm hf hC₀ hV10000
    (fun t ↦ by have h := hL0 hf_cm.isMultiplicative hf hy2 t; rw [hlogy] at h; simpa using h)
    (fun t h1 h2 ↦ by
      have h := hrep hy_ge_X₀ h1 (by rw [hlogy, Real.rpow_one]; exact h2)
      rwa [hlogy] at h)
  have hReg3 := region_three_bound hf hV10000
  have htot : ∫ t : ℝ, G t ≤
      Kmax * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
        V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ 2) := by
    rw [hsplit]
    have hK₁ : K₁ ≤ Kmax := le_max_left _ _
    have hK₂ : K₂ ≤ Kmax := (le_max_left _ _).trans (le_max_right _ _)
    have hK₃ : 20096 ≤ Kmax := (le_max_right _ _).trans (le_max_right _ _)
    calc (∫ t in S₁, G t) + (∫ t in S₂, G t) + ∫ t in S₃, G t
        ≤ K₁ * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)) +
            K₂ * (V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) +
            20096 * V ^ 2 := by gcongr
      _ ≤ Kmax * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)) +
            Kmax * (V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) +
            Kmax * V ^ 2 := by gcongr
      _ = _ := by ring
  have hLHS_int : IntegrableOn (fun u : ℝ ↦ ‖logDivSum f u‖ ^ 2 / u ^ (2 * σ' + 1))
      (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ M ^ 2 * u ^ (-(1 + 1 / V))) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [show (0 : ℝ) < 1 / V by positivity])
        zero_lt_one).const_mul _
    refine hdom.mono' (((measurable_logDivSum f).norm.pow_const 2).div
      (measurable_id.pow_const _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hu_pos.le _))]
    have hAu : ‖logDivSum f u‖ ≤ M * u ^ r :=
      ((norm_sum_le _ _).trans (ha_bound ⌊u⌋₊)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hu_pos.le) hr_pos.le) hM_pos.le)
    calc ‖logDivSum f u‖ ^ 2 / u ^ (2 * σ' + 1)
        ≤ (M * u ^ r) ^ 2 / u ^ (2 * σ' + 1) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hAu 2)
            (Real.rpow_nonneg hu_pos.le _)
      _ = M ^ 2 * u ^ (-(1 + 1 / V)) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ r) 2, ← Real.rpow_mul hu_pos.le,
            mul_div_assoc, ← Real.rpow_sub hu_pos]
          congr 2; dsimp only [r, σ']; push_cast; field_simp; ring
  have hshell_sub : Set.Ioc (Real.exp (V / 2)) y ⊆ Set.Ioi (1 : ℝ) := fun u hu ↦
    (Real.one_lt_exp_iff.mpr (by linarith)).trans hu.1
  have hshell_pt : ∀ u ∈ Set.Ioc (Real.exp (V / 2)) y,
      Real.exp (-2) * (‖logDivSum f u‖ ^ 2 / u) ≤ ‖logDivSum f u‖ ^ 2 / u ^ (2 * σ' + 1) :=
    fun u hu ↦ by
      have hu_pos : 0 < u := (Real.exp_pos _).trans hu.1
      have hu_pow : u ^ (2 * σ' + 1) ≤ Real.exp 2 * u := by
        rw [Real.rpow_add hu_pos, Real.rpow_one]
        have h1 : u ^ (2 * σ') ≤ y ^ (2 * σ') :=
          Real.rpow_le_rpow hu_pos.le hu.2 (by positivity)
        have h2 : y ^ (2 * σ') = Real.exp 2 := by
          dsimp only [y, σ']; rw [← Real.exp_mul]; congr 1; field_simp
        nlinarith
      calc Real.exp (-2) * (‖logDivSum f u‖ ^ 2 / u)
          = ‖logDivSum f u‖ ^ 2 / (Real.exp 2 * u) := by rw [Real.exp_neg]; field_simp
        _ ≤ ‖logDivSum f u‖ ^ 2 / u ^ (2 * σ' + 1) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hu_pos _) hu_pow
  have hshell_le : Real.exp (-2) * ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ ^ 2 / u ≤
      ∫ u in Set.Ioi (1 : ℝ), ‖logDivSum f u‖ ^ 2 / u ^ (2 * σ' + 1) := by
    have hint_sub := hLHS_int.mono_set hshell_sub
    have hint_lhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-2) * (‖logDivSum f u‖ ^ 2 / u))
        (Set.Ioc (Real.exp (V / 2)) y) volume :=
      hint_sub.mono'
        (measurable_const.mul (((measurable_logDivSum f).norm.pow_const 2).div
          measurable_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hu_pos : 0 < u := (Real.exp_pos _).trans hu.1
          rw [Real.norm_of_nonneg (by positivity)]; exact hshell_pt u hu)
    have hmono1 := MeasureTheory.setIntegral_mono_on hint_lhs hint_sub measurableSet_Ioc hshell_pt
    rw [MeasureTheory.integral_const_mul] at hmono1
    exact hmono1.trans (MeasureTheory.setIntegral_mono_set hLHS_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hu).le _))
      hshell_sub.eventuallySubset)
  have hfin : 2 * Real.pi * Real.exp (-2) *
      ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ ^ 2 / u ≤ ∫ t : ℝ, G t := by
    rw [hplanch', mul_assoc]; exact mul_le_mul_of_nonneg_left hshell_le (by positivity)
  calc ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ ^ 2 / u
      = Real.exp 2 / (2 * Real.pi) *
          (2 * Real.pi * Real.exp (-2) *
            ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ ^ 2 / u) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ Real.exp 2 / (2 * Real.pi) * ∫ t : ℝ, G t :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ ≤ Real.exp 2 / (2 * Real.pi) *
          (Kmax * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
            V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ 2)) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = K * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
          V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ 2) := by
        dsimp only [K]; ring

/-- Local integrability of `u ↦ ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)` on `(a, b]` for `a ≥ 2`
and `1`-bounded `f`. -/
theorem integrableOn_norm_logDivSum_div {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {a b : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun u : ℝ ↦ ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)) (Set.Ioc a b) volume := by
  have hdom : IntegrableOn (fun _ : ℝ ↦ (3 : ℝ) / a) (Set.Ioc a b) volume :=
    integrableOn_const (by simp)
  refine hdom.mono'
    ((measurable_logDivSum f).norm.div
      (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
  have hu2 : 2 ≤ u := ha.trans hu.1.le
  have hu_pos : 0 < u := by linarith
  have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)
      ≤ (3 * (Real.log u) ^ 2) / (u * (Real.log u) ^ 2) :=
        div_le_div_of_nonneg_right (norm_logDivSum_le hf hu2) (by positivity)
    _ = 3 / u := by field_simp
    _ ≤ 3 / a := div_le_div_of_nonneg_left (by norm_num) (by linarith) hu.1.le

/-- Dyadic $L^1$ bound for `Pretentious.logDivSum` on `(exp (V / 2), exp V]` against the
summation-by-parts weight `du / (u * (Real.log u) ^ 2)`. -/
theorem exists_dyadic_L1_logDivSum_bound :
    ∃ V₀ K' : ℝ, 10000 ≤ V₀ ∧ 0 < K' ∧
      ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ {V : ℝ}, V₀ ≤ V →
          let y := Real.exp V
          ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
            K' * (V * Real.exp
                (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y) +
              V ^ (63 / 64 : ℝ) * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y) +
              V ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨V₀, K, hV₀, hK, hL2⟩ := exists_dyadic_L2_logDivSum_bound
  refine ⟨V₀, Real.sqrt (7 / 3 * K), hV₀, by positivity, fun {f} hf_cm hf {V} hV ↦ ?_⟩
  intro y
  have hV_pos : 0 < V := by linarith
  have hV2 : 2 ≤ V := by linarith
  have ha2 : (2 : ℝ) ≤ Real.exp (V / 2) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  set I_up : ℝ := K * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
    V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ 2)
  set B : ℝ := (7 / 3 : ℝ) * V ^ (-3 : ℤ)
  have hI_pos : 0 < I_up := by positivity
  have hB_pos : 0 < B := by positivity
  set lam : ℝ := Real.sqrt (I_up / B)
  have hlam_pos : 0 < lam := by positivity
  have hint1 : IntegrableOn (fun u : ℝ ↦ ‖logDivSum f u‖ ^ 2 / u)
      (Set.Ioc (Real.exp (V / 2)) y) volume := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ (3 * V ^ 2) ^ 2 / 2)
        (Set.Ioc (Real.exp (V / 2)) y) volume := integrableOn_const (by simp)
    refine hdom.mono'
      (((measurable_logDivSum f).norm.pow_const 2).div measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hu2 : 2 ≤ u := ha2.trans hu.1.le
    have hlu_le : Real.log u ≤ V := (Real.log_le_log (by linarith) hu.2).trans_eq (Real.log_exp V)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖logDivSum f u‖ ≤ 3 * V ^ 2 :=
      (norm_logDivSum_le hf hu2).trans (by gcongr; exact Real.log_nonneg (by linarith))
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1 2) two_pos hu2
  have hint2 : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / (u * (Real.log u) ^ 4))
      (Set.Ioc (Real.exp (V / 2)) y) volume := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) / (2 * (Real.log 2) ^ 4))
        (Set.Ioc (Real.exp (V / 2)) y) volume := integrableOn_const (by simp)
    refine hdom.mono'
      (measurable_const.div
        (measurable_id.mul (Real.measurable_log.pow_const 4))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hu2 : 2 ≤ u := ha2.trans hu.1.le
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlu : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu2
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  have hamgm : ∀ u ∈ Set.Ioc (Real.exp (V / 2)) y,
      ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
        (1 / (2 * lam)) * (‖logDivSum f u‖ ^ 2 / u) +
          (lam / 2) * ((1 : ℝ) / (u * (Real.log u) ^ 4)) := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith [ha2.trans hu.1.le]
    have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith [ha2.trans hu.1.le])
    have hsq := sq_nonneg (‖logDivSum f u‖ / (Real.sqrt u * Real.sqrt lam) -
      Real.sqrt lam / (Real.sqrt u * (Real.log u) ^ 2))
    have hru : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hrl : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
    have hru_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hrl_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
    have hexpand : (‖logDivSum f u‖ / (Real.sqrt u * Real.sqrt lam) -
        Real.sqrt lam / (Real.sqrt u * (Real.log u) ^ 2)) ^ 2 =
        (1 / lam) * (‖logDivSum f u‖ ^ 2 / u) +
          lam * ((1 : ℝ) / (u * (Real.log u) ^ 4)) -
          2 * (‖logDivSum f u‖ / (u * (Real.log u) ^ 2)) := by
      have h1 : (‖logDivSum f u‖ / (Real.sqrt u * Real.sqrt lam)) ^ 2 =
          (1 / lam) * (‖logDivSum f u‖ ^ 2 / u) := by
        rw [div_pow, mul_pow, hru, hrl]; ring
      have h2 : (Real.sqrt lam / (Real.sqrt u * (Real.log u) ^ 2)) ^ 2 =
          lam * ((1 : ℝ) / (u * (Real.log u) ^ 4)) := by
        rw [div_pow, mul_pow, hru, hrl]; ring
      have h3 : 2 * (‖logDivSum f u‖ / (Real.sqrt u * Real.sqrt lam)) *
          (Real.sqrt lam / (Real.sqrt u * (Real.log u) ^ 2)) =
          2 * (‖logDivSum f u‖ / (u * (Real.log u) ^ 2)) := by
        field_simp; rw [hru]
      rw [sub_sq, h1, h2, h3]; ring
    have h12 : (1 / (2 * lam)) * (‖logDivSum f u‖ ^ 2 / u) =
        (1 / 2 : ℝ) * ((1 / lam) * (‖logDivSum f u‖ ^ 2 / u)) := by ring
    linarith
  have hint_amgm : ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
      Real.sqrt (I_up * B) := by
    have hint_rhs : IntegrableOn
        (fun u : ℝ ↦ (1 / (2 * lam)) * (‖logDivSum f u‖ ^ 2 / u) +
          (lam / 2) * ((1 : ℝ) / (u * (Real.log u) ^ 4)))
        (Set.Ioc (Real.exp (V / 2)) y) volume :=
      (hint1.const_mul (1 / (2 * lam))).add (hint2.const_mul (lam / 2))
    calc ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)
        ≤ ∫ u in Set.Ioc (Real.exp (V / 2)) y,
            ((1 / (2 * lam)) * (‖logDivSum f u‖ ^ 2 / u) +
              (lam / 2) * ((1 : ℝ) / (u * (Real.log u) ^ 4))) :=
          MeasureTheory.setIntegral_mono_on (integrableOn_norm_logDivSum_div hf ha2)
            hint_rhs measurableSet_Ioc hamgm
      _ = (1 / (2 * lam)) * (∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ ^ 2 / u) +
            (lam / 2) *
              ∫ u in Set.Ioc (Real.exp (V / 2)) y, (1 : ℝ) / (u * (Real.log u) ^ 4) := by
          rw [MeasureTheory.integral_add (hint1.const_mul _) (hint2.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ (1 / (2 * lam)) * I_up + (lam / 2) * B := by
          rw [integral_inv_mul_log_pow_four_Ioc hV2]
          gcongr
          exact hL2 hf_cm hf hV
      _ = Real.sqrt (I_up * B) := by
          dsimp only [lam]
          rw [Real.sqrt_div hI_pos.le, Real.sqrt_mul hI_pos.le]
          have hIsq : Real.sqrt I_up * Real.sqrt I_up = I_up := Real.mul_self_sqrt hI_pos.le
          have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
          have hI_ne : Real.sqrt I_up ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
          have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          field_simp; nlinarith [hIsq, hBsq]
  have hprod_eq : I_up * B = (7 / 3 * K) *
      (V ^ 2 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
        V ^ (63 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ (-1 : ℝ)) := by
    dsimp only [I_up, B]
    have hV3 : V ^ (-3 : ℤ) = V ^ (-3 : ℝ) := by exact_mod_cast (Real.rpow_intCast V (-3)).symm
    have h1 : V ^ (5 : ℕ) * V ^ (-3 : ℝ) = V ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast V 5, ← Real.rpow_natCast V 2, ← Real.rpow_add hV_pos]; norm_num
    have h2 : V ^ (159 / 32 : ℝ) * V ^ (-3 : ℝ) = V ^ (63 / 32 : ℝ) := by
      rw [← Real.rpow_add hV_pos]; norm_num
    have h3 : V ^ (2 : ℕ) * V ^ (-3 : ℝ) = V ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast V 2, ← Real.rpow_add hV_pos]; norm_num
    rw [hV3]
    calc K * (V ^ 5 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
            V ^ (159 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ 2) *
            (7 / 3 * V ^ (-3 : ℝ))
        = (7 / 3 * K) * ((V ^ 5 * V ^ (-3 : ℝ)) *
              Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
            (V ^ (159 / 32 : ℝ) * V ^ (-3 : ℝ)) * Real.exp (-distanceSq f (fun _ ↦ 1) y) +
            (V ^ 2 * V ^ (-3 : ℝ))) := by ring
      _ = _ := by rw [h1, h2, h3]
  have hs1 :
      Real.sqrt (V ^ 2 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)) =
      V * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y - (1 / 16) * quadDefect f y) := by
    rw [Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV_pos.le, ← Real.exp_half]
    congr 2; ring
  have hs2 : Real.sqrt (V ^ (63 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) =
      V ^ (63 / 64 : ℝ) * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) y) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hV_pos.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hV_pos.le, ← Real.exp_half]
    congr 1
    · congr 1; norm_num
    · congr 1; ring
  have hs3 : Real.sqrt (V ^ (-1 : ℝ)) = V ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV_pos.le]; norm_num
  calc ∫ u in Set.Ioc (Real.exp (V / 2)) y, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)
      ≤ Real.sqrt (I_up * B) := hint_amgm
    _ = Real.sqrt (7 / 3 * K) * Real.sqrt
          (V ^ 2 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y) +
            V ^ (63 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y) + V ^ (-1 : ℝ)) := by
        rw [hprod_eq, Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt (7 / 3 * K) *
          (Real.sqrt (V ^ 2 * Real.exp (-distanceSq f (fun _ ↦ 1) y - (1 / 8) * quadDefect f y)) +
            Real.sqrt (V ^ (63 / 32 : ℝ) * Real.exp (-distanceSq f (fun _ ↦ 1) y)) +
            Real.sqrt (V ^ (-1 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (sqrt_add_three_le (by positivity) (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
    _ = _ := by rw [hs1, hs2, hs3]

end MeanSquareBound

end Pretentious
