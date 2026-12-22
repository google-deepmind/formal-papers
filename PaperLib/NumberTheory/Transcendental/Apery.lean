/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.BeukersIntegral
public import PaperLib.NumberTheory.ZetaValue.AperyNumbers.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

import PaperLib.NumberTheory.Harmonic.Defs
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Divisor.ProgressionLcm.Basic
import PaperLib.NumberTheory.Divisor.ProgressionLcm.BatemanAsymptotic
import PaperLib.NumberTheory.Transcendental.LinearFormCriterion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.RingTheory.Localization.Integral
import TauCeti.NumberTheory.LcmUpto

/-!
# Irrationality of $\zeta(2)$ and Apéry's Theorem and Irrationality Measure for $\zeta(3)$

This module develops under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* transcendence and irrationality of $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$ via Hermite–Lindemann
  transcendence of $\pi$, alongside Frits Beukers' (1979) self-contained double-integral proof of
  the irrationality of $\mathrm{Re}\,\zeta(2)$;
* Bateman–Kalb–Stenger exponential upper bounds
  $\mathrm{lcm}(1, \dots, n)^k \le \exp((k + \delta) n)$ for every $k \ge 1$;
* shifted Legendre coefficient identity and binomial growth bound for `PaperLib.Nat.aperyNumber`,
  and the exact factor-$2$ linear-form decomposition of `Real.beukersIntegral`;
* Apéry's theorem that $\mathrm{Re}\,\zeta(3) = \sum_{n=0}^\infty (n + 1)^{-3}$ is irrational,
  together with the explicit Beukers–Apéry irrationality measure bound $< 14$ and non-Liouville
  property.

## Main declarations

* `Nat.eventually_lcmUpto_pow_le_exp`, `Nat.eventually_lcmUpto_pow_three_le_exp`: asymptotic
  exponential upper bounds on $\mathrm{lcm}(1, \dots, n)^k$ deduced from
  `PaperLib.Nat.tendsto_log_progressionLcm_div` at $(1, 1)$.
* `Real.transcendental_rat_riemannZeta_two`, `Real.irrational_riemannZeta_two`: transcendence and
  irrationality of $\mathrm{Re}\,\zeta(2)$ via Hermite–Lindemann.
* `Real.beukersZetaTwoIntegral`, `Real.beukersZetaTwoIntegral_def`,
  `Real.beukersZetaTwoIntegral_zero`, `Real.beukersZetaTwoIntegral_zero_eq_pi_sq_div_six`,
  `Real.beukersZetaTwoIntegrand_ratio_le`, `Real.beukersZetaTwoIntegrand_ratio_attains_max`,
  `Real.beukersZetaTwoIntegral_pos`, `Real.beukersZetaTwoIntegral_le`,
  `Real.beukersZetaTwoIntegral_eq_integral_shiftedLegendre`,
  `Real.beukersZetaTwoIntegral_eq_linearForm`, `Real.two_lt_five_mul_log_goldenRatio`,
  `Real.irrational_riemannZeta_two_of_beukers`: Beukers' double-integral proof of the irrationality
  of $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$.
* `PaperLib.Nat.aperyNumber_eq_sum_sq_coeff_shiftedLegendre`,
  `PaperLib.Nat.aperyNumber_le_mul_pow`: shifted Legendre coefficient bridge and binomial growth
  bound for `PaperLib.Nat.aperyNumber`.
* `Real.beukersIntegral_eq_aperyLinearForm`, `Real.exists_int_linearForm_beukersIntegral`: rational
  linear-form decompositions of `Real.beukersIntegral n`.
* `Real.three_lt_four_mul_log_one_add_sqrt_two`, `Real.exp_three_mul_sqrt_two_sub_one_pow_four_lt`,
  `Real.tendsto_lcmUpto_cube_mul_beukersIntegral_decay`: quantitative decay threshold and limit.
* `Real.irrational_riemannZeta_three`, `Real.irrational_tsum_one_div_nat_add_one_cube`,
  `Real.apery_irrationalityMeasure_bound_lt_fourteen`,
  `Real.apery_irrationalityMeasure_riemannZeta_three`, `Real.not_liouville_riemannZeta_three`:
  Apéry's theorem, explicit irrationality exponent bound $< 14$, and non-Liouville property.

## References

* F. Beukers, *A note on the irrationality of ζ(2) and ζ(3)* (1979), Bulletin of the London
  Mathematical Society 11(3), 268--272, doi:10.1112/blms/11.3.268.
* R. Apéry, *Irrationalité de $\zeta(2)$ et $\zeta(3)$* (1979), Astérisque 61, 11--13.
* A. van der Poorten, *A proof that Euler missed... Apéry's proof of the irrationality of
  $\zeta(3)$* (1979), The Mathematical Intelligencer 1(4), 195--203, doi:10.1007/bf03028234.
* P. T. Bateman, J. Kalb, and A. Stenger, *A limit involving least common multiples* (2002),
  The American Mathematical Monthly 109, Problem 10797.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. Silverman, *An Introduction to the Theory
  of Numbers* (2008), Oxford University Press, ISBN 978-0-19-921986-5.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. Silverman, *An Introduction to the Theory
  of Numbers*][hardy2008introduction] (2008), Oxford University Press, ISBN 978-0-19-921986-5.
* Wilson J. Chen, Vincent Nguyen, *A series involving a product of four consecutive harmonic
  numbers*, arXiv:2507.19502 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial
open scoped Interval Topology

section CommonHelpers

namespace Nat

/-- Asymptotic exponential upper bound on $\mathrm{lcm}(1, \dots, n)^k$: for every $k \ge 1$ and
every $\delta > 0$, eventually $\mathrm{lcm}(1, \dots, n)^k \le \exp((k + \delta) n)$ as
$n \to \infty$, deduced from `PaperLib.Nat.tendsto_log_progressionLcm_div` at $(1, 1)$. -/
theorem eventually_lcmUpto_pow_le_exp (k : ℕ) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.lcmUpto n ^ k : ℕ) : ℝ) ≤ Real.exp (((k : ℝ) + δ) * (n : ℝ)) := by
  have hlim := PaperLib.Nat.tendsto_log_progressionLcm_div (a := 1) (b := 1) zero_lt_one
    zero_lt_one (Nat.coprime_one_left 1)
  simp only [Nat.cast_one, PaperLib.Nat.coprimeRecipMean_one, mul_one] at hlim
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (Iio_mem_nhds (by linarith [_root_.div_pos hδ hk_pos] : (1 : ℝ) < 1 + δ / k))]
    with n hn hlt
  have hle : Nat.lcmUpto n ≤ PaperLib.Nat.progressionLcm 1 1 n := by
    rw [PaperLib.Nat.progressionLcm_one_one]
    exact Nat.le_of_dvd (Nat.lcmUpto_pos (n + 1)) (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ n))
  have hpos : (0 : ℝ) < Nat.lcmUpto n := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  have hexp : (Nat.lcmUpto n : ℝ) ≤ Real.exp ((1 + δ / k) * (n : ℝ)) :=
    (Real.log_le_iff_le_exp hpos).mp <| (Real.log_le_log hpos (Nat.cast_le.mpr hle)).trans
      ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hlt).le
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ hpos.le hexp k).trans_eq
    (by rw [← Real.exp_natCast_mul]; congr 1; field_simp [hk_pos.ne'])

/-- Asymptotic exponential upper bound on $\mathrm{lcm}(1, \dots, n)^3$: for every $\delta > 0$,
eventually $\mathrm{lcm}(1, \dots, n)^3 \le \exp((3 + \delta) n)$ as $n \to \infty$. -/
theorem eventually_lcmUpto_pow_three_le_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((Nat.lcmUpto n ^ 3 : ℕ) : ℝ) ≤ Real.exp ((3 + δ) * (n : ℝ)) := by
  simpa using eventually_lcmUpto_pow_le_exp 3 (by decide) hδ

end Nat

namespace Real

private lemma inv_mul_pow_eq_div_lcm {n x y k : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    ∃ u : ℤ, 1 / ((x : ℝ) * (y : ℝ) ^ k) = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ (k + 1)) := by
  set d : ℕ := Nat.lcmUpto n
  refine ⟨((d / x) * (d / y) ^ k : ℕ), ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos n).ne'
  rw [Int.cast_natCast, div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))) (pow_ne_zero (k + 1) hd0), one_mul]
  exact_mod_cast (calc d ^ (k + 1) = d * d ^ k := pow_succ' d k
    _ = (x * (d / x)) * (y * (d / y)) ^ k := by
        rw [Nat.mul_div_cancel' (Nat.dvd_lcmUpto hx1 hxn),
          Nat.mul_div_cancel' (Nat.dvd_lcmUpto hy1 hyn)]
    _ = (d / x) * (d / y) ^ k * (x * y ^ k) := by rw [mul_pow]; ring)

private lemma exists_sum_div_lcm {ι : Type*} (n k : ℕ) (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, ∃ u : ℤ, f i = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ k)) :
    ∃ u : ℤ, ∑ i ∈ S, f i = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨u₁, hu₁⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨u₂, hu₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨u₁ + u₂, by rw [Finset.sum_insert ha, hu₁, hu₂, Int.cast_add, add_div]⟩

private lemma exists_sum_linearForm {ι : Type*} (α D : ℝ) (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, ∃ a b : ℤ, f i = (a : ℝ) * α - (b : ℝ) / D) :
    ∃ a b : ℤ, ∑ i ∈ S, f i = (a : ℝ) * α - (b : ℝ) / D := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert x t hx ih =>
    obtain ⟨a₁, b₁, h₁⟩ := hf x (Finset.mem_insert_self x t)
    obtain ⟨a₂, b₂, h₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [Finset.sum_insert hx, h₁, h₂]; push_cast; ring⟩

private lemma exp_nat_lt_d2 (k : ℕ) (hk : k ≠ 0) : Real.exp k < (272 / 100 : ℝ) ^ k := by
  rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_natCast_mul]
  exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le hk

private lemma eventually_const_mul_exp_le (C c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-c * (n : ℝ)) ≤ Real.exp (-(c - δ) * (n : ℝ)) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).eventually_ge_atTop C] with n hn
  exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq
    (by dsimp only [Function.comp_apply]; rw [← Real.exp_add]; congr 1; ring)

end Real

end CommonHelpers

section IrrationalZetaTwo

namespace Real

/-- The real Riemann zeta value $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_riemannZeta_two : Transcendental ℚ (riemannZeta 2).re := by
  intro halg
  have hpi_sq_alg : IsAlgebraic ℚ (Real.pi ^ 2) := by
    rw [show Real.pi ^ 2 = (6 : ℝ) * (riemannZeta 2).re by
      rw [Harmonic.riemannZeta_two_re]
      ring]
    exact (isAlgebraic_natCast 6).mul halg
  let a : integralClosure ℚ ℝ := ⟨Real.pi ^ 2, hpi_sq_alg.isIntegral⟩
  have hpi_int : IsIntegral (integralClosure ℚ ℝ) Real.pi :=
    ⟨X ^ 2 - C a, by monicity!, by simp [a]⟩
  exact Real.transcendental_pi
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr (hpi_int.trans_isAlgebraic ℚ))

/-- The real Riemann zeta value $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$ is irrational. -/
theorem irrational_riemannZeta_two : Irrational (riemannZeta 2).re :=
  transcendental_rat_riemannZeta_two.irrational

end Real

end IrrationalZetaTwo

section BeukersZetaTwo

namespace Real

/-- Beukers' double integral for $\zeta(2)$:
$J_n = \int_0^1 \int_0^1 \frac{x^n(1 - x)^n y^n(1 - y)^n}{(1 - x y)^{n+1}}\,dy\,dx$. -/
@[expose] noncomputable def beukersZetaTwoIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n / (1 - x * y) ^ (n + 1)

/-- Definitional formula for `Real.beukersZetaTwoIntegral`. -/
lemma beukersZetaTwoIntegral_def (n : ℕ) :
    beukersZetaTwoIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n / (1 - x * y) ^ (n + 1) :=
  rfl

private abbrev I01 : Set ℝ := Set.Ioo (0 : ℝ) 1

private abbrev unitSq : Set (ℝ × ℝ) := I01 ×ˢ I01

private lemma meas_unitSq : MeasurableSet unitSq := measurableSet_Ioo.prod measurableSet_Ioo

private lemma mul_mem_I01 {x y : ℝ} (hx : x ∈ I01) (hy : y ∈ I01) : x * y ∈ I01 :=
  ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩

private lemma one_sub_pow_le {t : ℝ} (ht : t ∈ I01) (n : ℕ) : (1 - t) ^ n ≤ 1 :=
  pow_le_one₀ (sub_pos.mpr ht.2).le (by linarith [ht.1])

private lemma one_sub_mul_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - x) * (1 - y) ≤ (1 - Real.sqrt (x * y)) ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt (mul_nonneg hx hy),
    Real.sq_sqrt hx, Real.sq_sqrt hy, (Real.sqrt_mul hx y).symm]

private lemma setIntegral_I01_eq (f : ℝ → ℝ) : ∫ x in I01, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integral_I01_mul_eq (c : ℝ) (g : ℝ → ℝ) {f : ℝ → ℝ}
    (h : ∀ t ∈ I01, f t = c * g t) : ∫ t in I01, f t = c * ∫ t in I01, g t := by
  rw [← MeasureTheory.integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo h

private lemma setIntegral_I01_swap (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f unitSq) :
    (∫ x in I01, ∫ y in I01, f (x, y)) = ∫ y in I01, ∫ x in I01, f (x, y) := by
  rw [Measure.volume_eq_prod] at hf
  exact (setIntegral_prod f hf).symm.trans
    ((setIntegral_prod_swap _ _ f).symm.trans (setIntegral_prod (f ∘ Prod.swap) hf.swap))

private lemma int_unitSq_le {g f : ℝ × ℝ → ℝ} (hg : IntegrableOn g unitSq)
    (hc : ContinuousOn f unitSq) (h : ∀ p ∈ unitSq, |f p| ≤ g p) : IntegrableOn f unitSq :=
  hg.mono' (hc.aestronglyMeasurable meas_unitSq) <| by
    filter_upwards [ae_restrict_mem meas_unitSq] with p hp; rw [Real.norm_eq_abs]; exact h p hp

private lemma int_I01_pow (m : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ m) I01 :=
  (continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_I01_pow (m : ℕ) : ∫ x in I01, x ^ m = 1 / ((m : ℝ) + 1) := by
  rw [setIntegral_I01_eq, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]

private lemma int_I01_one_sub_rpow : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) I01 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp <|
    ((by simpa only [sub_self, sub_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 1 - 1) (b := 1 - 0)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1 :
      IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) volume 1 0).symm)

private lemma exists_bound_Pn (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I01, |Polynomial.aeval t (Polynomial.shiftedLegendre n)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ Polynomial.aeval t (Polynomial.shiftedLegendre n))
    (Polynomial.continuous_aeval (Polynomial.shiftedLegendre n)).continuousOn
  exact ⟨max C₀ 0, le_max_right _ _, fun t ht ↦
    (Real.norm_eq_abs _ ▸ hC₀ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)⟩

private noncomputable def beukers2 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ n * (1 - p.1) ^ n * p.2 ^ n * (1 - p.2) ^ n / (1 - p.1 * p.2) ^ (n + 1)

private lemma int_zetaTwo_monomial (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) unitSq := by
  have hdom : IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 - p.1) ^ (-(1 / 2 : ℝ)) * (1 - p.2) ^ (-(1 / 2 : ℝ))) unitSq := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact int_I01_one_sub_rpow.mul_prod int_I01_one_sub_rpow
  refine int_unitSq_le hdom (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun p hp ↦ (sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2).ne') fun p hp ↦ ?_
  have h1x : 0 < 1 - p.1 := sub_pos.mpr hp.1.2; have h1y : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
  have hden : 0 < 1 - p.1 * p.2 := sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hp.1.1.le r)
    (pow_nonneg hp.2.1.le s)) hden.le), Real.rpow_neg h1x.le, Real.rpow_neg h1y.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← mul_inv, ← one_div]
  have hsq : Real.sqrt (1 - p.1) * Real.sqrt (1 - p.2) ≤ 1 - p.1 * p.2 := by
    have : 2 * (Real.sqrt (1 - p.1) * Real.sqrt (1 - p.2)) ≤ (1 - p.1) + (1 - p.2) := by
      nlinarith [sq_nonneg (Real.sqrt (1 - p.1) - Real.sqrt (1 - p.2)),
        Real.sq_sqrt h1x.le, Real.sq_sqrt h1y.le]
    nlinarith [hp.1.1, hp.2.1, h1x, h1y]
  exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (pow_nonneg hp.1.1.le r)
    (pow_le_one₀ hp.2.1.le hp.2.2.le)).trans (pow_le_one₀ hp.1.1.le hp.1.2.le)) hden.le).trans
    (one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr h1x) (Real.sqrt_pos.mpr h1y)) hsq)

private lemma int_zetaTwo_base : IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (1 - p.1 * p.2)) unitSq := by
  simpa only [pow_zero, mul_one] using int_zetaTwo_monomial 0 0

private lemma integral_zetaTwo_monomial (r s : ℕ) :
    ∫ p in unitSq, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2) =
      ∑' k : ℕ, 1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1)) := by
  have hsum : Summable (fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1))) :=
    (Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦
        (mul_le_mul (by gcongr; omega : 1 / (((r + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1))
          (by gcongr; omega : 1 / (((s + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1)) (by positivity)
          (by positivity)).trans_eq (by rw [div_mul_div_comm, one_mul, sq])
  have hp : ∀ (m k : ℕ), (∫ x in I01, x ^ m * x ^ k) = 1 / (((m + k : ℕ) : ℝ) + 1) := fun m k ↦
    (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [pow_add]).trans (integral_I01_pow _)
  simpa only [hp] using integral_unitSq_mul_div_one_sub
    (f := fun x : ℝ ↦ x ^ r) (g := fun y : ℝ ↦ y ^ s)
    (fun _ hx ↦ pow_nonneg hx.1.le r) (fun _ hy ↦ pow_nonneg hy.1.le s) (int_zetaTwo_monomial r s)
    (fun k ↦ (int_I01_pow (r + k)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [pow_add]) measurableSet_Ioo)
    (fun k ↦ (int_I01_pow (s + k)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [pow_add]) measurableSet_Ioo)
    (by simpa only [hp] using hsum)

/-- Base evaluation of Beukers' double integral: $J_0 = \mathrm{Re}\,\zeta(2)$. -/
theorem beukersZetaTwoIntegral_zero : beukersZetaTwoIntegral 0 = (riemannZeta 2).re := by
  rw [beukersZetaTwoIntegral_def]
  have hprod := setIntegral_prod (fun p : ℝ × ℝ ↦ p.1 ^ 0 * p.2 ^ 0 / (1 - p.1 * p.2))
    (by rw [← Measure.volume_eq_prod]; exact int_zetaTwo_monomial 0 0)
  rw [show (∫ x in I01, ∫ y in I01,
        x ^ 0 * (1 - x) ^ 0 * y ^ 0 * (1 - y) ^ 0 / (1 - x * y) ^ (0 + 1)) =
      ∫ x in I01, ∫ y in I01, x ^ 0 * y ^ 0 / (1 - x * y) from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp,
    ← hprod, ← Measure.volume_eq_prod, integral_zetaTwo_monomial 0 0,
    show (∑' k : ℕ, 1 / (((0 + k : ℕ) : ℝ) + 1) * (1 / (((0 + k : ℕ) : ℝ) + 1))) =
      ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 from
      tsum_congr fun _ ↦ by simp only [zero_add]; rw [div_mul_div_comm, one_mul, sq] ]
  simpa using Harmonic.tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 2)

/-- Concrete evaluation $J_0 = \pi^2 / 6$. -/
theorem beukersZetaTwoIntegral_zero_eq_pi_sq_div_six :
    beukersZetaTwoIntegral 0 = Real.pi ^ 2 / 6 := by
  rw [beukersZetaTwoIntegral_zero, Harmonic.riemannZeta_two_re]

/-- Sharp pointwise upper bound for Beukers' $\zeta(2)$ kernel on $(0, 1)^2$:
$\frac{x(1-x)y(1-y)}{1 - x y} \le \left(\frac{\sqrt{5} - 1}{2}\right)^5$. -/
theorem beukersZetaTwoIntegrand_ratio_le {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) / (1 - x * y) ≤ ((Real.sqrt 5 - 1) / 2) ^ 5 := by
  let u : ℝ := Real.sqrt (x * y); let τ : ℝ := (Real.sqrt 5 - 1) / 2
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hx.1 hy.1)
  have hu_sq : u ^ 2 = x * y := Real.sq_sqrt (mul_pos hx.1 hy.1).le
  have hu1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (mul_mem_I01 hx hy).2)
  have hden : 0 < 1 - x * y := sub_pos.mpr (mul_mem_I01 hx hy).2
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1; have h1pu : 0 < 1 + u := by linarith
  have hstep1 : x * (1 - x) * y * (1 - y) / (1 - x * y) ≤ u ^ 2 * (1 - u) / (1 + u) :=
    (show x * (1 - x) * y * (1 - y) / (1 - x * y) = u ^ 2 * ((1 - x) * (1 - y)) / (1 - x * y) by
      rw [hu_sq]; ring).trans_le ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (show (1 - x) * (1 - y) ≤ (1 - u) ^ 2 from one_sub_mul_le_sq hx.1.le hy.1.le)
          (sq_nonneg u)) hden.le).trans_eq
        (by rw [show 1 - x * y = (1 - u) * (1 + u) by rw [← hu_sq]; ring]
            field_simp [h1mu.ne', h1pu.ne']))
  have hτ : 0 < τ := by
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    dsimp only [τ]; linarith
  have hτ_sq : τ ^ 2 = 1 - τ := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hτ3 : τ ^ 3 = 2 * τ - 1 := by linear_combination (τ - 1) * hτ_sq
  have hτ4 : τ ^ 4 = 2 - 3 * τ := by linear_combination (τ ^ 2 - τ + 2) * hτ_sq
  have hτ5 : τ ^ 5 = 5 * τ - 3 := by linear_combination (τ ^ 3 - τ ^ 2 + 2 * τ - 3) * hτ_sq
  refine hstep1.trans ((div_le_iff₀ h1pu).mpr ?_)
  change u ^ 2 * (1 - u) ≤ τ ^ 5 * (1 + u)
  nlinarith [sq_nonneg (u - τ), pow_pos hτ 3, hu,
    (by linear_combination u * (hτ5 - hτ_sq + 2 * hτ4) - u ^ 2 * hτ3 :
      τ ^ 5 * (1 + u) - u ^ 2 * (1 - u) = (u - τ) ^ 2 * (u + τ ^ 3))]

/-- Exact attainment of Beukers' $\zeta(2)$ kernel maximum $((\sqrt{5} - 1)/2)^5$ at
$x = y = (\sqrt{5} - 1)/2 \in (0, 1)$. -/
theorem beukersZetaTwoIntegrand_ratio_attains_max :
    (Real.sqrt 5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      let x := (Real.sqrt 5 - 1) / 2
      x * (1 - x) * x * (1 - x) / (1 - x * x) = ((Real.sqrt 5 - 1) / 2) ^ 5 := by
  have hs5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let τ : ℝ := (Real.sqrt 5 - 1) / 2
  have hx : τ ∈ I01 := ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; linarith⟩
  refine ⟨hx, ?_⟩
  change τ * (1 - τ) * τ * (1 - τ) / (1 - τ * τ) = τ ^ 5
  have hτ_sq : τ ^ 2 = 1 - τ := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [show 1 - τ * τ = τ by linear_combination -hτ_sq, div_eq_iff hx.1.ne', ← hτ_sq]; ring

private lemma beukers2_pos (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ unitSq) : 0 < beukers2 n p := by
  have := sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2; have := hp.1.1; have := sub_pos.mpr hp.1.2
  have := hp.2.1; have := sub_pos.mpr hp.2.2; dsimp only [beukers2]; positivity

private lemma beukers2_le_mul_base (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ unitSq) :
    beukers2 n p ≤ ((Real.sqrt 5 - 1) / 2) ^ (5 * n) * (1 / (1 - p.1 * p.2)) := by
  have hden := sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2; have := hp.1.1; have := sub_pos.mpr hp.1.2
  have := hp.2.1; have := sub_pos.mpr hp.2.2
  rw [show beukers2 n p = (p.1 * (1 - p.1) * p.2 * (1 - p.2) / (1 - p.1 * p.2)) ^ n *
        (1 / (1 - p.1 * p.2)) by
      dsimp only [beukers2]; rw [div_pow, mul_pow, mul_pow, mul_pow, pow_succ]
      field_simp [hden.ne'],
    pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (beukersZetaTwoIntegrand_ratio_le hp.1 hp.2) n)
    (div_nonneg zero_le_one hden.le)

private lemma int_beukers2 (n : ℕ) : IntegrableOn (beukers2 n) unitSq :=
  int_unitSq_le (int_zetaTwo_base.const_mul (((Real.sqrt 5 - 1) / 2) ^ (5 * n)))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      pow_ne_zero (n + 1) (sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2).ne')
    fun p hp ↦ by rw [abs_of_pos (beukers2_pos n hp)]; exact beukers2_le_mul_base n hp

private lemma beukersZetaTwoIntegral_eq_prod (n : ℕ) :
    beukersZetaTwoIntegral n = ∫ p in unitSq, beukers2 n p := by
  rw [beukersZetaTwoIntegral_def]
  have h2 := int_beukers2 n; rw [Measure.volume_eq_prod] at h2
  exact (setIntegral_prod (beukers2 n) h2).symm.trans (by rw [← Measure.volume_eq_prod])

/-- Strict positivity of Beukers' double integral: $0 < J_n$ for every $n \in \mathbb{N}$. -/
theorem beukersZetaTwoIntegral_pos (n : ℕ) : 0 < beukersZetaTwoIntegral n := by
  rw [beukersZetaTwoIntegral_eq_prod n]
  have hnn : 0 ≤ᵐ[volume.restrict unitSq] beukers2 n := by
    filter_upwards [ae_restrict_mem meas_unitSq] with p hp; exact (beukers2_pos n hp).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (int_beukers2 n),
    Set.inter_eq_self_of_subset_right (fun _ hp ↦ (beukers2_pos n hp).ne'),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    mul_one]; exact zero_lt_one

/-- Global exponential upper bound:
$J_n \le \mathrm{Re}\,\zeta(2) \left(\frac{\sqrt{5} - 1}{2}\right)^{5n}$. -/
theorem beukersZetaTwoIntegral_le (n : ℕ) :
    beukersZetaTwoIntegral n ≤ (riemannZeta 2).re * ((Real.sqrt 5 - 1) / 2) ^ (5 * n) := by
  rw [beukersZetaTwoIntegral_eq_prod n]
  have h0 : ∫ p in unitSq, 1 / (1 - p.1 * p.2) = (riemannZeta 2).re := by
    rw [beukersZetaTwoIntegral_zero.symm.trans (beukersZetaTwoIntegral_eq_prod 0)]
    exact setIntegral_congr_fun meas_unitSq fun _ _ ↦ by simp [beukers2]
  exact (setIntegral_mono_on (int_beukers2 n) (int_zetaTwo_base.const_mul _)
    meas_unitSq fun _ hp ↦ beukers2_le_mul_base n hp).trans_eq
    (by rw [MeasureTheory.integral_const_mul, h0]; ring)

private lemma int_one_sub_pow_mul_Pn (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (1 - p.2) ^ n * Polynomial.aeval p.1 (Polynomial.shiftedLegendre n) / (1 - p.1 * p.2))
      unitSq := by
  obtain ⟨C, _, hP⟩ := exists_bound_Pn n
  refine int_unitSq_le (int_zetaTwo_base.const_mul C)
    (ContinuousOn.div (ContinuousOn.mul (by fun_prop)
      ((Polynomial.continuous_aeval (shiftedLegendre n)).comp continuous_fst).continuousOn)
      (by fun_prop) fun p hp ↦ (sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2).ne') fun p hp ↦ ?_
  have hden : 0 < 1 - p.1 * p.2 := sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hp.2.2).le n), abs_of_pos hden]
  exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (one_sub_pow_le hp.2 n)).trans (hP _ hp.1)) hden.le).trans_eq (by ring)

/-- Shifted Legendre representation of Beukers' $\zeta(2)$ double integral via $n$-fold integration
by parts in $x$. -/
theorem beukersZetaTwoIntegral_eq_integral_shiftedLegendre (n : ℕ) :
    beukersZetaTwoIntegral n =
      (-1 : ℝ) ^ n * ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        (1 - y) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) / (1 - x * y) := by
  rw [beukersZetaTwoIntegral_def]
  change (∫ x in I01, ∫ y in I01, beukers2 n (x, y)) = _
  rw [setIntegral_I01_swap (beukers2 n) (int_beukers2 n),
    setIntegral_I01_swap _ (int_one_sub_pow_mul_Pn n), ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + (-y) * t := fun t ht ↦ by
    nlinarith [hy.1, hy.2, ht.1, ht.2]
  rw [integral_I01_mul_eq ((-1 : ℝ) ^ n * (1 - y) ^ n)
      (fun x ↦ (-y) ^ n * x ^ n * (1 - x) ^ n / (1 + (-y) * x) ^ (n + 1)) (fun x _ ↦ by
      dsimp only [beukers2]; rw [neg_eq_neg_one_mul, mul_pow, show 1 + (-y) * x = 1 - x * y by ring]
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      linear_combination -hsq * (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n / (1 - x * y) ^ (n +
        1))),
    integral_shiftedLegendre_div_linear (n := n) hpos,
    show (-1 : ℝ) ^ n * ∫ x in I01,
        (1 - y) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) / (1 - x * y) =
        (-1 : ℝ) ^ n * (1 - y) ^ n *
          ∫ x in I01, Polynomial.aeval x (Polynomial.shiftedLegendre n) / (1 + (-y) * x) by
      rw [integral_I01_mul_eq ((1 - y) ^ n)
        (fun x ↦ Polynomial.aeval x (Polynomial.shiftedLegendre n) / (1 + (-y) * x))
        (fun x _ ↦ by rw [show 1 + (-y) * x = 1 - x * y by ring]; ring)]; ring]

private lemma zetaTwo_monomial_linearForm {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    ∃ a b : ℤ, (∫ p in unitSq, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) =
      (a : ℝ) * (riemannZeta 2).re - (b : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 2) := by
  rw [integral_zetaTwo_monomial r s]
  have hlt : ∀ {a b : ℕ}, a ≤ n → b < a →
      ∃ u : ℤ, (∑' k : ℕ, 1 / (((a + k : ℕ) : ℝ) + 1) * (1 / (((b + k : ℕ) : ℝ) + 1))) =
        (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 2) := fun {a b} han hba ↦ by
    set m : ℕ := a - b
    have hshift := (hasSum_nat_add_iff' b (f := fun k : ℕ ↦
      1 / (((k : ℝ) + 1) * ((k : ℝ) + (m : ℝ) + 1)))).mpr
      (Harmonic.hasSum_one_div_nat_add_one_mul_add (m := m) (by omega))
    have hts : (∑' k : ℕ, 1 / (((a + k : ℕ) : ℝ) + 1) * (1 / (((b + k : ℕ) : ℝ) + 1))) =
        (∑ i ∈ Finset.Icc 1 m, 1 / ((i : ℝ) * (m : ℝ))) -
          ∑ j ∈ Finset.range b, 1 / (((j : ℝ) + 1) * ((j : ℝ) + (m : ℝ) + 1)) := by
      rw [show (∑ i ∈ Finset.Icc 1 m, 1 / ((i : ℝ) * (m : ℝ))) = Harmonic.genHarmonic m 1 / (m : ℝ)
        by rw [show Harmonic.genHarmonic m 1 = ∑ i ∈ Finset.Icc 1 m, 1 / (i : ℝ) by
              simpa [pow_one] using Harmonic.genHarmonic_natCast m 1, Finset.sum_div]
           exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_div], ← hshift.tsum_eq]
      exact tsum_congr fun k ↦ by
        rw [div_mul_div_comm, one_mul, show a = b + m by omega]; push_cast; congr 1; ring
    obtain ⟨u₁, hu₁⟩ := exists_sum_div_lcm n 2 (Finset.Icc 1 m)
      (f := fun i ↦ 1 / ((i : ℝ) * (m : ℝ))) fun i hi ↦ by
        have him := Finset.mem_Icc.mp hi
        simpa only [pow_one] using inv_mul_pow_eq_div_lcm (n := n) (x := i) (y := m) (k := 1)
          him.1 (by omega) (by omega) (by omega)
    obtain ⟨u₂, hu₂⟩ := exists_sum_div_lcm n 2 (Finset.range b)
      (f := fun j ↦ 1 / (((j : ℝ) + 1) * ((j : ℝ) + (m : ℝ) + 1))) fun j hj ↦ by
        have hjb := Finset.mem_range.mp hj
        simpa only [Nat.cast_add, Nat.cast_one, pow_one] using
          inv_mul_pow_eq_div_lcm (n := n) (x := j + 1) (y := j + m + 1) (k := 1)
            (by omega) (by omega) (by omega) (by omega)
    exact ⟨u₁ - u₂, by rw [hts, hu₁, hu₂, Int.cast_sub, sub_div]⟩
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · obtain ⟨u, hu⟩ := hlt hs hrs
    exact ⟨0, -u, by rw [tsum_congr fun _ ↦ mul_comm _ _, hu]; simp [neg_div]⟩
  · have hts : (∑' k : ℕ, 1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((r + k : ℕ) : ℝ) + 1))) =
        (riemannZeta 2).re - ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 2 := by
      rw [show (∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 2) = Harmonic.genHarmonic r 2 by
          simpa using (Harmonic.genHarmonic_natCast r 2).symm,
        ← (by simpa using Harmonic.tsum_one_div_nat_add_pow (by decide : 2 ≤ 2) r :
          (∑' k : ℕ, 1 / ((k : ℝ) + (r : ℝ) + 1) ^ 2) =
            (riemannZeta 2).re - Harmonic.genHarmonic r 2)]
      exact tsum_congr fun k ↦ by rw [div_mul_div_comm, one_mul]; push_cast; congr 1; ring
    obtain ⟨u, hu⟩ := exists_sum_div_lcm n 2 (Finset.Icc 1 r)
      (f := fun m ↦ 1 / (m : ℝ) ^ 2) fun m hm ↦ by
        have hmm := Finset.mem_Icc.mp hm
        obtain ⟨v, hv⟩ := inv_mul_pow_eq_div_lcm (n := n) (x := m) (y := m) (k := 1)
          hmm.1 (hmm.2.trans hr) hmm.1 (hmm.2.trans hr)
        exact ⟨v, by rw [show (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) ^ 1 by ring, hv]⟩
    exact ⟨1, u, by rw [hts, hu]; simp⟩
  · obtain ⟨u, hu⟩ := hlt hr hsr; exact ⟨0, -u, by rw [hu]; simp [neg_div]⟩

/-- Rational linear-form representation of Beukers' $\zeta(2)$ double integral:
$J_n = a\,\mathrm{Re}\,\zeta(2) - b / d_n^2$ for integers $a, b \in \mathbb{Z}$. -/
theorem beukersZetaTwoIntegral_eq_linearForm (n : ℕ) :
    ∃ a b : ℤ, beukersZetaTwoIntegral n =
      (a : ℝ) * (riemannZeta 2).re - (b : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 2) := by
  let P : ℤ[X] := shiftedLegendre n; let Q : ℤ[X] := (1 - (X : ℤ[X])) ^ n
  have hQdeg : Q.natDegree ≤ n := (natDegree_pow_le).trans <|
    (Nat.mul_le_mul_left n ((natDegree_sub_le (1 : ℤ[X]) X).trans (by simp))).trans (mul_one n).le
  have hexp : (∫ x in I01, ∫ y in I01,
        (1 - y) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) / (1 - x * y)) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        ((P.coeff r * Q.coeff s : ℤ) : ℝ) * ∫ p in unitSq, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2) := by
    rw [show (∫ x in I01, ∫ y in I01,
          (1 - y) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) / (1 - x * y)) =
        ∫ x in I01, ∫ y in I01, (1 / (1 - x * y)) * aeval x P * aeval y Q from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ setIntegral_congr_fun measurableSet_Ioo
        fun _ _ ↦ by simp only [P, Q, map_pow, map_sub, map_one, aeval_X]; ring,
      integral_unitSq_poly_mul (K := fun p ↦ 1 / (1 - p.1 * p.2)) n P Q
        (by rw [natDegree_shiftedLegendre]) hQdeg
        (fun r s ↦ (int_zetaTwo_monomial r s).congr_fun (fun _ _ ↦ by ring) meas_unitSq)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; exact setIntegral_congr_fun meas_unitSq fun _ _ ↦ by ring
  rw [beukersZetaTwoIntegral_eq_integral_shiftedLegendre n, hexp]
  obtain ⟨a, b, hab⟩ := exists_sum_linearForm (riemannZeta 2).re ((Nat.lcmUpto n : ℝ) ^ 2)
    (Finset.range (n + 1)) (f := fun r ↦ ∑ s ∈ Finset.range (n + 1),
      ((P.coeff r * Q.coeff s : ℤ) : ℝ) * ∫ p in unitSq, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))
    fun r hr ↦ exists_sum_linearForm _ _ (Finset.range (n + 1))
      (f := fun s ↦ ((P.coeff r * Q.coeff s : ℤ) : ℝ) *
        ∫ p in unitSq, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) fun s hs ↦ by
        obtain ⟨a₁, b₁, h₁⟩ := zetaTwo_monomial_linearForm
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
        exact ⟨(P.coeff r * Q.coeff s) * a₁, (P.coeff r * Q.coeff s) * b₁, by
          rw [h₁]; push_cast; ring⟩
  exact ⟨(-1 : ℤ) ^ n * a, (-1 : ℤ) ^ n * b, by rw [hab]; push_cast; ring⟩

/-- Golden-ratio threshold inequality $2 < 5\log\left(\frac{1 + \sqrt{5}}{2}\right)$. -/
theorem two_lt_five_mul_log_goldenRatio : (2 : ℝ) < 5 * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hs5 : (223 / 100 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hφ5 : φ ^ 5 = (11 + 5 * Real.sqrt 5) / 2 := by
    rw [show φ ^ 5 = 5 * φ + 3 by linear_combination (φ ^ 3 + φ ^ 2 + 2 * φ + 3) * hφ_sq]
    dsimp only [φ]; ring
  simpa [Real.log_pow, φ] using
    (Real.lt_log_iff_exp_lt (pow_pos (by dsimp only [φ]; positivity) 5)).mpr
      (by rw [hφ5]; linarith [exp_nat_lt_d2 2 (by decide), hs5] : Real.exp 2 < φ ^ 5)

/-- Self-contained Beukers double-integral proof of the irrationality of
$\mathrm{Re}\,\zeta(2) = \pi^2 / 6$. -/
theorem irrational_riemannZeta_two_of_beukers : Irrational (riemannZeta 2).re := by
  classical
  let a : ℕ → ℤ := fun n ↦ (beukersZetaTwoIntegral_eq_linearForm n).choose
  let b : ℕ → ℤ := fun n ↦ (beukersZetaTwoIntegral_eq_linearForm n).choose_spec.choose
  let u : ℕ → ℤ := fun n ↦ -b n; let D : ℕ → ℕ := fun n ↦ Nat.lcmUpto n ^ 2
  have hlin : ∀ n : ℕ, (u n : ℝ) / (D n : ℝ) + (a n : ℝ) * (riemannZeta 2).re =
      beukersZetaTwoIntegral n := fun n ↦ by
    dsimp only [u, D]; push_cast
    rw [(beukersZetaTwoIntegral_eq_linearForm n).choose_spec.choose_spec]; ring
  let φ : ℝ := (1 + Real.sqrt 5) / 2; have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have hpow_exp : ∀ n : ℕ,
      ((Real.sqrt 5 - 1) / 2) ^ (5 * n) = Real.exp (-(5 * Real.log φ) * (n : ℝ)) := fun n ↦ by
    rw [show (Real.sqrt 5 - 1) / 2 = φ⁻¹ by
          dsimp only [φ]; field_simp [hφ_pos.ne']
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)],
      show φ⁻¹ = Real.exp (-Real.log φ) by rw [Real.exp_neg, Real.exp_log hφ_pos],
      ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine Real.irrational_of_linearForm_bounds
    (α := (riemannZeta 2).re) (c₀ := 5 * Real.log φ) (c₂ := 2) (u := u) (v := a) (D := D)
    two_lt_five_mul_log_goldenRatio (fun n ↦ Nat.one_le_pow 2 (Nat.lcmUpto n) (Nat.lcmUpto_pos n))
    (Eventually.of_forall fun n ↦ by rw [hlin n]; exact (beukersZetaTwoIntegral_pos n).ne')
    (fun _ hδ ↦ by
      filter_upwards [eventually_const_mul_exp_le (riemannZeta 2).re (5 * Real.log φ) hδ] with n hn
      rw [hlin n, abs_of_pos (beukersZetaTwoIntegral_pos n)]
      exact (beukersZetaTwoIntegral_le n).trans (by rwa [hpow_exp]))
    (fun _ hδ ↦ by simpa [D] using Nat.eventually_lcmUpto_pow_le_exp 2 (by decide) hδ)

end Real

end BeukersZetaTwo

section LinearFormAndApery

namespace PaperLib.Nat

/-- Bridge identifying Apéry's integer sequence `PaperLib.Nat.aperyNumber` with the sum of
squares of the shifted Legendre polynomial coefficients:
$a_n = \sum_{r=0}^n ([t^r]\widetilde{P}_n(t))^2$. -/
theorem aperyNumber_eq_sum_sq_coeff_shiftedLegendre (n : ℕ) :
    (aperyNumber n : ℤ) =
      ∑ r ∈ Finset.range (n + 1), ((Polynomial.shiftedLegendre n).coeff r) ^ 2 := by
  rw [aperyNumber_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.coeff_shiftedLegendre, Nat.choose_symm_add]
  push_cast
  rw [mul_assoc, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow, one_mul, mul_pow]

private lemma choose_mul_choose_le_pow (n r : ℕ) (hr : r ≤ n) :
    ((n.choose r : ℝ) * ((n + r).choose n : ℝ)) ≤ (1 + Real.sqrt 2) ^ (2 * n) := by
  let y : ℝ := 1 / Real.sqrt 2; let x : ℝ := 1 + Real.sqrt 2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hbin : ∀ (m k : ℕ) (t : ℝ), k ≤ m → 0 ≤ t → (m.choose k : ℝ) * t ^ k ≤ (1 + t) ^ m :=
    fun m k t hkm ht ↦ by
      have hle := Finset.single_le_sum (f := fun j ↦ t ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
      have hterm : t ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) = (m.choose k : ℝ) * t ^ k := by
        rw [one_pow, mul_one, mul_comm]
      linarith [add_pow t 1 m, show (t + 1) ^ m = (1 + t) ^ m by ring, hterm]
  have h2 : ((n + r).choose n : ℝ) * y ^ r ≤ (1 + y) ^ (n + r) := by
    rw [show (n + r).choose n = (n + r).choose r by
      simpa [Nat.add_sub_cancel] using Nat.choose_symm (by omega : r ≤ n + r)]
    exact hbin (n + r) r y (by omega) (by dsimp only [y]; positivity)
  refine le_of_mul_le_mul_right ?_ (pow_pos (by dsimp only [y]; positivity : 0 < 1 + y) r)
  calc ((n.choose r : ℝ) * ((n + r).choose n : ℝ)) * (1 + y) ^ r
      = ((n.choose r : ℝ) * x ^ r) * (((n + r).choose n : ℝ) * y ^ r) := by
          rw [show 1 + y = x * y by dsimp only [x, y]; field_simp [hs2.ne']; linarith [hsq2],
            mul_pow]; ring
    _ ≤ (1 + x) ^ n * (1 + y) ^ (n + r) :=
          mul_le_mul (hbin n r x hr (by dsimp only [x]; positivity))
            h2 (by dsimp only [y]; positivity) (by dsimp only [x]; positivity)
    _ = (1 + Real.sqrt 2) ^ (2 * n) * (1 + y) ^ r := by
          rw [pow_add, ← mul_assoc, ← mul_pow,
            show (1 + x) * (1 + y) = (1 + Real.sqrt 2) ^ 2 by
              dsimp only [x, y]; field_simp [hs2.ne']; nlinarith [hsq2], ← pow_mul]

/-- Elementary binomial exponential upper bound: $a_n \le (n + 1)(1 + \sqrt{2})^{4n}$. -/
theorem aperyNumber_le_mul_pow (n : ℕ) :
    (aperyNumber n : ℝ) ≤ (n + 1 : ℝ) * (1 + Real.sqrt 2) ^ (4 * n) := by
  have hcast : (aperyNumber n : ℝ) = ((aperyNumber n : ℤ) : ℝ) := by simp
  rw [hcast, aperyNumber_eq_sum_sq_coeff_shiftedLegendre, Int.cast_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 + Real.sqrt 2) ^ (4 * n)) fun r hr ↦ ?_).trans_eq
    (by simp)
  rw [Polynomial.coeff_shiftedLegendre]; push_cast
  rw [show ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose n : ℝ)) ^ 2 =
      ((n.choose r : ℝ) * ((n + r).choose n : ℝ)) ^ 2 by
    rw [mul_assoc, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow, one_mul],
    show 4 * n = 2 * n * 2 by ring, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (choose_mul_choose_le_pow n r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) 2

end PaperLib.Nat

namespace Real

/-- Exact factor-$2$ linear-form decomposition of Beukers' triple integral:
$I_n = 2\left(a_n\,\mathrm{Re}\,\zeta(3) - \frac{b_n}{d_n^3}\right)$ for an integer $b_n$. -/
theorem beukersIntegral_eq_aperyLinearForm (n : ℕ) :
    ∃ b : ℤ, beukersIntegral n =
      2 * ((PaperLib.Nat.aperyNumber n : ℝ) * (riemannZeta 3).re -
        (b : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3)) := by
  let c : ℕ → ℤ := fun r ↦ (shiftedLegendre n).coeff r
  let F : ℕ → ℕ → ℝ := fun r s ↦ ((c r * c s : ℤ) : ℝ) * beukersMonomialIntegral r s
  have hexpand : beukersIntegral n =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), F r s :=
    beukersIntegral_eq_sum_beukersMonomialIntegral n
  have hsplit : (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), F r s) =
      (∑ r ∈ Finset.range (n + 1), F r r) +
        2 * ∑ r ∈ Finset.range (n + 1), ∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s := by
    have h1 : ∀ r ∈ Finset.range (n + 1), (∑ s ∈ Finset.range (n + 1), F r s) = F r r +
        ((∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s) +
          ∑ s ∈ (Finset.range (n + 1)).filter (r < ·), F r s) := fun r hr ↦ by
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.filter_ne',
        ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
      congr 2; ext s; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hs, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨hs, ·⟩) (⟨hs, ·⟩),
        fun h ↦ h.elim (fun ⟨hs, h⟩ ↦ ⟨hs, h.ne⟩) (fun ⟨hs, h⟩ ↦ ⟨hs, h.ne'⟩)⟩
    have hswap : (∑ r ∈ Finset.range (n + 1), ∑ s ∈ (Finset.range (n + 1)).filter (r < ·), F r s) =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h
      · dsimp only [F]; rw [mul_comm (c r) (c s), beukersMonomialIntegral_symm]
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hswap, two_mul]
  obtain ⟨b₁, hb₁⟩ := exists_sum_div_lcm n 3 (Finset.range (n + 1))
    (f := fun r ↦ ((c r : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 3) fun r hr ↦ by
      have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      obtain ⟨u, hu⟩ := exists_sum_div_lcm n 3 (Finset.Icc 1 r)
        (f := fun m ↦ 1 / (m : ℝ) ^ 3) fun m hm ↦ by
          have hmm := Finset.mem_Icc.mp hm
          obtain ⟨v, hv⟩ := inv_mul_pow_eq_div_lcm (k := 2) hmm.1 (hmm.2.trans hrn)
            hmm.1 (hmm.2.trans hrn)
          exact ⟨v, by rw [show (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 by ring, hv]⟩
      exact ⟨(c r) ^ 2 * u, by rw [hu]; push_cast; ring⟩
  obtain ⟨b₂, hb₂⟩ := exists_sum_div_lcm n 3 (Finset.range (n + 1))
    (f := fun r ↦ ∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s) fun r hr ↦ by
      have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine exists_sum_div_lcm n 3 _ fun s hs ↦ ?_
      have hsr := (Finset.mem_filter.mp hs).2
      obtain ⟨u, hu⟩ := exists_sum_div_lcm n 3 (Finset.Icc (s + 1) r)
        (f := fun m ↦ (1 / ((r - s : ℕ) : ℝ)) * (1 / (m : ℝ) ^ 2)) fun m hm ↦ by
          have hmm := Finset.mem_Icc.mp hm
          obtain ⟨v, hv⟩ := inv_mul_pow_eq_div_lcm (k := 2) (Nat.sub_pos_of_lt hsr) (by omega)
            (by omega) (hmm.2.trans hrn)
          exact ⟨v, by rw [div_mul_div_comm, one_mul, hv]⟩
      refine ⟨c r * c s * u, ?_⟩
      dsimp only [F]; rw [beukersMonomialIntegral_of_lt hsr, Finset.mul_sum, hu]; push_cast; ring
  have hdiag : (∑ r ∈ Finset.range (n + 1), F r r) =
      2 * ((PaperLib.Nat.aperyNumber n : ℝ) * (riemannZeta 3).re -
        (b₁ : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3)) := by
    have hcast : (PaperLib.Nat.aperyNumber n : ℝ) = ((PaperLib.Nat.aperyNumber n : ℤ) : ℝ) := by
      simp
    rw [← hb₁, hcast, PaperLib.Nat.aperyNumber_eq_sum_sq_coeff_shiftedLegendre, Int.cast_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [F]; rw [beukersMonomialIntegral_self]
      simp only [Int.cast_mul, Int.cast_pow, c]; ring
  exact ⟨b₁ - b₂, by rw [hexpand, hsplit, hdiag, hb₂, Int.cast_sub, sub_div]; ring⟩

/-- Rational linear-form representation of Beukers' triple integral: for every $n \in \mathbb{N}$,
there exist integers $u, v \in \mathbb{Z}$ such that
$I_n = \frac{u}{\mathrm{lcm}(1, \dots, n)^3} + v\,\mathrm{Re}\,\zeta(3)$. -/
theorem exists_int_linearForm_beukersIntegral (n : ℕ) :
    ∃ u v : ℤ,
      beukersIntegral n = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3) + (v : ℝ) * (riemannZeta 3).re := by
  obtain ⟨b, hb⟩ := beukersIntegral_eq_aperyLinearForm n
  refine ⟨-(2 * b), 2 * (PaperLib.Nat.aperyNumber n : ℤ), ?_⟩
  rw [hb]
  push_cast
  ring

private lemma sqrt_two_sub_one_inv : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ := by
  have h : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp [h.ne']; linarith [Real.sq_sqrt zero_le_two]

private lemma sqrt_two_sub_one_pow_four_eq_exp (n : ℕ) :
    (Real.sqrt 2 - 1) ^ (4 * n) = Real.exp (-(4 * Real.log (1 + Real.sqrt 2)) * (n : ℝ)) := by
  rw [sqrt_two_sub_one_inv, show (1 + Real.sqrt 2)⁻¹ = Real.exp (-Real.log (1 + Real.sqrt 2)) by
    rw [Real.exp_neg, Real.exp_log (by positivity)], ← Real.exp_natCast_mul]
  congr 1; push_cast; ring

private lemma one_add_sqrt_two_pow_four : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 by ring,
    show (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 by nlinarith [hsq2] ]; nlinarith [hsq2]

private lemma sqrt_two_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Quantitative decay constant: $e^3 (\sqrt{2} - 1)^4 < 3/5$. -/
theorem exp_three_mul_sqrt_two_sub_one_pow_four_lt :
    Real.exp 3 * (Real.sqrt 2 - 1) ^ 4 < 3 / 5 := by
  rw [sqrt_two_sub_one_inv, inv_pow, ← div_eq_mul_inv,
    div_lt_iff₀ (pow_pos (by positivity : 0 < 1 + Real.sqrt 2) 4), one_add_sqrt_two_pow_four]
  linarith [exp_nat_lt_d2 3 (by decide), sqrt_two_gt]

/-- Quantitative threshold inequality $3 < 4 \log(1 + \sqrt{2})$ underlying Beukers' proof. -/
theorem three_lt_four_mul_log_one_add_sqrt_two :
    (3 : ℝ) < 4 * Real.log (1 + Real.sqrt 2) := by
  have hpos : 0 < (1 + Real.sqrt 2) ^ 4 := pow_pos (by positivity) 4
  have h := exp_three_mul_sqrt_two_sub_one_pow_four_lt
  rw [sqrt_two_sub_one_inv, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpos] at h
  simpa [Real.log_pow] using (Real.lt_log_iff_exp_lt hpos).mpr (by linarith)

/-- Asymptotic vanishing $\mathrm{lcm}(1, \dots, n)^3 (\sqrt{2} - 1)^{4n} \to 0$ as
$n \to \infty$. -/
theorem tendsto_lcmUpto_cube_mul_beukersIntegral_decay :
    Filter.Tendsto (fun n : ℕ ↦ ((Nat.lcmUpto n : ℝ) ^ 3) * (Real.sqrt 2 - 1) ^ (4 * n))
      Filter.atTop (𝓝 0) := by
  let δ : ℝ := (4 * Real.log (1 + Real.sqrt 2) - 3) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [three_lt_four_mul_log_one_add_sqrt_two]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
    (pow_nonneg (beukersIntegrand_ratio_attains_max.1).1.le _)) ?_
    (Real.tendsto_exp_atBot.comp <|
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -δ < 0))
  filter_upwards [Nat.eventually_lcmUpto_pow_three_le_exp hδ] with n hn
  rw [sqrt_two_sub_one_pow_four_eq_exp]
  exact (mul_le_mul_of_nonneg_right (by simpa [Nat.cast_pow] using hn) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring)

private lemma apery_zetaThree_irrational_and_bound :
    Irrational (riemannZeta 3).re ∧
      Real.HasIrrationalityExponentBound (riemannZeta 3).re
        (8 * Real.log (1 + Real.sqrt 2) / (4 * Real.log (1 + Real.sqrt 2) - 3)) := by
  classical
  let b : ℕ → ℤ := fun n ↦ (beukersIntegral_eq_aperyLinearForm n).choose
  let u : ℕ → ℤ := fun n ↦ -(2 * b n)
  let v : ℕ → ℤ := fun n ↦ 2 * (PaperLib.Nat.aperyNumber n : ℤ)
  let D : ℕ → ℕ := fun n ↦ Nat.lcmUpto n ^ 3
  let c₀ : ℝ := 4 * Real.log (1 + Real.sqrt 2)
  have hlin : ∀ n : ℕ, (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * (riemannZeta 3).re =
      beukersIntegral n := fun n ↦ by
    dsimp only [u, v, D]; push_cast
    rw [(beukersIntegral_eq_aperyLinearForm n).choose_spec]; ring
  have hD1 : ∀ n : ℕ, 1 ≤ D n := fun n ↦ Nat.one_le_pow 3 (Nat.lcmUpto n) (Nat.lcmUpto_pos n)
  have hD_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((3 + δ) * (n : ℝ)) :=
    fun _ hδ ↦ by simpa [D] using Nat.eventually_lcmUpto_pow_three_le_exp hδ
  have hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * (riemannZeta 3).re| ≤
        Real.exp (-(c₀ - δ) * (n : ℝ)) := fun _ hδ ↦ by
    filter_upwards [eventually_const_mul_exp_le (2 * (riemannZeta 3).re) c₀ hδ] with n hn
    rw [hlin n, abs_of_pos (beukersIntegral_pos n)]
    exact (beukersIntegral_le_two_mul_riemannZeta_mul n).trans
      (by rwa [sqrt_two_sub_one_pow_four_eq_exp])
  refine ⟨Real.irrational_of_linearForm_bounds three_lt_four_mul_log_one_add_sqrt_two hD1
      (Eventually.of_forall fun n ↦ by rw [hlin n]; exact (beukersIntegral_pos n).ne')
      hI_up hD_up, ?_⟩
  have hbound := Real.hasIrrationalityExponentBound_of_linearForm_bounds
    (α := (riemannZeta 3).re) (c₀ := c₀) (c₁ := c₀) (c₂ := 3) (u := u) (v := v) (D := D)
    three_lt_four_mul_log_one_add_sqrt_two hD1
    (fun _ hδ ↦ by filter_upwards [eventually_beukersIntegral_ge_exp hδ] with n hn
                   rw [hlin n, abs_of_pos (beukersIntegral_pos n)]; exact hn)
    hI_up
    (fun δ hδ ↦ by
      filter_upwards [eventually_ge_atTop (Nat.ceil (8 / δ ^ 2) + Nat.ceil (2 / δ) + 1)] with n hn
      have ha := (div_le_iff₀ (pow_pos hδ 2)).mp
        ((Nat.le_ceil (8 / δ ^ 2)).trans (Nat.cast_le.mpr (by omega : Nat.ceil (8 / δ ^ 2) ≤ n)))
      have hb := (div_le_iff₀ hδ).mp
        ((Nat.le_ceil (2 / δ)).trans (Nat.cast_le.mpr (by omega : Nat.ceil (2 / δ) ≤ n)))
      have hsq : (δ * (n : ℝ) / 2 + 1) ^ 2 ≤ Real.exp (δ * (n : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2).trans_eq
          (by rw [sq, ← Real.exp_add]; congr 1; ring)
      have hlin2 : 2 * ((n : ℝ) + 1) ≤ Real.exp (δ * (n : ℝ)) := by nlinarith [hsq]
      have hpow : (1 + Real.sqrt 2) ^ (4 * n) = Real.exp (c₀ * (n : ℝ)) := by
        rw [show 1 + Real.sqrt 2 = Real.exp (Real.log (1 + Real.sqrt 2)) from
          (Real.exp_log (by positivity)).symm, ← Real.exp_natCast_mul]
        congr 1; dsimp only [c₀]; push_cast; ring
      rw [abs_of_pos (by
        dsimp only [v]; push_cast; have := PaperLib.Nat.aperyNumber_pos n; positivity)]
      exact ((show (v n : ℝ) ≤ (2 * ((n : ℝ) + 1)) * Real.exp (c₀ * (n : ℝ)) by
          dsimp only [v]; push_cast; rw [← hpow]
          linarith [mul_le_mul_of_nonneg_left
            (PaperLib.Nat.aperyNumber_le_mul_pow n) zero_le_two]).trans
        (mul_le_mul_of_nonneg_right hlin2 (Real.exp_pos _).le)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring))
    hD_up
  rwa [show (c₀ + c₀) / (c₀ - 3) =
      8 * Real.log (1 + Real.sqrt 2) / (4 * Real.log (1 + Real.sqrt 2) - 3) by
    dsimp only [c₀]; ring] at hbound

/-- **Apéry's theorem**: the real Riemann zeta value $\mathrm{Re}\,\zeta(3)$ is irrational. -/
theorem irrational_riemannZeta_three : Irrational (riemannZeta 3).re :=
  apery_zetaThree_irrational_and_bound.1

/-- **Apéry's theorem in series form**: $\sum_{n=0}^\infty \frac{1}{(n + 1)^3}$ is irrational. -/
theorem irrational_tsum_one_div_nat_add_one_cube :
    Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
  simpa only [Nat.cast_add, Nat.cast_one,
    Harmonic.tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 3), Nat.cast_ofNat] using
    irrational_riemannZeta_three

/-- Numerical upper bound on the Beukers–Apéry irrationality exponent:
$\frac{8\log(1 + \sqrt{2})}{4\log(1 + \sqrt{2}) - 3} < 14$. -/
theorem apery_irrationalityMeasure_bound_lt_fourteen :
    8 * Real.log (1 + Real.sqrt 2) / (4 * Real.log (1 + Real.sqrt 2) - 3) < 14 := by
  rw [div_lt_iff₀ (sub_pos.mpr three_lt_four_mul_log_one_add_sqrt_two)]
  have hpow8 : (1 + Real.sqrt 2) ^ 8 = 577 + 408 * Real.sqrt 2 := by
    rw [show (1 + Real.sqrt 2) ^ 8 = ((1 + Real.sqrt 2) ^ 4) ^ 2 by ring, one_add_sqrt_two_pow_four]
    nlinarith [Real.sq_sqrt zero_le_two]
  have hlog : (7 : ℝ) < 8 * Real.log (1 + Real.sqrt 2) := by
    simpa [Real.log_pow] using (Real.lt_log_iff_exp_lt (pow_pos (by positivity) 8)).mpr
      (by rw [hpow8]; linarith [exp_nat_lt_d2 7 (by decide), sqrt_two_gt] :
        Real.exp 7 < (1 + Real.sqrt 2) ^ 8)
  linarith

/-- Explicit Beukers–Apéry irrationality measure upper bound for $\mathrm{Re}\,\zeta(3)$. -/
theorem apery_irrationalityMeasure_riemannZeta_three :
    ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ (p q : ℤ), Q₀ ≤ (q : ℝ) →
      (p : ℝ) / (q : ℝ) ≠ (riemannZeta 3).re →
      (q : ℝ) ^ (-(8 * Real.log (1 + Real.sqrt 2) /
        (4 * Real.log (1 + Real.sqrt 2) - 3)) - ε) <
        |(riemannZeta 3).re - (p : ℝ) / (q : ℝ)| :=
  apery_zetaThree_irrational_and_bound.2

/-- $\mathrm{Re}\,\zeta(3)$ is not a Liouville number. -/
theorem not_liouville_riemannZeta_three : ¬ Liouville (riemannZeta 3).re :=
  apery_zetaThree_irrational_and_bound.2.not_liouville

end Real

end LinearFormAndApery
