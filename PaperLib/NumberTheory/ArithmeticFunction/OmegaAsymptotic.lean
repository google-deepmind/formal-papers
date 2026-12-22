module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic

/-!
# Saffari's Asymptotic Expansion for the Summatory Function of $\omega(n)$

This module establishes Saffari's (1970) complete asymptotic expansion for the summatory function
of the number of distinct prime factors $\omega(n)$ and its average order, under standard Lean
axioms via the Prime Number Theorem with arbitrary logarithmic power saving:
* the Saffari constants
  $c_j = -\int_1^\infty \frac{\{t\}}{t^2} (\log t)^{j-1}\,dt$,
  their absolute convergence, and the explicit evaluation $c_1 = \gamma - 1$;
* the arbitrary-order logarithmic error bound for Mertens' second sum
  $\bigl|M_2(x) - \log\log x - B\bigr| \le C_A / (\log x)^A$ for $x \ge 3$;
* the full asymptotic expansions for $\sum_{p \le n} \lfloor n / p \rfloor$,
  $\sum_{k = 1}^n \omega(k)$, and $\frac{1}{n} \sum_{k = 1}^n \omega(k)$ to any order $r \ge 0$.

## Main declarations

- `ArithmeticFunction.saffariCoeff`, `ArithmeticFunction.saffariCoeff_def`
- `ArithmeticFunction.integrableOn_fract_div_sq_mul_log_pow`
- `ArithmeticFunction.saffariCoeff_one`
- `ArithmeticFunction.exists_abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le`
- `ArithmeticFunction.sum_primesLE_div_asymptotic_expansion`
- `ArithmeticFunction.sum_cardDistinctFactors_asymptotic_expansion`
- `ArithmeticFunction.avg_cardDistinctFactors_asymptotic_expansion`

## References

* Mehdi Hassani, Mohammadreza Esfandiari, *On the geometric mean of the values of positive
  multiplicative arithmetical functions*, arXiv:2210.04605 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped Asymptotics Topology

namespace ArithmeticFunction

open scoped omega

/-! ### Shared private helpers -/

private lemma fract_eq_sub_nat {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) : Int.fract t = t - (k : ℝ) := by
  have hfl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast ht.1.le, by simpa [Nat.cast_add, Nat.cast_one] using ht.2⟩
  rw [Int.fract, hfl]
  norm_cast

private lemma sum_Icc_succ_eq_sum_Ico {α : Type*} [AddCommMonoid α]
    (a b : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc (a + 1) b, f k = ∑ k ∈ Finset.Ico a b, f (k + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]

private lemma antitoneOn_primeCounting_div (n : ℕ) :
    AntitoneOn (fun u : ℝ ↦ (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  exact Nat.cast_le.mpr (Nat.monotone_primeCounting
    (Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hu huv)))

private lemma intervalIntegrable_primeCounting_div (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) volume a b := by
  refine ((antitoneOn_primeCounting_div n).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact fun u hu ↦ ha.trans_le hu.1

private lemma measurable_primeCounting_floor :
    Measurable (fun t : ℝ ↦ (⌊t⌋₊.primeCounting : ℝ)) :=
  (Nat.mono_cast.comp (Nat.monotone_primeCounting.comp Nat.floor_mono)).measurable

private lemma integrableOn_primeCounting_div_sq {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊.primeCounting : ℝ) / t ^ 2) (Set.Ioc a b) := by
  have hbdd : ∀ t ∈ Set.Ioc a b,
      ‖(⌊t⌋₊.primeCounting : ℝ) / t ^ 2‖ ≤ (⌊b⌋₊.primeCounting : ℝ) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg t))]
    have hpi : (⌊t⌋₊.primeCounting : ℝ) ≤ (⌊b⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono ht.2))
    have hsq : (1 : ℝ) ≤ t ^ 2 := by nlinarith [ha.trans_lt ht.1]
    exact (div_le_self (Nat.cast_nonneg _) hsq).trans hpi
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono'
    (measurable_primeCounting_floor.div (measurable_id.pow_const 2)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono hbdd)

/-! ### Part 1: Saffari coefficients and integrability -/

private lemma log_pow_le_rpow_half (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ m ≤ (2 * ((m : ℝ) + 1)) ^ m * t ^ ((1 : ℝ) / 2) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set α : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hlog_le : α * Real.log t ≤ t ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 α)
    rw [Real.log_rpow ht0] at h1; linarith
  have hlog_bound : Real.log t ≤ (2 * ((m : ℝ) + 1)) * t ^ α := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
    have hsimp : (2 * ((m : ℝ) + 1)) * (α * Real.log t) = Real.log t := by dsimp [α]; field_simp
    linarith
  have hpow := pow_le_pow_left₀ (Real.log_nonneg ht) hlog_bound m
  rw [mul_pow, ← Real.rpow_natCast (t ^ α) m, ← Real.rpow_mul ht0.le] at hpow
  have hexp : α * (m : ℝ) ≤ (1 : ℝ) / 2 := by
    dsimp [α]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht hexp) (by positivity))

private lemma log_pow_div_sq_le_rpow (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ m / t ^ 2 ≤ (2 * ((m : ℝ) + 1)) ^ m * t ^ (-(3 : ℝ) / 2) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  refine (div_le_div_of_nonneg_right (log_pow_le_rpow_half m ht) (sq_nonneg t)).trans_eq ?_
  rw [mul_div_assoc]; congr 1
  rw [show (t : ℝ) ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht0]; norm_num

private lemma integrableOn_log_pow_div_sq_Ioi (m : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ m / t ^ 2) (Set.Ioi a) := by
  have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 : ℝ) / 2) < -1)
    (zero_lt_one.trans_le ha)).const_mul ((2 * ((m : ℝ) + 1)) ^ m)
  refine hdom.mono'
    ((Real.measurable_log.pow_const m).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ha.trans (le_of_lt ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg (Real.log_nonneg ht1) m)
    (sq_nonneg t))]
  exact log_pow_div_sq_le_rpow m ht1

private lemma integral_log_pow_div_sq_Ioi_le (m : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Set.Ioi a, (Real.log t) ^ m / t ^ 2 ≤
      2 * (2 * ((m : ℝ) + 1)) ^ m * a ^ (-(1 : ℝ) / 2) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 : ℝ) / 2) < -1) ha0).const_mul
    ((2 * ((m : ℝ) + 1)) ^ m)
  have hle : ∫ t in Set.Ioi a, (Real.log t) ^ m / t ^ 2 ≤
      ∫ t in Set.Ioi a, (2 * ((m : ℝ) + 1)) ^ m * t ^ (-(3 : ℝ) / 2) :=
    setIntegral_mono_on (integrableOn_log_pow_div_sq_Ioi m ha) hdom measurableSet_Ioi
      fun t ht ↦ log_pow_div_sq_le_rpow m (ha.trans (le_of_lt ht))
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-(3 : ℝ) / 2) < -1) ha0,
    show -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 by norm_num]; ring

/-- The `j`-th Saffari coefficient
`c_j = - ∫ t in (1, ∞), ({t} / t ^ 2) * (log t) ^ (j - 1)` appearing in the asymptotic
expansion of the summatory function of `ω`. -/
noncomputable def saffariCoeff (j : ℕ) : ℝ :=
  - ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ 2 * (Real.log t) ^ (j - 1)

/-- Defining integral formula for `ArithmeticFunction.saffariCoeff`. -/
lemma saffariCoeff_def (j : ℕ) :
    saffariCoeff j = - ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ 2 * (Real.log t) ^ (j - 1) :=
  (rfl)

/-- For every natural number `m`, the integrand `({t} / t ^ 2) * (log t) ^ m` defining the
Saffari coefficients is integrable on `(1, ∞)`. -/
theorem integrableOn_fract_div_sq_mul_log_pow (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Int.fract t / t ^ 2 * (Real.log t) ^ m) (Set.Ioi (1 : ℝ)) := by
  refine (integrableOn_log_pow_div_sq_Ioi m le_rfl).mono'
    ((measurable_fract.div (measurable_id.pow_const 2)).mul
      (Real.measurable_log.pow_const m)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have hnonneg : 0 ≤ Int.fract t / t ^ 2 * (Real.log t) ^ m :=
    mul_nonneg (div_nonneg (Int.fract_nonneg t) (sq_nonneg t))
      (pow_nonneg (Real.log_nonneg ht1) m)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
  simpa using mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le
    (pow_nonneg (Real.log_nonneg ht1) m)

private lemma integral_fract_div_sq_unit (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Int.fract t / t ^ 2 =
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) - 1 / ((k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hcongr : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Int.fract t / t ^ 2 =
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 / t - (k : ℝ) * t ^ (-2 : ℤ)) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (hk_pos.trans ht.1).ne'
    rw [fract_eq_sub_nat ht, zpow_neg, zpow_two]; field_simp
  have hnotmem : (0 : ℝ) ∉ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le hle]; intro h0; linarith [h0.1]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hle]
    exact continuousOn_const.div continuousOn_id fun t ht ↦ (hk_pos.trans_le ht.1).ne'
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * t ^ (-2 : ℤ))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hle]
    exact continuousOn_const.mul (continuousOn_id.zpow₀ (-2) fun t ht ↦
      Or.inl (hk_pos.trans_le ht.1).ne')
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos hk_pos hk1_pos, integral_zpow (Or.inr ⟨by norm_num, hnotmem⟩),
    Real.log_div hk1_pos.ne' hk_pos.ne', show (-2 : ℤ) + 1 = (-1 : ℤ) by norm_num,
    zpow_neg_one, zpow_neg_one]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
  congr 1; rw [hcast]; field_simp; ring

private lemma integral_fract_div_sq_one_to_nat (N : ℕ) :
    ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), Int.fract t / t ^ 2 =
      1 - ((harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ)) := by
  have hint_all : ∀ k ∈ Set.Ico 1 (N + 1),
      IntervalIntegrable (fun t : ℝ ↦ Int.fract t / t ^ 2) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)]
    simpa [pow_zero] using (integrableOn_fract_div_sq_mul_log_pow 0).mono_set
      (fun t (ht : t ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ↦ hk1.trans_lt ht.1)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ)) (Nat.succ_pos N) hint_all
  simp only [Nat.cast_one] at hsplit
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (N + 1),
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Int.fract t / t ^ 2 =
      ∑ k ∈ Finset.range N,
        ((Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) -
          1 / ((k + 2 : ℕ) : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm 1 k]; exact integral_fract_div_sq_unit (k + 1) (by omega)
  rw [← hsplit, hsum_eq, Finset.sum_sub_distrib]
  have htele : ∑ k ∈ Finset.range N,
      (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) =
      Real.log ((N + 1 : ℕ) : ℝ) := by
    simpa only [Nat.zero_add, Nat.cast_one, Real.log_one, sub_zero, Nat.add_assoc] using
      Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ)) N
  have hharm : ∀ m : ℕ, (harmonic (m + 1) : ℝ) =
      1 + ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp [harmonic_succ]
    | succ m ih =>
      rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]; push_cast; ring
  linarith [hharm N]

/-- The first Saffari coefficient equals `γ - 1`, where `γ` is the Euler–Mascheroni constant. -/
theorem saffariCoeff_one : saffariCoeff 1 = Real.eulerMascheroniConstant - 1 := by
  rw [saffariCoeff_def]; simp only [Nat.sub_self, pow_zero, mul_one]
  have hint : IntegrableOn (fun t : ℝ ↦ Int.fract t / t ^ 2) (Set.Ioi (1 : ℝ)) := by
    simpa [pow_zero] using integrableOn_fract_div_sq_mul_log_pow 0
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), Int.fract t / t ^ 2)
      atTop (𝓝 (∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ (1 : ℝ) - ((harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) :=
    tendsto_const_nhds.sub (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1))
  rw [funext integral_fract_div_sq_one_to_nat] at htend_int
  linarith [tendsto_nhds_unique htend_int htend_rhs]

/-! ### Part 2: Sharp PNT error for Mertens' second sum -/

private lemma sum_indicator_prime_eq_primeCounting (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0) = (⌊t⌋₊.primeCounting : ℝ) := by
  rw [← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, Nat.primesLE_card_eq_primeCounting]

private lemma mertensSecondSum_eq_abel (x : ℝ) :
    EulerProduct.mertensSecondSum x =
      (⌊x⌋₊.primeCounting : ℝ) / x +
        ∫ t in Set.Ioc (2 : ℝ) x, (⌊t⌋₊.primeCounting : ℝ) / t ^ 2 := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then 1 else 0
  let f : ℝ → ℝ := fun t ↦ t⁻¹
  have hc0 : c 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h Nat.not_prime_zero
  have hc1 : c 1 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h Nat.not_prime_one
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt f (-(t ^ 2)⁻¹) t := fun t ht ↦
    hasDerivAt_inv (by linarith [ht.1])
  have hf_cont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) :=
    ((continuousOn_id.pow 2).inv₀ fun t ht ↦ by
      change t ^ 2 ≠ 0; positivity [zero_lt_two.trans_le ht.1]).neg
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) :=
    hf_cont.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hf_deriv t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = EulerProduct.mertensSecondSum x := by
    rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]; split_ifs <;> simp [one_div]
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      - ∫ t in Set.Ioc (2 : ℝ) x, (⌊t⌋₊.primeCounting : ℝ) / t ^ 2 := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, sum_indicator_prime_eq_primeCounting]
    ring
  rw [hlhs, sum_indicator_prime_eq_primeCounting, hint_eq] at habel
  have hfx : f x * (⌊x⌋₊.primeCounting : ℝ) = (⌊x⌋₊.primeCounting : ℝ) / x := by
    dsimp [f]; ring
  linarith

private lemma logIntegral_div_add_integral {x : ℝ} (hx : 2 ≤ x) :
    TauCeti.Real.logIntegral x / x + ∫ t in Set.Ioc (2 : ℝ) x, TauCeti.Real.logIntegral t / t ^ 2 =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
  let F : ℝ → ℝ := fun t ↦ Real.log (Real.log t) - TauCeti.Real.logIntegral t / t
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt F (TauCeti.Real.logIntegral t / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := one_lt_two.trans_le ht.1
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)
    have h2 : HasDerivAt (fun u : ℝ ↦ TauCeti.Real.logIntegral u / u)
        (((Real.log t)⁻¹ * t - TauCeti.Real.logIntegral t * 1) / t ^ 2) t :=
      (TauCeti.Real.hasDerivAt_logIntegral ht1).fun_div (hasDerivAt_id t) ht0
    convert h1.sub h2 using 1
    field_simp
    ring
  have hcont_li : ContinuousOn TauCeti.Real.logIntegral (Set.Icc (2 : ℝ) x) :=
    TauCeti.Real.differentiableOn_logIntegral.continuousOn.mono
      fun _ ht ↦ one_lt_two.trans_le ht.1
  have hint : IntervalIntegrable (fun t : ℝ ↦ TauCeti.Real.logIntegral t / t ^ 2)
      volume (2 : ℝ) x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hx]
    exact hcont_li.div (continuousOn_id.pow 2) fun t ht ↦ by
      change t ^ 2 ≠ 0; linarith [sq_pos_of_pos (zero_lt_two.trans_le ht.1)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hx] at hftc
  have hF2 : F 2 = Real.log (Real.log 2) := by
    dsimp [F]; rw [TauCeti.Real.logIntegral_two, zero_div, sub_zero]
  have hFx : F x = Real.log (Real.log x) - TauCeti.Real.logIntegral x / x := rfl
  linarith

private lemma hasDerivAt_neg_inv_log_pow (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(((k + 1 : ℝ) * (Real.log u) ^ (k + 1))⁻¹))
      (t⁻¹ / (Real.log t) ^ (k + 2)) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hpow : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (k + 1))
      ((k + 1 : ℝ) * (Real.log t) ^ k * t⁻¹) t := by
    simpa [Nat.cast_add, Nat.cast_one] using (Real.hasDerivAt_log ht0).fun_pow (k + 1)
  have hinv := ((hpow.const_mul (k + 1 : ℝ)).inv
    (mul_ne_zero (by positivity) (pow_ne_zero _ hlogt))).neg
  convert hinv using 1
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma tendsto_neg_inv_log_pow_atTop (k : ℕ) :
    Tendsto (fun u : ℝ ↦ -(((k + 1 : ℝ) * (Real.log u) ^ (k + 1))⁻¹)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun u : ℝ ↦ (k + 1 : ℝ) * (Real.log u) ^ (k + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp Real.tendsto_log_atTop)
  simpa using (tendsto_inv_atTop_zero.comp hmul).neg

private lemma integrableOn_inv_div_log_pow_Ioi (k : ℕ) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ / (Real.log t) ^ (k + 2)) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht ↦ hasDerivAt_neg_inv_log_pow k (ha.trans_le ht))
    (fun _ ht ↦ div_nonneg (inv_nonneg.mpr (zero_le_one.trans (ha.trans ht).le))
      (pow_nonneg (Real.log_nonneg (ha.trans ht).le) _))
    (tendsto_neg_inv_log_pow_atTop k)

private lemma integral_inv_div_log_pow_Ioi (k : ℕ) {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, t⁻¹ / (Real.log t) ^ (k + 2) =
      1 / ((k + 1 : ℝ) * (Real.log a) ^ (k + 1)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht ↦ hasDerivAt_neg_inv_log_pow k (ha.trans_le ht))
    (fun _ ht ↦ div_nonneg (inv_nonneg.mpr (zero_le_one.trans (ha.trans ht).le))
      (pow_nonneg (Real.log_nonneg (ha.trans ht).le) _))
    (tendsto_neg_inv_log_pow_atTop k)]
  ring

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- Arbitrary-order logarithmic error bound for Mertens' second sum: for every `A : ℕ`, there is
`C > 0` such that `|M₂(x) - log(log x) - B| ≤ C / (log x) ^ A` for all `x ≥ 3`. -/
theorem exists_abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
        EulerProduct.meisselMertensConstant| ≤ C / (Real.log x) ^ A := by
  obtain ⟨C₀, hC₀_pos, hPNT⟩ :=
    Chebyshev.exists_abs_primeCounting_sub_integral_inv_log_le (A + 2)
  let E : ℝ → ℝ := fun t ↦ (⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t
  have hE_bound : ∀ t : ℝ, 2 ≤ t → |E t| ≤ C₀ * t / (Real.log t) ^ (A + 2) := fun t ht ↦ by
    simpa [E, TauCeti.Real.logIntegral_def] using hPNT t ht
  have hE_meas :
      AEStronglyMeasurable (fun t : ℝ ↦ E t / t ^ 2) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hm2 : ContinuousOn TauCeti.Real.logIntegral (Set.Ioi (1 : ℝ)) :=
      TauCeti.Real.differentiableOn_logIntegral.continuousOn
    have hmul : AEStronglyMeasurable (fun t : ℝ ↦ E t * (t ^ 2)⁻¹)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (measurable_primeCounting_floor.aestronglyMeasurable.restrict.sub
        (hm2.aestronglyMeasurable measurableSet_Ioi)).mul
        ((measurable_id.pow_const 2).inv.aestronglyMeasurable.restrict)
    simpa only [div_eq_mul_inv] using hmul
  have hE_div_le : ∀ {t : ℝ}, 2 ≤ t → ‖E t / t ^ 2‖ ≤ C₀ * (t⁻¹ / (Real.log t) ^ (A + 2)) := by
    intro t ht2
    have ht0 : 0 < t := zero_lt_two.trans_le ht2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
    calc |E t| / t ^ 2 ≤ (C₀ * t / (Real.log t) ^ (A + 2)) / t ^ 2 :=
          div_le_div_of_nonneg_right (hE_bound t ht2) (sq_nonneg t)
      _ = C₀ * (t⁻¹ / (Real.log t) ^ (A + 2)) := by field_simp
  have hE_int : ∀ {a : ℝ}, 2 ≤ a → IntegrableOn (fun t : ℝ ↦ E t / t ^ 2) (Set.Ioi a) := by
    intro a ha
    refine ((integrableOn_inv_div_log_pow_Ioi A (one_lt_two.trans_le ha)).const_mul C₀).mono'
      (hE_meas.mono_set (Set.Ioi_subset_Ioi (one_lt_two.le.trans ha))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hE_div_le (ha.trans (le_of_lt ht))
  let B₀ : ℝ := -Real.log (Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), E t / t ^ 2
  have hmain_eq : ∀ x : ℝ, 2 ≤ x →
      EulerProduct.mertensSecondSum x - Real.log (Real.log x) - B₀ =
        E x / x - ∫ t in Set.Ioi x, E t / t ^ 2 := by
    intro x hx
    have hsub_int :
        (∫ t in Set.Ioc (2 : ℝ) x, (⌊t⌋₊.primeCounting : ℝ) / t ^ 2) -
          (∫ t in Set.Ioc (2 : ℝ) x, TauCeti.Real.logIntegral t / t ^ 2) =
        ∫ t in Set.Ioc (2 : ℝ) x, E t / t ^ 2 := by
      have hcont_li : ContinuousOn TauCeti.Real.logIntegral (Set.Icc (2 : ℝ) x) :=
        TauCeti.Real.differentiableOn_logIntegral.continuousOn.mono
          fun _ ht ↦ one_lt_two.trans_le ht.1
      have hi2 : IntegrableOn (fun t : ℝ ↦ TauCeti.Real.logIntegral t / t ^ 2)
          (Set.Ioc (2 : ℝ) x) :=
        (hcont_li.div (continuousOn_id.pow 2) fun t ht ↦ by
          change t ^ 2 ≠ 0; linarith [sq_pos_of_pos (zero_lt_two.trans_le ht.1)]).integrableOn_Icc
          |>.mono_set Set.Ioc_subset_Icc_self
      rw [← integral_sub (integrableOn_primeCounting_div_sq (b := x) one_le_two) hi2]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by dsimp [E]; ring
    have hu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hE_int le_rfl).mono_set Set.Ioc_subset_Ioi_self) (hE_int hx)
    rw [Set.Ioc_union_Ioi_eq_Ioi hx] at hu
    have hdiv : (⌊x⌋₊.primeCounting : ℝ) / x - TauCeti.Real.logIntegral x / x = E x / x := by
      dsimp [E]; ring
    have hB₀ : B₀ = -Real.log (Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), E t / t ^ 2 := rfl
    linarith [mertensSecondSum_eq_abel x, logIntegral_div_add_integral hx]
  have herr_bound : ∀ x : ℝ, 2 ≤ x →
      |EulerProduct.mertensSecondSum x - Real.log (Real.log x) - B₀| ≤
        C₀ / (Real.log x) ^ (A + 2) + C₀ / ((A + 1 : ℝ) * (Real.log x) ^ (A + 1)) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_two.trans_le hx
    have hx1 : 1 < x := one_lt_two.trans_le hx
    rw [hmain_eq x hx]
    have h1 : |E x / x| ≤ C₀ / (Real.log x) ^ (A + 2) := by
      rw [abs_div, abs_of_pos hx0]
      exact (div_le_div_of_nonneg_right (hE_bound x hx) hx0.le).trans_eq (by field_simp)
    have h2 : |∫ t in Set.Ioi x, E t / t ^ 2| ≤ C₀ / ((A + 1 : ℝ) * (Real.log x) ^ (A + 1)) := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ∫ t in Set.Ioi x, ‖E t / t ^ 2‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi x, C₀ * (t⁻¹ / (Real.log t) ^ (A + 2)) :=
            setIntegral_mono_on (hE_int hx).norm
              ((integrableOn_inv_div_log_pow_Ioi A hx1).const_mul C₀) measurableSet_Ioi
              fun _ ht ↦ hE_div_le (hx.trans (le_of_lt ht))
        _ = C₀ / ((A + 1 : ℝ) * (Real.log x) ^ (A + 1)) := by
            rw [integral_const_mul, integral_inv_div_log_pow_Ioi A hx1]; ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hB₀_eq : B₀ = EulerProduct.meisselMertensConstant := by
    have h1 : Tendsto (fun x : ℝ ↦ C₀ / (Real.log x) ^ (A + 2) +
        C₀ / ((A + 1 : ℝ) * (Real.log x) ^ (A + 1))) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun x : ℝ ↦ C₀ / (Real.log x) ^ (A + 2)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (Nat.succ_ne_zero _)).comp Real.tendsto_log_atTop)
      have ht2 : Tendsto (fun x : ℝ ↦ C₀ / ((A + 1 : ℝ) * (Real.log x) ^ (A + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity)
          ((tendsto_pow_atTop (Nat.succ_ne_zero _)).comp Real.tendsto_log_atTop))
      simpa using ht1.add ht2
    refine tendsto_nhds_unique (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      EulerProduct.tendsto_mertensSecondSum_sub_log_log
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h1) ε hε
    refine ⟨max 2 M, fun x hx ↦ ?_⟩
    rw [Real.dist_eq]
    have hm := hM x (le_trans (le_max_right _ _) hx)
    have hlp : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le (le_trans (le_max_left _ _) hx))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    exact (herr_bound x (le_trans (le_max_left _ _) hx)).trans_lt hm
  refine ⟨2 * C₀, by positivity, fun x hx ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hlog_pos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  rw [← hB₀_eq]
  have hd1 : C₀ / (Real.log x) ^ (A + 2) ≤ C₀ / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left hC₀_pos.le (pow_pos hlog_pos A) (pow_le_pow_right₀ hlog1 (by omega))
  have hd2 : C₀ / ((A + 1 : ℝ) * (Real.log x) ^ (A + 1)) ≤ C₀ / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left hC₀_pos.le (pow_pos hlog_pos A)
      ((pow_le_pow_right₀ hlog1 (by omega : A ≤ A + 1)).trans (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) A] : (1 : ℝ) ≤ A + 1) (by positivity)))
  linarith [herr_bound x (by linarith), show (2 * C₀) / (Real.log x) ^ A =
    C₀ / (Real.log x) ^ A + C₀ / (Real.log x) ^ A by ring]

/-! ### Part 3: Combinatorial identities and Euler–Maclaurin analysis -/

private lemma sum_cardDistinctFactors_eq_sum_primesLE_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (ω k : ℝ) = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) := by
  suffices h : ∑ k ∈ Finset.Icc 1 n, ω k = ∑ p ∈ Nat.primesLE n, n / p by exact_mod_cast h
  have h1 : ∀ k ∈ Finset.Icc 1 n,
      ω k = ∑ p ∈ Nat.primesLE n, if p ∣ k then 1 else 0 := by
    intro k hk
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Finset.card_filter]
    congr 1; ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primesLE]
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd).trans hkn, hp⟩,
      hdvd⟩, fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨hp, hdvd, hk0⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.card_filter]
  have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
  have hcard : ((Finset.Icc 1 n).filter (p ∣ ·)).card = (Finset.Icc 1 (n / p)).card := by
    refine Finset.card_bij (fun k _ ↦ k / p) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨(Nat.le_div_iff_mul_le hp_pos).mpr (by
          rw [one_mul]; exact Nat.le_of_dvd (by omega) hk.2),
        Nat.div_le_div_right hk.1.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hp_pos hj.1, (Nat.mul_le_mul_left p hj.2).trans (Nat.mul_div_le n p)⟩,
        dvd_mul_right p j⟩
  rw [hcard, Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_primesLE_div_eq_sum_primeCounting_div (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ((n / k).primeCounting : ℝ) := by
  suffices h : ∑ p ∈ Nat.primesLE n, (n / p) = ∑ k ∈ Finset.Icc 1 n, (n / k).primeCounting by
    exact_mod_cast h
  have h1 : ∀ p ∈ Nat.primesLE n,
      n / p = ∑ k ∈ Finset.Icc 1 n, if k ≤ n / p then 1 else 0 := by
    intro p _
    rw [← Finset.card_filter]
    have hsub : (Finset.Icc 1 n).filter (· ≤ n / p) = Finset.Icc 1 (n / p) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (Nat.div_le_self n p)⟩, h2⟩⟩
    rw [hsub, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.card_filter, ← Nat.primesLE_card_eq_primeCounting]
  congr 1; ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  constructor
  · rintro ⟨⟨_, hp⟩, hle⟩
    exact ⟨(Nat.le_div_iff_mul_le hk_pos).mpr (by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hle), hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hle.trans (Nat.div_le_self n k), hp⟩, (Nat.le_div_iff_mul_le hp.pos).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk_pos).mp hle)⟩

private lemma mul_integral_primeCounting_div_sq_eq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), (⌊t⌋₊.primeCounting : ℝ) / t ^ 2 =
      ∫ u in (1 : ℝ)..(n : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let f : ℝ → ℝ := fun t ↦ (⌊t⌋₊.primeCounting : ℝ) / t ^ 2
  let g : ℝ → ℝ := fun u ↦ (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)
  have hzero_12 : ∫ t in Set.Ioc (1 : ℝ) (2 : ℝ), f t = 0 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hfl : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
      ⟨by norm_num; exact ht.1.le, by norm_num; exact ht.2⟩
    dsimp [f]; rw [hfl, Nat.primeCounting_one, Nat.cast_zero, zero_div]
  have hint_1n := integrableOn_primeCounting_div_sq (b := (n : ℝ)) le_rfl
  have hlhs_1n : ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), f t = ∫ t in (1 : ℝ)..(n : ℝ), f t := by
    rw [intervalIntegral.integral_of_le hn_ge1]
    have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_1n.mono_set (Set.Ioc_subset_Ioc_right hn_ge2))
      (hint_1n.mono_set (Set.Ioc_subset_Ioc_left one_le_two))
    rw [Set.Ioc_union_Ioc_eq_Ioc one_le_two hn_ge2, hzero_12, zero_add] at hsplit
    exact hsplit.symm
  have hsplit_lhs : ∫ t in (1 : ℝ)..(n : ℝ), f t =
      ∑ m ∈ Finset.Ico 1 n, (m.primeCounting : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    have hpart := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
      (a := fun m : ℕ ↦ (m : ℝ)) (f := f) (by omega : 1 ≤ n) fun m hm ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ m)]
        exact integrableOn_primeCounting_div_sq (by exact_mod_cast hm.1 : (1 : ℝ) ≤ (m : ℝ))
    simp only [Nat.cast_one] at hpart
    rw [← hpart]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ t in Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ), f t =
        ∫ t in Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ), (m.primeCounting : ℝ) * t ^ (-2 : ℤ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hfl : ⌊t⌋₊ = m := (Nat.floor_eq_iff (hm_pos.trans ht.1).le).mpr
        ⟨ht.1.le, by simpa [Nat.cast_add, Nat.cast_one] using ht.2⟩
      dsimp [f]; rw [hfl, zpow_neg, zpow_two, div_eq_mul_inv, pow_two]
    have hnotmem : (0 : ℝ) ∉ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hle]; intro h0; linarith [h0.1]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hnotmem⟩),
      show (-2 : ℤ) + 1 = (-1 : ℤ) by norm_num, zpow_neg_one, zpow_neg_one]
    congr 1; field_simp; ring
  let a : ℕ → ℝ := fun j ↦ (n : ℝ) / ((n - j : ℕ) : ℝ)
  have ha_pos : ∀ j ≤ n - 1, 0 < a j := fun j hj ↦
    div_pos hn_pos (by exact_mod_cast (by omega : 0 < n - j))
  have ha_le : ∀ j < n - 1, a j ≤ a (j + 1) := fun j hj ↦
    div_le_div_of_nonneg_left hn_pos.le (by exact_mod_cast (by omega : 0 < n - (j + 1)))
      (by exact_mod_cast (by omega : n - (j + 1) ≤ n - j))
  have hsplit_rhs : ∫ u in (1 : ℝ)..(n : ℝ), g u =
      ∑ j ∈ Finset.range (n - 1), ∫ u in a j..a (j + 1), g u := by
    have hpart := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a)
      (n := n - 1) (f := g) fun j hj ↦
        intervalIntegrable_primeCounting_div n (ha_pos j (by omega)) (ha_le j hj)
    have ha0 : a 0 = 1 := by dsimp [a]; simp [hn_pos.ne']
    have han : a (n - 1) = (n : ℝ) := by dsimp [a]; rw [show n - (n - 1) = 1 by omega]; simp
    rw [ha0, han] at hpart; exact hpart.symm
  have heval_rhs : ∀ j ∈ Finset.range (n - 1),
      ∫ u in a j..a (j + 1), g u = (((n - 1 - j).primeCounting : ℝ)) * (a (j + 1) - a j) := by
    intro j hj
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    set m : ℕ := n - 1 - j
    have hm_pos : 0 < m := by omega
    have hm1 : n - j = m + 1 := by omega
    have hm0 : n - (j + 1) = m := by omega
    have hle := ha_le j hjlt
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ u in Set.Ioo (a j) (a (j + 1)), g u =
        ∫ _ in Set.Ioo (a j) (a (j + 1)), (m.primeCounting : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu_pos : 0 < u := (ha_pos j (by omega)).trans hu.1
      have h1 : (m : ℝ) < (n : ℝ) / u := (lt_div_iff₀ hu_pos).mpr (by
        have hlt : u < (n : ℝ) / (m : ℝ) := by simpa [a, hm0] using hu.2
        linarith [(lt_div_iff₀ (by exact_mod_cast hm_pos : (0 : ℝ) < m)).mp hlt])
      have h2 : (n : ℝ) / u < ((m + 1 : ℕ) : ℝ) := (div_lt_iff₀ hu_pos).mpr (by
        have hgt : (n : ℝ) / ((m + 1 : ℕ) : ℝ) < u := by simpa [a, hm1] using hu.1
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mp hgt])
      have hfl : ⌊(n : ℝ) / u⌋₊ = m := (Nat.floor_eq_iff (div_nonneg hn_pos.le hu_pos.le)).mpr
        ⟨h1.le, by simpa [Nat.cast_add, Nat.cast_one] using h2⟩
      dsimp [g]; rw [hfl]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  change (n : ℝ) * ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), f t = ∫ u in (1 : ℝ)..(n : ℝ), g u
  rw [hlhs_1n, hsplit_lhs, Finset.mul_sum, hsplit_rhs, Finset.sum_congr rfl heval_rhs]
  refine Finset.sum_bij (fun m _ ↦ n - 1 - m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm; simp only [Finset.mem_Ico] at hm; dsimp [a]
    rw [show n - 1 - (n - 1 - m) = m by omega, show n - (n - 1 - m) = m + 1 by omega,
      show n - (n - 1 - m + 1) = m by omega]; ring

private lemma mul_mertensSecondSum_sub_sum_primesLE_div_eq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * EulerProduct.mertensSecondSum (n : ℝ) -
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) =
      (∫ u in (1 : ℝ)..(n : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) -
        ∑ k ∈ Finset.Icc 2 n, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have habel := mertensSecondSum_eq_abel (n : ℝ)
  rw [Nat.floor_natCast] at habel
  have hmul : (n : ℝ) * EulerProduct.mertensSecondSum (n : ℝ) =
      (n.primeCounting : ℝ) + ∫ u in (1 : ℝ)..(n : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ) := by
    rw [habel, mul_add, mul_div_cancel₀ _ hn_pos.ne', mul_integral_primeCounting_div_sq_eq hn]
  have hsum : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) =
      (n.primeCounting : ℝ) + ∑ k ∈ Finset.Icc 2 n, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ) := by
    rw [sum_primesLE_div_eq_sum_primeCounting_div]
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.div_one]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [Nat.floor_div_eq_div])
  linarith

private lemma abs_tail_primeCounting_integral_sub_sum_le {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    |(∫ u in (K : ℝ)..(n : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) -
      ∑ k ∈ Finset.Icc (K + 1) n, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ)| ≤
      (n : ℝ) / (K : ℝ) := by
  let h : ℝ → ℝ := fun u ↦ (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)
  have hanti := antitoneOn_primeCounting_div n
  have hpart := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ)) hKn (f := h) fun k hk ↦
      intervalIntegrable_primeCounting_div n (by exact_mod_cast (hK.trans hk.1))
        (by exact_mod_cast Nat.le_succ k)
  have hunit : ∀ k ∈ Finset.Ico K n,
      0 ≤ (∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), h u) - h ((k + 1 : ℕ) : ℝ) ∧
      (∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), h u) - h ((k + 1 : ℕ) : ℝ) ≤
        h (k : ℝ) - h ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (hK.trans (Finset.mem_Ico.mp hk).1)
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hint := intervalIntegrable_primeCounting_div n hk_pos hle
    have hlow : h ((k + 1 : ℕ) : ℝ) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), h u := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
          (fun u hu ↦ hanti (hk_pos.trans_le hu.1) (hk_pos.trans_le hle) hu.2)
    have hhigh : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), h u ≤ h (k : ℝ) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
          (fun u hu ↦ hanti hk_pos (hk_pos.trans_le hu.1) hu.1)
    exact ⟨by linarith, by linarith⟩
  have hdiff : (∫ u in (K : ℝ)..(n : ℝ), h u) - ∑ k ∈ Finset.Icc (K + 1) n, h (k : ℝ) =
      ∑ k ∈ Finset.Ico K n, ((∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), h u) - h ((k + 1 : ℕ) : ℝ)) := by
    rw [← hpart, sum_Icc_succ_eq_sum_Ico K n (fun k ↦ h (k : ℝ)), Finset.sum_sub_distrib]
  rw [abs_of_nonneg (by rw [hdiff]; exact Finset.sum_nonneg fun k hk ↦ (hunit k hk).1)]
  have hupper : (∫ u in (K : ℝ)..(n : ℝ), h u) - ∑ k ∈ Finset.Icc (K + 1) n, h (k : ℝ) ≤
      h (K : ℝ) := by
    rw [hdiff]
    calc _ ≤ ∑ k ∈ Finset.Ico K n, (h (k : ℝ) - h ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ (hunit k hk).2
      _ = h (K : ℝ) - h (n : ℝ) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have h1 := Finset.sum_range_sub' (fun j : ℕ ↦ h ((K + j : ℕ) : ℝ)) (n - K)
          rw [Nat.add_zero, Nat.add_sub_of_le hKn] at h1
          simpa [Nat.add_assoc] using h1
      _ ≤ h (K : ℝ) := by linarith [show 0 ≤ h (n : ℝ) from Nat.cast_nonneg _]
  refine hupper.trans ?_
  dsimp [h]; rw [Nat.floor_div_eq_div]
  have hpi_le : (n / K).primeCounting ≤ n / K := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    calc (Nat.primesLE (n / K)).card ≤ (Finset.Icc 1 (n / K)).card :=
          Finset.card_le_card fun p hp ↦
            Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt.le, Nat.le_of_mem_primesLE hp⟩
      _ = n / K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact (Nat.cast_le.mpr hpi_le).trans Nat.cast_div_le

private lemma sum_inv_Icc_two_le_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 2 K, ((k : ℝ)⁻¹) ≤ Real.log (K : ℝ) := by
  rw [show Real.log (K : ℝ) = ∫ u in (1 : ℝ)..(K : ℝ), u⁻¹ by
    rw [integral_inv_of_pos zero_lt_one (by exact_mod_cast hK), div_one]]
  have hpart := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ)) hK (f := fun u : ℝ ↦ u⁻¹) fun k hk ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
      exact continuousOn_id.inv₀ fun u hu ↦
        ((by exact_mod_cast hk.1 : (0 : ℝ) < k).trans_le hu.1).ne'
  simp only [Nat.cast_one] at hpart
  rw [← hpart, sum_Icc_succ_eq_sum_Ico 1 K (fun k ↦ ((k : ℝ)⁻¹))]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hint : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hle]
    exact continuousOn_id.inv₀ fun u hu ↦ (hk_pos.trans_le hu.1).ne'
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      (fun u hu ↦ inv_anti₀ (hk_pos.trans_le hu.1) hu.2)

private lemma abs_head_primeCounting_sub_logIntegral_le {r n K : ℕ} {C_pnt : ℝ}
    (hC : 0 < C_pnt)
    (hPNT : ∀ t : ℝ, 2 ≤ t →
      |(⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t| ≤
        C_pnt * t / (Real.log t) ^ (r + 2))
    (hK1 : 1 ≤ K) (hnK : 2 ≤ (n : ℝ) / (K : ℝ))
    (hlogK : Real.log (K : ℝ) ≤ (1 / 2) * Real.log (n : ℝ))
    (hlogn : 0 < Real.log (n : ℝ)) :
    |((∫ u in (1 : ℝ)..(K : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) -
        ∑ k ∈ Finset.Icc 2 K, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ)) -
      ((∫ u in (1 : ℝ)..(K : ℝ), TauCeti.Real.logIntegral ((n : ℝ) / u)) -
        ∑ k ∈ Finset.Icc 2 K, TauCeti.Real.logIntegral ((n : ℝ) / (k : ℝ)))| ≤
      (2 * C_pnt * 2 ^ (r + 2)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [(le_div_iff₀ hK_pos).mp hnK]
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  set M : ℝ := (C_pnt * 2 ^ (r + 2)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 2))
  let p : ℝ → ℝ := fun u ↦ (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)
  let q : ℝ → ℝ := fun u ↦ TauCeti.Real.logIntegral ((n : ℝ) / u)
  have hpt : ∀ u ∈ Set.Icc (1 : ℝ) (K : ℝ), |p u - q u| ≤ M * u⁻¹ := by
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    have ht2 : 2 ≤ (n : ℝ) / u := hnK.trans (div_le_div_of_nonneg_left hn_pos.le hu_pos hu.2)
    have hlog_ge : (1 / 2) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / u) := by
      rw [Real.log_div hn_pos.ne' hu_pos.ne']; linarith [Real.log_le_log hu_pos hu.2]
    refine (hPNT ((n : ℝ) / u) ht2).trans ?_
    calc C_pnt * ((n : ℝ) / u) / (Real.log ((n : ℝ) / u)) ^ (r + 2)
        ≤ C_pnt * ((n : ℝ) / u) / ((1 / 2) * Real.log (n : ℝ)) ^ (r + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hlog_ge (r + 2))
      _ = M * u⁻¹ := by dsimp [M]; rw [mul_pow, one_div, inv_pow]; field_simp
  have hint_pi : IntervalIntegrable p volume (1 : ℝ) (K : ℝ) :=
    intervalIntegrable_primeCounting_div n zero_lt_one hK_ge1
  have hint_li : IntervalIntegrable q volume (1 : ℝ) (K : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hK_ge1]
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    have ht1 : 1 < (n : ℝ) / u :=
      one_lt_two.trans_le (hnK.trans (div_le_div_of_nonneg_left hn_pos.le hu_pos hu.2))
    exact ((TauCeti.Real.hasDerivAt_logIntegral ht1).continuousAt.comp
      (continuousAt_const.div continuousAt_id hu_pos.ne')).continuousWithinAt
  have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (1 : ℝ) (K : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hK_ge1]
    exact continuousOn_id.inv₀ fun u hu ↦ (zero_lt_one.trans_le hu.1).ne'
  have hint_diff :
      |(∫ u in (1 : ℝ)..(K : ℝ), p u) - ∫ u in (1 : ℝ)..(K : ℝ), q u| ≤ M * Real.log (K : ℝ) := by
    rw [← intervalIntegral.integral_sub hint_pi hint_li, ← Real.norm_eq_abs]
    calc ‖∫ u in (1 : ℝ)..(K : ℝ), (p u - q u)‖
        ≤ ∫ u in (1 : ℝ)..(K : ℝ), ‖p u - q u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hK_ge1
      _ ≤ ∫ u in (1 : ℝ)..(K : ℝ), M * u⁻¹ :=
          intervalIntegral.integral_mono_on hK_ge1 (hint_pi.sub hint_li).norm
            (hint_inv.const_mul _) fun u hu ↦ by rw [Real.norm_eq_abs]; exact hpt u hu
      _ = M * Real.log (K : ℝ) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hK_pos, div_one]
  have hsum_diff :
      |(∑ k ∈ Finset.Icc 2 K, p (k : ℝ)) - ∑ k ∈ Finset.Icc 2 K, q (k : ℝ)| ≤
        M * Real.log (K : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 2 K, (p (k : ℝ) - q (k : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 2 K, M * ((k : ℝ)⁻¹) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ hpt (k : ℝ)
            ⟨by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 1 ≤ k),
             by exact_mod_cast (Finset.mem_Icc.mp hk).2⟩)
      _ ≤ M * Real.log (K : ℝ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_Icc_two_le_log hK1) (by positivity)
  have hrearr :
      ((∫ u in (1 : ℝ)..(K : ℝ), p u) - ∑ k ∈ Finset.Icc 2 K, p (k : ℝ)) -
        ((∫ u in (1 : ℝ)..(K : ℝ), q u) - ∑ k ∈ Finset.Icc 2 K, q (k : ℝ)) =
      ((∫ u in (1 : ℝ)..(K : ℝ), p u) - ∫ u in (1 : ℝ)..(K : ℝ), q u) -
        ((∑ k ∈ Finset.Icc 2 K, p (k : ℝ)) - ∑ k ∈ Finset.Icc 2 K, q (k : ℝ)) := by ring
  change |((∫ u in (1 : ℝ)..(K : ℝ), p u) - ∑ k ∈ Finset.Icc 2 K, p (k : ℝ)) -
      ((∫ u in (1 : ℝ)..(K : ℝ), q u) - ∑ k ∈ Finset.Icc 2 K, q (k : ℝ))| ≤ _
  rw [hrearr]
  calc _ ≤ 2 * (M * Real.log (K : ℝ)) := (abs_sub _ _).trans (by linarith)
    _ ≤ 2 * (M * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
    _ = (2 * C_pnt * 2 ^ (r + 2)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
          dsimp [M]; have hln : Real.log (n : ℝ) ≠ 0 := hlogn.ne'; field_simp; ring

private lemma euler_maclaurin_logIntegral_div {n K : ℕ} (hK1 : 1 ≤ K)
    (hnK : 2 ≤ (n : ℝ) / (K : ℝ)) :
    (∫ u in (1 : ℝ)..(K : ℝ), TauCeti.Real.logIntegral ((n : ℝ) / u)) -
      ∑ k ∈ Finset.Icc 2 K, TauCeti.Real.logIntegral ((n : ℝ) / (k : ℝ)) =
      (n : ℝ) * ∫ u in (1 : ℝ)..(K : ℝ),
        (Int.fract u / u ^ 2) / (Real.log (n : ℝ) - Real.log u) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [(le_div_iff₀ hK_pos).mp hnK]
  let g : ℝ → ℝ := fun u ↦ TauCeti.Real.logIntegral ((n : ℝ) / u)
  let dg : ℝ → ℝ := fun u ↦ -((n : ℝ) / u ^ 2) / (Real.log (n : ℝ) - Real.log u)
  let f : ℝ → ℝ := fun u ↦ (Int.fract u / u ^ 2) / (Real.log (n : ℝ) - Real.log u)
  have hg_deriv : ∀ u ∈ Set.Icc (1 : ℝ) (K : ℝ), HasDerivAt g (dg u) u := by
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    have ht1 : 1 < (n : ℝ) / u :=
      one_lt_two.trans_le (hnK.trans (div_le_div_of_nonneg_left hn_pos.le hu_pos hu.2))
    have hdiv : HasDerivAt (fun v : ℝ ↦ (n : ℝ) / v) (-(n : ℝ) / u ^ 2) u := by
      convert (hasDerivAt_inv hu_pos.ne').const_mul (n : ℝ) using 1
      · ext v; exact div_eq_mul_inv (n : ℝ) v
      · ring
    exact ((TauCeti.Real.hasDerivAt_logIntegral ht1).comp u hdiv).congr_deriv
      (by dsimp [dg]; rw [Real.log_div hn_pos.ne' hu_pos.ne']; ring)
  have hg_cont : ContinuousOn g (Set.Icc (1 : ℝ) (K : ℝ)) := fun u hu ↦
    (hg_deriv u hu).continuousAt.continuousWithinAt
  have hdenom_pos : ∀ u ∈ Set.Icc (1 : ℝ) (K : ℝ), 0 < Real.log (n : ℝ) - Real.log u := by
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    rw [← Real.log_div hn_pos.ne' hu_pos.ne']
    exact Real.log_pos (one_lt_two.trans_le
      (hnK.trans (div_le_div_of_nonneg_left hn_pos.le hu_pos hu.2)))
  have hdg_cont : ContinuousOn dg (Set.Icc (1 : ℝ) (K : ℝ)) :=
    ((continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ by
        change u ^ 2 ≠ 0; linarith [sq_pos_of_pos (zero_lt_one.trans_le hu.1)]).neg).div
      (continuousOn_const.sub (Real.continuousOn_log.mono fun u hu ↦
        (zero_lt_one.trans_le hu.1).ne'))
      (fun u hu ↦ (hdenom_pos u hu).ne')
  have hunit : ∀ k ∈ Finset.Ico 1 K,
      (∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u) - g ((k + 1 : ℕ) : ℝ) =
        (n : ℝ) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), f u := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hkK : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) (K : ℝ) :=
      fun u hu ↦ ⟨hk1.trans hu.1, hu.2.trans hkK⟩
    let H : ℝ → ℝ := fun u ↦ (u - (k : ℝ)) * g u
    have hH_deriv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt H (g u + (u - (k : ℝ)) * dg u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hle] at hu
      simpa [H, one_mul] using ((hasDerivAt_id u).sub_const (k : ℝ)).fun_mul (hg_deriv u (hsub hu))
    have hint1 : IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hle]; exact hg_cont.mono hsub
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ (u - (k : ℝ)) * dg u)
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hle]
      exact (continuousOn_id.sub continuousOn_const).mul (hdg_cont.mono hsub)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hHk : H (k : ℝ) = 0 := by dsimp [H]; ring
    have hHk1 : H ((k + 1 : ℕ) : ℝ) = g ((k + 1 : ℕ) : ℝ) := by dsimp [H]; push_cast; ring
    have hrearr : (∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u) - g ((k + 1 : ℕ) : ℝ) =
        - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (u - (k : ℝ)) * dg u := by linarith
    rw [hrearr, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp [dg, f]; rw [fract_eq_sub_nat hu]; ring
  have hf_int : IntegrableOn f (Set.Ioc (1 : ℝ) (K : ℝ)) := by
    have hden_min := hdenom_pos (K : ℝ) ⟨by exact_mod_cast hK1, le_rfl⟩
    refine (integrableOn_const (C := 1 / (Real.log (n : ℝ) - Real.log (K : ℝ)))
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_fract.div (measurable_id.pow_const 2)).div
        (measurable_const.sub Real.measurable_log)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huK : u ∈ Set.Icc (1 : ℝ) (K : ℝ) := ⟨hu.1.le, hu.2⟩
    have hdp := hdenom_pos u huK
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg (Int.fract_nonneg u)
      (sq_nonneg u)) hdp.le)]
    have hnum : Int.fract u / u ^ 2 ≤ 1 :=
      (div_le_self (Int.fract_nonneg u) (by nlinarith [huK.1])).trans (Int.fract_lt_one u).le
    exact (div_le_div_of_nonneg_right hnum hdp.le).trans (div_le_div_of_nonneg_left zero_le_one
      hden_min (by linarith [Real.log_le_log (zero_lt_one.trans_le huK.1) huK.2]))
  have hpart1 := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ)) hK1 (f := g) fun k hk ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
      exact hg_cont.mono fun u hu ↦ ⟨(by exact_mod_cast hk.1 : (1 : ℝ) ≤ k).trans hu.1,
        hu.2.trans (by exact_mod_cast hk.2)⟩
  have hpart2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ)) hK1 (f := f) fun k hk ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)]
      exact hf_int.mono_set fun u hu ↦
        ⟨(by exact_mod_cast hk.1 : (1 : ℝ) ≤ k).trans_lt hu.1,
         hu.2.trans (by exact_mod_cast hk.2)⟩
  simp only [Nat.cast_one] at hpart1 hpart2
  rw [← hpart1, sum_Icc_succ_eq_sum_Ico 1 K (fun k ↦ g (k : ℝ)), ← Finset.sum_sub_distrib,
    ← hpart2, Finset.mul_sum]
  exact Finset.sum_congr rfl hunit

private lemma inv_sub_eq_geom_sum_add (r : ℕ) {L x : ℝ} (hL : L ≠ 0) (hLx : L - x ≠ 0) :
    1 / (L - x) = (∑ j ∈ Finset.Icc 1 r, x ^ (j - 1) / L ^ j) + x ^ r / (L ^ r * (L - x)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hLr : L ^ r ≠ 0 := pow_ne_zero r hL
    have hLr1 : L ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hL
    have hstep : x ^ r / (L ^ r * (L - x)) =
        x ^ r / L ^ (r + 1) + x ^ (r + 1) / (L ^ (r + 1) * (L - x)) := by field_simp; ring
    simp only [Nat.add_sub_cancel]; linarith

private lemma integral_fract_div_log_sub_eq {r K : ℕ} {L : ℝ}
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hlogK : Real.log (K : ℝ) ≤ (1 / 2) * L)
    (hint_rem_ioc : IntegrableOn
      (fun u : ℝ ↦ (Int.fract u / u ^ 2) * (Real.log u) ^ r / (L ^ r * (L - Real.log u)))
      (Set.Ioc (1 : ℝ) (K : ℝ))) :
    (∫ u in (1 : ℝ)..(K : ℝ), (Int.fract u / u ^ 2) / (L - Real.log u)) -
      ∑ j ∈ Finset.Icc 1 r, (-saffariCoeff j) / L ^ j =
    -(∑ j ∈ Finset.Icc 1 r,
        (∫ u in Set.Ioi (K : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ (j - 1)) / L ^ j) +
      ∫ u in (1 : ℝ)..(K : ℝ),
        (Int.fract u / u ^ 2) * (Real.log u) ^ r / (L ^ r * (L - Real.log u)) := by
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  let F : ℕ → ℝ → ℝ := fun j u ↦ Int.fract u / u ^ 2 * (Real.log u) ^ (j - 1)
  let R : ℝ → ℝ := fun u ↦ (Int.fract u / u ^ 2) * (Real.log u) ^ r / (L ^ r * (L - Real.log u))
  have hcongr : ∫ u in (1 : ℝ)..(K : ℝ), (Int.fract u / u ^ 2) / (L - Real.log u) =
      ∫ u in (1 : ℝ)..(K : ℝ), ((∑ j ∈ Finset.Icc 1 r, F j u / L ^ j) + R u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hK_ge1] at hu
    have hdp : L - Real.log u ≠ 0 := by
      have := Real.log_le_log (zero_lt_one.trans_le hu.1) hu.2; linarith
    rw [show (Int.fract u / u ^ 2) / (L - Real.log u) =
      (Int.fract u / u ^ 2) * (1 / (L - Real.log u)) by ring,
      inv_sub_eq_geom_sum_add r hL_pos.ne' hdp, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by dsimp [F]; ring) (by dsimp [R]; ring)
  have hint_term : ∀ j : ℕ, IntegrableOn (fun u : ℝ ↦ F j u / L ^ j) (Set.Ioc (1 : ℝ) (K : ℝ)) :=
    fun j ↦ ((integrableOn_fract_div_sq_mul_log_pow (j - 1)).mono_set
      Set.Ioc_subset_Ioi_self).div_const (L ^ j)
  have hsum_both : ∀ s : Finset ℕ,
      IntegrableOn (fun u : ℝ ↦ ∑ j ∈ s, F j u / L ^ j) (Set.Ioc (1 : ℝ) (K : ℝ)) ∧
      ∫ u in Set.Ioc (1 : ℝ) (K : ℝ), ∑ j ∈ s, F j u / L ^ j =
        ∑ j ∈ s, ∫ u in Set.Ioc (1 : ℝ) (K : ℝ), F j u / L ^ j := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have hfun : (fun u ↦ ∑ j ∈ insert a s, F j u / L ^ j) =
          fun u ↦ F a u / L ^ a + ∑ j ∈ s, F j u / L ^ j := funext fun _ ↦ Finset.sum_insert has
      exact ⟨by rw [hfun]; exact (hint_term a).add ih.1,
        by rw [hfun, Finset.sum_insert has, integral_add (hint_term a) ih.1, ih.2]⟩
  have hdecomp : ∫ u in (1 : ℝ)..(K : ℝ), (Int.fract u / u ^ 2) / (L - Real.log u) =
      (∑ j ∈ Finset.Icc 1 r, (∫ u in (1 : ℝ)..(K : ℝ), F j u) / L ^ j) +
      ∫ u in (1 : ℝ)..(K : ℝ), R u := by
    rw [hcongr, intervalIntegral.integral_of_le hK_ge1, intervalIntegral.integral_of_le hK_ge1,
      integral_add (hsum_both (Finset.Icc 1 r)).1 hint_rem_ioc, (hsum_both (Finset.Icc 1 r)).2]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_of_le hK_ge1, MeasureTheory.integral_div])
  have hsum_diff : (∑ j ∈ Finset.Icc 1 r, (∫ u in (1 : ℝ)..(K : ℝ), F j u) / L ^ j) -
      ∑ j ∈ Finset.Icc 1 r, (-saffariCoeff j) / L ^ j =
      -(∑ j ∈ Finset.Icc 1 r, (∫ u in Set.Ioi (K : ℝ), F j u) / L ^ j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_div, ← neg_div, saffariCoeff_def, neg_neg, intervalIntegral.integral_of_le hK_ge1]
    have hu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_fract_div_sq_mul_log_pow (j - 1)).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_fract_div_sq_mul_log_pow (j - 1)).mono_set (Set.Ioi_subset_Ioi hK_ge1))
    rw [Set.Ioc_union_Ioi_eq_Ioi hK_ge1] at hu
    congr 1; dsimp [F]; linarith
  change _ - _ = -(∑ j ∈ Finset.Icc 1 r, (∫ u in Set.Ioi (K : ℝ), F j u) / L ^ j) +
    ∫ u in (1 : ℝ)..(K : ℝ), R u
  rw [hdecomp]; linarith

private lemma abs_integral_fract_div_log_sub_saffari_le {r K : ℕ} {L : ℝ}
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hlogK : Real.log (K : ℝ) ≤ (1 / 2) * L) :
    |(∫ u in (1 : ℝ)..(K : ℝ), (Int.fract u / u ^ 2) / (L - Real.log u)) -
      ∑ j ∈ Finset.Icc 1 r, (-saffariCoeff j) / L ^ j| ≤
      (∑ j ∈ Finset.Icc 1 r, 2 * (2 * (j : ℝ)) ^ (j - 1)) * (K : ℝ) ^ (-(1 : ℝ) / 2) +
        (2 * ∫ u in Set.Ioi (1 : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r) / L ^ (r + 1) := by
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  let R : ℝ → ℝ := fun u ↦ (Int.fract u / u ^ 2) * (Real.log u) ^ r / (L ^ r * (L - Real.log u))
  have hden_ge : ∀ u ∈ Set.Icc (1 : ℝ) (K : ℝ), L / 2 ≤ L - Real.log u := fun u hu ↦ by
    linarith [Real.log_le_log (zero_lt_one.trans_le hu.1) hu.2]
  have hrem_pt : ∀ u ∈ Set.Icc (1 : ℝ) (K : ℝ),
      0 ≤ R u ∧ R u ≤ (2 / L ^ (r + 1)) * (Int.fract u / u ^ 2 * (Real.log u) ^ r) := by
    intro u hu
    have hdp : 0 < L - Real.log u := by linarith [hden_ge u hu]
    have hnn : 0 ≤ Int.fract u / u ^ 2 * (Real.log u) ^ r :=
      mul_nonneg (div_nonneg (Int.fract_nonneg u) (sq_nonneg u))
        (pow_nonneg (Real.log_nonneg hu.1) r)
    refine ⟨div_nonneg hnn (by positivity), ?_⟩
    calc R u ≤ (Int.fract u / u ^ 2) * (Real.log u) ^ r / (L ^ r * (L / 2)) :=
          div_le_div_of_nonneg_left hnn (by positivity)
            (mul_le_mul_of_nonneg_left (hden_ge u hu) (by positivity))
      _ = (2 / L ^ (r + 1)) * (Int.fract u / u ^ 2 * (Real.log u) ^ r) := by
          have hL0 : L ≠ 0 := hL_pos.ne'; field_simp; ring
  have hint_rem_ioc : IntegrableOn R (Set.Ioc (1 : ℝ) (K : ℝ)) := by
    refine (((integrableOn_fract_div_sq_mul_log_pow r).mono_set Set.Ioc_subset_Ioi_self).const_mul
      (2 / L ^ (r + 1))).mono'
      (((measurable_fract.div (measurable_id.pow_const 2)).mul
        (Real.measurable_log.pow_const r)).div
        (measurable_const.mul (measurable_const.sub Real.measurable_log))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have ⟨h0, h1⟩ := hrem_pt u (Set.Ioc_subset_Icc_self hu)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  rw [integral_fract_div_log_sub_eq hK1 hL1 hlogK hint_rem_ioc]
  have htail_bound :
      |-(∑ j ∈ Finset.Icc 1 r,
          (∫ u in Set.Ioi (K : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ (j - 1)) / L ^ j)| ≤
      (∑ j ∈ Finset.Icc 1 r, 2 * (2 * (j : ℝ)) ^ (j - 1)) * (K : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hnn : 0 ≤ ∫ u in Set.Ioi (K : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ (j - 1) :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (div_nonneg (Int.fract_nonneg u) (sq_nonneg u))
          (pow_nonneg (Real.log_nonneg (hK_ge1.trans hu.le)) _)
    rw [abs_of_nonneg (div_nonneg hnn (by positivity))]
    have hint_le : ∫ u in Set.Ioi (K : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ (j - 1) ≤
        ∫ u in Set.Ioi (K : ℝ), (Real.log u) ^ (j - 1) / u ^ 2 :=
      setIntegral_mono_on
        ((integrableOn_fract_div_sq_mul_log_pow (j - 1)).mono_set (Set.Ioi_subset_Ioi hK_ge1))
        (integrableOn_log_pow_div_sq_Ioi (j - 1) hK_ge1) measurableSet_Ioi fun u hu ↦ by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
        simpa using mul_le_mul_of_nonneg_right (Int.fract_lt_one u).le
          (pow_nonneg (Real.log_nonneg (hK_ge1.trans hu.le)) _)
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
    exact ((div_le_self hnn (one_le_pow₀ hL1)).trans hint_le).trans
      (by simpa [hcast] using integral_log_pow_div_sq_Ioi_le (j - 1) hK_ge1)
  have hrem_bound :
      |∫ u in (1 : ℝ)..(K : ℝ), R u| ≤
      (2 * ∫ u in Set.Ioi (1 : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r) / L ^ (r + 1) := by
    rw [intervalIntegral.integral_of_le hK_ge1,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        (hrem_pt u (Set.Ioc_subset_Icc_self hu)).1)]
    have hle1 : ∫ u in Set.Ioc (1 : ℝ) (K : ℝ), R u ≤
        (2 / L ^ (r + 1)) *
          ∫ u in Set.Ioc (1 : ℝ) (K : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_rem_ioc
        (((integrableOn_fract_div_sq_mul_log_pow r).mono_set Set.Ioc_subset_Ioi_self).const_mul _)
        measurableSet_Ioc fun u hu ↦ (hrem_pt u (Set.Ioc_subset_Icc_self hu)).2
    have hle2 : ∫ u in Set.Ioc (1 : ℝ) (K : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r ≤
        ∫ u in Set.Ioi (1 : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r :=
      setIntegral_mono_set (integrableOn_fract_div_sq_mul_log_pow r)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
          mul_nonneg (div_nonneg (Int.fract_nonneg u) (sq_nonneg u))
            (pow_nonneg (Real.log_nonneg hu.le) r))
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    calc _ ≤ (2 / L ^ (r + 1)) *
            ∫ u in Set.Ioi (1 : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r :=
          hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
      _ = _ := by ring
  exact (abs_add_le _ _).trans (add_le_add htail_bound hrem_bound)

/-! ### Part 4: Saffari's asymptotic expansions -/

private lemma eventually_cutoff_bounds (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧
      2 ≤ (Real.log (n : ℝ)) ^ (2 * r + 2) ∧
      ((2 * r + 2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (1 / 2) * Real.log (n : ℝ) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ (Real.log (n : ℝ)) ^ (2 * r + 2) :=
    ((tendsto_pow_atTop (by omega : 2 * r + 2 ≠ 0)).comp hlog_top).eventually_ge_atTop 2
  have h3 : ∀ᶠ n : ℕ in atTop,
      ((2 * r + 2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (1 / 2) * Real.log (n : ℝ) := by
    have hbound := (isLittleO_log_rpow_atTop zero_lt_one).bound
      (c := (1 : ℝ) / (2 * ((2 * r + 2 : ℕ) : ℝ))) (by positivity)
    filter_upwards [hlog_top.eventually hbound, hlog_top.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hbn hn1
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), abs_of_nonneg (zero_le_one.trans hn1)] at hbn
    have hmul := mul_le_mul_of_nonneg_left hbn (by positivity : (0 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ))
    have hsimp : ((2 * r + 2 : ℕ) : ℝ) * (1 / (2 * ((2 * r + 2 : ℕ) : ℝ)) * Real.log (n : ℝ)) =
        (1 / 2) * Real.log (n : ℝ) := by
      have hpos : ((2 * r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
  exact ⟨hn1, hn2, hn3⟩

/-- Saffari's asymptotic expansion for `∑_{p ≤ n} ⌊n / p⌋`: for every `r : ℕ`,
`∑_{p ≤ n} ⌊n / p⌋ = n log(log n) + B n + ∑_{j=1}^r c_j (n / (log n) ^ j) +
O(n / (log n) ^ (r + 1))`. -/
theorem sum_primesLE_div_asymptotic_expansion (r : ℕ) :
    (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ)) -
        ((n : ℝ) * Real.log (Real.log (n : ℝ)) +
          EulerProduct.meisselMertensConstant * (n : ℝ) +
          ∑ j ∈ Finset.Icc 1 r,
            saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
    (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  obtain ⟨C_M, _, hM⟩ :=
    exists_abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le (r + 1)
  obtain ⟨C_pnt, hCpnt_pos, hPNT_raw⟩ :=
    Chebyshev.exists_abs_primeCounting_sub_integral_inv_log_le (r + 2)
  have hPNT : ∀ t : ℝ, 2 ≤ t →
      |(⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t| ≤
        C_pnt * t / (Real.log t) ^ (r + 2) := fun t ht ↦ by
    simpa [TauCeti.Real.logIntegral_def] using hPNT_raw t ht
  set S_coeff : ℝ := ∑ j ∈ Finset.Icc 1 r, 2 * (2 * (j : ℝ)) ^ (j - 1)
  set I_rem : ℝ := ∫ u in Set.Ioi (1 : ℝ), Int.fract u / u ^ 2 * (Real.log u) ^ r
  refine Asymptotics.IsBigO.of_bound
    (C_M + 2 + 2 * C_pnt * 2 ^ (r + 2) + S_coeff * Real.sqrt 2 + 2 * I_rem) ?_
  filter_upwards [eventually_cutoff_bounds r] with n ⟨hn4, hLpow, hloglog⟩
  set L : ℝ := Real.log (n : ℝ)
  set K : ℕ := ⌊L ^ (2 * r + 2)⌋₊
  have hn2 : 2 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL1 : 1 < L := one_lt_log_of_three_le hn3
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hK1 : 1 ≤ K := by have : 2 ≤ K := Nat.le_floor hLpow; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge_half : (1 / 2) * L ^ (2 * r + 2) ≤ (K : ℝ) := by
    linarith [Nat.lt_floor_add_one (L ^ (2 * r + 2))]
  have hlogK_le : Real.log (K : ℝ) ≤ (1 / 2) * L :=
    (Real.log_le_log hK_pos (Nat.floor_le (by positivity))).trans
      (by rw [Real.log_pow]; exact hloglog)
  have hnK : 2 ≤ (n : ℝ) / (K : ℝ) := by
    have hlog4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hn4)
    have h4eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    refine (Real.log_le_log_iff (by norm_num) (div_pos hn_pos hK_pos)).mp ?_
    rw [Real.log_div hn_pos.ne' hK_pos.ne']; linarith
  have hKn : K ≤ n := by
    exact_mod_cast (by linarith [(le_div_iff₀ hK_pos).mp hnK] : (K : ℝ) ≤ (n : ℝ))
  set F₁ : ℝ := (n : ℝ) * EulerProduct.mertensSecondSum (n : ℝ) -
    ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ)
  set H_pi := (∫ u in (1 : ℝ)..(K : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) -
    ∑ k ∈ Finset.Icc 2 K, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ)
  set H_li := (∫ u in (1 : ℝ)..(K : ℝ), TauCeti.Real.logIntegral ((n : ℝ) / u)) -
    ∑ k ∈ Finset.Icc 2 K, TauCeti.Real.logIntegral ((n : ℝ) / (k : ℝ))
  set T_pi := (∫ u in (K : ℝ)..(n : ℝ), (⌊(n : ℝ) / u⌋₊.primeCounting : ℝ)) -
    ∑ k ∈ Finset.Icc (K + 1) n, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ)
  set M_s := ∑ j ∈ Finset.Icc 1 r, (-saffariCoeff j) * ((n : ℝ) / L ^ j)
  have hdecomp_main :
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ)) -
        ((n : ℝ) * Real.log L + EulerProduct.meisselMertensConstant * (n : ℝ) +
          ∑ j ∈ Finset.Icc 1 r, saffariCoeff j * ((n : ℝ) / L ^ j)) =
      (n : ℝ) * (EulerProduct.mertensSecondSum (n : ℝ) - Real.log L -
        EulerProduct.meisselMertensConstant) - (F₁ - M_s) := by
    have hneg : M_s = -(∑ j ∈ Finset.Icc 1 r, saffariCoeff j * ((n : ℝ) / L ^ j)) := by
      dsimp only [M_s]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg]; dsimp only [F₁]; ring
  have herr_M : |(n : ℝ) * (EulerProduct.mertensSecondSum (n : ℝ) - Real.log L -
      EulerProduct.meisselMertensConstant)| ≤ C_M * ((n : ℝ) / L ^ (r + 1)) := by
    rw [abs_mul, abs_of_pos hn_pos, show C_M * ((n : ℝ) / L ^ (r + 1)) =
      (n : ℝ) * (C_M / L ^ (r + 1)) by ring]
    exact mul_le_mul_of_nonneg_left (hM (n : ℝ) hn3) hn_pos.le
  have hF₁_split : F₁ = H_pi + T_pi := by
    have hint_add := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_primeCounting_div n zero_lt_one (by exact_mod_cast hK1))
      (intervalIntegrable_primeCounting_div n hK_pos (Nat.cast_le.mpr hKn))
    have hsum_add : ∑ k ∈ Finset.Icc 2 n, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ) =
        (∑ k ∈ Finset.Icc 2 K, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ)) +
        ∑ k ∈ Finset.Icc (K + 1) n, (⌊(n : ℝ) / (k : ℝ)⌋₊.primeCounting : ℝ) := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    dsimp only [F₁, H_pi, T_pi]
    rw [mul_mertensSecondSum_sub_sum_primesLE_div_eq hn2, ← hint_add, hsum_add]; ring
  have herr_tail : |T_pi| ≤ 2 * ((n : ℝ) / L ^ (r + 1)) := by
    calc |T_pi| ≤ (n : ℝ) / (K : ℝ) := abs_tail_primeCounting_integral_sub_sum_le hK1 hKn
      _ ≤ (n : ℝ) / ((1 / 2) * L ^ (2 * r + 2)) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hK_ge_half
      _ = 2 * ((n : ℝ) / L ^ (2 * r + 2)) := by ring
      _ ≤ 2 * ((n : ℝ) / L ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le (by positivity)
            (pow_le_pow_right₀ hL1.le (by omega))) (by norm_num)
  have herr_head : |H_pi - H_li| ≤ (2 * C_pnt * 2 ^ (r + 2)) * ((n : ℝ) / L ^ (r + 1)) :=
    abs_head_primeCounting_sub_logIntegral_le hCpnt_pos hPNT hK1 hnK hlogK_le hL_pos
  have hKrpow : (K : ℝ) ^ (-(1 : ℝ) / 2) ≤ Real.sqrt 2 / L ^ (r + 1) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hK_ge_half (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),
      show (L : ℝ) ^ (2 * r + 2) = L ^ ((2 * r + 2 : ℕ) : ℝ) by norm_cast,
      ← Real.rpow_mul hL_pos.le, show ((2 * r + 2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) =
        -(((r + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hL_pos.le, Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have herr_em : |H_li - M_s| ≤ (S_coeff * Real.sqrt 2 + 2 * I_rem) * ((n : ℝ) / L ^ (r + 1)) := by
    dsimp only [H_li, M_s]
    rw [euler_maclaurin_logIntegral_div hK1 hnK,
      show ∑ j ∈ Finset.Icc 1 r, (-saffariCoeff j) * ((n : ℝ) / L ^ j) =
        (n : ℝ) * ∑ j ∈ Finset.Icc 1 r, (-saffariCoeff j) / L ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← mul_sub, abs_mul, abs_of_pos hn_pos]
    have hS_nn : 0 ≤ S_coeff := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc _ ≤ (n : ℝ) * (S_coeff * (K : ℝ) ^ (-(1 : ℝ) / 2) + (2 * I_rem) / L ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left
            (abs_integral_fract_div_log_sub_saffari_le (r := r) hK1 hL1.le hlogK_le) hn_pos.le
      _ ≤ (n : ℝ) * (S_coeff * (Real.sqrt 2 / L ^ (r + 1)) + (2 * I_rem) / L ^ (r + 1)) := by gcongr
      _ = (S_coeff * Real.sqrt 2 + 2 * I_rem) * ((n : ℝ) / L ^ (r + 1)) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn_pos.le (by positivity)),
    hdecomp_main]
  have hF₁_err : |F₁ - M_s| ≤
      (2 + 2 * C_pnt * 2 ^ (r + 2) + S_coeff * Real.sqrt 2 + 2 * I_rem) *
        ((n : ℝ) / L ^ (r + 1)) := by
    rw [show F₁ - M_s = (H_pi - H_li) + (H_li - M_s) + T_pi by rw [hF₁_split]; ring]
    linarith [abs_add_le ((H_pi - H_li) + (H_li - M_s)) T_pi,
      abs_add_le (H_pi - H_li) (H_li - M_s), herr_head, herr_em, herr_tail]
  linarith [(abs_sub _ _).trans (add_le_add herr_M hF₁_err)]

/-- Saffari's asymptotic expansion for the summatory function `∑_{k=1}^n ω(k)`: for every `r : ℕ`,
`∑_{k=1}^n ω(k) = n log(log n) + B n + ∑_{j=1}^r c_j (n / (log n) ^ j) +
O(n / (log n) ^ (r + 1))`. -/
theorem sum_cardDistinctFactors_asymptotic_expansion (r : ℕ) :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) -
        ((n : ℝ) * Real.log (Real.log (n : ℝ)) +
          EulerProduct.meisselMertensConstant * (n : ℝ) +
          ∑ j ∈ Finset.Icc 1 r,
            saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
    (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  simpa only [sum_cardDistinctFactors_eq_sum_primesLE_div] using
    sum_primesLE_div_asymptotic_expansion r

/-- Saffari's asymptotic expansion for the average order `(1 / n) ∑_{k=1}^n ω(k)`: for every
`r : ℕ`,
`(1 / n) ∑_{k=1}^n ω(k) = log(log n) + B + ∑_{j=1}^r c_j / (log n) ^ j +
O(1 / (log n) ^ (r + 1))`. -/
theorem avg_cardDistinctFactors_asymptotic_expansion (r : ℕ) :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) / (n : ℝ) -
        (Real.log (Real.log (n : ℝ)) + EulerProduct.meisselMertensConstant +
          ∑ j ∈ Finset.Icc 1 r, saffariCoeff j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
    (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
  rw [Asymptotics.isBigO_iff]
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (sum_cardDistinctFactors_asymptotic_expansion r)
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum : (∑ j ∈ Finset.Icc 1 r,
      saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j)) / (n : ℝ) =
      ∑ j ∈ Finset.Icc 1 r, saffariCoeff j / (Real.log (n : ℝ)) ^ j := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
  rw [show (∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) / (n : ℝ) -
        (Real.log (Real.log (n : ℝ)) + EulerProduct.meisselMertensConstant +
          ∑ j ∈ Finset.Icc 1 r, saffariCoeff j / (Real.log (n : ℝ)) ^ j) =
      ((∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) -
        ((n : ℝ) * Real.log (Real.log (n : ℝ)) +
          EulerProduct.meisselMertensConstant * (n : ℝ) +
          ∑ j ∈ Finset.Icc 1 r,
            saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) / (n : ℝ) by
      rw [sub_div, add_div, add_div, hsum]; field_simp,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos,
    show |1 / (Real.log (n : ℝ)) ^ (r + 1)| =
      |(n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)| / (n : ℝ) by
      rw [abs_div, abs_div, abs_of_pos hn_pos, abs_one]; field_simp,
    ← mul_div_assoc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hn
  exact div_le_div_of_nonneg_right hn hn_pos.le

end ArithmeticFunction
