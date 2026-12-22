module

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Exponential Generating Series and Singularity Asymptotics of Ordered Bell Numbers

This module develops the formal and analytic exponential generating functions of Fubini
polynomials, ordered Bell (Fubini) numbers, and the total block-count (first moment) statistic of
ordered set partitions, together with general meromorphic pole singularity transfer and the
resulting asymptotic equivalences:

1. **Formal exponential generating series** (`PowerSeries.fubiniEgf`,
   `PowerSeries.orderedBellEgf`, `PowerSeries.orderedBellMomentEgf`): over any commutative
   `ℚ`-algebra `R` and weight `q : R`, the `q`-weighted Fubini series satisfies
   `fubiniEgf q * (1 - C q * (exp R - 1)) = 1`; specializing at `q = 1` gives
   `orderedBellEgf R * (2 - exp R) = 1`, the differential equation
   `d⁄dX (orderedBellEgf R) = exp R * orderedBellEgf R ^ 2`, and the first-moment identity
   `orderedBellMomentEgf R = (exp R - 1) * orderedBellEgf R ^ 2`.
2. **Convergent complex and real exponential generating series**
   (`Complex.hasSum_fubiniEgf`, `Complex.hasSum_orderedBell_div_factorial`,
   `Complex.hasSum_orderedBellMoment_div_factorial`, `Real.hasSum_fubiniEgf`,
   `Real.hasSum_orderedBell_div_factorial`, `Real.hasSum_orderedBellMoment_div_factorial`):
   absolute double-summation via Fubini's theorem yields convergence whenever
   `(exp ‖z‖ - 1) * ‖q‖ < 1`, and in particular on the open disc `‖z‖ < log 2` at `q = 1`.
3. **Meromorphic pole transfer and ordered Bell asymptotics**
   (`Complex.exp_eq_two_iff_of_norm_lt_two_pi`,
   `Complex.isEquivalent_coeff_taylorSeries_of_pole`, `Nat.isEquivalent_orderedBell`,
   `Nat.isEquivalent_sum_mul_factorial_mul_stirlingSecond`,
   `Nat.isEquivalent_sum_mul_factorial_mul_stirlingSecond_div_orderedBell`): divided-difference
   (`dslope`) extraction of principal parts on `Metric.ball 0 (2 * π)` establishes
   `orderedBell n ~ n! / (2 * (log 2) ^ (n + 1))`, the first-moment asymptotic
   `∑_{k=0}^n k * k! * S(n, k) ~ n! * n / (4 * (log 2) ^ (n + 2))`, the mean block-count
   asymptotic `(∑_{k=0}^n k * k! * S(n, k)) / orderedBell n ~ n / (2 * log 2)`, and critical-point
   divergence at `t = log 2` (`Real.not_summable_orderedBell_div_factorial_log_two`).

## Main declarations

- `PowerSeries.fubiniEgf`, `PowerSeries.fubiniEgf_mul_one_sub`,
  `PowerSeries.fubiniEgf_eq_invOfUnit`, `PowerSeries.fubiniEgf_eq_inv`.
- `PowerSeries.orderedBellEgf`, `PowerSeries.orderedBellEgf_eq_fubiniEgf_one`,
  `PowerSeries.orderedBellEgf_mul_two_sub_exp`, `PowerSeries.orderedBellEgf_eq_invOfUnit`,
  `PowerSeries.orderedBellEgf_eq_inv`, `PowerSeries.coeff_two_sub_exp_inv`,
  `PowerSeries.derivative_orderedBellEgf`.
- `PowerSeries.orderedBellMomentEgf`, `PowerSeries.orderedBellMomentEgf_mul_two_sub_exp`,
  `PowerSeries.orderedBellMomentEgf_mul_two_sub_exp_sq`, `PowerSeries.orderedBellMomentEgf_eq`.
- `Complex.hasSum_fubiniEgf`, `Complex.hasSum_orderedBell_div_factorial`,
  `Complex.hasSum_orderedBellMoment_div_factorial`, `Real.hasSum_fubiniEgf`,
  `Real.hasSum_orderedBell_div_factorial`, `Real.hasSum_orderedBellMoment_div_factorial`.
- `Complex.exp_eq_two_iff_of_norm_lt_two_pi`,
  `Complex.isEquivalent_coeff_taylorSeries_of_pole`.
- `Nat.isEquivalent_orderedBell_div_factorial`, `Nat.isEquivalent_orderedBell`,
  `Nat.tendsto_orderedBell_div`, `Nat.isEquivalent_sum_mul_factorial_mul_stirlingSecond`,
  `Nat.isEquivalent_sum_mul_factorial_mul_stirlingSecond_div_orderedBell`,
  `Nat.tendsto_sum_mul_factorial_mul_stirlingSecond_div_orderedBell_mul`,
  `Real.not_summable_orderedBell_div_factorial_log_two`.

## References

* Camilo Barreto, Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Lucy Martinez, et al.,
  *Lucky Cars in Fubini Rankings and Unit Fubini Rankings*, arXiv:2510.27574 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Asymptotics
open scoped Nat Topology Asymptotics PowerSeries

/-! ### 1. Formal exponential generating series for Fubini and ordered Bell numbers -/

namespace PowerSeries

section FormalSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k} q^k\right)
\frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the $q$-weighted Fubini polynomials over a
commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def fubiniEgf (q : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R ((k.factorial : ℚ) * (n.stirlingSecond k : ℚ) / (n.factorial : ℚ)) * q ^ k

/-- Definitional unfolding of `PowerSeries.fubiniEgf`. -/
theorem fubiniEgf_def (q : R) :
    fubiniEgf q = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((k.factorial : ℚ) * (n.stirlingSecond k : ℚ) / (n.factorial : ℚ)) *
          q ^ k :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.fubiniEgf q`. -/
@[simp, grind =]
theorem coeff_fubiniEgf (q : R) (n : ℕ) :
    coeff n (fubiniEgf q) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((k.factorial : ℚ) * (n.stirlingSecond k : ℚ) / (n.factorial : ℚ)) *
          q ^ k :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.fubiniEgf q`. -/
@[simp]
theorem constantCoeff_fubiniEgf (q : R) : constantCoeff (fubiniEgf q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fubiniEgf]
  simp

/-- Base specialization `PowerSeries.fubiniEgf 0 = 1`. -/
@[simp]
theorem fubiniEgf_zero : fubiniEgf (0 : R) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_fubiniEgf, coeff_one, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero n h).elim]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `fubiniEgf`. -/
@[simp]
theorem map_fubiniEgf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : R) :
    map f (fubiniEgf q) = fubiniEgf (f q) := by
  ext n
  simp [RingHom.map_rat_algebraMap]

private lemma coeff_C_mul_exp_sub_one_pow (q : R) (k n : ℕ) :
    coeff n ((C q * (exp R - 1)) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) * (n.stirlingSecond k : ℚ) / (n.factorial : ℚ)) *
        q ^ k := by
  rw [mul_pow, ← map_pow, coeff_C_mul, exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    coeff_smul, coeff_stirlingSecondPow, smul_eq_mul]
  have hk : (k.factorial : R) = algebraMap ℚ R (k.factorial : ℚ) := by simp
  rw [hk, ← map_mul, mul_div_assoc', mul_comm (q ^ k)]

private lemma coeff_C_mul_exp_sub_one_pow_eq_zero_of_lt (q : R) {k n : ℕ} (hnk : n < k) :
    coeff n ((C q * (exp R - 1)) ^ k) = 0 := by
  rw [coeff_C_mul_exp_sub_one_pow, Nat.stirlingSecond_eq_zero_of_lt hnk]
  simp

private lemma coeff_mk_sum_mul_one_sub_C_mul_exp_sub_one (q : R) (w : ℕ → R) (n : ℕ) :
    coeff n ((PowerSeries.mk fun m ↦
        ∑ k ∈ Finset.range (m + 1), w k * coeff m ((C q * (exp R - 1)) ^ k)) *
          (1 - C q * (exp R - 1))) =
      w 0 * coeff n 1 +
        ∑ k ∈ Finset.range n, (w (k + 1) - w k) * coeff n ((C q * (exp R - 1)) ^ (k + 1)) := by
  set Y : R⟦X⟧ := C q * (exp R - 1)
  set F : R⟦X⟧ := PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), w k * coeff m (Y ^ k)
  have hFY : coeff n (F * Y) = ∑ k ∈ Finset.range n, w k * coeff n (Y ^ (k + 1)) := by
    rw [coeff_mul]
    have hcongr : ∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 Y =
        ∑ p ∈ antidiagonal n,
          (∑ k ∈ Finset.range (n + 1), w k * coeff p.1 (Y ^ k)) * coeff p.2 Y := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 ≤ n := Nat.le.intro (Finset.mem_antidiagonal.mp hp)
      rw [coeff_mk]
      congr 1
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp1)) fun k _ hkp ↦ ?_
      have hlt : p.1 < k := by
        simp only [Finset.mem_range, not_lt] at hkp
        omega
      rw [coeff_C_mul_exp_sub_one_pow_eq_zero_of_lt q hlt, mul_zero]
    rw [hcongr]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.range (n + 1),
          ∑ p ∈ antidiagonal n, w k * coeff p.1 (Y ^ k) * coeff p.2 Y =
        ∑ k ∈ Finset.range (n + 1), w k * coeff n (Y ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← coeff_mul, ← pow_succ]
    rw [hinner, Finset.sum_range_succ,
      coeff_C_mul_exp_sub_one_pow_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, add_zero]
  have hF : coeff n F =
      w 0 * coeff n 1 + ∑ k ∈ Finset.range n, w (k + 1) * coeff n (Y ^ (k + 1)) := by
    rw [coeff_mk, Finset.sum_range_succ', pow_zero, add_comm]
  rw [mul_sub, mul_one, map_sub, hF, hFY, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (sub_mul (w (k + 1)) (w k) _).symm

/-- **Formal generating series identity for Fubini polynomials**:
$\mathrm{fubiniEgf}(q) \cdot (1 - q (e^X - 1)) = 1$ in $R\llbracket X \rrbracket$. -/
theorem fubiniEgf_mul_one_sub (q : R) :
    fubiniEgf q * (1 - C q * (exp R - 1)) = 1 := by
  ext n
  have h := coeff_mk_sum_mul_one_sub_C_mul_exp_sub_one q (fun _ ↦ (1 : R)) n
  have hF : (PowerSeries.mk fun m ↦
      ∑ k ∈ Finset.range (m + 1), (1 : R) * coeff m ((C q * (exp R - 1)) ^ k)) = fubiniEgf q := by
    ext m
    simp [coeff_C_mul_exp_sub_one_pow]
  rw [hF] at h
  simpa using h

/-- Left-multiplied form $(1 - q (e^X - 1)) \cdot \mathrm{fubiniEgf}(q) = 1$. -/
theorem one_sub_mul_fubiniEgf (q : R) :
    (1 - C q * (exp R - 1)) * fubiniEgf q = 1 := by
  rw [mul_comm, fubiniEgf_mul_one_sub]

/-- Unit-inverse representation of `PowerSeries.fubiniEgf q` via `PowerSeries.invOfUnit`. -/
theorem fubiniEgf_eq_invOfUnit (q : R) :
    fubiniEgf q = invOfUnit (1 - C q * (exp R - 1)) 1 := by
  have hc : constantCoeff (1 - C q * (exp R - 1)) = ((1 : Rˣ) : R) := by simp
  calc
    fubiniEgf q = fubiniEgf q * ((1 - C q * (exp R - 1)) * invOfUnit _ 1) := by
      rw [mul_invOfUnit _ 1 hc, mul_one]
    _ = (fubiniEgf q * (1 - C q * (exp R - 1))) * invOfUnit _ 1 := by rw [mul_assoc]
    _ = invOfUnit (1 - C q * (exp R - 1)) 1 := by rw [fubiniEgf_mul_one_sub, one_mul]

variable (R) in
/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \mathrm{orderedBell}(n) \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the ordered Bell (Fubini) numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def orderedBellEgf : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ))

/-- Definitional unfolding of `PowerSeries.orderedBellEgf`. -/
theorem orderedBellEgf_def :
    orderedBellEgf R =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.orderedBellEgf R`. -/
@[simp, grind =]
theorem coeff_orderedBellEgf (n : ℕ) :
    coeff n (orderedBellEgf R) =
      algebraMap ℚ R ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.orderedBellEgf R`. -/
@[simp]
theorem constantCoeff_orderedBellEgf : constantCoeff (orderedBellEgf R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_orderedBellEgf]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `orderedBellEgf`. -/
@[simp]
theorem map_orderedBellEgf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (orderedBellEgf R) = orderedBellEgf S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Specialization `orderedBellEgf R = fubiniEgf (1 : R)`. -/
theorem orderedBellEgf_eq_fubiniEgf_one : orderedBellEgf R = fubiniEgf (1 : R) := by
  ext n
  rw [coeff_orderedBellEgf, coeff_fubiniEgf, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  simp [Finset.sum_div]

/-- **Formal exponential generating series identity for ordered Bell numbers**:
$\mathrm{orderedBellEgf}(R) \cdot (2 - e^X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem orderedBellEgf_mul_two_sub_exp :
    orderedBellEgf R * (2 - exp R) = 1 := by
  have h2 : (1 - C (1 : R) * (exp R - 1)) = 2 - exp R := by
    rw [map_one, one_mul]
    ring
  rw [orderedBellEgf_eq_fubiniEgf_one, ← h2, fubiniEgf_mul_one_sub]

/-- Left-multiplied form $(2 - e^X) \cdot \mathrm{orderedBellEgf}(R) = 1$. -/
theorem two_sub_exp_mul_orderedBellEgf :
    (2 - exp R) * orderedBellEgf R = 1 := by
  rw [mul_comm, orderedBellEgf_mul_two_sub_exp]

/-- Unit-inverse representation `orderedBellEgf R = invOfUnit (2 - exp R) 1`. -/
theorem orderedBellEgf_eq_invOfUnit :
    orderedBellEgf R = invOfUnit (2 - exp R) 1 := by
  have hc : constantCoeff (2 - exp R) = ((1 : Rˣ) : R) := by
    rw [map_sub, map_ofNat, constantCoeff_exp, Units.val_one]
    norm_num
  calc
    orderedBellEgf R = orderedBellEgf R * ((2 - exp R) * invOfUnit (2 - exp R) 1) := by
      rw [mul_invOfUnit _ 1 hc, mul_one]
    _ = (orderedBellEgf R * (2 - exp R)) * invOfUnit (2 - exp R) 1 := by rw [mul_assoc]
    _ = invOfUnit (2 - exp R) 1 := by rw [orderedBellEgf_mul_two_sub_exp, one_mul]

/-- Formal differential equation
$\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{orderedBellEgf}(R) = e^X \, \mathrm{orderedBellEgf}(R)^2$.
-/
theorem derivative_orderedBellEgf :
    d⁄dX (orderedBellEgf R) = exp R * orderedBellEgf R ^ 2 := by
  have hderiv : d⁄dX (orderedBellEgf R * (2 - exp R)) = 0 := by
    rw [orderedBellEgf_mul_two_sub_exp, derivative_one]
  have h2 : d⁄dX (2 - exp R) = -exp R := by
    rw [map_sub, ← map_ofNat C 2, derivative_C, derivative_exp, zero_sub]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h2, mul_neg] at hderiv
  have hmul := congrArg (orderedBellEgf R * ·) hderiv
  rw [mul_zero, mul_add, mul_neg, ← mul_assoc (orderedBellEgf R) (2 - exp R),
    orderedBellEgf_mul_two_sub_exp, one_mul] at hmul
  have heq : d⁄dX (orderedBellEgf R) = orderedBellEgf R * (orderedBellEgf R * exp R) :=
    eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])
  rw [heq]
  ring

variable (R) in
/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} k \cdot k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}\right)
\frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the total block-count statistic (first moment) of
ordered set partitions over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def orderedBellMomentEgf : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R
      (((∑ k ∈ Finset.range (n + 1), k * k.factorial * n.stirlingSecond k : ℕ) : ℚ) /
        (n.factorial : ℚ))

/-- Definitional unfolding of `PowerSeries.orderedBellMomentEgf`. -/
theorem orderedBellMomentEgf_def :
    orderedBellMomentEgf R = PowerSeries.mk fun n ↦
      algebraMap ℚ R
        (((∑ k ∈ Finset.range (n + 1), k * k.factorial * n.stirlingSecond k : ℕ) : ℚ) /
          (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.orderedBellMomentEgf R`. -/
@[simp, grind =]
theorem coeff_orderedBellMomentEgf (n : ℕ) :
    coeff n (orderedBellMomentEgf R) =
      algebraMap ℚ R
        (((∑ k ∈ Finset.range (n + 1), k * k.factorial * n.stirlingSecond k : ℕ) : ℚ) /
          (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.orderedBellMomentEgf R` vanishes. -/
@[simp]
theorem constantCoeff_orderedBellMomentEgf : constantCoeff (orderedBellMomentEgf R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_orderedBellMomentEgf]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `orderedBellMomentEgf`. -/
@[simp]
theorem map_orderedBellMomentEgf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (orderedBellMomentEgf R) = orderedBellMomentEgf S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Linear formal generating relation
$\mathrm{orderedBellMomentEgf}(R) \cdot (2 - e^X) = (e^X - 1) \cdot \mathrm{orderedBellEgf}(R)$. -/
theorem orderedBellMomentEgf_mul_two_sub_exp :
    orderedBellMomentEgf R * (2 - exp R) = (exp R - 1) * orderedBellEgf R := by
  have h2 : (1 - C (1 : R) * (exp R - 1)) = 2 - exp R := by
    rw [map_one, one_mul]
    ring
  have hM : (PowerSeries.mk fun m ↦
      ∑ k ∈ Finset.range (m + 1), (k : R) * coeff m ((C (1 : R) * (exp R - 1)) ^ k)) =
        orderedBellMomentEgf R := by
    ext m
    rw [coeff_mk, coeff_orderedBellMomentEgf, Nat.cast_sum, Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_C_mul_exp_sub_one_pow, one_pow, mul_one]
    have hk : (k : R) = algebraMap ℚ R (k : ℚ) := by simp
    rw [hk, ← map_mul]
    congr 1
    push_cast
    ring
  have hprod : (exp R - 1) * orderedBellEgf R = orderedBellEgf R - 1 := by
    calc
      (exp R - 1) * orderedBellEgf R
          = orderedBellEgf R - (2 - exp R) * orderedBellEgf R := by ring
      _ = orderedBellEgf R - 1 := by rw [two_sub_exp_mul_orderedBellEgf]
  ext n
  have hstep := coeff_mk_sum_mul_one_sub_C_mul_exp_sub_one (1 : R) (fun k ↦ (k : R)) n
  rw [hM, h2] at hstep
  rw [hstep, hprod, map_sub, coeff_orderedBellEgf,
    Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    one_mul, map_one]
  rw [Nat.cast_sum, Finset.sum_div, map_sum, Finset.sum_range_succ']
  have h0 : algebraMap ℚ R
      (((Nat.factorial 0 * n.stirlingSecond 0 : ℕ) : ℚ) / (n.factorial : ℚ)) = coeff n 1 := by
    cases n <;> simp
  rw [h0, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := coeff_C_mul_exp_sub_one_pow (1 : R) (k + 1) n
  simpa [Nat.cast_mul] using hc

/-- **Formal first-moment generating series identity**:
$\mathrm{orderedBellMomentEgf}(R) = (e^X - 1) \, \mathrm{orderedBellEgf}(R)^2$. -/
theorem orderedBellMomentEgf_eq :
    orderedBellMomentEgf R = (exp R - 1) * orderedBellEgf R ^ 2 := by
  calc
    orderedBellMomentEgf R
        = orderedBellMomentEgf R * ((2 - exp R) * orderedBellEgf R) := by
          rw [two_sub_exp_mul_orderedBellEgf, mul_one]
    _ = (orderedBellMomentEgf R * (2 - exp R)) * orderedBellEgf R := by rw [mul_assoc]
    _ = (exp R - 1) * orderedBellEgf R ^ 2 := by
          rw [orderedBellMomentEgf_mul_two_sub_exp, sq, mul_assoc]

/-- Denominator-cleared formal first-moment identity
$\mathrm{orderedBellMomentEgf}(R) \cdot (2 - e^X)^2 = e^X - 1$. -/
theorem orderedBellMomentEgf_mul_two_sub_exp_sq :
    orderedBellMomentEgf R * (2 - exp R) ^ 2 = exp R - 1 := by
  calc
    orderedBellMomentEgf R * (2 - exp R) ^ 2
        = (orderedBellMomentEgf R * (2 - exp R)) * (2 - exp R) := by rw [sq, mul_assoc]
    _ = (exp R - 1) * (orderedBellEgf R * (2 - exp R)) := by
          rw [orderedBellMomentEgf_mul_two_sub_exp, mul_assoc]
    _ = exp R - 1 := by rw [orderedBellEgf_mul_two_sub_exp, mul_one]

end FormalSeries

section FormalField

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero, `fubiniEgf q = (1 - C q * (exp K - 1))⁻¹`. -/
theorem fubiniEgf_eq_inv (q : K) :
    fubiniEgf q = (1 - C q * (exp K - 1))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one (by simp)]
  exact fubiniEgf_mul_one_sub q

/-- Over a field of characteristic zero, `orderedBellEgf K = (2 - exp K)⁻¹`. -/
theorem orderedBellEgf_eq_inv :
    orderedBellEgf K = (2 - exp K)⁻¹ := by
  have hc : constantCoeff (2 - exp K) ≠ 0 := by
    rw [map_sub, map_ofNat, constantCoeff_exp]
    norm_num
  rw [eq_inv_iff_mul_eq_one hc]
  exact orderedBellEgf_mul_two_sub_exp

/-- Over a field of characteristic zero, $[X^n] (2 - e^X)^{-1} = \mathrm{orderedBell}(n) / n!$. -/
theorem coeff_two_sub_exp_inv (n : ℕ) :
    coeff n ((2 - exp K)⁻¹) = (Nat.orderedBell n : K) / (n.factorial : K) := by
  rw [← orderedBellEgf_eq_inv, coeff_orderedBellEgf, eq_ratCast]
  push_cast
  rfl

end FormalField

end PowerSeries

/-! ### 2. Convergent complex and real exponential generating series -/

section AnalyticSeries

private lemma norm_complex_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have hC := Complex.hasSum_stirlingSecond_div_factorial 1 z
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hC
  have hR := Real.hasSum_stirlingSecond_div_factorial 1 ‖z‖
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hR
  have hnorm_eq : ∀ n : ℕ,
      ‖(n.stirlingSecond 1 : ℂ) * z ^ n / (n.factorial : ℂ)‖ =
        (n.stirlingSecond 1 : ℝ) * ‖z‖ ^ n / (n.factorial : ℝ) := fun n ↦ by
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  rw [← hC.tsum_eq, ← hR.tsum_eq]
  exact (norm_tsum_le_tsum_norm (by simpa only [hnorm_eq] using hR.summable)).trans_eq
    (tsum_congr hnorm_eq)

private lemma hasSum_weighted_stirlingSecond_div_factorial {c : ℕ → ℂ} {z S : ℂ}
    (habs : Summable fun k : ℕ ↦ ‖c k‖ * (Real.exp ‖z‖ - 1) ^ k)
    (hc : HasSum (fun k : ℕ ↦ c k * (Complex.exp z - 1) ^ k) S) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), c k * (k.factorial : ℂ) * (n.stirlingSecond k : ℂ)) *
        z ^ n / (n.factorial : ℂ)) S := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    c p.2 * (p.2.factorial : ℂ) * (p.1.stirlingSecond p.2 : ℂ) * z ^ p.1 / (p.1.factorial : ℂ)
  let G : ℕ × ℕ → ℝ := fun p ↦ ‖F (p.2, p.1)‖
  have hG_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ G (k, n)) (‖c k‖ * (Real.exp ‖z‖ - 1) ^ k) := by
    intro k
    have hR := (Real.hasSum_stirlingSecond_div_factorial k ‖z‖).mul_left
      (‖c k‖ * (k.factorial : ℝ))
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (hR.congr_fun fun n ↦ ?_).trans_eq ?_
    · dsimp only [G, F]
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        norm_pow, Complex.norm_natCast]
      ring
    · field_simp [hk_ne]
  have hG_sum : Summable G :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun k ↦ (hG_row k).summable, habs.congr fun k ↦ ((hG_row k).tsum_eq).symm⟩
  have hF_swap_sum : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.1)) := hG_sum.of_norm
  have hF_col : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F (n, k)) (c k * (Complex.exp z - 1) ^ k) := by
    intro k
    have hC := (Complex.hasSum_stirlingSecond_div_factorial k z).mul_left
      (c k * (k.factorial : ℂ))
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
    · dsimp only [F]
      ring
    · field_simp [hk_ne]
  have hF_swap_eq : HasSum (fun p : ℕ × ℕ ↦ F (p.2, p.1)) S := by
    have h1 := hF_swap_sum.hasSum
    have h2 : HasSum (fun k : ℕ ↦ c k * (Complex.exp z - 1) ^ k)
        (∑' p : ℕ × ℕ, F (p.2, p.1)) := h1.prod_fiberwise hF_col
    rwa [h2.unique hc] at h1
  have hF_hasSum : HasSum F S :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hF_swap_eq
  refine hF_hasSum.prod_fiberwise fun n ↦ ?_
  have hfin : HasSum (fun k : ℕ ↦ F (n, k)) (∑ k ∈ Finset.range (n + 1), F (n, k)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk
      dsimp only [F]
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]
      simp
  refine hfin.trans_eq ?_
  dsimp only [F]
  rw [← Finset.sum_div, ← Finset.sum_mul]

namespace Complex

/-- **Convergent complex EGF of $q$-weighted Fubini polynomials**: whenever
$(e^{\lVert z \rVert} - 1) \lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k} q^k\right)
\frac{z^n}{n!} = \frac{1}{1 - q (e^z - 1)}$. -/
theorem hasSum_fubiniEgf {z q : ℂ} (hq : (Real.exp ‖z‖ - 1) * ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ) * (n.stirlingSecond k : ℂ) * q ^ k) *
        z ^ n / (n.factorial : ℂ))
      (1 / (1 - q * (Complex.exp z - 1))) := by
  have hnonneg : 0 ≤ (Real.exp ‖z‖ - 1) * ‖q‖ :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (norm_nonneg z))) (norm_nonneg q)
  have habs : Summable fun k : ℕ ↦ ‖q ^ k‖ * (Real.exp ‖z‖ - 1) ^ k := by
    refine (hasSum_geometric_of_lt_one hnonneg hq).summable.congr fun k ↦ ?_
    rw [norm_pow, ← mul_pow, mul_comm]
  have hnorm_lt : ‖q * (Complex.exp z - 1)‖ < 1 := by
    calc
      ‖q * (Complex.exp z - 1)‖ = ‖Complex.exp z - 1‖ * ‖q‖ := by rw [norm_mul, mul_comm]
      _ ≤ (Real.exp ‖z‖ - 1) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (norm_complex_exp_sub_one_le z) (norm_nonneg q)
      _ < 1 := hq
  have hc : HasSum (fun k : ℕ ↦ q ^ k * (Complex.exp z - 1) ^ k)
      (1 / (1 - q * (Complex.exp z - 1))) := by
    simpa only [← mul_pow, one_div] using hasSum_geometric_of_norm_lt_one hnorm_lt
  refine (hasSum_weighted_stirlingSecond_div_factorial habs hc).congr_fun fun n ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Convergent complex EGF of ordered Bell numbers**: on the open disc $\lVert z \rVert < \log 2$,
$\sum_{n=0}^{\infty} \mathrm{orderedBell}(n) \frac{z^n}{n!} = \frac{1}{2 - e^z}$. -/
theorem hasSum_orderedBell_div_factorial {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ (Nat.orderedBell n : ℂ) * z ^ n / (n.factorial : ℂ))
      (1 / (2 - Complex.exp z)) := by
  have hexp : (Real.exp ‖z‖ - 1) * ‖(1 : ℂ)‖ < 1 := by
    have hlt : Real.exp ‖z‖ < 2 := by
      calc
        Real.exp ‖z‖ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hz
        _ = 2 := Real.exp_log (by norm_num)
    simp only [norm_one, mul_one]
    linarith
  have hsum := hasSum_fubiniEgf (z := z) (q := 1) hexp
  have hden : 1 / (1 - (1 : ℂ) * (Complex.exp z - 1)) = 1 / (2 - Complex.exp z) := by
    congr 1
    ring
  rw [hden] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- **Convergent complex EGF of the ordered Bell first moment**: on the open disc
$\lVert z \rVert < \log 2$,
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} k \cdot k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}\right)
\frac{z^n}{n!} = \frac{e^z - 1}{(2 - e^z)^2}$. -/
theorem hasSum_orderedBellMoment_div_factorial {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℂ) * (k.factorial : ℂ) * (n.stirlingSecond k : ℂ)) *
        z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - 1) / (2 - Complex.exp z) ^ 2) := by
  have hr_lt : Real.exp ‖z‖ - 1 < 1 := by
    have hlt : Real.exp ‖z‖ < 2 := by
      calc
        Real.exp ‖z‖ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hz
        _ = 2 := Real.exp_log (by norm_num)
    linarith
  have hr_nonneg : 0 ≤ Real.exp ‖z‖ - 1 := sub_nonneg.mpr (Real.one_le_exp (norm_nonneg z))
  have hr_norm : ‖Real.exp ‖z‖ - 1‖ < 1 := by rwa [Real.norm_of_nonneg hr_nonneg]
  have habs : Summable fun k : ℕ ↦ ‖(k : ℂ)‖ * (Real.exp ‖z‖ - 1) ^ k := by
    refine (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable.congr fun k ↦ ?_
    rw [Complex.norm_natCast]
  have hw_norm : ‖Complex.exp z - 1‖ < 1 := (norm_complex_exp_sub_one_le z).trans_lt hr_lt
  have hc : HasSum (fun k : ℕ ↦ (k : ℂ) * (Complex.exp z - 1) ^ k)
      ((Complex.exp z - 1) / (2 - Complex.exp z) ^ 2) := by
    refine (hasSum_coe_mul_geometric_of_norm_lt_one hw_norm).trans_eq ?_
    congr 1
    ring
  exact hasSum_weighted_stirlingSecond_div_factorial habs hc

end Complex

namespace Real

/-- **Convergent real EGF of $q$-weighted Fubini polynomials**: whenever
$(e^{|t|} - 1) |q| < 1$,
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k} q^k\right)
\frac{t^n}{n!} = \frac{1}{1 - q (e^t - 1)}$. -/
theorem hasSum_fubiniEgf {t q : ℝ} (hq : (Real.exp |t| - 1) * |q| < 1) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ) * (n.stirlingSecond k : ℝ) * q ^ k) *
        t ^ n / (n.factorial : ℝ))
      (1 / (1 - q * (Real.exp t - 1))) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_fubiniEgf (z := (t : ℂ)) (q := (q : ℂ)) (by simpa using hq))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm :
        (∑ k ∈ Finset.range (n + 1),
            (k.factorial : ℂ) * (n.stirlingSecond k : ℂ) * (q : ℂ) ^ k) *
          (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((∑ k ∈ Finset.range (n + 1),
            (k.factorial : ℝ) * (n.stirlingSecond k : ℝ) * q ^ k) *
          t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : 1 / (1 - (q : ℂ) * (Complex.exp (t : ℂ) - 1)) =
        ((1 / (1 - q * (Real.exp t - 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

/-- **Convergent real EGF of ordered Bell numbers**: for $|t| < \log 2$,
$\sum_{n=0}^{\infty} \mathrm{orderedBell}(n) \frac{t^n}{n!} = \frac{1}{2 - e^t}$. -/
theorem hasSum_orderedBell_div_factorial {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * t ^ n / (n.factorial : ℝ))
      (1 / (2 - Real.exp t)) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_orderedBell_div_factorial (z := (t : ℂ)) (by simpa using ht))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (Nat.orderedBell n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Nat.orderedBell n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : 1 / (2 - Complex.exp (t : ℂ)) = ((1 / (2 - Real.exp t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

/-- **Convergent real EGF of the ordered Bell first moment**: for $|t| < \log 2$,
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} k \cdot k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}\right)
\frac{t^n}{n!} = \frac{e^t - 1}{(2 - e^t)^2}$. -/
theorem hasSum_orderedBellMoment_div_factorial {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) *
        t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) / (2 - Real.exp t) ^ 2) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_orderedBellMoment_div_factorial (z := (t : ℂ)) (by simpa using ht))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm :
        (∑ k ∈ Finset.range (n + 1),
            (k : ℂ) * (k.factorial : ℂ) * (n.stirlingSecond k : ℂ)) *
          (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((∑ k ∈ Finset.range (n + 1),
            (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) *
          t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : (Complex.exp (t : ℂ) - 1) / (2 - Complex.exp (t : ℂ)) ^ 2 =
        (((Real.exp t - 1) / (2 - Real.exp t) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

end Real

end AnalyticSeries

/-! ### 3. Meromorphic pole singularity transfer and ordered Bell asymptotics -/

section SingularityAsymptotics

private lemma onOpenDisc_taylorSeries_of_differentiableOn {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ h (Metric.ball 0 R)) :
    (TauCeti.taylorSeries h 0).OnOpenDisc R := by
  have ha : AnalyticAt ℂ h 0 :=
    hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  rw [PowerSeries.onOpenDisc_iff]
  intro s hs hsR
  have hs_mem : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact hsR
  have hsum : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (TauCeti.taylorSeries h 0) * (s : ℂ) ^ n) (h s) := by
    refine (Complex.hasSum_taylorSeries_on_ball hd hs_mem).congr_fun fun n ↦ ?_
    have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries h 0) := by
      rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, mul_comm]
  rw [PowerSeries.isRestricted_iff']
  have hnorm0 : Tendsto
      (fun n : ℕ ↦ ‖PowerSeries.coeff n (TauCeti.taylorSeries h 0) * (s : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.summable.tendsto_atTop_zero.norm
  refine hnorm0.congr' ?_
  filter_upwards with n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]

private lemma taylorSeries_inv_sub_zero {ρ : ℂ} (hρ : ρ ≠ 0) :
    TauCeti.taylorSeries (fun z : ℂ ↦ (ρ - z)⁻¹) 0 =
      PowerSeries.invUnitsSub (Units.mk0 ρ hρ) := by
  have ha_sub : AnalyticAt ℂ (fun z : ℂ ↦ ρ - z) 0 := analyticAt_const.sub analyticAt_id
  have ha_inv : AnalyticAt ℂ (fun z : ℂ ↦ (ρ - z)⁻¹) 0 :=
    ha_sub.inv (by simpa using hρ)
  have hts_sub : TauCeti.taylorSeries (fun z : ℂ ↦ ρ - z) 0 = PowerSeries.C ρ - PowerSeries.X := by
    have heq : (fun z : ℂ ↦ ρ - z) =
        (fun _ : ℂ ↦ ρ) + (fun _ : ℂ ↦ (-1 : ℂ)) * (fun z ↦ z - 0) := by
      ext z
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [heq, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul (by fun_prop)),
      TauCeti.taylorSeries_mul analyticAt_const (by fun_prop), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const, map_neg, map_one, neg_one_mul,
      sub_eq_add_neg]
  have hev : ((fun z : ℂ ↦ (ρ - z)⁻¹) * (fun z : ℂ ↦ ρ - z)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hρ.symm] with z hz
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hz.symm)
  have hmul : TauCeti.taylorSeries (fun z : ℂ ↦ (ρ - z)⁻¹) 0 *
      (PowerSeries.C ρ - PowerSeries.X) = 1 := by
    rw [← hts_sub, ← TauCeti.taylorSeries_mul ha_inv ha_sub, TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_const, map_one]
  let u : ℂˣ := Units.mk0 ρ hρ
  have hu : (PowerSeries.C ρ - PowerSeries.X) * PowerSeries.invUnitsSub u = 1 := by
    rw [mul_comm]
    exact PowerSeries.invUnitsSub_mul_sub u
  calc
    TauCeti.taylorSeries (fun z : ℂ ↦ (ρ - z)⁻¹) 0
        = TauCeti.taylorSeries (fun z : ℂ ↦ (ρ - z)⁻¹) 0 *
            ((PowerSeries.C ρ - PowerSeries.X) * PowerSeries.invUnitsSub u) := by
          rw [hu, mul_one]
    _ = (TauCeti.taylorSeries (fun z : ℂ ↦ (ρ - z)⁻¹) 0 *
          (PowerSeries.C ρ - PowerSeries.X)) * PowerSeries.invUnitsSub u := by
          rw [mul_assoc]
    _ = PowerSeries.invUnitsSub u := by rw [hmul, one_mul]

private lemma coeff_invUnitsSub_pow {ρ : ℂ} (hρ : ρ ≠ 0) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invUnitsSub (Units.mk0 ρ hρ) ^ (k + 1)) =
      (ρ ^ (k + 1))⁻¹ * ((n + k).choose k : ℂ) * (ρ ^ n)⁻¹ := by
  have heq : PowerSeries.invUnitsSub (Units.mk0 ρ hρ) =
      PowerSeries.C ρ⁻¹ * PowerSeries.rescale ρ⁻¹ (PowerSeries.mk 1) := by
    ext m
    rw [PowerSeries.coeff_invUnitsSub, divp_eq_div, one_div, Units.val_pow_eq_pow_val,
      Units.val_mk0, pow_succ', mul_inv_rev, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one, inv_pow, mul_comm]
  rw [heq, mul_pow, ← map_pow, ← map_pow (PowerSeries.rescale ρ⁻¹),
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk, inv_pow, inv_pow, Nat.add_comm k n]
  ring

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {a : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact analyticAt_const
  | insert i s his ih =>
    have heq : (fun z ↦ ∑ j ∈ insert i s, f j z) = f i + fun z ↦ ∑ j ∈ s, f j z := by
      ext z
      exact Finset.sum_insert his
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma taylorSeries_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {a : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    TauCeti.taylorSeries (fun z ↦ ∑ i ∈ s, f i z) a =
      ∑ i ∈ s, TauCeti.taylorSeries (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hsum_eq : (fun z ↦ ∑ j ∈ insert i s, f j z) =
        f i + fun z ↦ ∑ j ∈ s, f j z := by
      ext z
      exact Finset.sum_insert his
    have hf_sub : ∀ j ∈ s, AnalyticAt ℂ (f j) a :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [hsum_eq, TauCeti.taylorSeries_add (hf i (Finset.mem_insert_self i s))
      (analyticAt_finset_sum s hf_sub), Finset.sum_insert his, ih hf_sub]

private lemma isLittleO_choose_mul_inv_pow_of_lt (ρ : ℂ) {k m : ℕ} (hkm : k < m) (d : ℂ) :
    (fun n : ℕ ↦ d * ((n + k).choose k : ℂ) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
  have hα : ∀ j : ℕ, ((k : ℂ) + 1) ≠ -(j : ℂ) := by
    intro j hj
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j]
  have hmc_eq : ∀ n : ℕ, ((n + k).choose k : ℂ) = Ring.multichoose ((k : ℂ) + 1) n := fun n ↦ by
    rw [Ring.multichoose_eq, add_right_comm, add_sub_cancel_right, ← Nat.cast_add,
      Ring.choose_natCast, add_comm k n, Nat.choose_symm_add]
  have hmc_bigO : (fun n : ℕ ↦ ((n + k).choose k : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ k) := by
    have heq := (Complex.isEquivalent_multichoose hα).isBigO
    have hstep1 : (fun n : ℕ ↦ ((n + k).choose k : ℂ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℂ) ^ k / Complex.Gamma ((k : ℂ) + 1)) :=
      heq.congr' (Eventually.of_forall fun n ↦ (hmc_eq n).symm)
        (Eventually.of_forall fun n ↦ by
          dsimp only
          rw [add_sub_cancel_right, Complex.cpow_natCast])
    have hstep2 : (fun n : ℕ ↦ (n : ℂ) ^ k / Complex.Gamma ((k : ℂ) + 1)) =O[atTop]
        (fun n : ℕ ↦ (n : ℂ) ^ k) := by
      refine ((isBigO_refl (fun n : ℕ ↦ (n : ℂ) ^ k) atTop).const_mul_left
        (Complex.Gamma ((k : ℂ) + 1))⁻¹).congr_left fun n ↦ ?_
      ring
    exact hstep1.trans hstep2
  have hpow_littleO : (fun n : ℕ ↦ (n : ℂ) ^ k) =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ m) := by
    rw [isLittleO_iff_tendsto']
    · have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (m - k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by omega : m - k ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (htend.congr' ?_)
      filter_upwards [eventually_ne_atTop 0] with n hn0
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hdiv : (n : ℂ) ^ k / (n : ℂ) ^ m = ((n : ℂ) ^ (m - k))⁻¹ := by
        conv_lhs => rw [show m = k + (m - k) by omega, pow_add]
        field_simp [pow_ne_zero k hn_ne]
      rw [hdiv, norm_inv, norm_pow, Complex.norm_natCast]
    · filter_upwards [eventually_ne_atTop 0] with n hn0 h0
      exact (pow_ne_zero m (Nat.cast_ne_zero.mpr hn0) h0).elim
  have hchoose_littleO : (fun n : ℕ ↦ d * ((n + k).choose k : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ m) :=
    (hmc_bigO.trans_isLittleO hpow_littleO).const_mul_left d
  exact hchoose_littleO.mul_isBigO (isBigO_refl (fun n : ℕ ↦ (ρ ^ n)⁻¹) atTop)

namespace Complex

/-- **Uniqueness of the dominant root of $e^z = 2$ on $\lVert z \rVert < 2\pi$**: for every
$z \in \mathbb{C}$ with $\lVert z \rVert < 2\pi$, $\exp(z) = 2$ holds if and only if
$z = \log 2$. -/
theorem exp_eq_two_iff_of_norm_lt_two_pi {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Complex.exp z = 2 ↔ z = (Real.log 2 : ℂ) := by
  refine ⟨fun hexp ↦ ?_, fun h ↦ by rw [h, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp⟩
  have hquot : Complex.exp (z - (Real.log 2 : ℂ)) = 1 := by
    rw [Complex.exp_sub, hexp, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hquot
  have him : z.im = (k : ℝ) * (2 * Real.pi) := by
    have him' := congrArg Complex.im hk
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at him'
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him'
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hge : 2 * Real.pi ≤ ‖z‖ := by
      calc
        2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
        _ ≤ |(k : ℝ)| * |2 * Real.pi| := by
            rw [abs_of_pos h2pi]
            exact mul_le_mul_of_nonneg_right h1 h2pi.le
        _ = |z.im| := by rw [← abs_mul, him]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    exact hz.not_ge hge
  subst hk0
  rw [Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk

/-- **Meromorphic pole-of-order-$(m + 1)$ Taylor coefficient asymptotics**: if $0 < \lVert \rho
\rVert < R$, $q$ is complex analytic on $\mathrm{Metric.ball}\, 0\, R$ with $q(\rho) \neq 0$, and
$f(z) = (\rho - z)^{-(m + 1)} q(z)$ on a neighborhood of $0$, then the Taylor coefficients of $f$
at $0$ satisfy
$[X^n] f(X) \sim \frac{q(\rho)}{m!\, \rho^{m + 1}} n^m \rho^{-n}$ as $n \to \infty$. -/
theorem isEquivalent_coeff_taylorSeries_of_pole {R : ℝ} {ρ : ℂ} (m : ℕ) {f q : ℂ → ℂ}
    (hρ : ρ ≠ 0) (hR : ‖ρ‖ < R) (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R)) (hqρ : q ρ ≠ 0)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), f z = ((ρ - z) ^ (m + 1))⁻¹ * q z) :
    (fun n : ℕ ↦ PowerSeries.coeff n (TauCeti.taylorSeries f 0)) ~[atTop]
      (fun n : ℕ ↦ q ρ / ((m.factorial : ℂ) * ρ ^ (m + 1)) * (n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
  have hR_pos : 0 < R := (norm_pos_iff.mpr hρ).trans hR
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j * (swap dslope ρ)^[j] q ρ
  let h : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ (m + 1) * (swap dslope ρ)^[m + 1] q z
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 R) := fun z hz ↦
    analyticAt_const.mul ((hq z hz).iterate_dslope ρ (m + 1))
  have hh_disc : (TauCeti.taylorSeries h 0).OnOpenDisc R :=
    onOpenDisc_taylorSeries_of_differentiableOn hR_pos hh_an.differentiableOn
  have hev : f =ᶠ[𝓝 (0 : ℂ)]
      ((fun z ↦ ∑ j ∈ Finset.range (m + 1), c j * ((ρ - z)⁻¹) ^ (m - j + 1)) + h) := by
    filter_upwards [hf, isOpen_ne.mem_nhds hρ.symm] with z hfz hz0
    have hsub_ne : ρ - z ≠ 0 := sub_ne_zero.mpr hz0.symm
    have hdslope := TauCeti.sum_add_pow_sub_smul_iterate_dslope q ρ z (m + 1)
    rw [Pi.add_apply, hfz, ← hdslope, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hzr : (z - ρ) ^ j = (-1 : ℂ) ^ j * (ρ - z) ^ j := by
        rw [← mul_pow]
        congr 1
        ring
      have hpow_split : (ρ - z) ^ (m + 1) = (ρ - z) ^ j * (ρ - z) ^ (m - j + 1) := by
        rw [← pow_add]
        congr 1
        omega
      dsimp only [c]
      rw [smul_eq_mul, hzr, hpow_split, mul_inv_rev, inv_pow]
      have hj_ne : (ρ - z) ^ j ≠ 0 := pow_ne_zero j hsub_ne
      field_simp [hj_ne]
    · have hzr : (z - ρ) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * (ρ - z) ^ (m + 1) := by
        rw [← mul_pow]
        congr 1
        ring
      dsimp only [h]
      rw [smul_eq_mul, hzr]
      have hm_ne : (ρ - z) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hsub_ne
      field_simp [hm_ne]
  have ha_inv : AnalyticAt ℂ (fun z : ℂ ↦ (ρ - z)⁻¹) 0 :=
    (analyticAt_const.sub analyticAt_id).inv (by simpa using hρ)
  have ha_term : ∀ j ∈ Finset.range (m + 1),
      AnalyticAt ℂ (fun z : ℂ ↦ c j * ((ρ - z)⁻¹) ^ (m - j + 1)) 0 :=
    fun j _ ↦ analyticAt_const.mul (ha_inv.pow _)
  have ha_sum : AnalyticAt ℂ
      (fun z ↦ ∑ j ∈ Finset.range (m + 1), c j * ((ρ - z)⁻¹) ^ (m - j + 1)) 0 :=
    analyticAt_finset_sum (Finset.range (m + 1)) ha_term
  have ha_h : AnalyticAt ℂ h 0 := hh_an 0 (Metric.mem_ball_self hR_pos)
  have hts_eq : TauCeti.taylorSeries f 0 =
      (∑ j ∈ Finset.range (m + 1),
        TauCeti.taylorSeries (fun z ↦ c j * ((ρ - z)⁻¹) ^ (m - j + 1)) 0) +
        TauCeti.taylorSeries h 0 := by
    rw [TauCeti.taylorSeries_congr hev, TauCeti.taylorSeries_add ha_sum ha_h,
      taylorSeries_finset_sum (Finset.range (m + 1)) ha_term]
  have hcoeff_term : ∀ (j n : ℕ),
      PowerSeries.coeff n
          (TauCeti.taylorSeries (fun z ↦ c j * ((ρ - z)⁻¹) ^ (m - j + 1)) 0) =
        (c j / ρ ^ (m - j + 1)) * ((n + (m - j)).choose (m - j) : ℂ) * (ρ ^ n)⁻¹ := by
    intro j n
    have hfun : (fun z : ℂ ↦ c j * ((ρ - z)⁻¹) ^ (m - j + 1)) =
        (fun _ ↦ c j) * ((fun z : ℂ ↦ (ρ - z)⁻¹) ^ (m - j + 1)) := rfl
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const (ha_inv.pow _),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow ha_inv, taylorSeries_inv_sub_zero hρ,
      PowerSeries.coeff_C_mul, coeff_invUnitsSub_pow hρ]
    ring
  let r : ℕ → ℂ := fun n ↦
    (∑ i ∈ Finset.range m,
      (c (i + 1) / ρ ^ (m - (i + 1) + 1)) *
        ((n + (m - (i + 1))).choose (m - (i + 1)) : ℂ) * (ρ ^ n)⁻¹) +
      PowerSeries.coeff n (TauCeti.taylorSeries h 0)
  have hα : ∀ k : ℕ, ((m : ℂ) + 1) ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have ha_decomp : ∀ n : ℕ,
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) =
        (q ρ / ρ ^ (m + 1)) * Ring.multichoose ((m : ℂ) + 1) n * (ρ ^ n)⁻¹ + r n := by
    intro n
    rw [hts_eq, map_add, map_sum, Finset.sum_range_succ']
    simp_rw [hcoeff_term]
    have hc0 : c 0 = q ρ := by simp [c]
    have hmc : ((n + m).choose m : ℂ) = Ring.multichoose ((m : ℂ) + 1) n := by
      rw [Ring.multichoose_eq, add_right_comm, add_sub_cancel_right, ← Nat.cast_add,
        Ring.choose_natCast, add_comm m n, Nat.choose_symm_add]
    rw [hc0, Nat.sub_zero, hmc, add_comm _ ((q ρ / ρ ^ (m + 1)) * _ * _), add_assoc]
  have hr_sub_sum :
      (fun n : ℕ ↦ ∑ i ∈ Finset.range m,
        (c (i + 1) / ρ ^ (m - (i + 1) + 1)) *
          ((n + (m - (i + 1))).choose (m - (i + 1)) : ℂ) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
    refine (IsLittleO.sum fun i hi ↦ ?_).congr_left fun n ↦ Finset.sum_apply n _ _
    have him : i < m := Finset.mem_range.mp hi
    exact isLittleO_choose_mul_inv_pow_of_lt ρ (by omega : m - (i + 1) < m) _
  have hr_disc : (fun n : ℕ ↦ PowerSeries.coeff n (TauCeti.taylorSeries h 0)) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
    refine (PowerSeries.isLittleO_coeff_cpow_mul_inv_pow hρ hh_disc hR m).congr_right fun n ↦ ?_
    rw [Complex.cpow_natCast]
  have hr : r =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ (((m : ℂ) + 1) - 1) * (ρ ^ n)⁻¹) := by
    refine (hr_sub_sum.add hr_disc).congr_right fun n ↦ ?_
    rw [add_sub_cancel_right, Complex.cpow_natCast]
  have hc_ne : q ρ / ρ ^ (m + 1) ≠ 0 := div_ne_zero hqρ (pow_ne_zero (m + 1) hρ)
  have heq := Complex.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO
    hc_ne hρ hα ha_decomp hr
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Complex.Gamma_nat_eq_factorial, add_sub_cancel_right, Complex.cpow_natCast, div_div,
    mul_comm (ρ ^ (m + 1))]

end Complex

private lemma isEquivalent_real_of_complex {u v : ℕ → ℝ}
    (h : (fun n : ℕ ↦ (u n : ℂ)) ~[atTop] (fun n : ℕ ↦ (v n : ℂ))) :
    u ~[atTop] v := by
  rw [IsEquivalent, isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with n hn
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hn

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]
  simp

private lemma taylorSeries_two_sub_cexp_inv :
    TauCeti.taylorSeries (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0 =
      PowerSeries.orderedBellEgf ℂ := by
  have ha_denom : AnalyticAt ℂ (fun z : ℂ ↦ 2 - Complex.exp z) 0 :=
    analyticAt_const.sub analyticAt_cexp
  have h0_ne : (2 : ℂ) - Complex.exp 0 ≠ 0 := by
    rw [Complex.exp_zero]
    norm_num
  have ha_inv : AnalyticAt ℂ (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0 := ha_denom.inv h0_ne
  have hts_denom : TauCeti.taylorSeries (fun z : ℂ ↦ 2 - Complex.exp z) 0 =
      2 - PowerSeries.exp ℂ := by
    have heq : (fun z : ℂ ↦ 2 - Complex.exp z) =
        (fun _ : ℂ ↦ (2 : ℂ)) + (fun _ : ℂ ↦ (-1 : ℂ)) * Complex.exp := by
      ext z
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [heq, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul analyticAt_cexp),
      TauCeti.taylorSeries_mul analyticAt_const analyticAt_cexp, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, taylorSeries_complex_exp_zero, map_ofNat,
      map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hopen : IsOpen {z : ℂ | 2 - Complex.exp z ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub Complex.continuous_exp)
  have hev : ((fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) * (fun z : ℂ ↦ 2 - Complex.exp z)) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [hopen.mem_nhds h0_ne] with z hz
    exact inv_mul_cancel₀ hz
  have hmul : TauCeti.taylorSeries (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0 *
      (2 - PowerSeries.exp ℂ) = 1 := by
    rw [← hts_denom, ← TauCeti.taylorSeries_mul ha_inv ha_denom, TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_const, map_one]
  calc
    TauCeti.taylorSeries (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0
        = TauCeti.taylorSeries (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0 *
            ((2 - PowerSeries.exp ℂ) * PowerSeries.orderedBellEgf ℂ) := by
          rw [PowerSeries.two_sub_exp_mul_orderedBellEgf, mul_one]
    _ = (TauCeti.taylorSeries (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0 *
          (2 - PowerSeries.exp ℂ)) * PowerSeries.orderedBellEgf ℂ := by
          rw [mul_assoc]
    _ = PowerSeries.orderedBellEgf ℂ := by rw [hmul, one_mul]

private lemma dslope_cexp_log_two_props :
    let L : ℂ := Real.log 2
    let D : ℂ → ℂ := dslope Complex.exp L
    AnalyticOnNhd ℂ D Set.univ ∧
      D L = 2 ∧
      (∀ z : ℂ, 2 - Complex.exp z = (L - z) * D z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * Real.pi), D z ≠ 0) := by
  intro L D
  have hexpL : Complex.exp L = 2 := by
    dsimp [L]
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hD_an : AnalyticOnNhd ℂ D Set.univ := fun _ _ ↦ analyticAt_cexp.dslope L
  have hDL : D L = 2 := by
    dsimp [D]
    rw [dslope_same, Complex.deriv_exp, hexpL]
  have hfactor : ∀ z : ℂ, 2 - Complex.exp z = (L - z) * D z := fun z ↦ by
    have hsub : (z - L) * D z = Complex.exp z - 2 := by
      simpa only [smul_eq_mul, hexpL] using sub_smul_dslope Complex.exp L z
    calc
      2 - Complex.exp z = -(Complex.exp z - 2) := by ring
      _ = -((z - L) * D z) := by rw [hsub]
      _ = (L - z) * D z := by ring
  have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) (2 * Real.pi), D z ≠ 0 := by
    intro z hz hDz
    rcases eq_or_ne z L with rfl | hne
    · rw [hDL] at hDz
      norm_num at hDz
    · have h2 : 2 - Complex.exp z = 0 := by rw [hfactor z, hDz, mul_zero]
      have hz_norm : ‖z‖ < 2 * Real.pi := by simpa [Metric.mem_ball] using hz
      exact hne ((Complex.exp_eq_two_iff_of_norm_lt_two_pi hz_norm).mp (sub_eq_zero.mp h2).symm)
  exact ⟨hD_an, hDL, hfactor, hD_ne⟩

private lemma norm_log_two_lt_two_pi : ‖(Real.log 2 : ℂ)‖ < 2 * Real.pi := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp (Real.log 2)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  rw [Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
  linarith [Real.two_le_pi]

namespace Nat

/-- **Asymptotics of ordered Bell EGF coefficients**: as $n \to \infty$,
$\mathrm{orderedBell}(n) / n! \sim \frac{1}{2 (\log 2)^{n + 1}}$. -/
theorem isEquivalent_orderedBell_div_factorial :
    (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) / (n.factorial : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 1 / (2 * (Real.log 2) ^ (n + 1))) := by
  let L : ℂ := Real.log 2
  let D : ℂ → ℂ := dslope Complex.exp L
  obtain ⟨hD_an, hDL, hfactor, hD_ne⟩ := dslope_cexp_log_two_props
  have hL_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  let q₁ : ℂ → ℂ := fun z ↦ (D z)⁻¹
  have hq₁_an : AnalyticOnNhd ℂ q₁ (Metric.ball 0 (2 * Real.pi)) :=
    fun z hz ↦ (hD_an z trivial).inv (hD_ne z hz)
  have hq₁L : q₁ L = 1 / 2 := by
    dsimp [q₁, D, L]
    rw [hDL]
    norm_num
  have hf₁ : ∀ᶠ z in 𝓝 (0 : ℂ),
      (2 - Complex.exp z)⁻¹ = ((L - z) ^ (0 + 1))⁻¹ * q₁ z := by
    refine Eventually.of_forall fun z ↦ ?_
    dsimp [q₁, D, L]
    rw [pow_one, hfactor z, mul_inv_rev, mul_comm]
  have hpole := Complex.isEquivalent_coeff_taylorSeries_of_pole 0 hL_ne norm_log_two_lt_two_pi
    hq₁_an (by rw [hq₁L]; norm_num) hf₁
  refine isEquivalent_real_of_complex ((hpole.congr_left ?_).congr_right ?_)
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only
    rw [taylorSeries_two_sub_cexp_inv, PowerSeries.coeff_orderedBellEgf, eq_ratCast]
    push_cast
    rfl
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [L]
    rw [hq₁L]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_mul, pow_zero]
    push_cast
    rw [pow_add, pow_one, inv_eq_one_div]
    ring

/-- **Dominant-pole asymptotic formula for ordered Bell (Fubini) numbers**: as $n \to \infty$,
$\mathrm{orderedBell}(n) \sim \frac{n!}{2 (\log 2)^{n + 1}}$. -/
theorem isEquivalent_orderedBell :
    (fun n : ℕ ↦ (Nat.orderedBell n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1))) := by
  have hmul := isEquivalent_orderedBell_div_factorial.mul
    (IsEquivalent.refl (u := fun n : ℕ ↦ (n.factorial : ℝ)))
  refine (hmul.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [Pi.mul_apply]
    exact div_mul_cancel₀ _ hfac
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [Pi.mul_apply]
    ring

/-- Ratio-limit form of the ordered Bell asymptotic:
$\lim_{n \to \infty} \frac{\mathrm{orderedBell}(n)}{n! / (2 (\log 2)^{n + 1})} = 1$. -/
theorem tendsto_orderedBell_div :
    Tendsto
      (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) / ((n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1))))
      atTop (𝓝 1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_orderedBell
  exact Eventually.of_forall fun n ↦ by positivity

/-- **Asymptotics of the first moment of ordered set partitions**: as $n \to \infty$,
$\sum_{k=0}^{n} k \cdot k!\, \genfrac{\{}{\}}{0pt}{}{n}{k} \sim
\frac{n! \cdot n}{4 (\log 2)^{n + 2}}$. -/
theorem isEquivalent_sum_mul_factorial_mul_stirlingSecond :
    (fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n.factorial : ℝ) * (n : ℝ) / (4 * (Real.log 2) ^ (n + 2))) := by
  let L : ℂ := Real.log 2
  let D : ℂ → ℂ := dslope Complex.exp L
  obtain ⟨hD_an, hDL, hfactor, hD_ne⟩ := dslope_cexp_log_two_props
  have hL_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  let f₂ : ℂ → ℂ := (fun z ↦ Complex.exp z - 1) * ((fun z ↦ (2 - Complex.exp z)⁻¹) ^ 2)
  let q₂ : ℂ → ℂ := fun z ↦ (Complex.exp z - 1) * ((D z)⁻¹) ^ 2
  have hq₂_an : AnalyticOnNhd ℂ q₂ (Metric.ball 0 (2 * Real.pi)) := fun z hz ↦
    (analyticAt_cexp.sub analyticAt_const).mul (((hD_an z trivial).inv (hD_ne z hz)).pow 2)
  have hq₂L : q₂ L = 1 / 4 := by
    have hexpL : Complex.exp L = 2 := by
      dsimp [L]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      norm_num
    dsimp [q₂, D, L]
    rw [hexpL, hDL]
    norm_num
  have hf₂ : ∀ᶠ z in 𝓝 (0 : ℂ), f₂ z = ((L - z) ^ (1 + 1))⁻¹ * q₂ z := by
    refine Eventually.of_forall fun z ↦ ?_
    dsimp [f₂, q₂, D, L]
    rw [hfactor z, mul_inv_rev, mul_pow, inv_pow, inv_pow]
    ring
  have hpole := Complex.isEquivalent_coeff_taylorSeries_of_pole 1 hL_ne norm_log_two_lt_two_pi
    hq₂_an (by rw [hq₂L]; norm_num) hf₂
  have hts_f₂ : TauCeti.taylorSeries f₂ 0 = PowerSeries.orderedBellMomentEgf ℂ := by
    have ha_sub : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp z - 1) 0 :=
      analyticAt_cexp.sub analyticAt_const
    have h0_ne : (2 : ℂ) - Complex.exp 0 ≠ 0 := by rw [Complex.exp_zero]; norm_num
    have ha_inv : AnalyticAt ℂ (fun z : ℂ ↦ (2 - Complex.exp z)⁻¹) 0 :=
      (analyticAt_const.sub analyticAt_cexp).inv h0_ne
    have hts_sub : TauCeti.taylorSeries (fun z : ℂ ↦ Complex.exp z - 1) 0 =
        PowerSeries.exp ℂ - 1 := by
      have heq : (fun z : ℂ ↦ Complex.exp z - 1) = Complex.exp + fun _ ↦ (-1 : ℂ) := by
        ext z
        simp only [Pi.add_apply]
        ring
      rw [heq, TauCeti.taylorSeries_add analyticAt_cexp analyticAt_const,
        taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_neg, map_one,
        sub_eq_add_neg]
    dsimp [f₂]
    rw [TauCeti.taylorSeries_mul ha_sub (ha_inv.pow 2), TauCeti.taylorSeries_pow ha_inv 2,
      hts_sub, taylorSeries_two_sub_cexp_inv, ← PowerSeries.orderedBellMomentEgf_eq]
  have hreal_egf :
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) /
          (n.factorial : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (4 * (Real.log 2) ^ (n + 2))) := by
    refine isEquivalent_real_of_complex ((hpole.congr_left ?_).congr_right ?_)
    · refine Eventually.of_forall fun n ↦ ?_
      dsimp only
      rw [hts_f₂, PowerSeries.coeff_orderedBellMomentEgf, eq_ratCast]
      push_cast
      rfl
    · refine Eventually.of_forall fun n ↦ ?_
      dsimp only [L]
      rw [hq₂L]
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      push_cast
      rw [show n + 2 = (1 + 1) + n by omega, pow_add, inv_eq_one_div]
      ring
  have hmul := hreal_egf.mul (IsEquivalent.refl (u := fun n : ℕ ↦ (n.factorial : ℝ)))
  refine (hmul.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [Pi.mul_apply]
    exact div_mul_cancel₀ _ hfac
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [Pi.mul_apply]
    ring

/-- **Mean block-count asymptotic for ordered set partitions**: as $n \to \infty$,
$\frac{\sum_{k=0}^{n} k \cdot k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}}{\mathrm{orderedBell}(n)} \sim
\frac{n}{2 \log 2}$. -/
theorem isEquivalent_sum_mul_factorial_mul_stirlingSecond_div_orderedBell :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) /
        (Nat.orderedBell n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (2 * Real.log 2)) := by
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine (isEquivalent_sum_mul_factorial_mul_stirlingSecond.div
    isEquivalent_orderedBell).congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : (Real.log 2) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hlog_ne
  rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
  field_simp [hfac_ne, hpow_ne, hlog_ne]
  ring

/-- Normalized mean block-count limit:
$\lim_{n \to \infty} \frac{\sum_{k=0}^{n} k \cdot k!\,
\genfrac{\{}{\}}{0pt}{}{n}{k}}{\mathrm{orderedBell}(n) \cdot n} = \frac{1}{2 \log 2}$. -/
theorem tendsto_sum_mul_factorial_mul_stirlingSecond_div_orderedBell_mul :
    Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) /
          ((Nat.orderedBell n : ℝ) * (n : ℝ)))
      atTop (𝓝 (1 / (2 * Real.log 2))) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim1 : Tendsto
      (fun n : ℕ ↦
        ((∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) /
          (Nat.orderedBell n : ℝ)) / ((n : ℝ) / (2 * Real.log 2)))
      atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp
      isEquivalent_sum_mul_factorial_mul_stirlingSecond_div_orderedBell
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    positivity
  have hmul := hlim1.mul_const (1 / (2 * Real.log 2))
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hlog_ne : Real.log 2 ≠ 0 := hlog.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hob_ne : (Nat.orderedBell n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.orderedBell_pos n).ne'
  field_simp [hlog_ne, hn_ne, hob_ne]

end Nat

/-! ### 4. Boundary divergence and non-vacuity witnesses -/

namespace Real

/-- **Sharpness of the convergence radius $\log 2$**: at the critical point $t = \log 2$, the
ordered Bell exponential generating series
$\sum_{n=0}^{\infty} \mathrm{orderedBell}(n) \frac{(\log 2)^n}{n!}$ diverges. -/
theorem not_summable_orderedBell_div_factorial_log_two :
    ¬Summable (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * (Real.log 2) ^ n / (n.factorial : ℝ)) := by
  intro hsum
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := hlog.ne'
  have htend_zero := hsum.tendsto_atTop_zero
  have htend_pos : Tendsto
      (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * (Real.log 2) ^ n / (n.factorial : ℝ))
      atTop (𝓝 (1 / (2 * Real.log 2))) := by
    have hmul := Nat.tendsto_orderedBell_div.mul_const (1 / (2 * Real.log 2))
    rw [one_mul] at hmul
    refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow_ne : (Real.log 2) ^ n ≠ 0 := pow_ne_zero n hlog_ne
    rw [pow_succ]
    field_simp [hfac_ne, hpow_ne, hlog_ne]
  have heq : (0 : ℝ) = 1 / (2 * Real.log 2) := tendsto_nhds_unique htend_zero htend_pos
  linarith [show (0 : ℝ) < 1 / (2 * Real.log 2) by positivity]

end Real

namespace Nat

/-- Non-vacuity and sharpness witness for ordered Bell generating series and first moments:
verifies nontriviality of `ℚ⟦X⟧`, distinctness of `orderedBellEgf ℚ` and `orderedBellMomentEgf ℚ`,
exact first-moment evaluations $0, 1, 5, 31$ at $n = 0, 1, 2, 3$, interior convergence at
$t = 1 / 2 < \log 2$, and boundary divergence at $t = \log 2$. -/
theorem orderedBellAsymptotics_witness :
    Nontrivial ℚ⟦X⟧ ∧
      PowerSeries.orderedBellEgf ℚ ≠ PowerSeries.orderedBellMomentEgf ℚ ∧
      (∑ k ∈ Finset.range 1, k * k.factorial * (0 : ℕ).stirlingSecond k) = 0 ∧
      (∑ k ∈ Finset.range 2, k * k.factorial * (1 : ℕ).stirlingSecond k) = 1 ∧
      (∑ k ∈ Finset.range 3, k * k.factorial * (2 : ℕ).stirlingSecond k) = 5 ∧
      (∑ k ∈ Finset.range 4, k * k.factorial * (3 : ℕ).stirlingSecond k) = 31 ∧
      Summable (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) ∧
      ¬Summable (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * (Real.log 2) ^ n / (n.factorial : ℝ)) := by
  have hne : PowerSeries.orderedBellEgf ℚ ≠ PowerSeries.orderedBellMomentEgf ℚ := by
    intro heq
    have hc := congrArg PowerSeries.constantCoeff heq
    simp at hc
  have hhalf : |(1 / 2 : ℝ)| < Real.log 2 := by
    rw [abs_of_pos (by positivity)]
    linarith [Real.log_two_gt_d9]
  refine ⟨inferInstance, hne, by decide, by decide, by decide, by decide,
    (Real.hasSum_orderedBell_div_factorial hhalf).summable,
    Real.not_summable_orderedBell_div_factorial_log_two⟩

end Nat

end SingularityAsymptotics
