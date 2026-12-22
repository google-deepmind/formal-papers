module

public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Analytic, Integral, and Rounding Representations of Derangements

This module develops the analytic theory of the subfactorial sequence $d_n$ (`numDerangements n`,
OEIS A000166), connecting it to Euler's Gamma integral, Hassani's integral representations on
$(-1, \infty)$ and $[-1, 0]$, unit-interval remainder integrals, and nearest-integer, floor, and
fractional-part formulas for $n! / e$:

1. **Basic subfactorial lemmas**: We record $d_2 = 1$, strict positivity $0 < d_n$ for all
   $n \ge 2$, and the integer first-order difference identity $d_{n+1} - d_n = n d_n + (-1)^{n+1}$.
2. **Integrability and Euler--Hassani integral representations**: We establish integrability of
   $t \mapsto e^{-t} t^n$ on every half-line $(a, \infty)$ and compact interval $[a, b]$, recover
   Euler's factorial integral $\int_0^\infty e^{-t} t^n\,dt = n!$ via `Real.Gamma`, prove the
   integration-by-parts recurrence on $(-1, \infty)$, deduce Hassani's integral representation
   $\int_{-1}^\infty e^{-t} t^n\,dt = e \cdot d_n$ and the complementary integral
   $\int_{-1}^0 e^{-t} t^n\,dt = e \cdot d_n - n!$.
3. **Unit-interval remainder integrals and strict approximation bounds**: We bound the strictly
   decreasing sequence $I_n = \int_0^1 e^t t^n\,dt$ by $1 / (n + 1) < I_n < e / (n + 1)$, compute
   $I_1 = 1$ and $I_2 = e - 2$, relate $n! / e - d_n$ to both $\int_{-1}^0 e^{-t} t^n\,dt$ and
   $I_n$, and deduce $|n! / e - d_n| < 1 / (n + 1)$ (hence $< 1 / 2$ for $n \ge 1$).
4. **Rounding, floor, and fractional-part identities**: Using Mathlib's canonical `round`, we prove
   that for every $n \ge 1$,
   \[
     d_n = \mathrm{round}(n! / e) = \lfloor n! / e + 1 / 2 \rfloor = \lfloor (n! + 1) / e \rfloor,
   \]
   along with the unshifted floor and fractional-part identities valid for all $n \in \mathbb{N}$,
   parity specializations of $\int_{-1}^0 e^{-t} t^n\,dt$, and explicit $n = 0$ sharpness
   counterexamples showing that the $n \ge 1$ rounding and shifted-floor identities fail at $n = 0$.

## Main declarations

- `Nat.numDerangements_two`, `Nat.numDerangements_pos_of_two_le`,
  `Nat.numDerangements_add_one_sub_self`: basic subfactorial evaluation, positivity for $n \ge 2$,
  and integer first-order difference identity.
- `Nat.integrableOn_exp_neg_mul_pow_Ioi`, `Nat.intervalIntegrable_exp_neg_mul_pow`,
  `Nat.integral_exp_neg_mul_pow_Ioi_zero`, `Nat.integral_exp_neg_mul_pow_succ_Ioi_neg_one`,
  `Nat.integral_exp_neg_mul_pow_mul_sub_Ioi_neg_one`, `Nat.integral_exp_neg_mul_pow_Ioi_neg_one`,
  `Nat.integral_exp_neg_mul_pow_neg_one_zero`: integrability and Euler--Hassani integral
  representations of $n!$, $e \cdot d_n$, and $e \cdot d_n - n!$.
- `Nat.one_div_succ_lt_integral_exp_mul_pow_zero_one`,
  `Nat.integral_exp_mul_pow_zero_one_lt_exp_div_succ`,
  `Nat.strictAnti_integral_exp_mul_pow_zero_one`, `Nat.integral_exp_mul_pow_one_zero_one`,
  `Nat.integral_exp_mul_pow_two_zero_one`, `Nat.factorial_div_exp_sub_numDerangements_eq_integral`,
  `Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral`,
  `Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ`,
  `Nat.abs_factorial_div_exp_sub_numDerangements_lt_half`: unit-interval remainder integrals and
  strict approximation bounds for $n! / e - d_n$.
- `Nat.round_factorial_div_exp_eq_numDerangements`,
  `Nat.floor_factorial_div_exp_add_half_eq_numDerangements`,
  `Nat.floor_factorial_add_one_div_exp_eq_numDerangements`,
  `Nat.floor_factorial_div_exp_eq_numDerangements`,
  `Nat.cast_floor_factorial_div_exp_eq_numDerangements`, `Nat.fract_factorial_div_exp_eq`,
  `Nat.exp_mul_floor_factorial_add_one_div_exp_eq_integral_Ioi_neg_one`,
  `Nat.integral_exp_neg_mul_pow_neg_one_zero_eq_exp_mul_sub_fract`,
  `Nat.integral_exp_neg_mul_pow_neg_one_zero_of_odd`,
  `Nat.integral_exp_neg_mul_pow_neg_one_zero_of_even`,
  `Nat.floor_factorial_div_exp_eq_integral_add`: nearest-integer, floor, and fractional-part
  identities for $d_n$ and $n! / e$.
- `Nat.round_factorial_zero_div_exp_eq_zero`,
  `Nat.round_factorial_zero_div_exp_ne_numDerangements`,
  `Nat.floor_factorial_zero_add_one_div_exp_eq_zero`,
  `Nat.floor_factorial_zero_add_one_div_exp_ne_numDerangements`,
  `Nat.exp_mul_floor_factorial_zero_add_one_div_exp_ne_integral`: sharpness witnesses at $n = 0$.

## References

* Hossein Teimoori Faal, *On Gosper-Karaji algebraic Identities*, arXiv:2212.10979 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Nat

/-! ### Basic subfactorial lemmas -/

/-- The second subfactorial equals $1$. -/
@[simp, grind =]
theorem numDerangements_two : numDerangements 2 = 1 :=
  rfl

/-- Every subfactorial $d_n$ with $n \ge 2$ is strictly positive. -/
theorem numDerangements_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < numDerangements n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 1) + 2 from rfl, numDerangements_add_two]
    have hih : 0 < numDerangements (k + 2) := ih
    positivity

/-- First-order difference identity $d_{n+1} - d_n = n d_n + (-1)^{n+1}$ in $\mathbb{Z}$. -/
theorem numDerangements_add_one_sub_self (n : ℕ) :
    (numDerangements (n + 1) : ℤ) - (numDerangements n : ℤ) =
      (n : ℤ) * (numDerangements n : ℤ) + (-1 : ℤ) ^ (n + 1) := by
  rw [numDerangements_succ, pow_succ]
  ring

/-! ### Integrability and Euler--Hassani integral representations -/

/-- The function $t \mapsto e^{-t} t^n$ is Lebesgue-integrable on every half-line $(a, \infty)$. -/
theorem integrableOn_exp_neg_mul_pow_Ioi (n : ℕ) (a : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ n) (Set.Ioi a)
      MeasureTheory.volume := by
  refine integrable_of_isBigO_exp_neg (b := (1 : ℝ) / 2) (by norm_num)
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t) * t ^ n).continuousOn ?_
  have hlim : Tendsto
      (fun t : ℝ ↦ (Real.exp (-t) * t ^ n) / Real.exp (-((1 : ℝ) / 2) * t)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ (t / 2) ^ n * Real.exp (-(t / 2))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hmul : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ n * ((t / 2) ^ n * Real.exp (-(t / 2))))
        atTop (𝓝 ((2 : ℝ) ^ n * 0)) := hsub.const_mul _
    rw [mul_zero] at hmul
    refine hmul.congr fun t ↦ ?_
    have hdiv : (2 : ℝ) ^ n * (t / 2) ^ n = t ^ n := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : Real.exp (-(t / 2)) = Real.exp (-t) / Real.exp (-((1 : ℝ) / 2) * t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← mul_assoc, hdiv, hexp]
    ring
  exact (Asymptotics.isLittleO_iff_tendsto fun t ht ↦
    ((Real.exp_pos _).ne' ht).elim).mpr hlim |>.isBigO

/-- The function $t \mapsto e^{-t} t^n$ is interval-integrable on every interval $[a, b]$. -/
theorem intervalIntegrable_exp_neg_mul_pow (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t) * t ^ n) MeasureTheory.volume a b :=
  (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t) * t ^ n).intervalIntegrable a b

/-- Euler's integral representation of the factorial:
$\int_0^\infty e^{-t} t^n\,dt = n!$. -/
theorem integral_exp_neg_mul_pow_Ioi_zero (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ n = (n.factorial : ℝ) := by
  have hγ := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hfac := Real.Gamma_nat_eq_factorial n
  simpa [Real.rpow_natCast] using hγ.symm.trans hfac

/-- Integration-by-parts recurrence for $\int_{-1}^\infty e^{-t} t^n\,dt$. -/
theorem integral_exp_neg_mul_pow_succ_Ioi_neg_one (n : ℕ) :
    ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) * (∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n) +
        (-1 : ℝ) ^ (n + 1) * Real.exp 1 := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-t) * t ^ (n + 1))
  let f' : ℝ → ℝ := fun t ↦
    Real.exp (-t) * t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (Real.exp (-t) * t ^ n)
  have hderiv : ∀ t ∈ Set.Ici (-1 : ℝ), HasDerivAt F (f' t) t := by
    intro t _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
      simpa using hasDerivAt_pow (n + 1) t
    have hprod := (hexp.mul hpow).neg
    convert hprod using 1
    simp only [f']
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (n + 1)) (Set.Ioi (-1 : ℝ)) volume :=
    integrableOn_exp_neg_mul_pow_Ioi (n + 1) (-1)
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (Real.exp (-t) * t ^ n)) (Set.Ioi (-1 : ℝ)) volume :=
    (integrableOn_exp_neg_mul_pow_Ioi n (-1)).const_mul _
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).neg
    rw [neg_zero] at h0
    exact h0.congr fun t ↦ by simp only [F, mul_comm]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) hlim
  have hsub : ∫ t in Set.Ioi (-1 : ℝ), f' t =
      (∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * (∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n) := by
    rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
  rw [hsub] at hftc
  have hF : 0 - F (-1 : ℝ) = (-1 : ℝ) ^ (n + 1) * Real.exp 1 := by
    simp only [F, zero_sub, neg_neg, mul_comm]
  linarith

/-- Moment-shift integral identity
$\int_{-1}^\infty e^{-t} t^{n+1}(t - (n + 2))\,dt = (-1)^n e$. -/
theorem integral_exp_neg_mul_pow_mul_sub_Ioi_neg_one (n : ℕ) :
    ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ (n + 1) * (t - ((n + 2 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ n * Real.exp 1 := by
  have heq : (fun t : ℝ ↦ Real.exp (-t) * t ^ (n + 1) * (t - ((n + 2 : ℕ) : ℝ))) =
      fun t : ℝ ↦
        Real.exp (-t) * t ^ (n + 2) - ((n + 2 : ℕ) : ℝ) * (Real.exp (-t) * t ^ (n + 1)) := by
    funext t
    rw [pow_succ]
    ring
  rw [heq, MeasureTheory.integral_sub (integrableOn_exp_neg_mul_pow_Ioi (n + 2) (-1))
    ((integrableOn_exp_neg_mul_pow_Ioi (n + 1) (-1)).const_mul _),
    MeasureTheory.integral_const_mul, integral_exp_neg_mul_pow_succ_Ioi_neg_one (n + 1)]
  rw [add_sub_cancel_left, pow_succ, pow_succ]
  ring

/-- Hassani's improper integral representation of subfactorials:
$\int_{-1}^\infty e^{-t} t^n\,dt = e \cdot d_n$. -/
theorem integral_exp_neg_mul_pow_Ioi_neg_one (n : ℕ) :
    ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n = Real.exp 1 * (numDerangements n : ℝ) := by
  induction n with
  | zero =>
    have hderiv : ∀ t ∈ Set.Ici (-1 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t) * t ^ 0) t := by
      intro t _
      have h : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (-(Real.exp (-t) * -1)) t :=
        ((hasDerivAt_id t).neg.exp).neg
      convert h using 1
      ring
    have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).neg
      simpa using h0
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_neg_mul_pow_Ioi 0 (-1)) hlim
    simpa using hftc
  | succ n ih =>
    rw [integral_exp_neg_mul_pow_succ_Ioi_neg_one, ih]
    have hrec : (numDerangements (n + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (numDerangements n : ℝ) + (-1 : ℝ) ^ (n + 1) := by
      have hz := numDerangements_succ n
      have hr : ((numDerangements (n + 1) : ℤ) : ℝ) =
          (((n + 1 : ℤ) * (numDerangements n : ℤ) - (-1 : ℤ) ^ n : ℤ) : ℝ) := by
        exact_mod_cast hz
      push_cast at hr ⊢
      rw [hr, pow_succ]
      ring
    rw [hrec]
    ring

/-- Complementary interval integral representation:
$\int_{-1}^0 e^{-t} t^n\,dt = e \cdot d_n - n!$. -/
theorem integral_exp_neg_mul_pow_neg_one_zero (n : ℕ) :
    ∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n =
      Real.exp 1 * (numDerangements n : ℝ) - (n.factorial : ℝ) := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_mul_pow_Ioi n (-1))
    (by norm_num : (-1 : ℝ) ≤ 0), integral_exp_neg_mul_pow_Ioi_neg_one,
    integral_exp_neg_mul_pow_Ioi_zero]

/-! ### Unit-interval remainder integrals and strict approximation bounds -/

/-- Lower bound $1 / (n + 1) < \int_0^1 e^t t^n\,dt$ for all $n \in \mathbb{N}$. -/
theorem one_div_succ_lt_integral_exp_mul_pow_zero_one (n : ℕ) :
    1 / ((n + 1 : ℕ) : ℝ) < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n := by
  have hpow : ∫ t in (0 : ℝ)..1, t ^ n = 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [integral_pow]
    simp
  rw [← hpow]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (by fun_prop) (by fun_prop) ?_ ?_
  · intro t ht
    have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht.1.le
    have h2 : (0 : ℝ) ≤ t ^ n := pow_nonneg ht.1.le n
    nlinarith
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h1 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    nlinarith

/-- Upper bound $\int_0^1 e^t t^n\,dt < e / (n + 1)$ for all $n \in \mathbb{N}$. -/
theorem integral_exp_mul_pow_zero_one_lt_exp_div_succ (n : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) < Real.exp 1 / ((n + 1 : ℕ) : ℝ) := by
  have hpow : ∫ t in (0 : ℝ)..1, Real.exp 1 * t ^ n = Real.exp 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  rw [← hpow]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (by fun_prop) (by fun_prop) ?_ ?_
  · intro t ht
    have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    have h2 : (0 : ℝ) ≤ t ^ n := pow_nonneg ht.1.le n
    exact mul_le_mul_of_nonneg_right h1 h2
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h1 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    exact mul_lt_mul_of_pos_right h1 h2

/-- The unit-interval remainder integrals $n \mapsto \int_0^1 e^t t^n\,dt$ are strictly
decreasing. -/
theorem strictAnti_integral_exp_mul_pow_zero_one :
    StrictAnti fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n := by
  intro m n hmn
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (by fun_prop) (by fun_prop) ?_ ?_
  · intro t ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2 hmn.le)
      (Real.exp_pos t).le
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn) (Real.exp_pos _)

/-- Exact evaluation $\int_0^1 e^t t^1\,dt = 1$. -/
theorem integral_exp_mul_pow_one_zero_one :
    ∫ t in (0 : ℝ)..1, Real.exp t * t ^ 1 = 1 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1) * Real.exp x) (Real.exp t * t ^ 1) t := by
    intro t _
    have h : HasDerivAt (fun x : ℝ ↦ (x - 1) * Real.exp x)
        (1 * Real.exp t + (t - 1) * Real.exp t) t :=
      ((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp t * t ^ 1).intervalIntegrable 0 1)]
  norm_num

/-- Exact evaluation $\int_0^1 e^t t^2\,dt = e - 2$. -/
theorem integral_exp_mul_pow_two_zero_one :
    ∫ t in (0 : ℝ)..1, Real.exp t * t ^ 2 = Real.exp 1 - 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 2 * x + 2) * Real.exp x) (Real.exp t * t ^ 2) t := by
    intro t _
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * x + 2) (2 * t - 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa using (h1.sub h2).add_const (2 : ℝ)
    convert hpoly.mul (Real.hasDerivAt_exp t) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp t * t ^ 2).intervalIntegrable 0 1)]
  norm_num

/-- Integral remainder formula $n! / e - d_n = -(1 / e) \int_{-1}^0 e^{-t} t^n\,dt$. -/
theorem factorial_div_exp_sub_numDerangements_eq_integral (n : ℕ) :
    (n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ) =
      -(1 / Real.exp 1) * (∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n) := by
  rw [integral_exp_neg_mul_pow_neg_one_zero]
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp
  ring

/-- Unit-interval integral remainder formula
$n! / e - d_n = ((-1)^{n+1} / e) \int_0^1 e^t t^n\,dt$. -/
theorem factorial_div_exp_sub_numDerangements_eq_pow_mul_integral (n : ℕ) :
    (n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ) =
      (-1 : ℝ) ^ (n + 1) / Real.exp 1 * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) := by
  rw [factorial_div_exp_sub_numDerangements_eq_integral]
  have hcomp : ∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n =
      (-1 : ℝ) ^ n * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ Real.exp (-t) * t ^ n) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, neg_neg] at hneg
    rw [← hneg, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [neg_pow]
    ring
  rw [hcomp, pow_succ]
  ring

/-- Strict approximation bound $|n! / e - d_n| < 1 / (n + 1)$ for every $n \in \mathbb{N}$. -/
theorem abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ (n : ℕ) :
    |(n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ)| < 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [factorial_div_exp_sub_numDerangements_eq_pow_mul_integral]
  have hpos : 0 < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n :=
    lt_trans (by positivity) (one_div_succ_lt_integral_exp_mul_pow_zero_one n)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos he, abs_of_pos hpos]
  calc
    1 / Real.exp 1 * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n)
        < 1 / Real.exp 1 * (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) := by
      exact mul_lt_mul_of_pos_left (integral_exp_mul_pow_zero_one_lt_exp_div_succ n)
        (by positivity)
    _ = 1 / ((n + 1 : ℕ) : ℝ) := by
      field_simp

/-- Half-unit approximation bound $|n! / e - d_n| < 1 / 2$ for every $n \ge 1$. -/
theorem abs_factorial_div_exp_sub_numDerangements_lt_half {n : ℕ} (hn : 1 ≤ n) :
    |(n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ)| < 1 / 2 := by
  refine lt_of_lt_of_le (abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ n) ?_
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ hn
  exact one_div_le_one_div_of_le (by norm_num) h2

/-! ### Rounding, floor, and fractional-part identities -/

/-- Nearest-integer representation $d_n = \mathrm{round}(n! / e)$ for every $n \ge 1$. -/
theorem round_factorial_div_exp_eq_numDerangements {n : ℕ} (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) / Real.exp 1) = (numDerangements n : ℤ) := by
  rw [round_eq_iff]
  have h := abs_sub_lt_iff.mp (abs_factorial_div_exp_sub_numDerangements_lt_half hn)
  push_cast
  constructor <;> linarith

/-- Half-shifted floor representation $d_n = \lfloor n! / e + 1 / 2 \rfloor$ for every $n \ge 1$. -/
theorem floor_factorial_div_exp_add_half_eq_numDerangements {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n.factorial : ℝ) / Real.exp 1 + 1 / 2⌋ = (numDerangements n : ℤ) := by
  rw [← round_eq, round_factorial_div_exp_eq_numDerangements hn]

/-- Shifted-floor representation $d_n = \lfloor (n! + 1) / e \rfloor$ for every $n \ge 1$. -/
theorem floor_factorial_add_one_div_exp_eq_numDerangements {n : ℕ} (hn : 1 ≤ n) :
    ⌊((n.factorial : ℝ) + 1) / Real.exp 1⌋ = (numDerangements n : ℤ) := by
  rw [Int.floor_eq_iff]
  push_cast
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hhalf : 1 / Real.exp 1 < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) he2
  have hI_le : (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) ≤ 1 :=
    calc
      ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n
          ≤ ∫ t in (0 : ℝ)..1, Real.exp t * t ^ 1 :=
        strictAnti_integral_exp_mul_pow_zero_one.antitone hn
      _ = 1 := integral_exp_mul_pow_one_zero_one
  have hI_pos : 0 < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n :=
    lt_trans (by positivity) (one_div_succ_lt_integral_exp_mul_pow_zero_one n)
  have hdiff_abs : |(n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ)| ≤ 1 / Real.exp 1 := by
    rw [factorial_div_exp_sub_numDerangements_eq_pow_mul_integral, abs_mul, abs_div, abs_pow,
      abs_neg, abs_one, one_pow, abs_of_pos hepos, abs_of_pos hI_pos]
    calc
      1 / Real.exp 1 * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n)
          ≤ 1 / Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ = 1 / Real.exp 1 := mul_one _
  have hlo := (abs_le.mp hdiff_abs).1
  have hhi := (abs_sub_lt_iff.mp (abs_factorial_div_exp_sub_numDerangements_lt_half hn)).1
  rw [add_div]
  constructor <;> linarith

/-- Unshifted floor identity
$\lfloor n! / e \rfloor = d_n - (1 + (-1)^n) / 2$ for every $n \in \mathbb{N}$. -/
theorem floor_factorial_div_exp_eq_numDerangements (n : ℕ) :
    ⌊(n.factorial : ℝ) / Real.exp 1⌋ = (numDerangements n : ℤ) - (1 + (-1 : ℤ) ^ n) / 2 := by
  have hI_pos : 0 < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n :=
    lt_trans (by positivity) (one_div_succ_lt_integral_exp_mul_pow_zero_one n)
  have hI_lt : (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) / Real.exp 1 < 1 := by
    have h1 := integral_exp_mul_pow_zero_one_lt_exp_div_succ n
    have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    have h3 : Real.exp 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.exp 1 :=
      _root_.div_le_self (Real.exp_pos 1).le h2
    exact (div_lt_one (Real.exp_pos 1)).mpr (lt_of_lt_of_le h1 h3)
  have hdiv_pos : 0 < (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) / Real.exp 1 :=
    _root_.div_pos hI_pos (Real.exp_pos 1)
  have hrem := factorial_div_exp_sub_numDerangements_eq_pow_mul_integral n
  rcases Nat.even_or_odd n with hn | hn
  · have hpow_int : (-1 : ℤ) ^ n = 1 := hn.neg_one_pow
    have hpow_real : (-1 : ℝ) ^ (n + 1) = -1 := by rw [pow_succ, hn.neg_one_pow]; norm_num
    rw [hpow_int, show (1 + 1 : ℤ) / 2 = 1 by norm_num, Int.floor_eq_iff]
    rw [hpow_real] at hrem
    have hrem' : (n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ) =
        -((∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) / Real.exp 1) := by
      rw [hrem]; ring
    push_cast
    constructor <;> linarith
  · have hpow_int : (-1 : ℤ) ^ n = -1 := hn.neg_one_pow
    have hpow_real : (-1 : ℝ) ^ (n + 1) = 1 := by rw [pow_succ, hn.neg_one_pow]; norm_num
    rw [hpow_int, show (1 + -1 : ℤ) / 2 = 0 by norm_num, sub_zero, Int.floor_eq_iff]
    rw [hpow_real] at hrem
    have hrem' : (n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ) =
        (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) / Real.exp 1 := by
      rw [hrem]; ring
    push_cast
    constructor <;> linarith

/-- Real-cast version of the unshifted floor identity for $n! / e$. -/
theorem cast_floor_factorial_div_exp_eq_numDerangements (n : ℕ) :
    (⌊(n.factorial : ℝ) / Real.exp 1⌋ : ℝ) =
      (numDerangements n : ℝ) - (1 + (-1 : ℝ) ^ n) / 2 := by
  rw [floor_factorial_div_exp_eq_numDerangements]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, hn.neg_one_pow]
    norm_num
  · rw [hn.neg_one_pow, hn.neg_one_pow]
    norm_num

/-- Fractional-part identity for $n! / e$ in terms of $n! / e - d_n$. -/
theorem fract_factorial_div_exp_eq (n : ℕ) :
    Int.fract ((n.factorial : ℝ) / Real.exp 1) =
      (1 + (-1 : ℝ) ^ n) / 2 + ((n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ)) := by
  rw [Int.fract, cast_floor_factorial_div_exp_eq_numDerangements]
  ring

/-- Shifted-floor form of Hassani's integral identity for every $n \ge 1$. -/
theorem exp_mul_floor_factorial_add_one_div_exp_eq_integral_Ioi_neg_one {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 * (⌊((n.factorial : ℝ) + 1) / Real.exp 1⌋ : ℝ) =
      ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n := by
  rw [floor_factorial_add_one_div_exp_eq_numDerangements hn, Int.cast_natCast,
    integral_exp_neg_mul_pow_Ioi_neg_one]

/-- Integral on $[-1, 0]$ expressed via the fractional part of $n! / e$. -/
theorem integral_exp_neg_mul_pow_neg_one_zero_eq_exp_mul_sub_fract (n : ℕ) :
    ∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n =
      Real.exp 1 * ((1 + (-1 : ℝ) ^ n) / 2 - Int.fract ((n.factorial : ℝ) / Real.exp 1)) := by
  rw [fract_factorial_div_exp_eq, integral_exp_neg_mul_pow_neg_one_zero]
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp
  ring

/-- Odd-$n$ specialization of the $[-1, 0]$ integral in terms of $\mathrm{fract}(n! / e)$. -/
theorem integral_exp_neg_mul_pow_neg_one_zero_of_odd {n : ℕ} (hn : Odd n) :
    ∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n =
      -Real.exp 1 * Int.fract ((n.factorial : ℝ) / Real.exp 1) := by
  rw [integral_exp_neg_mul_pow_neg_one_zero_eq_exp_mul_sub_fract, hn.neg_one_pow]
  ring

/-- Even-$n$ specialization of the $[-1, 0]$ integral in terms of $\mathrm{fract}(n! / e)$. -/
theorem integral_exp_neg_mul_pow_neg_one_zero_of_even {n : ℕ} (hn : Even n) :
    ∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n =
      Real.exp 1 - Real.exp 1 * Int.fract ((n.factorial : ℝ) / Real.exp 1) := by
  rw [integral_exp_neg_mul_pow_neg_one_zero_eq_exp_mul_sub_fract, hn.neg_one_pow]
  ring

/-- Floor identity expressing $\lfloor n! / e \rfloor$ via $\int_{-1}^0 e^{-t} t^n\,dt$. -/
theorem floor_factorial_div_exp_eq_integral_add (n : ℕ) :
    (⌊(n.factorial : ℝ) / Real.exp 1⌋ : ℝ) =
      (1 / Real.exp 1) * (∫ t in (-1 : ℝ)..0, Real.exp (-t) * t ^ n) +
        (n.factorial : ℝ) / Real.exp 1 - (1 + (-1 : ℝ) ^ n) / 2 := by
  rw [cast_floor_factorial_div_exp_eq_numDerangements, integral_exp_neg_mul_pow_neg_one_zero]
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp
  ring

/-! ### Sharpness witnesses at `n = 0` -/

/-- At $n = 0$, $\mathrm{round}(0! / e) = 0$. -/
theorem round_factorial_zero_div_exp_eq_zero :
    round ((Nat.factorial 0 : ℝ) / Real.exp 1) = 0 := by
  rw [round_eq_zero_iff]
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpos : 0 < 1 / Real.exp 1 := one_div_pos.mpr (Real.exp_pos 1)
  have hlt : 1 / Real.exp 1 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) he2
  simp only [Nat.factorial_zero, Nat.cast_one, Set.mem_Ico]
  constructor <;> linarith

/-- Sharpness witness: $\mathrm{round}(0! / e) \neq d_0$. -/
theorem round_factorial_zero_div_exp_ne_numDerangements :
    round ((Nat.factorial 0 : ℝ) / Real.exp 1) ≠ (numDerangements 0 : ℤ) := by
  rw [round_factorial_zero_div_exp_eq_zero]
  simp

/-- At $n = 0$, $\lfloor (0! + 1) / e \rfloor = 0$. -/
theorem floor_factorial_zero_add_one_div_exp_eq_zero :
    ⌊((Nat.factorial 0 : ℝ) + 1) / Real.exp 1⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  simp only [Nat.factorial_zero, Nat.cast_one, Set.mem_Ico]
  refine ⟨by positivity, (div_lt_one hepos).mpr ?_⟩
  linarith

/-- Sharpness witness: $\lfloor (0! + 1) / e \rfloor \neq d_0$. -/
theorem floor_factorial_zero_add_one_div_exp_ne_numDerangements :
    ⌊((Nat.factorial 0 : ℝ) + 1) / Real.exp 1⌋ ≠ (numDerangements 0 : ℤ) := by
  rw [floor_factorial_zero_add_one_div_exp_eq_zero]
  simp

/-- Sharpness witness: $e \lfloor (0! + 1) / e \rfloor \neq \int_{-1}^\infty e^{-t} t^0\,dt$. -/
theorem exp_mul_floor_factorial_zero_add_one_div_exp_ne_integral :
    Real.exp 1 * (⌊((Nat.factorial 0 : ℝ) + 1) / Real.exp 1⌋ : ℝ) ≠
      ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ 0 := by
  rw [floor_factorial_zero_add_one_div_exp_eq_zero, integral_exp_neg_mul_pow_Ioi_neg_one]
  simpa using (Real.exp_pos 1).ne

end Nat
