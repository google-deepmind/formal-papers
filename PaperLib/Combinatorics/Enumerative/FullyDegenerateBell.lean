module

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fully Degenerate Bell Polynomials and Degenerate Exponential Addition Laws

Algebraic, polynomial, formal power-series, bivariate `MvPowerSeries`, and real-analytic theory of
the fully degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$ and fully degenerate Bell
numbers $\mathrm{Bel}_{n,\lambda}$ introduced by Dolgy, Kim, Kim, and Kwon (2020), *Filomat*
34(2), 507--514.

## Main declarations

- `Combinatorics.fullyDegenerateBellPoly`, `Combinatorics.fullyDegenerateBellNum` and API lemmas:
  definition, polynomial lift `Polynomial.fullyDegenerateBell`, specializations at $n = 0, 1$,
  $\lambda = 0$, and $x = 0$, and `RingHom` naturality.
- `PowerSeries.one_add_C_mul_X_mul_derivative_degLog`, `PowerSeries.degExp_eq_exp_subst_degLog`,
  `PowerSeries.one_add_C_mul_X_mul_degExp_neg`, `PowerSeries.one_add_C_mul_X_pow_mul_degExp_neg`,
  `PowerSeries.degExp_subst_fullyDegenerateBellPoly`,
  `PowerSeries.degExp_subst_fullyDegenerateBellNum`: formal identities and exponential generating
  series over commutative $\mathbb{Q}$-algebras.
- `MvPowerSeries.subst_exp_add`, `MvPowerSeries.degLog_subst_add`,
  `MvPowerSeries.degExp_subst_add`: bivariate addition laws in $R\llbracket X_0, X_1 \rrbracket$.
- `Real.hasSum_degStirlingSecond_div_factorial`, `Real.hasSum_degStirlingSecond_add_div_factorial`,
  `Real.hasSum_fullyDegenerateBellPoly`, `Real.tsum_fullyDegenerateBellPoly`,
  `Real.tendsto_fullyDegenerateBellPoly_zero`, `Real.tendsto_fullyDegenerateBellNum_zero`:
  convergent real exponential generating functions and $\lambda \to 0$ limits.
- `Combinatorics.exists_fullyDegenerateBell_witness`: rational and real separation witnesses.

## References

* Taekyun Kim, Dae San Kim, *Spivey-type recurrence relation for fully degenerate Bell
  polynomials*, arXiv:2509.05761 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open Finset
open scoped Topology

section FullyDegenerateBell

variable {A : Type*} [CommRing A]

/-- The fully degenerate Bell polynomial
$\mathrm{Bel}_{n,\lambda}(x) = \sum_{k=0}^{n} S_{2,\lambda}(n, k)\, (1)_{k,\lambda}\, x^k$. -/
@[expose] def fullyDegenerateBellPoly (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1),
    degenerateStirlingSecond lam n k * degenerateDescFactorial lam 1 k * x ^ k

/-- Unfolding identity for `Combinatorics.fullyDegenerateBellPoly`. -/
theorem fullyDegenerateBellPoly_def (lam x : A) (n : ℕ) :
    fullyDegenerateBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * degenerateDescFactorial lam 1 k * x ^ k := rfl

/-- The fully degenerate Bell number $\mathrm{Bel}_{n,\lambda} = \mathrm{Bel}_{n,\lambda}(1)$. -/
@[expose] def fullyDegenerateBellNum (lam : A) (n : ℕ) : A := fullyDegenerateBellPoly lam 1 n

/-- Unfolding identity for `Combinatorics.fullyDegenerateBellNum`. -/
theorem fullyDegenerateBellNum_def (lam : A) (n : ℕ) :
    fullyDegenerateBellNum lam n = fullyDegenerateBellPoly lam 1 n := rfl

/-- Base evaluation $\mathrm{Bel}_{0,\lambda}(x) = 1$. -/
@[simp, grind =] theorem fullyDegenerateBellPoly_zero (lam x : A) :
    fullyDegenerateBellPoly lam x 0 = 1 := by simp [fullyDegenerateBellPoly_def]

/-- Linear evaluation $\mathrm{Bel}_{1,\lambda}(x) = x$. -/
@[simp, grind =] theorem fullyDegenerateBellPoly_one (lam x : A) :
    fullyDegenerateBellPoly lam x 1 = x := by
  simp [fullyDegenerateBellPoly_def, Finset.sum_range_succ]

/-- Classical specialization at $\lambda = 0$: $\mathrm{Bel}_{n,0}(x) = T_n(x)$. -/
@[simp, grind =] theorem fullyDegenerateBellPoly_zero_left (x : A) (n : ℕ) :
    fullyDegenerateBellPoly (0 : A) x n = touchardBellPoly n x := by
  rw [fullyDegenerateBellPoly_def, touchardBellPoly_def]; simp

/-- Classical Bell number specialization at $\lambda = 0$: $\mathrm{Bel}_{n,0} = B_n$. -/
@[simp, grind =] theorem fullyDegenerateBellNum_zero_left (n : ℕ) :
    fullyDegenerateBellNum (0 : A) n = (Nat.bell n : A) := by
  rw [fullyDegenerateBellNum_def, fullyDegenerateBellPoly_zero_left, touchardBellPoly_def]
  simp [Nat.bell_eq_sum_stirlingSecond]

/-- Constant-term evaluation at $x = 0$: $\mathrm{Bel}_{n,\lambda}(0) = \delta_{n,0}$. -/
@[simp, grind =] theorem fullyDegenerateBellPoly_zero_right (lam : A) (n : ℕ) :
    fullyDegenerateBellPoly lam (0 : A) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => rw [fullyDegenerateBellPoly_def, Finset.sum_range_succ']; simp

/-- Base evaluation $\mathrm{Bel}_{0,\lambda} = 1$. -/
@[simp] theorem fullyDegenerateBellNum_zero (lam : A) :
    fullyDegenerateBellNum lam 0 = 1 := by simp [fullyDegenerateBellNum_def]

/-- Linear evaluation $\mathrm{Bel}_{1,\lambda} = 1$. -/
@[simp] theorem fullyDegenerateBellNum_one (lam : A) :
    fullyDegenerateBellNum lam 1 = 1 := by simp [fullyDegenerateBellNum_def]

end FullyDegenerateBell

end Combinatorics

section PolynomialAndRingHom

open scoped Polynomial

variable (A : Type*) [CommRing A] in
/-- Polynomial lift $\mathrm{Bel}_{n,\lambda}(X) \in A[X]$. -/
@[expose] noncomputable def Polynomial.fullyDegenerateBell (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (degenerateStirlingSecond lam n k * degenerateDescFactorial lam 1 k) *
      Polynomial.X ^ k

/-- Evaluating `Polynomial.fullyDegenerateBell A lam n` at `x` yields
`Combinatorics.fullyDegenerateBellPoly lam x n`. -/
@[simp, grind =] theorem Polynomial.eval_fullyDegenerateBell {A : Type*} [CommRing A]
    (lam x : A) (n : ℕ) :
    (Polynomial.fullyDegenerateBell A lam n).eval x =
      Combinatorics.fullyDegenerateBellPoly lam x n := by
  simp [Polynomial.fullyDegenerateBell, Combinatorics.fullyDegenerateBellPoly_def,
    Polynomial.eval_finsetSum]

/-- Ring homomorphisms preserve `Combinatorics.fullyDegenerateBellPoly`. -/
theorem RingHom.map_fullyDegenerateBellPoly {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (lam x : A) (n : ℕ) :
    f (Combinatorics.fullyDegenerateBellPoly lam x n) =
      Combinatorics.fullyDegenerateBellPoly (f lam) (f x) n := by
  simp [Combinatorics.fullyDegenerateBellPoly_def, RingHom.map_degenerateStirlingSecond,
    RingHom.map_degenerateDescFactorial]

/-- Ring homomorphisms preserve `Combinatorics.fullyDegenerateBellNum`. -/
theorem RingHom.map_fullyDegenerateBellNum {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (lam : A) (n : ℕ) :
    f (Combinatorics.fullyDegenerateBellNum lam n) =
      Combinatorics.fullyDegenerateBellNum (f lam) n := by
  simpa [Combinatorics.fullyDegenerateBellNum_def] using
    RingHom.map_fullyDegenerateBellPoly f lam 1 n

end PolynomialAndRingHom

namespace PowerSeries

open Finset
open scoped PowerSeries

section DegExpIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Derivative relation $(1 + \lambda X) L_\lambda'(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem one_add_C_mul_X_mul_derivative_degLog (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degLog lam) = 1 := by
  ext n
  have hderiv : d⁄dX (PowerSeries.degLog lam) = PowerSeries.mk fun k ↦ (-lam) ^ k := by
    ext k; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_mk,
      show (k : R) + 1 = algebraMap ℚ R ((k : ℚ) + 1) by simp, mul_assoc, ← map_mul,
      one_div_mul_cancel (by positivity), map_one, mul_one]
  rw [hderiv, add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rw [pow_succ']; ring

private lemma one_add_C_mul_X_mul_derivative_degExp (lam x : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degExp lam x) =
      PowerSeries.C x * PowerSeries.degExp lam x := by
  ext n; rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_derivative,
    PowerSeries.coeff_degExp, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, Algebra.smul_def]
  | succ m =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degExp]
    simp only [Algebra.smul_def]
    have hfac : ((m + 1 : ℕ) + 1 : R) * algebraMap ℚ R ((m + 1 + 1).factorial : ℚ)⁻¹ =
        algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ := by
      rw [show ((m + 1 : ℕ) + 1 : R) = algebraMap ℚ R ((m + 1 + 1 : ℕ) : ℚ) by simp, ← map_mul]
      congr 1; rw [Nat.factorial_succ]; push_cast
      have hm1 : ((m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hm2 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hm1, hm2]
    rw [show algebraMap ℚ R ((m + 1 + 1).factorial : ℚ)⁻¹ *
          degenerateDescFactorial lam x (m + 1 + 1) * ((m + 1 : ℕ) + 1 : R) =
        algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * degenerateDescFactorial lam x (m + 1 + 1) by
          rw [mul_right_comm, mul_comm (algebraMap ℚ R _), hfac],
      degenerateDescFactorial_succ, Nat.cast_add_one]; ring

/-- Formal exponential identity $e_\lambda^x(X) = \exp(x L_\lambda(X))$. -/
theorem degExp_eq_exp_subst_degLog (lam x : R) :
    PowerSeries.degExp lam x =
      (PowerSeries.exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) := by
  let u : R⟦X⟧ := PowerSeries.C x * PowerSeries.degLog lam
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  let g : R⟦X⟧ := (PowerSeries.exp R).subst u
  have hg_deriv : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g = PowerSeries.C x * g := by
    have h1 : d⁄dX g = (PowerSeries.exp R).subst u * d⁄dX u := by
      simpa [g, PowerSeries.derivative_exp] using PowerSeries.derivative_subst
        (f := PowerSeries.exp R) (PowerSeries.HasSubst.of_constantCoeff_zero' hu0)
    calc (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g
        = PowerSeries.C x * g *
            ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degLog lam)) := by
          rw [h1, show d⁄dX u = PowerSeries.C x * d⁄dX (PowerSeries.degLog lam) by simp [u]]; ring
      _ = PowerSeries.C x * g := by rw [one_add_C_mul_X_mul_derivative_degLog, mul_one]
  let h : R⟦X⟧ := PowerSeries.degExp lam x - g
  have hh0 : PowerSeries.constantCoeff h = 0 := by
    have hg0 : PowerSeries.constantCoeff ((PowerSeries.exp R).subst u) = 1 := by
      change MvPowerSeries.constantCoeff (PowerSeries.subst u (PowerSeries.exp R)) = 1
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu0, PowerSeries.constantCoeff_exp,
        map_one]
    dsimp only [h, g]; rw [map_sub, PowerSeries.constantCoeff_degExp, hg0, sub_self]
  have hh_deriv : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX h = PowerSeries.C x * h := by
    simp only [h, map_sub, mul_sub]; rw [one_add_C_mul_X_mul_derivative_degExp, hg_deriv]
  have hh_zero : ∀ n : ℕ, PowerSeries.coeff n h = 0 := by
    intro n; induction n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hh0
    | succ m ih =>
      have hc := congrArg (PowerSeries.coeff m) hh_deriv
      rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
        show PowerSeries.coeff m (PowerSeries.C x * h) = x * PowerSeries.coeff m h from
          PowerSeries.coeff_C_mul _ _ _, ih, mul_zero,
        show PowerSeries.coeff m (PowerSeries.X * d⁄dX h) = (m : R) * PowerSeries.coeff m h by
          cases m with | zero => simp | succ k => simp [PowerSeries.coeff_derivative, ih],
        ih, mul_zero, mul_zero, add_zero, PowerSeries.coeff_derivative, mul_comm] at hc
      have hm_unit : IsUnit (algebraMap ℚ R ((m : ℚ) + 1)) :=
        IsUnit.of_mul_eq_one (algebraMap ℚ R (1 / ((m : ℚ) + 1)))
          (by rw [← map_mul, mul_one_div_cancel (by positivity), map_one])
      exact hm_unit.mul_right_eq_zero.mp (by
        rwa [← show ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) by simp])
  ext n; exact sub_eq_zero.mp (hh_zero n)

/-- Reciprocal identity $(1 + \lambda X) e_\lambda^{-\lambda}(X) = 1$. -/
theorem one_add_C_mul_X_mul_degExp_neg (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.degExp lam (-lam) = 1 := by
  have hneg : ∀ k : ℕ, degenerateDescFactorial lam (-lam) k = (k.factorial : R) * (-lam) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, pow_succ']; push_cast; ring
  have hdeg : PowerSeries.degExp lam (-lam) = PowerSeries.mk fun k ↦ (-lam) ^ k := by
    ext k; rw [PowerSeries.coeff_degExp, PowerSeries.coeff_mk, hneg k, Algebra.smul_def,
      ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  rw [hdeg]; ext n
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring

/-- Power reciprocal identity $(1 + \lambda X)^m e_\lambda^{-m\lambda}(X) = 1$. -/
theorem one_add_C_mul_X_pow_mul_degExp_neg (lam : R) (m : ℕ) :
    (1 + PowerSeries.C lam * PowerSeries.X) ^ m *
      PowerSeries.degExp lam (-((m : R) * lam)) = 1 := by
  have hpow : PowerSeries.degExp lam (-((m : R) * lam)) = (PowerSeries.degExp lam (-lam)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← ih, ← PowerSeries.degExp_add, Nat.cast_add_one]; congr 1; ring
  rw [hpow, ← mul_pow, one_add_C_mul_X_mul_degExp_neg, one_pow]

/-- Formal exponential generating series for fully degenerate Bell polynomials:
$e_\lambda(x(e_\lambda(X) - 1)) =
  \sum_{n=0}^{\infty} \mathrm{Bel}_{n,\lambda}(x) \frac{X^n}{n!}$. -/
theorem degExp_subst_fullyDegenerateBellPoly (lam x : R) :
    (PowerSeries.degExp lam 1).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          Combinatorics.fullyDegenerateBellPoly lam x n := by
  let u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  ext n; rw [PowerSeries.coeff_subst' hu, PowerSeries.coeff_mk]
  have hpow : ∀ k : ℕ, PowerSeries.coeff n (u ^ k) =
      x ^ k * ((k.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        degenerateStirlingSecond lam n k)) := fun k ↦ by
    rw [show u ^ k = PowerSeries.C (x ^ k) *
        (PowerSeries.C (k.factorial : R) * PowerSeries.degStirlingSecondPow R lam k) by
      simp [u, mul_pow, ← map_pow, PowerSeries.degExp_one_sub_one_pow, PowerSeries.smul_eq_C_mul],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_degStirlingSecondPow]
  have hfin : (fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.degExp lam 1) • PowerSeries.coeff n (u ^ k)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnk
    exact hk (by simp [hpow k, degenerateStirlingSecond_eq_zero_of_lt lam (by omega : n < k)])
  rw [finsum_eq_sum_of_support_subset _ hfin, Combinatorics.fullyDegenerateBellPoly_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_degExp, Algebra.smul_def, hpow k]
  have hfac : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  rw [show (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * degenerateDescFactorial lam 1 k) *
        (x ^ k * ((k.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          degenerateStirlingSecond lam n k))) =
      (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.factorial : R)) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          (degenerateStirlingSecond lam n k * degenerateDescFactorial lam 1 k * x ^ k)) by ring,
    hfac, one_mul]

/-- Formal exponential generating series for fully degenerate Bell numbers:
$e_\lambda(e_\lambda(X) - 1) = \sum_{n=0}^{\infty} \mathrm{Bel}_{n,\lambda} \frac{X^n}{n!}$. -/
theorem degExp_subst_fullyDegenerateBellNum (lam : R) :
    (PowerSeries.degExp lam 1).subst (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          Combinatorics.fullyDegenerateBellNum lam n := by
  simpa [Combinatorics.fullyDegenerateBellNum_def] using
    degExp_subst_fullyDegenerateBellPoly lam 1

end DegExpIdentities

end PowerSeries

namespace MvPowerSeries

open scoped PowerSeries

section BivariateDegExp

/-- Bivariate addition law for `PowerSeries.exp` in `MvPowerSeries τ R`. -/
theorem subst_exp_add {R τ : Type*} [CommRing R] [Algebra ℚ R]
    {a b : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b) :
    (PowerSeries.exp R).subst (a + b) =
      (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by
  have hXY :
      (PowerSeries.exp R).subst
          ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
        (PowerSeries.exp R).subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) *
          (PowerSeries.exp R).subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) := by
    ext e; rw [PowerSeries.coeff_subst_X_zero_add_X_one,
      PowerSeries.coeff_subst_X_zero_subst_mul_X_one, PowerSeries.coeff_exp, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp, ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1
    have hch : ((e 0 + e 1).choose (e 0) : ℚ) * (e 0).factorial * (e 1).factorial =
        (e 0 + e 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1))
      rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
    have he0 : ((e 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have he1 : ((e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have he01 : ((e 0 + e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [he0, he1, he01]; linarith
  let phi : Fin 2 → MvPowerSeries τ R := fun i ↦ if i = 0 then a else b
  have hphi : MvPowerSeries.HasSubst phi := MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
    fun i ↦ by fin_cases i <;> simpa [phi] using ‹_›
  have hcomp : ∀ w : MvPowerSeries (Fin 2) R, PowerSeries.HasSubst w →
      MvPowerSeries.substAlgHom hphi ((PowerSeries.exp R).subst w) =
        (PowerSeries.exp R).subst (MvPowerSeries.substAlgHom hphi w) := fun w hw ↦ by
    rw [MvPowerSeries.substAlgHom_apply, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hw.const hphi]
    congr 1; funext _; simp
  have happly := congrArg (MvPowerSeries.substAlgHom hphi) hXY
  rw [map_mul, hcomp _ ((PowerSeries.HasSubst.X 0).add (PowerSeries.HasSubst.X 1)),
    hcomp _ (PowerSeries.HasSubst.X 0), hcomp _ (PowerSeries.HasSubst.X 1)] at happly
  simpa [phi, map_add, MvPowerSeries.substAlgHom_X, MvPowerSeries.subst_X hphi] using happly

private lemma subst_log_exp_sub_one_eq {R τ : Type*} [CommRing R] [Algebra ℚ R]
    {a : MvPowerSeries τ R} (ha0 : MvPowerSeries.constantCoeff a = 0) :
    (PowerSeries.log R).subst ((PowerSeries.exp R).subst a - 1) = a := by
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha0
  rw [show (PowerSeries.exp R).subst a - 1 = (PowerSeries.exp R - 1).subst a by
      rw [PowerSeries.subst_sub ha, ← (PowerSeries.C (R := R)).map_one, PowerSeries.subst_C,
        map_one],
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one ha,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X ha]

private lemma subst_exp_log_eq {R τ : Type*} [CommRing R] [Algebra ℚ R]
    {a : MvPowerSeries τ R} (ha0 : MvPowerSeries.constantCoeff a = 0) :
    (PowerSeries.exp R).subst ((PowerSeries.log R).subst a) = 1 + a := by
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha0
  rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log ha,
    PowerSeries.subst_exp_log, PowerSeries.subst_add ha,
    ← (PowerSeries.C (R := R)).map_one, PowerSeries.subst_C, map_one, PowerSeries.subst_X ha]

private lemma subst_log_add_mul {R τ : Type*} [CommRing R] [Algebra ℚ R]
    {a b : MvPowerSeries τ R} (ha0 : MvPowerSeries.constantCoeff a = 0)
    (hb0 : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.log R).subst (a + b + a * b) =
      (PowerSeries.log R).subst a + (PowerSeries.log R).subst b := by
  have hlog : ∀ c : MvPowerSeries τ R, MvPowerSeries.constantCoeff c = 0 →
      MvPowerSeries.constantCoeff ((PowerSeries.log R).subst c) = 0 := fun c hc ↦
    PowerSeries.constantCoeff_subst_eq_zero hc _ PowerSeries.constantCoeff_log
  have hexp :
      (PowerSeries.exp R).subst ((PowerSeries.log R).subst (a + b + a * b)) =
        (PowerSeries.exp R).subst ((PowerSeries.log R).subst a + (PowerSeries.log R).subst b) := by
    rw [subst_exp_log_eq (by simp [ha0, hb0]),
      subst_exp_add (PowerSeries.HasSubst.of_constantCoeff_zero (hlog a ha0))
        (PowerSeries.HasSubst.of_constantCoeff_zero (hlog b hb0)),
      subst_exp_log_eq ha0, subst_exp_log_eq hb0]; ring
  have hinj := congrArg (fun f ↦ (PowerSeries.log R).subst (f - 1)) hexp
  rwa [subst_log_exp_sub_one_eq (hlog _ (by simp [ha0, hb0])),
    subst_log_exp_sub_one_eq (by simp [hlog a ha0, hlog b hb0])] at hinj

private lemma degLog_subst_add_poly_rat :
    (PowerSeries.degLog (_root_.Polynomial.X : _root_.Polynomial ℚ)).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (_root_.Polynomial ℚ)) +
          MvPowerSeries.X 1) =
      (PowerSeries.degLog (_root_.Polynomial.X : _root_.Polynomial ℚ)).subst
          (MvPowerSeries.X 0) +
        (PowerSeries.degLog (_root_.Polynomial.X : _root_.Polynomial ℚ)).subst
          (MvPowerSeries.X 1 * (PowerSeries.degExp (_root_.Polynomial.X : _root_.Polynomial ℚ)
            (-_root_.Polynomial.X)).subst (MvPowerSeries.X 0)) := by
  set lam : _root_.Polynomial ℚ := _root_.Polynomial.X
  set X₀ : MvPowerSeries (Fin 2) (_root_.Polynomial ℚ) := MvPowerSeries.X 0
  set X₁ : MvPowerSeries (Fin 2) (_root_.Polynomial ℚ) := MvPowerSeries.X 1
  set u₀ : MvPowerSeries (Fin 2) (_root_.Polynomial ℚ) :=
    (PowerSeries.degExp lam (-lam)).subst X₀
  have hrescale : ∀ w : MvPowerSeries (Fin 2) (_root_.Polynomial ℚ),
      MvPowerSeries.constantCoeff w = 0 →
      MvPowerSeries.C lam * (PowerSeries.degLog lam).subst w =
        (PowerSeries.log (_root_.Polynomial ℚ)).subst (MvPowerSeries.C lam * w) := by
    intro w hw0
    have hw : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero hw0
    rw [show MvPowerSeries.C lam * (PowerSeries.degLog lam).subst w =
          (PowerSeries.C lam * PowerSeries.degLog lam).subst w by
        rw [PowerSeries.subst_mul hw, PowerSeries.subst_C],
      PowerSeries.C_mul_degLog, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' lam) hw,
      PowerSeries.subst_smul hw lam PowerSeries.X, PowerSeries.subst_X hw, Algebra.smul_def]; rfl
  have hu_inv : (1 + MvPowerSeries.C lam * X₀) * u₀ = 1 := by
    have h1 := congrArg (PowerSeries.subst X₀)
      (PowerSeries.one_add_C_mul_X_mul_degExp_neg (R := _root_.Polynomial ℚ) lam)
    have hX : PowerSeries.HasSubst X₀ := PowerSeries.HasSubst.X 0
    rwa [PowerSeries.subst_mul hX, PowerSeries.subst_add hX, PowerSeries.subst_mul hX,
      ← (PowerSeries.C (R := _root_.Polynomial ℚ)).map_one, PowerSeries.subst_C,
      PowerSeries.subst_C, map_one, PowerSeries.subst_X hX] at h1
  have hid : MvPowerSeries.C lam * X₀ + MvPowerSeries.C lam * (X₁ * u₀) +
      (MvPowerSeries.C lam * X₀) * (MvPowerSeries.C lam * (X₁ * u₀)) =
      MvPowerSeries.C lam * (X₀ + X₁) := by
    calc MvPowerSeries.C lam * X₀ + MvPowerSeries.C lam * (X₁ * u₀) +
          (MvPowerSeries.C lam * X₀) * (MvPowerSeries.C lam * (X₁ * u₀))
        = MvPowerSeries.C lam * X₀ +
            MvPowerSeries.C lam * X₁ * ((1 + MvPowerSeries.C lam * X₀) * u₀) := by ring
      _ = MvPowerSeries.C lam * (X₀ + X₁) := by rw [hu_inv]; ring
  have hlog : MvPowerSeries.C lam * (PowerSeries.degLog lam).subst (X₀ + X₁) =
      MvPowerSeries.C lam *
        ((PowerSeries.degLog lam).subst X₀ + (PowerSeries.degLog lam).subst (X₁ * u₀)) := by
    rw [mul_add, hrescale _ (by simp [X₀, X₁]), hrescale _ (by simp [X₀]),
      hrescale _ (by simp [X₁]), ← hid, subst_log_add_mul (by simp [X₀]) (by simp [X₁])]
  refine MvPowerSeries.ext fun e ↦ ?_
  have hc := congrArg (MvPowerSeries.coeff e) hlog
  simp only [MvPowerSeries.coeff_C_mul] at hc
  exact mul_left_cancel₀ (_root_.Polynomial.X_ne_zero : lam ≠ 0) hc

/-- Bivariate addition law for `PowerSeries.degLog` over any commutative $\mathbb{Q}$-algebra $R$:
$L_\lambda(X_0 + X_1) = L_\lambda(X_0) + L_\lambda\!\bigl(X_1 e_\lambda^{-\lambda}(X_0)\bigr)$
in `MvPowerSeries (Fin 2) R`. -/
theorem degLog_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.degLog lam).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.degLog lam).subst (MvPowerSeries.X 0) +
        (PowerSeries.degLog lam).subst
          (MvPowerSeries.X 1 * (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) := by
  let f : _root_.Polynomial ℚ →+* R := _root_.Polynomial.eval₂RingHom (algebraMap ℚ R) lam
  have hX0 : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 2) :
      MvPowerSeries (Fin 2) (_root_.Polynomial ℚ)) := PowerSeries.HasSubst.X 0
  have hm0 := congrArg (MvPowerSeries.map f) degLog_subst_add_poly_rat
  rw [map_add, PowerSeries.map_subst (hX0.add (PowerSeries.HasSubst.X 1)),
    PowerSeries.map_subst hX0, PowerSeries.map_subst (PowerSeries.HasSubst.X 1).mul_left,
    map_add, map_mul, PowerSeries.map_subst hX0] at hm0
  simpa [f] using hm0

/-- Bivariate addition law for `PowerSeries.degExp` over any commutative $\mathbb{Q}$-algebra $R$:
$e_\lambda^t(X_0 + X_1) = e_\lambda^t(X_0)\, e_\lambda^t\!\bigl(X_1 e_\lambda^{-\lambda}(X_0)\bigr)$
in `MvPowerSeries (Fin 2) R`. -/
theorem degExp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] (lam t : R) :
    (PowerSeries.degExp lam t).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.degExp lam t).subst (MvPowerSeries.X 0) *
        (PowerSeries.degExp lam t).subst
          (MvPowerSeries.X 1 * (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) := by
  have hdeg : ∀ w : MvPowerSeries (Fin 2) R, PowerSeries.HasSubst w →
      (PowerSeries.degExp lam t).subst w =
        (PowerSeries.exp R).subst (MvPowerSeries.C t * (PowerSeries.degLog lam).subst w) :=
    fun w hw ↦ by
      rw [PowerSeries.degExp_eq_exp_subst_degLog,
        PowerSeries.subst_comp_subst_apply
          (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) hw,
        PowerSeries.subst_mul hw, PowerSeries.subst_C]
  have hL : ∀ w : MvPowerSeries (Fin 2) R, MvPowerSeries.constantCoeff w = 0 →
      PowerSeries.HasSubst (MvPowerSeries.C t * (PowerSeries.degLog lam).subst w) :=
    fun w hw0 ↦ PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_mul, PowerSeries.constantCoeff_subst_eq_zero hw0 _
        (PowerSeries.constantCoeff_degLog lam), mul_zero])
  rw [hdeg _ ((PowerSeries.HasSubst.X 0).add (PowerSeries.HasSubst.X 1)),
    hdeg _ (PowerSeries.HasSubst.X 0), hdeg _ (PowerSeries.HasSubst.X 1).mul_left,
    degLog_subst_add lam, mul_add, subst_exp_add (hL _ (by simp)) (hL _ (by simp))]

end BivariateDegExp

end MvPowerSeries

namespace Real

open Finset
open scoped Topology

private lemma degenerateDescFactorial_nonneg_of_nonpos {lam x : ℝ} (hlam : lam ≤ 0) (hx : 0 ≤ x)
    (k : ℕ) : 0 ≤ degenerateDescFactorial lam x k := by
  rw [degenerateDescFactorial_def]; refine Finset.prod_nonneg fun j _ ↦ ?_
  have h1 : 0 ≤ (j : ℝ) * (-lam) := mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hlam); linarith

private lemma abs_degenerateDescFactorial_le (lam x : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam x k| ≤ degenerateDescFactorial (-|lam|) |x| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _)
      (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg _)) (abs_nonneg _) k)
    calc |x - (k : ℝ) * lam| ≤ |x| + |-(k : ℝ) * lam| := by
          simpa [sub_eq_add_neg] using abs_add_le x (-(k : ℝ) * lam)
      _ = |x| - (k : ℝ) * (-|lam|) := by
          rw [abs_mul, abs_neg,
            show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]; ring

private lemma abs_degenerateStirlingFirst_le (lam : ℝ) (n m : ℕ) :
    |degenerateStirlingFirst lam n m| ≤ degenerateStirlingFirst (-|lam|) n m := by
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
  rw [show ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) by
    rw [neg_pow |lam|, mul_comm ((-1 : ℝ) ^ (n - m)) (|lam| ^ (n - m))]
    linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

private lemma degenerateStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  rw [degenerateStirlingSecond_def]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]; push_cast
  rw [mul_assoc, mul_comm (n.stirlingFirst m : ℝ), ← mul_assoc,
    show (-1 : ℝ) ^ (n - m) * lam ^ (n - m) = (-lam) ^ (n - m) by rw [← mul_pow]; congr 1; ring]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hlam) _) (Nat.cast_nonneg _)

private lemma abs_degenerateStirlingSecond_le (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact mul_le_mul_of_nonneg_right (abs_degenerateStirlingFirst_le lam n m) (Nat.cast_nonneg _)

/-- Convergent real exponential generating function for degenerate Stirling numbers of the second
kind: $\sum_{n=0}^{\infty} S_{2,\lambda}(n, k) \frac{t^n}{n!} = \frac{(e_\lambda(t) - 1)^k}{k!}$
whenever $|\lambda t| < 1$. -/
theorem hasSum_degStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [show (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t by
      rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring]
    exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  rw [show (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) by
      funext n; simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc]]
    at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- Index-shifted convergent real exponential generating function for degenerate Stirling numbers
of the second kind whenever $|\lambda t| < 1$. -/
theorem hasSum_degStirlingSecond_add_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun m : ℕ ↦
        degenerateStirlingSecond lam (m + k) k * (t ^ (m + k) / ((m + k).factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have h0 : ∑ n ∈ Finset.range k,
      degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp [degenerateStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hn)]
  simpa [h0] using (hasSum_nat_add_iff' k).mpr (hasSum_degStirlingSecond_div_factorial lam k ht)

private lemma abs_degExp_sub_one_le (lam t : ℝ) (ht : |lam * t| < 1) :
    |Real.degenerateExp lam 1 t - 1| ≤ Real.degenerateExp (-|lam|) 1 |t| - 1 := by
  have h1 := hasSum_degStirlingSecond_div_factorial lam 1 ht
  have h2 := hasSum_degStirlingSecond_div_factorial (-|lam|) 1 (t :=
    |t|) (by simpa [abs_mul] using ht)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1 h2
  calc |Real.degenerateExp lam 1 t - 1|
      = ‖∑' n : ℕ, degenerateStirlingSecond lam n 1 * (t ^ n / (n.factorial : ℝ))‖ := by
          rw [h1.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖degenerateStirlingSecond lam n 1 * (t ^ n / (n.factorial : ℝ))‖ :=
          norm_tsum_le_tsum_norm h1.summable.norm
    _ ≤ ∑' n : ℕ, degenerateStirlingSecond (-|lam|) n 1 * (|t| ^ n / (n.factorial : ℝ)) :=
          (h1.summable.norm).tsum_le_tsum (fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            exact mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le lam n 1)
              (by positivity)) h2.summable
    _ = Real.degenerateExp (-|lam|) 1 |t| - 1 := h2.tsum_eq

private lemma degenerateExp_neg_abs_sub_one_nonneg (lam t : ℝ) (ht : |lam * t| < 1) :
    0 ≤ Real.degenerateExp (-|lam|) 1 |t| - 1 := by
  have h2 := hasSum_degStirlingSecond_div_factorial (-|lam|) 1 (t :=
    |t|) (by simpa [abs_mul] using ht)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h2; rw [← h2.tsum_eq]
  exact tsum_nonneg fun n ↦ mul_nonneg
    (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) n 1)
    (by positivity)

/-- Convergent real exponential generating function for fully degenerate Bell polynomials:
whenever $|\lambda t| < 1$ and $|\lambda x| (e_{-|\lambda|}(|t|) - 1) < 1$,
$\sum_{n=0}^{\infty} \mathrm{Bel}_{n,\lambda}(x) \frac{t^n}{n!} =
e_\lambda\!\bigl(x (e_\lambda(t) - 1)\bigr)$. -/
theorem hasSum_fullyDegenerateBellPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |lam * x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦
        Combinatorics.fullyDegenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam 1 (x * (Real.degenerateExp lam 1 t - 1))) := by
  let mu : ℝ := -|lam|
  let u : ℝ := x * (Real.degenerateExp lam 1 t - 1)
  let v : ℝ := |x| * (Real.degenerateExp mu 1 |t| - 1)
  have hmu : |mu * (|t|)| < 1 := by simpa [mu, abs_mul] using ht
  have hv_bound : |mu * v| < 1 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg x)
      (degenerateExp_neg_abs_sub_one_nonneg lam t ht))]
    simpa [mu, v, abs_mul, mul_assoc] using hx
  have hu_bound : |lam * u| < 1 := by
    calc |lam * u| = |lam * x| * |Real.degenerateExp lam 1 t - 1| := by
          simp only [u, ← mul_assoc, abs_mul]
      _ ≤ |lam * x| * (Real.degenerateExp mu 1 |t| - 1) :=
          mul_le_mul_of_nonneg_left (abs_degExp_sub_one_le lam t ht) (abs_nonneg _)
      _ < 1 := hx
  let f : ℕ × ℕ → ℝ := fun p ↦
    degenerateDescFactorial lam 1 p.1 * x ^ p.1 *
      (degenerateStirlingSecond lam p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦
    degenerateDescFactorial mu 1 p.1 * |x| ^ p.1 *
      (degenerateStirlingSecond mu p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (mul_nonneg
      (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) zero_le_one _)
      (pow_nonneg (abs_nonneg x) _))
      (mul_nonneg (degenerateStirlingSecond_nonneg_of_nonpos
        (neg_nonpos.mpr (abs_nonneg lam)) _ _) (by positivity))
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n))
      (degenerateDescFactorial mu 1 k * |x| ^ k *
        ((Real.degenerateExp mu 1 |t| - 1) ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degStirlingSecond_div_factorial mu k hmu).mul_left _
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n)) (Real.degenerateExp mu 1 v) := by
    refine (Real.hasSum_degenerateExp hv_bound).congr_fun fun k ↦ ?_
    have hv_pow : |x| ^ k * ((Real.degenerateExp mu 1 |t| - 1) ^ k / (k.factorial : ℝ)) =
        v ^ k / (k.factorial : ℝ) := by
      dsimp only [v]; rw [mul_pow]; ring
    rw [(hg_col k).tsum_eq, mul_assoc, hv_pow]
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    dsimp only [f, g, mu]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have h1 : |degenerateDescFactorial lam 1 p.1| ≤ degenerateDescFactorial (-|lam|) 1 p.1 := by
      simpa using abs_degenerateDescFactorial_le lam 1 p.1
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg x) _))
      (mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le lam p.2 p.1) (by positivity))
      (by positivity) (mul_nonneg (degenerateDescFactorial_nonneg_of_nonpos
        (neg_nonpos.mpr (abs_nonneg lam)) zero_le_one _) (pow_nonneg (abs_nonneg x) _))
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n))
      (degenerateDescFactorial lam 1 k * x ^ k *
        ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degStirlingSecond_div_factorial lam k ht).mul_left _
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n)) (Real.degenerateExp lam 1 u) := by
    refine (Real.hasSum_degenerateExp hu_bound).congr_fun fun k ↦ ?_
    have hu_pow : x ^ k * ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) =
        u ^ k / (k.factorial : ℝ) := by
      dsimp only [u]; rw [mul_pow]; ring
    rw [(hf_col k).tsum_eq, mul_assoc, hu_pow]
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      Combinatorics.fullyDegenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [Combinatorics.fullyDegenerateBellPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [f]
      rw [degenerateStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_le hk), zero_mul, mul_zero]
  have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have hprod := hf_sum.prod_symm.prod.hasSum
  simp only [Prod.swap_prod_mk] at hprod
  rw [hcomm, hf_outer.tsum_eq] at hprod
  exact hprod.congr_fun fun n ↦ (hrow n).symm

/-- `tsum` form of `Real.hasSum_fullyDegenerateBellPoly`:
$e_\lambda\!\bigl(x (e_\lambda(t) - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n,\lambda}(x) \frac{t^n}{n!}$. -/
theorem tsum_fullyDegenerateBellPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |lam * x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    Real.degenerateExp lam 1 (x * (Real.degenerateExp lam 1 t - 1)) =
      ∑' n : ℕ,
        Combinatorics.fullyDegenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_fullyDegenerateBellPoly lam x ht hx).tsum_eq.symm

/-- Real limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n,\lambda}(x) = T_n(x)$. -/
theorem tendsto_fullyDegenerateBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Combinatorics.fullyDegenerateBellPoly lam x n) (𝓝 0)
      (𝓝 (Combinatorics.touchardBellPoly n x)) := by
  have hc : Continuous (fun lam : ℝ ↦ Combinatorics.fullyDegenerateBellPoly lam x n) := by
    simp only [Combinatorics.fullyDegenerateBellPoly_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, degenerateDescFactorial_def]; fun_prop
  simpa using hc.tendsto 0

/-- Real limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n,\lambda} = B_n$. -/
theorem tendsto_fullyDegenerateBellNum_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Combinatorics.fullyDegenerateBellNum lam n) (𝓝 0)
      (𝓝 (Nat.bell n : ℝ)) := by
  have h := tendsto_fullyDegenerateBellPoly_zero (1 : ℝ) n
  simp_rw [← Combinatorics.fullyDegenerateBellNum_def, Combinatorics.touchardBellPoly_def,
    one_pow, mul_one, ← Nat.cast_sum, ← Nat.bell_eq_sum_stirlingSecond] at h
  exact h

end Real

namespace Combinatorics

/-- Non-vacuity and separation witnesses for `Combinatorics.fullyDegenerateBellNum` and
`Combinatorics.fullyDegenerateBellPoly` over $\mathbb{Q}$ and $\mathbb{R}$. -/
theorem exists_fullyDegenerateBell_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      fullyDegenerateBellNum (2 : ℚ) 2 = -2 ∧ fullyDegenerateBellNum (0 : ℚ) 2 = 2 ∧
      fullyDegenerateBellPoly (2 : ℚ) 3 2 = -12 ∧ fullyDegenerateBellPoly (0 : ℚ) 3 2 = 12 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · norm_num [fullyDegenerateBellNum_def, fullyDegenerateBellPoly_def,
      degenerateStirlingSecond_def, degenerateStirlingFirst_def, degenerateDescFactorial_def,
      Finset.sum_range_succ, Finset.prod_range_succ, Nat.stirlingSecond,
      Nat.signedStirlingFirst_one_right 1]
  · simp [Nat.bell_two]
  · norm_num [fullyDegenerateBellPoly_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, degenerateDescFactorial_def, Finset.sum_range_succ,
      Finset.prod_range_succ, Nat.stirlingSecond, Nat.signedStirlingFirst_one_right 1]
  · norm_num [touchardBellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond]

end Combinatorics
