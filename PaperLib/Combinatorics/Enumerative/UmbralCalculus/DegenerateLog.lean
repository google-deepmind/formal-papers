module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative

import TauCeti.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Compositional Degenerate Logarithm and Stirling Generating Series

This module develops the compositional degenerate logarithm series
$\log_\lambda(1 + t) = \sum_{n=1}^{\infty} \left(\prod_{j=1}^{n-1}(\lambda - j)\right)
\frac{t^n}{n!}$ over any commutative $\mathbb{Q}$-algebra $R$ and proves that it is the exact
two-sided compositional inverse of $e_\lambda(t) - 1 = \sum_{n=1}^{\infty} (1)_{n,\lambda}
\frac{t^n}{n!}$ in $R\llbracket t \rrbracket$. Combining this compositional inversion with the
exponential generating function of `degenerateStirlingSecond` yields the exponential generating
series of the canonical inverse degenerate Stirling numbers of the first kind
`Combinatorics.degenerateStirlingFirstInv`.

## Main declarations

- `PaperLib.PowerSeries.compDegLog`: compositional degenerate logarithm $\log_\lambda(1 + t)$.
- `PaperLib.PowerSeries.derivative_degExp`: ODE
  $(1 + \lambda t) (e_\lambda^x)'(t) = x\, e_\lambda^x(t)$.
- `PaperLib.PowerSeries.derivative_compDegLog`: ODE $(1 + t)(\log_\lambda(1 + t))' = 1 + \lambda
  \log_\lambda(1 + t)$.
- `PaperLib.PowerSeries.subst_degExp_compDegLog`,
  `PaperLib.PowerSeries.subst_compDegLog_degExp_sub_one`: two-sided compositional inversion between
  $e_\lambda(t) - 1$ and $\log_\lambda(1 + t)$.
- `PaperLib.PowerSeries.degExp_mul_left`: scaling identity
  $e_\lambda^m(t) = e_{\lambda/m}(mt)$ (stated division-free as
  $e_{c\mu}^{c x}(t) = e_\mu^x(c t)$).
- `PaperLib.PowerSeries.C_mul_compDegLog_eq_binomialSeries_sub_one`:
  $\lambda \log_\lambda(1 + t) = (1 + t)^\lambda - 1$ over any binomial $\mathbb{Q}$-algebra.
- `PaperLib.PowerSeries.coeff_compDegLog_pow_mul_factorial`,
  `PaperLib.PowerSeries.coeff_compDegLog_pow_div_factorial`,
  `PaperLib.PowerSeries.compDegLog_pow_div_factorial_eq`: exponential generating formula
  $\frac{1}{k!} (\log_\lambda(1 + t))^k =
  \sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{t^n}{n!}$ for
  `Combinatorics.degenerateStirlingFirstInv`.

## References

* Yuankui Ma, Taekyun Kim, Hyunseok Lee, Dae San Kim, *Some identities of fully degenerate
  Dowling and fully degenerate Bell polynomials arising from lambda-umbral calculus*,
  arXiv:2108.11090 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset PowerSeries
open scoped PowerSeries

namespace PaperLib.PowerSeries

section CompDegLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The compositional degenerate logarithm power series
$\log_\lambda(1 + t) = \sum_{n=1}^{\infty} \left(\prod_{j=1}^{n-1} (\lambda - j)\right)
\frac{t^n}{n!} \in R\llbracket t \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$.
When $\lambda$ is invertible, the numerator equals $\lambda^{n-1} (1)_{n, 1/\lambda}$. -/
def compDegLog (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else (n.factorial : ℚ)⁻¹ • ∏ j ∈ Finset.Ico 1 n, (lam - (j : R))

/-- Unfolding identity for `PaperLib.PowerSeries.compDegLog`. -/
theorem compDegLog_def (lam : R) :
    compDegLog lam = PowerSeries.mk fun n ↦
      if n = 0 then 0
      else (n.factorial : ℚ)⁻¹ • ∏ j ∈ Finset.Ico 1 n, (lam - (j : R)) := by rfl

@[simp, grind =]
theorem coeff_compDegLog_zero (lam : R) : coeff 0 (compDegLog lam) = 0 := by
  simp [compDegLog_def]

@[simp, grind =]
theorem coeff_compDegLog_succ (lam : R) (n : ℕ) :
    coeff (n + 1) (compDegLog lam) =
      ((n + 1).factorial : ℚ)⁻¹ • ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R)) := by
  simp [compDegLog_def]

@[simp]
theorem constantCoeff_compDegLog (lam : R) : constantCoeff (compDegLog lam) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_compDegLog_zero]

/-- Linear coefficient of $\log_\lambda(1 + t)$: $[t^1]\log_\lambda(1 + t) = 1$. -/
theorem coeff_one_compDegLog (lam : R) : coeff 1 (compDegLog lam) = 1 := by
  simp

/-- The series $\log_\lambda(1 + t)$ has zero constant coefficient and admits power-series
substitution. -/
theorem hasSubst_compDegLog (lam : R) : HasSubst (compDegLog lam) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_compDegLog lam)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `compDegLog`. -/
@[simp]
theorem map_compDegLog {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    map f (compDegLog lam) = compDegLog (f lam) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_map, coeff_compDegLog_succ, Algebra.smul_def, map_mul,
      RingHom.map_rat_algebraMap, map_prod, map_sub, map_natCast]

/-- Specialization at $\lambda = 0$: $\log_0(1 + t) = \log(1 + t)$. -/
@[simp]
theorem compDegLog_zero : compDegLog (0 : R) = PowerSeries.log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_compDegLog_succ, coeff_log]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub]
    have hprod : ∏ j ∈ Finset.Ico 1 (n + 1), (-(j : R)) =
        (-1 : R) ^ n * (n.factorial : R) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ]
        push_cast
        rw [pow_succ]
        ring
    rw [hprod, Algebra.smul_def]
    have hrat : ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) =
        (((n + 1).factorial : ℚ)⁻¹ * ((-1 : ℚ) ^ n * (n.factorial : ℚ))) := by
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
        rw [add_assoc, pow_add]; norm_num
      rw [hpow, Nat.factorial_succ]
      push_cast
      field_simp [hn, hn1]
    rw [hrat, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast]

/-- When $\lambda$ is invertible, the coefficient of $t^{n+1}$ in $\log_\lambda(1 + t)$ equals
$\lambda^n (1)_{n+1, \lambda^{-1}} / (n + 1)!$. -/
theorem coeff_compDegLog_succ_eq_inv {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0)
    (n : ℕ) :
    coeff (n + 1) (compDegLog lam) =
      ((n + 1).factorial : ℚ)⁻¹ • (lam ^ n * degenerateDescFactorial lam⁻¹ 1 (n + 1)) := by
  rw [coeff_compDegLog_succ]
  congr 1
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_one]
  have hcard : (Finset.range n).card = n := Finset.card_range n
  calc
    ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : K))
        = ∏ k ∈ Finset.range n, (lam - ((k + 1 : ℕ) : K)) := by
          refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Ico] at hj; rw [show j - 1 + 1 = j by omega]
    _ = ∏ k ∈ Finset.range n, (lam * (1 - ((k + 1 : ℕ) : K) * lam⁻¹)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          field_simp [hlam]
    _ = lam ^ n * ∏ k ∈ Finset.range n, (1 - ((k + 1 : ℕ) : K) * lam⁻¹) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

/-- Formal ODE $(1 + \lambda t)\, \frac{\mathrm{d}}{\mathrm{d}t} e_\lambda^x(t) =
x\, e_\lambda^x(t)$ in $R\llbracket t \rrbracket$. -/
theorem derivative_degExp (lam x : R) :
    (1 + C lam * X) * d⁄dX (degExp lam x) = C x * degExp lam x := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero,
      coeff_derivative, coeff_C_mul, coeff_degExp, coeff_degExp]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
      coeff_derivative, coeff_C_mul, coeff_degExp, coeff_degExp]
    have hq : (((n + 1 + 1).factorial : ℚ)⁻¹ * (((n + 1 : ℕ) : ℚ) + 1)) =
        ((n + 1).factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ (n + 1)]
      have hne : ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hf : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hne, hf]
    have h1 : (((n + 1 + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam x (n + 1 + 1)) *
        (((n + 1 : ℕ) : R) + 1) =
        ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam x (n + 2) := by
      rw [Algebra.smul_def, Algebra.smul_def,
        show (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) by simp,
        mul_right_comm, ← map_mul, hq]
    have h2 : lam * ((((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam x (n + 1)) *
        ((n : R) + 1)) =
        ((n + 1).factorial : ℚ)⁻¹ •
          (((n + 1 : ℕ) : R) * lam * degenerateDescFactorial lam x (n + 1)) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      push_cast
      ring
    rw [h1, h2, ← smul_add, Algebra.smul_def, Algebra.smul_def,
      degenerateDescFactorial_succ lam x (n + 1)]
    ring

/-- Formal ODE $(1 + t)\, \frac{\mathrm{d}}{\mathrm{d}t} \log_\lambda(1 + t) =
1 + \lambda \log_\lambda(1 + t)$ in $R\llbracket t \rrbracket$. -/
theorem derivative_compDegLog (lam : R) :
    (1 + X) * d⁄dX (compDegLog lam) = 1 + C lam * compDegLog lam := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative, map_add,
      coeff_one, coeff_C_mul, coeff_compDegLog_zero]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative, map_add,
      coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_C_mul, coeff_compDegLog_succ,
      coeff_compDegLog_succ]
    have hq : (((n + 1 + 1).factorial : ℚ)⁻¹ * (((n + 1 : ℕ) : ℚ) + 1)) =
        ((n + 1).factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ (n + 1)]
      have hne : ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hf : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hne, hf]
    have h1 : (((n + 1 + 1).factorial : ℚ)⁻¹ •
        ∏ j ∈ Finset.Ico 1 (n + 1 + 1), (lam - (j : R))) * (((n + 1 : ℕ) : R) + 1) =
        ((n + 1).factorial : ℚ)⁻¹ •
          ((lam - ((n + 1 : ℕ) : R)) * ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) := by
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), Algebra.smul_def, Algebra.smul_def,
        show (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) by simp,
        mul_right_comm, ← map_mul, hq]
      ring
    have h2 : (((n + 1).factorial : ℚ)⁻¹ •
        ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) * ((n : R) + 1) =
        ((n + 1).factorial : ℚ)⁻¹ •
          (((n + 1 : ℕ) : R) * ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      push_cast
      ring
    rw [h1, h2, ← smul_add, Algebra.smul_def, Algebra.smul_def]
    ring

/-- Linear coefficient of $e_\lambda^x(t)$: $[t^1] e_\lambda^x(t) = x$. -/
theorem coeff_one_degExp (lam x : R) : coeff 1 (degExp lam x) = x := by
  simp

/-- The shifted degenerate exponential $e_\lambda^x(t) - 1$ has zero constant coefficient and
admits power-series substitution. -/
theorem hasSubst_degExp_sub_one (lam x : R) : HasSubst (degExp lam x - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp)

omit [Algebra ℚ R] in
private lemma one_add_C_mul_X_mul_inv (a : R) :
    (1 + C a * X) * mk (fun n ↦ (-a) ^ n) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_zero_X_mul]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk,
      coeff_one, ite_eq_right (Nat.succ_ne_zero n), pow_succ]
    ring

/-- Compositional inversion $e_\lambda(\log_\lambda(1 + t)) = 1 + t$ in
$R\llbracket t \rrbracket$. -/
theorem subst_degExp_compDegLog (lam : R) :
    (degExp lam 1).subst (compDegLog lam) = 1 + X := by
  have : HasUniqueDiv R := .of_module_rat R
  have hsub := hasSubst_compDegLog lam
  have hode := congrArg (subst (compDegLog lam)) (derivative_degExp lam 1)
  rw [subst_mul hsub, subst_add hsub, subst_one, subst_mul hsub, subst_C, subst_X hsub,
    subst_mul hsub, subst_C, map_one, one_mul] at hode
  have hderiv : d⁄dX ((degExp lam 1).subst (compDegLog lam)) * (1 + X) =
      (degExp lam 1).subst (compDegLog lam) := by
    rw [derivative_subst hsub, mul_assoc, mul_comm (d⁄dX (compDegLog lam)) (1 + X),
      derivative_compDegLog lam, mul_comm]
    exact hode
  have hconst : constantCoeff ((degExp lam 1).subst (compDegLog lam)) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero (constantCoeff_compDegLog lam),
      constantCoeff_degExp, map_one]
  have h := eq_of_derivative_mul_one_add_X_eq_self hderiv
  rwa [hconst, one_smul] at h

/-- Compositional inversion $\log_\lambda(1 + (e_\lambda(t) - 1)) = t$ in
$R\llbracket t \rrbracket$. -/
theorem subst_compDegLog_degExp_sub_one (lam : R) :
    (compDegLog lam).subst (degExp lam 1 - 1) = X := by
  apply subst_eq_X_of_subst_eq_X (P := degExp lam 1 - 1)
  · simp
  · simp
  · exact hasSubst_compDegLog lam
  · rw [subst_sub (hasSubst_compDegLog lam), subst_degExp_compDegLog lam, subst_one]
    ring

/-- The compositional inverse of $e_\lambda(t) - 1$ constructed via `substInvOfIsUnit` equals
$\log_\lambda(1 + t)$. -/
theorem substInvOfIsUnit_degExp_sub_one (lam : R)
    (h1 : IsUnit (coeff 1 (degExp lam 1 - 1))) :
    (degExp lam 1 - 1).substInvOfIsUnit h1 = compDegLog lam := by
  have h0 : constantCoeff (degExp lam 1 - 1) = 0 := by simp
  symm
  have h := (subst_eq_iff_eq_subst_substInvOfIsUnit h0 h1
    (f := compDegLog lam) (g := X)).mp (subst_compDegLog_degExp_sub_one lam)
  rwa [subst_X (HasSubst.substInvOfIsUnit _ h1)] at h

/-- The compositional inverse of $\log_\lambda(1 + t)$ constructed via `substInvOfIsUnit` equals
$e_\lambda(t) - 1$. -/
theorem substInvOfIsUnit_compDegLog (lam : R)
    (h1 : IsUnit (coeff 1 (compDegLog lam))) :
    (compDegLog lam).substInvOfIsUnit h1 = degExp lam 1 - 1 := by
  have h0 : constantCoeff (compDegLog lam) = 0 := constantCoeff_compDegLog lam
  symm
  have h := (subst_eq_iff_eq_subst_substInvOfIsUnit h0 h1
    (f := degExp lam 1 - 1) (g := X)).mp (by
      rw [subst_sub (hasSubst_compDegLog lam), subst_degExp_compDegLog lam, subst_one]
      ring)
  rwa [subst_X (HasSubst.substInvOfIsUnit _ h1)] at h

/-- Division-free scaling identity $e_{c\mu}^{c x}(t) = e_\mu^x(c t)$ in $R\llbracket t \rrbracket$.
In particular, over a field with $m \ne 0$, $e_\lambda^m(t) = e_{\lambda/m}(m t)$. -/
theorem degExp_mul_left (c mu x : R) :
    degExp (c * mu) (c * x) = rescale c (degExp mu x) := by
  ext n
  rw [coeff_degExp, coeff_rescale, coeff_degExp, ← pow_mul_degenerateDescFactorial,
    Algebra.smul_def, Algebra.smul_def]
  ring

/-- Composing $e_\lambda^x$ with $\log_\lambda(1 + t)$ produces the binomial series $(1 + t)^x$
when $R$ is a binomial ring (in particular over any field of characteristic $0$, since
$e_\lambda^x(\log_\lambda(1 + t)) = (1 + t)^x$ when $x$ is viewed through $(1 + t)^x$). -/
theorem subst_degExp_compDegLog_eq_binomialSeries [BinomialRing R] (lam x : R) :
    (degExp lam x).subst (compDegLog lam) = binomialSeries R x := by
  have : HasUniqueDiv R := .of_module_rat R
  have hsub := hasSubst_compDegLog lam
  let f : R⟦X⟧ := (degExp lam x).subst (compDegLog lam)
  let b : R⟦X⟧ := binomialSeries R (-x)
  have hf_deriv : (1 + X) * d⁄dX f = C x * f := by
    have hode := congrArg (subst (compDegLog lam)) (derivative_degExp lam x)
    rw [subst_mul hsub, subst_add hsub, subst_one, subst_mul hsub, subst_C, subst_X hsub,
      subst_mul hsub, subst_C] at hode
    dsimp [f]
    rw [derivative_subst hsub, ← mul_assoc, mul_comm (1 + X), mul_assoc,
      derivative_compDegLog lam, mul_comm]
    exact hode
  have hb_deriv : (1 + X) * d⁄dX b = C (-x) * b := by
    rw [one_add_X_mul_derivative_binomialSeries, smul_eq_C_mul]
  have hprod_deriv : d⁄dX (f * b) = 0 := by
    have hmul : d⁄dX (f * b) * (1 + X) = 0 := by
      calc
        d⁄dX (f * b) * (1 + X)
            = (f * d⁄dX b + b * d⁄dX f) * (1 + X) := by
              rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
        _ = f * ((1 + X) * d⁄dX b) + b * ((1 + X) * d⁄dX f) := by ring
        _ = f * (C (-x) * b) + b * (C x * f) := by rw [hb_deriv, hf_deriv]
        _ = 0 := by rw [map_neg]; ring
    calc
      d⁄dX (f * b) = d⁄dX (f * b) * (1 + X) * d⁄dX (log R) := by
          rw [mul_assoc, mul_comm (1 + X), derivative_log_mul_one_add_X, mul_one]
      _ = 0 := by rw [hmul, zero_mul]
  have hprod_one : f * b = 1 := by
    refine derivative.ext (by simp [hprod_deriv]) ?_
    have hf0 : constantCoeff f = 1 := by
      dsimp [f]
      rw [constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero (constantCoeff_compDegLog lam),
        constantCoeff_degExp, map_one]
    simp [map_mul, hf0, b]
  calc
    f = f * (b * binomialSeries R x) := by
        rw [← binomialSeries_add, neg_add_cancel, binomialSeries_zero, mul_one]
    _ = (f * b) * binomialSeries R x := by rw [mul_assoc]
    _ = binomialSeries R x := by rw [hprod_one, one_mul]

/-- Substituting $e_\lambda(t) - 1$ into $(1 + t)^x$ yields $e_\lambda^x(t)$. -/
theorem subst_binomialSeries_degExp_sub_one [BinomialRing R] (lam x : R) :
    (binomialSeries R x).subst (degExp lam 1 - 1) = degExp lam x := by
  have hsub1 := hasSubst_compDegLog lam
  have hsub2 := hasSubst_degExp_sub_one lam 1
  rw [← subst_degExp_compDegLog_eq_binomialSeries lam x, subst_comp_subst_apply hsub1 hsub2,
    subst_compDegLog_degExp_sub_one, X_subst]

/-- Identity $\lambda \log_\lambda(1 + t) = (1 + t)^\lambda - 1$ in $R\llbracket t \rrbracket$
over any binomial $\mathbb{Q}$-algebra $R$. -/
theorem C_mul_compDegLog_eq_binomialSeries_sub_one [BinomialRing R] (lam : R) :
    C lam * compDegLog lam = binomialSeries R lam - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_C_mul, coeff_compDegLog_succ, map_sub, binomialSeries_coeff, smul_eq_mul, mul_one,
      coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero]
    have hch : ((n + 1).factorial : R) * Ring.choose lam (n + 1) =
        lam * ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R)) := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      have hsmeval : ∀ k : ℕ,
          (descPochhammer ℤ k).smeval lam = ∏ j ∈ Finset.range k, (lam - (j : R)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
            Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
          simp
      rw [hsmeval (n + 1), Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; push_cast; rfl
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hinv : algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * ((n + 1).factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hn, map_one]
    rw [Algebra.smul_def, mul_left_comm, ← hch, ← mul_assoc, hinv, one_mul]

end CompDegLog

/-! ### Exponential Generating Series of Inverse Degenerate Stirling Numbers -/

section DegenerateStirlingFirstInvGenFun

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma sum_degenerateStirlingSecond_mul_compDegLog_coeff (lam : R) (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n j *
          (((j.factorial : ℚ) / (k.factorial : ℚ)) • coeff j (compDegLog lam ^ k)) =
      if n = k then 1 else 0 := by
  have hcomp :
      ((k.factorial : ℚ)⁻¹ • (compDegLog lam ^ k)).subst (degExp lam 1 - 1) =
        (k.factorial : ℚ)⁻¹ • (X : R⟦X⟧) ^ k := by
    have hsub := hasSubst_degExp_sub_one lam 1
    rw [subst_smul hsub, subst_pow hsub, subst_compDegLog_degExp_sub_one]
  have hcoeff := congrArg (coeff n) hcomp
  rw [coeff_subst_eq_sum_range _ (by simp), coeff_smul, coeff_X_pow] at hcoeff
  simp only [smul_eq_mul] at hcoeff
  have hpow : ∀ j : ℕ,
      coeff n ((degExp lam 1 - 1) ^ j) =
        (j.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          degenerateStirlingSecond lam n j) := by
    intro j
    rw [degExp_one_sub_one_pow, coeff_smul, coeff_degStirlingSecondPow, smul_eq_mul]
  have hlhs :
      (n.factorial : ℚ) •
        ∑ j ∈ Finset.range (n + 1),
          coeff j ((k.factorial : ℚ)⁻¹ • compDegLog lam ^ k) *
            coeff n ((degExp lam 1 - 1) ^ j) =
        ∑ j ∈ Finset.range (n + 1),
          degenerateStirlingSecond lam n j *
            (((j.factorial : ℚ) / (k.factorial : ℚ)) • coeff j (compDegLog lam ^ k)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_smul, hpow j, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      ← map_natCast (algebraMap ℚ R) j.factorial]
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : algebraMap ℚ R (n.factorial : ℚ) *
        (algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
          (algebraMap ℚ R (j.factorial : ℚ) * algebraMap ℚ R (1 / (n.factorial : ℚ)))) =
        algebraMap ℚ R ((j.factorial : ℚ) / (k.factorial : ℚ)) := by
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 1
      field_simp [hn]
    linear_combination coeff j (compDegLog lam ^ k) * degenerateStirlingSecond lam n j * hq
  have hrhs :
      (n.factorial : ℚ) • ((k.factorial : ℚ)⁻¹ • (if n = k then (1 : R) else 0)) =
        if n = k then 1 else 0 := by
    split_ifs with hnk
    · subst hnk
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
    · simp
  rw [← hlhs, hcoeff, hrhs]

/-- Coefficient identity expressing `Combinatorics.degenerateStirlingFirstInv` via powers of
$\log_\lambda(1 + t)$:
$\frac{n!}{k!} [t^n]\bigl(\log_\lambda(1 + t)\bigr)^k = S_{1, \lambda}(n, k)$. -/
theorem coeff_compDegLog_pow_mul_factorial (lam : R) (n k : ℕ) :
    ((n.factorial : ℚ) / (k.factorial : ℚ)) • coeff n (compDegLog lam ^ k) =
      Combinatorics.degenerateStirlingFirstInv lam n k := by
  let a : ℕ → R := fun m ↦ ((m.factorial : ℚ) / (k.factorial : ℚ)) • coeff m (compDegLog lam ^ k)
  change a n = Combinatorics.degenerateStirlingFirstInv lam n k
  have hrow : ∀ j ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam j m * a m =
        if j = k then 1 else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : Finset.range (j + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hjn)
    rw [← Finset.sum_subset hsub]
    · exact sum_degenerateStirlingSecond_mul_compDegLog_coeff lam j k
    · intro m _ hm
      have hlt : j < m := by
        rw [Finset.mem_range] at hm
        omega
      rw [degenerateStirlingSecond_eq_zero_of_lt lam hlt, zero_mul]
  have h1 :
      ∑ j ∈ Finset.range (n + 1),
          Combinatorics.degenerateStirlingFirstInv lam n j *
            ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam j m * a m =
        Combinatorics.degenerateStirlingFirstInv lam n k := by
    calc
      ∑ j ∈ Finset.range (n + 1),
          Combinatorics.degenerateStirlingFirstInv lam n j *
            ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam j m * a m
          = ∑ j ∈ Finset.range (n + 1),
              Combinatorics.degenerateStirlingFirstInv lam n j *
                (if j = k then 1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hrow j hj]
      _ = Combinatorics.degenerateStirlingFirstInv lam n k := by
            by_cases hkn : k < n + 1
            · rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk; simp [hjk]
              · intro hk; exact absurd (Finset.mem_range.mpr hkn) hk
            · rw [Combinatorics.degenerateStirlingFirstInv_eq_zero_of_lt lam (by omega)]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjk : j ≠ k := by
                have := Finset.mem_range.mp hj
                omega
              simp [hjk]
  have h2 :
      ∑ j ∈ Finset.range (n + 1),
          Combinatorics.degenerateStirlingFirstInv lam n j *
            ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam j m * a m =
        a n := by
    calc
      ∑ j ∈ Finset.range (n + 1),
          Combinatorics.degenerateStirlingFirstInv lam n j *
            ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam j m * a m
          = ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
              (Combinatorics.degenerateStirlingFirstInv lam n j *
                degenerateStirlingSecond lam j m) * a m := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ m ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (n + 1),
              Combinatorics.degenerateStirlingFirstInv lam n j *
                degenerateStirlingSecond lam j m) * a m := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ m ∈ Finset.range (n + 1), (if n = m then (1 : R) else 0) * a m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Combinatorics.sum_degenerateStirlingFirstInv_mul_degenerateStirlingSecond]
      _ = a n := by
            rw [Finset.sum_eq_single n]
            · simp
            · intro m _ hmn; simp [Ne.symm hmn]
            · intro hn; exact absurd (Finset.self_mem_range_succ n) hn
  exact h2.symm.trans h1

/-- Generating-function coefficient identity for `Combinatorics.degenerateStirlingFirstInv`:
$[t^n]\bigl(\frac{1}{k!}(\log_\lambda(1 + t))^k\bigr) = \frac{1}{n!} S_{1,\lambda}(n, k)$. -/
theorem coeff_compDegLog_pow_div_factorial (lam : R) (n k : ℕ) :
    (k.factorial : ℚ)⁻¹ • coeff n (compDegLog lam ^ k) =
      (n.factorial : ℚ)⁻¹ • Combinatorics.degenerateStirlingFirstInv lam n k := by
  rw [← coeff_compDegLog_pow_mul_factorial, smul_smul]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Exponential generating series identity
$\frac{1}{k!} (\log_\lambda(1 + t))^k = \sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{t^n}{n!}$
for `Combinatorics.degenerateStirlingFirstInv`. -/
theorem compDegLog_pow_div_factorial_eq (lam : R) (k : ℕ) :
    (k.factorial : ℚ)⁻¹ • (compDegLog lam ^ k) =
      mk fun n ↦ (n.factorial : ℚ)⁻¹ • Combinatorics.degenerateStirlingFirstInv lam n k := by
  ext n
  rw [coeff_smul, coeff_mk, coeff_compDegLog_pow_div_factorial]

end DegenerateStirlingFirstInvGenFun

end PaperLib.PowerSeries
