module

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parametrized Eulerian Polynomials and Shifted Power-Sum Generating Series

This module develops the parametrized (or $\lambda$-shifted) Eulerian polynomials
$A_m^\lambda(X) \in R[X]$ introduced by Brenti (*Unimodal, Log-Concave and Pólya Frequency
Sequences in Combinatorics*, Mem. Amer. Math. Soc. 413, 1989) and Steingrímsson (1994), which
govern the numerator polynomials of shifted power-sum series
$$
  (1 - X)^{m + 1} \sum_{n = 0}^\infty (n + \lambda)^m X^n = A_m^\lambda(X)
$$
uniformly for all $m \in \mathbb{N}$ (including $m = 0$) over any commutative ring $R$, as well as
multivariate weighted Ehrhart $h^*$-polynomials of rational polytopes.

## Main declarations

* `Polynomial.parametrizedEulerianPoly`, `Polynomial.parametrizedEulerianPoly_def`,
  `Polynomial.parametrizedEulerianPoly_zero`, `Polynomial.parametrizedEulerianPoly_succ`,
  `Polynomial.parametrizedEulerianPoly_one`, `Polynomial.parametrizedEulerianPoly_two`:
  recursive definition of $A_m^\lambda(X) \in R[X]$ over any commutative ring $R$ and explicit
  low-degree expansions ($m = 0, 1, 2$).
* `Polynomial.map_parametrizedEulerianPoly`, `Polynomial.coeff_zero_parametrizedEulerianPoly_succ`,
  `Polynomial.coeff_zero_parametrizedEulerianPoly`,
  `Polynomial.coeff_succ_parametrizedEulerianPoly_succ`,
  `Polynomial.coeff_parametrizedEulerianPoly_eq_zero_of_gt`,
  `Polynomial.natDegree_parametrizedEulerianPoly_le`,
  `Polynomial.coeff_self_parametrizedEulerianPoly`,
  `Polynomial.natDegree_parametrizedEulerianPoly_eq_of_pow_ne_zero`,
  `Polynomial.eval_zero_parametrizedEulerianPoly`,
  `Polynomial.eval_one_parametrizedEulerianPoly`: base-change functoriality, two-term coefficient
  recurrence, degree bounds, boundary coefficients, and evaluations at $0$ and $1$.
* `Polynomial.coeff_parametrizedEulerianPoly_one_sub`,
  `Polynomial.parametrizedEulerianPoly_zero_right`,
  `Polynomial.parametrizedEulerianPoly_one_right`,
  `Polynomial.natDegree_parametrizedEulerianPoly_one_le`,
  `Polynomial.natDegree_parametrizedEulerianPoly_one`,
  `Polynomial.parametrizedEulerianPoly_zero_zero_ne_X_mul_hirzebruchEulerianPoly`,
  `Polynomial.parametrizedEulerianPoly_zero_one_ne_hirzebruchEulerianPoly`: palindromic reversal
  duality $[X^k] A_m^{1 - \lambda} = [X^{m - k}] A_m^\lambda$ for $k \le m$, specializations at
  $\lambda = 0$ and $\lambda = 1$ to `Polynomial.hirzebruchEulerianPoly` for $m \ge 1$, and
  sharpness witnesses at $m = 0$.
* `PowerSeries.one_sub_X_pow_mul_sum_add_pow`,
  `PowerSeries.parametrizedEulerianPoly_mul_mk_choose`,
  `PowerSeries.parametrizedEulerianPoly_mul_invOneSubPow`,
  `PowerSeries.mk_add_pow_eq_parametrizedEulerianPoly_mul_inv`: formal power series generating
  identities for shifted power sums over commutative rings and fields for all $m \in \mathbb{N}$.
* `Polynomial.sum_coeff_parametrizedEulerianPoly_mul_choose`,
  `Polynomial.coeff_parametrizedEulerianPoly_eq_altSum`,
  `Polynomial.parametrizedEulerianPoly_eq_sum_altSum`: parametrized Worpitzky identity and explicit
  alternating-sum coefficient formula for $A_m^\lambda(X)$.
* `Polynomial.coeff_parametrizedEulerianPoly_nonneg`,
  `Polynomial.eval_parametrizedEulerianPoly_nonneg`,
  `Polynomial.coeff_parametrizedEulerianPoly_pos`,
  `Polynomial.eval_parametrizedEulerianPoly_pos`,
  `Polynomial.natDegree_parametrizedEulerianPoly_of_lt_one`,
  `Polynomial.forall_coeff_parametrizedEulerianPoly_nonneg_iff`: coefficient and evaluation
  nonnegativity for $\lambda \in [0, 1]$, strict interior positivity for $\lambda \in (0, 1)$, and
  sharpness / exact characterization of $[0, 1]$ over linearly ordered commutative rings.

## References

* Esme Bajo, Robert Davis, Jesús A. De Loera, Alexey Garber, Sofía Garzón Mora, et al.,
  *Weighted Ehrhart Theory: Extending Stanley's nonnegativity theorem*, arXiv:2303.09614 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial PowerSeries

/-! ### Recursive definition, functoriality, recurrence, and Hirzebruch specializations -/

namespace Polynomial

section CommRing

/-- The $m$-th parametrized Eulerian polynomial $A_m^\lambda(X) \in R[X]$ over a commutative ring
$R$ with shift parameter $\lambda \in R$, defined recursively by $A_0^\lambda(X) = 1$ and
$A_{m + 1}^\lambda(X) = (\lambda + (m + 1 - \lambda) X) A_m^\lambda(X) +
X (1 - X) (A_m^\lambda)'(X)$. -/
noncomputable def parametrizedEulerianPoly (R : Type*) [CommRing R] (m : ℕ) (lam : R) : R[X] :=
  match m with
  | 0 => 1
  | n + 1 =>
    (C lam + C ((n : R) + 1 - lam) * X) * parametrizedEulerianPoly R n lam +
      X * (1 - X) * derivative (parametrizedEulerianPoly R n lam)

/-- Definitional pattern-matching unfolding of `Polynomial.parametrizedEulerianPoly`. -/
theorem parametrizedEulerianPoly_def {R : Type*} [CommRing R] (m : ℕ) (lam : R) :
    parametrizedEulerianPoly R m lam =
      match m with
      | 0 => 1
      | n + 1 =>
        (C lam + C ((n : R) + 1 - lam) * X) * parametrizedEulerianPoly R n lam +
          X * (1 - X) * derivative (parametrizedEulerianPoly R n lam) := by
  cases m <;> rfl

/-- At degree $m = 0$, $A_0^\lambda(X) = 1$ for every shift parameter $\lambda \in R$. -/
@[simp, grind =]
theorem parametrizedEulerianPoly_zero {R : Type*} [CommRing R] (lam : R) :
    parametrizedEulerianPoly R 0 lam = 1 := rfl

/-- Differential recurrence for `Polynomial.parametrizedEulerianPoly`:
$A_{m + 1}^\lambda(X) = (\lambda + (m + 1 - \lambda) X) A_m^\lambda(X) +
X (1 - X) (A_m^\lambda)'(X)$. -/
theorem parametrizedEulerianPoly_succ {R : Type*} [CommRing R] (m : ℕ) (lam : R) :
    parametrizedEulerianPoly R (m + 1) lam =
      (C lam + C ((m : R) + 1 - lam) * X) * parametrizedEulerianPoly R m lam +
        X * (1 - X) * derivative (parametrizedEulerianPoly R m lam) := rfl

/-- At $m = 1$, $A_1^\lambda(X) = (1 - \lambda) X + \lambda$. -/
@[simp, grind =]
theorem parametrizedEulerianPoly_one {R : Type*} [CommRing R] (lam : R) :
    parametrizedEulerianPoly R 1 lam = C (1 - lam) * X + C lam := by
  rw [parametrizedEulerianPoly_succ, parametrizedEulerianPoly_zero, derivative_one, mul_zero,
    add_zero, mul_one, Nat.cast_zero, zero_add, add_comm]

/-- At $m = 2$, $A_2^\lambda(X) = (1 - \lambda)^2 X^2 + (1 + 2\lambda - 2\lambda^2) X + \lambda^2$.
-/
theorem parametrizedEulerianPoly_two {R : Type*} [CommRing R] (lam : R) :
    parametrizedEulerianPoly R 2 lam =
      C ((1 - lam) ^ 2) * X ^ 2 + C (1 + 2 * lam - 2 * lam ^ 2) * X + C (lam ^ 2) := by
  rw [parametrizedEulerianPoly_succ, parametrizedEulerianPoly_one]
  have hderiv : derivative (C (1 - lam) * X + C lam) = C (1 - lam) := by
    rw [derivative_add, derivative_C_mul_X, derivative_C, add_zero]
  rw [hderiv]
  simp only [Nat.cast_one, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

end CommRing

section Map

/-- Ring homomorphisms commute with `Polynomial.parametrizedEulerianPoly`, sending shift parameter
$\lambda$ to $f(\lambda)$. -/
@[simp, grind =]
theorem map_parametrizedEulerianPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).map f = parametrizedEulerianPoly S m (f lam) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [parametrizedEulerianPoly_succ, parametrizedEulerianPoly_succ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_natCast, map_C, map_X, ih, ← derivative_map, map_sub, map_add, map_natCast,
      map_one]

end Map

section CoeffAndEval

variable {R : Type*} [CommRing R]

private lemma coeff_succ_X_mul_one_sub_X_mul_derivative (P : R[X]) (k : ℕ) :
    (X * (1 - X) * derivative P).coeff (k + 1) =
      ((k : R) + 1) * P.coeff (k + 1) - (k : R) * P.coeff k := by
  have hexp : X * (1 - X) * derivative P = X * derivative P - X ^ 2 * derivative P := by ring
  rw [hexp, coeff_sub, coeff_X_mul, coeff_derivative]
  cases k with
  | zero =>
    rw [coeff_X_pow_mul', ite_eq_right (by omega), sub_zero, Nat.cast_zero, zero_mul, sub_zero,
      zero_add, mul_comm]
  | succ j =>
    rw [coeff_X_pow_mul', ite_eq_left (by omega), show j + 1 + 1 - 2 = j by omega,
      coeff_derivative]
    push_cast
    ring

/-- Constant-term recurrence $[X^0] A_{m + 1}^\lambda = \lambda [X^0] A_m^\lambda$. -/
theorem coeff_zero_parametrizedEulerianPoly_succ (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R (m + 1) lam).coeff 0 =
      lam * (parametrizedEulerianPoly R m lam).coeff 0 := by
  rw [parametrizedEulerianPoly_succ, coeff_add, add_mul, coeff_add, coeff_C_mul,
    mul_assoc (C ((m : R) + 1 - lam)) X, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero,
    mul_assoc X (1 - X), coeff_X_mul_zero, add_zero]

/-- For all $m \in \mathbb{N}$ and $\lambda \in R$, the constant coefficient of $A_m^\lambda(X)$ is
$\lambda^m$. -/
@[simp, grind =]
theorem coeff_zero_parametrizedEulerianPoly (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).coeff 0 = lam ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [coeff_zero_parametrizedEulerianPoly_succ, ih, pow_succ']

/-- Two-term recurrence for the positive-degree coefficients of `parametrizedEulerianPoly`:
$[X^{k + 1}] A_{m + 1}^\lambda = (k + 1 + \lambda) [X^{k + 1}] A_m^\lambda +
(m - k + 1 - \lambda) [X^k] A_m^\lambda$. -/
theorem coeff_succ_parametrizedEulerianPoly_succ (m k : ℕ) (lam : R) :
    (parametrizedEulerianPoly R (m + 1) lam).coeff (k + 1) =
      ((k : R) + 1 + lam) * (parametrizedEulerianPoly R m lam).coeff (k + 1) +
        ((m : R) - (k : R) + 1 - lam) * (parametrizedEulerianPoly R m lam).coeff k := by
  rw [parametrizedEulerianPoly_succ, coeff_add, add_mul, coeff_add, coeff_C_mul,
    mul_assoc (C ((m : R) + 1 - lam)) X, coeff_C_mul, coeff_X_mul,
    coeff_succ_X_mul_one_sub_X_mul_derivative]
  ring

/-- Every coefficient of $A_m^\lambda(X)$ in degree $k > m$ vanishes. -/
theorem coeff_parametrizedEulerianPoly_eq_zero_of_gt {m k : ℕ} (hmk : m < k) (lam : R) :
    (parametrizedEulerianPoly R m lam).coeff k = 0 := by
  induction m generalizing k with
  | zero =>
    rw [parametrizedEulerianPoly_zero, coeff_one]
    exact ite_eq_right (by omega)
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [coeff_succ_parametrizedEulerianPoly_succ, ih (by omega), ih (by omega), mul_zero,
        mul_zero, add_zero]

/-- For every $m \in \mathbb{N}$ and $\lambda \in R$, $\deg A_m^\lambda(X) \le m$. -/
theorem natDegree_parametrizedEulerianPoly_le (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
    coeff_parametrizedEulerianPoly_eq_zero_of_gt hk lam

/-- For every $m \in \mathbb{N}$ and $\lambda \in R$, the degree-$m$ coefficient of
$A_m^\lambda(X)$ is $(1 - \lambda)^m$. -/
@[simp, grind =]
theorem coeff_self_parametrizedEulerianPoly (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).coeff m = (1 - lam) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [coeff_succ_parametrizedEulerianPoly_succ,
      coeff_parametrizedEulerianPoly_eq_zero_of_gt (Nat.lt_succ_self m), ih]
    ring

/-- Whenever $(1 - \lambda)^m \neq 0$ in $R$, `parametrizedEulerianPoly R m lam` has `natDegree`
equal to $m$. -/
theorem natDegree_parametrizedEulerianPoly_eq_of_pow_ne_zero {m : ℕ} {lam : R}
    (h : (1 - lam) ^ m ≠ 0) :
    (parametrizedEulerianPoly R m lam).natDegree = m := by
  refine le_antisymm (natDegree_parametrizedEulerianPoly_le m lam) (le_natDegree_of_ne_zero ?_)
  rwa [coeff_self_parametrizedEulerianPoly]

/-- Evaluating $A_m^\lambda(X)$ at $X = 0$ yields $\lambda^m$. -/
@[simp, grind =]
theorem eval_zero_parametrizedEulerianPoly (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).eval 0 = lam ^ m := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_parametrizedEulerianPoly]

/-- Evaluating $A_m^\lambda(X)$ at $X = 1$ yields $m!$ independently of $\lambda$. -/
@[simp, grind =]
theorem eval_one_parametrizedEulerianPoly (m : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).eval 1 = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [parametrizedEulerianPoly_succ]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, sub_self, mul_zero,
      zero_mul, add_zero, ih, Nat.factorial_succ]
    push_cast
    ring

/-- **Palindromic reversal duality**: for all $m \in \mathbb{N}$, $k \le m$, and $\lambda \in R$,
$[X^k] A_m^{1 - \lambda}(X) = [X^{m - k}] A_m^\lambda(X)$. -/
theorem coeff_parametrizedEulerianPoly_one_sub {m k : ℕ} (hk : k ≤ m) (lam : R) :
    (parametrizedEulerianPoly R m (1 - lam)).coeff k =
      (parametrizedEulerianPoly R m lam).coeff (m - k) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.sub_self, coeff_self_parametrizedEulerianPoly, coeff_zero_parametrizedEulerianPoly]
      ring
    · cases k with
      | zero =>
        rw [Nat.sub_zero, coeff_zero_parametrizedEulerianPoly, coeff_self_parametrizedEulerianPoly]
      | succ j =>
        have hjm : j < m := Nat.lt_of_succ_lt_succ hlt
        set r : ℕ := m - (j + 1)
        have hsub1 : m + 1 - (j + 1) = r + 1 := by omega
        have hsub2 : m - j = r + 1 := by omega
        have hjr : (j : R) + (r : R) + 1 = (m : R) := by
          have hnat : j + r + 1 = m := by omega
          simpa only [Nat.cast_add, Nat.cast_one] using congr_arg (Nat.cast : ℕ → R) hnat
        rw [hsub1, coeff_succ_parametrizedEulerianPoly_succ,
          coeff_succ_parametrizedEulerianPoly_succ, ih (Nat.succ_le_of_lt hjm),
          ih (Nat.le_of_lt hjm), hsub2, ← hjr]
        ring

/-- Non-vacuity witness: over every nontrivial commutative ring $R$, there exists $\lambda \in R$
for which $A_2^\lambda(X)$ has exact degree $2$. -/
theorem exists_parametrizedEulerianPoly_natDegree_eq_two [Nontrivial R] :
    ∃ lam : R, (parametrizedEulerianPoly R 2 lam).natDegree = 2 :=
  ⟨0, natDegree_parametrizedEulerianPoly_eq_of_pow_ne_zero (by simp)⟩

end CoeffAndEval

section Specializations

variable (R : Type*) [CommRing R]

/-- Specialization at $\lambda = 1$: for every $m \ge 1$, $A_m^1(X) = p_m(X)$ coincides with the
Hirzebruch–Eulerian polynomial `Polynomial.hirzebruchEulerianPoly R m`. -/
theorem parametrizedEulerianPoly_one_right {m : ℕ} (hm : 1 ≤ m) :
    parametrizedEulerianPoly R m 1 = hirzebruchEulerianPoly R m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [parametrizedEulerianPoly_succ, ih, hirzebruchEulerianPoly_succ R (Nat.succ_pos n)]
    simp only [map_one, add_sub_cancel_right]

/-- Specialization at $\lambda = 0$: for every $m \ge 1$, $A_m^0(X) = X \cdot p_m(X)$. -/
theorem parametrizedEulerianPoly_zero_right {m : ℕ} (hm : 1 ≤ m) :
    parametrizedEulerianPoly R m 0 = X * hirzebruchEulerianPoly R m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [parametrizedEulerianPoly_succ, ih, derivative_mul, derivative_X, one_mul,
      hirzebruchEulerianPoly_succ R (Nat.succ_pos n)]
    simp only [map_zero, sub_zero, zero_add, map_add, map_one]
    ring

/-- For $m \ge 1$, the specialization $A_m^1(X)$ has degree at most $m - 1$. -/
theorem natDegree_parametrizedEulerianPoly_one_le {m : ℕ} (hm : 1 ≤ m) :
    (parametrizedEulerianPoly R m 1).natDegree ≤ m - 1 := by
  rw [parametrizedEulerianPoly_one_right R hm]
  exact natDegree_hirzebruchEulerianPoly_le R m

/-- Over a nontrivial commutative ring $R$, $A_m^1(X)$ has exact degree $m - 1$ for $m \ge 1$. -/
theorem natDegree_parametrizedEulerianPoly_one [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (parametrizedEulerianPoly R m 1).natDegree = m - 1 := by
  rw [parametrizedEulerianPoly_one_right R hm]
  exact natDegree_hirzebruchEulerianPoly R hm

/-- Sharpness witness for `parametrizedEulerianPoly_zero_right`: at $m = 0$ over a nontrivial
commutative ring $R$, $A_0^0(X) = 1 \neq 0 = X \cdot p_0(X)$. -/
theorem parametrizedEulerianPoly_zero_zero_ne_X_mul_hirzebruchEulerianPoly [Nontrivial R] :
    parametrizedEulerianPoly R 0 0 ≠ X * hirzebruchEulerianPoly R 0 := by
  rw [parametrizedEulerianPoly_zero, hirzebruchEulerianPoly_zero, mul_zero]
  exact one_ne_zero

/-- Sharpness witness for `parametrizedEulerianPoly_one_right`: at $m = 0$ over a nontrivial
commutative ring $R$, $A_0^1(X) = 1 \neq 0 = p_0(X)$. -/
theorem parametrizedEulerianPoly_zero_one_ne_hirzebruchEulerianPoly [Nontrivial R] :
    parametrizedEulerianPoly R 0 1 ≠ hirzebruchEulerianPoly R 0 := by
  rw [parametrizedEulerianPoly_zero, hirzebruchEulerianPoly_zero]
  exact one_ne_zero

end Specializations

end Polynomial

/-! ### Shifted power-sum generating series in `R⟦X⟧` -/

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

private noncomputable def eulerDeriv (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n : R) * PowerSeries.coeff n f

private lemma coeff_eulerDeriv (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerDeriv f) = (n : R) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma eulerDeriv_mul (f g : R⟦X⟧) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  ext n
  simp only [coeff_eulerDeriv, map_add, PowerSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ((ij.1 + ij.2 : ℕ) : R) = (ij.1 : R) + (ij.2 : R) := Nat.cast_add ij.1 ij.2
  rw [← Finset.mem_antidiagonal.mp hij, hsum]
  ring

private lemma eulerDeriv_coe_polynomial (P : R[X]) :
    eulerDeriv (P : R⟦X⟧) = ((Polynomial.X * Polynomial.derivative P : R[X]) : R⟦X⟧) := by
  ext n
  rw [coeff_eulerDeriv, Polynomial.coeff_coe, Polynomial.coeff_coe]
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma eulerDeriv_one_sub_X_pow (m : ℕ) :
    eulerDeriv ((1 - PowerSeries.X : R⟦X⟧) ^ (m + 1)) =
      -PowerSeries.C ((m : R) + 1) * PowerSeries.X * (1 - PowerSeries.X) ^ m := by
  have h1 : eulerDeriv (1 - PowerSeries.X : R⟦X⟧) = -PowerSeries.X := by
    have hcoe : (1 - PowerSeries.X : R⟦X⟧) = ((1 - Polynomial.X : R[X]) : R⟦X⟧) := by simp
    rw [hcoe, eulerDeriv_coe_polynomial]
    simp
  induction m with
  | zero =>
    rw [zero_add, pow_one, h1, pow_zero, Nat.cast_zero, zero_add, map_one]
    ring
  | succ m ih =>
    rw [pow_succ ((1 - PowerSeries.X : R⟦X⟧)) (m + 1), eulerDeriv_mul, ih, h1]
    push_cast
    simp only [map_add, map_one]
    ring

private lemma eulerDeriv_add_C_mul_mk_add_pow (m : ℕ) (lam : R) :
    eulerDeriv (PowerSeries.mk fun n : ℕ ↦ ((n : R) + lam) ^ m) +
        PowerSeries.C lam * PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) =
      PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ (m + 1)) := by
  ext n
  rw [map_add, coeff_eulerDeriv, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  ring

/-- Generating series identity for parametrized Eulerian polynomials over any commutative ring $R$:
for every $m \in \mathbb{N}$ (including $m = 0$) and $\lambda \in R$,
$$
  (1 - X)^{m + 1} \sum_{n = 0}^\infty (n + \lambda)^m X^n = A_m^\lambda(X)
$$
in $R⟦X⟧$. -/
theorem one_sub_X_pow_mul_sum_add_pow (m : ℕ) (lam : R) :
    (1 - PowerSeries.X) ^ (m + 1) * PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) =
      (Polynomial.parametrizedEulerianPoly R m lam : R⟦X⟧) := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, Polynomial.parametrizedEulerianPoly_zero, Polynomial.coe_one]
    have h0 : (PowerSeries.mk fun n : ℕ ↦ ((n : R) + lam) ^ 0) =
        PowerSeries.mk fun n : ℕ ↦ ((0 + n).choose 0 : R) := by
      ext n; simp
    rw [h0, mul_comm]
    simpa only [zero_add, pow_one] using mk_add_choose_mul_one_sub_pow_eq_one R 0
  | succ m ih =>
    set S : ℕ → R⟦X⟧ := fun d ↦ PowerSeries.mk fun n : ℕ ↦ ((n : R) + lam) ^ d
    have hder := congr_arg eulerDeriv ih
    rw [eulerDeriv_mul, eulerDeriv_one_sub_X_pow, eulerDeriv_coe_polynomial] at hder
    have hmul1 : (1 - PowerSeries.X) ^ (m + 2) * eulerDeriv (S m) =
        PowerSeries.C ((m : R) + 1) * PowerSeries.X *
          (Polynomial.parametrizedEulerianPoly R m lam : R⟦X⟧) +
          (1 - PowerSeries.X) *
            ((Polynomial.X *
              Polynomial.derivative (Polynomial.parametrizedEulerianPoly R m lam) : R[X]) :
                R⟦X⟧) := by
      have hcongr := congr_arg (fun f : R⟦X⟧ ↦ (1 - PowerSeries.X) * f) hder
      have hrew : (1 - PowerSeries.X) *
          (-PowerSeries.C ((m : R) + 1) * PowerSeries.X * (1 - PowerSeries.X) ^ m * S m +
            (1 - PowerSeries.X) ^ (m + 1) * eulerDeriv (S m)) =
          -PowerSeries.C ((m : R) + 1) * PowerSeries.X * ((1 - PowerSeries.X) ^ (m + 1) * S m) +
            (1 - PowerSeries.X) ^ (m + 2) * eulerDeriv (S m) := by ring
      rw [hrew, ih] at hcongr
      linear_combination hcongr
    have hmul2 : (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C lam * S m) =
        PowerSeries.C lam * (1 - PowerSeries.X) *
          (Polynomial.parametrizedEulerianPoly R m lam : R⟦X⟧) := by
      calc
        (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C lam * S m)
          = PowerSeries.C lam * (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ (m + 1) * S m) := by
              ring
        _ = PowerSeries.C lam * (1 - PowerSeries.X) *
              (Polynomial.parametrizedEulerianPoly R m lam : R⟦X⟧) := by rw [ih]
    calc
      (1 - PowerSeries.X) ^ (m + 2) * S (m + 1)
        = (1 - PowerSeries.X) ^ (m + 2) * (eulerDeriv (S m) + PowerSeries.C lam * S m) := by
            rw [eulerDeriv_add_C_mul_mk_add_pow]
      _ = (1 - PowerSeries.X) ^ (m + 2) * eulerDeriv (S m) +
            (1 - PowerSeries.X) ^ (m + 2) * (PowerSeries.C lam * S m) := mul_add _ _ _
      _ = (Polynomial.parametrizedEulerianPoly R (m + 1) lam : R⟦X⟧) := by
            rw [hmul1, hmul2, Polynomial.parametrizedEulerianPoly_succ]
            simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub,
              Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, map_add, map_sub, map_one]
            ring

/-- Positive-coefficient binomial series identity for `Polynomial.parametrizedEulerianPoly`: for all
$m \in \mathbb{N}$ and $\lambda \in R$,
$$
  A_m^\lambda(X) \cdot \sum_{n = 0}^\infty \binom{m + n}{m} X^n
  = \sum_{n = 0}^\infty (n + \lambda)^m X^n.
$$ -/
theorem parametrizedEulerianPoly_mul_mk_choose (m : ℕ) (lam : R) :
    (Polynomial.parametrizedEulerianPoly R m lam : R⟦X⟧) *
        PowerSeries.mk (fun n : ℕ ↦ (Nat.choose (m + n) m : R)) =
      PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) := by
  rw [← one_sub_X_pow_mul_sum_add_pow m lam]
  calc
    ((1 - PowerSeries.X) ^ (m + 1) * PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m)) *
        PowerSeries.mk (fun n : ℕ ↦ (Nat.choose (m + n) m : R))
      = PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) *
          (PowerSeries.mk (fun n : ℕ ↦ (Nat.choose (m + n) m : R)) *
            (1 - PowerSeries.X) ^ (m + 1)) := by ring
    _ = PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) * 1 := by
          rw [mk_add_choose_mul_one_sub_pow_eq_one]
    _ = PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) := mul_one _

/-- Inverse-power generating series identity for `Polynomial.parametrizedEulerianPoly` expressed via
`PowerSeries.invOneSubPow`: for all $m \in \mathbb{N}$ and $\lambda \in R$,
$A_m^\lambda(X) \cdot (1 - X)^{-(m + 1)} = \sum_{n = 0}^\infty (n + \lambda)^m X^n$. -/
theorem parametrizedEulerianPoly_mul_invOneSubPow (m : ℕ) (lam : R) :
    (Polynomial.parametrizedEulerianPoly R m lam : R⟦X⟧) *
        (PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧) =
      PowerSeries.mk (fun n : ℕ ↦ ((n : R) + lam) ^ m) := by
  rw [invOneSubPow_val_succ_eq_mk_add_choose]
  exact parametrizedEulerianPoly_mul_mk_choose m lam

end CommRing

section Field

/-- Over any field $K$, for all $m \in \mathbb{N}$ and $\lambda \in K$,
$\sum_{n = 0}^\infty (n + \lambda)^m X^n = A_m^\lambda(X) \cdot ((1 - X)^{m + 1})^{-1}$ in $K⟦X⟧$.
-/
theorem mk_add_pow_eq_parametrizedEulerianPoly_mul_inv {K : Type*} [Field K] (m : ℕ) (lam : K) :
    PowerSeries.mk (fun n : ℕ ↦ ((n : K) + lam) ^ m) =
      (Polynomial.parametrizedEulerianPoly K m lam : K⟦X⟧) *
        ((1 - PowerSeries.X : K⟦X⟧) ^ (m + 1))⁻¹ := by
  have hconst : constantCoeff ((1 - PowerSeries.X : K⟦X⟧) ^ (m + 1)) ≠ 0 := by simp
  rw [eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact one_sub_X_pow_mul_sum_add_pow m lam

end Field

end PowerSeries

/-! ### Parametrized Worpitzky identity, alternating-sum coefficients, and `[0, 1]` positivity -/

namespace Polynomial

section AltSum

variable {R : Type*} [CommRing R]

private lemma coeff_one_sub_X_pow_ps (n j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : R⟦X⟧) ^ n) = (-1 : R) ^ j * (n.choose j : R) := by
  have hcoe : (1 - PowerSeries.X : R⟦X⟧) ^ n =
      ((1 - Polynomial.X : R[X]) ^ n).toPowerSeries := by
    simp
  rw [hcoe, Polynomial.coeff_coe]
  have hbin : (1 - Polynomial.X : R[X]) ^ n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C ((-1 : R) ^ i * (n.choose i : R)) *
        Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.C_mul]
    ring
  rw [hbin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦ hlt (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero]

/-- **Parametrized Worpitzky identity**: over any commutative ring $R$, for all
$m, n \in \mathbb{N}$ and $\lambda \in R$,
$$
  \sum_{k = 0}^m \bigl([X^k] A_m^\lambda(X)\bigr) \binom{m + n - k}{m} = (n + \lambda)^m.
$$ -/
theorem sum_coeff_parametrizedEulerianPoly_mul_choose (m n : ℕ) (lam : R) :
    ∑ k ∈ Finset.range (m + 1),
        (parametrizedEulerianPoly R m lam).coeff k * ((m + n - k).choose m : R) =
      ((n : R) + lam) ^ m := by
  have h := congr_arg (PowerSeries.coeff n)
    (PowerSeries.parametrizedEulerianPoly_mul_mk_choose m lam)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (parametrizedEulerianPoly R m lam : R⟦X⟧) *
        PowerSeries.coeff j (PowerSeries.mk fun r : ℕ ↦ (Nat.choose (m + r) m : R)))] at h
  simp_rw [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h
  have hbig1 :
      ∑ k ∈ Finset.range (n + 1),
          (parametrizedEulerianPoly R m lam).coeff k * ((m + (n - k)).choose m : R) =
        ∑ k ∈ Finset.range (m + n + 1),
          (parametrizedEulerianPoly R m lam).coeff k * ((m + n - k).choose m : R) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ m + n + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + (n - k) = m + n - k by omega]
    · intro k _ hnot
      have hkn : n + 1 ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
      rcases m with _ | m
      · rw [coeff_parametrizedEulerianPoly_eq_zero_of_gt (by omega), zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 + n - k < m + 1), Nat.cast_zero, mul_zero]
  have hbig2 :
      ∑ k ∈ Finset.range (m + 1),
          (parametrizedEulerianPoly R m lam).coeff k * ((m + n - k).choose m : R) =
        ∑ k ∈ Finset.range (m + n + 1),
          (parametrizedEulerianPoly R m lam).coeff k * ((m + n - k).choose m : R) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ m + n + 1))]
    intro k _ hnot
    have hmk : m < k := by
      have hle : m + 1 ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
      omega
    rw [coeff_parametrizedEulerianPoly_eq_zero_of_gt hmk, zero_mul]
  rw [hbig2, ← hbig1, h]

/-- **Explicit alternating-sum coefficient formula** for `parametrizedEulerianPoly`: over any
commutative ring $R$, for all $m, k \in \mathbb{N}$ and $\lambda \in R$,
$$
  [X^k] A_m^\lambda(X) = \sum_{j = 0}^k (-1)^j \binom{m + 1}{j} (k - j + \lambda)^m.
$$ -/
theorem coeff_parametrizedEulerianPoly_eq_altSum (m k : ℕ) (lam : R) :
    (parametrizedEulerianPoly R m lam).coeff k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * ((m + 1).choose j : R) * ((k : R) - (j : R) + lam) ^ m := by
  have h := congr_arg (PowerSeries.coeff k) (PowerSeries.one_sub_X_pow_mul_sum_add_pow m lam)
  rw [Polynomial.coeff_coe] at h
  rw [← h, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
        PowerSeries.coeff j (PowerSeries.mk fun n : ℕ ↦ ((n : R) + lam) ^ m))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coeff_one_sub_X_pow_ps, PowerSeries.coeff_mk,
    Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Explicit polynomial expansion of `parametrizedEulerianPoly` in terms of its alternating-sum
coefficients. -/
theorem parametrizedEulerianPoly_eq_sum_altSum (m : ℕ) (lam : R) :
    parametrizedEulerianPoly R m lam =
      ∑ k ∈ Finset.range (m + 1),
        C (∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * ((m + 1).choose j : R) * ((k : R) - (j : R) + lam) ^ m) * X ^ k := by
  have hlt : (parametrizedEulerianPoly R m lam).natDegree < m + 1 :=
    Nat.lt_succ_of_le (natDegree_parametrizedEulerianPoly_le m lam)
  conv_lhs => rw [as_sum_range' (parametrizedEulerianPoly R m lam) (m + 1) hlt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← coeff_parametrizedEulerianPoly_eq_altSum, ← C_mul_X_pow_eq_monomial]

end AltSum

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Brenti's coefficient nonnegativity** on $[0, 1]$: over any linearly ordered commutative ring
$R$, if $0 \le \lambda \le 1$, then $[X^k] A_m^\lambda(X) \ge 0$ for all $m, k \in \mathbb{N}$. -/
theorem coeff_parametrizedEulerianPoly_nonneg {lam : R} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (m k : ℕ) :
    0 ≤ (parametrizedEulerianPoly R m lam).coeff k := by
  induction m generalizing k with
  | zero =>
    rw [parametrizedEulerianPoly_zero, coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ m ih =>
    by_cases hgt : m + 1 < k
    · rw [coeff_parametrizedEulerianPoly_eq_zero_of_gt hgt]
    · cases k with
      | zero =>
        rw [coeff_zero_parametrizedEulerianPoly]
        exact pow_nonneg h0 (m + 1)
      | succ j =>
        have hjm : j ≤ m := by omega
        have hc1 : 0 ≤ (j : R) + 1 + lam :=
          add_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) h0
        have hc2 : 0 ≤ (m : R) - (j : R) + 1 - lam := by
          have hmj : 0 ≤ (m : R) - (j : R) := sub_nonneg.mpr (Nat.cast_le.mpr hjm)
          have hl1 : 0 ≤ 1 - lam := sub_nonneg.mpr h1
          have hsum := add_nonneg hmj hl1
          rwa [show (m : R) - (j : R) + (1 - lam) = (m : R) - (j : R) + 1 - lam by ring] at hsum
        rw [coeff_succ_parametrizedEulerianPoly_succ]
        exact add_nonneg (mul_nonneg hc1 (ih (j + 1))) (mul_nonneg hc2 (ih j))

/-- Over any linearly ordered commutative ring $R$, if $0 \le \lambda \le 1$ and $x \ge 0$, then
$A_m^\lambda(x) \ge 0$ for every $m \in \mathbb{N}$. -/
theorem eval_parametrizedEulerianPoly_nonneg {lam x : R} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (parametrizedEulerianPoly R m lam).eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (coeff_parametrizedEulerianPoly_nonneg h0 h1 m k) (pow_nonneg hx k)

/-- **Strict interior positivity** on $(0, 1)$: over any linearly ordered commutative ring $R$, if
$0 < \lambda < 1$, then $[X^k] A_m^\lambda(X) > 0$ for every $m \in \mathbb{N}$ and every
$k \le m$. -/
theorem coeff_parametrizedEulerianPoly_pos {lam : R} (h0 : 0 < lam) (h1 : lam < 1)
    {m k : ℕ} (hk : k ≤ m) :
    0 < (parametrizedEulerianPoly R m lam).coeff k := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [parametrizedEulerianPoly_zero, AddMonoidAlgebra.coeff_one_zero]
    exact zero_lt_one
  | succ m ih =>
    cases k with
    | zero =>
      rw [coeff_zero_parametrizedEulerianPoly]
      exact pow_pos h0 (m + 1)
    | succ j =>
      have hjm : j ≤ m := Nat.le_of_succ_le_succ hk
      have hc1 : 0 ≤ (j : R) + 1 + lam :=
        add_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) h0.le
      have hc2 : 0 < (m : R) - (j : R) + 1 - lam := by
        have hmj : 0 ≤ (m : R) - (j : R) := sub_nonneg.mpr (Nat.cast_le.mpr hjm)
        have hl1 : 0 < 1 - lam := sub_pos.mpr h1
        have hsum := add_pos_of_nonneg_of_pos hmj hl1
        rwa [show (m : R) - (j : R) + (1 - lam) = (m : R) - (j : R) + 1 - lam by ring] at hsum
      rw [coeff_succ_parametrizedEulerianPoly_succ]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg hc1 (coeff_parametrizedEulerianPoly_nonneg h0.le h1.le m (j + 1)))
        (mul_pos hc2 (ih hjm))

/-- Over any linearly ordered commutative ring $R$, if $0 < \lambda \le 1$ and $x \ge 0$, then
$A_m^\lambda(x) > 0$ for every $m \in \mathbb{N}$. -/
theorem eval_parametrizedEulerianPoly_pos {lam x : R} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hx : 0 ≤ x) (m : ℕ) :
    0 < (parametrizedEulerianPoly R m lam).eval x := by
  have hlt : (parametrizedEulerianPoly R m lam).natDegree < m + 1 :=
    Nat.lt_succ_of_le (natDegree_parametrizedEulerianPoly_le m lam)
  rw [eval_eq_sum_range' hlt x, Finset.sum_range_succ']
  have hrest : 0 ≤ ∑ k ∈ Finset.range m,
      (parametrizedEulerianPoly R m lam).coeff (k + 1) * x ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (coeff_parametrizedEulerianPoly_nonneg h0.le h1 m (k + 1)) (pow_nonneg hx (k + 1))
  have hconst : 0 < (parametrizedEulerianPoly R m lam).coeff 0 * x ^ 0 := by
    rw [coeff_zero_parametrizedEulerianPoly, pow_zero, mul_one]
    exact pow_pos h0 m
  exact add_pos_of_nonneg_of_pos hrest hconst

/-- Over any linearly ordered commutative ring $R$, whenever $\lambda < 1$, $A_m^\lambda(X)$ has
exact degree $m$ for all $m \in \mathbb{N}$. -/
theorem natDegree_parametrizedEulerianPoly_of_lt_one {lam : R} (h1 : lam < 1) (m : ℕ) :
    (parametrizedEulerianPoly R m lam).natDegree = m :=
  natDegree_parametrizedEulerianPoly_eq_of_pow_ne_zero (ne_of_gt (pow_pos (sub_pos.mpr h1) m))

/-- Right boundary sharpness: if $1 < \lambda$, then $[X^1] A_1^\lambda(X) = 1 - \lambda < 0$. -/
theorem coeff_one_parametrizedEulerianPoly_one_lt_zero {lam : R} (hlam : 1 < lam) :
    (parametrizedEulerianPoly R 1 lam).coeff 1 < 0 := by
  simpa using sub_neg.mpr hlam

/-- Sharpness witness for $\lambda > 1$: there exist $m \ge 1$ and $k \le m$ such that
$[X^k] A_m^\lambda(X) < 0$. -/
theorem exists_coeff_parametrizedEulerianPoly_lt_zero_of_one_lt {lam : R} (hlam : 1 < lam) :
    ∃ m k : ℕ, 1 ≤ m ∧ k ≤ m ∧ (parametrizedEulerianPoly R m lam).coeff k < 0 :=
  ⟨1, 1, le_rfl, le_rfl, coeff_one_parametrizedEulerianPoly_one_lt_zero hlam⟩

/-- Exact characterization of uniform coefficient nonnegativity: over any linearly ordered
commutative ring $R$, $[X^k] A_m^\lambda(X) \ge 0$ holds for all $m, k \in \mathbb{N}$ if and only
if $0 \le \lambda \le 1$. -/
theorem forall_coeff_parametrizedEulerianPoly_nonneg_iff (lam : R) :
    (∀ m k : ℕ, 0 ≤ (parametrizedEulerianPoly R m lam).coeff k) ↔ 0 ≤ lam ∧ lam ≤ 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ m k ↦ coeff_parametrizedEulerianPoly_nonneg h0 h1 m k⟩
  · simpa using h 1 0
  · have h11 : 0 ≤ 1 - lam := by simpa using h 1 1
    exact sub_nonneg.mp h11

end Ordered

section LeftSharpness

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Left boundary sharpness: if $\lambda < 0$, then $[X^0] A_1^\lambda(X) = \lambda < 0$. -/
theorem coeff_zero_parametrizedEulerianPoly_one_lt_zero {lam : R} (hlam : lam < 0) :
    (parametrizedEulerianPoly R 1 lam).coeff 0 < 0 := by
  simpa using hlam

/-- Sharpness witness for $\lambda < 0$: there exist $m \ge 1$ and $k \le m$ such that
$[X^k] A_m^\lambda(X) < 0$. -/
theorem exists_coeff_parametrizedEulerianPoly_lt_zero_of_lt_zero {lam : R} (hlam : lam < 0) :
    ∃ m k : ℕ, 1 ≤ m ∧ k ≤ m ∧ (parametrizedEulerianPoly R m lam).coeff k < 0 :=
  ⟨1, 0, le_rfl, Nat.zero_le 1, coeff_zero_parametrizedEulerianPoly_one_lt_zero hlam⟩

end LeftSharpness

section ConcreteWitnesses

private lemma coeff_one_parametrizedEulerianPoly_two {R : Type*} [CommRing R] (lam : R) :
    (parametrizedEulerianPoly R 2 lam).coeff 1 = 1 + 2 * lam - 2 * lam ^ 2 := by
  rw [coeff_succ_parametrizedEulerianPoly_succ 1 0 lam, show (0 + 1 : ℕ) = 1 from rfl,
    coeff_self_parametrizedEulerianPoly 1 lam, coeff_zero_parametrizedEulerianPoly 1 lam]
  push_cast
  ring

/-- Positive interior non-vacuity witness on $\mathbb{Q}$: at $\lambda = 1 / 2 \in (0, 1)$, all
three coefficients of $A_2^{1 / 2}(X) = \frac{1}{4} X^2 + \frac{3}{2} X + \frac{1}{4}$ are strictly
positive. -/
theorem exists_rat_parametrizedEulerianPoly_pos :
    ∃ lam : ℚ, 0 < lam ∧ lam < 1 ∧
      ∀ k ≤ 2, 0 < (parametrizedEulerianPoly ℚ 2 lam).coeff k := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun k hk ↦ ?_⟩
  exact coeff_parametrizedEulerianPoly_pos (by norm_num) (by norm_num) hk

/-- Negative concrete witness on $\mathbb{Z}$ below $[0, 1]$: at $\lambda = -1 < 0$, the linear
coefficient of $A_2^{-1}(X)$ is $-3 < 0$. -/
theorem exists_int_coeff_parametrizedEulerianPoly_two_neg_of_lt_zero :
    ∃ lam : ℤ, lam < 0 ∧ (parametrizedEulerianPoly ℤ 2 lam).coeff 1 < 0 := by
  refine ⟨-1, by omega, ?_⟩
  rw [coeff_one_parametrizedEulerianPoly_two]
  norm_num

/-- Negative concrete witness on $\mathbb{Z}$ above $[0, 1]$: at $\lambda = 2 > 1$, the linear
coefficient of $A_2^2(X)$ is $-3 < 0$. -/
theorem exists_int_coeff_parametrizedEulerianPoly_two_neg_of_one_lt :
    ∃ lam : ℤ, 1 < lam ∧ (parametrizedEulerianPoly ℤ 2 lam).coeff 1 < 0 := by
  refine ⟨2, by omega, ?_⟩
  rw [coeff_one_parametrizedEulerianPoly_two]
  norm_num

end ConcreteWitnesses

end Polynomial
