module

public import PaperLib.NumberTheory.NewtonPolygon.CyclotomicExponential
public import PaperLib.NumberTheory.NewtonPolygon.Perturbation
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Data.Nat.Choose.Lucas
import TauCeti.NumberTheory.NewtonPolygon.Factorization
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Coleman's Base-$p$ Newton Polygon, Discriminants, and Schur Irreducibility

This module develops Coleman's (1987) base-$p$ Newton-polygon and discriminant theory for the
exponential Taylor polynomials $E_n(X) = \sum_{k=0}^n X^k / k!$ and their monic integral scalings
$F_n(X) = \sum_{k=0}^n (n! / k!) X^k$, together with Coleman's deduction via Dumas's
factor-degree decomposition and Lucas's congruence of Schur's (1930) irreducibility theorem over
$\mathbb{Q}$ and $\mathbb{Z}$:

1. **Exponential Taylor polynomials and derivative identities**: `Polynomial.expTaylor` and
   `Polynomial.scaledExpTaylor`, bridging `expTaylor` to `PowerSeries.trunc` of `PowerSeries.exp`
   and establishing $E_{n+1}'(X) = E_n(X)$, $E_n'(X) = E_n(X) - X^n / n!$, and the universal
   identity $F_n'(X) = F_n(X) - X^n$.
2. **Coleman's discriminant formulas**: resultant computation of
   $\mathrm{disc}(F_n) = (-1)^{n(n-1)/2} (n!)^n$ over any commutative ring $R$,
   $\mathrm{disc}(E_n) = (-1)^{n(n-1)/2} (n!)^{2 - n}$ in $\mathbb{Q}$, and
   $(\prod_{i < j} (\alpha_i - \alpha_j))^2 = (-1)^{n(n-1)/2} (n!)^n$ for any degree-sized root
   enumeration of $E_n$.
3. **Coleman's base-$p$ Newton polygon and Schur irreducibility**: for every prime $p$ and
   $n \in \mathbb{N}$, each base-$p$ digit $a_j = \lfloor n / p^j \rfloor \bmod p$ contributes a
   primitive lattice segment of rational slope $q_{p, j} = -(p^j - 1) / ((p - 1) p^j)$ with
   reduced denominator $p^j$ and Dumas lattice multiplicity $a_j$. Combining Dumas's theorem at a
   prime factor of $\binom{n}{d}$ with Lucas's congruence proves that $E_n \in \mathbb{Q}[X]$ and
   $F_n \in \mathbb{Z}[X]$ are irreducible for all $n \ge 1$, while $E_0 = 1$ is a unit and
   $E_6$ is reducible over $\mathbb{Q}_2$.

## Main declarations

- **Polynomials & derivatives**: `Polynomial.expTaylor`, `Polynomial.expTaylor_eq_trunc_exp`,
  `Polynomial.derivative_expTaylor_succ`, `Polynomial.derivative_expTaylor`,
  `Polynomial.scaledExpTaylor`, `Polynomial.monic_scaledExpTaylor`,
  `Polynomial.scaledExpTaylor_eq_C_mul_expTaylor`, `Polynomial.derivative_scaledExpTaylor`.
- **Discriminants**: `Polynomial.discr_scaledExpTaylor`,
  `Polynomial.natAbs_discr_scaledExpTaylor_int`, `Polynomial.discr_expTaylor_rat`,
  `Polynomial.discrSqrt_sq_expTaylor_rat`.
- **Base-$p$ Newton polygon & Schur irreducibility**: `PowerSeries.expTaylorRatSlope`,
  `PowerSeries.den_expTaylorRatSlope`, `PowerSeries.strictAnti_expTaylorRatSlope`,
  `PowerSeries.newtonSlopes_trunc_exp_padic`,
  `PowerSeries.newtonLatticeMultiplicity_trunc_exp_padic`,
  `PowerSeries.ratNewtonSlopes_trunc_exp_padic_subset`, `PowerSeries.irreducible_trunc_exp_rat`,
  `Polynomial.irreducible_expTaylor_rat`, `Polynomial.irreducible_scaledExpTaylor_rat`,
  `Polynomial.irreducible_scaledExpTaylor_int`, `Polynomial.not_irreducible_expTaylor_zero`,
  `PowerSeries.not_irreducible_trunc_seven_exp_two_padic`.

## References

* Anuj Jakhar, Srinivas Kotyada, *A short note on number fields defined by exponential Taylor
  polynomials*, arXiv:2303.08100 (2023) (source licensed under CC BY 4.0).
-/

public section

open TauCeti
open scoped Polynomial

/-! ### 1. Exponential Taylor polynomials and monic integral scalings -/

namespace Polynomial

section ExpTaylor

/-- The $n$-th exponential Taylor polynomial $E_n(X) = \sum_{k=0}^n \frac{X^k}{k!} \in R[X]$ over
a $\mathbb{Q}$-algebra $R$. -/
noncomputable def expTaylor (R : Type*) [Semiring R] [Algebra ℚ R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * X ^ k

/-- Definitional unfolding equation for `Polynomial.expTaylor`. -/
theorem expTaylor_def (R : Type*) [Semiring R] [Algebra ℚ R] (n : ℕ) :
    expTaylor R n =
      ∑ k ∈ Finset.range (n + 1), C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * X ^ k :=
  (rfl)

/-- The $k$-th coefficient of `Polynomial.expTaylor R n` is $1 / k!$ for $k \le n$ and $0$
otherwise. -/
@[simp, grind =]
theorem coeff_expTaylor (R : Type*) [Semiring R] [Algebra ℚ R] (n k : ℕ) :
    (expTaylor R n).coeff k =
      if k ≤ n then algebraMap ℚ R (1 / (k.factorial : ℚ)) else 0 := by
  rw [expTaylor_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

/-- Over a ring that is a $\mathbb{Q}$-algebra, `Polynomial.expTaylor R n` coincides with the
truncation `PowerSeries.trunc (n + 1) (PowerSeries.exp R)` of the formal exponential series. -/
theorem expTaylor_eq_trunc_exp (R : Type*) [Ring R] [Algebra ℚ R] (n : ℕ) :
    expTaylor R n = PowerSeries.trunc (n + 1) (PowerSeries.exp R) := by
  ext k
  rw [coeff_expTaylor, PowerSeries.coeff_trunc, PowerSeries.coeff_exp]
  simp only [Nat.lt_succ_iff]

/-- At degree $0$, `Polynomial.expTaylor R 0` is the constant polynomial $1$. -/
@[simp]
theorem expTaylor_zero (R : Type*) [Semiring R] [Algebra ℚ R] : expTaylor R 0 = 1 := by
  ext k
  rw [coeff_expTaylor, coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne', Nat.not_le.mpr hk]

/-- The constant coefficient of `Polynomial.expTaylor R n` is $1$ for every $n \in \mathbb{N}$. -/
@[simp high]
theorem coeff_zero_expTaylor (R : Type*) [Semiring R] [Algebra ℚ R] (n : ℕ) :
    (expTaylor R n).coeff 0 = 1 := by
  simp [coeff_expTaylor]

/-- Over any nontrivial $\mathbb{Q}$-algebra $R$, `Polynomial.expTaylor R n` has natural degree
$n$. -/
@[simp]
theorem natDegree_expTaylor (R : Type*) [Semiring R] [Algebra ℚ R] [Nontrivial R] (n : ℕ) :
    (expTaylor R n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_expTaylor, ite_eq_right (Nat.not_le.mpr hk)]
  · rw [coeff_expTaylor, ite_eq_left le_rfl]
    exact (map_ne_zero_iff (algebraMap ℚ R) (RingHom.injective (algebraMap ℚ R))).mpr
      (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

/-- Over any nontrivial $\mathbb{Q}$-algebra $R$, the leading coefficient of
`Polynomial.expTaylor R n` is $1 / n!$. -/
@[simp]
theorem leadingCoeff_expTaylor (R : Type*) [Semiring R] [Algebra ℚ R] [Nontrivial R] (n : ℕ) :
    (expTaylor R n).leadingCoeff = algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rw [leadingCoeff, natDegree_expTaylor, coeff_expTaylor, ite_eq_left le_rfl]

/-- Formal differentiation shifts `Polynomial.expTaylor` down by one index:
$E_{n+1}'(X) = E_n(X)$. -/
@[simp]
theorem derivative_expTaylor_succ (R : Type*) [Semiring R] [Algebra ℚ R] (n : ℕ) :
    (expTaylor R (n + 1)).derivative = expTaylor R n := by
  ext k
  rw [coeff_derivative, coeff_expTaylor, coeff_expTaylor]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left (Nat.succ_le_succ hkn), ite_eq_left hkn]
    have hcast : ((k + 1 : R)) = algebraMap ℚ R (k + 1 : ℚ) := by simp
    rw [hcast, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right (by omega), ite_eq_right hkn, zero_mul]

/-- Over a ring that is a $\mathbb{Q}$-algebra, $E_n'(X) = E_n(X) - \frac{X^n}{n!}$ for every
$n \in \mathbb{N}$. -/
theorem derivative_expTaylor (R : Type*) [Ring R] [Algebra ℚ R] (n : ℕ) :
    (expTaylor R n).derivative =
      expTaylor R n - C (algebraMap ℚ R (1 / (n.factorial : ℚ))) * X ^ n := by
  rcases n with _ | n
  · simp
  · rw [derivative_expTaylor_succ, expTaylor_def R (n + 1), Finset.sum_range_succ, ← expTaylor_def,
      add_sub_cancel_right]

end ExpTaylor

section ScaledExpTaylor

/-- The monic integral scaling $F_n(X) = \sum_{k=0}^n \frac{n!}{k!} X^k \in R[X]$ of the $n$-th
exponential Taylor polynomial over a commutative ring $R$. -/
noncomputable def scaledExpTaylor (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.factorial / k.factorial : ℕ) : R) * X ^ k

/-- Definitional unfolding equation for `Polynomial.scaledExpTaylor`. -/
theorem scaledExpTaylor_def (R : Type*) [CommRing R] (n : ℕ) :
    scaledExpTaylor R n =
      ∑ k ∈ Finset.range (n + 1), C ((n.factorial / k.factorial : ℕ) : R) * X ^ k :=
  (rfl)

/-- The $k$-th coefficient of `Polynomial.scaledExpTaylor R n` is $\frac{n!}{k!}$ for $k \le n$
and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_scaledExpTaylor (R : Type*) [CommRing R] (n k : ℕ) :
    (scaledExpTaylor R n).coeff k =
      if k ≤ n then ((n.factorial / k.factorial : ℕ) : R) else 0 := by
  rw [scaledExpTaylor_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

/-- At degree $0$, `Polynomial.scaledExpTaylor R 0` is the constant polynomial $1$. -/
@[simp]
theorem scaledExpTaylor_zero (R : Type*) [CommRing R] : scaledExpTaylor R 0 = 1 := by
  ext k
  rw [coeff_scaledExpTaylor, coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne', Nat.not_le.mpr hk]

/-- The constant coefficient of `Polynomial.scaledExpTaylor R n` is $n!$. -/
@[simp high]
theorem coeff_zero_scaledExpTaylor (R : Type*) [CommRing R] (n : ℕ) :
    (scaledExpTaylor R n).coeff 0 = (n.factorial : R) := by
  simp [coeff_scaledExpTaylor]

/-- Over any commutative ring $R$, `Polynomial.scaledExpTaylor R n` is monic. -/
theorem monic_scaledExpTaylor (R : Type*) [CommRing R] (n : ℕ) :
    (scaledExpTaylor R n).Monic := by
  nontriviality R
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [scaledExpTaylor_zero]
    exact monic_one
  · rw [scaledExpTaylor_def, Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos n),
      Nat.cast_one, C_1, one_mul, add_comm]
    refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
    exact (degree_C_mul_X_pow_le k _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))

/-- Over any nontrivial commutative ring $R$, `Polynomial.scaledExpTaylor R n` has natural degree
$n$. -/
@[simp]
theorem natDegree_scaledExpTaylor (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (scaledExpTaylor R n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_scaledExpTaylor, ite_eq_right (Nat.not_le.mpr hk)]
  · rw [coeff_scaledExpTaylor, ite_eq_left le_rfl, Nat.div_self (Nat.factorial_pos n), Nat.cast_one]
    exact one_ne_zero

/-- Mapping `Polynomial.scaledExpTaylor` along a ring homomorphism changes coefficients to the
codomain ring. -/
@[simp]
theorem map_scaledExpTaylor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (scaledExpTaylor R n).map φ = scaledExpTaylor S n := by
  ext k
  simp [coeff_map, coeff_scaledExpTaylor, apply_ite φ]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, $F_n(X) = n!\,E_n(X)$. -/
theorem scaledExpTaylor_eq_C_mul_expTaylor (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    scaledExpTaylor R n = C (n.factorial : R) * expTaylor R n := by
  ext k
  rw [coeff_scaledExpTaylor, coeff_C_mul, coeff_expTaylor]
  split_ifs with hkn
  · have hdvd : k.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hkn
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrat : ((n.factorial / k.factorial : ℕ) : ℚ) =
        (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) := by
      rw [Nat.cast_div hdvd hkf, div_eq_mul_one_div]
    simpa using congrArg (algebraMap ℚ R) hrat
  · rw [mul_zero]

/-- Base change of the integral scaled exponential Taylor polynomial $F_n \in \mathbb{Z}[X]$ to
$\mathbb{Q}[X]$ equals $n!\,E_n(X)$. -/
theorem map_algebraMap_scaledExpTaylor_int_rat (n : ℕ) :
    (scaledExpTaylor ℤ n).map (algebraMap ℤ ℚ) = C (n.factorial : ℚ) * expTaylor ℚ n := by
  rw [map_scaledExpTaylor, scaledExpTaylor_eq_C_mul_expTaylor]

/-- **Universal derivative identity for `Polynomial.scaledExpTaylor`.** Over any commutative ring
$R$ and for every $n \in \mathbb{N}$, $F_n'(X) = F_n(X) - X^n$. -/
@[simp]
theorem derivative_scaledExpTaylor (R : Type*) [CommRing R] (n : ℕ) :
    (scaledExpTaylor R n).derivative = scaledExpTaylor R n - X ^ n := by
  ext k
  rw [coeff_derivative, coeff_sub, coeff_scaledExpTaylor, coeff_scaledExpTaylor, coeff_X_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · rw [ite_eq_left (Nat.succ_le_of_lt hlt), ite_eq_left hlt.le, ite_eq_right hlt.ne, sub_zero]
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_of_lt hlt)
    rw [Nat.factorial_succ] at hm
    have hdiv1 : n.factorial / (k + 1).factorial = m := by
      rw [Nat.factorial_succ, hm,
        Nat.mul_div_right _ (Nat.mul_pos (Nat.succ_pos k) k.factorial_pos)]
    have hdiv2 : n.factorial / k.factorial = m * (k + 1) := by
      rw [show (k + 1) * k.factorial * m = k.factorial * (m * (k + 1)) by ring] at hm
      rw [hm, Nat.mul_div_right _ k.factorial_pos]
    rw [hdiv1, hdiv2]
    push_cast
    ring
  · rw [ite_eq_right (Nat.lt_succ_self k).not_ge, zero_mul, ite_eq_left le_rfl,
      Nat.div_self k.factorial_pos, Nat.cast_one, ite_eq_left rfl, sub_self]
  · rw [ite_eq_right (Nat.lt_succ_of_lt hgt).not_ge, zero_mul, ite_eq_right hgt.not_ge,
      ite_eq_right hgt.ne', sub_self]

end ScaledExpTaylor

/-! ### 2. Coleman's discriminant formulas -/

section Discriminant

/-- **Coleman's discriminant formula for `Polynomial.scaledExpTaylor`.** Over any commutative ring
$R$ and for every $n \in \mathbb{N}$,
$\mathrm{disc}(F_n) = (-1)^{n(n - 1) / 2} (n!)^n$. -/
theorem discr_scaledExpTaylor (R : Type*) [CommRing R] (n : ℕ) :
    (scaledExpTaylor R n).discr = (-1) ^ (n * (n - 1) / 2) * (n.factorial : R) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [scaledExpTaylor_zero, ← C_1, discr_C]
    simp
  nontriviality R
  set f := scaledExpTaylor R n
  have hf : f.Monic := monic_scaledExpTaylor R n
  have hdeg : f.natDegree = n := natDegree_scaledExpTaylor R n
  have hres1 : f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      (-1) ^ (n * (n - 1) / 2) * f.discr := by
    rw [hf.resultant_deriv, hdeg]
  have hres2 : f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      f.resultant f.derivative n n := by
    rw [hf.resultant_of_le (natDegree_derivative_le f), ← hdeg,
      ← hf.resultant_of_le ((natDegree_derivative_le f).trans (Nat.sub_le _ 1))]
  have hsub : f.derivative = -(X ^ n) + f * 1 := by
    rw [derivative_scaledExpTaylor, mul_one, sub_eq_neg_add]
  have hres3 : f.resultant f.derivative n n = (n.factorial : R) ^ n := by
    rw [hsub, resultant_add_mul_right _ _ _ _ _ (by simp) hdeg.le,
      show -(X ^ n : R[X]) = C (-1 : R) * X ^ n by simp,
      resultant_C_mul_right, resultant_X_pow_right _ _ _ hdeg.le, coeff_zero_scaledExpTaylor,
      ← mul_assoc, ← pow_add, show n + n * n = n * (n + 1) by ring,
      (Nat.even_mul_succ_self n).neg_one_pow, one_mul]
  have hcomb : (-1) ^ (n * (n - 1) / 2) * f.discr = (n.factorial : R) ^ n :=
    hres1.symm.trans (hres2.trans hres3)
  have hsq : ((-1 : R) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc f.discr = ((-1 : R) ^ (n * (n - 1) / 2)) ^ 2 * f.discr := by rw [hsq, one_mul]
    _ = (-1) ^ (n * (n - 1) / 2) * ((-1) ^ (n * (n - 1) / 2) * f.discr) := by ring
    _ = (-1) ^ (n * (n - 1) / 2) * (n.factorial : R) ^ n := by rw [hcomb]

/-- In $\mathbb{Z}$, the absolute value of $\mathrm{disc}(F_n)$ equals $(n!)^n$. -/
theorem natAbs_discr_scaledExpTaylor_int (n : ℕ) :
    (scaledExpTaylor ℤ n).discr.natAbs = n.factorial ^ n := by
  rw [discr_scaledExpTaylor, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]

/-- **Coleman's discriminant formula for `Polynomial.expTaylor` over $\mathbb{Q}$.** For every
$n \in \mathbb{N}$, $\mathrm{disc}(E_n) = (-1)^{n(n - 1) / 2} (n!)^{2 - n}$ in $\mathbb{Q}$. -/
theorem discr_expTaylor_rat (n : ℕ) :
    (expTaylor ℚ n).discr = (-1) ^ (n * (n - 1) / 2) * (n.factorial : ℚ) ^ (2 - (n : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [expTaylor_zero, ← C_1, discr_C]
    simp
  have hc : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hscale := discr_scaledExpTaylor ℚ n
  rw [scaledExpTaylor_eq_C_mul_expTaylor, TauCeti.discr_C_mul _ hc, natDegree_expTaylor] at hscale
  apply mul_left_cancel₀ (pow_ne_zero (2 * n - 2) hc)
  rw [hscale, mul_left_comm, ← zpow_natCast (n.factorial : ℚ) (2 * n - 2), ← zpow_add₀ hc]
  have hexp : ((2 * n - 2 : ℕ) : ℤ) + (2 - (n : ℤ)) = (n : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- **Root-difference square formula for `Polynomial.expTaylor` over $\mathbb{Q}$.** For any
integral domain $E$ that is a $\mathbb{Q}$-algebra and any degree-sized enumeration `e` of the
roots of `expTaylor ℚ n` in $E$, $(\mathrm{discrSqrt}\,e)^2 = (-1)^{n(n - 1) / 2} (n!)^n$. -/
theorem discrSqrt_sq_expTaylor_rat {E : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E] {n : ℕ}
    (e : Fin (expTaylor ℚ n).natDegree ≃ (expTaylor ℚ n).rootSet E) :
    TauCeti.discrSqrt e ^ 2 = (-1) ^ (n * (n - 1) / 2) * (n.factorial : E) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (expTaylor ℚ 0).natDegree) := by simp
    simp [TauCeti.discrSqrt_def, Finset.prod_of_isEmpty]
  have hkey := TauCeti.algebraMap_discr_eq_leadingCoeff_pow_mul_discrSqrt_sq e
  rw [discr_expTaylor_rat, leadingCoeff_expTaylor, natDegree_expTaylor, Algebra.algebraMap_self,
    RingHom.id_apply] at hkey
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : algebraMap ℚ E ((n.factorial : ℚ) ^ (2 * n - 2)) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ E) (RingHom.injective (algebraMap ℚ E))).mpr
      (pow_ne_zero (2 * n - 2) hnf)
  apply mul_left_cancel₀ hpow_ne
  have hrhs : algebraMap ℚ E ((n.factorial : ℚ) ^ (2 * n - 2)) *
      (algebraMap ℚ E (1 / (n.factorial : ℚ)) ^ (2 * n - 2) * TauCeti.discrSqrt e ^ 2) =
      TauCeti.discrSqrt e ^ 2 := by
    rw [← map_pow, ← mul_assoc, ← map_mul, ← mul_pow, mul_one_div_cancel hnf, one_pow, map_one,
      one_mul]
  rw [← hrhs, ← hkey, ← map_mul]
  have hexp : ((2 * n - 2 : ℕ) : ℤ) + (2 - (n : ℤ)) = (n : ℤ) := by omega
  have hrat : (n.factorial : ℚ) ^ (2 * n - 2) *
      ((-1 : ℚ) ^ (n * (n - 1) / 2) * (n.factorial : ℚ) ^ (2 - (n : ℤ))) =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * (n.factorial : ℚ) ^ n := by
    rw [mul_left_comm, ← zpow_natCast (n.factorial : ℚ) (2 * n - 2), ← zpow_add₀ hnf, hexp,
      zpow_natCast]
  rw [hrat]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

end Discriminant

end Polynomial

/-! ### 3. Coleman's base-$p$ Newton polygon, Dumas multiplicities, and Schur irreducibility -/

namespace PowerSeries

section SlopeArithmetic

/-- The $j$-th rational Newton slope $q_{p, j} = -\frac{p^j - 1}{(p - 1) p^j} \in \mathbb{Q}$ of
the $p$-adic exponential Taylor polynomial $E_n(X) \in \mathbb{Q}_p[X]$. -/
def expTaylorRatSlope (p j : ℕ) : ℚ :=
  -(((p ^ j - 1) / (p - 1) : ℕ) : ℚ) / (p ^ j : ℚ)

/-- Definitional unfolding equation for `PowerSeries.expTaylorRatSlope`. -/
theorem expTaylorRatSlope_def (p j : ℕ) :
    expTaylorRatSlope p j = -(((p ^ j - 1) / (p - 1) : ℕ) : ℚ) / (p ^ j : ℚ) :=
  (rfl)

/-- At $j = 0$, `PowerSeries.expTaylorRatSlope p 0` equals $0$. -/
@[simp]
theorem expTaylorRatSlope_zero (p : ℕ) : expTaylorRatSlope p 0 = 0 := by
  simp [expTaylorRatSlope_def]

section PrimeSlope

variable {p : ℕ} [hp : Fact p.Prime]

private lemma prime_pow_sub_one_div_eq_padicValNat_factorial (j : ℕ) :
    (p ^ j - 1) / (p - 1) = padicValNat p (p ^ j).factorial := by
  rw [← TauCeti.sub_one_mul_padicValNat_factorial_pow p j,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.out.one_lt)]

private lemma expTaylorRatSlope_eq_neg_padicValNat_div (j : ℕ) :
    expTaylorRatSlope p j = -(padicValNat p (p ^ j).factorial : ℚ) / (p ^ j : ℚ) := by
  rw [expTaylorRatSlope_def, prime_pow_sub_one_div_eq_padicValNat_factorial]

private lemma geom_sum_prime_pow_mul_sub_one (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), p ^ i) * (p - 1) = p ^ (j + 1) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_tsub, mul_one, ← pow_succ]
    have h1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow (j + 1) p hp.out.pos
    have h2 : p ^ (j + 1) ≤ p ^ (j + 1 + 1) :=
      Nat.pow_le_pow_right hp.out.pos (Nat.le_succ (j + 1))
    omega

private lemma coprime_prime_pow_sub_one_div {j : ℕ} (hj : 1 ≤ j) :
    ((p ^ j - 1) / (p - 1)).Coprime (p ^ j) := by
  rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hdiv : (p ^ (k + 1) - 1) / (p - 1) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    rw [← geom_sum_prime_pow_mul_sub_one (p := p) k,
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.out.one_lt)]
  rw [hdiv, Finset.sum_range_succ', pow_zero]
  exact fun h ↦ hp.out.not_dvd_one
    ((Nat.dvd_add_right (Finset.dvd_sum fun i _ ↦ dvd_pow_self p (Nat.succ_ne_zero i))).mp h)

/-- For every prime $p$ and every $j \in \mathbb{N}$, the rational slope
`PowerSeries.expTaylorRatSlope p j` has reduced denominator $p^j$. -/
theorem den_expTaylorRatSlope (j : ℕ) : (expTaylorRatSlope p j).den = p ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · set g : ℕ := (p ^ j - 1) / (p - 1)
    have hq : expTaylorRatSlope p j = ((-(g : ℤ) : ℤ) : ℚ) / (((p ^ j : ℕ) : ℤ) : ℚ) := by
      rw [expTaylorRatSlope_def, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow]
    have hden_pos : (0 : ℤ) < ((p ^ j : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos hp.out.pos j)
    have hcop : Nat.Coprime (-(g : ℤ)).natAbs ((p ^ j : ℕ) : ℤ).natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
      exact coprime_prime_pow_sub_one_div (p := p) hj
    exact Int.natCast_inj.mp (hq ▸ Rat.den_div_eq_of_coprime hden_pos hcop)

/-- For every prime $p$, the rational slope sequence `PowerSeries.expTaylorRatSlope p` is strictly
decreasing in $j$. -/
theorem strictAnti_expTaylorRatSlope : StrictAnti (expTaylorRatSlope p) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1_pos : (0 : ℚ) < (p - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  have hcast (m : ℕ) : (((p ^ m - 1) / (p - 1) : ℕ) : ℚ) =
      ((p : ℚ) ^ m - 1) / (p - 1 : ℕ) := by
    rw [eq_div_iff hp1_pos.ne']
    have hmul := TauCeti.sub_one_mul_padicValNat_factorial_pow p m
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    have hcast_eq := congrArg (Nat.cast (R := ℚ)) hmul
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast_eq
    rw [prime_pow_sub_one_div_eq_padicValNat_factorial (p := p), ← hcast_eq, mul_comm]
  have hdiff : expTaylorRatSlope p j - expTaylorRatSlope p (j + 1) = 1 / (p : ℚ) ^ (j + 1) := by
    rw [expTaylorRatSlope_def, expTaylorRatSlope_def, hcast j, hcast (j + 1)]
    have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
    have hp1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := hp1_pos.ne'
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one] at hp1_ne ⊢
    field_simp
    ring
  linarith [show (0 : ℚ) < 1 / (p : ℚ) ^ (j + 1) by positivity]

end PrimeSlope

end SlopeArithmetic

section ColemanPolygon

variable {p : ℕ} [hp : Fact p.Prime]

private def prependSlopeData (L : ℕ) (s : ℝ) (d : FiniteSlopeData ℝ)
    (hle : ∀ i, s ≤ d.slope i) : FiniteSlopeData ℝ where
  start := 0
  initialHeight := 0
  length := L + d.length
  slope i := if h : (i : ℕ) < L then s else d.slope ⟨(i : ℕ) - L, by omega⟩
  monotone i j hij := by
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact hle _
    · omega
    · exact d.monotone (Fin.mk_le_mk.mpr (by omega))

private lemma prefixSum_prependSlopeData_of_le {L : ℕ} {s : ℝ} {d : FiniteSlopeData ℝ}
    (hle : ∀ i, s ≤ d.slope i) {m : ℕ} (hm : m ≤ L) :
    prefixSum m (prependSlopeData L s d hle).slope = (m : ℝ) * s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prefixSum_succ (by dsimp [prependSlopeData]; omega), ih (Nat.le_of_succ_le hm)]
    have hmL : m < L := Nat.lt_of_succ_le hm
    simp [prependSlopeData, hmL, add_one_mul]

private lemma prefixSum_prependSlopeData_add {L : ℕ} {s : ℝ} {d : FiniteSlopeData ℝ}
    (hle : ∀ i, s ≤ d.slope i) {t : ℕ} (ht : t ≤ d.length) :
    prefixSum (L + t) (prependSlopeData L s d hle).slope =
      (L : ℝ) * s + prefixSum t d.slope := by
  induction t with
  | zero => simp [prefixSum_prependSlopeData_of_le hle le_rfl]
  | succ t ih =>
    rw [Nat.add_succ, prefixSum_succ (by dsimp [prependSlopeData]; omega),
      ih (Nat.le_of_succ_le ht), prefixSum_succ ht]
    have hnot : ¬ L + t < L := by omega
    simp [prependSlopeData, hnot, add_assoc]

private lemma heights_prependSlopeData_of_le {L : ℕ} {s : ℝ} {d : FiniteSlopeData ℝ}
    (hle : ∀ i, s ≤ d.slope i) {m : ℕ} (hm : m ≤ L) :
    (prependSlopeData L s d hle).heights m = (((m : ℝ) * s : ℝ) : WithTop ℝ) := by
  have h := (prependSlopeData L s d hle).heights_start_add
    (hm.trans (Nat.le_add_right L d.length))
  rw [prefixSum_prependSlopeData_of_le hle hm] at h
  change (prependSlopeData L s d hle).heights (0 + m) =
    ((0 + (m : ℝ) * s : ℝ) : WithTop ℝ) at h
  rwa [zero_add, zero_add] at h

private lemma heights_prependSlopeData_add {L : ℕ} {s : ℝ} {d : FiniteSlopeData ℝ}
    (hs0 : d.start = 0) (hi0 : d.initialHeight = 0)
    (hle : ∀ i, s ≤ d.slope i) (t : ℕ) :
    (prependSlopeData L s d hle).heights (L + t) =
      (((L : ℝ) * s : ℝ) : WithTop ℝ) + d.heights t := by
  by_cases ht : t ≤ d.length
  · have h1 := (prependSlopeData L s d hle).heights_start_add (Nat.add_le_add_left ht L)
    have h2 := d.heights_start_add ht
    rw [hs0, hi0, zero_add, zero_add] at h2
    rw [prefixSum_prependSlopeData_add hle ht] at h1
    change (prependSlopeData L s d hle).heights (0 + (L + t)) =
      ((0 + ((L : ℝ) * s + prefixSum t d.slope) : ℝ) : WithTop ℝ) at h1
    rw [zero_add, zero_add, WithTop.coe_add, ← h2] at h1
    exact h1
  · rw [(prependSlopeData L s d hle).heights_eq_top_iff.mpr
        (Or.inr (by dsimp [prependSlopeData]; omega)),
      d.heights_eq_top_iff.mpr (Or.inr (by omega)), WithTop.add_top]

private lemma slopeMultiset_prependSlopeData (L : ℕ) (s : ℝ) (d : FiniteSlopeData ℝ)
    (hle : ∀ i, s ≤ d.slope i) :
    (prependSlopeData L s d hle).slopeMultiset = Multiset.replicate L s + d.slopeMultiset := by
  classical
  ext m
  rw [FiniteSlopeData.count_slopeMultiset, Multiset.count_add, Multiset.count_replicate,
    FiniteSlopeData.count_slopeMultiset,
    ← Finset.card_filter_add_card_filter_not
      (fun i : Fin (prependSlopeData L s d hle).length ↦ (i : ℕ) < L)]
  congr 1
  · rw [show (if s = m then L else 0) =
        ((Finset.univ : Finset (Fin L)).filter (fun _ ↦ s = m)).card by
      rw [Finset.filter_const]; split_ifs <;> simp]
    refine (Finset.card_bij
      (fun (i : Fin L) _ ↦
        (⟨i, by have := i.isLt; dsimp [prependSlopeData]; omega⟩ :
          Fin (prependSlopeData L s d hle).length))
      (fun i hi ↦ ?_) (fun i _ j _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by simp [prependSlopeData, i.isLt, hi], i.isLt⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      simpa [prependSlopeData, hi.2] using hi.1
  · refine (Finset.card_bij
      (fun (j : Fin d.length) _ ↦
        (⟨L + j, by have := j.isLt; dsimp [prependSlopeData]; omega⟩ :
          Fin (prependSlopeData L s d hle).length))
      (fun j hj ↦ ?_)
      (fun i _ j _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun i hi ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hnot : ¬ L + (j : ℕ) < L := by omega
      exact ⟨by simpa [prependSlopeData, hnot] using hj, hnot⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : (i : ℕ) - L < d.length := by
        have := i.isLt; dsimp [prependSlopeData] at this; omega
      refine ⟨⟨(i : ℕ) - L, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext (by change L + ((i : ℕ) - L) = (i : ℕ); omega)⟩
      simpa [prependSlopeData, hi.2] using hi.1

private lemma not_prime_dvd_factorial_of_lt {q c : ℕ} (hq : q.Prime) (hc : c < q) :
    ¬ q ∣ c.factorial := by
  induction c with
  | zero => exact hq.not_dvd_one
  | succ c ih =>
    rw [Nat.factorial_succ, hq.dvd_mul, not_or]
    exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos c) hc, ih (Nat.lt_of_succ_lt hc)⟩

private lemma padicValNat_one_eq_zero : padicValNat p 1 = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hp.out.not_dvd_one]

private lemma padicValNat_factorial_mul_prime_pow_add {c k u : ℕ} (hc : c < p) (hu : u < p ^ k) :
    padicValNat p (c * p ^ k + u).factorial =
      c * padicValNat p (p ^ k).factorial + padicValNat p u.factorial := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have hdiv_c : (c * p ^ k + u) / p ^ k = c := by
    rw [add_comm, Nat.add_mul_div_right _ _ hpk_pos, Nat.div_eq_of_lt hu, zero_add]
  have hc_val : padicValNat p c.factorial = 0 := by
    rw [Nat.padicValNat_def,
      multiplicity_eq_zero_of_not_dvd (not_prime_dvd_factorial_of_lt hp.out hc)]
  have h1_val : padicValNat p ((p ^ k) / p ^ k).factorial = 0 := by
    rw [Nat.div_self hpk_pos, Nat.factorial_one, padicValNat_one_eq_zero]
  have hu_val : padicValNat p (u / p ^ k).factorial = 0 := by
    rw [Nat.div_eq_of_lt hu, Nat.factorial_zero, padicValNat_one_eq_zero]
  rw [TauCeti.padicValNat_factorial_eq_add_sum p (c * p ^ k + u) k,
    TauCeti.padicValNat_factorial_eq_add_sum p (p ^ k) k,
    TauCeti.padicValNat_factorial_eq_add_sum p u k,
    hdiv_c, hc_val, h1_val, hu_val, zero_add, zero_add, zero_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i + 1 ≤ k := Finset.mem_range.mp hi
  have hdvd : p ^ (i + 1) ∣ p ^ k := pow_dvd_pow p hik
  obtain ⟨q, hq⟩ := hdvd
  have hpi_pos : 0 < p ^ (i + 1) := pow_pos hp.out.pos (i + 1)
  have hdiv_q : p ^ k / p ^ (i + 1) = q := by
    rw [hq, Nat.mul_div_right _ hpi_pos]
  rw [hdiv_q, show c * p ^ k + u = u + (c * q) * p ^ (i + 1) by rw [hq]; ring,
    Nat.add_mul_div_right _ _ hpi_pos, add_comm]

private lemma padicRealValuation_coeff_trunc_exp_eq {n m : ℕ} (hm : m ≤ n) :
    padicRealValuation p ((PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])).coeff m) =
      ((-(padicValNat p m.factorial : ℝ) : ℝ) : WithTop ℝ) := by
  have hpnz : (algebraMap ℚ ℚ_[p] (1 / (m.factorial : ℚ))) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr
      (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
  rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hm), PowerSeries.coeff_exp,
    padicRealValuation_eq_map, Padic.addValuation.apply hpnz, WithTop.map_coe,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Padic.valuation_ratCast, one_div,
    padicValRat.inv, padicValRat.of_nat, ← Nat.padicValNat_def, Int.cast_neg, Int.cast_natCast]

private lemma mul_expTaylorRatSlope_le_neg_padicValNat_factorial {k u : ℕ} (hu : u ≤ p ^ k) :
    (u : ℝ) * (expTaylorRatSlope p k : ℝ) ≤ -(padicValNat p u.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · rw [Nat.factorial_zero, padicValNat_one_eq_zero]
    simp
  have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  have hpk_pos : (0 : ℝ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos hp.out.pos k
  have hs1 : 1 ≤ (p.digits u).sum := by
    have := Nat.getLast_digit_ne_zero p hu_pos.ne'
    have := List.le_sum_of_mem
      (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := p).mpr hu_pos.ne'))
    omega
  have hleg : (p - 1) * padicValNat p u.factorial = u - (p.digits u).sum := by
    rw [Nat.padicValNat_def]
    exact hp.out.sub_one_mul_multiplicity_factorial
  have hle_nat : padicValNat p u.factorial * p ^ k ≤ u * padicValNat p (p ^ k).factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.out.one_lt)
    calc (p - 1) * (padicValNat p u.factorial * p ^ k)
        = ((p - 1) * padicValNat p u.factorial) * p ^ k := by ring
      _ = (u - (p.digits u).sum) * p ^ k := by rw [hleg]
      _ ≤ (u - 1) * p ^ k := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hs1 u)
      _ ≤ u * (p ^ k - 1) := by
          rw [Nat.sub_mul, one_mul, mul_tsub, mul_one]
          exact Nat.sub_le_sub_left hu (u * p ^ k)
      _ = u * ((p - 1) * padicValNat p (p ^ k).factorial) := by
          rw [TauCeti.sub_one_mul_padicValNat_factorial_pow]
      _ = (p - 1) * (u * padicValNat p (p ^ k).factorial) := by ring
  have hle_real : (padicValNat p u.factorial : ℝ) * (p : ℝ) ^ k ≤
      (u : ℝ) * (padicValNat p (p ^ k).factorial : ℝ) := by exact_mod_cast hle_nat
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast pow_pos hp.out.pos k
  rw [expTaylorRatSlope_eq_neg_padicValNat_div]
  push_cast
  rw [mul_div_assoc', div_le_iff₀ hp_pow_pos]
  linarith

private lemma prependSlopeData_heights_eq_newtonPolygon_trunc_exp {k a r n : ℕ}
    (hn_eq : a * p ^ k + r = n) (ha_lt : a < p) (hr_lt : r < p ^ k)
    {dr : FiniteSlopeData ℝ} (hdr_s : dr.start = 0) (hdr_i : dr.initialHeight = 0)
    (hdr_h : dr.heights =
      (PowerSeries.trunc (r + 1) (PowerSeries.exp ℚ_[p])).newtonPolygon (padicRealValuation p))
    (hle_dr : ∀ i : Fin dr.length, (expTaylorRatSlope p k : ℝ) ≤ dr.slope i) :
    (prependSlopeData (a * p ^ k) (expTaylorRatSlope p k : ℝ) dr hle_dr).heights =
      (PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])).newtonPolygon (padicRealValuation p) := by
  set v := padicRealValuation p
  set sk : ℝ := (expTaylorRatSlope p k : ℝ)
  have hpk_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have hapk_le_n : a * p ^ k ≤ n := hn_eq ▸ Nat.le_add_right _ _
  have hpk_mul_sk : (p : ℝ) ^ k * sk = -(padicValNat p (p ^ k).factorial : ℝ) := by
    dsimp [sk]; rw [expTaylorRatSlope_eq_neg_padicValNat_div]; push_cast
    have hne : (p : ℝ) ^ k ≠ 0 := by exact_mod_cast hpk_pos.ne'
    field_simp
  have ha_mul_sk : ((a * p ^ k : ℕ) : ℝ) * sk = -(a * (padicValNat p (p ^ k).factorial : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, hpk_mul_sk, mul_neg]
  let d := prependSlopeData (a * p ^ k) sk dr hle_dr
  set En := PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])
  set Er := PowerSeries.trunc (r + 1) (PowerSeries.exp ℚ_[p])
  have hminor : d.heights ≤ fun m ↦ v (En.coeff m) := fun m ↦ by
    dsimp only [d, v, En]
    rcases lt_or_ge m (a * p ^ k) with hm_lt | hm_ge
    · rw [heights_prependSlopeData_of_le hle_dr hm_lt.le,
        padicRealValuation_coeff_trunc_exp_eq (hm_lt.le.trans hapk_le_n), WithTop.coe_le_coe]
      set c := m / p ^ k; set u := m % p ^ k
      have hm_eq : c * p ^ k + u = m := by dsimp [c, u]; rw [mul_comm]; exact Nat.div_add_mod _ _
      have hc_lt : c < p :=
        ((Nat.div_lt_iff_lt_mul hpk_pos).mpr (mul_comm a (p ^ k) ▸ hm_lt)).trans ha_lt
      have hu_lt : u < p ^ k := Nat.mod_lt m hpk_pos
      rw [← hm_eq, padicValNat_factorial_mul_prime_pow_add hc_lt hu_lt]; push_cast
      have hcs : ((c : ℝ) * (p : ℝ) ^ k) * sk =
          -(c : ℝ) * (padicValNat p (p ^ k).factorial : ℝ) := by
        rw [mul_assoc, hpk_mul_sk]; ring
      linarith [mul_expTaylorRatSlope_le_neg_padicValNat_factorial (p := p) hu_lt.le]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
      rw [heights_prependSlopeData_add hdr_s hdr_i hle_dr t, hdr_h, ha_mul_sk]
      by_cases htr : t ≤ r
      · have hle_n : a * p ^ k + t ≤ n := hn_eq ▸ Nat.add_le_add_left htr _
        refine (add_le_add_right (Er.newtonPolygon_le v t) _).trans_eq ?_
        dsimp only [v, Er]
        rw [padicRealValuation_coeff_trunc_exp_eq htr, padicRealValuation_coeff_trunc_exp_eq hle_n,
          padicValNat_factorial_mul_prime_pow_add ha_lt (htr.trans_lt hr_lt), ← WithTop.coe_add,
          WithTop.coe_eq_coe]
        push_cast; ring
      · have : n < a * p ^ k + t := by rw [← hn_eq]; omega
        rw [PowerSeries.coeff_trunc, ite_eq_right (by omega), (padicRealValuation p).map_zero]
        exact le_top
  have hle_np : d.heights ≤ En.newtonPolygon v :=
    Polynomial.le_newtonPolygon d.isConvexSeq_heights hminor
  refine funext fun m ↦ le_antisymm (hle_np m) ?_
  rcases le_or_gt m (a * p ^ k) with hm_le | hm_gt
  · have hd0 : d.heights 0 = ((0 + sk * (0 : ℕ) : ℝ) : WithTop ℝ) := by
      dsimp only [d]; rw [heights_prependSlopeData_of_le hle_dr (Nat.zero_le _)]; simp
    have h0_eq : En.newtonPolygon v 0 = ((0 + sk * (0 : ℕ) : ℝ) : WithTop ℝ) :=
      le_antisymm (by simp [En, coeff_zero_trunc_exp]) (hd0 ▸ hle_np 0)
    have hd_apk : d.heights (a * p ^ k) = ((0 + sk * (a * p ^ k : ℕ) : ℝ) : WithTop ℝ) := by
      dsimp only [d]; rw [heights_prependSlopeData_of_le hle_dr le_rfl, WithTop.coe_eq_coe]; ring
    have hapk_eq : En.newtonPolygon v (a * p ^ k) =
        ((0 + sk * (a * p ^ k : ℕ) : ℝ) : WithTop ℝ) := by
      refine le_antisymm ((En.newtonPolygon_le v (a * p ^ k)).trans_eq ?_)
        (hd_apk ▸ hle_np (a * p ^ k))
      dsimp only [v, En]
      rw [padicRealValuation_coeff_trunc_exp_eq hapk_le_n, show a * p ^ k = a * p ^ k + 0 by omega,
        padicValNat_factorial_mul_prime_pow_add ha_lt hpk_pos, Nat.factorial_zero,
        padicValNat_one_eq_zero, add_zero, WithTop.coe_eq_coe]
      have ha_mul_sk' : (a : ℝ) * (p : ℝ) ^ k * sk =
          -(a * (padicValNat p (p ^ k).factorial : ℝ)) := by rw [mul_assoc, hpk_mul_sk, mul_neg]
      push_cast; linarith [ha_mul_sk']
    have hd_m : d.heights m = ((0 + sk * (m : ℕ) : ℝ) : WithTop ℝ) := by
      dsimp only [d]; rw [heights_prependSlopeData_of_le hle_dr hm_le, WithTop.coe_eq_coe]; ring
    exact ((En.isConvexSeq_newtonPolygon v).eq_affine_of_affine_le h0_eq hapk_eq
      (Nat.zero_le m) hm_le (hd_m ▸ hle_np m)).trans_le hd_m.symm.le
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm_gt.le
    set C : ℝ := a * (padicValNat p (p ^ k).factorial : ℝ)
    let G : ℕ → WithTop ℝ := fun u ↦
      En.newtonPolygon v (u + a * p ^ k) + ((C + 0 * (u : ℝ) : ℝ) : WithTop ℝ)
    have hG_conv : IsConvexSeq G :=
      ((En.isConvexSeq_newtonPolygon v).comp_add_right (a * p ^ k)).add_affine C 0
    have hG_minor : G ≤ fun u ↦ v (Er.coeff u) := fun u ↦ by
      dsimp only [G, v, Er]
      by_cases hur : u ≤ r
      · have hle_n : a * p ^ k + u ≤ n := hn_eq ▸ Nat.add_le_add_left hur _
        refine (add_le_add_left (En.newtonPolygon_le v (u + a * p ^ k)) _).trans_eq ?_
        dsimp only [v, En]
        rw [add_comm u (a * p ^ k), padicRealValuation_coeff_trunc_exp_eq hle_n,
          padicRealValuation_coeff_trunc_exp_eq hur,
          padicValNat_factorial_mul_prime_pow_add ha_lt (hur.trans_lt hr_lt), ← WithTop.coe_add,
          WithTop.coe_eq_coe]
        dsimp [C]; push_cast; ring
      · rw [PowerSeries.coeff_trunc, ite_eq_right (by omega), (padicRealValuation p).map_zero]
        exact le_top
    have hGt : G t ≤ dr.heights t := hdr_h.symm ▸ Polynomial.le_newtonPolygon hG_conv hG_minor t
    rw [heights_prependSlopeData_add hdr_s hdr_i hle_dr t, ha_mul_sk]
    dsimp only [G] at hGt; rw [add_comm (a * p ^ k) t]
    cases hval : En.newtonPolygon v (t + a * p ^ k) with
    | top => rw [hval, top_add] at hGt; rw [top_le_iff.mp hGt, WithTop.add_top]
    | coe x =>
      rw [hval] at hGt
      cases hdr_t : dr.heights t with
      | top => simp
      | coe y =>
        rw [hdr_t, ← WithTop.coe_add, WithTop.coe_le_coe] at hGt
        rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith

private lemma exists_finiteSlopeData_trunc_exp_padic (n : ℕ) :
    ∃ d : FiniteSlopeData ℝ,
      d.start = 0 ∧ d.initialHeight = 0 ∧
      d.heights = (PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])).newtonPolygon
        (padicRealValuation p) ∧
      d.slopeMultiset = ∑ j ∈ Finset.range (Nat.log p n + 1),
        Multiset.replicate (((n / p ^ j) % p) * p ^ j) (expTaylorRatSlope p j : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · let d0 : FiniteSlopeData ℝ := ⟨0, 0, 0, Fin.elim0, fun i ↦ i.elim0⟩
      refine ⟨d0, rfl, rfl, ?_, by simp [d0]⟩
      have htrunc0 : PowerSeries.trunc (0 + 1) (PowerSeries.exp ℚ_[p]) = 1 := by
        ext m; rw [PowerSeries.coeff_trunc, Polynomial.coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · simp [hm.ne']
      rw [htrunc0]; funext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa [d0] using d0.heights_start
      · rw [d0.heights_eq_top_iff.mpr (Or.inr (by simp [d0]; omega)),
          Polynomial.newtonPolygon_eq_top_of_natDegree_lt _ _ (by simp [hm])]
    · have hp1 : 1 < p := hp.out.one_lt
      set k := Nat.log p n; set a := n / p ^ k; set r := n % p ^ k
      have hpk_pos : 0 < p ^ k := pow_pos hp.out.pos k
      have hpk_le : p ^ k ≤ n := Nat.pow_log_le_self p hn_pos.ne'
      have hn_lt : n < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp1 n
      have hn_eq : a * p ^ k + r = n := by dsimp [a, r]; rw [mul_comm]; exact Nat.div_add_mod _ _
      have ha_lt : a < p := (Nat.div_lt_iff_lt_mul hpk_pos).mpr (by rwa [mul_comm, ← pow_succ])
      have hr_lt : r < p ^ k := Nat.mod_lt n hpk_pos
      obtain ⟨dr, hdr_s, hdr_i, hdr_h, hdr_m⟩ := ih r (hr_lt.trans_le hpk_le)
      have hle_dr : ∀ i : Fin dr.length, (expTaylorRatSlope p k : ℝ) ≤ dr.slope i := fun i ↦ by
        have hmem : dr.slope i ∈ dr.slopeMultiset := FiniteSlopeData.mem_slopeMultiset.mpr ⟨i, rfl⟩
        rw [hdr_m] at hmem
        obtain ⟨j, hj_mem, hj_rep⟩ := Multiset.mem_sum.mp hmem
        have hr_ne : r ≠ 0 := fun hr0 ↦ by rw [hr0] at hj_rep; simp at hj_rep
        have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem))
          ((Nat.log_lt_iff_lt_pow hp1 hr_ne).mpr hr_lt)
        rw [Multiset.eq_of_mem_replicate hj_rep]
        exact Rat.cast_mono (strictAnti_expTaylorRatSlope hjk).le
      refine ⟨prependSlopeData (a * p ^ k) (expTaylorRatSlope p k : ℝ) dr hle_dr, rfl, rfl,
        prependSlopeData_heights_eq_newtonPolygon_trunc_exp hn_eq ha_lt hr_lt hdr_s hdr_i hdr_h
          hle_dr, ?_⟩
      rw [slopeMultiset_prependSlopeData, hdr_m, add_comm]
      conv_rhs => rw [Finset.sum_range_succ]
      congr 1
      · have hdigit_eq : ∀ j < k, (n / p ^ j) % p = (r / p ^ j) % p := fun j hj ↦ by
          obtain ⟨q, hq⟩ := show p ^ j * p ∣ p ^ k by rw [← pow_succ]; exact pow_dvd_pow p hj
          rw [← hn_eq, hq, show a * (p ^ j * p * q) + r = r + (a * q * p) * p ^ j by ring,
            Nat.add_mul_div_right _ _ (pow_pos hp.out.pos j), Nat.add_mul_mod_self_right]
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · rw [hr0]
          simp only [Nat.zero_div, Nat.zero_mod, zero_mul, Multiset.replicate_zero,
            Finset.sum_const_zero]
          exact (Finset.sum_eq_zero fun j hj ↦ by
            rw [hdigit_eq j (Finset.mem_range.mp hj), hr0, Nat.zero_div, Nat.zero_mod, zero_mul,
              Multiset.replicate_zero]).symm
        · have hlog_le : Nat.log p r + 1 ≤ k := (Nat.log_lt_iff_lt_pow hp1 hr_pos.ne').mpr hr_lt
          refine (Finset.sum_subset (Finset.range_mono hlog_le) fun j _ hj_not ↦ ?_).trans
            (Finset.sum_congr rfl fun j hj ↦ by rw [hdigit_eq j (Finset.mem_range.mp hj)])
          have hlt_pow : r < p ^ j := Nat.lt_pow_of_log_lt hp1 (by simp at hj_not; omega)
          rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod, zero_mul, Multiset.replicate_zero]
      · dsimp [a, k]; rw [Nat.mod_eq_of_lt ha_lt]

/-- **Coleman's base-$p$ Newton slope formula for exponential Taylor polynomials.** For every prime
$p$ and every $n \in \mathbb{N}$, the finite Newton slope multiset of
`PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])` with respect to `padicRealValuation p` is
$\sum_{j=0}^{\lfloor \log_p n \rfloor} \mathrm{replicate}((\lfloor n / p^j \rfloor \bmod p) p^j,
q_{p, j})$. -/
theorem newtonSlopes_trunc_exp_padic (n : ℕ) :
    (PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])).newtonSlopes (padicRealValuation p) =
      ∑ j ∈ Finset.range (Nat.log p n + 1),
        Multiset.replicate (((n / p ^ j) % p) * p ^ j) (expTaylorRatSlope p j : ℝ) := by
  obtain ⟨d, -, -, hd_h, hd_m⟩ := exists_finiteSlopeData_trunc_exp_padic (p := p) n
  rw [Polynomial.newtonSlopes_eq_slopeMultiset hd_h, hd_m]

/-- **Coleman--Dumas primitive lattice multiplicity of exponential Taylor polynomials.** For every
prime $p$ and all $n, j \in \mathbb{N}$, the Dumas primitive lattice multiplicity of
`PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])` at slope `expTaylorRatSlope p j` equals the
$j$-th base-$p$ digit $\lfloor n / p^j \rfloor \bmod p$ of $n$. -/
theorem newtonLatticeMultiplicity_trunc_exp_padic (n j : ℕ) :
    (PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])).newtonLatticeMultiplicity
        (padicRealValuation p) (expTaylorRatSlope p j) =
      (n / p ^ j) % p := by
  classical
  rw [Polynomial.newtonLatticeMultiplicity_def, newtonSlopes_trunc_exp_padic,
    den_expTaylorRatSlope, Multiset.count_sum']
  by_cases hj : j ∈ Finset.range (Nat.log p n + 1)
  · rw [Finset.sum_eq_single j
      (fun i _ hij ↦ Multiset.count_eq_zero.mpr fun hmem ↦
        hij (strictAnti_expTaylorRatSlope.injective
          (Rat.cast_injective (Multiset.eq_of_mem_replicate hmem).symm)))
      (fun hnot ↦ (hnot hj).elim),
      Multiset.count_replicate_self, Nat.mul_div_cancel _ (pow_pos hp.out.pos j)]
  · have hsum0 : ∑ i ∈ Finset.range (Nat.log p n + 1),
        (Multiset.replicate (((n / p ^ i) % p) * p ^ i) (expTaylorRatSlope p i : ℝ)).count
          (expTaylorRatSlope p j : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Multiset.count_eq_zero.mpr fun hmem ↦
        hj (strictAnti_expTaylorRatSlope.injective
          (Rat.cast_injective (Multiset.eq_of_mem_replicate hmem)) ▸ hi)
    rw [hsum0, Nat.zero_div]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt : n < p ^ j :=
        Nat.lt_pow_of_log_lt hp.out.one_lt (by simp at hj; omega)
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- Every rational Newton slope of `PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])` is of the
form `expTaylorRatSlope p j` for some $0 \le j \le \lfloor \log_p n \rfloor$. -/
theorem ratNewtonSlopes_trunc_exp_padic_subset (n : ℕ) :
    (PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])).ratNewtonSlopes (padicRealValuation p) ⊆
      (Finset.range (Nat.log p n + 1)).image (expTaylorRatSlope p) := by
  intro q hq
  rw [Polynomial.mem_ratNewtonSlopes_iff, newtonSlopes_trunc_exp_padic] at hq
  obtain ⟨j, hj_mem, hj_rep⟩ := Multiset.mem_sum.mp hq
  exact Finset.mem_image.mpr
    ⟨j, hj_mem, (Rat.cast_injective (Multiset.eq_of_mem_replicate hj_rep)).symm⟩

end ColemanPolygon

section SchurIrreducibility

private lemma base_digits_sum_lt_pow {p : ℕ} (hp : 0 < p) (b : ℕ → ℕ) :
    ∀ L : ℕ, (∀ i < L, b i < p) → ∑ i ∈ Finset.range L, b i * p ^ i < p ^ L
  | 0, _ => by simp
  | L + 1, hb => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := base_digits_sum_lt_pow hp b L fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)
    have hbL : b L + 1 ≤ p := hb L (Nat.lt_succ_self L)
    calc ∑ i ∈ Finset.range L, b i * p ^ i + b L * p ^ L
        < p ^ L + b L * p ^ L := Nat.add_lt_add_right ih _
      _ = (b L + 1) * p ^ L := by ring
      _ ≤ p * p ^ L := Nat.mul_le_mul_right _ hbL

private lemma base_digit_extract {p : ℕ} (hp : 0 < p) (b : ℕ → ℕ) :
    ∀ L : ℕ, (∀ i < L, b i < p) → ∀ j < L,
      ((∑ i ∈ Finset.range L, b i * p ^ i) / p ^ j) % p = b j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | L + 1, hb, j, hj => by
    rw [Finset.sum_range_succ]
    have hprev : ∀ i < L, b i < p := fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)
    have hsum_lt : ∑ i ∈ Finset.range L, b i * p ^ i < p ^ L :=
      base_digits_sum_lt_pow hp b L hprev
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjL
    · rw [Nat.add_mul_div_right _ _ (pow_pos hp j), Nat.div_eq_of_lt hsum_lt, zero_add,
        Nat.mod_eq_of_lt (hb j (Nat.lt_succ_self j))]
    · have hdvd : p ^ j * p ∣ p ^ L := by
        rw [← pow_succ]
        exact pow_dvd_pow p hjL
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, show ∑ i ∈ Finset.range L, b i * p ^ i + b L * (p ^ j * p * q) =
          (∑ i ∈ Finset.range L, b i * p ^ i) + (b L * q * p) * p ^ j by ring,
        Nat.add_mul_div_right _ _ (pow_pos hp j), Nat.add_mul_mod_self_right]
      exact base_digit_extract hp b L hprev j hjL

private lemma two_le_choose_of_lt {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) : 2 ≤ n.choose d := by
  rcases d with _ | c
  · omega
  rcases n with _ | m
  · omega
  rw [Nat.choose_succ_succ m c]
  have h1 : 0 < m.choose c := Nat.choose_pos (by omega)
  have h2 : 0 < m.choose c.succ := Nat.choose_pos (by omega)
  omega

/-- **Schur's theorem for truncated exponential polynomials over $\mathbb{Q}$ (via Coleman--Dumas
and Lucas).** For every integer $n \ge 1$, `PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ)` is
irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_trunc_exp_rat {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ)) := by
  set E : ℚ[X] := PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ)
  have hdegE : E.natDegree = n := natDegree_trunc_exp n
  have hnotUnit : ¬ IsUnit E := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine irreducible_iff.mpr ⟨hnotUnit, fun g h hE ↦ ?_⟩
  by_contra! hnu
  obtain ⟨hg_nu, hh_nu⟩ := hnu
  have hE_ne : E ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hE ▸ hE_ne)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hE ▸ hE_ne)
  have hg_pos : 1 ≤ g.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hg_nu <| by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by rintro hzero; exact hg_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hzero, map_zero])))
  have hh_pos : 1 ≤ h.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hh_nu <| by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by rintro hzero; exact hh_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hzero, map_zero])))
  have hsum_deg : g.natDegree + h.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hE, hdegE]
  set d := g.natDegree
  have hdn : d < n := by omega
  have hchoose_ge : 2 ≤ n.choose d := two_le_choose_of_lt hg_pos hdn
  set p := (n.choose d).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n.choose d := Nat.minFac_dvd _
  let _ : Fact p.Prime := ⟨hp_prime⟩
  set Ep : ℚ_[p][X] := PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ_[p])
  set gp : ℚ_[p][X] := g.map (algebraMap ℚ ℚ_[p])
  have hEp_map : E.map (algebraMap ℚ ℚ_[p]) = Ep := by
    dsimp [E, Ep]
    rw [← PowerSeries.trunc_map, PowerSeries.map_exp]
  have hdvd_p : gp ∣ Ep := ⟨h.map (algebraMap ℚ ℚ_[p]), by rw [← hEp_map, hE, Polynomial.map_mul]⟩
  have hgp_deg : gp.natDegree = d := Polynomial.natDegree_map_eq_of_injective
    (algebraMap ℚ ℚ_[p]).injective g
  have hEp0 : Ep.coeff 0 ≠ 0 := by
    rw [coeff_zero_trunc_exp]
    exact one_ne_zero
  have hint : ∀ x : ℚ_[p], x ≠ 0 → ∃ z : ℤ, padicRealValuation p x = ((z : ℝ) : WithTop ℝ) :=
    fun _ hx ↦ exists_int_padicRealValuation hx
  have hEp_ne_top : Ep.newtonPolygon (padicRealValuation p) ≠ ⊤ :=
    Polynomial.newtonPolygon_ne_top_of_ne_zero
      (AddValuation.eq_zero_of_eq_top_of_forall_ne_zero hint)
      (fun h0 ↦ hEp0 (by rw [h0, Polynomial.coeff_zero]))
  set L := Nat.log p n + 1
  set b : ℕ → ℕ := fun j ↦
    gp.newtonLatticeMultiplicity (padicRealValuation p) (expTaylorRatSlope p j)
  have hb_le : ∀ j, b j ≤ (n / p ^ j) % p := fun j ↦
    (Polynomial.newtonLatticeMultiplicity_le_of_dvd hEp_ne_top hdvd_p _).trans_eq
      (newtonLatticeMultiplicity_trunc_exp_padic n j)
  have hb_lt : ∀ j, b j < p := fun j ↦ (hb_le j).trans_lt (Nat.mod_lt _ hp_prime.pos)
  have hd_sum : d = ∑ j ∈ Finset.range L, b j * p ^ j := by
    have hdumas := Polynomial.natDegree_eq_sum_newtonLatticeMultiplicity_mul_den_of_dvd
      hint hEp0 hdvd_p
    rw [hgp_deg] at hdumas
    rw [hdumas, Finset.sum_subset (ratNewtonSlopes_trunc_exp_padic_subset n) fun q _ hnot ↦ by
      have hsub := Polynomial.ratNewtonSlopes_subset_of_dvd hEp_ne_top hdvd_p
      have h0 : gp.newtonLatticeMultiplicity (padicRealValuation p) q = 0 :=
        Nat.eq_zero_of_not_pos (mt (Polynomial.newtonLatticeMultiplicity_pos_iff hint).mp
          fun hmem ↦ hnot (hsub hmem))
      rw [h0, zero_mul]]
    rw [Finset.sum_image (fun i _ j _ hij ↦ strictAnti_expTaylorRatSlope.injective hij)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [den_expTaylorRatSlope]
  have hn_lt_pow : n < p ^ L := Nat.lt_pow_succ_log_self hp_prime.one_lt n
  have hlucas := Choose.choose_modEq_prod_range_choose_nat (p := p) hn_lt_pow
    (hdn.trans hn_lt_pow)
  have hdvd_prod : p ∣ ∏ j ∈ Finset.range L, ((n / p ^ j) % p).choose ((d / p ^ j) % p) :=
    (Nat.ModEq.dvd_iff hlucas dvd_rfl).mp hp_dvd
  obtain ⟨j, hjL, hj_dvd⟩ := hp_prime.prime.exists_mem_finset_dvd hdvd_prod
  have hdj : (d / p ^ j) % p = b j := by
    rw [hd_sum]
    exact base_digit_extract hp_prime.pos b L (fun i _ ↦ hb_lt i) j (Finset.mem_range.mp hjL)
  rw [hdj] at hj_dvd
  have hfac_dvd : ((n / p ^ j) % p).choose (b j) ∣ ((n / p ^ j) % p).factorial :=
    ⟨(b j).factorial * ((n / p ^ j) % p - b j).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (hb_le j)]⟩
  exact not_prime_dvd_factorial_of_lt hp_prime (Nat.mod_lt (n / p ^ j) hp_prime.pos)
    (hj_dvd.trans hfac_dvd)

end SchurIrreducibility

section TwoAdicContrast

/-- **Coleman's $2$-adic reducibility witness at degree $6$.** Although `irreducible_trunc_exp_rat`
proves that $E_6(X) = \sum_{k=0}^6 X^k / k!$ is irreducible over $\mathbb{Q}$, over $\mathbb{Q}_2$
its Newton polygon breaks into two segments of slopes $-3/4$ (length $4$) and $-1/2$ (length $2$),
so $E_6(X)$ factors nontrivially in $\mathbb{Q}_2[X]$. -/
theorem not_irreducible_trunc_seven_exp_two_padic :
    ¬ Irreducible (PowerSeries.trunc (6 + 1) (PowerSeries.exp ℚ_[2])) := by
  set E : ℚ_[2][X] := PowerSeries.trunc (6 + 1) (PowerSeries.exp ℚ_[2])
  set v := padicRealValuation 2
  have hv0 : ∀ x : ℚ_[2], v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  obtain ⟨P, Q, hP0, hQ0, -, hPQ, hP_slopes, hQ_slopes⟩ :=
    Polynomial.exists_mul_newtonSlopes_filter_le v (by norm_num : (1 : ℝ) < 2)
      (fun _ hx ↦ norm_eq_rpow_neg_padicRealValuation hx) (coeff_zero_trunc_exp 6) (-3 / 4 : ℝ)
  have hlog : Nat.log 2 6 = 2 := by decide
  have hslopes : E.newtonSlopes v =
      Multiset.replicate 2 (-1 / 2 : ℝ) + Multiset.replicate 4 (-3 / 4 : ℝ) := by
    rw [newtonSlopes_trunc_exp_padic (p := 2) 6, hlog]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : ((6 / 2 ^ 0) % 2) * 2 ^ 0 = 0 := by decide
    have h1 : ((6 / 2 ^ 1) % 2) * 2 ^ 1 = 2 := by decide
    have h2 : ((6 / 2 ^ 2) % 2) * 2 ^ 2 = 4 := by decide
    have hs1 : (expTaylorRatSlope 2 1 : ℝ) = -1 / 2 := by
      rw [expTaylorRatSlope_def]; norm_num
    have hs2 : (expTaylorRatSlope 2 2 : ℝ) = -3 / 4 := by
      rw [expTaylorRatSlope_def]; norm_num
    rw [h0, h1, h2, hs1, hs2, Multiset.replicate_zero, zero_add]
  have hP_card : (P.newtonSlopes v).card = 4 := by
    rw [hP_slopes, hslopes]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.filter_add,
      Multiset.filter_cons, Multiset.filter_zero]
    norm_num
  have hQ_card : (Q.newtonSlopes v).card = 2 := by
    rw [hQ_slopes, hslopes]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.filter_add,
      Multiset.filter_cons, Multiset.filter_zero]
    norm_num
  have hP_deg : P.natDegree = 4 := by
    have hc := Polynomial.card_newtonSlopes P v hv0
    rw [Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simp [hP0]),
      Nat.sub_zero, hP_card] at hc
    exact hc.symm
  have hQ_deg : Q.natDegree = 2 := by
    have hc := Polynomial.card_newtonSlopes Q v hv0
    rw [Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simp [hQ0]),
      Nat.sub_zero, hQ_card] at hc
    exact hc.symm
  intro hirr
  rcases hirr.isUnit_or_isUnit hPQ.symm with huP | huQ
  · have := Polynomial.natDegree_eq_zero_of_isUnit huP
    omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit huQ
    omega

end TwoAdicContrast

end PowerSeries

namespace Polynomial

/-- **Schur's theorem for `Polynomial.expTaylor` over $\mathbb{Q}$.** For every integer $n \ge 1$,
$E_n(X) = \sum_{k=0}^n \frac{X^k}{k!}$ is irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_expTaylor_rat {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (expTaylor ℚ n) := by
  rw [expTaylor_eq_trunc_exp]
  exact PowerSeries.irreducible_trunc_exp_rat hn

/-- **Schur's theorem for `Polynomial.scaledExpTaylor` over $\mathbb{Q}$.** For every integer
$n \ge 1$, $F_n(X) = \sum_{k=0}^n \frac{n!}{k!} X^k$ is irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_scaledExpTaylor_rat {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (scaledExpTaylor ℚ n) := by
  rw [scaledExpTaylor_eq_C_mul_expTaylor]
  have hu : IsUnit (C (n.factorial : ℚ)) :=
    isUnit_C.mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  exact (associated_unit_mul_left _ _ hu).symm.irreducible (irreducible_expTaylor_rat hn)

/-- **Schur's theorem for `Polynomial.scaledExpTaylor` over $\mathbb{Z}$.** For every integer
$n \ge 1$, the monic polynomial $F_n(X) = \sum_{k=0}^n \frac{n!}{k!} X^k$ is irreducible in
$\mathbb{Z}[X]$. -/
theorem irreducible_scaledExpTaylor_int {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (scaledExpTaylor ℤ n) := by
  rw [(monic_scaledExpTaylor ℤ n).irreducible_iff_irreducible_map_fraction_map (K := ℚ),
    map_scaledExpTaylor]
  exact irreducible_scaledExpTaylor_rat hn

/-- Sharpness witness for the hypothesis $1 \le n$ in Schur's theorem: at $n = 0$,
`Polynomial.expTaylor ℚ 0 = 1` is a unit and therefore not irreducible in $\mathbb{Q}[X]$. -/
theorem not_irreducible_expTaylor_zero : ¬ Irreducible (expTaylor ℚ 0) := by
  rw [expTaylor_zero]
  exact not_irreducible_one

end Polynomial

end

