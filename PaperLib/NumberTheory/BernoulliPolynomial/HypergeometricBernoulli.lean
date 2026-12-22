module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hypergeometric Bernoulli Numbers, Polynomials, and Howard's Zero-Free Disk

This module develops Howard's hypergeometric Bernoulli numbers $B_{N, n} \in \mathbb{Q}$
(`Bernoulli.bernoulliHypergeom`) and polynomials $B_{N, n}(X) \in \mathbb{Q}[X]$
(`Polynomial.bernoulliHypergeom`) via the reciprocal of
$\mathcal{F}_N(X) = \sum_{m=0}^\infty \frac{N!}{(N + m)!} X^m = {}_1F_1(1; N + 1; X)$:

1. **Formal generating series**: `PowerSeries.hypergeomExpTail`, unitness, truncated-exponential
   identity, `Bernoulli.bernoulliHypergeom`, `Polynomial.bernoulliHypergeom`,
   `PowerSeries.hypergeomBernoulli`, and `PowerSeries.hypergeomBernoulliPoly`.
2. **Algebraic identities and recurrences**: specialization $N = 1$ to `bernoulli` /
   `Polynomial.bernoulli`, Appell addition, derivatives, unit-shift formulas, triangular
   recurrence, and closed forms for $n \le 4$ ($B_{2, 3} = 1 / 90$).
3. **Howard's zero-free disk and analytic kernel**: Kummer bridge `Complex.kummerM 1 (N + 1) z`,
   Howard's zero-free theorem on $\|z\| < 2\pi$ ($1 \le N$) with boundary zero at $N = 1$,
   $z = 2\pi i$, and holomorphicity, iterated derivatives at $0$, and convergent Taylor series of
   `Bernoulli.hypergeomBernoulliGenKernel`.

## Main declarations

- `PowerSeries.hypergeomExpTail`, `PowerSeries.isUnit_hypergeomExpTail`,
  `PowerSeries.X_pow_mul_hypergeomExpTail`, `Bernoulli.bernoulliHypergeom`,
  `Polynomial.bernoulliHypergeom`, `PowerSeries.hypergeomBernoulli`,
  `PowerSeries.hypergeomBernoulliPoly`, `PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli`,
  `PowerSeries.hypergeomExpTail_mul_hypergeomBernoulliPoly`
- `Bernoulli.bernoulliHypergeom_one`, `Polynomial.bernoulliHypergeom_one`,
  `Polynomial.aeval_bernoulliHypergeom_add`, `Polynomial.derivative_bernoulliHypergeom`,
  `Polynomial.aeval_bernoulliHypergeom_add_one`, `Polynomial.eval_one_bernoulliHypergeom`,
  `Polynomial.sum_choose_add_aeval_bernoulliHypergeom`, `Bernoulli.bernoulliHypergeom_eq_neg_sum`,
  `Bernoulli.bernoulliHypergeom_two_three`, `Bernoulli.bernoulliHypergeom_four_right`
- `Complex.hasSum_kummerM_one_add_one`, `Complex.pow_div_factorial_mul_kummerM_one_add_one`,
  `Complex.kummerM_one_add_one_ne_zero_of_norm_lt_two_pi`,
  `Complex.exists_norm_eq_two_pi_kummerM_one_two_eq_zero`, `Bernoulli.hypergeomBernoulliGenKernel`,
  `Bernoulli.analyticOnNhd_hypergeomBernoulliGenKernel`,
  `Bernoulli.iteratedDeriv_hypergeomBernoulliGenKernel_zero`,
  `Bernoulli.hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial`,
  `Bernoulli.summable_norm_aeval_bernoulliHypergeom_mul_pow_div_factorial`

## References

* Kalyan Chakraborty, Takao Komatsu, *Generalized hypergeometric Bernoulli numbers*,
  arXiv:2103.16124 (2021) (source licensed under CC0 1.0).
-/

public section

open Finset Nat

private lemma factorial_div_mul_factorial_eq_choose (K : Type*) [Field K] [CharZero K]
    {n k : ℕ} (hk : k ≤ n) : (n.factorial : K) / ((k.factorial : K) * ((n - k).factorial : K)) =
      (n.choose k : K) := by
  have hcast : ((n.choose k * k.factorial * (n - k).factorial : ℕ) : K) = (n.factorial : K) :=
    mod_cast Nat.choose_mul_factorial_mul_factorial hk
  push_cast at hcast; rw [← hcast]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

private lemma algebraMap_factorial_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hk : k ≤ n) : algebraMap ℚ R (n.factorial : ℚ) *
      (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹) =
      (n.choose k : R) := by
  have hrat : (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹) =
      (n.choose k : ℚ) := by rw [← factorial_div_mul_factorial_eq_choose ℚ hk]; ring
  simpa only [map_mul, map_natCast] using congr_arg (algebraMap ℚ R) hrat

section FormalTailAndDefinitions
namespace PowerSeries
section TailSemiring
variable (R : Type*) [CommSemiring R] [Algebra ℚ R]

/-- Normalized exponential-tail series $\sum_{m=0}^\infty \frac{N!}{(N + m)!} X^m$. -/
noncomputable def hypergeomExpTail (N : ℕ) : PowerSeries R :=
  PowerSeries.mk fun m ↦ algebraMap ℚ R ((N.factorial : ℚ) / ((N + m).factorial : ℚ))

/-- Definitional formula for `PowerSeries.hypergeomExpTail`. -/
theorem hypergeomExpTail_def (N : ℕ) : hypergeomExpTail R N =
    PowerSeries.mk fun m ↦ algebraMap ℚ R ((N.factorial : ℚ) / ((N + m).factorial : ℚ)) := by rfl

variable {R}

/-- Extracting the $m$-th coefficient of `PowerSeries.hypergeomExpTail R N`. -/
@[simp, grind =] theorem coeff_hypergeomExpTail (N m : ℕ) : PowerSeries.coeff m
    (hypergeomExpTail R N) = algebraMap ℚ R ((N.factorial : ℚ) / ((N + m).factorial : ℚ)) := by
  exact PowerSeries.coeff_mk m _

/-- Constant term of `PowerSeries.hypergeomExpTail R N` equals $1$. -/
@[simp, grind =] theorem constantCoeff_hypergeomExpTail (N : ℕ) :
    PowerSeries.constantCoeff (hypergeomExpTail R N) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hypergeomExpTail, add_zero,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), map_one]

/-- Ring homomorphisms of commutative $\mathbb{Q}$-semialgebras preserve `hypergeomExpTail`. -/
@[simp, grind =] theorem map_hypergeomExpTail {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (f : R →+* S) (N : ℕ) : PowerSeries.map f (hypergeomExpTail R N) = hypergeomExpTail S N := by
  ext m; simp [RingHom.map_rat_algebraMap]

end TailSemiring
section TailRing
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Over any commutative $\mathbb{Q}$-algebra, `hypergeomExpTail R N` is a unit. -/
theorem isUnit_hypergeomExpTail (N : ℕ) : IsUnit (hypergeomExpTail R N) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_hypergeomExpTail]; exact isUnit_one)

/-- At $N = 0$, `hypergeomExpTail R 0` coincides with `PowerSeries.exp R`. -/
theorem hypergeomExpTail_zero : hypergeomExpTail R 0 = PowerSeries.exp R := by
  ext m; simp [Nat.factorial_zero]

/-- Truncated-exponential identity for `PowerSeries.hypergeomExpTail`. -/
theorem factorial_inv_smul_X_pow_mul_hypergeomExpTail (N : ℕ) :
    (algebraMap ℚ R ((N.factorial : ℚ)⁻¹) • (PowerSeries.X : PowerSeries R) ^ N) *
        hypergeomExpTail R N = PowerSeries.exp R - ∑ k ∈ range N,
      PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * PowerSeries.X ^ k := by
  ext n; rw [smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
    map_sub, PowerSeries.coeff_exp, map_sum]; simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range N) n (fun k ↦ algebraMap ℚ R ((k.factorial : ℚ)⁻¹))]
  simp only [Finset.mem_range]; by_cases hNn : N ≤ n
  · rw [ite_eq_left hNn, ite_eq_right (not_lt.mpr hNn), sub_zero, coeff_hypergeomExpTail,
      ← map_mul, Nat.add_sub_cancel' hNn]
    congr 1; field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero,
      Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  · rw [ite_eq_right hNn, ite_eq_left (lt_of_not_ge hNn), mul_zero, one_div, sub_self]

/-- Cleared-denominator truncated-exponential identity in $R\llbracket X \rrbracket$. -/
theorem X_pow_mul_hypergeomExpTail (N : ℕ) : (PowerSeries.X : PowerSeries R) ^ N *
    hypergeomExpTail R N = N.factorial • (PowerSeries.exp R - ∑ k ∈ range N,
      PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * PowerSeries.X ^ k) := by
  have h := congr_arg (N.factorial • ·) (factorial_inv_smul_X_pow_mul_hypergeomExpTail R N)
  rwa [← smul_mul_assoc, ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero), map_one, one_smul] at h

end TailRing
end PowerSeries

namespace Bernoulli

/-- Howard's hypergeometric Bernoulli number $B_{N, n} \in \mathbb{Q}$. -/
noncomputable def bernoulliHypergeom (N n : ℕ) : ℚ := (n.factorial : ℚ) *
  PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℚ N) 1)

/-- Definitional formula for `Bernoulli.bernoulliHypergeom`. -/
theorem bernoulliHypergeom_def (N n : ℕ) : bernoulliHypergeom N n = (n.factorial : ℚ) *
    PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℚ N) 1) := by rfl

/-- At $n = 0$, $B_{N, 0} = 1$. -/
@[simp, grind =] theorem bernoulliHypergeom_zero_right (N : ℕ) : bernoulliHypergeom N 0 = 1 := by
  rw [bernoulliHypergeom_def, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_invOfUnit]; simp

/-- At $N = 0$, $B_{0, n} = (-1)^n$. -/
@[simp] theorem bernoulliHypergeom_zero_left (n : ℕ) : bernoulliHypergeom 0 n = (-1 : ℚ) ^ n := by
  have hmul : PowerSeries.exp ℚ * PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℚ 0) 1 = 1 :=
    by rw [← PowerSeries.hypergeomExpTail_zero ℚ]; exact PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hinv := (PowerSeries.isUnit_exp ℚ).mul_left_cancel
    (hmul.trans PowerSeries.exp_mul_exp_neg_eq_one.symm)
  rw [bernoulliHypergeom_def, hinv, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

end Bernoulli

namespace Polynomial

/-- The $n$-th hypergeometric Bernoulli polynomial $B_{N, n}(X) \in \mathbb{Q}[X]$. -/
noncomputable def bernoulliHypergeom (N n : ℕ) : ℚ[X] := ∑ k ∈ range (n + 1),
  Polynomial.monomial (n - k) (Bernoulli.bernoulliHypergeom N k * (n.choose k : ℚ))

/-- Definitional binomial formula for `Polynomial.bernoulliHypergeom`. -/
theorem bernoulliHypergeom_def (N n : ℕ) : Polynomial.bernoulliHypergeom N n = ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) (Bernoulli.bernoulliHypergeom N k * (n.choose k : ℚ)) := by rfl

/-- Coefficient of $X^i$ in `Polynomial.bernoulliHypergeom N n`. -/
@[simp, grind =] theorem coeff_bernoulliHypergeom (N n i : ℕ) :
    (Polynomial.bernoulliHypergeom N n).coeff i =
      if i ≤ n then Bernoulli.bernoulliHypergeom N (n - i) * (n.choose i : ℚ) else 0 := by
  rw [bernoulliHypergeom_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single (n - i) (fun k hk hne ↦ ite_eq_right fun h ↦ hne (by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega))
      (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (by omega))))]
    rw [Nat.sub_sub_self hi, Nat.choose_symm hi, ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right (by have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega)

/-- At $n = 0$, `Polynomial.bernoulliHypergeom N 0 = 1`. -/
@[simp, grind =] theorem bernoulliHypergeom_zero (N : ℕ) :
    Polynomial.bernoulliHypergeom N 0 = 1 := by simp [bernoulliHypergeom_def]

/-- Natural degree of `Polynomial.bernoulliHypergeom N n` equals $n$. -/
@[simp, grind =] theorem natDegree_bernoulliHypergeom (N n : ℕ) :
    (Polynomial.bernoulliHypergeom N n).natDegree = n := by
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [coeff_bernoulliHypergeom, ite_eq_right (not_le.mpr hi)]) (by simp)

/-- `Polynomial.bernoulliHypergeom N n` is monic of degree $n$. -/
theorem monic_bernoulliHypergeom (N n : ℕ) : (Polynomial.bernoulliHypergeom N n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_bernoulliHypergeom]; simp

/-- `Polynomial.bernoulliHypergeom N n` is nonzero for every $N, n \in \mathbb{N}$. -/
@[simp] theorem bernoulliHypergeom_ne_zero (N n : ℕ) : Polynomial.bernoulliHypergeom N n ≠ 0 :=
  (monic_bernoulliHypergeom N n).ne_zero

/-- Evaluating `Polynomial.bernoulliHypergeom N n` at $0$ recovers
`Bernoulli.bernoulliHypergeom N n`. -/
@[simp, grind =] theorem eval_zero_bernoulliHypergeom (N n : ℕ) :
    (Polynomial.bernoulliHypergeom N n).eval 0 = Bernoulli.bernoulliHypergeom N n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; simp

/-- Evaluating `Polynomial.bernoulliHypergeom N n` at $x \in R$. -/
theorem aeval_bernoulliHypergeom_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (N n : ℕ)
    (x : R) : Polynomial.aeval x (Polynomial.bernoulliHypergeom N n) = ∑ k ∈ range (n + 1),
      (n.choose k : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k) * x ^ (n - k) := by
  rw [bernoulliHypergeom_def, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.aeval_monomial, map_mul, map_natCast]; ring

end Polynomial

namespace PowerSeries
section HypergeomBernoulliSeries
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Exponential generating power series $\sum_{n=0}^\infty \frac{B_{N, n}}{n!} X^n$. -/
noncomputable def hypergeomBernoulli (N : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (Bernoulli.bernoulliHypergeom N n / (n.factorial : ℚ))

/-- Definitional formula for `PowerSeries.hypergeomBernoulli`. -/
theorem hypergeomBernoulli_def (N : ℕ) : hypergeomBernoulli R N = PowerSeries.mk fun n ↦
    algebraMap ℚ R (Bernoulli.bernoulliHypergeom N n / (n.factorial : ℚ)) := by rfl

variable {R}

/-- Extracting the $n$-th coefficient of `PowerSeries.hypergeomBernoulli R N`. -/
@[simp, grind =] theorem coeff_hypergeomBernoulli (N n : ℕ) :
    PowerSeries.coeff n (hypergeomBernoulli R N) =
      algebraMap ℚ R (Bernoulli.bernoulliHypergeom N n / (n.factorial : ℚ)) := by
  exact PowerSeries.coeff_mk n _

/-- Constant term of `PowerSeries.hypergeomBernoulli R N` equals $1$. -/
@[simp, grind =] theorem constantCoeff_hypergeomBernoulli (N : ℕ) :
    PowerSeries.constantCoeff (hypergeomBernoulli R N) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp

/-- Ring homomorphisms of commutative $\mathbb{Q}$-algebras preserve `hypergeomBernoulli`. -/
@[simp, grind =] theorem map_hypergeomBernoulli {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (N : ℕ) : PowerSeries.map f (hypergeomBernoulli R N) = hypergeomBernoulli S N :=
  by ext n; simp [RingHom.map_rat_algebraMap]

/-- Exponential generating power series $\sum_{n=0}^\infty \frac{B_{N, n}(x)}{n!} X^n$. -/
noncomputable def hypergeomBernoulliPoly (N : ℕ) (x : R) : PowerSeries R := PowerSeries.mk fun n ↦
  (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.bernoulliHypergeom N n)

/-- Definitional formula for `PowerSeries.hypergeomBernoulliPoly`. -/
theorem hypergeomBernoulliPoly_def (N : ℕ) (x : R) : hypergeomBernoulliPoly N x =
    PowerSeries.mk fun n ↦
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.bernoulliHypergeom N n) := by rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.hypergeomBernoulliPoly N x`. -/
@[simp, grind =] theorem coeff_hypergeomBernoulliPoly (N : ℕ) (x : R) (n : ℕ) : PowerSeries.coeff n
    (hypergeomBernoulliPoly N x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.bernoulliHypergeom N n) := by
  exact PowerSeries.coeff_mk n _

/-- Constant term of `PowerSeries.hypergeomBernoulliPoly N x` equals $1$. -/
@[simp, grind =] theorem constantCoeff_hypergeomBernoulliPoly (N : ℕ) (x : R) :
    PowerSeries.constantCoeff (hypergeomBernoulliPoly N x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp

/-- Ring homomorphisms of commutative $\mathbb{Q}$-algebras preserve `hypergeomBernoulliPoly`. -/
@[simp, grind =] theorem map_hypergeomBernoulliPoly {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (N : ℕ) (x : R) :
    PowerSeries.map f (hypergeomBernoulliPoly N x) = hypergeomBernoulliPoly N (f x) := by
  ext n; simp only [PowerSeries.coeff_map, coeff_hypergeomBernoulliPoly, Algebra.smul_def,
    map_mul, RingHom.map_rat_algebraMap, Polynomial.aeval_bernoulliHypergeom_eq_sum, map_sum,
    map_natCast, map_pow]

/-- At $x = 0$, `PowerSeries.hypergeomBernoulliPoly` specializes to `hypergeomBernoulli`. -/
@[simp, grind =] theorem hypergeomBernoulliPoly_zero (N : ℕ) :
    hypergeomBernoulliPoly N (0 : R) = hypergeomBernoulli R N := by
  ext n; rw [coeff_hypergeomBernoulliPoly, coeff_hypergeomBernoulli, Algebra.smul_def,
    ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    Polynomial.eval_zero_bernoulliHypergeom, ← map_mul, div_eq_inv_mul]

/-- Exponential factorization: $\mathcal{B}_N(x, X) = \mathcal{B}_N(X) \exp(x X)$. -/
theorem hypergeomBernoulliPoly_eq_mul_rescale_exp (N : ℕ) (x : R) : hypergeomBernoulliPoly N x =
    hypergeomBernoulli R N * PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n; rw [coeff_hypergeomBernoulliPoly, Polynomial.aeval_bernoulliHypergeom_eq_sum,
    hypergeomBernoulli_def, PowerSeries.coeff_mk_div_factorial_mul_rescale_exp]

variable (R) in
/-- Fundamental formal inverse relation: $\mathcal{F}_N(X) \cdot \mathcal{B}_N(X) = 1$. -/
theorem hypergeomExpTail_mul_hypergeomBernoulli (N : ℕ) :
    hypergeomExpTail R N * hypergeomBernoulli R N = 1 := by
  have hQ : hypergeomExpTail ℚ N * hypergeomBernoulli ℚ N = 1 := by
    have hgb : hypergeomBernoulli ℚ N = PowerSeries.invOfUnit (hypergeomExpTail ℚ N) 1 := by
      ext n; rw [coeff_hypergeomBernoulli, Bernoulli.bernoulliHypergeom_def,
        Algebra.algebraMap_self, RingHom.id_apply,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    rw [hgb]; exact PowerSeries.mul_invOfUnit _ 1 (constantCoeff_hypergeomExpTail N)
  simpa only [map_mul, map_one, map_hypergeomExpTail, map_hypergeomBernoulli] using
    congr_arg (PowerSeries.map (algebraMap ℚ R)) hQ

/-- Fundamental polynomial generating relation:
$\mathcal{F}_N(X) \cdot \mathcal{B}_N(x, X) = \exp(x X)$. -/
theorem hypergeomExpTail_mul_hypergeomBernoulliPoly (N : ℕ) (x : R) : hypergeomExpTail R N *
    hypergeomBernoulliPoly N x = PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [hypergeomBernoulliPoly_eq_mul_rescale_exp, ← mul_assoc,
    hypergeomExpTail_mul_hypergeomBernoulli, one_mul]

/-- Truncated-exponential generating equation for `hypergeomBernoulliPoly`. -/
theorem exp_sub_sum_mul_hypergeomBernoulliPoly (N : ℕ) (x : R) : (PowerSeries.exp R - ∑ k ∈ range N,
      PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * PowerSeries.X ^ k) *
    hypergeomBernoulliPoly N x = (algebraMap ℚ R ((N.factorial : ℚ)⁻¹) •
      (PowerSeries.X : PowerSeries R) ^ N) * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [← factorial_inv_smul_X_pow_mul_hypergeomExpTail R N, mul_assoc,
    hypergeomExpTail_mul_hypergeomBernoulliPoly]

end HypergeomBernoulliSeries
end PowerSeries
end FormalTailAndDefinitions

section AlgebraicProperties

namespace Bernoulli

/-- Classical $N = 1$ bridge for numbers: `Bernoulli.bernoulliHypergeom 1 n = bernoulli n`. -/
theorem bernoulliHypergeom_one (n : ℕ) : bernoulliHypergeom 1 n = bernoulli n := by
  have htail : PowerSeries.X * PowerSeries.hypergeomExpTail ℚ 1 = PowerSeries.exp ℚ - 1 := by
    simpa [Nat.factorial_one, one_smul, pow_one, map_one] using
      PowerSeries.X_pow_mul_hypergeomExpTail ℚ 1
  have hmul : (PowerSeries.exp ℚ - 1) * PowerSeries.hypergeomBernoulli ℚ 1 =
      (PowerSeries.exp ℚ - 1) * bernoulliPowerSeries ℚ := calc
    (PowerSeries.exp ℚ - 1) * PowerSeries.hypergeomBernoulli ℚ 1 = PowerSeries.X *
      (PowerSeries.hypergeomExpTail ℚ 1 * PowerSeries.hypergeomBernoulli ℚ 1) := by
        rw [← htail, mul_assoc]
    _ = PowerSeries.X := by rw [PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli, mul_one]
    _ = (PowerSeries.exp ℚ - 1) * bernoulliPowerSeries ℚ := by
      rw [mul_comm, bernoulliPowerSeries_mul_exp_sub_one ℚ]
  have hexp : (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := fun h ↦ by
    have h1 := congr_arg (PowerSeries.coeff 1) h; simp at h1
  have hc := congr_arg (PowerSeries.coeff n) (mul_left_cancel₀ hexp hmul)
  rw [PowerSeries.coeff_hypergeomBernoulli, bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hc
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp hc

end Bernoulli

namespace Polynomial

/-- Classical $N = 1$ bridge for polynomials. -/
theorem bernoulliHypergeom_one (n : ℕ) :
    Polynomial.bernoulliHypergeom 1 n = Polynomial.bernoulli n := by
  rw [bernoulliHypergeom_def, Polynomial.bernoulli]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Bernoulli.bernoulliHypergeom_one]

/-- Appell binomial addition law for `Polynomial.bernoulliHypergeom`. -/
theorem aeval_bernoulliHypergeom_add {R : Type*} [CommRing R] [Algebra ℚ R] (N n : ℕ) (x y : R) :
    Polynomial.aeval (x + y) (Polynomial.bernoulliHypergeom N n) = ∑ k ∈ range (n + 1),
      (n.choose k : R) * Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) * y ^ (n - k) := by
  have hps : PowerSeries.hypergeomBernoulliPoly N (x + y) =
      PowerSeries.hypergeomBernoulliPoly N x * PowerSeries.rescale y (PowerSeries.exp R) := by
    rw [PowerSeries.hypergeomBernoulliPoly_eq_mul_rescale_exp,
      PowerSeries.hypergeomBernoulliPoly_eq_mul_rescale_exp, mul_assoc,
      PowerSeries.exp_mul_exp_eq_exp_add]
  have hc := congr_arg (fun p : PowerSeries R ↦ (n.factorial : ℚ) • PowerSeries.coeff n p) hps
  rw [PowerSeries.coeff_hypergeomBernoulliPoly, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul] at hc
  rw [hc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only; rw [PowerSeries.coeff_hypergeomBernoulliPoly, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.smul_def, Algebra.smul_def, one_div]
  linear_combination (Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) * y ^ (n - k)) *
    algebraMap_factorial_mul_inv R hkn

/-- Formal derivative identity:
$\frac{\mathrm{d}}{\mathrm{d}X} B_{N, n+1}(X) = (n + 1) B_{N, n}(X)$. -/
theorem derivative_bernoulliHypergeom_succ (N n : ℕ) :
    Polynomial.derivative (Polynomial.bernoulliHypergeom N (n + 1)) =
      ((n + 1 : ℕ) : ℚ) • Polynomial.bernoulliHypergeom N n := by
  simp_rw [bernoulliHypergeom_def, Polynomial.derivative_sum, Polynomial.derivative_monomial,
    Nat.sub_sub, Nat.add_sub_add_right]
  rw [Finset.sum_range_succ _ (n + 1), Nat.sub_self, Nat.cast_zero, mul_zero, map_zero, add_zero,
    smul_eq_C_mul, Polynomial.C_eq_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial]; congr 1
  have hch : ((n + 1).choose k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) :=
    mod_cast (Nat.choose_mul_succ_eq n k).symm.trans (mul_comm _ _)
  linear_combination Bernoulli.bernoulliHypergeom N k * hch

/-- Formal derivative identity for all $n \in \mathbb{N}$. -/
theorem derivative_bernoulliHypergeom (N n : ℕ) : Polynomial.derivative
    (Polynomial.bernoulliHypergeom N n) = (n : ℚ) • Polynomial.bernoulliHypergeom N (n - 1) := by
  cases n with | zero => simp | succ m => exact derivative_bernoulliHypergeom_succ N m

/-- Unit-shift difference identity for $1 \le N$. -/
theorem aeval_bernoulliHypergeom_add_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (x : R) :
    Polynomial.aeval (x + 1) (Polynomial.bernoulliHypergeom N n) =
      (if N ≤ n then (n.choose N : R) * x ^ (n - N) else 0) + ∑ m ∈ range (min (N - 1) n + 1),
        (n.choose m : R) * Polynomial.aeval x (Polynomial.bernoulliHypergeom N (n - m)) := by
  have hexp_mul : PowerSeries.exp R * PowerSeries.hypergeomBernoulliPoly N x =
      PowerSeries.hypergeomBernoulliPoly N (x + 1) := by
    rw [PowerSeries.hypergeomBernoulliPoly_eq_mul_rescale_exp,
      PowerSeries.hypergeomBernoulliPoly_eq_mul_rescale_exp, mul_left_comm]
    congr 1; conv_rhs => rw [add_comm x 1, ← PowerSeries.exp_mul_exp_eq_exp_add]
    rw [PowerSeries.rescale_one, RingHom.id_apply]
  have hgen := PowerSeries.exp_sub_sum_mul_hypergeomBernoulliPoly N x
  rw [sub_mul, hexp_mul] at hgen
  have hc := congr_arg (fun p : PowerSeries R ↦ (n.factorial : ℚ) • PowerSeries.coeff n p)
    (sub_eq_iff_eq_add.mp hgen)
  rw [PowerSeries.coeff_hypergeomBernoulliPoly, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul, map_add, smul_add] at hc
  rw [hc]; congr 1
  · rw [smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hNn
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.smul_def, one_div]
      linear_combination x ^ (n - N) * algebraMap_factorial_mul_inv R hNn
    · simp
  · rw [Finset.sum_mul, map_sum, Finset.smul_sum,
      ← Finset.sum_range_add_sum_Ico _ (by omega : min (N - 1) n + 1 ≤ N)]
    have hvanish : ∑ m ∈ Ico (min (N - 1) n + 1) N, (n.factorial : ℚ) • PowerSeries.coeff n
        (PowerSeries.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * PowerSeries.X ^ m *
          PowerSeries.hypergeomBernoulliPoly N x) = 0 := Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_Ico] at hm; rw [mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, smul_zero]
    rw [hvanish, add_zero]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := by rw [Finset.mem_range] at hm; omega
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hmn,
      PowerSeries.coeff_hypergeomBernoulliPoly, Algebra.smul_def, Algebra.smul_def]
    linear_combination Polynomial.aeval x (Polynomial.bernoulliHypergeom N (n - m)) *
      algebraMap_factorial_mul_inv R hmn

/-- Evaluation of `Polynomial.bernoulliHypergeom N n` at $x = 1$ for $1 \le N$. -/
theorem eval_one_bernoulliHypergeom {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (Polynomial.bernoulliHypergeom N n).eval 1 = (if n = N then 1 else 0) + ∑ m ∈
      range (min (N - 1) n + 1), (n.choose m : ℚ) * Bernoulli.bernoulliHypergeom N (n - m) := by
  have h := aeval_bernoulliHypergeom_add_one (R := ℚ) hN n 0
  simp only [zero_add, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    eval_zero_bernoulliHypergeom] at h
  rw [h]; congr 1
  by_cases hnN : n = N
  · subst hnN; simp
  · rw [ite_eq_right hnN]; split_ifs with hNn
    · rw [zero_pow (by omega), mul_zero]
    · rfl

/-- Triangular recurrence: $\sum_{i=0}^n \binom{N + n}{i} B_{N, i}(x) = \binom{N + n}{n} x^n$. -/
theorem sum_choose_add_aeval_bernoulliHypergeom {R : Type*} [CommRing R] [Algebra ℚ R]
    (N n : ℕ) (x : R) : ∑ i ∈ range (n + 1), ((N + n).choose i : R) *
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N i) = ((N + n).choose n : R) * x ^ n := by
  have hc := congr_arg (fun p : PowerSeries R ↦ algebraMap ℚ R (((N + n).factorial : ℚ) /
      (N.factorial : ℚ)) * PowerSeries.coeff n p)
    (PowerSeries.hypergeomExpTail_mul_hypergeomBernoulliPoly N x)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hc
  have hLHS : ∑ i ∈ range (n + 1), algebraMap ℚ R (((N + n).factorial : ℚ) / (N.factorial : ℚ)) *
        (PowerSeries.coeff (i, n - i).1 (PowerSeries.hypergeomExpTail R N) *
          PowerSeries.coeff (i, n - i).2 (PowerSeries.hypergeomBernoulliPoly N x)) =
      ∑ i ∈ range (n + 1), ((N + n).choose i : R) *
        Polynomial.aeval x (Polynomial.bernoulliHypergeom N i) := by
    rw [← Finset.sum_range_reflect (fun i ↦ ((N + n).choose i : R) *
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N i)) (n + 1)]
    simp only [Nat.add_succ_sub_one, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [PowerSeries.coeff_hypergeomExpTail, PowerSeries.coeff_hypergeomBernoulliPoly,
      Algebra.smul_def]
    have hch := factorial_div_mul_factorial_eq_choose ℚ (by omega : n - j ≤ N + n)
    rw [show N + n - (n - j) = N + j by omega] at hch
    have hmap := congr_arg (algebraMap ℚ R) (show (((N + n).factorial : ℚ) / (N.factorial : ℚ)) *
        ((N.factorial : ℚ) / ((N + j).factorial : ℚ)) * ((n - j).factorial : ℚ)⁻¹ =
        ((N + n).choose (n - j) : ℚ) by
      rw [← hch]; field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero])
    rw [map_mul, map_mul, map_natCast] at hmap
    linear_combination Polynomial.aeval x (Polynomial.bernoulliHypergeom N (n - j)) * hmap
  rw [hLHS] at hc; rw [hc]
  have hch_n := factorial_div_mul_factorial_eq_choose ℚ (Nat.le_add_left n N)
  rw [Nat.add_sub_cancel] at hch_n
  have hmap := congr_arg (algebraMap ℚ R) (show (((N + n).factorial : ℚ) / (N.factorial : ℚ)) *
      (1 / (n.factorial : ℚ)) = ((N + n).choose n : ℚ) by rw [← hch_n]; ring)
  rw [map_mul, map_natCast] at hmap; linear_combination x ^ n * hmap

end Polynomial

namespace Bernoulli

/-- Triangular vanishing identity for `Bernoulli.bernoulliHypergeom` ($1 \le n$). -/
theorem sum_choose_add_bernoulliHypergeom_eq_zero {N n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), ((N + n).choose i : ℚ) * bernoulliHypergeom N i = 0 := by
  have h := Polynomial.sum_choose_add_aeval_bernoulliHypergeom (R := ℚ) N n 0
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    Polynomial.eval_zero_bernoulliHypergeom, zero_pow (by omega : n ≠ 0), mul_zero] using h

/-- Explicit recurrence:
$B_{N, n} = -\sum_{i=0}^{n-1} \frac{N!\, n!}{(N + n - i)!\, i!} B_{N, i}$. -/
theorem bernoulliHypergeom_eq_neg_sum {N n : ℕ} (hn : 1 ≤ n) : bernoulliHypergeom N n =
    -∑ i ∈ range n, ((N.factorial * n.factorial : ℕ) : ℚ) /
      (((N + n - i).factorial * i.factorial : ℕ) : ℚ) * bernoulliHypergeom N i := by
  have h := sum_choose_add_bernoulliHypergeom_eq_zero (N := N) hn; rw [Finset.sum_range_succ] at h
  have hch_pos : (0 : ℚ) < ((N + n).choose n : ℚ) :=
    mod_cast Nat.choose_pos (Nat.le_add_left n N)
  rw [show bernoulliHypergeom N n = -(∑ i ∈ range n, ((N + n).choose i : ℚ) *
      bernoulliHypergeom N i) / ((N + n).choose n : ℚ) from
      (eq_div_iff hch_pos.ne').mpr (by linarith), neg_div, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 := factorial_div_mul_factorial_eq_choose ℚ
    (by rw [Finset.mem_range] at hi; omega : i ≤ N + n)
  have h2 := factorial_div_mul_factorial_eq_choose ℚ (Nat.le_add_left n N)
  rw [Nat.add_sub_cancel] at h2; push_cast; rw [mul_div_right_comm]; congr 1; rw [← h1, ← h2]
  field_simp [Nat.cast_ne_zero.mpr (N + n - i).factorial_ne_zero,
    Nat.cast_ne_zero.mpr N.factorial_ne_zero, Nat.cast_ne_zero.mpr n.factorial_ne_zero,
    Nat.cast_ne_zero.mpr i.factorial_ne_zero, Nat.cast_ne_zero.mpr (N + n).factorial_ne_zero]

private lemma rat_factorial_add_succ (N k : ℕ) :
    ((N + (k + 1)).factorial : ℚ) = ((N : ℚ) + k + 1) * ((N + k).factorial : ℚ) := by
  rw [← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring

/-- Closed form at $n = 1$: $B_{N, 1} = -\frac{1}{N + 1}$. -/
@[simp, grind =] theorem bernoulliHypergeom_one_right (N : ℕ) :
    bernoulliHypergeom N 1 = -1 / (N + 1 : ℚ) := by
  rw [bernoulliHypergeom_eq_neg_sum (by decide), Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, bernoulliHypergeom_zero_right,
    mul_one, rat_factorial_add_succ N 0, Nat.add_zero]
  field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]; ring

/-- Closed form at $n = 2$: $B_{N, 2} = \frac{2}{(N + 1)^2 (N + 2)}$. -/
@[simp, grind =] theorem bernoulliHypergeom_two_right (N : ℕ) :
    bernoulliHypergeom N 2 = 2 / (((N + 1 : ℚ) ^ 2) * (N + 2 : ℚ)) := by
  rw [bernoulliHypergeom_eq_neg_sum (by decide), Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, mul_one,
    bernoulliHypergeom_zero_right, bernoulliHypergeom_one_right, show N + 2 - 1 = N + 1 by omega]
  push_cast; rw [rat_factorial_add_succ N 1, rat_factorial_add_succ N 0, Nat.add_zero,
    show (2 : ℕ).factorial = 2 by rfl]
  push_cast; field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]; ring

/-- Closed form at $n = 3$: $B_{N, 3} = \frac{6(N - 1)}{(N + 1)^3 (N + 2)(N + 3)}$. -/
@[simp, grind =] theorem bernoulliHypergeom_three_right (N : ℕ) : bernoulliHypergeom N 3 =
    6 * ((N : ℚ) - 1) / (((N + 1 : ℚ) ^ 3) * (N + 2 : ℚ) * (N + 3 : ℚ)) := by
  rw [bernoulliHypergeom_eq_neg_sum (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, mul_one,
    bernoulliHypergeom_zero_right, bernoulliHypergeom_one_right, bernoulliHypergeom_two_right,
    show N + 3 - 1 = N + 2 by omega, show N + 3 - 2 = N + 1 by omega]
  push_cast; rw [rat_factorial_add_succ N 2, rat_factorial_add_succ N 1, rat_factorial_add_succ N 0,
    Nat.add_zero, show (2 : ℕ).factorial = 2 by rfl, show (3 : ℕ).factorial = 6 by rfl]
  push_cast; field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]; ring

/-- Concrete witness: $B_{2, 3} = \frac{1}{90}$. -/
theorem bernoulliHypergeom_two_three : bernoulliHypergeom 2 3 = 1 / 90 := by
  rw [bernoulliHypergeom_three_right]; norm_num

/-- Closed form at $n = 4$:
$B_{N, 4} = \frac{24(N^3 - N^2 - 6N + 2)}{(N + 1)^4 (N + 2)^2 (N + 3)(N + 4)}$. -/
@[simp, grind =] theorem bernoulliHypergeom_four_right (N : ℕ) :
    bernoulliHypergeom N 4 = 24 * ((N : ℚ) ^ 3 - (N : ℚ) ^ 2 - 6 * (N : ℚ) + 2) /
      (((N + 1 : ℚ) ^ 4) * ((N + 2 : ℚ) ^ 2) * (N + 3 : ℚ) * (N + 4 : ℚ)) := by
  rw [bernoulliHypergeom_eq_neg_sum (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, mul_one,
    bernoulliHypergeom_zero_right, bernoulliHypergeom_one_right, bernoulliHypergeom_two_right,
    bernoulliHypergeom_three_right, show N + 4 - 1 = N + 3 by omega,
    show N + 4 - 2 = N + 2 by omega, show N + 4 - 3 = N + 1 by omega]
  push_cast; rw [rat_factorial_add_succ N 3, rat_factorial_add_succ N 2, rat_factorial_add_succ N 1,
    rat_factorial_add_succ N 0, Nat.add_zero, show (2 : ℕ).factorial = 2 by rfl,
    show (3 : ℕ).factorial = 6 by rfl, show (4 : ℕ).factorial = 24 by rfl]
  push_cast; field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]; ring

end Bernoulli

end AlgebraicProperties

section AnalyticHowardAndKernel

open Complex Topology
open scoped Interval NNReal

private lemma natCast_add_one_add_ne_zero (N m : ℕ) : ((N : ℂ) + 1) + m ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h
  simp only [add_re, natCast_re, one_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]

private lemma ascPochhammer_eval_natCast_add_one (N m : ℕ) :
    (ascPochhammer ℂ m).eval ((N : ℂ) + 1) = ((N + m).factorial : ℂ) / (N.factorial : ℂ) := by
  induction m with
  | zero => simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, show N + (m + 1) = (N + m) + 1 by omega,
      Nat.factorial_succ (N + m)]; push_cast; ring

namespace Complex

/-- Confluent hypergeometric series representation of the exponential tail. -/
theorem hasSum_kummerM_one_add_one (N : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ ↦ ((N.factorial : ℂ) / ((N + m).factorial : ℂ)) * z ^ m)
      (kummerM 1 ((N : ℂ) + 1) z) := by
  refine (hasSum_kummerM 1 (natCast_add_one_add_ne_zero N) z).congr_fun fun m ↦ ?_
  rw [show (ascPochhammer ℂ m).eval (1 : ℂ) = (m.factorial : ℂ) by simp,
    ascPochhammer_eval_natCast_add_one N m]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (N + m).factorial_ne_zero]

/-- Truncated-exponential bridge:
$\frac{z^N}{N!} {}_1F_1(1; N + 1; z) = e^z - \sum_{k=0}^{N-1} \frac{z^k}{k!}$. -/
theorem pow_div_factorial_mul_kummerM_one_add_one (N : ℕ) (z : ℂ) :
    z ^ N / (N.factorial : ℂ) * kummerM 1 ((N : ℂ) + 1) z =
      exp z - ∑ k ∈ range N, z ^ k / (k.factorial : ℂ) := by
  have hmul : HasSum (fun m : ℕ ↦ z ^ (m + N) / ((m + N).factorial : ℂ))
      (z ^ N / (N.factorial : ℂ) * kummerM 1 ((N : ℂ) + 1) z) := by
    refine ((hasSum_kummerM_one_add_one N z).mul_left (z ^ N / (N.factorial : ℂ))).congr_fun
      fun m ↦ ?_
    rw [add_comm m N, pow_add]; field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]
  have hexp : HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (exp z) := by
    rw [exp_eq_exp_ℂ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp z
  exact hmul.unique ((hasSum_nat_add_iff' N).mpr hexp)

private lemma kummerM_one_add_one_conj (N : ℕ) (z : ℂ) :
    kummerM 1 ((N : ℂ) + 1) (starRingEnd ℂ z) = starRingEnd ℂ (kummerM 1 ((N : ℂ) + 1) z) := by
  have h1 := hasSum_kummerM_one_add_one N (starRingEnd ℂ z)
  have h2 : HasSum (fun m : ℕ ↦ ((N.factorial : ℂ) / ((N + m).factorial : ℂ)) *
      (starRingEnd ℂ z) ^ m) (starRingEnd ℂ (kummerM 1 ((N : ℂ) + 1) z)) :=
    ((hasSum_kummerM_one_add_one N z).map (starRingEnd ℂ).toAddMonoidHom
      continuous_conj).congr_fun fun m ↦ by simp
  exact h1.unique h2

private lemma kummerM_one_add_one_im_eq {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    (kummerM 1 ((N : ℂ) + 1) z).im = (N : ℝ) * ∫ u in (0 : ℝ)..1,
      (1 - u) ^ (N - 1) * Real.exp (z.re * u) * Real.sin (z.im * u) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have heul := kummerM_eq_euler_integral zero_lt_one (by linarith : (1 : ℝ) < (N : ℝ) + 1) z
  have hpref : Real.Gamma ((N : ℝ) + 1) / (Real.Gamma 1 * Real.Gamma ((N : ℝ) + 1 - 1)) = (N : ℝ) :=
    by rw [Real.Gamma_one, one_mul, show (N : ℝ) + 1 - 1 = (N : ℝ) by ring,
      Real.Gamma_add_one hNpos.ne']; field_simp [(Real.Gamma_pos_of_pos hNpos).ne']
  have hcongr : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Ι (0 : ℝ) 1 → exp (z * (u : ℂ)) *
      (u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ (((N : ℝ) + 1 - 1 : ℝ) - 1 : ℂ) =
      exp (z * (u : ℂ)) * ((((1 - u : ℝ) ^ (N - 1) : ℝ)) : ℂ) := by
    rw [Set.uIoc_of_le zero_le_one]; filter_upwards with u hu
    rw [sub_self, cpow_zero, mul_one]; congr 1; simp_rw [← ofReal_one, ← ofReal_sub]
    rw [← ofReal_cpow (sub_nonneg.mpr hu.2), show ((N : ℝ) + 1 - 1 : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hN]; ring, Real.rpow_natCast]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ exp (z * (u : ℂ)) * ((((1 - u : ℝ) ^ (N - 1) : ℝ)) : ℂ))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have him := Complex.imCLM.intervalIntegral_comp_comm hint; simp only [Complex.imCLM_apply] at him
  rw [ofReal_one, show (((N : ℝ) + 1 : ℝ) : ℂ) = (N : ℂ) + 1 by push_cast; rfl,
    ← ofReal_mul, ← ofReal_div, hpref] at heul
  rw [heul, intervalIntegral.integral_congr_ae hcongr, mul_im, ofReal_re, ofReal_im,
    zero_mul, add_zero, ← him]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, exp_im, mul_re, sub_zero]; ring

private lemma four_sub_step_exp_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    {x y : ℝ} (hx : 0 < x) (hy : Real.pi < y)
    (hnorm : x ^ 2 + y ^ 2 < (2 * Real.pi) ^ 2) (htdef : t = 1 - Real.pi / y) :
    t ^ 3 * Real.exp (Real.pi / y * x) < 1 := by
  have hy_pos : 0 < y := Real.pi_pos.trans hy
  have hxy_sq : (x / y) ^ 2 < ((7 - 10 * t) / 4) ^ 2 := by
    have h1 := div_lt_div_of_pos_right hnorm (sq_pos_of_pos hy_pos)
    have h2 : (x ^ 2 + y ^ 2) / y ^ 2 = (x / y) ^ 2 + 1 := by field_simp [hy_pos.ne']
    have h3 : (2 * Real.pi) ^ 2 / y ^ 2 = 4 * (1 - t) ^ 2 := by
      rw [show 1 - t = Real.pi / y by linarith]; field_simp [hy_pos.ne']; ring
    have hdiff : 0 ≤ (1 - 6 * t) ^ 2 / 16 := by positivity
    linarith [show ((7 - 10 * t) / 4) ^ 2 - (4 * (1 - t) ^ 2 - 1) = (1 - 6 * t) ^ 2 / 16 by ring]
  have hxy : x / y < (7 - 10 * t) / 4 := by
    nlinarith [sq_nonneg (x / y - (7 - 10 * t) / 4), div_pos hx hy_pos,
      show 0 < (7 - 10 * t) / 4 by linarith]
  let B : ℝ := 21 / 80 * (7 - 10 * t)
  have hdx : Real.pi / y * x < 3 * B := by
    have h2 := mul_lt_mul' (by linarith [Real.pi_lt_d2] : Real.pi ≤ 63 / 20) hxy
      (div_pos hx hy_pos).le (by positivity)
    linarith [show Real.pi / y * x = Real.pi * (x / y) by ring,
      show (63 / 20 : ℝ) * ((7 - 10 * t) / 4) = 3 * B by dsimp only [B]; ring]
  have ht_expB : t * Real.exp B < 1 := by
    have ht_exp1 : t * Real.exp 1 < 2 - B := by
      have h1 := mul_lt_mul_of_pos_left
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 272 / 100) ht0
      dsimp only [B] at *; linarith
    have hmul : (2 - B) * (t * Real.exp B) ≤ t * Real.exp 1 := calc
      (2 - B) * (t * Real.exp B) ≤ Real.exp (1 - B) * (t * Real.exp B) := mul_le_mul_of_nonneg_right
        (by simpa only [show 1 - B + 1 = 2 - B by ring] using Real.add_one_le_exp (1 - B))
        (by positivity)
      _ = t * Real.exp 1 := by rw [mul_left_comm, ← Real.exp_add, sub_add_cancel]
    exact (mul_lt_mul_iff_right₀ (by dsimp only [B]; linarith : 0 < 2 - B)).mp
      (by simpa only [mul_one] using lt_of_le_of_lt hmul ht_exp1)
  have hcube : (t * Real.exp B) ^ 3 < 1 := by
    have hnn : 0 ≤ t * Real.exp B := by positivity
    nlinarith [sq_nonneg (t * Real.exp B)]
  calc t ^ 3 * Real.exp (Real.pi / y * x)
      < t ^ 3 * Real.exp (3 * B) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdx) (pow_pos ht0 3)
    _ = (t * Real.exp B) ^ 3 := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
    _ < 1 := hcube

private lemma kummerM_one_add_one_ne_zero_of_im_pos {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (him : 0 < z.im) (hz : ‖z‖ < 2 * Real.pi) : kummerM 1 ((N : ℂ) + 1) z ≠ 0 := by
  by_cases hN1 : N = 1
  · subst hN1; have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at him; exact lt_irrefl 0 him
    rw [show ((1 : ℕ) : ℂ) + 1 = 2 by norm_num, kummerM_one_two hz0]
    exact div_ne_zero (Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 hz) hz0
  set x := z.re; set y := z.im
  by_cases hy_pi : y ≤ Real.pi
  · have hint_pos : 0 < ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (N - 1) * Real.exp (x * u) * Real.sin (y * u) :=
      intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
        (fun u hu ↦ mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _)
            (Real.exp_pos _).le) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg him.le hu.1.le)
            ((mul_le_of_le_one_right him.le hu.2).trans hy_pi)))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
          have hsin : 0 < Real.sin (y * (1 / 2 : ℝ)) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos him (by norm_num)) (by linarith)
          positivity⟩
    intro h0; have him0 := congr_arg Complex.im h0
    rw [zero_im, kummerM_one_add_one_im_eq hN z] at him0
    linarith [mul_pos (by exact_mod_cast hN : (0 : ℝ) < N) hint_pos]
  have hy_gt : Real.pi < y := lt_of_not_ge hy_pi
  have hy_lt : y < 2 * Real.pi := by
    have hle := Complex.abs_im_le_norm z; rw [abs_of_pos him] at hle; exact hle.trans_lt hz
  have hsin_neg : Real.sin y < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hy_gt) (by linarith)
    rw [show y = (y - Real.pi) + Real.pi by ring, Real.sin_add_pi]; linarith
  by_cases hN2' : N = 2
  · subst hN2'; intro h0; have hbr := pow_div_factorial_mul_kummerM_one_add_one 2 z
    rw [h0, mul_zero, Finset.sum_range_succ, Finset.sum_range_one] at hbr
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at hbr
    have him_eq := congr_arg Complex.im (sub_eq_zero.mp hbr.symm)
    rw [exp_im, add_im, one_im, zero_add] at him_eq; nlinarith [Real.exp_pos x]
  by_cases hN3 : N = 3 ∧ 0 ≤ x
  · obtain ⟨rfl, hx0⟩ := hN3; intro h0
    have hbr := pow_div_factorial_mul_kummerM_one_add_one 3 z
    rw [h0, mul_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hbr
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hbr
    have him_eq := congr_arg Complex.im (sub_eq_zero.mp hbr.symm)
    rw [exp_im, add_im, add_im, one_im, zero_add, div_ofNat_im, sq, mul_im] at him_eq
    nlinarith [mul_neg_of_pos_of_neg (Real.exp_pos x) hsin_neg]
  let δ : ℝ := Real.pi / y; let t : ℝ := 1 - δ
  have ht0 : 0 < t := by dsimp only [t, δ]; rw [sub_pos, div_lt_one him]; exact hy_gt
  have ht1 : t < 1 / 2 := by
    have h12 : 1 / 2 < δ := by dsimp only [δ]; rw [lt_div_iff₀ him]; linarith
    dsimp only [t]; linarith
  let h : ℝ → ℝ := fun u ↦ (1 - u) ^ (N - 1) * Real.exp (x * u)
  let g : ℝ → ℝ := fun u ↦ h u * Real.sin (y * u)
  have hg_cont : Continuous g := by dsimp only [g, h]; fun_prop
  have hsplit : (∫ u in (0 : ℝ)..1, g u) =
      (∫ u in (0 : ℝ)..t, g u) + (∫ u in t..δ, g u) + (∫ u in δ..1, g u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 t)
      (hg_cont.intervalIntegrable t δ), intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 δ) (hg_cont.intervalIntegrable δ 1)]
  have hshift : (∫ u in δ..1, g u) = -∫ u in (0 : ℝ)..t, h (u + δ) * Real.sin (y * u) := by
    have hcomp := intervalIntegral.integral_comp_add_right g δ (a := (0 : ℝ)) (b := t)
    rw [zero_add, show t + δ = 1 by dsimp only [t]; ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : y * (u + δ) = y * u + Real.pi := by dsimp only [δ]; field_simp [him.ne']
    dsimp only [g]; rw [harg, Real.sin_add_pi]; ring
  have hpair : (∫ u in (0 : ℝ)..t, g u) + (∫ u in δ..1, g u) =
      ∫ u in (0 : ℝ)..t, (h u - h (u + δ)) * Real.sin (y * u) := by
    rw [hshift, ← sub_eq_add_neg, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 t)
      ((by dsimp only [h]; fun_prop : Continuous fun u ↦ h (u + δ) *
        Real.sin (y * u)).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp only [g]; ring
  have hmid_pos : 0 < ∫ u in t..δ, g u :=
    intervalIntegral.integral_pos (by linarith : t < δ) hg_cont.continuousOn (fun u hu ↦ by
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2, show δ < 1 by linarith]
      have hsin : 0 ≤ Real.sin (y * u) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg him.le (by linarith [hu.1.le]))
        ((mul_le_mul_of_nonneg_left hu.2 him.le).trans_eq (by dsimp only [δ]; field_simp [him.ne']))
      dsimp only [g, h]; positivity) ⟨(t + δ) / 2, ⟨by linarith, by linarith⟩, by
      have hu1 : 0 < 1 - (t + δ) / 2 := by linarith
      have hlt_pi : y * ((t + δ) / 2) < Real.pi := by
        calc y * ((t + δ) / 2) < y * δ := mul_lt_mul_of_pos_left (by linarith) him
          _ = Real.pi := by dsimp only [δ]; field_simp [him.ne']
      have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos him (by linarith)) hlt_pi
      dsimp only [g, h]; positivity⟩
  have hdiff_nn : 0 ≤ ∫ u in (0 : ℝ)..t, (h u - h (u + δ)) * Real.sin (y * u) := by
    refine intervalIntegral.integral_nonneg ht0.le fun u hu ↦ mul_nonneg (sub_nonneg.mpr ?_)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg him.le hu.1)
        ((mul_le_mul_of_nonneg_left hu.2 him.le).trans
          (by calc y * t = y - Real.pi := by dsimp only [t, δ]; field_simp [him.ne']
                _ ≤ Real.pi := by linarith)))
    have hu1_pos : 0 ≤ 1 - u := by linarith [hu.2]
    have hud_nn : 0 ≤ 1 - (u + δ) := by dsimp only [t] at hu; linarith [hu.2]
    rcases le_or_gt x 0 with hx0 | hxpos
    · have hpow : (1 - (u + δ)) ^ (N - 1) ≤ (1 - u) ^ (N - 1) := by
        gcongr; dsimp only [δ]; linarith [div_pos Real.pi_pos him]
      have hexp : Real.exp (x * (u + δ)) ≤ Real.exp (x * u) := Real.exp_le_exp.mpr
        (by have hdpos : 0 ≤ δ := by dsimp only [δ]; positivity
            linarith [mul_nonpos_of_nonpos_of_nonneg hx0 hdpos])
      dsimp only [h]; exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg hu1_pos _)
    · have hN4 : 4 ≤ N := by by_contra hlt; exact hN3 ⟨by omega, hxpos.le⟩
      have hlin : 1 - (u + δ) ≤ t * (1 - u) := by
        have hud0 : 0 ≤ u * δ := mul_nonneg hu.1 (by dsimp only [δ]; positivity)
        linarith [show t * (1 - u) - (1 - (u + δ)) = u * δ by dsimp only [t]; ring]
      have hpow : (1 - (u + δ)) ^ (N - 1) ≤ t ^ 3 * (1 - u) ^ (N - 1) := by
        have h1 := pow_le_pow_left₀ hud_nn hlin (N - 1); rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one ht0.le (by linarith) (by omega)) (pow_nonneg hu1_pos _))
      have hnorm_sq : x ^ 2 + y ^ 2 < (2 * Real.pi) ^ 2 := by
        have hsq := sq_lt_sq' (by linarith [norm_nonneg z, Real.pi_pos]) hz
        have hnsq : x ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
        linarith
      have hstep := four_sub_step_exp_bound ht0 ht1 hxpos hy_gt hnorm_sq rfl
      have hexp_split : Real.exp (x * (u + δ)) = Real.exp (x * u) * Real.exp (δ * x) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [h]; rw [hexp_split]
      calc (1 - (u + δ)) ^ (N - 1) * (Real.exp (x * u) * Real.exp (δ * x))
          ≤ (t ^ 3 * (1 - u) ^ (N - 1)) * (Real.exp (x * u) * Real.exp (δ * x)) := by gcongr
        _ = ((1 - u) ^ (N - 1) * Real.exp (x * u)) * (t ^ 3 * Real.exp (δ * x)) := by ring
        _ ≤ ((1 - u) ^ (N - 1) * Real.exp (x * u)) * 1 :=
            mul_le_mul_of_nonneg_left hstep.le (by positivity)
        _ = (1 - u) ^ (N - 1) * Real.exp (x * u) := mul_one _
  have hint_total : 0 < ∫ u in (0 : ℝ)..1, g u := by linarith [hsplit, hpair, hmid_pos, hdiff_nn]
  intro h0; have him0 := congr_arg Complex.im h0
  rw [zero_im, kummerM_one_add_one_im_eq hN z] at him0
  linarith [mul_pos (by exact_mod_cast hN : (0 : ℝ) < N) hint_total]

/-- **Howard's zero-free disk theorem (1967)**: for every $N \ge 1$ and $z \in \mathbb{C}$ with
$\|z\| < 2\pi$, ${}_1F_1(1; N + 1; z) \ne 0$. -/
theorem kummerM_one_add_one_ne_zero_of_norm_lt_two_pi {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : kummerM 1 ((N : ℂ) + 1) z ≠ 0 := by
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · have hne := kummerM_one_add_one_ne_zero_of_im_pos hN
      (by simp [him_neg] : 0 < (starRingEnd ℂ z).im) (by simpa using hz)
    rw [kummerM_one_add_one_conj] at hne; exact fun h0 ↦ hne (by rw [h0, map_zero])
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him_zero])
    have hEq : kummerM 1 ((N : ℂ) + 1) z = (Real.kummerM 1 ((N : ℝ) + 1) z.re : ℂ) := by
      rw [hz_eq]; simpa using Real.complex_kummerM_ofReal 1 ((N : ℝ) + 1) z.re
    rw [hEq]; exact ofReal_ne_zero.mpr
      (Real.kummerM_pos zero_lt_one (by exact_mod_cast (by omega : 1 < N + 1)) z.re).ne'
  · exact kummerM_one_add_one_ne_zero_of_im_pos hN him_pos hz

/-- Boundary sharpness witness at $N = 1$ and $z = 2\pi i$: ${}_1F_1(1; 2; 2\pi i) = 0$. -/
theorem kummerM_one_two_two_pi_mul_I : kummerM 1 2 (2 * Real.pi * I) = 0 := by
  rw [kummerM_one_two two_pi_I_ne_zero, exp_two_pi_mul_I, sub_self, zero_div]

/-- Sharpness of the radius $2\pi$ in Howard's theorem. -/
theorem exists_norm_eq_two_pi_kummerM_one_two_eq_zero :
    ∃ z : ℂ, ‖z‖ = 2 * Real.pi ∧ kummerM 1 2 z = 0 := by
  refine ⟨2 * Real.pi * I, ?_, kummerM_one_two_two_pi_mul_I⟩
  rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_I, mul_one]

end Complex

namespace Bernoulli

/-- Two-variable holomorphic generating kernel of Howard's hypergeometric Bernoulli polynomials. -/
noncomputable def hypergeomBernoulliGenKernel (N : ℕ) (x z : ℂ) : ℂ :=
  Complex.exp (x * z) / Complex.kummerM 1 ((N : ℂ) + 1) z

/-- Definitional formula for `Bernoulli.hypergeomBernoulliGenKernel`. -/
theorem hypergeomBernoulliGenKernel_def (N : ℕ) (x z : ℂ) : hypergeomBernoulliGenKernel N x z =
    Complex.exp (x * z) / Complex.kummerM 1 ((N : ℂ) + 1) z := by rfl

/-- At $z = 0$, `hypergeomBernoulliGenKernel N x 0 = 1`. -/
@[simp, grind =] theorem hypergeomBernoulliGenKernel_zero_right (N : ℕ) (x : ℂ) :
    hypergeomBernoulliGenKernel N x 0 = 1 := by
  rw [hypergeomBernoulliGenKernel_def, mul_zero, Complex.exp_zero, Complex.kummerM_zero_right,
    div_one]

/-- Classical $N = 1$ bridge: `hypergeomBernoulliGenKernel 1 x z = bernoulliGenKernel x z`. -/
theorem hypergeomBernoulliGenKernel_one_eq (x z : ℂ) :
    hypergeomBernoulliGenKernel 1 x z = bernoulliGenKernel x z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [hypergeomBernoulliGenKernel_zero_right, bernoulliGenKernel_zero]
  · rw [hypergeomBernoulliGenKernel_def, show ((1 : ℕ) : ℂ) + 1 = 2 by norm_num,
      Complex.kummerM_one_two hz0, bernoulliGenKernel_of_ne_zero x hz0]; field_simp [hz0]

/-- Off-zero formula for `hypergeomBernoulliGenKernel`. -/
theorem hypergeomBernoulliGenKernel_of_ne_zero (N : ℕ) (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hypergeomBernoulliGenKernel N x z = (z ^ N * Complex.exp (x * z) / (N.factorial : ℂ)) /
      (Complex.exp z - ∑ k ∈ range N, z ^ k / (k.factorial : ℂ)) := by
  rw [← Complex.pow_div_factorial_mul_kummerM_one_add_one N z, hypergeomBernoulliGenKernel_def]
  have hfac := div_ne_zero (pow_ne_zero N hz) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
  rw [show z ^ N * Complex.exp (x * z) / (N.factorial : ℂ) =
      (z ^ N / (N.factorial : ℂ)) * Complex.exp (x * z) by ring, mul_div_mul_left _ _ hfac]

/-- On $\|z\| < 2\pi$ for $1 \le N$, $z \mapsto K_N(x, z)$ is complex differentiable. -/
theorem differentiableAt_hypergeomBernoulliGenKernel {N : ℕ} (hN : 1 ≤ N) (x : ℂ)
    {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : DifferentiableAt ℂ (hypergeomBernoulliGenKernel N x) z := by
  exact ((differentiableAt_id.const_mul x).cexp).div
    (Complex.analyticOnNhd_kummerM 1 (natCast_add_one_add_ne_zero N) z trivial).differentiableAt
    (Complex.kummerM_one_add_one_ne_zero_of_norm_lt_two_pi hN hz)

/-- On $\{z \in \mathbb{C} : \|z\| < 2\pi\}$ for $1 \le N$, $K_N(x, \cdot)$ is differentiable. -/
theorem differentiableOn_hypergeomBernoulliGenKernel {N : ℕ} (hN : 1 ≤ N) (x : ℂ) :
    DifferentiableOn ℂ (hypergeomBernoulliGenKernel N x) {z : ℂ | ‖z‖ < 2 * Real.pi} :=
  fun _ hz ↦ (differentiableAt_hypergeomBernoulliGenKernel hN x hz).differentiableWithinAt

/-- On $\{z \in \mathbb{C} : \|z\| < 2\pi\}$ for $1 \le N$, $K_N(x, \cdot)$ is analytic. -/
theorem analyticOnNhd_hypergeomBernoulliGenKernel {N : ℕ} (hN : 1 ≤ N) (x : ℂ) :
    AnalyticOnNhd ℂ (hypergeomBernoulliGenKernel N x) {z : ℂ | ‖z‖ < 2 * Real.pi} :=
  (differentiableOn_hypergeomBernoulliGenKernel hN x).analyticOnNhd
    (isOpen_lt continuous_norm continuous_const)

private lemma iteratedDeriv_kummerM_one_add_one_zero (N m : ℕ) :
    iteratedDeriv m (Complex.kummerM 1 ((N : ℂ) + 1)) 0 =
      (m.factorial : ℂ) * ((N.factorial : ℂ) / ((N + m).factorial : ℂ)) := by
  let c : ℕ → ℂ := fun k ↦ (N.factorial : ℂ) / ((N + k).factorial : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have hnorm := (Complex.hasSum_kummerM_one_add_one N (1 : ℂ)).summable.tendsto_atTop_zero.norm
    simp only [one_pow, mul_one, norm_zero] at hnorm
    refine p.le_radius_of_tendsto (r := 1) (l := 0) (hnorm.congr fun k ↦ ?_)
    dsimp only [p, c]; rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
  have hfps : HasFPowerSeriesOnBall (Complex.kummerM 1 ((N : ℂ) + 1)) p 0 1 := by
    refine ⟨hrad, one_pos, fun {y} _ ↦ ?_⟩; rw [zero_add]
    exact (Complex.hasSum_kummerM_one_add_one N y).congr_fun fun k ↦ by
      dsimp only [p, c]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hfac := hfps.factorial_smul 1 m
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  exact hfac.symm

private lemma iteratedDeriv_exp_mul_zero (x : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (x * z)) 0 = x ^ n := by
  suffices h : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ Complex.exp (x * z)) =
      fun z : ℂ ↦ x ^ k * Complex.exp (x * z) by rw [h n]; simp
  intro k; induction k with
  | zero => ext z; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext z
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * z) * x) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul x).cexp
    refine ((hexp.const_mul (x ^ k)).congr_deriv ?_).deriv; rw [pow_succ]; ring

/-- At $z = 0$, the $n$-th complex derivative of $z \mapsto K_N(x, z)$ equals
`Polynomial.aeval x (Polynomial.bernoulliHypergeom N n)` for $1 \le N$. -/
theorem iteratedDeriv_hypergeomBernoulliGenKernel_zero {N : ℕ} (hN : 1 ≤ N) (x : ℂ) (n : ℕ) :
    iteratedDeriv n (hypergeomBernoulliGenKernel N x) 0 =
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hball : {z : ℂ | ‖z‖ < 2 * Real.pi} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [Real.pi_pos])
    have hev : (fun z : ℂ ↦ hypergeomBernoulliGenKernel N x z *
        Complex.kummerM 1 ((N : ℂ) + 1) z) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ Complex.exp (x * z) :=
      Filter.eventually_of_mem hball fun z hz ↦ by dsimp only; rw [hypergeomBernoulliGenKernel_def,
        div_mul_cancel₀ _ (Complex.kummerM_one_add_one_ne_zero_of_norm_lt_two_pi hN hz)]
    have hideriv := hev.iteratedDeriv_eq n
    have hcd1 : ContDiffAt ℂ (n : WithTop ℕ∞) (hypergeomBernoulliGenKernel N x) 0 :=
      ((analyticOnNhd_hypergeomBernoulliGenKernel hN x 0
        (by simp [Real.pi_pos])).contDiffAt).of_le le_top
    have hcd2 : ContDiffAt ℂ (n : WithTop ℕ∞) (Complex.kummerM 1 ((N : ℂ) + 1)) 0 :=
      (Complex.analyticOnNhd_kummerM 1 (natCast_add_one_add_ne_zero N) 0
        trivial).contDiffAt.of_le le_top
    have hmul := iteratedDeriv_mul (x := (0 : ℂ)) hcd1 hcd2
    rw [Pi.mul_def] at hmul; rw [hmul, iteratedDeriv_exp_mul_zero] at hideriv
    have hscaled := congr_arg
      (((N + n).factorial : ℂ) / ((N.factorial : ℂ) * (n.factorial : ℂ)) * ·) hideriv
    have hsum_lhs : ((N + n).factorial : ℂ) / ((N.factorial : ℂ) * (n.factorial : ℂ)) *
          (∑ i ∈ range (n + 1), (n.choose i : ℂ) * iteratedDeriv i (hypergeomBernoulliGenKernel N x)
            0 * iteratedDeriv (n - i) (Complex.kummerM 1 ((N : ℂ) + 1)) 0) =
        ∑ i ∈ range (n + 1), ((N + n).choose i : ℂ) *
          iteratedDeriv i (hypergeomBernoulliGenKernel N x) 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedDeriv_kummerM_one_add_one_zero N (n - i)]
      have hch1 := factorial_div_mul_factorial_eq_choose ℂ hin
      have hch2 := factorial_div_mul_factorial_eq_choose ℂ (by omega : i ≤ N + n)
      rw [show N + n - i = N + (n - i) by omega] at hch2; rw [← hch1, ← hch2]
      field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero,
        Nat.cast_ne_zero.mpr n.factorial_ne_zero, Nat.cast_ne_zero.mpr i.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero,
        Nat.cast_ne_zero.mpr (N + (n - i)).factorial_ne_zero]
    have hc := factorial_div_mul_factorial_eq_choose ℂ (Nat.le_add_left n N)
    rw [Nat.add_sub_cancel] at hc; rw [hsum_lhs, mul_comm (N.factorial : ℂ), hc] at hscaled
    have hpoly := Polynomial.sum_choose_add_aeval_bernoulliHypergeom N n x
    rw [Finset.sum_range_succ] at hscaled hpoly
    have hprev : ∑ i ∈ range n, ((N + n).choose i : ℂ) *
        iteratedDeriv i (hypergeomBernoulliGenKernel N x) 0 = ∑ i ∈ range n,
          ((N + n).choose i : ℂ) * Polynomial.aeval x (Polynomial.bernoulliHypergeom N i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    rw [hprev, ← hpoly] at hscaled
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n N)).ne')
      (add_left_cancel hscaled)

private lemma hasFPowerSeriesOnBall_hypergeomBernoulliGenKernel_of_lt {N : ℕ} (hN : 1 ≤ N)
    (x : ℂ) {R : ℝ≥0} (hR0 : 0 < R) (hR : (R : ℝ) < 2 * Real.pi) :
    HasFPowerSeriesOnBall (hypergeomBernoulliGenKernel N x)
      (cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R) 0 (R : ENNReal) :=
  ((differentiableOn_hypergeomBernoulliGenKernel hN x).mono fun _ hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR).hasFPowerSeriesOnBall hR0

private lemma cauchyPowerSeries_hypergeomBernoulliGenKernel_apply {N : ℕ} (hN : 1 ≤ N)
    (x : ℂ) {R : ℝ≥0} (hR0 : 0 < R) (hR : (R : ℝ) < 2 * Real.pi) (k : ℕ) (w : ℂ) :
    cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R k (fun _ ↦ w) =
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) * w ^ k / (k.factorial : ℂ) := by
  have hfac := (hasFPowerSeriesOnBall_hypergeomBernoulliGenKernel_of_lt hN x hR0 hR).factorial_smul
    1 k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_hypergeomBernoulliGenKernel_zero hN, nsmul_eq_mul] at hfac
  have hone : cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R k (fun _ ↦ (1 : ℂ)) =
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) / (k.factorial : ℂ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), mul_comm]; exact hfac
  have hw : cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R k (fun _ ↦ w) =
      w ^ k * cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R k (fun _ ↦ (1 : ℂ)) := by
    conv_lhs => rw [show (fun _ : Fin k ↦ w) = fun _ : Fin k ↦ w • (1 : ℂ) by ext; simp]
    rw [(cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R k).map_smul_univ]; simp
  rw [hw, hone]; ring

private lemma exists_midRadius_nnreal {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    ∃ R : ℝ≥0, 0 < R ∧ (R : ℝ) < 2 * Real.pi ∧ ‖z‖ < (R : ℝ) := by
  let Rval : ℝ := (‖z‖ + 2 * Real.pi) / 2
  let R : ℝ≥0 := ⟨Rval, by dsimp only [Rval]; linarith [norm_nonneg z, Real.pi_pos]⟩
  refine ⟨R, ?_, by change Rval < _; dsimp only [Rval]; linarith,
    by change _ < Rval; dsimp only [Rval]; linarith⟩
  exact_mod_cast (by change (0 : ℝ) < Rval; dsimp only [Rval]; linarith [norm_nonneg z] :
    0 < (R : ℝ))

/-- Convergent exponential generating series of Howard's hypergeometric Bernoulli polynomials on
$\|z\| < 2\pi$ for $1 \le N$. -/
theorem hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial {N : ℕ} (hN : 1 ≤ N) (x : ℂ)
    {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : HasSum (fun k : ℕ ↦
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) * z ^ k / (k.factorial : ℂ))
      (hypergeomBernoulliGenKernel N x z) := by
  obtain ⟨R, hR0, hR, hzR⟩ := exists_midRadius_nnreal hz
  have hmem : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR
  have hsum := (hasFPowerSeriesOnBall_hypergeomBernoulliGenKernel_of_lt hN x hR0 hR).hasSum hmem
  rw [zero_add] at hsum
  exact hsum.congr_fun fun k ↦
    (cauchyPowerSeries_hypergeomBernoulliGenKernel_apply hN x hR0 hR k z).symm

/-- `tsum` evaluation of the hypergeometric Bernoulli polynomial generating series
on $\|z\| < 2\pi$. -/
theorem tsum_aeval_bernoulliHypergeom_mul_pow_div_factorial {N : ℕ} (hN : 1 ≤ N) (x : ℂ)
    {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : (∑' k : ℕ,
      Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) * z ^ k / (k.factorial : ℂ)) =
      hypergeomBernoulliGenKernel N x z :=
  (hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial hN x hz).tsum_eq

/-- Absolute summability of the hypergeometric Bernoulli polynomial generating series on
$\|z\| < 2\pi$. -/
theorem summable_norm_aeval_bernoulliHypergeom_mul_pow_div_factorial {N : ℕ} (hN : 1 ≤ N)
    (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : Summable (fun k : ℕ ↦
      ‖Polynomial.aeval x (Polynomial.bernoulliHypergeom N k) * z ^ k / (k.factorial : ℂ)‖) := by
  obtain ⟨R, hR0, hR, hzR⟩ := exists_midRadius_nnreal hz
  have hfps := hasFPowerSeriesOnBall_hypergeomBernoulliGenKernel_of_lt hN x hR0 hR
  have hmem : z ∈ Metric.eball (0 : ℂ)
      (cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R).radius := by
    refine Metric.eball_subset_eball hfps.r_le ?_
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR
  refine ((cauchyPowerSeries (hypergeomBernoulliGenKernel N x) 0 R).summable_norm_apply
    hmem).congr fun k ↦ ?_
  rw [cauchyPowerSeries_hypergeomBernoulliGenKernel_apply hN x hR0 hR k z]

end Bernoulli

end AnalyticHowardAndKernel
