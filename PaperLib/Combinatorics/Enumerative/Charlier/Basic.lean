module

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Analytic.Binomial

/-!
# Charlier Polynomials, Difference Operators, Inversion, and Generating Functions

This module develops the algebraic and analytic foundations of the division-free Charlier
polynomial families over commutative rings and over $\mathbb{R}$:

1. **Falling-factorial definitions, sign conventions, and low-degree polynomials**: In
   `namespace PaperLib.Polynomial`, over any commutative ring $R$, we define the monic Charlier
   polynomials `PaperLib.Polynomial.monicCharlier` ($c_k^{(a)}(X)$), the alternating
   Koekoek--Swarttouw Charlier polynomials `PaperLib.Polynomial.altCharlier`
   ($\tilde{c}_k^{(a)}(X) = (-1)^k c_k^{(a)}(X)$), and the grid-reflected polynomials
   `PaperLib.Polynomial.reversedCharlier` ($r_{n,k}(X) = c_k^{(1)}(n - X)$), together with
   constant-term splitting at $a = 1$, sign-duality identities, and explicit formulas for degrees
   $0, 1, 2, 3$.
2. **Evaluations, base change, monicity, and degree theory**: We establish pointwise and origin
   evaluations, functoriality under ring homomorphisms, monicity of
   `PaperLib.Polynomial.monicCharlier`, leading coefficients of `PaperLib.Polynomial.altCharlier`
   and `PaperLib.Polynomial.reversedCharlier`, and exact `degree` and `natDegree` formulas over
   arbitrary `[Nontrivial R]` commutative rings without assuming absence of zero divisors.
3. **Forward difference calculus and binomial inversion**: We prove the forward-difference lowering
   identity $c_{k+1}^{(a)}(X + 1) - c_{k+1}^{(a)}(X) = (k + 1) c_k^{(a)}(X)$ and the binomial
   inversion formula $(X)_k = \sum_{i=0}^k \binom{k}{i} a^{k - i} c_i^{(a)}(X)$ over any
   commutative ring $R$.
4. **Real exponential generating functions and sign discrepancy**: Using the analytic real binomial
   series and Cauchy products of absolutely convergent series, we prove the exponential generating
   functions $e^{-t}(1 + t)^x$ for `PaperLib.Polynomial.monicCharlier` and $e^t(1 - t)^x$ for
   `PaperLib.Polynomial.altCharlier` on $|t| < 1$, the global generating function
   $e^{-t}(1 + t)^m$ at natural arguments $m \in \mathbb{N}$ for all $t \in \mathbb{R}$, and the
   sign-discrepancy witness at $x = 1, t = 1/2$.
5. **Field-normalized bridge**: Over any field `K`, we connect `PaperLib.Polynomial.altCharlier`
   and `PaperLib.Polynomial.monicCharlier` to `Polynomial.charlierPoly`.

## Main definitions

- `PaperLib.Polynomial.monicCharlier`: monic Charlier polynomials over commutative rings.
- `PaperLib.Polynomial.altCharlier`: alternating Koekoek--Swarttouw Charlier polynomials.
- `PaperLib.Polynomial.reversedCharlier`: grid-reflected unit Charlier polynomials.

## Main results

- `PaperLib.Polynomial.monicCharlier_eq_neg_one_pow_add_sum_Icc`,
  `PaperLib.Polynomial.altCharlier_eq_sum`, `PaperLib.Polynomial.altCharlier_one_eq_sum`,
  `PaperLib.Polynomial.monicCharlier_zero`, `PaperLib.Polynomial.monicCharlier_one`,
  `PaperLib.Polynomial.monicCharlier_two`, `PaperLib.Polynomial.monicCharlier_three`,
  `PaperLib.Polynomial.monicCharlier_one_zero`, `PaperLib.Polynomial.monicCharlier_one_one`,
  `PaperLib.Polynomial.monicCharlier_one_two`, `PaperLib.Polynomial.monicCharlier_one_three`:
  series splittings, alternating-sum representations, and low-degree formulas.
- `PaperLib.Polynomial.eval_monicCharlier_zero`, `PaperLib.Polynomial.map_monicCharlier`,
  `PaperLib.Polynomial.monic_monicCharlier`, `PaperLib.Polynomial.degree_monicCharlier`,
  `PaperLib.Polynomial.natDegree_monicCharlier`, `PaperLib.Polynomial.eval_reversedCharlier`,
  `PaperLib.Polynomial.eval_reversedCharlier_zero`, `PaperLib.Polynomial.degree_reversedCharlier`,
  `PaperLib.Polynomial.natDegree_reversedCharlier`,
  `PaperLib.Polynomial.leadingCoeff_reversedCharlier`: evaluation, base-change, monicity, and
  degree APIs.
- `PaperLib.Polynomial.monicCharlier_comp_X_add_one_sub`,
  `PaperLib.Polynomial.descPochhammer_eq_sum_monicCharlier`: forward-difference lowering and
  binomial inversion.
- `PaperLib.Polynomial.hasSum_monicCharlier_one_div_factorial`,
  `PaperLib.Polynomial.hasSum_altCharlier_one_div_factorial`,
  `PaperLib.Polynomial.hasSum_monicCharlier_one_nat_div_factorial`,
  `PaperLib.Polynomial.tsum_monicCharlier_one_eval_one_half_ne`: real exponential generating
  functions and sign-discrepancy witness.
- `PaperLib.Polynomial.altCharlier_eq_pow_smul_charlierPoly`,
  `PaperLib.Polynomial.altCharlier_one_eq_charlierPoly`,
  `PaperLib.Polynomial.monicCharlier_eq_neg_pow_smul_charlierPoly`,
  `PaperLib.Polynomial.monicCharlier_one_eq_neg_one_pow_smul_charlierPoly`: bridges to
  `Polynomial.charlierPoly`.

## References

- G. Szegő, *Orthogonal Polynomials*, American Mathematical Society, 1939,
  `doi:10.1090/coll/023`.
- J. Labelle and Y. N. Yeh, *The Combinatorics of Laguerre, Charlier, and Hermite Polynomials*,
  Stud. Appl. Math. **80** (1989), 25–36, `doi:10.1002/sapm198980125`.
- H. Bavinck and R. Koekoek, *On a Difference Equation for Generalizations of Charlier
  Polynomials*, J. Approx. Theory **81** (1995), 195–206, `doi:10.1006/jath.1995.1044`.
- R. Koekoek, P. A. Lesky, and R. F. Swarttouw, *Hypergeometric Orthogonal Polynomials and Their
  $q$-Analogues*, Springer, 2010, `doi:10.1007/978-3-642-05014-5`.
* Minjia Shi, XiaoXiao Li, Patrick Solé, *Designs, permutations, and transitive groups*,
  arXiv:2105.07979 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Definitions, Series Splittings, and Low-Degree Expansions -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The $k$-th monic Charlier polynomial $c_k^{(a)}(X) \in R[X]$ over a commutative ring $R$ with
parameter $a \in R$:
$$c_k^{(a)}(X) = \sum_{i=0}^k (-1)^{k - i} \binom{k}{i} a^{k - i} (X)_i.$$ -/
noncomputable def monicCharlier (a : R) (k : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (k + 1),
    ((-1 : R) ^ (k - i) * (k.choose i : R) * a ^ (k - i)) • descPochhammer R i

/-- Definitional unfolding of `PaperLib.Polynomial.monicCharlier`. -/
theorem monicCharlier_def (a : R) (k : ℕ) :
    monicCharlier a k =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - i) * (k.choose i : R) * a ^ (k - i)) • descPochhammer R i := by
  simp only [monicCharlier]

/-- Expansion of `PaperLib.Polynomial.monicCharlier` using `Polynomial.C` multiplication. -/
theorem monicCharlier_eq_sum_C_mul (a : R) (k : ℕ) :
    monicCharlier a k =
      ∑ i ∈ Finset.range (k + 1),
        C ((-1 : R) ^ (k - i) * (k.choose i : R) * a ^ (k - i)) * descPochhammer R i := by
  rw [monicCharlier_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul]

/-- Constant-term splitting of `monicCharlier (1 : R) k` separating $i = 0$ from $1 \le i \le k$:
$$c_k^{(1)}(X) = (-1)^k + \sum_{i=1}^k (-1)^{k - i} \binom{k}{i} (X)_i.$$ -/
theorem monicCharlier_eq_neg_one_pow_add_sum_Icc (k : ℕ) :
    monicCharlier (1 : R) k =
      C ((-1 : R) ^ k) +
        ∑ i ∈ Finset.Icc 1 k, C ((-1 : R) ^ (k - i) * (k.choose i : R)) * descPochhammer R i := by
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  rw [monicCharlier_eq_sum_C_mul, hrange, Finset.sum_insert h0]
  simp

/-- The $k$-th alternating (Koekoek--Swarttouw sign convention) Charlier polynomial
$\tilde{c}_k^{(a)}(X) = (-1)^k c_k^{(a)}(X) \in R[X]$ over a commutative ring $R$. -/
noncomputable def altCharlier (a : R) (k : ℕ) : R[X] :=
  (-1 : R) ^ k • monicCharlier a k

/-- Definitional unfolding of `PaperLib.Polynomial.altCharlier`. -/
theorem altCharlier_def (a : R) (k : ℕ) :
    altCharlier a k = (-1 : R) ^ k • monicCharlier a k := by
  simp only [altCharlier]

/-- Falling-factorial expansion of `PaperLib.Polynomial.altCharlier`:
$$\tilde{c}_k^{(a)}(X) = \sum_{i=0}^k (-1)^i \binom{k}{i} a^{k - i} (X)_i.$$ -/
theorem altCharlier_eq_sum (a : R) (k : ℕ) :
    altCharlier a k =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : R) ^ i * (k.choose i : R) * a ^ (k - i)) • descPochhammer R i := by
  rw [altCharlier_def, monicCharlier_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [smul_smul]
  congr 1
  have hpow : (-1 : R) ^ k * (-1 : R) ^ (k - i) = (-1 : R) ^ i := by
    have hk : k = (k - i) + i := (Nat.sub_add_cancel hik).symm
    nth_rw 1 [hk]
    rw [pow_add, mul_right_comm, ← mul_pow]
    simp
  calc
    (-1 : R) ^ k * ((-1 : R) ^ (k - i) * (k.choose i : R) * a ^ (k - i)) =
        ((-1 : R) ^ k * (-1 : R) ^ (k - i)) * (k.choose i : R) * a ^ (k - i) := by ring
    _ = (-1 : R) ^ i * (k.choose i : R) * a ^ (k - i) := by rw [hpow]

/-- Unit-parameter falling-factorial expansion of `PaperLib.Polynomial.altCharlier`:
$$\tilde{c}_k^{(1)}(X) = \sum_{i=0}^k (-1)^i \binom{k}{i} (X)_i.$$ -/
theorem altCharlier_one_eq_sum (k : ℕ) :
    altCharlier (1 : R) k =
      ∑ i ∈ Finset.range (k + 1), ((-1 : R) ^ i * (k.choose i : R)) • descPochhammer R i := by
  rw [altCharlier_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Sign involution recovering `PaperLib.Polynomial.monicCharlier` from
`PaperLib.Polynomial.altCharlier`. -/
theorem monicCharlier_eq_neg_one_pow_smul_altCharlier (a : R) (k : ℕ) :
    monicCharlier a k = (-1 : R) ^ k • altCharlier a k := by
  rw [altCharlier_def, smul_smul, ← mul_pow]
  simp

/-- The degree-`0` monic Charlier polynomial is `1`. -/
@[simp, grind =]
theorem monicCharlier_zero (a : R) : monicCharlier a 0 = 1 := by
  simp [monicCharlier_def]

/-- The degree-`1` monic Charlier polynomial is `X - C a`. -/
theorem monicCharlier_one (a : R) : monicCharlier a 1 = X - C a := by
  rw [monicCharlier_eq_sum_C_mul, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
    descPochhammer_zero, Nat.sub_self, pow_zero, Nat.choose_self, descPochhammer_one, map_one,
    one_mul, neg_one_mul, C_neg]
  ring

/-- The degree-`2` monic Charlier polynomial is `X ^ 2 - C (2 * a + 1) * X + C (a ^ 2)`. -/
theorem monicCharlier_two (a : R) :
    monicCharlier a 2 = X ^ 2 - C (2 * a + 1) * X + C (a ^ 2) := by
  have hdesc2 : descPochhammer R 2 = X ^ 2 - X := by
    rw [descPochhammer_succ_right, descPochhammer_one, Nat.cast_one]
    ring
  have hch : ((2 : ℕ).choose 1 : R) = 2 := by norm_num
  rw [monicCharlier_eq_sum_C_mul, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, descPochhammer_zero,
    show 2 - 1 = 1 from rfl, show (-1 : R) ^ 2 = 1 by ring, pow_one, hch, descPochhammer_one,
    Nat.sub_self, pow_zero, Nat.choose_self, hdesc2, one_mul, map_one, map_add, map_mul,
    map_ofNat, C_neg]
  ring

/-- The degree-`3` monic Charlier polynomial is
`X ^ 3 - C (3 * a + 3) * X ^ 2 + C (3 * a ^ 2 + 3 * a + 2) * X - C (a ^ 3)`. -/
theorem monicCharlier_three (a : R) :
    monicCharlier a 3 =
      X ^ 3 - C (3 * a + 3) * X ^ 2 + C (3 * a ^ 2 + 3 * a + 2) * X - C (a ^ 3) := by
  have hdesc2 : descPochhammer R 2 = X ^ 2 - X := by
    rw [descPochhammer_succ_right, descPochhammer_one, Nat.cast_one]
    ring
  have hdesc3 : descPochhammer R 3 = X ^ 3 - 3 * X ^ 2 + 2 * X := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right, hdesc2, Nat.cast_ofNat]
    ring
  have hch1 : ((3 : ℕ).choose 1 : R) = 3 := by norm_num
  have hch2 : ((3 : ℕ).choose 2 : R) = 3 := by norm_num
  rw [monicCharlier_eq_sum_C_mul, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, descPochhammer_zero,
    show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, Nat.sub_self, pow_zero, pow_one,
    hch1, hch2, Nat.choose_self, descPochhammer_one, hdesc2, hdesc3, one_mul,
    show (-1 : R) ^ 3 = -1 by ring, show (-1 : R) ^ 2 = 1 by ring,
    map_one, map_add, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Unit specialization at degree `0`: `monicCharlier (1 : R) 0 = 1`. -/
theorem monicCharlier_one_zero : monicCharlier (1 : R) 0 = 1 :=
  monicCharlier_zero 1

/-- Unit specialization at degree `1`: `monicCharlier (1 : R) 1 = X - 1`. -/
theorem monicCharlier_one_one : monicCharlier (1 : R) 1 = X - 1 := by
  rw [monicCharlier_one, map_one]

/-- Unit specialization at degree `2`: `monicCharlier (1 : R) 2 = X ^ 2 - 3 * X + 1`. -/
theorem monicCharlier_one_two : monicCharlier (1 : R) 2 = X ^ 2 - 3 * X + 1 := by
  rw [monicCharlier_two]
  simp only [mul_one, one_pow, map_one, map_add, map_ofNat]
  ring

/-- Unit specialization at degree `3`:
`monicCharlier (1 : R) 3 = X ^ 3 - 6 * X ^ 2 + 8 * X - 1`. -/
theorem monicCharlier_one_three :
    monicCharlier (1 : R) 3 = X ^ 3 - 6 * X ^ 2 + 8 * X - 1 := by
  rw [monicCharlier_three]
  simp only [one_pow, mul_one, map_one, map_add, map_ofNat]
  ring

/-- The degree-`0` alternating Charlier polynomial is `1`. -/
@[simp, grind =]
theorem altCharlier_zero (a : R) : altCharlier a 0 = 1 := by
  simp [altCharlier_def]

/-- The degree-`1` alternating Charlier polynomial is `C a - X`. -/
theorem altCharlier_one (a : R) : altCharlier a 1 = C a - X := by
  rw [altCharlier_def, pow_one, monicCharlier_one, neg_one_smul]
  ring

end CommRing

section ReversedDefs

/-- The reversed unit Charlier polynomial $r_{n,k}(X) = c_k^{(1)}(n - X) \in R[X]$ of ambient
order $n$ and degree $k$ over a commutative ring $R$. -/
noncomputable def reversedCharlier (R : Type*) [CommRing R] (n k : ℕ) : R[X] :=
  (monicCharlier (1 : R) k).comp ((n : R[X]) - X)

/-- Definitional unfolding of `PaperLib.Polynomial.reversedCharlier`. -/
theorem reversedCharlier_def (R : Type*) [CommRing R] (n k : ℕ) :
    reversedCharlier R n k = (monicCharlier (1 : R) k).comp ((n : R[X]) - X) := by
  simp only [reversedCharlier]

/-- At degree `0`, `reversedCharlier R n 0 = 1`. -/
@[simp, grind =]
theorem reversedCharlier_zero (R : Type*) [CommRing R] (n : ℕ) :
    reversedCharlier R n 0 = 1 := by
  simp [reversedCharlier_def]

end ReversedDefs

/-! ### Evaluations, Base Change, Monicity, and Degree Theory -/

section EvalAndDegree

variable {R : Type*} [CommRing R]

/-- Pointwise evaluation formula for `PaperLib.Polynomial.monicCharlier`. -/
theorem eval_monicCharlier (a x : R) (k : ℕ) :
    (monicCharlier a k).eval x =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - i) * (k.choose i : R) * a ^ (k - i) * (descPochhammer R i).eval x := by
  rw [monicCharlier_eq_sum_C_mul, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C]

/-- Evaluating `monicCharlier a k` at `0` yields `(-a) ^ k`. -/
@[simp, grind =]
theorem eval_monicCharlier_zero (a : R) (k : ℕ) :
    (monicCharlier a k).eval 0 = (-a) ^ k := by
  rw [eval_monicCharlier, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, descPochhammer_zero,
      eval_one, mul_one, ← mul_pow, neg_one_mul]
  · intro i _ hi0
    rw [descPochhammer_ne_zero_eval_zero R hi0, mul_zero]
  · simp

/-- Evaluating `altCharlier a k` at `x` multiplies `(monicCharlier a k).eval x` by `(-1) ^ k`. -/
@[simp, grind =]
theorem eval_altCharlier (a x : R) (k : ℕ) :
    (altCharlier a k).eval x = (-1 : R) ^ k * (monicCharlier a k).eval x := by
  rw [altCharlier_def, eval_smul, smul_eq_mul]

/-- Evaluating `altCharlier a k` at `0` yields `a ^ k`. -/
theorem eval_altCharlier_zero (a : R) (k : ℕ) :
    (altCharlier a k).eval 0 = a ^ k := by
  rw [eval_altCharlier, eval_monicCharlier_zero, ← mul_pow]
  simp

/-- Base-change functoriality of `PaperLib.Polynomial.monicCharlier` under ring homomorphisms. -/
@[simp, grind =]
theorem map_monicCharlier {S : Type*} [CommRing S] (f : R →+* S) (a : R) (k : ℕ) :
    (monicCharlier a k).map f = monicCharlier (f a) k := by
  rw [monicCharlier_eq_sum_C_mul, monicCharlier_eq_sum_C_mul, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, map_C, descPochhammer_map]
  congr 2
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast]

/-- Base-change functoriality of `PaperLib.Polynomial.altCharlier` under ring homomorphisms. -/
@[simp, grind =]
theorem map_altCharlier {S : Type*} [CommRing S] (f : R →+* S) (a : R) (k : ℕ) :
    (altCharlier a k).map f = altCharlier (f a) k := by
  rw [altCharlier_def, altCharlier_def, smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul, map_C,
    map_monicCharlier, map_pow, map_neg, map_one]

/-- Base-change functoriality of `PaperLib.Polynomial.reversedCharlier` under ring homomorphisms. -/
@[simp, grind =]
theorem map_reversedCharlier {S : Type*} [CommRing S] (f : R →+* S) (n k : ℕ) :
    (reversedCharlier R n k).map f = reversedCharlier S n k := by
  rw [reversedCharlier_def, reversedCharlier_def, map_comp, map_monicCharlier, map_one,
    Polynomial.map_sub, Polynomial.map_natCast, map_X]

private lemma descPochhammer_coeff_eq_zero_of_lt (i m : ℕ) (him : i < m) :
    (descPochhammer R i).coeff m = 0 := by
  rw [← descPochhammer_map (Int.castRingHom R) i, coeff_map,
    coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree ℤ i]), map_zero]

private lemma descPochhammer_coeff_self (i : ℕ) :
    (descPochhammer R i).coeff i = 1 := by
  have hlc : (descPochhammer ℤ i).coeff i = 1 := by
    have hm := (monic_descPochhammer ℤ i).leadingCoeff
    rwa [leadingCoeff, descPochhammer_natDegree ℤ i] at hm
  rw [← descPochhammer_map (Int.castRingHom R) i, coeff_map, hlc, map_one]

private lemma monicCharlier_coeff_eq_zero_of_lt (a : R) {k m : ℕ} (hkm : k < m) :
    (monicCharlier a k).coeff m = 0 := by
  rw [monicCharlier_eq_sum_C_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul, descPochhammer_coeff_eq_zero_of_lt i m (lt_of_le_of_lt hik hkm), mul_zero]

private lemma monicCharlier_coeff_self (a : R) (k : ℕ) :
    (monicCharlier a k).coeff k = 1 := by
  rw [monicCharlier_eq_sum_C_mul, finsetSum_coeff, Finset.sum_eq_single k]
  · simp [descPochhammer_coeff_self]
  · intro i hi hik
    have hlt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
    rw [coeff_C_mul, descPochhammer_coeff_eq_zero_of_lt i k hlt, mul_zero]
  · simp

private lemma natDegree_monicCharlier_le (a : R) (k : ℕ) :
    (monicCharlier a k).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hkm ↦ monicCharlier_coeff_eq_zero_of_lt a hkm

/-- Every `monicCharlier a k` is a monic polynomial over any commutative ring `R`. -/
theorem monic_monicCharlier (a : R) (k : ℕ) : (monicCharlier a k).Monic := by
  by_cases hR : Nontrivial R
  · have hdeg : (monicCharlier a k).natDegree = k :=
      le_antisymm (natDegree_monicCharlier_le a k)
        (le_natDegree_of_ne_zero (by rw [monicCharlier_coeff_self]; exact one_ne_zero))
    rw [Monic, leadingCoeff, hdeg, monicCharlier_coeff_self]
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact Subsingleton.elim _ _

/-- Over a nontrivial commutative ring `R`, `monicCharlier a k` has exact degree `k`. -/
@[simp, grind =]
theorem degree_monicCharlier [Nontrivial R] (a : R) (k : ℕ) :
    (monicCharlier a k).degree = k := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_monicCharlier_le a k))
  · rw [monicCharlier_coeff_self]
    exact one_ne_zero

/-- Over a nontrivial commutative ring `R`, `monicCharlier a k` has exact `natDegree` equal to
`k`. -/
@[simp, grind =]
theorem natDegree_monicCharlier [Nontrivial R] (a : R) (k : ℕ) :
    (monicCharlier a k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_monicCharlier a k)

/-- The leading coefficient of `altCharlier a k` is `(-1) ^ k`. -/
theorem leadingCoeff_altCharlier (a : R) (k : ℕ) :
    (altCharlier a k).leadingCoeff = (-1 : R) ^ k := by
  by_cases hR : Nontrivial R
  · have hle : (altCharlier a k).natDegree ≤ k := by
      rw [altCharlier_def]
      exact (natDegree_smul_le _ _).trans (natDegree_monicCharlier_le a k)
    have hcoeff : (altCharlier a k).coeff k = (-1 : R) ^ k := by
      rw [altCharlier_def, AddMonoidAlgebra.coeff_smul_apply, monicCharlier_coeff_self,
        smul_eq_mul, mul_one]
    have hne : (-1 : R) ^ k ≠ 0 := (IsUnit.pow k isUnit_one.neg).ne_zero
    have hdeg : (altCharlier a k).natDegree = k :=
      le_antisymm hle (le_natDegree_of_ne_zero (hcoeff ▸ hne))
    rw [leadingCoeff, hdeg, hcoeff]
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact Subsingleton.elim _ _

/-- Over a nontrivial commutative ring `R`, `altCharlier a k` has exact degree `k`. -/
@[simp, grind =]
theorem degree_altCharlier [Nontrivial R] (a : R) (k : ℕ) :
    (altCharlier a k).degree = k := by
  have hle : (altCharlier a k).natDegree ≤ k := by
    rw [altCharlier_def]
    exact (natDegree_smul_le _ _).trans (natDegree_monicCharlier_le a k)
  refine le_antisymm (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hle))
    (le_degree_of_ne_zero ?_)
  rw [altCharlier_def, AddMonoidAlgebra.coeff_smul_apply, monicCharlier_coeff_self, smul_eq_mul,
    mul_one]
  exact (IsUnit.pow k isUnit_one.neg).ne_zero

/-- Over a nontrivial commutative ring `R`, `altCharlier a k` has exact `natDegree` equal to
`k`. -/
@[simp, grind =]
theorem natDegree_altCharlier [Nontrivial R] (a : R) (k : ℕ) :
    (altCharlier a k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_altCharlier a k)

/-- Pointwise evaluation of `PaperLib.Polynomial.reversedCharlier`:
`r_{n,k}(x) = c_k^{(1)}(n - x)`. -/
@[simp, grind =]
theorem eval_reversedCharlier (n k : ℕ) (x : R) :
    (reversedCharlier R n k).eval x = (monicCharlier (1 : R) k).eval ((n : R) - x) := by
  rw [reversedCharlier_def, eval_comp, eval_sub, eval_natCast, eval_X]

end EvalAndDegree

section ReversedDegree

/-- Evaluating `reversedCharlier R n k` at `0` yields `(monicCharlier (1 : R) k).eval (n : R)`. -/
theorem eval_reversedCharlier_zero (R : Type*) [CommRing R] (n k : ℕ) :
    (reversedCharlier R n k).eval 0 = (monicCharlier (1 : R) k).eval (n : R) := by
  simp

private lemma natDegree_int_sub_X (n : ℕ) : ((n : ℤ[X]) - X).natDegree = 1 := by
  rw [sub_eq_neg_add, ← C_eq_natCast, natDegree_add_C, natDegree_neg, natDegree_X]

private lemma leadingCoeff_int_sub_X (n : ℕ) : ((n : ℤ[X]) - X).leadingCoeff = -1 := by
  rw [leadingCoeff, natDegree_int_sub_X]
  simp

private lemma natDegree_reversedCharlier_int (n k : ℕ) :
    (reversedCharlier ℤ n k).natDegree = k := by
  rw [reversedCharlier_def, natDegree_comp, natDegree_monicCharlier, natDegree_int_sub_X, mul_one]

private lemma reversedCharlier_coeff_eq_zero_of_lt (R : Type*) [CommRing R] (n : ℕ) {k m : ℕ}
    (hkm : k < m) : (reversedCharlier R n k).coeff m = 0 := by
  rw [← map_reversedCharlier (Int.castRingHom R) n k, coeff_map,
    coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_reversedCharlier_int]), map_zero]

private lemma reversedCharlier_coeff_self (R : Type*) [CommRing R] (n k : ℕ) :
    (reversedCharlier R n k).coeff k = (-1 : R) ^ k := by
  have hint : (reversedCharlier ℤ n k).coeff k = (-1 : ℤ) ^ k := by
    have hdeg1 : ((n : ℤ[X]) - X).natDegree ≠ 0 := by
      rw [natDegree_int_sub_X]
      exact Nat.one_ne_zero
    have hlc := leadingCoeff_comp (p := monicCharlier (1 : ℤ) k) (q := (n : ℤ[X]) - X) hdeg1
    rw [← reversedCharlier_def, (monic_monicCharlier (1 : ℤ) k).leadingCoeff, one_mul,
      leadingCoeff_int_sub_X, natDegree_monicCharlier] at hlc
    rwa [leadingCoeff, natDegree_reversedCharlier_int] at hlc
  rw [← map_reversedCharlier (Int.castRingHom R) n k, coeff_map, hint, map_pow, map_neg, map_one]

/-- Over a nontrivial commutative ring `R`, `reversedCharlier R n k` has exact degree `k`. -/
@[simp, grind =]
theorem degree_reversedCharlier (R : Type*) [CommRing R] [Nontrivial R] (n k : ℕ) :
    (reversedCharlier R n k).degree = k := by
  have hle : (reversedCharlier R n k).natDegree ≤ k :=
    natDegree_le_iff_coeff_eq_zero.mpr fun _ hkm ↦ reversedCharlier_coeff_eq_zero_of_lt R n hkm
  refine le_antisymm (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hle))
    (le_degree_of_ne_zero ?_)
  rw [reversedCharlier_coeff_self]
  exact (IsUnit.pow k isUnit_one.neg).ne_zero

/-- Over a nontrivial commutative ring `R`, `reversedCharlier R n k` has exact `natDegree` equal
to `k`. -/
@[simp, grind =]
theorem natDegree_reversedCharlier (R : Type*) [CommRing R] [Nontrivial R] (n k : ℕ) :
    (reversedCharlier R n k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_reversedCharlier R n k)

/-- The leading coefficient of `reversedCharlier R n k` is `(-1 : R) ^ k`. -/
theorem leadingCoeff_reversedCharlier (R : Type*) [CommRing R] (n k : ℕ) :
    (reversedCharlier R n k).leadingCoeff = (-1 : R) ^ k := by
  by_cases hR : Nontrivial R
  · rw [leadingCoeff, natDegree_reversedCharlier R n k, reversedCharlier_coeff_self]
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact Subsingleton.elim _ _

end ReversedDegree

/-! ### Forward Difference Calculus and Binomial Inversion -/

section DifferenceAndInversion

variable {R : Type*} [CommRing R]

/-- Forward difference of the falling factorial `descPochhammer R (j + 1)`:
`(X + 1)_{j + 1} - (X)_{j + 1} = (j + 1) • (X)_j`. -/
theorem descPochhammer_succ_comp_X_add_one_sub (j : ℕ) :
    (descPochhammer R (j + 1)).comp (X + 1) - descPochhammer R (j + 1) =
      ((j + 1 : ℕ) : R) • descPochhammer R j := by
  have hcomp : (descPochhammer R (j + 1)).comp (X + 1) = (X + 1) * descPochhammer R j := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp,
      add_sub_cancel_right, comp_X]
  rw [hcomp, descPochhammer_succ_right, smul_eq_C_mul, C_eq_natCast]
  push_cast
  ring

/-- Forward-difference lowering identity for `PaperLib.Polynomial.monicCharlier`:
$$c_{k+1}^{(a)}(X + 1) - c_{k+1}^{(a)}(X) = (k + 1)\, c_k^{(a)}(X).$$ -/
theorem monicCharlier_comp_X_add_one_sub (a : R) (k : ℕ) :
    (monicCharlier a (k + 1)).comp (X + 1) - monicCharlier a (k + 1) =
      ((k + 1 : ℕ) : R) • monicCharlier a k := by
  have hlin : (monicCharlier a (k + 1)).comp (X + 1) - monicCharlier a (k + 1) =
      ∑ i ∈ Finset.range (k + 2),
        ((-1 : R) ^ (k + 1 - i) * ((k + 1).choose i : R) * a ^ (k + 1 - i)) •
          ((descPochhammer R i).comp (X + 1) - descPochhammer R i) := by
    rw [monicCharlier_eq_sum_C_mul, sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comp, C_comp, ← mul_sub, smul_eq_C_mul]
  rw [hlin, Finset.sum_range_succ']
  simp only [descPochhammer_zero, one_comp, sub_self, smul_zero, add_zero,
    Nat.succ_sub_succ_eq_sub, descPochhammer_succ_comp_X_add_one_sub]
  rw [monicCharlier_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  have habs : ((k + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R) =
      ((k + 1 : ℕ) : R) * (k.choose j : R) := by
    simpa only [Nat.cast_mul] using
      congrArg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq k j).symm
  calc
    (-1 : R) ^ (k - j) * ((k + 1).choose (j + 1) : R) * a ^ (k - j) * ((j + 1 : ℕ) : R) =
        (((k + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R)) *
          ((-1 : R) ^ (k - j) * a ^ (k - j)) := by ring
    _ = ((k + 1 : ℕ) : R) * ((-1 : R) ^ (k - j) * (k.choose j : R) * a ^ (k - j)) := by
      rw [habs]
      ring

/-- Binomial inversion recovering `descPochhammer R k` from `PaperLib.Polynomial.monicCharlier`:
$$(X)_k = \sum_{i=0}^k \binom{k}{i} a^{k - i}\, c_i^{(a)}(X).$$ -/
theorem descPochhammer_eq_sum_monicCharlier (a : R) (k : ℕ) :
    descPochhammer R k =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : R) * a ^ (k - i)) • monicCharlier a i := by
  have hexp :
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : R) * a ^ (k - i)) • monicCharlier a i =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          ((k.choose i : R) * (i.choose j : R) * (-1 : R) ^ (i - j) * a ^ (k - j)) •
            descPochhammer R j := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [monicCharlier_def, Finset.smul_sum]
    have hsub :
        (∑ j ∈ Finset.range (i + 1),
          ((k.choose i : R) * a ^ (k - i)) •
            (((-1 : R) ^ (i - j) * (i.choose j : R) * a ^ (i - j)) • descPochhammer R j)) =
        ∑ j ∈ Finset.range (i + 1),
          ((k.choose i : R) * (i.choose j : R) * (-1 : R) ^ (i - j) * a ^ (k - j)) •
            descPochhammer R j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : a ^ (k - i) * a ^ (i - j) = a ^ (k - j) := by
        rw [← pow_add, show k - i + (i - j) = k - j by omega]
      rw [smul_smul]
      congr 1
      calc
        (k.choose i : R) * a ^ (k - i) *
            ((-1 : R) ^ (i - j) * (i.choose j : R) * a ^ (i - j)) =
            (k.choose i : R) * (i.choose j : R) * (-1 : R) ^ (i - j) *
              (a ^ (k - i) * a ^ (i - j)) := by ring
        _ = (k.choose i : R) * (i.choose j : R) * (-1 : R) ^ (i - j) * a ^ (k - j) := by
          rw [hpow]
    rw [hsub]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hik)) fun j _ hnot ↦ ?_
    have hij : i < j := by
      rw [Finset.mem_range] at hnot
      omega
    simp [Nat.choose_eq_zero_of_lt hij]
  rw [hexp, Finset.sum_comm]
  symm
  rw [Finset.sum_eq_single k]
  · have hsingle :
        ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : R) * (i.choose k : R) * (-1 : R) ^ (i - k) * a ^ (k - k)) •
            descPochhammer R k = descPochhammer R k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hik
        have hlt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
        simp [Nat.choose_eq_zero_of_lt hlt]
      · simp
    exact hsingle
  · intro j hj hjk
    have hlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
    rw [← Finset.sum_smul]
    suffices hcoef :
        (∑ i ∈ Finset.range (k + 1),
          (k.choose i : R) * (i.choose j : R) * (-1 : R) ^ (i - j) * a ^ (k - j)) = 0 by
      rw [hcoef, zero_smul]
    have hsplit : Finset.range (k + 1) = Finset.range j ∪ Finset.Icc j k := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Icc j k) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1
      rw [Finset.mem_Icc] at hi2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow :
        (∑ x ∈ Finset.range j,
          (k.choose x : R) * (x.choose j : R) * (-1 : R) ^ (x - j) * a ^ (k - j)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)]
    rw [hlow, zero_add]
    have hbij :
        (∑ x ∈ Finset.Icc j k,
          (k.choose x : R) * (x.choose j : R) * (-1 : R) ^ (x - j) * a ^ (k - j)) =
        (k.choose j : R) * a ^ (k - j) *
          ∑ l ∈ Finset.range (k - j + 1), (-1 : R) ^ l * (1 : R) ^ (k - j - l) *
            ((k - j).choose l : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ x - j) ?_ ?_ ?_ ?_
      · intro x hx
        have hxj := Finset.mem_Icc.mp hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ heq
        have h₁ := (Finset.mem_Icc.mp hx₁).1
        have h₂ := (Finset.mem_Icc.mp hx₂).1
        omega
      · intro l hl
        have hlk : l ≤ k - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact ⟨j + l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx
        have hxj := Finset.mem_Icc.mp hx
        have htrinom : (k.choose x : R) * (x.choose j : R) =
            (k.choose j : R) * ((k - j).choose (x - j) : R) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast (R := R)) (Nat.choose_mul (n := k) hxj.1)
        rw [one_pow, mul_one, htrinom]
        ring
    rw [hbij, ← add_pow (-1 : R) 1 (k - j), neg_add_cancel, zero_pow (by omega), mul_zero]
  · simp

end DifferenceAndInversion

/-! ### Real Exponential Generating Functions and Sign Discrepancy -/

section RealEGF

private lemma hasSum_exp_neg_div_factorial (t : ℝ) :
    HasSum (fun m : ℕ ↦ (-t) ^ m / (Nat.factorial m : ℝ)) (Real.exp (-t)) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (-t)
  rwa [NormedSpace.expSeries_apply_eq_div' (-t), ← Real.exp_eq_exp_ℝ] at h

private lemma hasSum_monicCharlier_of_hasSum_descPochhammer {x t S : ℝ}
    (hg : HasSum (fun i : ℕ ↦ (descPochhammer ℝ i).eval x * t ^ i / (i.factorial : ℝ)) S) :
    HasSum (fun k : ℕ ↦ (monicCharlier (1 : ℝ) k).eval x * t ^ k / (k.factorial : ℝ))
      (Real.exp (-t) * S) := by
  let g : ℕ → ℝ := fun i ↦ (descPochhammer ℝ i).eval x * t ^ i / (i.factorial : ℝ)
  let f : ℕ → ℝ := fun m ↦ (-t) ^ m / (m.factorial : ℝ)
  have hf : HasSum f (Real.exp (-t)) := hasSum_exp_neg_div_factorial t
  have hcauchy :=
    hasSum_sum_range_mul_of_summable_norm hg.summable.norm hf.summable.norm
  rw [hg.tsum_eq, hf.tsum_eq, mul_comm S (Real.exp (-t))] at hcauchy
  refine hcauchy.congr_fun fun k ↦ ?_
  rw [eval_monicCharlier, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hpow : t ^ i * (-t) ^ (k - i) = (-1 : ℝ) ^ (k - i) * t ^ k := by
    rw [neg_eq_neg_one_mul t, mul_pow, mul_left_comm (t ^ i), ← pow_add,
      Nat.add_sub_of_le hik]
  dsimp only [g, f]
  rw [one_pow, mul_one, div_mul_div_comm, mul_assoc ((descPochhammer ℝ i).eval x), hpow]
  rw [div_eq_div_iff hkf (mul_ne_zero hif hnkf)]
  calc
    (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (descPochhammer ℝ i).eval x * t ^ k *
        ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) =
        ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) *
          ((descPochhammer ℝ i).eval x * ((-1 : ℝ) ^ (k - i) * t ^ k)) := by ring
    _ = (descPochhammer ℝ i).eval x * ((-1 : ℝ) ^ (k - i) * t ^ k) * (k.factorial : ℝ) := by
      rw [hfac]
      ring

private lemma ring_choose_real_eq_descPochhammer_div (x : ℝ) (i : ℕ) :
    Ring.choose x i = (descPochhammer ℝ i).eval x / (i.factorial : ℝ) := by
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hdesc : (descPochhammer ℤ i).smeval x = (descPochhammer ℝ i).eval x := by
    rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose x i
  rw [hdesc, nsmul_eq_mul] at hch
  rw [eq_div_iff hif, mul_comm, hch]

private lemma hasSum_descPochhammer_div_factorial_of_abs_lt_one (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun i : ℕ ↦ (descPochhammer ℝ i).eval x * t ^ i / (i.factorial : ℝ))
      ((1 + t) ^ x) := by
  have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq] using ht
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := x)).hasSum hmem
  rw [zero_add] at hbin
  refine hbin.congr_fun fun i ↦ ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ring_choose_real_eq_descPochhammer_div, div_mul_eq_mul_div]

/-- Real exponential generating function for `monicCharlier (1 : ℝ)` on $|t| < 1$:
$$\sum_{k=0}^{\infty} c_k^{(1)}(x)\, \frac{t^k}{k!} = e^{-t} (1 + t)^x.$$ -/
theorem hasSum_monicCharlier_one_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (monicCharlier (1 : ℝ) k).eval x * t ^ k / (k.factorial : ℝ))
      (Real.exp (-t) * (1 + t) ^ x) :=
  hasSum_monicCharlier_of_hasSum_descPochhammer
    (hasSum_descPochhammer_div_factorial_of_abs_lt_one x ht)

/-- Real exponential generating function for `altCharlier (1 : ℝ)` on $|t| < 1$:
$$\sum_{k=0}^{\infty} \tilde{c}_k^{(1)}(x)\, \frac{t^k}{k!} = e^{t} (1 - t)^x.$$ -/
theorem hasSum_altCharlier_one_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (altCharlier (1 : ℝ) k).eval x * t ^ k / (k.factorial : ℝ))
      (Real.exp t * (1 - t) ^ x) := by
  have ht' : |-t| < 1 := by rwa [abs_neg]
  have h := hasSum_monicCharlier_one_div_factorial x ht'
  rw [neg_neg, ← sub_eq_add_neg] at h
  refine h.congr_fun fun k ↦ ?_
  rw [eval_altCharlier, neg_eq_neg_one_mul t, mul_pow]
  ring

/-- Global real exponential generating function for `monicCharlier (1 : ℝ)` at natural-number
arguments $m \in \mathbb{N}$ for all $t \in \mathbb{R}$:
$$\sum_{k=0}^{\infty} c_k^{(1)}(m)\, \frac{t^k}{k!} = e^{-t} (1 + t)^m.$$ -/
theorem hasSum_monicCharlier_one_nat_div_factorial (m : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (monicCharlier (1 : ℝ) k).eval (m : ℝ) * t ^ k / (k.factorial : ℝ))
      (Real.exp (-t) * (1 + t) ^ m) := by
  refine hasSum_monicCharlier_of_hasSum_descPochhammer ?_
  have hfin :
      HasSum (fun i : ℕ ↦ (m.choose i : ℝ) * t ^ i)
        (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * t ^ i) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    have hgt : m < i := by
      rw [Finset.mem_range] at hi
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hbinom : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * t ^ i = (1 + t) ^ m := by
    rw [add_comm 1 t, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hbinom] at hfin
  refine hfin.congr_fun fun i ↦ ?_
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hdesc : (descPochhammer ℝ i).eval (m : ℝ) = (i.factorial : ℝ) * (m.choose i : ℝ) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  rw [hdesc]
  field_simp [hif]

/-- Concrete sign-discrepancy witness at $x = 1, t = 1 / 2$: the monic generating series evaluates
to $\frac{3}{2} e^{-1/2}$ rather than the alternating formula $e^{1/2} (1 - 1/2)^1$. -/
theorem tsum_monicCharlier_one_eval_one_half_ne :
    (∑' k : ℕ, (monicCharlier (1 : ℝ) k).eval 1 * (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) ≠
      Real.exp (1 / 2) * (1 - 1 / 2) ^ (1 : ℝ) := by
  have hsum := (hasSum_monicCharlier_one_div_factorial 1 (t := (1 / 2 : ℝ)) (by norm_num)).tsum_eq
  rw [hsum, Real.rpow_one, Real.rpow_one]
  intro heq
  have hexp_prod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_sq : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hlin : Real.exp (-1) = 1 / 3 := by
    have hm := congrArg (fun z : ℝ ↦ Real.exp (-1 / 2) * z) heq
    have h1 : Real.exp (-1 / 2) * (Real.exp (-(1 / 2)) * (1 + 1 / 2)) =
        (3 / 2) * (Real.exp (-1 / 2) * Real.exp (-1 / 2)) := by
      rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
      ring
    have h2 : Real.exp (-1 / 2) * (Real.exp (1 / 2) * (1 - 1 / 2)) =
        (1 / 2) * (Real.exp (-1 / 2) * Real.exp (1 / 2)) := by ring
    rw [h1, h2, hexp_sq, hexp_prod] at hm
    linarith
  have hbase : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    have h := Real.add_one_le_exp (-1 / 6 : ℝ)
    linarith
  have hpow6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc
      (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) hbase 6
      _ = Real.exp ((6 : ℕ) * (-1 / 6 : ℝ)) := (Real.exp_natCast_mul 6 (-1 / 6 : ℝ)).symm
      _ = Real.exp (-1) := by norm_num
  rw [hlin] at hpow6
  norm_num at hpow6

end RealEGF

/-! ### Bridge to Field-Normalized `Polynomial.charlierPoly` -/

section FieldBridge

private lemma ascPochhammer_comp_neg_X_eq {R : Type*} [CommRing R] (i : ℕ) :
    (ascPochhammer R i).comp (-X) = (-1 : R) ^ i • descPochhammer R i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, add_comp, X_comp, natCast_comp,
      descPochhammer_succ_right, pow_succ, mul_smul, smul_mul_assoc]
    have hlin : (-X + (i : R[X])) = -(X - (i : R[X])) := by ring
    rw [hlin, mul_neg, neg_one_smul]

/-- Over a field `K` with `a ≠ 0`, the alternating Charlier polynomial `altCharlier a k` equals
`a ^ k • charlierPoly K a k`. -/
theorem altCharlier_eq_pow_smul_charlierPoly {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (k : ℕ) : altCharlier a k = a ^ k • charlierPoly K a k := by
  rw [altCharlier_eq_sum, charlierPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ascPochhammer_comp_neg_X_eq, ← smul_eq_C_mul, smul_smul, smul_smul]
  congr 1
  have hpow : a ^ k * a⁻¹ ^ i = a ^ (k - i) := by
    have hk : k = (k - i) + i := (Nat.sub_add_cancel hik).symm
    nth_rw 1 [hk]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]
  calc
    (-1 : K) ^ i * (k.choose i : K) * a ^ (k - i) =
        (-1 : K) ^ i * (k.choose i : K) * (a ^ k * a⁻¹ ^ i) := by rw [hpow]
    _ = a ^ k * ((k.choose i : K) * a⁻¹ ^ i) * (-1 : K) ^ i := by ring

/-- At unit parameter `a = 1` over a field `K`, `altCharlier (1 : K) k` coincides with
`charlierPoly K 1 k`. -/
theorem altCharlier_one_eq_charlierPoly (K : Type*) [Field K] (k : ℕ) :
    altCharlier (1 : K) k = charlierPoly K 1 k := by
  rw [altCharlier_eq_pow_smul_charlierPoly one_ne_zero k, one_pow, one_smul]

/-- Over a field `K` with `a ≠ 0`, the monic Charlier polynomial `monicCharlier a k` equals
`(-a) ^ k • charlierPoly K a k`. -/
theorem monicCharlier_eq_neg_pow_smul_charlierPoly {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (k : ℕ) : monicCharlier a k = (-a) ^ k • charlierPoly K a k := by
  rw [monicCharlier_eq_neg_one_pow_smul_altCharlier, altCharlier_eq_pow_smul_charlierPoly ha,
    smul_smul, ← mul_pow, neg_one_mul]

/-- At unit parameter `a = 1` over a field `K`, `monicCharlier (1 : K) k` equals
`(-1 : K) ^ k • charlierPoly K 1 k`. -/
theorem monicCharlier_one_eq_neg_one_pow_smul_charlierPoly (K : Type*) [Field K] (k : ℕ) :
    monicCharlier (1 : K) k = (-1 : K) ^ k • charlierPoly K 1 k := by
  rw [monicCharlier_eq_neg_pow_smul_charlierPoly one_ne_zero k]

end FieldBridge

end PaperLib.Polynomial
