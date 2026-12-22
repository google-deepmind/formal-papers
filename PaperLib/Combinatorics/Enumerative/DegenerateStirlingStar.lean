/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# New-Type Degenerate Stirling Numbers of the Second Kind

Algebraic and formal exponential generating-series infrastructure for H. K. Kim's new-type
degenerate Stirling numbers of the second kind $S_2^*(n, k \mid \lambda)$ over arbitrary
commutative $\mathbb{Q}$-algebras $R$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
$$S_2^*(n, k \mid \lambda) =
  \frac{1}{k!} \sum_{j=0}^{k} S_{1, \lambda}(k, j)\, j!\, S_2(n, j),$$
defined by the exponential generating series identity
$$\sum_{n=0}^{\infty} S_2^*(n, k \mid \lambda) \frac{X^n}{n!} =
  \frac{1}{k!} (e^X - 1)_{k, \lambda} =
  \frac{1}{k!} \sum_{j=0}^{k} S_{1, \lambda}(k, j) (e^X - 1)^j.$$

Unlike the classical Stirling numbers of the second kind, when $\lambda \neq 0$ the product
$(e^X - 1)_{k, \lambda} = \prod_{i=0}^{k-1} (e^X - 1 - i\lambda)$ has order $1$ rather than $k$
for $k \ge 1$ (since $e^0 - 1 - i\lambda = -i\lambda \neq 0$ for $i \ge 1$). Consequently,
$S_2^*(0, k + 1 \mid \lambda) = 0$ and $S_2^*(n, k \mid 0) = S_2(n, k)$ hold identically, whereas
for $1 \le n \le k$ with $k \ge 2$ and $\lambda \neq 0$, $S_2^*(n, k \mid \lambda)$ is a nontrivial
polynomial in $\lambda$ (for example, $S_2^*(1, 2 \mid \lambda) = -\lambda / 2$ and
$S_2^*(2, 2 \mid \lambda) = 1 - \lambda / 2$).

## Main definitions

- `PaperLib.Combinatorics.degStirlingSecondStar`: explicit formula for $S_2^*(n, k \mid \lambda)$
  over any commutative $\mathbb{Q}$-algebra $R$.
- `PaperLib.PowerSeries.degStirlingSecondStarSeries`: formal exponential generating series
  $\sum_{n=0}^{\infty} \frac{S_2^*(n, k \mid \lambda)}{n!} X^n$ in $R\llbracket X \rrbracket$.

## Main results

- `PaperLib.Combinatorics.degStirlingSecondStar_def`,
  `PaperLib.Combinatorics.degStirlingSecondStar_zero_right`,
  `PaperLib.Combinatorics.degStirlingSecondStar_zero_succ`,
  `PaperLib.Combinatorics.degStirlingSecondStar_zero_zero`,
  `PaperLib.Combinatorics.degStirlingSecondStar_one_right`,
  `PaperLib.Combinatorics.degStirlingSecondStar_one_one`: unfolding, boundary, and column-$0$/$1$
  identities.
- `PaperLib.Combinatorics.degStirlingSecondStar_zero_left`,
  `PaperLib.Combinatorics.degStirlingSecondStar_zero_left_of_lt`,
  `PaperLib.Combinatorics.degStirlingSecondStar_zero_left_self`: classical specialization
  $\lambda = 0$ to `Nat.stirlingSecond`.
- `PaperLib.Combinatorics.degStirlingSecondStar_one_succ`,
  `PaperLib.Combinatorics.degStirlingSecondStar_one_two`,
  `PaperLib.Combinatorics.degStirlingSecondStar_two_two`,
  `PaperLib.Combinatorics.degStirlingSecondStar_three_two`,
  `PaperLib.Combinatorics.not_forall_degStirlingSecondStar_eq_zero_of_lt`,
  `PaperLib.Combinatorics.not_forall_degStirlingSecondStar_self`: closed-form row-$1$ and degree-$2$
  evaluations and sharpness refutations of upper-triangular vanishing and unit-diagonal identities
  for $\lambda \neq 0$.
- `PaperLib.RingHom.map_degStirlingSecondStar`,
  `PaperLib.Combinatorics.pow_mul_degStirlingSecondStar_of_mul_eq_one`: ring homomorphism
  naturality and scaling homogeneity identity.
- `PaperLib.PowerSeries.degStirlingSecondStarSeries_def`,
  `PaperLib.PowerSeries.coeff_degStirlingSecondStarSeries`,
  `PaperLib.PowerSeries.constantCoeff_degStirlingSecondStarSeries`,
  `PaperLib.PowerSeries.map_degStirlingSecondStarSeries`,
  `PaperLib.PowerSeries.factorial_smul_degStirlingSecondStarSeries`,
  `PaperLib.PowerSeries.degStirlingSecondStarSeries_eq`,
  `PaperLib.PowerSeries.factorial_smul_degStirlingSecondStarSeries_eq_prod`,
  `PaperLib.PowerSeries.degStirlingSecondStarSeries_zero_right`,
  `PaperLib.PowerSeries.degStirlingSecondStarSeries_one_right`,
  `PaperLib.PowerSeries.degStirlingSecondStarSeries_zero_left`: formal exponential generating series
  identities in $R\llbracket X \rrbracket$.

## References

- T. K. Kim and D. S. Kim, *Some Identities Involving Degenerate Stirling Numbers Associated with
  Several Degenerate Polynomials and Numbers*, Russian J. Math. Phys. **30** (2023), no. 1, 62–75,
  doi:10.1134/s1061920823010041.
- T. Kim, D. S. Kim, H. Y. Kim, and J. Kwon, *Degenerate Stirling Polynomials of the Second Kind
  and Some Applications*, Symmetry **11** (2019), no. 8, 1046, doi:10.3390/sym11081046.
- L. Comtet, *Advanced Combinatorics*, Springer, 1974, doi:10.1007/978-94-010-2196-8.
- J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers*, World Scientific,
  2015, doi:10.1142/9821.
* Lahcen Oussi, *New type degenerate Simsek numbers and related aspects*, arXiv:2508.11720
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped PowerSeries
open PowerSeries (C coeff coeff_mk coeff_smul coeff_stirlingSecondPow
  coeff_zero_eq_constantCoeff_apply constantCoeff exp
  exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow map mk smul_eq_C_mul stirlingSecondPow)
open RingHom (map_degenerateStirlingFirst map_rat_algebraMap)

namespace PaperLib

/-! ### New-type degenerate Stirling numbers of the second kind -/

namespace Combinatorics

section DegStirlingSecondStar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma factorial_mul_rat_inv (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

private lemma inv_rat_factorial_mul (k : ℕ) :
    algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.factorial : R) = 1 := by
  rw [mul_comm, factorial_mul_rat_inv]

/-- H. K. Kim's new-type degenerate Stirling number of the second kind
$S_2^*(n, k \mid \lambda) =
  \frac{1}{k!} \sum_{j=0}^{k} S_{1, \lambda}(k, j)\, j!\, S_2(n, j)$
over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def degStirlingSecondStar (lam : R) (n k : ℕ) : R :=
  algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      degenerateStirlingFirst lam k j * (j.factorial : R) * (n.stirlingSecond j : R)

/-- Unfolding identity for `PaperLib.Combinatorics.degStirlingSecondStar`. -/
theorem degStirlingSecondStar_def (lam : R) (n k : ℕ) :
    degStirlingSecondStar lam n k =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          degenerateStirlingFirst lam k j * (j.factorial : R) * (n.stirlingSecond j : R) :=
  rfl

/-- Column-$0$ identity $S_2^*(n, 0 \mid \lambda) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem degStirlingSecondStar_zero_right (n : ℕ) (lam : R) :
    degStirlingSecondStar lam n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [degStirlingSecondStar_def]
  | succ n => simp [degStirlingSecondStar_def]

/-- Row-$0$ vanishing $S_2^*(0, k + 1 \mid \lambda) = 0$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem degStirlingSecondStar_zero_succ (k : ℕ) (lam : R) :
    degStirlingSecondStar lam 0 (k + 1) = 0 := by
  rw [degStirlingSecondStar_def, Finset.sum_eq_zero]
  · simp
  · intro j _
    cases j with
    | zero => simp
    | succ j => simp

/-- Base value $S_2^*(0, 0 \mid \lambda) = 1$. -/
theorem degStirlingSecondStar_zero_zero (lam : R) :
    degStirlingSecondStar lam 0 0 = 1 := by
  simp

/-- Column-$1$ identity $S_2^*(n, 1 \mid \lambda) = 1 - \delta_{n, 0}$. -/
theorem degStirlingSecondStar_one_right (n : ℕ) (lam : R) :
    degStirlingSecondStar lam n 1 = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [degStirlingSecondStar_def, Finset.sum_range_succ, Nat.stirlingSecond_one_right]

/-- Diagonal evaluation $S_2^*(1, 1 \mid \lambda) = 1$. -/
theorem degStirlingSecondStar_one_one (lam : R) :
    degStirlingSecondStar lam 1 1 = 1 := by
  simp [degStirlingSecondStar_one_right]

/-- Classical limit $\lambda = 0$: $S_2^*(n, k \mid 0) = S_2(n, k)$ in $R$. -/
@[simp, grind =]
theorem degStirlingSecondStar_zero_left (n k : ℕ) :
    degStirlingSecondStar (0 : R) n k = (n.stirlingSecond k : R) := by
  rw [degStirlingSecondStar_def]
  have hsum :
      ∑ j ∈ Finset.range (k + 1),
          degenerateStirlingFirst (0 : R) k j * (j.factorial : R) * (n.stirlingSecond j : R) =
        (k.factorial : R) * (n.stirlingSecond k : R) := by
    simp only [degenerateStirlingFirst_zero_left, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  rw [hsum, ← mul_assoc, inv_rat_factorial_mul, one_mul]

/-- At $\lambda = 0$, $S_2^*(n, k \mid 0) = 0$ above the diagonal ($n < k$). -/
theorem degStirlingSecondStar_zero_left_of_lt {n k : ℕ} (h : n < k) :
    degStirlingSecondStar (0 : R) n k = 0 := by
  simp [Nat.stirlingSecond_eq_zero_of_lt h]

/-- At $\lambda = 0$, $S_2^*(k, k \mid 0) = 1$ on the diagonal. -/
theorem degStirlingSecondStar_zero_left_self (k : ℕ) :
    degStirlingSecondStar (0 : R) k k = 1 := by
  simp [Nat.stirlingSecond_self]

/-- Closed-form row-$1$ evaluation
$S_2^*(1, m + 1 \mid \lambda) = \frac{1}{m + 1} (-\lambda)^m$ for all $m \in \mathbb{N}$. -/
theorem degStirlingSecondStar_one_succ (lam : R) (m : ℕ) :
    degStirlingSecondStar lam 1 (m + 1) = algebraMap ℚ R (m + 1 : ℚ)⁻¹ * (-lam) ^ m := by
  rw [degStirlingSecondStar_def, Finset.sum_range_succ' _ (m + 1)]
  simp only [degenerateStirlingFirst_succ_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' _ m]
  have htail :
      ∑ j ∈ Finset.range m,
          degenerateStirlingFirst lam (m + 1) (j + 2) * ((j + 2).factorial : R) *
            ((1 : ℕ).stirlingSecond (j + 2) : R) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < j + 2)]
  rw [htail, zero_add, degenerateStirlingFirst_def, show m + 1 - 1 = m by omega,
    Nat.signedStirlingFirst_one_right, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.factorial_one, Nat.stirlingSecond_self, Nat.cast_one, mul_one, mul_one,
    Nat.factorial_succ m]
  push_cast
  rw [mul_inv, map_mul, neg_eq_neg_one_mul lam, mul_pow]
  linear_combination
    ((-1 : R) ^ m * lam ^ m * algebraMap ℚ R ((m : ℚ) + 1)⁻¹) * factorial_mul_rat_inv (R := R) m

private lemma signedStirlingFirst_two_one : Nat.signedStirlingFirst 2 1 = -1 := by
  simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]

private lemma degStirlingSecondStar_two_eq (lam : R) (n : ℕ) :
    degStirlingSecondStar lam n 2 =
      (n.stirlingSecond 2 : R) - algebraMap ℚ R (1 / 2) * lam * (n.stirlingSecond 1 : R) := by
  rw [degStirlingSecondStar_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [degenerateStirlingFirst_succ_zero, zero_mul, degenerateStirlingFirst_self, one_mul]
  rw [degenerateStirlingFirst_def, signedStirlingFirst_two_one]
  simp only [Nat.reduceSub, pow_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    Nat.factorial_one, Nat.cast_one, mul_one, Nat.factorial_two, Nat.cast_ofNat]
  have h2 : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
  have hhalf : algebraMap ℚ R (2 : ℚ)⁻¹ = algebraMap ℚ R (1 / 2) := by norm_num
  have hinv : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [h2, ← map_mul]
    norm_num
  rw [zero_add, mul_add, hhalf]
  linear_combination (n.stirlingSecond 2 : R) * hinv

/-- Closed-form superdiagonal evaluation $S_2^*(1, 2 \mid \lambda) = -\frac{1}{2} \lambda$. -/
theorem degStirlingSecondStar_one_two (lam : R) :
    degStirlingSecondStar lam 1 2 = -algebraMap ℚ R (1 / 2) * lam := by
  rw [degStirlingSecondStar_one_succ lam 1]
  have hhalf : algebraMap ℚ R (((1 : ℕ) : ℚ) + 1)⁻¹ = algebraMap ℚ R (1 / 2) := by norm_num
  rw [hhalf]
  ring

/-- Closed-form diagonal evaluation $S_2^*(2, 2 \mid \lambda) = 1 - \frac{1}{2} \lambda$. -/
theorem degStirlingSecondStar_two_two (lam : R) :
    degStirlingSecondStar lam 2 2 = 1 - algebraMap ℚ R (1 / 2) * lam := by
  rw [degStirlingSecondStar_two_eq, Nat.stirlingSecond_self, Nat.stirlingSecond_one_right]
  simp

/-- Closed-form subdiagonal evaluation $S_2^*(3, 2 \mid \lambda) = 3 - \frac{1}{2} \lambda$. -/
theorem degStirlingSecondStar_three_two (lam : R) :
    degStirlingSecondStar lam 3 2 = 3 - algebraMap ℚ R (1 / 2) * lam := by
  have hs32 : (3 : ℕ).stirlingSecond 2 = 3 := by decide
  rw [degStirlingSecondStar_two_eq, hs32, Nat.stirlingSecond_one_right]
  simp

end DegStirlingSecondStar

end Combinatorics

section RingHomDegStirlingSecondStar

open Combinatorics

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PaperLib.Combinatorics.degStirlingSecondStar`. -/
theorem RingHom.map_degStirlingSecondStar {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) (n k : ℕ) :
    f (degStirlingSecondStar lam n k) = degStirlingSecondStar (f lam) n k := by
  simp only [degStirlingSecondStar_def, map_mul, map_rat_algebraMap, map_sum,
    map_degenerateStirlingFirst, map_natCast]

end RingHomDegStirlingSecondStar

namespace Combinatorics

section DegStirlingSecondStarScaling

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma pow_mul_degenerateStirlingFirst (c lam : R) {k j : ℕ} (hjk : j ≤ k) :
    c ^ k * degenerateStirlingFirst lam k j = degenerateStirlingFirst (c * lam) k j * c ^ j := by
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def,
    show c ^ k = c ^ j * c ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk], mul_pow]
  ring

/-- Scaling homogeneity identity for `PaperLib.Combinatorics.degStirlingSecondStar` under
reciprocal parameters $c d = 1$. -/
theorem pow_mul_degStirlingSecondStar_of_mul_eq_one {c d : R} (hcd : c * d = 1)
    (lam : R) (n k : ℕ) :
    c ^ k * degStirlingSecondStar (lam * d) n k =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          degenerateStirlingFirst lam k j * c ^ j *
            (j.factorial : R) * (n.stirlingSecond j : R) := by
  rw [degStirlingSecondStar_def, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlam : c * (lam * d) = lam := by
    calc
      c * (lam * d) = lam * (c * d) := by ring
      _ = lam * 1 := by rw [hcd]
      _ = lam := mul_one lam
  calc
    c ^ k * (degenerateStirlingFirst (lam * d) k j * (j.factorial : R) *
        (n.stirlingSecond j : R))
        = (c ^ k * degenerateStirlingFirst (lam * d) k j) * (j.factorial : R) *
            (n.stirlingSecond j : R) := by ring
    _ = degenerateStirlingFirst lam k j * c ^ j * (j.factorial : R) *
          (n.stirlingSecond j : R) := by
        rw [pow_mul_degenerateStirlingFirst c (lam * d) hjk, hlam]

end DegStirlingSecondStarScaling

end Combinatorics

/-! ### Formal exponential generating series in `R⟦X⟧` -/

namespace PowerSeries

section DegStirlingSecondStarSeries

open Combinatorics

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_2^*(n, k \mid \lambda)}{n!} X^n \in R\llbracket X \rrbracket$
of the new-type degenerate Stirling numbers of the second kind over a commutative
$\mathbb{Q}$-algebra $R$. -/
@[expose]
def degStirlingSecondStarSeries (lam : R) (k : ℕ) : R⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degStirlingSecondStar lam n k

variable {R}

/-- Unfolding identity for `PaperLib.PowerSeries.degStirlingSecondStarSeries`. -/
theorem degStirlingSecondStarSeries_def (lam : R) (k : ℕ) :
    degStirlingSecondStarSeries R lam k =
      mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degStirlingSecondStar lam n k :=
  rfl

/-- Coefficient of $X^n$ in `PaperLib.PowerSeries.degStirlingSecondStarSeries R lam k`. -/
@[simp, grind =]
theorem coeff_degStirlingSecondStarSeries (lam : R) (k n : ℕ) :
    coeff n (degStirlingSecondStarSeries R lam k) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degStirlingSecondStar lam n k :=
  coeff_mk _ _

/-- Constant term of `PaperLib.PowerSeries.degStirlingSecondStarSeries R lam k`. -/
@[simp]
theorem constantCoeff_degStirlingSecondStarSeries (lam : R) (k : ℕ) :
    constantCoeff (degStirlingSecondStarSeries R lam k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degStirlingSecondStarSeries]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`degStirlingSecondStarSeries`. -/
@[simp]
theorem map_degStirlingSecondStarSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    map f (degStirlingSecondStarSeries R lam k) = degStirlingSecondStarSeries S (f lam) k := by
  ext n
  simp [map_rat_algebraMap, RingHom.map_degStirlingSecondStar]

/-- Factorial-cleared generating identity
$k! \sum_{n=0}^{\infty} \frac{S_2^*(n, k \mid \lambda)}{n!} X^n =
  \sum_{j=0}^{k} S_{1, \lambda}(k, j) (e^X - 1)^j$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem factorial_smul_degStirlingSecondStarSeries (lam : R) (k : ℕ) :
    (k.factorial : R) • degStirlingSecondStarSeries R lam k =
      ∑ j ∈ Finset.range (k + 1), degenerateStirlingFirst lam k j • (exp R - 1) ^ j := by
  simp_rw [exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  ext n
  simp only [coeff_smul, coeff_degStirlingSecondStarSeries, smul_eq_mul, map_sum,
    coeff_stirlingSecondPow]
  rw [degStirlingSecondStar_def]
  have hlhs :
      (k.factorial : R) * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
            degenerateStirlingFirst lam k j * (j.factorial : R) * (n.stirlingSecond j : R))) =
        ∑ j ∈ Finset.range (k + 1),
          algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
            (degenerateStirlingFirst lam k j * (j.factorial : R) * (n.stirlingSecond j : R)) := by
    rw [← Finset.mul_sum]
    linear_combination
      (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        degenerateStirlingFirst lam k j * (j.factorial : R) * (n.stirlingSecond j : R)) *
          factorial_mul_rat_inv (R := R) k
  rw [hlhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_inv_mul, map_mul, map_natCast]
  ring

/-- Divided generating identity
$\sum_{n=0}^{\infty} \frac{S_2^*(n, k \mid \lambda)}{n!} X^n =
  \frac{1}{k!} \sum_{j=0}^{k} S_{1, \lambda}(k, j) (e^X - 1)^j$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degStirlingSecondStarSeries_eq (lam : R) (k : ℕ) :
    degStirlingSecondStarSeries R lam k =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        ∑ j ∈ Finset.range (k + 1), degenerateStirlingFirst lam k j • (exp R - 1) ^ j := by
  rw [← factorial_smul_degStirlingSecondStarSeries, smul_smul, inv_rat_factorial_mul, one_smul]

/-- Pochhammer-product generating identity
$k! \sum_{n=0}^{\infty} \frac{S_2^*(n, k \mid \lambda)}{n!} X^n =
  \prod_{i=0}^{k-1} (e^X - 1 - i\lambda)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem factorial_smul_degStirlingSecondStarSeries_eq_prod (lam : R) (k : ℕ) :
    (k.factorial : R) • degStirlingSecondStarSeries R lam k =
      ∏ i ∈ Finset.range k, (exp R - 1 - C ((i : R) * lam)) := by
  rw [factorial_smul_degStirlingSecondStarSeries]
  have hpoly := congrArg (Polynomial.eval₂RingHom (C (R := R)) (exp R - 1))
    (degenerateDescPochhammer_eq_sum_degenerateStirlingFirst lam k)
  rw [degenerateDescPochhammer_def, map_prod, map_sum, Polynomial.coe_eval₂RingHom] at hpoly
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans
    (hpoly.symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_))
  · simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      smul_eq_C_mul]
  · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]

/-- Base generating series at $k = 0$: `degStirlingSecondStarSeries R lam 0 = 1`. -/
@[simp]
theorem degStirlingSecondStarSeries_zero_right (lam : R) :
    degStirlingSecondStarSeries R lam 0 = 1 := by
  ext n
  cases n <;> simp

/-- Generating series at $k = 1$: `degStirlingSecondStarSeries R lam 1 = exp R - 1`. -/
@[simp]
theorem degStirlingSecondStarSeries_one_right (lam : R) :
    degStirlingSecondStarSeries R lam 1 = exp R - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [degStirlingSecondStar_one_right, div_eq_inv_mul]

/-- Specialization at $\lambda = 0$:
`degStirlingSecondStarSeries R 0 k = stirlingSecondPow R k`. -/
@[simp]
theorem degStirlingSecondStarSeries_zero_left (k : ℕ) :
    degStirlingSecondStarSeries R 0 k = stirlingSecondPow R k := by
  ext n
  simp [coeff_stirlingSecondPow, div_eq_inv_mul]

end DegStirlingSecondStarSeries

end PowerSeries

/-! ### Non-vacuity and sharpness refutations on `ℚ` -/

namespace Combinatorics

/-- Counterexample showing $S_2^*(n, k \mid \lambda)$ does not vanish identically for $n < k$ when
$\lambda \neq 0$ ($S_2^*(1, 2 \mid 2) = -1 \neq 0$). -/
theorem not_forall_degStirlingSecondStar_eq_zero_of_lt :
    ¬ ∀ (lam : ℚ) {n k : ℕ}, n < k → degStirlingSecondStar lam n k = 0 := by
  intro h
  have h12 : degStirlingSecondStar (2 : ℚ) 1 2 = 0 := h (2 : ℚ) (by omega : 1 < 2)
  rw [degStirlingSecondStar_one_two] at h12
  norm_num at h12

/-- Counterexample showing $S_2^*(k, k \mid \lambda)$ does not equal $1$ identically when
$\lambda \neq 0$ ($S_2^*(2, 2 \mid 2) = 0 \neq 1$). -/
theorem not_forall_degStirlingSecondStar_self :
    ¬ ∀ (lam : ℚ) (k : ℕ), degStirlingSecondStar lam k k = 1 := by
  intro h
  have h22 : degStirlingSecondStar (2 : ℚ) 2 2 = 1 := h (2 : ℚ) 2
  rw [degStirlingSecondStar_two_two] at h22
  norm_num at h22

/- Non-vacuity and separation check on `ℚ`: exhibits nontriviality of `ℚ`, exact values of
$S_2^*(n, k \mid 2)$ at $(2, 2)$, $(2, 1)$, $(3, 2)$, and $(1, 2)$, and separation from the
classical value $S_2^*(3, 2 \mid 0) = S_2(3, 2) = 3$. -/
example :
    Nontrivial ℚ ∧
      degStirlingSecondStar (2 : ℚ) 2 2 = 0 ∧
      degStirlingSecondStar (2 : ℚ) 2 1 = 1 ∧
      degStirlingSecondStar (2 : ℚ) 3 2 = 2 ∧
      degStirlingSecondStar (0 : ℚ) 3 2 = 3 ∧
      degStirlingSecondStar (2 : ℚ) 1 2 = -1 := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degStirlingSecondStar_two_two]; norm_num
  · rw [degStirlingSecondStar_one_right]; simp
  · rw [degStirlingSecondStar_three_two]; norm_num
  · rw [degStirlingSecondStar_three_two]; norm_num
  · rw [degStirlingSecondStar_one_two]; norm_num

end Combinatorics

end PaperLib

end
