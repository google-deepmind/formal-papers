module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degenerate Stirling Numbers of the Second Kind, Degenerate Bell, and Partial Bell Polynomials

Algebraic, polynomial, formal power-series, and real-analytic theory of Carlitz-style degenerate
Stirling numbers of the second kind $S_{2, \lambda}(n, k)$, degenerate Bell polynomials
$\phi_{n, \lambda}(x)$, and partial exponential Bell polynomials $B_{n, k}(x_1, x_2, \dots)$ over
commutative rings and commutative $\mathbb{Q}$-algebras.

## Main declarations

- `degenerateStirlingSecond`, `degenerateStirlingSecond_def`, `degenerateStirlingSecond_self`,
  `degenerateStirlingSecond_zero_zero`, `degenerateStirlingSecond_zero_succ`,
  `degenerateStirlingSecond_succ_zero`, `degenerateStirlingSecond_zero_left`,
  `degenerateStirlingSecond_one_left`, `degenerateStirlingSecond_eq_zero_of_lt`,
  `RingHom.map_degenerateStirlingSecond`, `degenerateStirlingSecond_succ_succ`: degenerate Stirling
  numbers of the second kind $S_{2, \lambda}(n, k) = \sum_{m=0}^{n} S_{1, \lambda}(n, m)
  \genfrac{\{}{\}}{0pt}{}{m}{k}$, specializations, naturality, and triangular recurrence.
- `degenerateDescPochhammer_eq_sum_degenerateStirlingSecond`,
  `degenerateDescFactorial_eq_sum_degenerateStirlingSecond`,
  `sum_degenerateStirlingSecond_mul_signedStirlingFirst`,
  `factorial_mul_degenerateStirlingSecond_eq_sum`,
  `degenerateStirlingSecond_eq_inv_factorial_mul_sum`: falling Pochhammer basis expansions,
  mixed orthogonality with `Nat.signedStirlingFirst`, and alternating-difference formulas.
- `PowerSeries.degStirlingSecondPow`, `PowerSeries.degExp_one_sub_one_pow`,
  `PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul`: formal exponential generating series
  $\sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!} = \frac{1}{k!} (e_\lambda(X) - 1)^k$.
- `degenerateBellPoly`, `Polynomial.degenerateBell`, `Polynomial.eval_degenerateBell`,
  `Polynomial.coeff_degenerateBell`, `PowerSeries.exp_C_mul_degExp_sub_one`,
  `Real.hasSum_degenerateBellPoly`, `Real.tsum_degenerateBellPoly`: degenerate Bell polynomials
  $\phi_{n, \lambda}(x)$ and their formal and real-analytic exponential generating functions.
- `partialBellPoly`, `partialBellPoly_congr_sub`, `ordBellPoly_eq_sum_piAntidiag`,
  `PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly`,
  `partialBellPoly_eq_sum_piAntidiag`, `partialBellPoly_degenerateDescFactorial_one`:
  partial exponential Bell polynomials over commutative rings, with formal EGF and explicit
  multinomial sum expansion over commutative $\mathbb{Q}$-algebras.

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974.
- J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers*, World Scientific,
  2015.
- D. S. Kim and T. Kim, *On degenerate Bell numbers and polynomials*, Rev. R. Acad. Cienc. Exactas
  Fís. Nat. Ser. A Mat. RACSAM **111** (2017), no. 2, 435–446.
- T. Kim, D. S. Kim, H. Y. Kim, and J. Kwon, *Degenerate Stirling polynomials of the second kind
  and some applications*, Symmetry **11** (2019), no. 8, 1046.
-/

public section

open Finset Polynomial
open scoped PowerSeries

/-! ### Degenerate Stirling numbers of the second kind -/

section DegenerateStirlingSecond

variable {A : Type*} [CommRing A]

/-- The degenerate Stirling number of the second kind
$S_{2, \lambda}(n, k) = \sum_{m=0}^{n} S_{1, \lambda}(n, m) \genfrac{\{}{\}}{0pt}{}{m}{k}$
in a commutative ring $A$, giving the coefficients of $(X)_{n, \lambda}$ in the falling
Pochhammer basis $\{X^{\underline{k}}\}_{k \ge 0}$. -/
@[expose] def degenerateStirlingSecond (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * (m.stirlingSecond k : A)

/-- Unfolding identity for `degenerateStirlingSecond`. -/
theorem degenerateStirlingSecond_def (lam : A) (n k : ℕ) :
    degenerateStirlingSecond lam n k =
      ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * (m.stirlingSecond k : A) :=
  rfl

/-- Degenerate Stirling numbers of the second kind vanish above the main diagonal ($n < k$). -/
theorem degenerateStirlingSecond_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degenerateStirlingSecond lam n k = 0 := by
  rw [degenerateStirlingSecond_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]

@[simp, grind =] theorem degenerateStirlingSecond_zero_succ (lam : A) (k : ℕ) :
    degenerateStirlingSecond lam 0 (k + 1) = 0 := by simp [degenerateStirlingSecond_def]

@[simp, grind =] theorem degenerateStirlingSecond_succ_zero (lam : A) (n : ℕ) :
    degenerateStirlingSecond lam (n + 1) 0 = 0 := by
  rw [degenerateStirlingSecond_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_; cases m <;> simp

@[simp, grind =] theorem degenerateStirlingSecond_self (lam : A) (n : ℕ) :
    degenerateStirlingSecond lam n n = 1 := by
  rw [degenerateStirlingSecond_def, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n,
      degenerateStirlingFirst lam n m * (m.stirlingSecond n : A) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  simp [hlow, Nat.stirlingSecond_self]

@[simp 1100, grind =] theorem degenerateStirlingSecond_zero_zero (lam : A) :
    degenerateStirlingSecond lam 0 0 = 1 := by rw [degenerateStirlingSecond_def]; simp

@[simp, grind =] theorem degenerateStirlingSecond_zero_left (n k : ℕ) :
    degenerateStirlingSecond (0 : A) n k = (n.stirlingSecond k : A) := by
  rw [degenerateStirlingSecond_def]; simp [degenerateStirlingFirst_zero_left]

@[simp, grind =] theorem degenerateStirlingSecond_one_left (n k : ℕ) :
    degenerateStirlingSecond (1 : A) n k = if n = k then 1 else 0 := by
  rw [degenerateStirlingSecond_def]
  have h := congrArg (Int.cast (R := A)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)
  simpa [degenerateStirlingFirst_one_left, Int.cast_sum] using h

/-- Ring homomorphisms preserve degenerate Stirling numbers of the second kind. -/
theorem RingHom.map_degenerateStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degenerateStirlingSecond lam n k) = degenerateStirlingSecond (f lam) n k := by
  simp [degenerateStirlingSecond_def, RingHom.map_degenerateStirlingFirst]

/-- Triangular recurrence
$S_{2, \lambda}(n + 1, k + 1) =
S_{2, \lambda}(n, k) + (k + 1 - n\lambda)\, S_{2, \lambda}(n, k + 1)$
for degenerate Stirling numbers of the second kind over any commutative ring $A$. -/
theorem degenerateStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    degenerateStirlingSecond lam (n + 1) (k + 1) =
      degenerateStirlingSecond lam n k +
        ((k + 1 : A) - (n : A) * lam) * degenerateStirlingSecond lam n (k + 1) := by
  rw [degenerateStirlingSecond_def, Finset.sum_range_succ']
  simp only [degenerateStirlingFirst_succ_zero, zero_mul, add_zero,
    degenerateStirlingFirst_succ_succ]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1), (degenerateStirlingFirst lam n j -
          (n : A) * lam * degenerateStirlingFirst lam n (j + 1)) *
          ((j + 1).stirlingSecond (k + 1) : A) =
        (∑ j ∈ Finset.range (n + 1),
            degenerateStirlingFirst lam n j * ((j + 1).stirlingSecond (k + 1) : A)) -
          (n : A) * lam * ∑ j ∈ Finset.range (n + 1),
            degenerateStirlingFirst lam n (j + 1) * ((j + 1).stirlingSecond (k + 1) : A) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfirst :
      ∑ j ∈ Finset.range (n + 1),
          degenerateStirlingFirst lam n j * ((j + 1).stirlingSecond (k + 1) : A) =
        (k + 1 : A) * degenerateStirlingSecond lam n (k + 1) +
          degenerateStirlingSecond lam n k := by
    simp only [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsecond : (n : A) * lam * ∑ j ∈ Finset.range (n + 1),
        degenerateStirlingFirst lam n (j + 1) * ((j + 1).stirlingSecond (k + 1) : A) =
      (n : A) * lam * degenerateStirlingSecond lam n (k + 1) := by
    cases n with
    | zero => simp
    | succ n =>
      congr 1
      have htop : degenerateStirlingFirst lam (n + 1) (n + 2) *
          ((n + 2).stirlingSecond (k + 1) : A) = 0 := by
        simp [degenerateStirlingFirst_eq_zero_of_lt lam (n + 1).lt_succ_self]
      have hbot : degenerateStirlingFirst lam (n + 1) 0 *
          ((0 : ℕ).stirlingSecond (k + 1) : A) = 0 := by simp
      rw [degenerateStirlingSecond_def, show n + 1 + 1 = n + 2 from rfl,
        Finset.sum_range_succ (fun j ↦ degenerateStirlingFirst lam (n + 1) (j + 1) *
          ((j + 1).stirlingSecond (k + 1) : A)) (n + 1), htop, add_zero,
        ← add_zero (∑ m ∈ Finset.range (n + 1), _), ← hbot,
        ← Finset.sum_range_succ' (fun m ↦ degenerateStirlingFirst lam (n + 1) m *
          (m.stirlingSecond (k + 1) : A)) (n + 1)]
  rw [hsplit, hfirst, hsecond]; ring

/-- Falling Pochhammer basis expansion
$(X)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k)\, X^{\underline{k}}$
in $A[X]$ over any commutative ring $A$. -/
theorem degenerateDescPochhammer_eq_sum_degenerateStirlingSecond (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degenerateStirlingSecond lam n k) * descPochhammer A k := by
  rw [degenerateDescPochhammer_eq_sum_degenerateStirlingFirst]
  calc ∑ m ∈ Finset.range (n + 1), C (degenerateStirlingFirst lam n m) * (X : A[X]) ^ m
      = ∑ m ∈ Finset.range (n + 1), C (degenerateStirlingFirst lam n m) *
          ∑ k ∈ Finset.range (n + 1), (m.stirlingSecond k : A) • descPochhammer A k := by
        refine Finset.sum_congr rfl fun m hm ↦ congrArg (C _ * ·) ?_
        rw [X_pow_eq_sum_stirlingSecond_descPochhammer A m]
        refine Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_range.mp hm; omega)) fun k _ hk ↦ ?_
        have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
    _ = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          C (degenerateStirlingFirst lam n m * (m.stirlingSecond k : A)) * descPochhammer A k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]
    _ = ∑ k ∈ Finset.range (n + 1), C (degenerateStirlingSecond lam n k) * descPochhammer A k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [degenerateStirlingSecond_def, map_sum, Finset.sum_mul]

/-- Evaluation expansion
$(x)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k)\, x^{\underline{k}}$
of the degenerate falling factorial over any commutative ring $A$. -/
theorem degenerateDescFactorial_eq_sum_degenerateStirlingSecond (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x)
    (degenerateDescPochhammer_eq_sum_degenerateStirlingSecond lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Mixed orthogonality identity
$\sum_{k=0}^{n} S_{2, \lambda}(n, k)\, s(k, m) = S_{1, \lambda}(n, m)$
over any commutative ring $A$. -/
theorem sum_degenerateStirlingSecond_mul_signedStirlingFirst (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (Nat.signedStirlingFirst k m : A) =
      degenerateStirlingFirst lam n m := by
  simp_rw [degenerateStirlingSecond_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1), degenerateStirlingFirst lam n r *
          (r.stirlingSecond k : A) * (Nat.signedStirlingFirst k m : A) =
        if r = m then degenerateStirlingFirst lam n m else 0 := fun r hr ↦ by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hmul : ∑ k ∈ Finset.range (n + 1), degenerateStirlingFirst lam n r *
          (r.stirlingSecond k : A) * (Nat.signedStirlingFirst k m : A) =
        degenerateStirlingFirst lam n r * ∑ k ∈ Finset.range (n + 1),
          (r.stirlingSecond k : A) * (Nat.signedStirlingFirst k m : A) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcut : ∑ k ∈ Finset.range (n + 1),
          (r.stirlingSecond k : A) * (Nat.signedStirlingFirst k m : A) =
        ∑ k ∈ Finset.range (r + 1),
          (r.stirlingSecond k : A) * (Nat.signedStirlingFirst k m : A) := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
      have hrk : r < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hrk]
    have horth := congrArg (Int.cast (R := A)) (Nat.sum_stirlingSecond_mul_signedStirlingFirst r m)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
      Int.cast_zero] at horth
    rw [hmul, hcut, horth]
    split_ifs with hrm
    · subst hrm; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  split_ifs with hmn
  · rfl
  · exact (degenerateStirlingFirst_eq_zero_of_lt lam (by rw [Finset.mem_range] at hmn; omega)).symm

/-- Factorial-cleared alternating-difference formula
$k!\, S_{2, \lambda}(n, k) = \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda}$
over any commutative ring $A$. -/
theorem factorial_mul_degenerateStirlingSecond_eq_sum (lam : A) (n k : ℕ) :
    (k.factorial : A) * degenerateStirlingSecond lam n k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam (j : A) n := by
  symm
  calc ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam (j : A) n
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : A) * (-1 : A) ^ (k - j) *
          ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * (j : A) ^ m := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
    _ = ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m *
          ∑ j ∈ Finset.range (k + 1), (-1 : A) ^ (k - j) * (k.choose j : A) * (j : A) ^ m := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ m ∈ Finset.range (n + 1),
          degenerateStirlingFirst lam n m * ((k.factorial : A) * (m.stirlingSecond k : A)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h := congrArg (Int.cast (R := A))
          (Nat.factorial_mul_stirlingSecond_eq_alternating_sum m k)
        simp only [Int.cast_natCast, Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
          Int.cast_neg, Int.cast_one] at h
        rw [← h]
    _ = (k.factorial : A) * degenerateStirlingSecond lam n k := by
        rw [degenerateStirlingSecond_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Alternating-difference formula
$S_{2, \lambda}(n, k) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degenerateStirlingSecond_eq_inv_factorial_mul_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n k : ℕ) :
    degenerateStirlingSecond lam n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam (j : R) n := by
  rw [← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

end DegenerateStirlingSecond

namespace PowerSeries

section DegStirlingSecondSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_{2, \lambda}(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of the degenerate Stirling numbers of the second kind over a commutative
$\mathbb{Q}$-algebra $R$. -/
@[expose] def degStirlingSecondPow (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k

variable {R}

/-- Unfolding identity for `PowerSeries.degStirlingSecondPow`. -/
theorem degStirlingSecondPow_def (lam : R) (k : ℕ) :
    degStirlingSecondPow R lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k :=
  rfl

@[simp, grind =] theorem coeff_degStirlingSecondPow (lam : R) (k n : ℕ) :
    coeff n (degStirlingSecondPow R lam k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k :=
  coeff_mk _ _

@[simp] theorem constantCoeff_degStirlingSecondPow (lam : R) (k : ℕ) :
    constantCoeff (degStirlingSecondPow R lam k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degStirlingSecondPow]; cases k <;> simp

@[simp] theorem map_degStirlingSecondPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    map f (degStirlingSecondPow R lam k) = degStirlingSecondPow S (f lam) k := by
  ext n; simp [RingHom.map_rat_algebraMap, RingHom.map_degenerateStirlingSecond]

@[simp] theorem degStirlingSecondPow_zero (lam : R) :
    degStirlingSecondPow R lam 0 = 1 := by ext n; cases n <;> simp

@[simp] theorem degStirlingSecondPow_zero_left (k : ℕ) :
    degStirlingSecondPow R 0 k = stirlingSecondPow R k := by
  ext n
  simp only [coeff_degStirlingSecondPow, degenerateStirlingSecond_zero_left,
    coeff_stirlingSecondPow]
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1; ring

private lemma degExp_one_pow (lam : R) (j : ℕ) :
    (degExp lam 1) ^ j = degExp lam (j : R) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← degExp_add, Nat.cast_succ]

/-- Exponential generating identity
$(e_\lambda(X) - 1)^k = k!\, \sum_{n=0}^{\infty} \frac{S_{2, \lambda}(n, k)}{n!} X^n$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_one_sub_one_pow (lam : R) (k : ℕ) :
    (degExp lam 1 - 1) ^ k = (k.factorial : R) • degStirlingSecondPow R lam k := by
  have hpow : (degExp lam 1 - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : R) * (-1 : R) ^ (k - j)) • degExp lam (j : R) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [degExp_one_pow, smul_eq_C_mul]
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one]; ring
  rw [hpow]; ext n
  rw [map_sum, coeff_smul, coeff_degStirlingSecondPow, smul_eq_mul,
    ← mul_assoc, mul_comm (k.factorial : R), mul_assoc,
    factorial_mul_degenerateStirlingSecond_eq_sum lam n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_smul, coeff_degExp, smul_eq_mul, Algebra.smul_def, one_div]; ring

/-- Divided exponential generating identity
$\sum_{n=0}^{\infty} \frac{S_{2, \lambda}(n, k)}{n!} X^n = \frac{1}{k!} (e_\lambda(X) - 1)^k$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degStirlingSecondPow_eq_inv_factorial_smul (lam : R) (k : ℕ) :
    degStirlingSecondPow R lam k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (degExp lam 1 - 1) ^ k := by
  rw [degExp_one_sub_one_pow, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

end DegStirlingSecondSeries

end PowerSeries

/-! ### Degenerate Bell polynomials and generating functions -/

section DegenerateBell

variable (A : Type*) [CommRing A]

/-- The degenerate Bell polynomial $\phi_{n, \lambda}(X) \in A[X]$ over a commutative ring $A$. -/
@[expose] noncomputable def _root_.Polynomial.degenerateBell (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (degenerateStirlingSecond lam n k) * X ^ k

/-- Unfolding identity for `Polynomial.degenerateBell`. -/
theorem _root_.Polynomial.degenerateBell_def (lam : A) (n : ℕ) :
    Polynomial.degenerateBell A lam n =
      ∑ k ∈ Finset.range (n + 1), C (degenerateStirlingSecond lam n k) * X ^ k :=
  rfl

variable {A}

/-- The degenerate Bell polynomial
$\phi_{n, \lambda}(x) = \sum_{k=0}^{n} S_{2, \lambda}(n, k)\, x^k$
in a commutative ring $A$. -/
@[expose] def degenerateBellPoly (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k * x ^ k

/-- Unfolding identity for `degenerateBellPoly`. -/
theorem degenerateBellPoly_def (lam x : A) (n : ℕ) :
    degenerateBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k * x ^ k :=
  rfl

@[simp, grind =] theorem _root_.Polynomial.eval_degenerateBell (lam x : A) (n : ℕ) :
    (Polynomial.degenerateBell A lam n).eval x = degenerateBellPoly lam x n := by
  simp [Polynomial.degenerateBell_def, degenerateBellPoly_def, Polynomial.eval_finsetSum]

@[simp, grind =] theorem _root_.Polynomial.coeff_degenerateBell (lam : A) (n k : ℕ) :
    (Polynomial.degenerateBell A lam n).coeff k = degenerateStirlingSecond lam n k := by
  rw [Polynomial.degenerateBell_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (degenerateStirlingSecond_eq_zero_of_lt lam (by omega)).symm

@[simp, grind =] theorem degenerateBellPoly_zero (lam x : A) :
    degenerateBellPoly lam x 0 = 1 := by simp [degenerateBellPoly_def]

@[simp, grind =] theorem degenerateBellPoly_one (lam x : A) :
    degenerateBellPoly lam x 1 = x := by simp [degenerateBellPoly_def, Finset.sum_range_succ]

@[simp, grind =] theorem degenerateBellPoly_zero_right (lam : A) (n : ℕ) :
    degenerateBellPoly lam 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => rw [degenerateBellPoly_def, Finset.sum_range_succ']; simp

@[simp, grind =] theorem degenerateBellPoly_zero_left (x : A) (n : ℕ) :
    degenerateBellPoly (0 : A) x n =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * x ^ k := by
  simp [degenerateBellPoly_def]

@[simp, grind =] theorem degenerateBellPoly_one_left (x : A) (n : ℕ) :
    degenerateBellPoly (1 : A) x n = x ^ n := by simp [degenerateBellPoly_def, ite_mul]

/-- Ring homomorphisms preserve degenerate Bell polynomials. -/
theorem RingHom.map_degenerateBellPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degenerateBellPoly lam x n) = degenerateBellPoly (f lam) (f x) n := by
  simp [degenerateBellPoly_def, RingHom.map_degenerateStirlingSecond]

end DegenerateBell

namespace PowerSeries

/-- Formal exponential generating series
$\exp\!\bigl(x (e_\lambda(X) - 1)\bigr) = \sum_{n=0}^{\infty} \phi_{n, \lambda}(x) \frac{X^n}{n!}$
for degenerate Bell polynomials over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_C_mul_degExp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (exp R).subst (C x * (degExp lam 1 - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateBellPoly lam x n := by
  let u : R⟦X⟧ := C x * (degExp lam 1 - 1)
  have hu : HasSubst u := HasSubst.of_constantCoeff_zero' (by simp [u, constantCoeff_degExp])
  ext n
  rw [coeff_subst' hu, coeff_mk]
  have hpow_coeff : ∀ k : ℕ, coeff n (u ^ k) = x ^ k * ((k.factorial : R) *
      (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k)) := by
    intro k
    rw [show u ^ k = C (x ^ k) * (C (k.factorial : R) * degStirlingSecondPow R lam k) by
      simp [u, mul_pow, ← map_pow, degExp_one_sub_one_pow, smul_eq_C_mul]]
    rw [coeff_C_mul, coeff_C_mul, coeff_degStirlingSecondPow]
  have hfin : (fun d : ℕ ↦ coeff d (exp R) • coeff n (u ^ d)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnk
    have hgt : n < k := by omega
    exact hk (by simp [hpow_coeff k, degenerateStirlingSecond_eq_zero_of_lt lam hgt])
  rw [finsum_eq_sum_of_support_subset _ hfin, degenerateBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, coeff_exp, hpow_coeff k]
  have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  calc algebraMap ℚ R (1 / (k.factorial : ℚ)) * (x ^ k * ((k.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k)))
      = (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            (degenerateStirlingSecond lam n k * x ^ k)) := by ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) * (degenerateStirlingSecond lam n k * x ^ k) := by
        rw [hfac, one_mul]

end PowerSeries

namespace Real

private lemma abs_degenerateStirlingFirst_le (lam : ℝ) (n m : ℕ) :
    |degenerateStirlingFirst lam n m| ≤ degenerateStirlingFirst (-|lam|) n m := by
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hneg : ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) := by
    rw [neg_pow |lam|, mul_comm ((-1 : ℝ) ^ (n - m)) (|lam| ^ (n - m))]
    have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
    linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq
  rw [hneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

private lemma degenerateStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  rw [degenerateStirlingSecond_def]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hpow : (-1 : ℝ) ^ (n - m) * lam ^ (n - m) = (-lam) ^ (n - m) := by
    rw [← mul_pow]; congr 1; ring
  rw [mul_assoc, mul_comm (n.stirlingFirst m : ℝ), ← mul_assoc, hpow]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hlam) _) (Nat.cast_nonneg _)

private lemma abs_degenerateStirlingSecond_le (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
  have hnonneg : |(m.stirlingSecond k : ℝ)| = (m.stirlingSecond k : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, hnonneg]
  exact mul_le_mul_of_nonneg_right (abs_degenerateStirlingFirst_le lam n m) (Nat.cast_nonneg _)

private lemma hasSum_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [hbin]; exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n; simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \phi_{n, \lambda}(x) \frac{t^n}{n!} = \exp\!\bigl(x (e_\lambda(t) - 1)\bigr)$
for all $\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degenerateBellPoly {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.degenerateExp lam 1 t - 1))) := by
  let mu : ℝ := -|lam|
  let f : ℕ × ℕ → ℝ := fun p ↦
    x ^ p.1 * (degenerateStirlingSecond lam p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦
    |x| ^ p.1 * (degenerateStirlingSecond mu p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hmu : |(mu * |t|)| < 1 := by simpa [mu, abs_mul] using ht
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (pow_nonneg (abs_nonneg x) _)
      (mul_nonneg (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) _ _)
        (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)))
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n))
      (|x| ^ k * ((Real.degenerateExp mu 1 |t| - 1) ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degenerateStirlingSecond_div_factorial mu k hmu).mul_left (|x| ^ k)
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n))
      (Real.exp (|x| * (Real.degenerateExp mu 1 |t| - 1))) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (|x| * (Real.degenerateExp mu 1 |t| - 1))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun k ↦ by rw [(hg_col k).tsum_eq, mul_pow]; ring
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    have hfac_abs : |(p.2.factorial : ℝ)| = (p.2.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_pow, hfac_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le lam p.2 p.1) (by positivity))
      (pow_nonneg (abs_nonneg x) _)
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n))
      (x ^ k * ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degenerateStirlingSecond_div_factorial lam k ht).mul_left (x ^ k)
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n))
      (Real.exp (x * (Real.degenerateExp lam 1 t - 1))) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (x * (Real.degenerateExp lam 1 t - 1))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun k ↦ by rw [(hf_col k).tsum_eq, mul_pow]; ring
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [degenerateBellPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    · intro k hk; rw [Finset.mem_range, not_lt] at hk; dsimp only [f]
      rw [degenerateStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_le hk), zero_mul, mul_zero]
  have hcomm : ∑' n : ℕ, ∑' k : ℕ, f (k, n) = ∑' k : ℕ, ∑' n : ℕ, f (k, n) :=
    hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable) (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have htarget : HasSum (fun n : ℕ ↦ ∑' k : ℕ, f (k, n))
      (Real.exp (x * (Real.degenerateExp lam 1 t - 1))) := by
    have hprod := (hf_sum.prod_symm.prod).hasSum
    simp only [Prod.swap_prod_mk] at hprod
    rw [hcomm, hf_outer.tsum_eq] at hprod; exact hprod
  exact htarget.congr_fun fun n ↦ (hrow n).symm

/-- `tsum` form
$\exp\!\bigl(x (e_\lambda(t) - 1)\bigr) = \sum_{n=0}^{\infty} \phi_{n, \lambda}(x) \frac{t^n}{n!}$
for all $\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem tsum_degenerateBellPoly {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    Real.exp (x * (Real.degenerateExp lam 1 t - 1)) =
      ∑' n : ℕ, degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateBellPoly x ht).tsum_eq.symm

end Real

/-! ### Partial exponential Bell polynomials over commutative Q-algebras -/

section PartialBell

private lemma ordBellPoly_congr_sub {S : Type*} [Semiring S] :
    ∀ {k n : ℕ} {x y : ℕ → S}, 1 ≤ k → k ≤ n →
      (∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) →
      ordBellPoly n k x = ordBellPoly n k y
  | 0, _, _, _, hk, _, _ => absurd hk (by omega)
  | 1, n, x, y, _, h1n, h => by
    rw [ordBellPoly_one h1n, ordBellPoly_one h1n]; exact h n h1n (by omega)
  | k + 2, 0, _, _, _, hkn, _ => absurd hkn (by omega)
  | k + 2, n + 1, x, y, _, hkn, h => by
    rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hlt : n + 1 - j < k + 1
    · rw [ordBellPoly_eq_zero_of_lt hlt, ordBellPoly_eq_zero_of_lt hlt, mul_zero, mul_zero]
    · have hkj : k + 1 ≤ n + 1 - j := by omega
      rw [h j hj.1 (by omega),
        ordBellPoly_congr_sub (k := k + 1) (n := n + 1 - j) (Nat.succ_pos k) hkj
          fun m hm1 hm2 ↦ h m hm1 (by omega)]

/-- Multinomial antidiagonal expansion of partial ordinary Bell polynomials over any commutative
semiring $S$: for $1 \le k \le n$,
$\widehat{B}_{n, k}(x) = \sum_{\substack{l \in \mathrm{piAntidiag}([1, n - k + 1], k) \\
\sum j l_j = n}} \mathrm{multinomial}([1, n - k + 1], l) \prod_{j=1}^{n - k + 1} x_j^{l_j}$. -/
theorem ordBellPoly_eq_sum_piAntidiag {S : Type*} [CommSemiring S] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℕ → S) :
    ordBellPoly n k x =
      ∑ l ∈ ((Finset.Icc 1 (n - k + 1)).piAntidiag k).filter
          (fun l ↦ ∑ j ∈ Finset.Icc 1 (n - k + 1), j * l j = n),
        (Nat.multinomial (Finset.Icc 1 (n - k + 1)) l : S) *
          ∏ j ∈ Finset.Icc 1 (n - k + 1), x j ^ l j := by
  let M : ℕ := n - k + 1
  let s : Finset ℕ := Finset.Icc 1 M
  have hcut : ordBellPoly n k x =
      ordBellPoly n k (fun m ↦ if m ≤ M then x m else 0) :=
    ordBellPoly_congr_sub hk hkn fun m _ hm ↦ by simp [M, hm]
  rw [hcut, ← Polynomial.coeff_pow_sum_Icc (R := S) x M k n,
    Finset.sum_pow_eq_sum_piAntidiag s (fun j ↦ C (x j) * X ^ j) k,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ l ∈ s.piAntidiag k,
      ((Nat.multinomial s l : S[X]) * ∏ j ∈ s, (C (x j) * X ^ j) ^ l j).coeff n =
        if ∑ j ∈ s, j * l j = n then
          (Nat.multinomial s l : S) * ∏ j ∈ s, x j ^ l j
        else 0 := fun l _ ↦ by
    have hprod : ∏ j ∈ s, (C (x j) * X ^ j) ^ l j =
        C (∏ j ∈ s, x j ^ l j) * X ^ (∑ j ∈ s, j * l j) := by
      calc ∏ j ∈ s, (C (x j) * X ^ j) ^ l j
          = ∏ j ∈ s, (C (x j ^ l j) * X ^ (j * l j)) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, ← map_pow, ← pow_mul]
        _ = (∏ j ∈ s, C (x j ^ l j)) * ∏ j ∈ s, X ^ (j * l j) := Finset.prod_mul_distrib
        _ = C (∏ j ∈ s, x j ^ l j) * X ^ (∑ j ∈ s, j * l j) := by
            rw [← map_prod C, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← C_eq_natCast, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      if_congr eq_comm rfl rfl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter]

section PartialBellRest

/-- The partial exponential Bell polynomial $B_{n, k}(x_1, x_2, \dots)$ over a commutative ring
(and in particular any commutative $\mathbb{Q}$-algebra) $R$, defined via
`Combinatorics.incompleteBellPoly`. -/
@[expose] def partialBellPoly {R : Type*} [CommRing R] (n k : ℕ) (x : ℕ → R) : R :=
  Combinatorics.incompleteBellPoly n k x

section CommRingPartialBell

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem partialBellPoly_zero_succ (k : ℕ) (x : ℕ → R) :
    partialBellPoly 0 (k + 1) x = 0 :=
  Combinatorics.incompleteBellPoly_zero_succ k x

@[simp, grind =] theorem partialBellPoly_succ_zero (n : ℕ) (x : ℕ → R) :
    partialBellPoly (n + 1) 0 x = 0 :=
  Combinatorics.incompleteBellPoly_succ_zero n x

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem partialBellPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    partialBellPoly n k x = 0 :=
  Combinatorics.incompleteBellPoly_eq_zero_of_lt h x

@[simp, grind =] theorem partialBellPoly_self (n : ℕ) (x : ℕ → R) :
    partialBellPoly n n x = x 1 ^ n :=
  Combinatorics.incompleteBellPoly_self n x

@[simp 1100, grind =] theorem partialBellPoly_zero_zero (x : ℕ → R) :
    partialBellPoly 0 0 x = 1 :=
  Combinatorics.incompleteBellPoly_zero_zero x

/-- First-column evaluation $B_{n, 1}(x) = x_n$ for all $n \ge 1$. -/
theorem partialBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    partialBellPoly n 1 x = x n :=
  Combinatorics.incompleteBellPoly_one hn x

/-- Support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_n$. -/
theorem partialBellPoly_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    partialBellPoly n k x = partialBellPoly n k y :=
  Combinatorics.incompleteBellPoly_congr h

/-- Refined support congruence: for $1 \le k \le n$, $B_{n, k}(x)$ depends only on
$x_1, \dots, x_{n - k + 1}$. -/
theorem partialBellPoly_congr_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    partialBellPoly n k x = partialBellPoly n k y :=
  Combinatorics.incompleteBellPoly_congr_sub hk hkn h

/-- Ring homomorphisms between commutative rings preserve `partialBellPoly`. -/
theorem RingHom.map_partialBellPoly {S : Type*} [CommRing S] (f : R →+* S)
    (n k : ℕ) (x : ℕ → R) :
    f (partialBellPoly n k x) = partialBellPoly n k (fun m ↦ f (x m)) :=
  Combinatorics.map_incompleteBellPoly f n k x

end CommRingPartialBell

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Unfolding identity for `partialBellPoly` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem partialBellPoly_def (n k : ℕ) (x : ℕ → R) :
    partialBellPoly n k x =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ordBellPoly n k (fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * x l) := by
  rw [partialBellPoly, Combinatorics.incompleteBellPoly_def]
  simp only [one_div]

/-- Explicit multinomial sum formula for partial exponential Bell polynomials:
for $1 \le k \le n$,
$B_{n, k}(x) = \sum_{\substack{l \in \mathrm{piAntidiag}([1, n - k + 1], k) \\
\sum j l_j = n}} \frac{n!}{\prod_j l_j!} \prod_{j=1}^{n - k + 1}
\left(\frac{x_j}{j!}\right)^{l_j}$. -/
theorem partialBellPoly_eq_sum_piAntidiag {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℕ → R) :
    partialBellPoly n k x =
      ∑ l ∈ ((Finset.Icc 1 (n - k + 1)).piAntidiag k).filter
          (fun l ↦ ∑ j ∈ Finset.Icc 1 (n - k + 1), j * l j = n),
        algebraMap ℚ R ((n.factorial : ℚ) /
          ∏ j ∈ Finset.Icc 1 (n - k + 1), ((l j).factorial : ℚ)) *
        ∏ j ∈ Finset.Icc 1 (n - k + 1),
          (algebraMap ℚ R (1 / (j.factorial : ℚ)) * x j) ^ l j := by
  rw [partialBellPoly_def, ordBellPoly_eq_sum_piAntidiag hk hkn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hsum_l : ∑ j ∈ Finset.Icc 1 (n - k + 1), l j = k :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1).1
  have hspec : (∏ j ∈ Finset.Icc 1 (n - k + 1), ((l j).factorial : ℚ)) *
      (Nat.multinomial (Finset.Icc 1 (n - k + 1)) l : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast hsum_l ▸ Nat.multinomial_spec (Finset.Icc 1 (n - k + 1)) l
  have hprod0 : (∏ j ∈ Finset.Icc 1 (n - k + 1), ((l j).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l j))
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdiv : (Nat.multinomial (Finset.Icc 1 (n - k + 1)) l : ℚ) / (k.factorial : ℚ) =
      1 / ∏ j ∈ Finset.Icc 1 (n - k + 1), ((l j).factorial : ℚ) := by
    rw [div_eq_div_iff hk0 hprod0, one_mul, mul_comm]; exact hspec
  have hq : ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        (Nat.multinomial (Finset.Icc 1 (n - k + 1)) l : ℚ) =
      (n.factorial : ℚ) / ∏ j ∈ Finset.Icc 1 (n - k + 1), ((l j).factorial : ℚ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, hdiv, mul_one_div]
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R) (Nat.multinomial _ l), ← map_mul, hq]

end PartialBellRest
end PartialBell

namespace PowerSeries

/-- Formal exponential generating identity for partial exponential Bell polynomials:
$\frac{1}{k!} \left(\sum_{i=1}^{\infty} x_i \frac{X^i}{i!}\right)^k =
\sum_{n=0}^{\infty} B_{n, k}(x) \frac{X^n}{n!}$. -/
theorem inv_factorial_smul_mk_pow_eq_mk_partialBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : ℕ → R) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (PowerSeries.mk fun i ↦
          if i = 0 then 0 else algebraMap ℚ R (1 / (i.factorial : ℚ)) * x i) ^ k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * partialBellPoly n k x := by
  simpa only [PowerSeries.expGenSeries_def, partialBellPoly, one_div] using
    inv_factorial_smul_expGenSeries_pow k x

end PowerSeries

/-- Bridge between partial exponential Bell polynomials and degenerate Stirling numbers of the
second kind:
$B_{n, k}\bigl((1)_{1, \lambda}, (1)_{2, \lambda}, \dots\bigr) = S_{2, \lambda}(n, k)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem partialBellPoly_degenerateDescFactorial_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n k : ℕ) :
    partialBellPoly n k (fun l ↦ degenerateDescFactorial lam 1 l) =
      degenerateStirlingSecond lam n k := by
  have hmk : (PowerSeries.mk fun i ↦ if i = 0 then 0
        else algebraMap ℚ R (1 / (i.factorial : ℚ)) * degenerateDescFactorial lam 1 i) =
      PowerSeries.degExp lam 1 - 1 := by
    ext i; cases i with
    | zero => simp [PowerSeries.constantCoeff_degExp]
    | succ i =>
      simp only [PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        map_sub, PowerSeries.coeff_degExp, PowerSeries.coeff_one, Algebra.smul_def, one_div]
      norm_num
  have hgen := PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly
    (R := R) k (fun l ↦ degenerateDescFactorial lam 1 l)
  rw [hmk, ← PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul] at hgen
  have hcoeff := congrArg (PowerSeries.coeff n) hgen
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_degStirlingSecondPow] at hcoeff
  have hfac : (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  simpa only [← mul_assoc, hfac, one_mul] using (congrArg ((n.factorial : R) * ·) hcoeff).symm

/-! ### Non-vacuity and separation witnesses -/

/- Non-vacuity and separation witness on `ℚ`, `ℚ[X]`, and `ℚ⟦X⟧`: verifies nontrivial
evaluations of `degenerateStirlingSecond`, `degenerateBellPoly`, and `partialBellPoly`, along with
strict separation between $\lambda = 2$ and $\lambda = 0$ on polynomials and formal power series. -/
example :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧
      degenerateStirlingSecond (2 : ℚ) 3 2 = -3 ∧
      degenerateStirlingSecond (0 : ℚ) 3 2 = 3 ∧
      degenerateBellPoly (2 : ℚ) 2 3 = 2 ∧
      degenerateBellPoly (0 : ℚ) 2 3 = 22 ∧
      partialBellPoly 3 2 (fun i ↦ (i : ℚ)) = 6 ∧
      Polynomial.degenerateBell ℚ 2 3 ≠ Polynomial.degenerateBell ℚ 0 3 ∧
      PowerSeries.degStirlingSecondPow ℚ 2 2 ≠ PowerSeries.degStirlingSecondPow ℚ 0 2 ∧
      (PowerSeries.exp ℚ).subst (PowerSeries.C (2 : ℚ) * (PowerSeries.degExp 2 1 - 1)) ≠
        (PowerSeries.exp ℚ).subst (PowerSeries.C (2 : ℚ) * (PowerSeries.degExp 0 1 - 1)) := by
  have hs2 : degenerateStirlingSecond (2 : ℚ) 3 2 = -3 := by
    have hrec := degenerateStirlingSecond_succ_succ (2 : ℚ) 2 1
    have h21 : degenerateStirlingSecond (2 : ℚ) 2 1 = -1 := by
      simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
        Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
    rw [h21, show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
      degenerateStirlingSecond_self] at hrec
    norm_num at hrec; exact hrec
  have hs0 : degenerateStirlingSecond (0 : ℚ) 3 2 = 3 := by simp [Nat.stirlingSecond]
  have hb2 : degenerateBellPoly (2 : ℚ) 2 3 = 2 := by
    have hs21 : degenerateStirlingSecond (2 : ℚ) 3 1 = 3 := by
      simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
        Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
    rw [degenerateBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hs21, hs2]; norm_num
  have hb0 : degenerateBellPoly (0 : ℚ) 2 3 = 22 := by
    simp [Finset.sum_range_succ, Nat.stirlingSecond]; norm_num
  have hp32 : partialBellPoly 3 2 (fun i ↦ (i : ℚ)) = 6 := by
    rw [partialBellPoly, Combinatorics.incompleteBellPoly_three_two]; norm_num
  refine ⟨inferInstance, inferInstance, hs2, hs0, hb2, hb0, hp32, fun heq ↦ ?_,
    fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) heq
    rw [Polynomial.coeff_degenerateBell, Polynomial.coeff_degenerateBell, hs2, hs0] at hc
    norm_num at hc
  · have hc := congrArg (PowerSeries.coeff 3) heq
    rw [PowerSeries.coeff_degStirlingSecondPow, PowerSeries.coeff_degStirlingSecondPow, hs2, hs0]
      at hc
    norm_num at hc
  · have hc := congrArg (PowerSeries.coeff 3) heq
    rw [PowerSeries.exp_C_mul_degExp_sub_one, PowerSeries.exp_C_mul_degExp_sub_one,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, hb2, hb0] at hc
    norm_num at hc
