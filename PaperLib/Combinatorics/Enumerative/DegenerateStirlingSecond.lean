module

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Degenerate Stirling Transition Theory and Euler Differential Operators

Algebraic, formal power-series, and real-analytic theory of inverse degenerate Stirling numbers of
the first kind $S_{1, \lambda}^{\mathrm{inv}}(n, k)$, complementary identities for degenerate
Stirling numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$ (building on
`PaperLib.Combinatorics.Enumerative.DegenerateBell`), binomial-ring and divided
finite-difference expansions, two-sided matrix orthogonality, real $\lambda \to 0$ limits, and
normal ordering of the degenerate Euler differential operator $(x \frac{d}{dx})_{n, \lambda}$ on
$R\llbracket X \rrbracket$ and on smooth real functions.

## Main declarations

- `Combinatorics.degenerateStirlingSecond_two_one`,
  `Combinatorics.degenerateDescFactorial_eq_sum_degenerateStirlingSecond_choose`,
  `Combinatorics.degenerateStirlingSecond_eq_div_factorial_mul_sum`,
  `Combinatorics.degenerateStirlingSecond_eq_div_factorial_field`: low-degree evaluation,
  binomial-ring basis expansion, and divided finite-difference formulas for
  $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$ over commutative binomial rings, commutative
  $\mathbb{Q}$-algebras, and characteristic-zero fields.
- `Combinatorics.degenerateStirlingFirstInv`, `Combinatorics.degenerateStirlingFirstInv_succ_succ`,
  `Combinatorics.RingHom.map_degenerateStirlingFirstInv`,
  `Combinatorics.descPochhammer_eq_sum_degenerateStirlingFirstInv`,
  `Combinatorics.eval_descPochhammer_eq_sum_degenerateStirlingFirstInv`,
  `Combinatorics.sum_degenerateStirlingFirstInv_mul_degenerateStirlingSecond`,
  `Combinatorics.sum_degenerateStirlingSecond_mul_degenerateStirlingFirstInv`: inverse degenerate
  Stirling numbers of the first kind $S_{1, \lambda}^{\mathrm{inv}}(n, k)$, inverse Pochhammer
  expansions, and two-sided matrix orthogonality.
- `Real.continuous_degenerateStirlingSecond`, `Real.tendsto_degenerateStirlingSecond_zero`,
  `Real.continuous_degenerateStirlingFirstInv`, `Real.tendsto_degenerateStirlingFirstInv_zero`:
  real continuity and classical $\lambda \to 0$ limits.
- `PowerSeries.eulerDerivOp`, `PowerSeries.coeff_eulerDerivOp`,
  `PowerSeries.coeff_aeval_eulerDerivOp_degenerateDescPochhammer`,
  `PowerSeries.aeval_eulerDerivOp_degenerateDescPochhammer_apply`: formal Euler differential
  operator $\theta_R = X \frac{d}{dX}$ on $R\llbracket X \rrbracket$, eigenvalue action, and
  normal-ordering expansion.
- `Real.iteratedDegEulerDeriv`, `Real.iteratedDegEulerDeriv_eq_sum_of_contDiffAt`,
  `Real.iteratedDegEulerDeriv_eq_sum_degenerateStirlingSecond`, `Real.iteratedDeriv_inv_one_sub`,
  `Real.iteratedDegEulerDeriv_inv_one_sub`, `Combinatorics.exists_degenerateStirlingSecond_witness`:
  iterated real degenerate Euler differential operator, normal ordering on $C^n$ and $C^\infty$
  real functions, evaluation on $(1 - y)^{-1}$, and non-vacuity/separation witnesses.

## References

* Taekyun Kim, Dae san Kim, *Degenerate Eulerian polynomials and numbers*, arXiv:2412.03119
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Topology PowerSeries ContDiff

namespace Combinatorics

/-! ### Complementary identities for degenerate Stirling numbers of the second kind -/

section DegenerateStirlingSecondComplements

variable {A : Type*} [CommRing A]

private lemma eq_of_sum_C_mul_unitriangular_eq {P : ℕ → A[X]}
    (hvan : ∀ {j N : ℕ}, j < N → (P j).coeff N = 0) (hdiag : ∀ N : ℕ, (P N).coeff N = 1) :
    ∀ (N : ℕ) (a b : ℕ → A),
      ∑ j ∈ Finset.range N, C (a j) * P j = ∑ j ∈ Finset.range N, C (b j) * P j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul, hdiag,
      mul_one] at hcoeff
    have hlow : ∀ c : ℕ → A, ∑ j ∈ Finset.range N, c j * (P j).coeff N = 0 := fun c ↦
      Finset.sum_eq_zero fun j hj ↦ by rw [hvan (Finset.mem_range.mp hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_unitriangular_eq hvan hdiag N a b (add_right_cancel h) m hlt
    · exact hcoeff

private lemma sum_C_mul_range_shift (P : ℕ → A[X]) (f : ℕ → A) (n : ℕ)
    (h0 : f 0 = 0) (hn : f (n + 1) = 0) :
    ∑ j ∈ Finset.range (n + 1), C (f j) * P j =
      ∑ j ∈ Finset.range (n + 1), C (f (j + 1)) * P (j + 1) := by
  rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n, h0, hn]; simp

private lemma sum_signedStirlingFirst_mul_stirlingSecond_cast (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) =
      if n = k then 1 else 0 := by
  simpa [map_sum] using
    congrArg (Int.castRingHom A) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)

/-- Small off-diagonal evaluation $\genfrac{\{}{\}}{0pt}{}{2}{1}_\lambda = 1 - \lambda$. -/
theorem degenerateStirlingSecond_two_one (lam : A) :
    degenerateStirlingSecond lam 2 1 = 1 - lam := by
  simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
    Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; ring

private lemma eval_descPochhammer_eq_factorial_mul_choose
    {R : Type*} [CommRing R] [BinomialRing R] (x : R) (k : ℕ) :
    (descPochhammer R k).eval x = (k.factorial : R) * Ring.choose x k := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.smeval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]; simp

/-- Binomial-ring basis expansion
$(x)_{n, \lambda} = \sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \binom{x}{k}$ over
any commutative binomial ring $R$. -/
theorem degenerateDescFactorial_eq_sum_degenerateStirlingSecond_choose
    {R : Type*} [CommRing R] [BinomialRing R] (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * degenerateStirlingSecond lam n k * Ring.choose x k := by
  rw [degenerateDescFactorial_eq_sum_degenerateStirlingSecond]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_descPochhammer_eq_factorial_mul_choose]; ring

private lemma eval_descPochhammer_natCast (j m : ℕ) :
    (descPochhammer A m).eval (j : A) = (m.factorial : A) * (j.choose m : A) := by
  have heval : (descPochhammer A m).eval (j : A) = (j.descFactorial m : A) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Nat.descFactorial_succ, mul_comm, Nat.cast_mul]
      by_cases hjm : j < m
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hjm]
      · rw [Nat.cast_sub (not_lt.mp hjm)]
  rw [heval, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma neg_one_pow_mul_neg_one_pow_eq_sub {R : Type*} [Ring R] {k j : ℕ} (hjk : j ≤ k) :
    (-1 : R) ^ k * (-1 : R) ^ j = (-1 : R) ^ (k - j) := by
  have hk_eq : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
  have hj2 : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  conv_lhs => rw [hk_eq, pow_add, mul_assoc, hj2, mul_one]

/-- Divided binomial finite-difference formula
$\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\frac{(-1)^k}{k!} \sum_{j=0}^{k} (-1)^j \binom{k}{j} (j)_{n, \lambda}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degenerateStirlingSecond_eq_div_factorial_mul_sum
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n k : ℕ) :
    degenerateStirlingSecond lam n k =
      algebraMap ℚ R ((-1 : ℚ) ^ k / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) * degenerateDescFactorial lam (j : R) n := by
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinv : algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
      ((k.factorial : R) * degenerateStirlingSecond lam n k) =
      degenerateStirlingSecond lam n k := by
    rw [← map_natCast (algebraMap ℚ R) k.factorial, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hk0, map_one, one_mul]
  rw [← hinv, factorial_mul_degenerateStirlingSecond_eq_sum, div_eq_inv_mul, map_mul, map_pow,
    map_neg, map_one, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign := neg_one_pow_mul_neg_one_pow_eq_sub (R := R) hjk
  calc
    (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam (j : R) n
      = ((-1 : R) ^ k * (-1 : R) ^ j) * (k.choose j : R) *
          degenerateDescFactorial lam (j : R) n := by rw [← hsign]; ring
    _ = (-1 : R) ^ k * ((-1 : R) ^ j * (k.choose j : R) *
          degenerateDescFactorial lam (j : R) n) := by ring

/-- Divided binomial finite-difference formula for $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$ over any
field $K$ of characteristic zero. -/
theorem degenerateStirlingSecond_eq_div_factorial_field
    {K : Type*} [Field K] [CharZero K] (lam : K) (n k : ℕ) :
    degenerateStirlingSecond lam n k =
      (-1 : K) ^ k / (k.factorial : K) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ j * (k.choose j : K) * degenerateDescFactorial lam (j : K) n := by
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_mul_eq_mul_div, eq_div_iff hk0, mul_comm, factorial_mul_degenerateStirlingSecond_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign := neg_one_pow_mul_neg_one_pow_eq_sub (R := K) hjk
  calc
    (k.choose j : K) * (-1 : K) ^ (k - j) * degenerateDescFactorial lam (j : K) n
      = (k.choose j : K) * ((-1 : K) ^ k * (-1 : K) ^ j) *
          degenerateDescFactorial lam (j : K) n := by rw [← hsign]
    _ = (-1 : K) ^ k * ((-1 : K) ^ j * (k.choose j : K) *
          degenerateDescFactorial lam (j : K) n) := by ring

end DegenerateStirlingSecondComplements

/-! ### Inverse degenerate Stirling numbers of the first kind and orthogonality -/

section DegenerateStirlingFirstInv

variable {A : Type*} [CommRing A]

/-- Inverse degenerate Stirling number of the first kind
$S_{1, \lambda}^{\mathrm{inv}}(n, k) =
\sum_{m=0}^{n} s(n, m) \genfrac{\{}{\}}{0pt}{}{m}{k} \lambda^{m - k}$ in a commutative ring $A$. -/
def degenerateStirlingFirstInv (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1),
    (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k)

/-- Unfolding identity for `degenerateStirlingFirstInv`. -/
theorem degenerateStirlingFirstInv_def (lam : A) (n k : ℕ) :
    degenerateStirlingFirstInv lam n k =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k) := rfl

/-- Base evaluation $S_{1, \lambda}^{\mathrm{inv}}(0, 0) = 1$ (specializing
`degenerateStirlingFirstInv_self`). -/
theorem degenerateStirlingFirstInv_zero_zero (lam : A) :
    degenerateStirlingFirstInv lam 0 0 = 1 := by simp [degenerateStirlingFirstInv_def]

@[simp, grind =] theorem degenerateStirlingFirstInv_zero_succ (lam : A) (k : ℕ) :
    degenerateStirlingFirstInv lam 0 (k + 1) = 0 := by simp [degenerateStirlingFirstInv_def]

@[simp, grind =] theorem degenerateStirlingFirstInv_succ_zero (lam : A) (n : ℕ) :
    degenerateStirlingFirstInv lam (n + 1) 0 = 0 := by
  rw [degenerateStirlingFirstInv_def]; exact Finset.sum_eq_zero fun m _ ↦ by cases m <;> simp

/-- Inverse degenerate Stirling numbers of the first kind vanish above the main diagonal
($n < k$). -/
theorem degenerateStirlingFirstInv_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degenerateStirlingFirstInv lam n k = 0 := by
  rw [degenerateStirlingFirstInv_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) h)]

@[simp, grind =] theorem degenerateStirlingFirstInv_self (lam : A) (n : ℕ) :
    degenerateStirlingFirstInv lam n n = 1 := by
  rw [degenerateStirlingFirstInv_def, Finset.sum_range_succ, Nat.signedStirlingFirst_self,
    Nat.stirlingSecond_self]
  have hlow : ∑ m ∈ Finset.range n,
      (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond n : A) * lam ^ (m - n) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  simp [hlow]

@[simp, grind =] theorem degenerateStirlingFirstInv_zero_left (n k : ℕ) :
    degenerateStirlingFirstInv (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  by_cases hnk : n < k
  · rw [degenerateStirlingFirstInv_eq_zero_of_lt _ hnk, Nat.signedStirlingFirst_eq_zero_of_lt hnk,
      Int.cast_zero]
  · rw [degenerateStirlingFirstInv_def, Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro m _ hmk
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      · exact (hmk rfl).elim
      · simp [zero_pow (by omega : m - k ≠ 0)]
    · intro hk; exact (hk (Finset.mem_range.mpr (by omega))).elim

@[simp, grind =] theorem degenerateStirlingFirstInv_one_left (n k : ℕ) :
    degenerateStirlingFirstInv (1 : A) n k = if n = k then 1 else 0 := by
  simpa [degenerateStirlingFirstInv_def] using
    sum_signedStirlingFirst_mul_stirlingSecond_cast (A := A) n k

/-- Ring homomorphisms preserve inverse degenerate Stirling numbers of the first kind. -/
theorem RingHom.map_degenerateStirlingFirstInv {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degenerateStirlingFirstInv lam n k) = degenerateStirlingFirstInv (f lam) n k := by
  simp [degenerateStirlingFirstInv_def]

/-- Small off-diagonal evaluation $S_{1, \lambda}^{\mathrm{inv}}(2, 1) = \lambda - 1$. -/
theorem degenerateStirlingFirstInv_two_one (lam : A) :
    degenerateStirlingFirstInv lam 2 1 = lam - 1 := by
  simp [degenerateStirlingFirstInv_def, Finset.sum_range_succ, Nat.signedStirlingFirst_def,
    Nat.stirlingFirst, Nat.stirlingSecond]; ring

private lemma X_pow_eq_sum_stirlingSecond_degenerateDescPochhammer (lam : A) (m : ℕ) :
    (X : A[X]) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        C ((m.stirlingSecond k : A) * lam ^ (m - k)) * degenerateDescPochhammer A lam k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ k ∈ Finset.range (m + 1),
        C ((m.stirlingSecond k : A) * lam ^ (m - k)) * degenerateDescPochhammer A lam k * X =
          C ((m.stirlingSecond k : A) * lam ^ (m - k)) * degenerateDescPochhammer A lam (k + 1) +
            C (((k * m.stirlingSecond k : ℕ) : A) * lam ^ (m + 1 - k)) *
              degenerateDescPochhammer A lam k := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsplit : (X : A[X]) = (X - C ((k : A) * lam)) + C ((k : A) * lam) := by ring
      have hpow : lam ^ (m - k) * lam = lam ^ (m + 1 - k) := by
        rw [← pow_succ, show m - k + 1 = m + 1 - k by omega]
      nth_rw 1 [hsplit]
      rw [mul_add, mul_assoc, ← degenerateDescPochhammer_succ,
        mul_right_comm _ (degenerateDescPochhammer A lam k) (C ((k : A) * lam)), ← map_mul]
      congr 3; push_cast
      calc
        (m.stirlingSecond k : A) * lam ^ (m - k) * ((k : A) * lam)
            = (k : A) * (m.stirlingSecond k : A) * (lam ^ (m - k) * lam) := by ring
        _ = (k : A) * (m.stirlingSecond k : A) * lam ^ (m + 1 - k) := by rw [hpow]
    have hshift := sum_C_mul_range_shift (degenerateDescPochhammer A lam)
      (fun k ↦ ((k * m.stirlingSecond k : ℕ) : A) * lam ^ (m + 1 - k)) m (by simp)
      (by simp [Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self])
    rw [pow_succ, ih, Finset.sum_mul, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hshift,
      ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, add_zero,
      Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_succ_succ, Nat.cast_add, add_mul, map_add]
    exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-- Inverse falling-Pochhammer basis expansion
$(X)_n = \sum_{k=0}^{n} S_{1, \lambda}^{\mathrm{inv}}(n, k)\, (X)_{k, \lambda}$ in $A[X]$ over any
commutative ring $A$. -/
theorem descPochhammer_eq_sum_degenerateStirlingFirstInv (lam : A) (n : ℕ) :
    descPochhammer A n =
      ∑ k ∈ Finset.range (n + 1),
        C (degenerateStirlingFirstInv lam n k) * degenerateDescPochhammer A lam k := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst]
  have hexp : ∀ m ∈ Finset.range (n + 1),
      C (Nat.signedStirlingFirst n m : A) * (X : A[X]) ^ m =
        ∑ k ∈ Finset.range (n + 1),
          C ((Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k)) *
            degenerateDescPochhammer A lam k := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [X_pow_eq_sum_stirlingSecond_degenerateDescPochhammer lam m, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hkm ↦ ?_).trans ?_
    · have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hkm; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul, mul_assoc]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.sum_mul, ← map_sum, ← degenerateStirlingFirstInv_def]

/-- Scalar inverse falling-factorial basis expansion
$(x)_n = \sum_{k=0}^{n} S_{1, \lambda}^{\mathrm{inv}}(n, k)\, (x)_{k, \lambda}$ over any
commutative ring $A$. -/
theorem eval_descPochhammer_eq_sum_degenerateStirlingFirstInv (lam x : A) (n : ℕ) :
    (descPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingFirstInv lam n k * degenerateDescFactorial lam x k := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_degenerateStirlingFirstInv lam n)

/-- Triangular recurrence
$S_{1, \lambda}^{\mathrm{inv}}(n + 1, k + 1) = S_{1, \lambda}^{\mathrm{inv}}(n, k)
- (n - (k + 1)\lambda)\, S_{1, \lambda}^{\mathrm{inv}}(n, k + 1)$ over any commutative ring $A$. -/
theorem degenerateStirlingFirstInv_succ_succ (lam : A) (n k : ℕ) :
    degenerateStirlingFirstInv lam (n + 1) (k + 1) =
      degenerateStirlingFirstInv lam n k -
        ((n : A) - (k + 1 : A) * lam) * degenerateStirlingFirstInv lam n (k + 1) := by
  by_cases hnk : n < k
  · rw [degenerateStirlingFirstInv_eq_zero_of_lt lam (Nat.succ_lt_succ hnk),
      degenerateStirlingFirstInv_eq_zero_of_lt lam hnk,
      degenerateStirlingFirstInv_eq_zero_of_lt lam (Nat.lt_succ_of_lt hnk)]; ring
  · let d : ℕ → A := fun j ↦ match j with
      | 0 => 0
      | m + 1 => degenerateStirlingFirstInv lam n m -
          ((n : A) - (m + 1 : A) * lam) * degenerateStirlingFirstInv lam n (m + 1)
    suffices hsum :
        ∑ j ∈ Finset.range (n + 2),
            C (degenerateStirlingFirstInv lam (n + 1) j) * degenerateDescPochhammer A lam j =
          ∑ j ∈ Finset.range (n + 2), C (d j) * degenerateDescPochhammer A lam j from
      eq_of_sum_C_mul_unitriangular_eq
        (fun hlt ↦ by simp [degenerateStirlingFirst_eq_zero_of_lt _ hlt])
        (fun r ↦ by simp) (n + 2) _ _ hsum (k + 1) (by omega)
    rw [← descPochhammer_eq_sum_degenerateStirlingFirstInv lam (n + 1), descPochhammer_succ_right,
      descPochhammer_eq_sum_degenerateStirlingFirstInv lam n, Finset.sum_mul]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        C (degenerateStirlingFirstInv lam n j) * degenerateDescPochhammer A lam j *
            (X - (n : A[X])) =
          C (degenerateStirlingFirstInv lam n j) * degenerateDescPochhammer A lam (j + 1) -
            C (((n : A) - (j : A) * lam) * degenerateStirlingFirstInv lam n j) *
              degenerateDescPochhammer A lam j := fun j _ ↦ by
      have hsplit : (X : A[X]) - (n : A[X]) =
          (X - C ((j : A) * lam)) - C ((n : A) - (j : A) * lam) := by
        rw [← C_eq_natCast, map_sub]; ring
      rw [hsplit, mul_sub, mul_assoc, ← degenerateDescPochhammer_succ, map_mul]; ring
    have hshift := sum_C_mul_range_shift (degenerateDescPochhammer A lam)
      (fun j ↦ ((n : A) - (j : A) * lam) * degenerateStirlingFirstInv lam n j) n
      (by cases n <;> simp) (by simp [degenerateStirlingFirstInv_eq_zero_of_lt lam n.lt_succ_self])
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ' _ (n + 1)]
    simp only [d, map_zero, zero_mul, add_zero, map_sub, sub_mul, Nat.cast_add, Nat.cast_one]

private lemma sum_basis_transition_orthogonality {P Q : ℕ → A[X]} {M W : ℕ → ℕ → A}
    (hvanP : ∀ {j N : ℕ}, j < N → (P j).coeff N = 0) (hdiagP : ∀ N : ℕ, (P N).coeff N = 1)
    (hvanW : ∀ {m k : ℕ}, m < k → W m k = 0)
    (hexpP : ∀ n, P n = ∑ m ∈ Finset.range (n + 1), C (M n m) * Q m)
    (hexpQ : ∀ m, Q m = ∑ r ∈ Finset.range (m + 1), C (W m r) * P r) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), M n m * W m k = if n = k then 1 else 0 := by
  by_cases hkn : k ≤ n
  · suffices hsum :
        ∑ r ∈ Finset.range (n + 1), C (∑ m ∈ Finset.range (n + 1), M n m * W m r) * P r =
          ∑ r ∈ Finset.range (n + 1), C (if n = r then (1 : A) else 0) * P r from
      eq_of_sum_C_mul_unitriangular_eq hvanP hdiagP (n + 1) _ _ hsum k (Nat.lt_succ_of_le hkn)
    have hlhs :
        ∑ r ∈ Finset.range (n + 1), C (∑ m ∈ Finset.range (n + 1), M n m * W m r) * P r =
          ∑ m ∈ Finset.range (n + 1), C (M n m) *
            ∑ r ∈ Finset.range (n + 1), C (W m r) * P r := by
      simp_rw [map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]
    have hmid :
        ∑ m ∈ Finset.range (n + 1), C (M n m) * ∑ r ∈ Finset.range (n + 1), C (W m r) * P r =
          P n := by
      rw [hexpP n]
      refine Finset.sum_congr rfl fun m hm ↦ congrArg (C (M n m) * ·) ?_
      rw [hexpQ m]
      refine (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hm; omega))
        fun r _ hrm ↦ ?_).symm
      rw [hvanW (by simp only [Finset.mem_range, not_lt] at hrm; omega), map_zero, zero_mul]
    have hrhs : ∑ r ∈ Finset.range (n + 1), C (if n = r then (1 : A) else 0) * P r = P n := by
      have hite : ∀ r, C (if n = r then (1 : A) else 0) * P r = if n = r then P r else 0 :=
        fun r ↦ by split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq]; simp
    rw [hlhs, hmid, hrhs]
  · have hnk : n < k := by omega
    rw [ite_eq_right hnk.ne]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [hvanW (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnk), mul_zero]

/-- First orthogonality identity
$\sum_{m=0}^{n} S_{1, \lambda}^{\mathrm{inv}}(n, m) \genfrac{\{}{\}}{0pt}{}{m}{k}_\lambda =
\delta_{n, k}$ over any commutative ring $A$. -/
theorem sum_degenerateStirlingFirstInv_mul_degenerateStirlingSecond (lam : A) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        degenerateStirlingFirstInv lam n m * degenerateStirlingSecond lam m k =
      if n = k then 1 else 0 :=
  sum_basis_transition_orthogonality
    (fun hlt ↦ by simp [coeff_descPochhammer, Nat.signedStirlingFirst_eq_zero_of_lt hlt])
    (fun r ↦ by simp [coeff_descPochhammer]) (degenerateStirlingSecond_eq_zero_of_lt lam)
    (descPochhammer_eq_sum_degenerateStirlingFirstInv lam)
    (degenerateDescPochhammer_eq_sum_degenerateStirlingSecond lam) n k

/-- Second orthogonality identity
$\sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{m}_\lambda S_{1, \lambda}^{\mathrm{inv}}(m, k) =
\delta_{n, k}$ over any commutative ring $A$. -/
theorem sum_degenerateStirlingSecond_mul_degenerateStirlingFirstInv (lam : A) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n m * degenerateStirlingFirstInv lam m k =
      if n = k then 1 else 0 :=
  sum_basis_transition_orthogonality
    (fun hlt ↦ by rw [coeff_degenerateDescPochhammer, degenerateStirlingFirst_eq_zero_of_lt _ hlt])
    (fun r ↦ by simp) (degenerateStirlingFirstInv_eq_zero_of_lt lam)
    (degenerateDescPochhammer_eq_sum_degenerateStirlingSecond lam)
    (descPochhammer_eq_sum_degenerateStirlingFirstInv lam) n k

end DegenerateStirlingFirstInv

end Combinatorics

/-! ### Real continuity and classical $\lambda \to 0$ limits -/

namespace Real

open Combinatorics

/-- For fixed $n, k \in \mathbb{N}$, the map $\lambda \mapsto \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$
is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateStirlingSecond (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) := by
  simp only [degenerateStirlingSecond_def, degenerateStirlingFirst_def]; fun_prop

/-- Classical limit $\lim_{\lambda \to 0} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\genfrac{\{}{\}}{0pt}{}{n}{k}$ on $\mathbb{R}$ for all $n, k \in \mathbb{N}$. -/
theorem tendsto_degenerateStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateStirlingSecond lam n k)
      (𝓝 0) (𝓝 (n.stirlingSecond k : ℝ)) := by
  simpa [degenerateStirlingSecond_zero_left] using
    (continuous_degenerateStirlingSecond n k).tendsto 0

/-- For fixed $n, k \in \mathbb{N}$, the map $\lambda \mapsto S_{1, \lambda}^{\mathrm{inv}}(n, k)$
is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateStirlingFirstInv (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateStirlingFirstInv lam n k) := by
  simp only [degenerateStirlingFirstInv_def]; fun_prop

/-- Classical limit $\lim_{\lambda \to 0} S_{1, \lambda}^{\mathrm{inv}}(n, k) = s(n, k)$ on
$\mathbb{R}$ for all $n, k \in \mathbb{N}$. -/
theorem tendsto_degenerateStirlingFirstInv_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateStirlingFirstInv lam n k)
      (𝓝 0) (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  simpa [degenerateStirlingFirstInv_zero_left] using
    (continuous_degenerateStirlingFirstInv n k).tendsto 0

end Real

/-! ### Degenerate Euler differential operator on formal power series -/

namespace PowerSeries

open Combinatorics

section EulerDerivOp

variable (R : Type*) [CommRing R]

/-- The formal Euler differential operator $\theta_R = X \frac{d}{dX} \in
\mathrm{End}_R(R\llbracket X \rrbracket)$ over a commutative ring $R$. -/
noncomputable def eulerDerivOp : Module.End R R⟦X⟧ :=
  LinearMap.mulLeft R (PowerSeries.X : R⟦X⟧) ∘ₗ (PowerSeries.derivative (R := R)).toLinearMap

/-- Unfolding identity for `PowerSeries.eulerDerivOp`. -/
theorem eulerDerivOp_def :
    eulerDerivOp R =
      LinearMap.mulLeft R (PowerSeries.X : R⟦X⟧) ∘ₗ
        (PowerSeries.derivative (R := R)).toLinearMap := rfl

variable {R}

/-- Action formula $(\theta_R f)(X) = X \cdot \frac{d}{dX} f(X)$ in $R\llbracket X \rrbracket$. -/
theorem eulerDerivOp_apply_eq (f : R⟦X⟧) :
    eulerDerivOp R f = PowerSeries.X * PowerSeries.derivative f := rfl

@[simp, grind =] theorem coeff_eulerDerivOp (k : ℕ) (f : R⟦X⟧) :
    coeff k (eulerDerivOp R f) = (k : R) * coeff k f := by
  rw [eulerDerivOp_apply_eq]
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- Monomial eigenvalue formula
$[X^k]\bigl((\theta_R)_{n, \lambda} f\bigr) = (k)_{n, \lambda}\, [X^k] f$ for the formal degenerate
Euler operator over any commutative ring $R$. -/
theorem coeff_aeval_eulerDerivOp_degenerateDescPochhammer
    (lam : R) (n k : ℕ) (f : R⟦X⟧) :
    coeff k (Polynomial.aeval (eulerDerivOp R) (degenerateDescPochhammer R lam n) f) =
      degenerateDescFactorial lam (k : R) n * coeff k f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, mul_comm (degenerateDescPochhammer R lam n), map_mul,
      map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_apply_eq_comp, LinearMap.sub_apply,
      Module.algebraMap_end_apply, map_sub, coeff_eulerDerivOp, coeff_smul, smul_eq_mul, ih,
      degenerateDescFactorial_succ]; ring

/-- Normal-ordering expansion
$(\theta_R)_{n, \lambda} f = \sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda X^j
\frac{d^j}{dX^j} f$ in $R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem aeval_eulerDerivOp_degenerateDescPochhammer_apply
    (lam : R) (n : ℕ) (f : R⟦X⟧) :
    Polynomial.aeval (eulerDerivOp R) (degenerateDescPochhammer R lam n) f =
      ∑ j ∈ Finset.range (n + 1),
        C (degenerateStirlingSecond lam n j) * PowerSeries.X ^ j *
          (((PowerSeries.derivative (R := R)).toLinearMap ^ j) f) := by
  ext k
  rw [coeff_aeval_eulerDerivOp_degenerateDescPochhammer,
    degenerateDescFactorial_eq_sum_degenerateStirlingSecond, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc (C (degenerateStirlingSecond lam n j)), coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hjk
  · have hiter : ((PowerSeries.derivative (R := R)).toLinearMap : R⟦X⟧ → R⟦X⟧) =
        PowerSeries.derivative := rfl
    rw [pow_apply_eq_iterate, hiter, coeff_iterate_derivative, show k - j + j = k by omega]
    have hasc : (k - j + 1).ascFactorial j = k.descFactorial j := by
      rw [← Nat.add_descFactorial_eq_ascFactorial, show k - j + j = k by omega]
    rw [hasc, eval_descPochhammer_natCast, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  · rw [eval_descPochhammer_natCast, Nat.choose_eq_zero_of_lt (not_le.mp hjk)]; simp

end EulerDerivOp

end PowerSeries

/-! ### Degenerate Euler differential operator on smooth real functions -/

namespace Real

/-- The iterated real degenerate Euler differential operator
$\bigl(x \frac{d}{dx}\bigr)_{n, \lambda}$ acting on functions $f \colon \mathbb{R} \to \mathbb{R}$,
defined recursively by $\bigl(x \frac{d}{dx}\bigr)_{0, \lambda} f = f$ and
$\bigl(\bigl(x \frac{d}{dx}\bigr)_{n + 1, \lambda} f\bigr)(x) = x f_n'(x) - n\lambda f_n(x)$. -/
noncomputable def iteratedDegEulerDeriv (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x ↦
      x * deriv (iteratedDegEulerDeriv lam n f) x -
        (n : ℝ) * lam * iteratedDegEulerDeriv lam n f x

/-- Pattern-matching characterization of `Real.iteratedDegEulerDeriv`. -/
theorem iteratedDegEulerDeriv_def (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedDegEulerDeriv lam n f =
      match n with
      | 0 => f
      | m + 1 => fun x ↦
          x * deriv (iteratedDegEulerDeriv lam m f) x -
            (m : ℝ) * lam * iteratedDegEulerDeriv lam m f x := by
  cases n <;> rfl

@[simp, grind =] theorem iteratedDegEulerDeriv_zero (lam : ℝ) (f : ℝ → ℝ) :
    iteratedDegEulerDeriv lam 0 f = f := rfl

/-- Successor recurrence for `Real.iteratedDegEulerDeriv`. -/
theorem iteratedDegEulerDeriv_succ (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedDegEulerDeriv lam (n + 1) f = fun x ↦
      x * deriv (iteratedDegEulerDeriv lam n f) x -
        (n : ℝ) * lam * iteratedDegEulerDeriv lam n f x := rfl

@[simp] theorem iteratedDegEulerDeriv_one (lam : ℝ) (f : ℝ → ℝ) :
    iteratedDegEulerDeriv lam 1 f = fun x ↦ x * deriv f x := by
  ext x; simp [iteratedDegEulerDeriv_succ]

private lemma contDiffAt_iteratedDeriv_of_add {f : ℝ → ℝ} {x : ℝ} {m j : ℕ}
    (hf : ContDiffAt ℝ (m + j : ℕ) f x) : ContDiffAt ℝ m (iteratedDeriv j f) x := by
  induction j generalizing m with
  | zero => rw [iteratedDeriv_zero]; rwa [Nat.add_zero] at hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hf' : ContDiffAt ℝ (m + 1 + j : ℕ) f x := by rwa [show m + 1 + j = m + (j + 1) by omega]
    exact (ih hf').derivWithin (by simp)

/-- Pointwise $C^n$ normal-ordering expansion: if $f \colon \mathbb{R} \to \mathbb{R}$ is of class
$C^n$ at $x \in \mathbb{R}$, then
$\bigl(\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} f\bigr)(x) =
\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda\, x^j\, f^{(j)}(x)$. -/
theorem iteratedDegEulerDeriv_eq_sum_of_contDiffAt
    (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ n f x) :
    iteratedDegEulerDeriv lam n f x =
      ∑ j ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n j * x ^ j * iteratedDeriv j f x := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    let c : ℕ → ℝ := degenerateStirlingSecond lam n
    have hev : iteratedDegEulerDeriv lam n f =ᶠ[𝓝 x]
        fun y ↦ ∑ j ∈ Finset.range (n + 1), c j * y ^ j * iteratedDeriv j f y := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (by norm_cast; omega))
    have hderiv : HasDerivAt
        (fun y ↦ ∑ j ∈ Finset.range (n + 1), c j * y ^ j * iteratedDeriv j f y)
        (∑ j ∈ Finset.range (n + 1),
          (c j * ((j : ℝ) * x ^ (j - 1)) * iteratedDeriv j f x +
            c j * x ^ j * iteratedDeriv (j + 1) f x)) x := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcd1 : ContDiffAt ℝ (1 : ℕ) (iteratedDeriv j f) x :=
        contDiffAt_iteratedDeriv_of_add (hf.of_le (by norm_cast; omega))
      have hdf : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
        rw [iteratedDeriv_succ]; exact (hcd1.differentiableAt (by simp)).hasDerivAt
      simpa [mul_assoc] using ((hasDerivAt_pow j x).const_mul (c j)).fun_mul hdf
    change x * deriv (iteratedDegEulerDeriv lam n f) x -
        (n : ℝ) * lam * iteratedDegEulerDeriv lam n f x = _
    rw [hev.deriv_eq, hderiv.deriv, hev.self_of_nhds, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    let g : ℕ → ℝ := fun j ↦ ((j : ℝ) - (n : ℝ) * lam) * c j * x ^ j * iteratedDeriv j f x
    have hsplit : ∀ j ∈ Finset.range (n + 1),
        x * (c j * ((j : ℝ) * x ^ (j - 1)) * iteratedDeriv j f x +
            c j * x ^ j * iteratedDeriv (j + 1) f x) -
          (n : ℝ) * lam * (c j * x ^ j * iteratedDeriv j f x) =
        c j * x ^ (j + 1) * iteratedDeriv (j + 1) f x + g j := fun j _ ↦ by
      cases j with
      | zero => dsimp only [g]; simp; ring
      | succ j => dsimp only [g]; rw [Nat.add_sub_cancel, pow_succ]; ring
    have hshift : ∑ j ∈ Finset.range (n + 1), g j = ∑ j ∈ Finset.range (n + 1), g (j + 1) := by
      have h1 := Finset.sum_range_succ g (n + 1)
      have h2 := Finset.sum_range_succ' g (n + 1)
      rw [show g (n + 1) = 0 by
        simp [g, c, degenerateStirlingSecond_eq_zero_of_lt lam n.lt_succ_self], add_zero] at h1
      rw [show g 0 = 0 by cases n <;> simp [g, c], add_zero] at h2
      exact h1.symm.trans h2
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' _ (n + 1)]
    simp only [degenerateStirlingSecond_succ_zero, zero_mul, add_zero, g, c,
      degenerateStirlingSecond_succ_succ, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Smooth open-set normal-ordering expansion: if $U \subseteq \mathbb{R}$ is open, $f \in
C^\infty(U)$ (or $C^\omega(U)$, via monotonicity of `ContDiffOn`), and $x \in U$, then
$\bigl(\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} f\bigr)(x) =
\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda\, x^j\, f^{(j)}(x)$. -/
theorem iteratedDegEulerDeriv_eq_sum_degenerateStirlingSecond
    (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : ℝ} (hx : x ∈ U) :
    iteratedDegEulerDeriv lam n f x =
      ∑ j ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n j * x ^ j * iteratedDeriv j f x :=
  iteratedDegEulerDeriv_eq_sum_of_contDiffAt lam n
    ((hf.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Higher derivatives of $(1 - y)^{-1}$ away from $y = 1$: for all $j \in \mathbb{N}$ and
$x \neq 1$, $\frac{d^j}{dx^j}\bigl((1 - x)^{-1}\bigr) = \frac{j!}{(1 - x)^{j + 1}}$. -/
theorem iteratedDeriv_inv_one_sub (j : ℕ) {x : ℝ} (hx : x ≠ 1) :
    iteratedDeriv j (fun y : ℝ ↦ (1 - y)⁻¹) x = (j.factorial : ℝ) / (1 - x) ^ (j + 1) := by
  induction j generalizing x with
  | zero => simp [div_eq_mul_inv]
  | succ j ih =>
    have hev : iteratedDeriv j (fun y : ℝ ↦ (1 - y)⁻¹) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (j.factorial : ℝ) / (1 - y) ^ (j + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact ih hy
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hpow := (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' x)).pow (j + 1)
    have hderiv : HasDerivAt (fun y : ℝ ↦ (j.factorial : ℝ) / (1 - y) ^ (j + 1))
        (((j + 1).factorial : ℝ) / (1 - x) ^ (j + 2)) x := by
      convert HasDerivAt.const_mul (j.factorial : ℝ) (hpow.inv (pow_ne_zero (j + 1) h1x)) using 1
      · ext y; simp [div_eq_mul_inv]
      · simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [h1x]; ring
    rw [iteratedDeriv_succ, hev.deriv_eq, hderiv.deriv]

/-- Evaluation of the iterated real degenerate Euler operator on $(1 - y)^{-1}$ for $x \neq 1$:
$\bigl(\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} (1 - y)^{-1}\bigr)(x) =
\sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda\, j!\, x^j / (1 - x)^{j + 1}$. -/
theorem iteratedDegEulerDeriv_inv_one_sub (lam : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    iteratedDegEulerDeriv lam n (fun y : ℝ ↦ (1 - y)⁻¹) x =
      ∑ j ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n j * (j.factorial : ℝ) * x ^ j / (1 - x) ^ (j + 1) := by
  have hcd : ContDiffAt ℝ n (fun y : ℝ ↦ (1 - y)⁻¹) x :=
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hx.symm)
  rw [iteratedDegEulerDeriv_eq_sum_of_contDiffAt lam n hcd]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_inv_one_sub j hx]; ring

end Real

/-! ### Non-vacuity and parameter-separation witness -/

namespace Combinatorics

/-- Non-vacuity and parameter-separation witness on $\mathbb{Q}$ and $\mathbb{R}$: exhibits
negative off-diagonal evaluations of `degenerateStirlingSecond` at $\lambda = 2$ versus positive
classical values at $\lambda = 0$, dual off-diagonal evaluations of `degenerateStirlingFirstInv`,
and strict separation of `Real.iteratedDegEulerDeriv` on $(1 - y)^{-1}$ at $x = 1 / 2$. -/
theorem exists_degenerateStirlingSecond_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degenerateStirlingSecond (2 : ℚ) 3 2 = -3 ∧
      degenerateStirlingSecond (0 : ℚ) 3 2 = 3 ∧
      degenerateStirlingFirstInv (2 : ℚ) 3 2 = 3 ∧
      degenerateStirlingFirstInv (0 : ℚ) 3 2 = -3 ∧
      Real.iteratedDegEulerDeriv 2 2 (fun y : ℝ ↦ (1 - y)⁻¹) (1 / 2) = 2 ∧
      Real.iteratedDegEulerDeriv 0 2 (fun y : ℝ ↦ (1 - y)⁻¹) (1 / 2) = 6 := by
  have hs2 : degenerateStirlingSecond (2 : ℚ) 3 2 = -3 := by
    simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hs0 : degenerateStirlingSecond (0 : ℚ) 3 2 = 3 := by simp [Nat.stirlingSecond]
  have hi2 : degenerateStirlingFirstInv (2 : ℚ) 3 2 = 3 := by
    simp [degenerateStirlingFirstInv_def, Finset.sum_range_succ, Nat.signedStirlingFirst_def,
      Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hi0 : degenerateStirlingFirstInv (0 : ℚ) 3 2 = -3 := by
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  have he2 : Real.iteratedDegEulerDeriv 2 2 (fun y : ℝ ↦ (1 - y)⁻¹) (1 / 2) = 2 := by
    rw [Real.iteratedDegEulerDeriv_inv_one_sub 2 2 (by norm_num)]
    simp [Finset.sum_range_succ, degenerateStirlingSecond_two_one, Nat.factorial]; norm_num
  have he0 : Real.iteratedDegEulerDeriv 0 2 (fun y : ℝ ↦ (1 - y)⁻¹) (1 / 2) = 6 := by
    rw [Real.iteratedDegEulerDeriv_inv_one_sub 0 2 (by norm_num)]
    simp [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]; norm_num
  exact ⟨inferInstance, inferInstance, hs2, hs0, hi2, hi0, he2, he0⟩

end Combinatorics
