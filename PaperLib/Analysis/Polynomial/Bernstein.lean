module

public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bernstein Basis Elevation, Jacobi–Beta Integrals, and Interval Operators

Integer-indexed Bernstein polynomials, algebraic product/absorption/degree-elevation identities,
monotonicity preservation on `[0, 1]`, unweighted and Jacobi–Beta Bernstein integrals, and
interval-rescaled Bernstein basis and approximation operators on `[a, b]`.

## Main declarations

- `bernsteinInt`, `bernsteinInt_def`, `bernsteinInt_natCast`, `bernsteinInt_zero_right`,
  `bernsteinInt_of_neg`, `bernsteinInt_of_gt`, `bernsteinInt_apply`, `bernsteinInt_zero_zero`,
  `bernsteinInt_zero_zero_ne_zero`, `bernsteinInt_succ`, `bernsteinInt_eq_pascal`,
  `derivative_bernsteinInt`
- `bernsteinPolynomial_eval_nonneg`, `bernsteinPolynomial_eval_pos`,
  `bernsteinPolynomial_eval_one_sub`, `choose_add_nsmul_bernsteinPolynomial_mul`,
  `bernsteinPolynomial_mul`, `mul_X_bernsteinPolynomial`, `mul_one_sub_bernsteinPolynomial`,
  `bernsteinPolynomial_eq_sum_degree_elevation`, `sum_bernsteinPolynomial_degree_elevation`,
  `eval_sum_bernsteinPolynomial_degree_elevation`, `derivative_bernsteinOperator_succ`,
  `derivative_eval_bernsteinOperator_nonneg`, `monotoneOn_eval_bernsteinOperator`
- `integral_eval_bernsteinPolynomial`, `integral_eval_bernsteinPolynomial_mul`,
  `integral_eval_bernsteinPolynomial_mul_pos`,
  `integral_eval_bernsteinPolynomial_one_zero_mul_one_one`,
  `intervalIntegrable_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial`,
  `integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial`,
  `integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_eq_gamma`,
  `integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_pos`,
  `intervalIntegrable_rpow_half_mul_continuousOn`,
  `integral_rpow_half_mul_eval_bernsteinPolynomial_mul`
- `intervalBernstein`, `intervalBernstein_def`, `intervalBernstein_apply`,
  `intervalBernstein_of_lt`, `sum_intervalBernstein`, `intervalBernstein_left`,
  `intervalBernstein_right`, `intervalBernstein_nonneg`, `intervalBernstein_pos`,
  `continuous_intervalBernstein`, `intervalBernsteinApprox`, `intervalBernsteinApprox_def`,
  `intervalBernsteinApprox_zero`, `intervalBernsteinApprox_apply`, `intervalBernsteinApprox_succ`,
  `intervalBernsteinApprox_const`, `intervalBernsteinApprox_left`, `intervalBernsteinApprox_right`,
  `integral_intervalBernstein`, `integral_intervalBernsteinApprox_zero`,
  `integral_intervalBernsteinApprox`, `integral_intervalBernsteinApprox_succ`,
  `integral_intervalBernsteinApprox_one`, `tendstoUniformlyOn_intervalBernsteinApprox`
-/

@[expose] public section

namespace Polynomial

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.Polynomial

section BernsteinInt

variable (R : Type*) [CommRing R]

/-- Integer-indexed Bernstein basis polynomial $B_k^n(X) \in R[X]$, zero for $k < 0$ or $k > n$.
-/
noncomputable def bernsteinInt (n : ℕ) (k : ℤ) : R[X] :=
  if 0 ≤ k then bernsteinPolynomial R n k.toNat else 0

/-- Definitional unfolding of `Polynomial.bernsteinInt`. -/
lemma bernsteinInt_def (n : ℕ) (k : ℤ) :
    bernsteinInt R n k = if 0 ≤ k then bernsteinPolynomial R n k.toNat else 0 := rfl

/-- On nonnegative integer indices, `bernsteinInt` agrees with `bernsteinPolynomial`. -/
@[simp, grind =]
theorem bernsteinInt_natCast (n k : ℕ) :
    bernsteinInt R n (k : ℤ) = bernsteinPolynomial R n k := by simp [bernsteinInt_def]

/-- At index $0$, `bernsteinInt R n 0` equals `bernsteinPolynomial R n 0`. -/
@[simp, grind =]
theorem bernsteinInt_zero_right (n : ℕ) :
    bernsteinInt R n 0 = bernsteinPolynomial R n 0 := bernsteinInt_natCast R n 0

/-- For negative integer indices $k < 0$, `bernsteinInt R n k` vanishes. -/
@[simp, grind =]
theorem bernsteinInt_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : bernsteinInt R n k = 0 := by
  simp [bernsteinInt_def, hk.not_ge]

/-- For indices $k > n$, `bernsteinInt R n k` vanishes. -/
@[simp, grind =]
theorem bernsteinInt_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : bernsteinInt R n k = 0 := by
  rw [bernsteinInt_def]
  split_ifs with h0
  · exact bernsteinPolynomial.eq_zero_of_lt R (by omega)
  · rfl

/-- For $k \ge 0$, `bernsteinInt R n k = bernsteinPolynomial R n k.toNat`. -/
theorem bernsteinInt_apply (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    bernsteinInt R n k = bernsteinPolynomial R n k.toNat := by simp [bernsteinInt_def, hk]

/-- At degree $0$ and index $0$, $B_0^0(X) = 1$. -/
theorem bernsteinInt_zero_zero : bernsteinInt R 0 0 = 1 := by simp [bernsteinPolynomial]

/-- Non-triviality witness: over any nontrivial ring $R$, $B_0^0(X) \ne 0$. -/
theorem bernsteinInt_zero_zero_ne_zero [Nontrivial R] : bernsteinInt R 0 0 ≠ 0 := by
  rw [bernsteinInt_zero_zero]; exact one_ne_zero

/-- Pascal recurrence for `bernsteinInt` from degree $n$ to $n + 1$. -/
theorem bernsteinInt_succ (n : ℕ) (k : ℤ) :
    bernsteinInt R (n + 1) k = (1 - X) * bernsteinInt R n k + X * bernsteinInt R n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk, (by omega : k - 1 < 0)]
  · simp only [bernsteinInt_zero_right, show (0 : ℤ) - 1 = -1 by norm_num,
      bernsteinInt_of_neg R n (by omega : (-1 : ℤ) < 0), mul_zero, add_zero, bernsteinPolynomial,
      Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, pow_succ']
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, bernsteinInt_natCast,
      bernsteinInt_natCast, bernsteinInt_natCast]
    rcases lt_trichotomy m n with hm | rfl | hm
    · simp only [bernsteinPolynomial, Nat.choose_succ_succ', Nat.cast_add,
        Nat.succ_sub_succ_eq_sub]
      rw [(by omega : n - m = (n - (m + 1)) + 1), pow_succ' (1 - X), pow_succ' X m]; ring
    · simp [bernsteinPolynomial, pow_succ']
    · simp [bernsteinPolynomial.eq_zero_of_lt R, (by omega : n + 1 < m + 1),
        (by omega : n < m + 1), (by omega : n < m)]

/-- Pascal recurrence for `bernsteinInt` at any $n \ge 1$ and $k \in \mathbb{Z}$. -/
theorem bernsteinInt_eq_pascal {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    bernsteinInt R n k =
      (1 - X) * bernsteinInt R (n - 1) k + X * bernsteinInt R (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using bernsteinInt_succ R m k

/-- Uniform derivative formula for `bernsteinInt` across $n \in \mathbb{N}, k \in \mathbb{Z}$. -/
theorem derivative_bernsteinInt (n : ℕ) (k : ℤ) :
    (bernsteinInt R n k).derivative =
      (n : R[X]) * (bernsteinInt R (n - 1) (k - 1) - bernsteinInt R (n - 1) k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk, (by omega : k - 1 < 0)]
  · simp only [bernsteinInt_zero_right, show (0 : ℤ) - 1 = -1 by norm_num,
      bernsteinInt_of_neg R (n - 1) (by omega : (-1 : ℤ) < 0), zero_sub, mul_neg]
    simpa [neg_mul] using bernsteinPolynomial.derivative_zero R n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, bernsteinInt_natCast,
      bernsteinInt_natCast, bernsteinInt_natCast]
    exact bernsteinPolynomial.derivative_succ R n m

end BernsteinInt

section SymmetryAndAlgebra

/-- Nonnegativity of `bernsteinPolynomial ℝ n k` evaluated on $[0, 1]$. -/
theorem bernsteinPolynomial_eval_nonneg {n k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
  bernstein_nonneg (n := n) (ν := k) (x := ⟨x, hx0, hx1⟩)

/-- Strict interior positivity of `bernsteinPolynomial ℝ n k` on $(0, 1)$ when $k \le n$. -/
theorem bernsteinPolynomial_eval_pos {n k : ℕ} (hkn : k ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) : 0 < (bernsteinPolynomial ℝ n k).eval x := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  have hch : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  positivity

/-- Reflection symmetry $b_{n, n - k}(1 - x) = b_{n, k}(x)$ for $k \le n$ over $R$. -/
theorem bernsteinPolynomial_eval_one_sub {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n)
    (x : R) :
    (bernsteinPolynomial R n (n - k)).eval (1 - x) = (bernsteinPolynomial R n k).eval x := by
  simpa [eval_comp] using (congrArg (eval x) (bernsteinPolynomial.flip' R n k hkn)).symm

/-- Ring-level Bernstein basis product identity over any commutative ring $R$. -/
theorem choose_add_nsmul_bernsteinPolynomial_mul {R : Type*} [CommRing R] (n m i j : ℕ) :
    (n + m).choose (i + j) • (bernsteinPolynomial R n i * bernsteinPolynomial R m j) =
      (n.choose i * m.choose j) • bernsteinPolynomial R (n + m) (i + j) := by
  by_cases hi : i ≤ n
  · by_cases hj : j ≤ m
    · simp only [bernsteinPolynomial, nsmul_eq_mul, Nat.cast_mul]
      have hX : (X : R[X]) ^ i * X ^ j = X ^ (i + j) := (pow_add X i j).symm
      have h1X : (1 - (X : R[X])) ^ (n - i) * (1 - X) ^ (m - j) =
          (1 - X) ^ (n + m - (i + j)) := by
        rw [← pow_add, (by omega : (n - i) + (m - j) = n + m - (i + j))]
      rw [show ((n.choose i : R[X]) * X ^ i * (1 - X) ^ (n - i)) *
            ((m.choose j : R[X]) * X ^ j * (1 - X) ^ (m - j)) =
          (n.choose i : R[X]) * (m.choose j : R[X]) * (X ^ i * X ^ j) *
            ((1 - X) ^ (n - i) * (1 - X) ^ (m - j)) by ring, hX, h1X]
      ring
    · rw [bernsteinPolynomial.eq_zero_of_lt R (Nat.lt_of_not_ge hj),
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]; simp
  · rw [bernsteinPolynomial.eq_zero_of_lt R (Nat.lt_of_not_ge hi),
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]; simp

/-- Field-level Bernstein basis product formula over `[Field K] [CharZero K]` for $i \le n$,
$j \le m$. -/
theorem bernsteinPolynomial_mul {K : Type*} [Field K] [CharZero K] {n m i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ m) :
    bernsteinPolynomial K n i * bernsteinPolynomial K m j =
      C ((n.choose i * m.choose j : K) / ((n + m).choose (i + j) : K)) *
        bernsteinPolynomial K (n + m) (i + j) := by
  have hne : ((n + m).choose (i + j) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (add_le_add hi hj)).ne'
  have hring := choose_add_nsmul_bernsteinPolynomial_mul (R := K) n m i j
  simp only [nsmul_eq_mul, Nat.cast_mul, ← map_natCast C] at hring
  apply mul_left_cancel₀ (C_ne_zero.mpr hne)
  rw [hring, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hne]

/-- Left-$X$ absorption identity $(n + 1) X b_{n, k}(X) = (k + 1) b_{n + 1, k + 1}(X)$ over $R$. -/
theorem mul_X_bernsteinPolynomial (R : Type*) [CommRing R] (n k : ℕ) :
    (n + 1 : R[X]) * X * bernsteinPolynomial R n k =
      (k + 1 : R[X]) * bernsteinPolynomial R (n + 1) (k + 1) := by
  by_cases hkn : k ≤ n
  · simp only [bernsteinPolynomial, Nat.succ_sub_succ_eq_sub]
    have hchR : (((n + 1) * n.choose k : ℕ) : R[X]) =
        (((n + 1).choose (k + 1) * (k + 1) : ℕ) : R[X]) :=
      congrArg Nat.cast (Nat.add_one_mul_choose_eq n k)
    push_cast at hchR
    rw [show (n + 1 : R[X]) * X * ((n.choose k : R[X]) * X ^ k * (1 - X) ^ (n - k)) =
        ((n + 1 : R[X]) * (n.choose k : R[X])) * (X * X ^ k) * (1 - X) ^ (n - k) by ring,
      hchR, pow_succ']; ring
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [bernsteinPolynomial.eq_zero_of_lt R hlt,
      bernsteinPolynomial.eq_zero_of_lt R (Nat.succ_lt_succ hlt), mul_zero, mul_zero]

/-- Complement absorption $(n + 1)(1 - X) b_{n, k}(X) = (n + 1 - k) b_{n + 1, k}(X)$ for $k \le n$.
-/
theorem mul_one_sub_bernsteinPolynomial (R : Type*) [CommRing R] {n k : ℕ} (hkn : k ≤ n) :
    (n + 1 : R[X]) * (1 - X) * bernsteinPolynomial R n k =
      ((n + 1 - k : ℕ) : R[X]) * bernsteinPolynomial R (n + 1) k := by
  simp only [bernsteinPolynomial]
  have hchR : ((n.choose k * (n + 1) : ℕ) : R[X]) =
      (((n + 1).choose k * (n + 1 - k) : ℕ) : R[X]) :=
    congrArg Nat.cast (Nat.choose_mul_succ_eq n k)
  push_cast at hchR
  rw [show (n + 1 : R[X]) * (1 - X) * ((n.choose k : R[X]) * X ^ k * (1 - X) ^ (n - k)) =
      (n.choose k : R[X]) * (n + 1 : R[X]) * X ^ k * ((1 - X) * (1 - X) ^ (n - k)) by ring,
    hchR, ← pow_succ', ← show n + 1 - k = (n - k) + 1 by omega]; ring

/-- Degree elevation of $b_{r, k}(X)$ to degree $n \ge r$ over `[Field K] [CharZero K]`. -/
theorem bernsteinPolynomial_eq_sum_degree_elevation {K : Type*} [Field K] [CharZero K]
    {k r n : ℕ} (hkr : k ≤ r) (hrn : r ≤ n) :
    bernsteinPolynomial K r k =
      ∑ i ∈ Finset.Icc k (n - r + k),
        C ((r.choose k * (n - r).choose (i - k) : K) / (n.choose i : K)) *
          bernsteinPolynomial K n i := by
  have hsum : bernsteinPolynomial K r k =
      ∑ j ∈ Finset.range (n - r + 1),
        C ((r.choose k * (n - r).choose j : K) / (n.choose (k + j) : K)) *
          bernsteinPolynomial K n (k + j) := by
    rw [← mul_one (bernsteinPolynomial K r k),
      ← bernsteinPolynomial.sum (R := K) (n := n - r), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa [Nat.add_sub_of_le hrn] using
      bernsteinPolynomial_mul (K := K) hkr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [hsum]
  refine Finset.sum_bij (fun j _ ↦ k + j) (fun j hj ↦ Finset.mem_Icc.mpr
    ⟨Nat.le_add_right k j, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ?_) (fun j _ ↦ by rw [Nat.add_sub_cancel_left])
  rcases Finset.mem_Icc.mp hi with ⟨hki, hin⟩
  exact ⟨i - k, Finset.mem_range.mpr (by omega), by omega⟩

/-- Degree elevation of $\sum_{j=0}^{r} c_j b_{r, j}(X)$ to degree $n \ge r$ over $K$. -/
theorem sum_bernsteinPolynomial_degree_elevation {K : Type*} [Field K] [CharZero K]
    {r n : ℕ} (hrn : r ≤ n) (c : ℕ → K) :
    ∑ j ∈ Finset.range (r + 1), c j • bernsteinPolynomial K r j =
      ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (min r i + 1),
          c j * ((r.choose j * (n - r).choose (i - j) : K) / (n.choose i : K))) •
            bernsteinPolynomial K n i := by
  let term : ℕ → ℕ → K[X] := fun j i ↦
    (c j * ((r.choose j * (n - r).choose (i - j) : K) / (n.choose i : K))) •
      bernsteinPolynomial K n i
  have hleft : ∑ j ∈ Finset.range (r + 1), c j • bernsteinPolynomial K r j =
      ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (n + 1),
        (if j ≤ i then term j i else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [bernsteinPolynomial_eq_sum_degree_elevation (K := K) hjr hrn, Finset.smul_sum]
    have hcongr : ∑ i ∈ Finset.Icc j (n - r + j),
          c j • (C ((r.choose j * (n - r).choose (i - j) : K) / (n.choose i : K)) *
            bernsteinPolynomial K n i) = ∑ i ∈ Finset.Icc j (n - r + j), term j i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [term, Algebra.smul_def, C_eq_algebraMap, map_mul, mul_assoc]
    rw [hcongr, ← Finset.sum_filter (fun i ↦ j ≤ i) (term j)]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
    · rcases Finset.mem_Icc.mp hi with ⟨hji, hin⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hji⟩
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hnot
      simp [term, Nat.choose_eq_zero_of_lt (by omega : n - r < i - j)]
  rw [hleft, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hir : Finset.range (min r i + 1) = (Finset.range (r + 1)).filter (fun j ↦ j ≤ i) := by
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hir, Finset.sum_smul]

/-- Pointwise evaluation form of degree elevation for Bernstein linear combinations. -/
theorem eval_sum_bernsteinPolynomial_degree_elevation {K : Type*} [Field K] [CharZero K]
    {r n : ℕ} (hrn : r ≤ n) (c : ℕ → K) (x : K) :
    ∑ j ∈ Finset.range (r + 1), c j * (bernsteinPolynomial K r j).eval x =
      ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (min r i + 1),
          c j * ((r.choose j * (n - r).choose (i - j) : K) / (n.choose i : K))) *
            (bernsteinPolynomial K n i).eval x := by
  have h := congrArg (eval x) (sum_bernsteinPolynomial_degree_elevation hrn c)
  simpa [eval_finsetSum, eval_smul, smul_eq_mul] using h

end SymmetryAndAlgebra

section Monotonicity

/-- Forward-difference derivative formula for `bernsteinOperator (n + 1) f`. -/
theorem derivative_bernsteinOperator_succ (n : ℕ) (f : ℝ → ℝ) :
    (bernsteinOperator (n + 1) f).derivative =
      ((n : ℝ[X]) + 1) * ∑ k ∈ Finset.range (n + 1),
        C (f (((k : ℝ) + 1) / ((n : ℝ) + 1)) - f ((k : ℝ) / ((n : ℝ) + 1))) *
          bernsteinPolynomial ℝ n k := by
  rw [bernsteinOperator_apply,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      C (f ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) * bernsteinPolynomial ℝ (n + 1) k),
    derivative_sum]
  have hterm : ∀ k : ℕ,
      (C (f ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) * bernsteinPolynomial ℝ (n + 1) k).derivative =
        ((n : ℝ[X]) + 1) *
          (C (f ((k : ℝ) / ((n : ℝ) + 1))) * bernsteinInt ℝ n ((k : ℤ) - 1) -
            C (f ((k : ℝ) / ((n : ℝ) + 1))) * bernsteinInt ℝ n (k : ℤ)) := fun k ↦ by
    rw [derivative_C_mul, ← bernsteinInt_natCast ℝ (n + 1) k, derivative_bernsteinInt]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have h1 :
      ∑ k ∈ Finset.range (n + 2),
          C (f ((k : ℝ) / ((n : ℝ) + 1))) * bernsteinInt ℝ n ((k : ℤ) - 1) =
        ∑ k ∈ Finset.range (n + 1),
          C (f (((k : ℝ) + 1) / ((n : ℝ) + 1))) * bernsteinPolynomial ℝ n k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, zero_sub,
      bernsteinInt_of_neg ℝ n (by omega : (-1 : ℤ) < 0), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_sub_cancel_right]
  have h2 :
      ∑ k ∈ Finset.range (n + 2),
          C (f ((k : ℝ) / ((n : ℝ) + 1))) * bernsteinInt ℝ n (k : ℤ) =
        ∑ k ∈ Finset.range (n + 1),
          C (f ((k : ℝ) / ((n : ℝ) + 1))) * bernsteinPolynomial ℝ n k := by
    rw [Finset.sum_range_succ,
      bernsteinInt_of_gt ℝ (by omega : (n : ℤ) < ((n + 1 : ℕ) : ℤ)), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [bernsteinInt_natCast]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, C_sub]

/-- Nonnegativity of `(bernsteinOperator n f).derivative` on $[0, 1]$ for monotone $f$. -/
theorem derivative_eval_bernsteinOperator_nonneg {n : ℕ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ (bernsteinOperator n f).derivative.eval x := by
  cases n with
  | zero => rw [bernsteinOperator_zero_degree, derivative_C, eval_zero]
  | succ m =>
    rw [derivative_bernsteinOperator_succ, eval_mul, eval_add, eval_natCast, eval_one,
      eval_finsetSum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hk0 : (k : ℝ) / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hm1.le, (div_le_one hm1).mpr (by exact_mod_cast by omega)⟩
    have hk1 : ((k : ℝ) + 1) / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm1).mpr (by exact_mod_cast by omega)⟩
    rw [eval_mul, eval_C]
    exact mul_nonneg (sub_nonneg.mpr (hf hk0 hk1 (div_le_div_of_nonneg_right (by linarith) hm1.le)))
      (bernsteinPolynomial_eval_nonneg hx.1 hx.2)

/-- Monotonicity preservation: `MonotoneOn` of $f$ on $[0, 1]$ passes to `bernsteinOperator n f`. -/
theorem monotoneOn_eval_bernsteinOperator {n : ℕ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc 0 1)) :
    MonotoneOn (fun x ↦ (bernsteinOperator n f).eval x) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (bernsteinOperator n f).continuous.continuousOn
    (bernsteinOperator n f).differentiableOn fun x hx ↦ ?_
  rw [(bernsteinOperator n f).deriv]
  exact derivative_eval_bernsteinOperator_nonneg hf (interior_subset hx)

end Monotonicity

section Integrals

/-- Unit-interval integral $\int_0^1 b_{n, k}(x)\,\mathrm{d}x = \frac{1}{n + 1}$ for $k \le n$. -/
theorem integral_eval_bernsteinPolynomial (n k : ℕ) (hkn : k ≤ n) :
    ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval x = 1 / ((n : ℝ) + 1) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hstep : ∀ j < n, ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n j).eval x =
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n (j + 1)).eval x := fun j hj ↦ by
    let p := bernsteinPolynomial ℝ (n + 1) (j + 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ p.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1)
    have hderiv : ∀ x, p.derivative.eval x = ((n : ℝ) + 1) *
        ((bernsteinPolynomial ℝ n j).eval x - (bernsteinPolynomial ℝ n (j + 1)).eval x) :=
      fun x ↦ by simp [p, bernsteinPolynomial.derivative_succ]
    simp_rw [hderiv, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((bernsteinPolynomial ℝ n j).continuous.intervalIntegrable 0 1)
        ((bernsteinPolynomial ℝ n (j + 1)).continuous.intervalIntegrable 0 1)] at hftc
    dsimp only [p] at hftc
    rw [bernsteinPolynomial.eval_at_1, bernsteinPolynomial.eval_at_0,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_zero] at hftc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hftc).resolve_left hn1)
  have htop :
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n n).eval x = 1 / ((n : ℝ) + 1) := by
    let p := bernsteinPolynomial ℝ (n + 1) (n + 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ p.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1)
    have hderiv : ∀ x, p.derivative.eval x =
        ((n : ℝ) + 1) * (bernsteinPolynomial ℝ n n).eval x := fun x ↦ by
      simp [p, bernsteinPolynomial.derivative_succ,
        bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
    simp_rw [hderiv, intervalIntegral.integral_const_mul] at hftc
    dsimp only [p] at hftc
    rw [bernsteinPolynomial.eval_at_1, bernsteinPolynomial.eval_at_0,
      ite_eq_left rfl, ite_eq_right (by omega), sub_zero] at hftc
    exact (eq_div_iff hn1).mpr (by rw [mul_comm]; exact hftc)
  have hall : ∀ d ≤ n,
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n (n - d)).eval x = 1 / ((n : ℝ) + 1) := by
    intro d hd
    induction d with
    | zero => simpa using htop
    | succ d ih =>
      rw [hstep (n - (d + 1)) (by omega), (by omega : n - (d + 1) + 1 = n - d)]; exact ih (by omega)
  simpa [Nat.sub_sub_self hkn] using hall (n - k) (Nat.sub_le n k)

/-- Exact unit-interval inner product of $b_{n, k}$ and $b_{m, j}$ for $k \le n, j \le m$. -/
theorem integral_eval_bernsteinPolynomial_mul {n m k j : ℕ} (hkn : k ≤ n) (hjm : j ≤ m) :
    ∫ x in (0 : ℝ)..1,
        (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ m j).eval x =
      (n.choose k * m.choose j : ℝ) / (((n + m : ℝ) + 1) * ((n + m).choose (k + j) : ℝ)) := by
  have hmul : ∀ x : ℝ,
      (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ m j).eval x =
      ((n.choose k * m.choose j : ℝ) / ((n + m).choose (k + j) : ℝ)) *
        (bernsteinPolynomial ℝ (n + m) (k + j)).eval x := fun x ↦ by
    rw [← eval_mul, bernsteinPolynomial_mul hkn hjm, eval_mul, eval_C]
  simp_rw [hmul, intervalIntegral.integral_const_mul,
    integral_eval_bernsteinPolynomial (n + m) (k + j) (add_le_add hkn hjm)]
  push_cast
  rw [div_mul_div_comm, mul_one, mul_comm ((n + m : ℝ) + 1)]

/-- Positivity of $\int_0^1 b_{n, k}(x) b_{m, j}(x)\,\mathrm{d}x$ for $k \le n, j \le m$. -/
theorem integral_eval_bernsteinPolynomial_mul_pos {n m k j : ℕ} (hkn : k ≤ n) (hjm : j ≤ m) :
    0 < ∫ x in (0 : ℝ)..1,
      (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ m j).eval x := by
  rw [integral_eval_bernsteinPolynomial_mul hkn hjm]
  have h1 : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have h2 : (0 : ℝ) < m.choose j := Nat.cast_pos.mpr (Nat.choose_pos hjm)
  have h3 : (0 : ℝ) < (n + m).choose (k + j) :=
    Nat.cast_pos.mpr (Nat.choose_pos (add_le_add hkn hjm))
  positivity

/-- Non-orthogonality witness: $\int_0^1 b_{1, 0}(x)\,b_{1, 1}(x)\,\mathrm{d}x = \frac{1}{6}$. -/
theorem integral_eval_bernsteinPolynomial_one_zero_mul_one_one :
    ∫ x in (0 : ℝ)..1,
      (bernsteinPolynomial ℝ 1 0).eval x * (bernsteinPolynomial ℝ 1 1).eval x = 1 / 6 := by
  rw [integral_eval_bernsteinPolynomial_mul (by norm_num) (by norm_num)]; norm_num

private lemma rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_eq
    (n k : ℕ) (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ α * (1 - x) ^ β * (bernsteinPolynomial ℝ n k).eval x =
      (n.choose k : ℝ) *
        (x ^ (((k : ℝ) + α + 1) - 1) * (1 - x) ^ ((((n - k : ℕ) : ℝ) + β + 1) - 1)) := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  rw [add_sub_cancel_right, add_sub_cancel_right, ← Real.rpow_natCast x k,
    ← Real.rpow_natCast (1 - x) (n - k), Real.rpow_add hx.1, Real.rpow_add (sub_pos.mpr hx.2)]
  ring

/-- Interval integrability of $x^\alpha (1 - x)^\beta b_{n, k}(x)$ on $[0, 1]$. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial
    {n k : ℕ} {α β : ℝ} (hα : -1 < (k : ℝ) + α) (hβ : -1 < ((n - k : ℕ) : ℝ) + β) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ α * (1 - x) ^ β * (bernsteinPolynomial ℝ n k).eval x)
      volume 0 1 := by
  have hbase := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
    (by linarith : (0 : ℝ) < k + α + 1)
    (by linarith : (0 : ℝ) < ((n - k : ℕ) : ℝ) + β + 1) (u := 0) (v := 1)).const_mul
    (n.choose k : ℝ)
  refine hbase.congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_le zero_le_one] at hx
  exact (rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_eq n k α β hx).symm

/-- Jacobi-weighted Beta integral of $b_{n, k}$ on $[0, 1]$ in terms of `ProbabilityTheory.beta`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial
    {n k : ℕ} {α β : ℝ} (hα : -1 < (k : ℝ) + α) (hβ : -1 < ((n - k : ℕ) : ℝ) + β) :
    ∫ x in (0 : ℝ)..1, x ^ α * (1 - x) ^ β * (bernsteinPolynomial ℝ n k).eval x =
      (n.choose k : ℝ) *
        ProbabilityTheory.beta ((k : ℝ) + α + 1) (((n - k : ℕ) : ℝ) + β + 1) := by
  have ha : (0 : ℝ) < (k : ℝ) + α + 1 := by linarith
  have hb : (0 : ℝ) < ((n - k : ℕ) : ℝ) + β + 1 := by linarith
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦
      rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_eq n k α β hx),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, TauCeti.integral_rpow_mul_one_sub_rpow ha hb]

/-- Gamma-quotient form of the Jacobi-weighted Bernstein integral on $[0, 1]$ for $k \le n$. -/
theorem integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_eq_gamma
    {n k : ℕ} (hkn : k ≤ n) {α β : ℝ}
    (hα : -1 < (k : ℝ) + α) (hβ : -1 < ((n - k : ℕ) : ℝ) + β) :
    ∫ x in (0 : ℝ)..1, x ^ α * (1 - x) ^ β * (bernsteinPolynomial ℝ n k).eval x =
      (n.choose k : ℝ) *
        (Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma (((n - k : ℕ) : ℝ) + β + 1) /
          Real.Gamma ((n : ℝ) + α + β + 2)) := by
  rw [integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial hα hβ,
    ProbabilityTheory.beta, Nat.cast_sub hkn]
  congr 3; ring

/-- Positivity of the Jacobi-weighted Bernstein integral on $[0, 1]$ for $k \le n$. -/
theorem integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_pos
    {n k : ℕ} (hkn : k ≤ n) {α β : ℝ}
    (hα : -1 < (k : ℝ) + α) (hβ : -1 < ((n - k : ℕ) : ℝ) + β) :
    0 < ∫ x in (0 : ℝ)..1, x ^ α * (1 - x) ^ β * (bernsteinPolynomial ℝ n k).eval x := by
  rw [integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial hα hβ]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn))
    (ProbabilityTheory.beta_pos (by linarith) (by linarith))

/-- Interval integrability of $x^{1/2}(1 - x)^{1/2} g(x)$ for continuous $g$ on $[0, 1]$. -/
theorem intervalIntegrable_rpow_half_mul_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) * g x) volume 0 1 := by
  have hw : Continuous fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num))
  exact (hw.continuousOn.mul hg).intervalIntegrable_of_Icc zero_le_one

/-- Semicircle-weighted product integral of $b_{n, r}$ and $b_{m, k}$ on $[0, 1]$. -/
theorem integral_rpow_half_mul_eval_bernsteinPolynomial_mul
    {n m r k : ℕ} (hrn : r ≤ n) (hkm : k ≤ m) :
    ∫ x in (0 : ℝ)..1, x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) *
        (bernsteinPolynomial ℝ n r).eval x * (bernsteinPolynomial ℝ m k).eval x =
      (n.choose r * m.choose k : ℝ) *
        ProbabilityTheory.beta ((r : ℝ) + k + 3 / 2) (((n + m - r - k : ℕ) : ℝ) + 3 / 2) := by
  have hrew : ∀ x : ℝ, x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) *
        (bernsteinPolynomial ℝ n r).eval x * (bernsteinPolynomial ℝ m k).eval x =
      ((n.choose r * m.choose k : ℝ) / ((n + m).choose (r + k) : ℝ)) *
        (x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) *
          (bernsteinPolynomial ℝ (n + m) (r + k)).eval x) := fun x ↦ by
    have hm : (bernsteinPolynomial ℝ n r).eval x * (bernsteinPolynomial ℝ m k).eval x =
        ((n.choose r * m.choose k : ℝ) / ((n + m).choose (r + k) : ℝ)) *
          (bernsteinPolynomial ℝ (n + m) (r + k)).eval x := by
      rw [← eval_mul, bernsteinPolynomial_mul hrn hkm, eval_mul, eval_C]
    rw [mul_assoc (x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ)), hm]; ring
  have hne : ((n + m).choose (r + k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (add_le_add hrn hkm)).ne'
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  rw [integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) (n + m - (r + k))]),
    show ((r + k : ℕ) : ℝ) + 1 / 2 + 1 = (r : ℝ) + k + 3 / 2 by push_cast; ring,
    show (((n + m - (r + k) : ℕ) : ℝ) + 1 / 2 + 1) =
      (((n + m - r - k : ℕ) : ℝ) + 3 / 2) by rw [Nat.sub_add_eq]; ring]
  field_simp [hne]

end Integrals

section IntervalOperator

/-- Interval-rescaled degree-$m$ Bernstein basis function $b_{m, \nu}^{[a, b]}(x)$ on $[a, b]$. -/
noncomputable def intervalBernstein (a b : ℝ) (m ν : ℕ) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ m ν).eval ((x - a) / (b - a))

/-- Definitional unfolding of `Polynomial.intervalBernstein`. -/
lemma intervalBernstein_def (a b : ℝ) (m ν : ℕ) (x : ℝ) :
    intervalBernstein a b m ν x = (bernsteinPolynomial ℝ m ν).eval ((x - a) / (b - a)) := rfl

/-- Closed-form ratio expansion of `intervalBernstein a b m ν x` when $a < b$. -/
theorem intervalBernstein_apply {a b : ℝ} (hab : a < b) (m ν : ℕ) (x : ℝ) :
    intervalBernstein a b m ν x =
      (m.choose ν : ℝ) * (x - a) ^ ν * (b - x) ^ (m - ν) / (b - a) ^ m := by
  by_cases hν : ν ≤ m
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have h1 : 1 - (x - a) / (b - a) = (b - x) / (b - a) := by field_simp [hba]; ring
    simp only [intervalBernstein_def, bernsteinPolynomial, eval_mul, eval_natCast, eval_pow,
      eval_sub, eval_one, eval_X, h1, div_pow]
    have hpow : (b - a) ^ ν * (b - a) ^ (m - ν) = (b - a) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hν]
    field_simp [hba]; rw [← hpow]; ring
  · have hlt : m < ν := Nat.lt_of_not_ge hν
    simp [intervalBernstein_def, bernsteinPolynomial.eq_zero_of_lt ℝ hlt,
      Nat.choose_eq_zero_of_lt hlt]

/-- Out-of-range vanishing of `intervalBernstein a b m ν x` when $m < \nu$. -/
@[simp, grind =]
theorem intervalBernstein_of_lt {a b : ℝ} {m ν : ℕ} (h : m < ν) (x : ℝ) :
    intervalBernstein a b m ν x = 0 := by
  simp [intervalBernstein_def, bernsteinPolynomial.eq_zero_of_lt ℝ h]

/-- Partition-of-unity identity $\sum_{\nu = 0}^m b_{m, \nu}^{[a, b]}(x) = 1$. -/
theorem sum_intervalBernstein (a b : ℝ) (m : ℕ) (x : ℝ) :
    ∑ ν ∈ Finset.range (m + 1), intervalBernstein a b m ν x = 1 := by
  simp_rw [intervalBernstein_def, ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- Left-endpoint value of `intervalBernstein a b m ν`. -/
@[simp, grind =]
theorem intervalBernstein_left (a b : ℝ) (m ν : ℕ) :
    intervalBernstein a b m ν a = if ν = 0 then 1 else 0 := by
  simp [intervalBernstein_def, bernsteinPolynomial.eval_at_0]

/-- Right-endpoint value of `intervalBernstein a b m ν` when $a < b$. -/
@[simp, grind =]
theorem intervalBernstein_right {a b : ℝ} (hab : a < b) (m ν : ℕ) :
    intervalBernstein a b m ν b = if ν = m then 1 else 0 := by
  have hba : (b - a) / (b - a) = 1 := div_self (sub_ne_zero.mpr hab.ne')
  simp [intervalBernstein_def, hba, bernsteinPolynomial.eval_at_1]

/-- Nonnegativity of `intervalBernstein a b m ν x` on $[a, b]$ when $a < b$. -/
theorem intervalBernstein_nonneg {a b : ℝ} (hab : a < b) (m ν : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : 0 ≤ intervalBernstein a b m ν x :=
  bernsteinPolynomial_eval_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le)
    ((div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a))

/-- Strict positivity of `intervalBernstein a b m ν x` on $(a, b)$ when $a < b$ and $\nu \le m$. -/
theorem intervalBernstein_pos {a b : ℝ} (hab : a < b) {m ν : ℕ} (hν : ν ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) : 0 < intervalBernstein a b m ν x :=
  bernsteinPolynomial_eval_pos hν (div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab))
    ((div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right hx.2 a))

/-- Continuity of `intervalBernstein a b m ν` everywhere on $\mathbb{R}$. -/
theorem continuous_intervalBernstein (a b : ℝ) (m ν : ℕ) :
    Continuous (intervalBernstein a b m ν) :=
  (bernsteinPolynomial ℝ m ν).continuous.comp ((continuous_id.sub continuous_const).div_const _)

/-- Interval Bernstein approximation operator $\mathcal{B}_m^{[a, b]} f$ on $[a, b]$. -/
noncomputable def intervalBernsteinApprox (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (bernsteinOperator m (fun t ↦ f (a + t * (b - a)))).eval ((x - a) / (b - a))

/-- Definitional unfolding of `Polynomial.intervalBernsteinApprox`. -/
lemma intervalBernsteinApprox_def (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b m f x =
      (bernsteinOperator m (fun t ↦ f (a + t * (b - a)))).eval ((x - a) / (b - a)) := rfl

/-- At degree $m = 0$, `intervalBernsteinApprox a b 0 f x` reduces to $f(a)$. -/
@[simp, grind =]
theorem intervalBernsteinApprox_zero (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b 0 f x = f a := by
  simp [intervalBernsteinApprox_def, bernsteinOperator_zero_degree]

/-- General nodal expansion of `intervalBernsteinApprox a b m f x` with explicit $m = 0$ guard. -/
theorem intervalBernsteinApprox_apply (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b m f x =
      ∑ ν ∈ Finset.range (m + 1),
        f (if m = 0 then a else a + (ν : ℝ) / m * (b - a)) * intervalBernstein a b m ν x := by
  rw [intervalBernsteinApprox_def, eval_bernsteinOperator,
    Fin.sum_univ_eq_sum_range (fun ν : ℕ ↦
      f (a + ((ν : ℝ) / m) * (b - a)) * (bernsteinPolynomial ℝ m ν).eval ((x - a) / (b - a)))]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hm : m = 0 <;> simp [hm, intervalBernstein_def]

/-- Nodal expansion of `intervalBernsteinApprox a b (m + 1) f x` at positive degrees. -/
theorem intervalBernsteinApprox_succ (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b (m + 1) f x =
      ∑ ν ∈ Finset.range (m + 2),
        f (a + (ν : ℝ) / ((m : ℝ) + 1) * (b - a)) * intervalBernstein a b (m + 1) ν x := by
  simpa using intervalBernsteinApprox_apply a b (m + 1) f x

/-- Constant-function reproduction for `intervalBernsteinApprox`. -/
@[simp]
theorem intervalBernsteinApprox_const (a b : ℝ) (m : ℕ) (c x : ℝ) :
    intervalBernsteinApprox a b m (fun _ ↦ c) x = c := by
  simp [intervalBernsteinApprox_def, bernsteinOperator_const]

/-- Left-endpoint interpolation `intervalBernsteinApprox a b m f a = f a`. -/
@[simp, grind =]
theorem intervalBernsteinApprox_left (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    intervalBernsteinApprox a b m f a = f a := by
  simp [intervalBernsteinApprox_def, eval_zero_bernsteinOperator]

/-- Right-endpoint interpolation `intervalBernsteinApprox a b m f b = f b` ($a < b, m \ne 0$). -/
@[simp, grind =]
theorem intervalBernsteinApprox_right {a b : ℝ} (hab : a < b) {m : ℕ} (hm : m ≠ 0)
    (f : ℝ → ℝ) : intervalBernsteinApprox a b m f b = f b := by
  have hba : (b - a) / (b - a) = 1 := div_self (sub_ne_zero.mpr hab.ne')
  simp [intervalBernsteinApprox_def, hba, eval_one_bernsteinOperator hm]

/-- Exact quadrature $\int_a^b b_{m, \nu}^{[a, b]}(x)\,\mathrm{d}x = \frac{b - a}{m + 1}$. -/
theorem integral_intervalBernstein {a b : ℝ} (hab : a < b) {m ν : ℕ} (hν : ν ≤ m) :
    ∫ x in a..b, intervalBernstein a b m ν x = (b - a) / ((m : ℝ) + 1) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp_rw [intervalBernstein_def]
  rw [intervalIntegral.integral_comp_sub_right
      (fun y ↦ (bernsteinPolynomial ℝ m ν).eval (y / (b - a))) a, sub_self,
    intervalIntegral.integral_comp_div (fun u ↦ (bernsteinPolynomial ℝ m ν).eval u) hba,
    zero_div, div_self hba, smul_eq_mul, integral_eval_bernsteinPolynomial m ν hν, mul_one_div]

/-- Exact degree-$0$ quadrature of `intervalBernsteinApprox` on $[a, b]$. -/
theorem integral_intervalBernsteinApprox_zero (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x in a..b, intervalBernsteinApprox a b 0 f x = (b - a) * f a := by simp

/-- Equal-weight Bernstein quadrature rule on $[a, b]$ for $a < b$ and all $m \in \mathbb{N}$. -/
theorem integral_intervalBernsteinApprox {a b : ℝ} (hab : a < b) (m : ℕ) (f : ℝ → ℝ) :
    ∫ x in a..b, intervalBernsteinApprox a b m f x =
      (b - a) / ((m : ℝ) + 1) *
        ∑ ν ∈ Finset.range (m + 1), f (if m = 0 then a else a + (ν : ℝ) / m * (b - a)) := by
  simp_rw [intervalBernsteinApprox_apply]
  have hint : ∀ ν ∈ Finset.range (m + 1), IntervalIntegrable (fun x : ℝ ↦
      f (if m = 0 then a else a + (ν : ℝ) / m * (b - a)) * intervalBernstein a b m ν x)
      volume a b := fun ν _ ↦
    (continuous_const.mul (continuous_intervalBernstein a b m ν)).intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_intervalBernstein hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)), mul_comm]

/-- Equal-weight Bernstein quadrature rule on $[a, b]$ at positive degree $m + 1$. -/
theorem integral_intervalBernsteinApprox_succ {a b : ℝ} (hab : a < b) (m : ℕ)
    (f : ℝ → ℝ) :
    ∫ x in a..b, intervalBernsteinApprox a b (m + 1) f x =
      (b - a) / ((m : ℝ) + 2) *
        ∑ ν ∈ Finset.range (m + 2), f (a + (ν : ℝ) / ((m : ℝ) + 1) * (b - a)) := by
  have h := integral_intervalBernsteinApprox hab (m + 1) f
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_succ] at h
  rwa [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at h

/-- Trapezoidal-rule specialization of `intervalBernsteinApprox` quadrature at $m = 1$. -/
theorem integral_intervalBernsteinApprox_one {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x in a..b, intervalBernsteinApprox a b 1 f x = (b - a) / 2 * (f a + f b) := by
  rw [integral_intervalBernsteinApprox hab 1]
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Finset.sum_range_succ, Nat.cast_zero,
    zero_mul, add_zero, div_one, one_mul, add_sub_cancel]
  norm_num

/-- Uniform Weierstrass convergence of `intervalBernsteinApprox a b n f` to $f$ on $[a, b]$. -/
theorem tendstoUniformlyOn_intervalBernsteinApprox {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    TendstoUniformlyOn (fun n ↦ intervalBernsteinApprox a b n f) f atTop (Set.Icc a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t ↦ f (a + t * (b - a))
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    hf.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun t ht ↦
      ⟨by nlinarith [ht.1, hba], by nlinarith [ht.2, hba]⟩
  let g : C(unitInterval, ℝ) :=
    ⟨fun t : unitInterval ↦ φ t,
      hφ_cont.comp_continuous continuous_subtypeVal Subtype.prop⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform g) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  let t : unitInterval := ⟨(x - a) / (b - a), div_nonneg (sub_nonneg.mpr hx.1) hba.le,
    (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have hpt : a + (t : ℝ) * (b - a) = x := by
    dsimp [t]; rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  have happ : intervalBernsteinApprox a b n f x = bernsteinApproximation n g t := by
    rw [intervalBernsteinApprox_def,
      ← toContinuousMapOn_bernsteinOperator_eq_bernsteinApproximation n hφ_cont]; rfl
  rw [congrArg f hpt.symm, happ, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist t).trans_lt (hN n hn)

end IntervalOperator

end Polynomial
