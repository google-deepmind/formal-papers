module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange

/-!
# Chebyshev–Bernstein Coefficient Inequalities on the Unit Interval

This module establishes the sharp upper bound of Defant, Mastyło, and Pérez (2019) for the
individual Bernstein coefficients of a complex-valued univariate polynomial of degree at most $d$
in terms of its supremum norm on $[0, 1]$, together with the binomial identity expressing
$\binom{2d}{2m}$ as a positive sum of powers of $4$ and a quadratic Chebyshev sharpness witness.

## Main declarations

- `Polynomial.bernsteinPolyEval`, `Polynomial.bernsteinPolyEval_def`,
  `Polynomial.bernsteinPolyEval_apply`,
  `Polynomial.bernsteinPolyEval_eq_sum_eval_bernsteinPolynomial`: evaluation of a degree-$d$
  complex Bernstein polynomial at a real point $t$ and its identification with Mathlib's
  `bernsteinPolynomial`.
- `Polynomial.choose_two_mul_eq_sum_four_pow`: binomial expansion
  $\binom{2d}{2m} = \sum_{j=0}^{\min(m, d - m)} 4^j \binom{d}{2j} \binom{d - 2j}{m - j}$.
- `Polynomial.bernstein_coeff_le_chebyshev_sup`: sharp coefficient bound
  $\binom{d}{m} \lVert b_m \rVert \le \binom{2d}{2m} M$ whenever
  $\sup_{t \in [0, 1]} \lVert \sum_{r=0}^d b_r \binom{d}{r} t^r (1 - t)^{d - r} \rVert \le M$.
- `Polynomial.bernstein_coeff_le_sum_chebyshev_sup`: equivalent form of the sharp bound written
  with the $4^j$-weighted binomial sum.
- `Polynomial.exists_bernstein_coeff_chebyshev_equality`: sharp equality witness for $d = 2$,
  $m = 1$, $b = (1, -3, 1)$, and $M = 1$.

## References

* Daniel M. Pellegrino, Anselmo Raposo Junior, *Subexponential Bohnenblust-Hille Inequalities on
  Finite Cyclic Groups*, arXiv:2608.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open Finset
open scoped Polynomial

section Definitions

/-- Evaluation at $t \in \mathbb{R}$ of the degree-$d$ Bernstein polynomial with complex
coefficients $b_0, \dots, b_d \in \mathbb{C}$, namely
$\sum_{r=0}^d b_r \binom{d}{r} t^r (1 - t)^{d - r}$. -/
noncomputable def bernsteinPolyEval (d : ℕ) (b : Fin (d + 1) → ℂ) (t : ℝ) : ℂ :=
  ∑ r : Fin (d + 1),
    b r * (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r)

/-- Definitional unfolding of `Polynomial.bernsteinPolyEval`. -/
theorem bernsteinPolyEval_def (d : ℕ) (b : Fin (d + 1) → ℂ) (t : ℝ) :
    bernsteinPolyEval d b t =
      ∑ r : Fin (d + 1),
        b r * (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r) := by
  unfold bernsteinPolyEval
  rfl

/-- Evaluation formula for `Polynomial.bernsteinPolyEval`. -/
theorem bernsteinPolyEval_apply (d : ℕ) (b : Fin (d + 1) → ℂ) (t : ℝ) :
    bernsteinPolyEval d b t =
      ∑ r : Fin (d + 1),
        b r * (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r) :=
  bernsteinPolyEval_def d b t

/-- Identification of `Polynomial.bernsteinPolyEval` with a complex linear combination of
Mathlib's `bernsteinPolynomial` basis polynomials evaluated at `(t : ℂ)`. -/
theorem bernsteinPolyEval_eq_sum_eval_bernsteinPolynomial (d : ℕ) (b : Fin (d + 1) → ℂ)
    (t : ℝ) :
    bernsteinPolyEval d b t =
      ∑ r : Fin (d + 1), b r * (_root_.bernsteinPolynomial ℂ d r).eval (t : ℂ) := by
  rw [bernsteinPolyEval_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [_root_.bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_natCast, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end Definitions

section BinomialIdentity

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi]

private lemma natDegree_one_add_X_le {R : Type*} [Semiring R] :
    (1 + X : R[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by simp [natDegree_X_le])

private lemma natDegree_one_sub_X_le {R : Type*} [Ring R] :
    (1 - X : R[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])

private lemma coeff_one_add_X_pow_nat (n k : ℕ) :
    ((1 + X : ℕ[X]) ^ n).coeff k = Nat.choose n k := by
  rw [add_pow, coeff_finset_sum]
  simp only [one_pow, one_mul]
  by_cases hk : k < n + 1
  · rw [sum_eq_single (n - k)]
    · have hsub : n - (n - k) = k := Nat.sub_sub_self (Nat.lt_succ_iff.mp hk)
      rw [hsub, mul_comm, coeff_natCast_mul, coeff_X_pow,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Nat.cast_id, mul_one,
        Nat.choose_symm (Nat.lt_succ_iff.mp hk)]
    · intro i hi hne
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [mul_comm, coeff_natCast_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
        mul_zero]
    · intro hmem
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k))) hmem
  · rw [Nat.choose_eq_zero_of_lt (by omega), sum_eq_zero]
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [mul_comm, coeff_natCast_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
      mul_zero]

private lemma coeff_one_add_X_sq_pow_nat (a n : ℕ) :
    ((1 + X ^ 2 : ℕ[X]) ^ a).coeff n = if Even n then Nat.choose a (n / 2) else 0 := by
  rw [add_pow, coeff_finset_sum]
  have hterm : ∀ i : ℕ, (1 ^ i * (X ^ 2) ^ (a - i) * (Nat.choose a i : ℕ[X])).coeff n =
      if 2 * (a - i) = n then Nat.choose a i else 0 := fun i ↦ by
    rw [one_pow, one_mul, ← pow_mul, mul_comm, coeff_natCast_mul, coeff_X_pow]
    by_cases h : n = 2 * (a - i)
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  split_ifs with hn
  · rcases hn with ⟨j, rfl⟩
    rw [show (j + j) / 2 = j by omega]
    by_cases hja : j ≤ a
    · rw [sum_eq_single (a - j)]
      · rw [Nat.sub_sub_self hja, ite_eq_left_iff.mpr (fun h ↦ absurd (by ring) h),
          Nat.choose_symm hja]
      · intro i hi hij
        have hi_le : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · intro hmem
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le a j))) hmem
    · rw [Nat.choose_eq_zero_of_lt (by omega), sum_eq_zero]
      intro i hi
      have hi_le : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [sum_eq_zero]
    intro i _
    by_cases h : 2 * (a - i) = n
    · exact False.elim (hn ⟨a - i, by omega⟩)
    · simp [h]

private lemma coeff_X_pow_mul_of_lt {R : Type*} [Semiring R] (p : R[X]) {k n : ℕ} (h : n < k) :
    (X ^ k * p).coeff n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => exact coeff_X_mul_zero _
    | succ n =>
      rw [coeff_X_mul]
      exact ih (by omega)

/-- Combinatorial identity expanding the central-type binomial coefficient $\binom{2d}{2m}$ as a
nonnegative sum of $4^j$-weighted products of binomial coefficients. -/
theorem choose_two_mul_eq_sum_four_pow (d m : ℕ) (hm : m ≤ d) :
    Nat.choose (2 * d) (2 * m) =
      ∑ j ∈ Finset.range (min m (d - m) + 1),
        4 ^ j * Nat.choose d (2 * j) * Nat.choose (d - 2 * j) (m - j) := by
  have hpoly : ((1 + X : ℕ[X]) ^ 2) ^ d = ((1 + X ^ 2) + 2 * X : ℕ[X]) ^ d := by
    congr 1; ring
  have hcoeff := congr_arg (fun P : ℕ[X] ↦ P.coeff (2 * m)) hpoly
  rw [← pow_mul, coeff_one_add_X_pow_nat, add_pow, coeff_finset_sum] at hcoeff
  rw [hcoeff]
  have hterm : ∀ i ∈ range (d + 1),
      ((1 + X ^ 2 : ℕ[X]) ^ i * (2 * X) ^ (d - i) * (Nat.choose d i : ℕ[X])).coeff (2 * m) =
        if d - i ≤ 2 * m ∧ Even (d - i) then
          2 ^ (d - i) * Nat.choose d i * Nat.choose i ((2 * m - (d - i)) / 2)
        else 0 := fun i _ ↦ by
    set k := d - i
    have hprod : ((1 + X ^ 2 : ℕ[X]) ^ i * (2 * X) ^ k * (Nat.choose d i : ℕ[X])) =
        C (2 ^ k * Nat.choose d i) * (X ^ k * (1 + X ^ 2) ^ i) := by
      have h2k : (2 * X : ℕ[X]) ^ k = C (2 ^ k) * X ^ k := by
        rw [mul_pow, show (2 : ℕ[X]) = C 2 from (C_eq_natCast 2).symm, ← C_pow]
      have hcd : (Nat.choose d i : ℕ[X]) = C (Nat.choose d i) := (C_eq_natCast _).symm
      rw [h2k, hcd, C_mul]
      ring
    rw [hprod, coeff_C_mul]
    by_cases hk_le : k ≤ 2 * m
    · conv_lhs => rw [show 2 * m = (2 * m - k) + k by omega, coeff_X_pow_mul,
        coeff_one_add_X_sq_pow_nat]
      have hev : Even (2 * m - k) ↔ Even k :=
        ⟨fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩⟩
      by_cases hk : Even k
      · simp only [hev.mpr hk, hk_le, hk, and_self, ↓reduceIte]
      · have hnot : ¬ Even (2 * m - k) := fun h ↦ hk (hev.mp h)
        simp only [hnot, hk, and_false, ↓reduceIte, mul_zero]
    · rw [coeff_X_pow_mul_of_lt _ (by omega), mul_zero]
      simp only [hk_le, false_and, ↓reduceIte]
  rw [sum_congr rfl hterm,
    ← Finset.sum_subset
      (s₁ := (range (d + 1)).filter (fun i ↦ d - i ≤ 2 * m ∧ 2 * m ≤ d + i ∧ Even (d - i)))
      (Finset.filter_subset _ _)
      (fun i hi_mem hi ↦ by
        simp only [mem_filter] at hi
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi_mem)
        split_ifs with h
        · by_cases h2m : 2 * m ≤ d + i
          · exact False.elim (hi ⟨hi_mem, h.1, h2m, h.2⟩)
          · have hgt : i < (2 * m - (d - i)) / 2 := by
              rcases h.2 with ⟨j, hj⟩
              omega
            rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
        · rfl)]
  symm
  refine Finset.sum_bij (fun j _ ↦ d - 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j ≤ min m (d - m) := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjm : j ≤ m := le_trans hj' (min_le_left _ _)
    have hj_dm : j ≤ d - m := le_trans hj' (min_le_right _ _)
    have hj_add : j + m ≤ d := by omega
    rw [mem_filter, mem_range]
    exact ⟨by omega, by omega, by omega, ⟨j, by omega⟩⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have hj₁' : j₁ ≤ min m (d - m) := Nat.lt_succ_iff.mp (mem_range.mp hj₁)
    have hj₂' : j₂ ≤ min m (d - m) := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
    have hj₁_m : j₁ ≤ m := le_trans hj₁' (min_le_left _ _)
    have hj₁_dm : j₁ ≤ d - m := le_trans hj₁' (min_le_right _ _)
    have hj₂_m : j₂ ≤ m := le_trans hj₂' (min_le_left _ _)
    have hj₂_dm : j₂ ≤ d - m := le_trans hj₂' (min_le_right _ _)
    omega
  · intro i hi
    rw [mem_filter, mem_range] at hi
    rcases hi with ⟨hi_lt, hkm, h2m, ⟨j, hj⟩⟩
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp hi_lt
    have h2j_eq : 2 * j = d - i := by omega
    have hjm : j ≤ m := by omega
    have hj_dm : j ≤ d - m := by omega
    refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le (le_min hjm hj_dm)), ?_⟩
    rw [h2j_eq]
    exact Nat.sub_sub_self hi_le
  · intro j hj
    have hj' : j ≤ min m (d - m) := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjm : j ≤ m := le_trans hj' (min_le_left _ _)
    have hjdm : j ≤ d - m := le_trans hj' (min_le_right _ _)
    have h2j : 2 * j ≤ d := by omega
    have hsub : d - (d - 2 * j) = 2 * j := Nat.sub_sub_self h2j
    rw [hsub]
    simp only [show 2 * j ≤ 2 * m by omega, show Even (2 * j) from ⟨j, by ring⟩, and_self,
      ↓reduceIte, show (2 * m - 2 * j) / 2 = m - j by omega,
      Nat.choose_symm h2j, show (2 : ℕ) ^ (2 * j) = 4 ^ j by rw [pow_mul]; norm_num]

end BinomialIdentity

section Homogenization

private noncomputable def homogPoly {R : Type*} [CommRing R] (d : ℕ) (Q : R[X]) : R[X] :=
  ∑ k ∈ range (d + 1), C (Q.coeff k) * (X - 1) ^ k * (X + 1) ^ (d - k)

private noncomputable def chebCoeffFunctional {R : Type*} [CommRing R]
    (d m : ℕ) (Q : R[X]) : R :=
  (homogPoly d Q).coeff m

private lemma chebCoeffFunctional_add {R : Type*} [CommRing R] (d m : ℕ) (P Q : R[X]) :
    chebCoeffFunctional d m (P + Q) =
      chebCoeffFunctional d m P + chebCoeffFunctional d m Q := by
  simp only [chebCoeffFunctional, homogPoly, coeff_add, map_add, add_mul, sum_add_distrib,
    coeff_finset_sum]

private lemma chebCoeffFunctional_C_mul {R : Type*} [CommRing R] (d m : ℕ) (a : R) (Q : R[X]) :
    chebCoeffFunctional d m (C a * Q) = a * chebCoeffFunctional d m Q := by
  simp only [chebCoeffFunctional, homogPoly, coeff_C_mul, map_mul, mul_assoc, ← mul_sum,
    coeff_finset_sum]

private lemma chebCoeffFunctional_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (d m : ℕ) (f : ι → R[X]) :
    chebCoeffFunctional d m (∑ i ∈ s, f i) = ∑ i ∈ s, chebCoeffFunctional d m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chebCoeffFunctional, homogPoly]
  | insert i s hi ih => rw [sum_insert hi, chebCoeffFunctional_add, ih, sum_insert hi]

private lemma chebCoeffFunctional_map_ofReal (d m : ℕ) (Q : ℝ[X]) :
    chebCoeffFunctional d m (Q.map (algebraMap ℝ ℂ)) =
      ((chebCoeffFunctional d m Q : ℝ) : ℂ) := by
  simp only [chebCoeffFunctional, homogPoly, coeff_map, coeff_finset_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmap :
      (C (Q.coeff k) * (X - 1 : ℝ[X]) ^ k * (X + 1 : ℝ[X]) ^ (d - k)).map (algebraMap ℝ ℂ) =
        C ((algebraMap ℝ ℂ) (Q.coeff k)) * (X - 1 : ℂ[X]) ^ k * (X + 1 : ℂ[X]) ^ (d - k) := by
    simp
  rw [← hmap, coeff_map]
  rfl

private lemma homogPoly_mul {R : Type*} [CommRing R] {a b : ℕ} {A B : R[X]}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    homogPoly (a + b) (A * B) = homogPoly a A * homogPoly b B := by
  unfold homogPoly
  rw [sum_mul_sum]
  have hterm : ∀ k ∈ range (a + b + 1),
      C ((A * B).coeff k) * (X - 1) ^ k * (X + 1) ^ (a + b - k) =
        ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          if i + j = k then
            C (A.coeff i) * (X - 1) ^ i * (X + 1) ^ (a - i) *
              (C (B.coeff j) * (X - 1) ^ j * (X + 1) ^ (b - j))
          else 0 := fun k _ ↦ by
    rw [coeff_mul]
    have hanti : ∑ ij ∈ Finset.antidiagonal k, A.coeff ij.1 * B.coeff ij.2 =
        ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          if i + j = k then A.coeff i * B.coeff j else 0 := by
      have h1 : ∀ ij ∈ Finset.antidiagonal k, A.coeff ij.1 * B.coeff ij.2 =
          if ij ∈ (range (a + 1) ×ˢ range (b + 1)) then A.coeff ij.1 * B.coeff ij.2 else 0 := by
        intro ij _
        by_cases hmem : ij ∈ range (a + 1) ×ˢ range (b + 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
          rw [mem_product, mem_range, mem_range] at hmem
          by_cases ha' : ij.1 < a + 1
          · have hb' : b < ij.2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hb'), mul_zero]
          · have ha'' : a < ij.1 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA ha''), zero_mul]
      rw [sum_congr rfl h1, ← sum_filter]
      have hfilt :
          (Finset.antidiagonal k).filter (fun ij ↦ ij ∈ range (a + 1) ×ˢ range (b + 1)) =
            (range (a + 1) ×ˢ range (b + 1)).filter (fun ij ↦ ij.1 + ij.2 = k) := by
        ext ij; simp [Finset.mem_antidiagonal, and_comm]
      rw [hfilt, sum_filter, Finset.sum_product]
    rw [hanti, map_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [map_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    split_ifs with hijk
    · subst hijk
      have hia := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hjb := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show a + b - (i + j) = (a - i) + (b - j) by omega, pow_add, pow_add, map_mul]; ring
    · simp
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hia := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hjb := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_eq_single (i + j)]
  · simp
  · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk
  · intro hnotmem; exact absurd (mem_range.mpr (by omega)) hnotmem

private lemma homogPoly_pow {R : Type*} [CommRing R] {a : ℕ} {A : R[X]}
    (hA : A.natDegree ≤ a) (r : ℕ) :
    homogPoly (r * a) (A ^ r) = (homogPoly a A) ^ r := by
  induction r with
  | zero => simp [homogPoly]
  | succ r ih =>
    have hdeg : (A ^ r).natDegree ≤ r * a := natDegree_pow_le.trans (Nat.mul_le_mul_left r hA)
    rw [show (r + 1) * a = r * a + a by ring, pow_succ, homogPoly_mul hdeg hA, ih, pow_succ]

private lemma homogPoly_one_add_X (R : Type*) [CommRing R] :
    homogPoly 1 (1 + X : R[X]) = 2 * X := by
  simp [homogPoly, sum_range_succ, coeff_one]; ring

private lemma homogPoly_one_sub_X (R : Type*) [CommRing R] :
    homogPoly 1 (1 - X : R[X]) = 2 := by
  simp [homogPoly, sum_range_succ, coeff_one]; ring

private lemma homogPoly_X_sub_C {R : Type*} [CommRing R] (c : R) :
    homogPoly 1 (X - C c) = C (1 - c) * X - C (1 + c) := by
  simp [homogPoly, sum_range_succ]; ring

private lemma homogPoly_one_add_X_pow_mul_one_sub_X_pow (R : Type*) [CommRing R]
    {d r : ℕ} (hr : r ≤ d) :
    homogPoly d ((1 + X : R[X]) ^ r * (1 - X) ^ (d - r)) = C ((2 : R) ^ d) * X ^ r := by
  have hdeg1 : ((1 + X : R[X]) ^ r).natDegree ≤ r :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left r natDegree_one_add_X_le)
  have hdeg2 : ((1 - X : R[X]) ^ (d - r)).natDegree ≤ d - r :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - r) natDegree_one_sub_X_le)
  have hd : d = r + (d - r) := (Nat.add_sub_of_le hr).symm
  conv_lhs => arg 1; rw [hd]
  rw [homogPoly_mul hdeg1 hdeg2]
  have hpow1 : homogPoly r ((1 + X : R[X]) ^ r) = (2 * X : R[X]) ^ r := by
    have hr1 : r = r * 1 := (mul_one r).symm
    have h := homogPoly_pow (R := R) natDegree_one_add_X_le r
    rw [← hr1, homogPoly_one_add_X] at h
    exact h
  have hpow2 : homogPoly (d - r) ((1 - X : R[X]) ^ (d - r)) = (2 : R[X]) ^ (d - r) := by
    have hdr1 : d - r = (d - r) * 1 := (mul_one (d - r)).symm
    have h := homogPoly_pow (R := R) natDegree_one_sub_X_le (d - r)
    rw [← hdr1, homogPoly_one_sub_X] at h
    exact h
  rw [hpow1, hpow2, mul_pow, ← C_ofNat, ← C_pow, ← C_pow, mul_assoc, mul_comm (X ^ r),
    ← mul_assoc _ (C _), ← C_mul, ← pow_add, ← hd]

private lemma homogPoly_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    homogPoly (#s) (∏ k ∈ s, (X - C (f k))) =
      ∏ k ∈ s, (C (1 - f k) * X - C (1 + f k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogPoly]
  | insert k s hk ih =>
    rw [card_insert_of_notMem hk, prod_insert hk, prod_insert hk, add_comm]
    have hdeg1 : (X - C (f k)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
    have hdeg2 : (∏ i ∈ s, (X - C (f i))).natDegree ≤ #s := by
      refine (natDegree_prod_le _ _).trans ?_
      have h1 : ∀ i ∈ s, (X - C (f i)).natDegree ≤ 1 := fun i _ ↦
        (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
      exact (sum_le_sum h1).trans (by simp)
    rw [homogPoly_mul hdeg1 hdeg2, homogPoly_X_sub_C, ih]

end Homogenization

section SignAlternation

private lemma alternating_sign_coeff_prod {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) (m : ℕ) (hm : m ≤ #s) :
    0 ≤ (-1 : ℝ) ^ (#s - m) * (∏ k ∈ s, (C (a k) * X - C (b k))).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [card_empty, Nat.le_zero] at hm
    subst hm
    simp
  | insert k s hk ih =>
    rw [card_insert_of_notMem hk] at hm ⊢
    rw [prod_insert hk]
    set P : ℝ[X] := ∏ i ∈ s, (C (a i) * X - C (b i))
    have hak := ha k (mem_insert_self k s)
    have hbk := hb k (mem_insert_self k s)
    have has : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (mem_insert_of_mem hi)
    have hbs : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (mem_insert_of_mem hi)
    have hPdeg : P.natDegree ≤ #s := by
      refine (natDegree_prod_le _ _).trans ?_
      have h1 : ∀ i ∈ s, (C (a i) * X - C (b i)).natDegree ≤ 1 := fun i _ ↦
        (natDegree_sub_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
      exact (sum_le_sum h1).trans (by simp)
    have hmul : (C (a k) * X - C (b k)) * P = C (a k) * (X * P) - C (b k) * P := by ring
    rw [hmul, coeff_sub, coeff_C_mul, coeff_C_mul]
    cases m with
    | zero =>
      simp only [Nat.sub_zero, coeff_X_mul_zero, mul_zero, zero_sub]
      have hih := ih has hbs 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at hih
      calc 0 ≤ b k * ((-1 : ℝ) ^ (#s) * P.coeff 0) := mul_nonneg hbk hih
        _ = (-1 : ℝ) ^ (#s + 1) * (- (b k * P.coeff 0)) := by rw [pow_succ]; ring
    | succ m' =>
      rw [coeff_X_mul]
      have hm' : m' ≤ #s := Nat.succ_le_succ_iff.mp hm
      rw [show #s + 1 - (m' + 1) = #s - m' by omega]
      have hih1 := ih has hbs m' hm'
      by_cases hm'_eq : m' = #s
      · subst hm'_eq
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hPdeg (Nat.lt_succ_self _)), mul_zero, sub_zero]
        calc 0 ≤ a k * ((-1 : ℝ) ^ (#s - #s) * P.coeff #s) := mul_nonneg hak hih1
          _ = (-1 : ℝ) ^ (#s - #s) * (a k * P.coeff #s) := by ring
      · have hih2 := ih has hbs (m' + 1) (by omega)
        have hpow : (-1 : ℝ) ^ (#s - m') = - (-1 : ℝ) ^ (#s - (m' + 1)) := by
          rw [show #s - m' = (#s - (m' + 1)) + 1 by omega, pow_succ]; ring
        calc 0 ≤ a k * ((-1 : ℝ) ^ (#s - m') * P.coeff m') +
              b k * ((-1 : ℝ) ^ (#s - (m' + 1)) * P.coeff (m' + 1)) :=
            add_nonneg (mul_nonneg hak hih1) (mul_nonneg hbk hih2)
          _ = (-1 : ℝ) ^ (#s - m') * (a k * P.coeff m' - b k * P.coeff (m' + 1)) := by
            rw [hpow]; ring

private noncomputable def chebNode (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / d)

private lemma chebNode_mem_Icc (d : ℕ) (j : Fin (d + 1)) :
    chebNode d j ∈ Set.Icc (-1 : ℝ) 1 :=
  Real.cos_mem_Icc _

private lemma chebNode_strictAnti {d : ℕ} (hd : 1 ≤ d) : StrictAnti (chebNode d) := by
  intro i j hij
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hi0 : 0 ≤ (i : ℝ) * Real.pi / d := by positivity
  have hjπ : (j : ℝ) * Real.pi / d ≤ Real.pi := by
    rw [div_le_iff₀ hd_pos]
    have : (j : ℝ) ≤ d := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    nlinarith [Real.pi_pos]
  have hlt : (i : ℝ) * Real.pi / d < (j : ℝ) * Real.pi / d := by
    gcongr; exact Nat.cast_lt.mpr hij
  exact Real.strictAntiOn_cos ⟨hi0, le_of_lt (lt_of_lt_of_le hlt hjπ)⟩
    ⟨le_trans hi0 (le_of_lt hlt), hjπ⟩ hlt

private lemma sign_prod_chebNode_sub {d : ℕ} (hd : 1 ≤ d) (j : Fin (d + 1)) :
    0 < (-1 : ℝ) ^ (j : ℕ) * ∏ k ∈ Finset.univ.erase j, (chebNode d j - chebNode d k) := by
  classical
  have hanti := chebNode_strictAnti hd
  let sLt : Finset (Fin (d + 1)) := (Finset.univ.erase j).filter (fun k ↦ k < j)
  let sGt : Finset (Fin (d + 1)) := (Finset.univ.erase j).filter (fun k ↦ ¬ k < j)
  have hsplit : ∏ k ∈ Finset.univ.erase j, (chebNode d j - chebNode d k) =
      (∏ k ∈ sLt, (chebNode d j - chebNode d k)) *
        (∏ k ∈ sGt, (chebNode d j - chebNode d k)) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun k ↦ k < j) _).symm
  have hcardLt : #sLt = (j : ℕ) := by
    have hmap : sLt = (Finset.range j).attach.map
        ⟨fun x ↦ ⟨x.val, lt_trans (mem_range.mp x.property) j.isLt⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext k
      simp only [sLt, mem_filter, mem_erase, mem_univ, and_true, mem_map, mem_attach, true_and]
      exact ⟨fun ⟨_, hlt⟩ ↦ ⟨⟨k.val, mem_range.mpr hlt⟩, Fin.ext rfl⟩,
        fun ⟨⟨x, hx⟩, h⟩ ↦ h ▸ ⟨Fin.ne_of_val_ne (ne_of_lt (mem_range.mp hx)), mem_range.mp hx⟩⟩
    rw [hmap, card_map, card_attach, card_range]
  have hprodLt : ∏ k ∈ sLt, (chebNode d j - chebNode d k) =
      (-1 : ℝ) ^ (j : ℕ) * ∏ k ∈ sLt, (chebNode d k - chebNode d j) := by
    calc ∏ k ∈ sLt, (chebNode d j - chebNode d k)
        = ∏ k ∈ sLt, ((-1 : ℝ) * (chebNode d k - chebNode d j)) :=
          prod_congr rfl fun _ _ ↦ by ring
      _ = (∏ _k ∈ sLt, (-1 : ℝ)) * ∏ k ∈ sLt, (chebNode d k - chebNode d j) := prod_mul_distrib
      _ = (-1 : ℝ) ^ (j : ℕ) * ∏ k ∈ sLt, (chebNode d k - chebNode d j) := by
          rw [prod_const, hcardLt]
  have hposLt : 0 < ∏ k ∈ sLt, (chebNode d k - chebNode d j) :=
    prod_pos fun k hk ↦ sub_pos.mpr (hanti (mem_filter.mp hk).2)
  have hposGt : 0 < ∏ k ∈ sGt, (chebNode d j - chebNode d k) := by
    refine prod_pos fun k hk ↦ sub_pos.mpr (hanti ?_)
    rcases mem_filter.mp hk with ⟨hkne, hnlt⟩
    exact lt_of_le_of_ne (not_lt.mp hnlt) (mem_erase.mp hkne).1.symm
  have heven : (-1 : ℝ) ^ ((j : ℕ) + (j : ℕ)) = 1 :=
    Even.neg_one_pow (⟨j, rfl⟩ : Even ((j : ℕ) + (j : ℕ)))
  rw [hsplit, hprodLt, ← mul_assoc, ← mul_assoc, ← pow_add, heven, one_mul]
  exact mul_pos hposLt hposGt

private lemma chebCoeffFunctional_lagrange_basis_sign {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d)
    (j : Fin (d + 1)) :
    0 ≤ (-1 : ℝ) ^ (d - m + (j : ℕ)) *
      chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j) := by
  classical
  let s : Finset (Fin (d + 1)) := Finset.univ.erase j
  have hs_card : #s = d := by simp [s]
  have hbasis : Lagrange.basis Finset.univ (chebNode d) j =
      C ((∏ k ∈ s, (chebNode d j - chebNode d k))⁻¹) * ∏ k ∈ s, (X - C (chebNode d k)) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, s, prod_mul_distrib, ← map_prod,
      ← prod_inv_distrib]
  rw [hbasis, chebCoeffFunctional_C_mul]
  unfold chebCoeffFunctional
  have hhom : homogPoly d (∏ k ∈ s, (X - C (chebNode d k))) =
      homogPoly (#s) (∏ k ∈ s, (X - C (chebNode d k))) :=
    congrArg (fun n ↦ homogPoly n _) hs_card.symm
  rw [hhom, homogPoly_prod_X_sub_C]
  have hsign1 : 0 ≤ (-1 : ℝ) ^ (d - m) *
      (∏ k ∈ s, (C (1 - chebNode d k) * X - C (1 + chebNode d k))).coeff m := by
    have halt := alternating_sign_coeff_prod s
      (fun k ↦ 1 - chebNode d k) (fun k ↦ 1 + chebNode d k)
      (fun k _ ↦ by linarith [(chebNode_mem_Icc d k).2])
      (fun k _ ↦ by linarith [(chebNode_mem_Icc d k).1]) m (by omega)
    rwa [hs_card] at halt
  have hsign2 : 0 ≤ (-1 : ℝ) ^ (j : ℕ) * (∏ k ∈ s, (chebNode d j - chebNode d k))⁻¹ := by
    have hpos := sign_prod_chebNode_sub hd j
    have hprod_ne : (∏ k ∈ s, (chebNode d j - chebNode d k)) ≠ 0 :=
      fun h0 ↦ by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hinv : (-1 : ℝ) ^ (j : ℕ) * (∏ k ∈ s, (chebNode d j - chebNode d k))⁻¹ =
        ((-1 : ℝ) ^ (j : ℕ) * ∏ k ∈ s, (chebNode d j - chebNode d k)) /
          (∏ k ∈ s, (chebNode d j - chebNode d k)) ^ 2 := by field_simp [hprod_ne]
    rw [hinv]
    exact div_nonneg (le_of_lt hpos) (sq_nonneg _)
  have hmul := mul_nonneg hsign1 hsign2
  convert hmul using 1
  rw [pow_add]; ring

end SignAlternation

section ChebyshevAction

private lemma cos_nat_mul_eq_sum_choose (d : ℕ) (θ : ℝ) :
    Real.cos ((d : ℝ) * θ) =
      ∑ j ∈ range (d + 1),
        (-1 : ℝ) ^ (d - j) * (Nat.choose (2 * d) (2 * j) : ℝ) *
          Real.cos (θ / 2) ^ (2 * j) * Real.sin (θ / 2) ^ (2 * (d - j)) := by
  have hdeMoivre :
      (((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I) ^ (2 * d)).re =
        Real.cos ((d : ℝ) * θ) := by
    rw [← Complex.exp_ofReal_mul_I (θ / 2), ← Complex.exp_natCast_mul]
    have harg : ((2 * d : ℕ) : ℂ) * ((θ / 2 : ℝ) * Complex.I) =
        (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← hdeMoivre, add_pow, Complex.re_sum]
  have hre : ∀ r ∈ range (2 * d + 1),
      (((Real.cos (θ / 2) : ℂ)) ^ r *
        ((Real.sin (θ / 2) : ℂ) * Complex.I) ^ (2 * d - r) *
        (Nat.choose (2 * d) r : ℂ)).re =
      if Even r then
        (-1 : ℝ) ^ (d - r / 2) * (Nat.choose (2 * d) r : ℝ) *
          Real.cos (θ / 2) ^ r * Real.sin (θ / 2) ^ (2 * d - r)
      else 0 := fun r hr_mem ↦ by
    have hr_le : r ≤ 2 * d := Nat.lt_succ_iff.mp (mem_range.mp hr_mem)
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast]
    by_cases hr : Even r
    · rcases hr with ⟨j, rfl⟩
      simp only [show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte, show (j + j) / 2 = j by omega]
      have hjd : j ≤ d := by omega
      have hI : (Complex.I : ℂ) ^ (2 * (d - j)) = (((-1 : ℝ) ^ (d - j) : ℝ) : ℂ) := by
        rw [pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
          ← Complex.ofReal_pow]
      rw [show 2 * d - (j + j) = 2 * (d - j) by omega, hI]
      have hreal : ((Real.cos (θ / 2) ^ (j + j) : ℝ) : ℂ) *
            (((Real.sin (θ / 2) ^ (2 * (d - j)) : ℝ) : ℂ) *
              (((-1 : ℝ) ^ (d - j) : ℝ) : ℂ)) * ((Nat.choose (2 * d) (j + j) : ℝ) : ℂ) =
          ((((-1 : ℝ) ^ (d - j) * (Nat.choose (2 * d) (j + j) : ℝ) *
            Real.cos (θ / 2) ^ (j + j) * Real.sin (θ / 2) ^ (2 * (d - j)) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.ofReal_re]
    · simp only [hr, ↓reduceIte]
      have hodd : ∃ k : ℕ, 2 * d - r = 2 * k + 1 := by
        refine ⟨(2 * d - r) / 2, ?_⟩
        by_cases hpar : (2 * d - r) % 2 = 0
        · exfalso; exact hr ⟨r / 2, by omega⟩
        · omega
      rcases hodd with ⟨k, hk⟩
      have hI : (Complex.I : ℂ) ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
          ← Complex.ofReal_pow]
      rw [hk, hI]
      have him : ((Real.cos (θ / 2) ^ r : ℝ) : ℂ) *
            (((Real.sin (θ / 2) ^ (2 * k + 1) : ℝ) : ℂ) *
              ((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I)) * ((Nat.choose (2 * d) r : ℝ) : ℂ) =
          ((((Real.cos (θ / 2) ^ r * Real.sin (θ / 2) ^ (2 * k + 1) * (-1 : ℝ) ^ k *
            (Nat.choose (2 * d) r : ℝ)) : ℝ)) : ℂ) * Complex.I := by
        push_cast; ring
      rw [him, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [sum_congr rfl hre]
  rw [← Finset.sum_subset (s₁ := (range (2 * d + 1)).filter Even) (Finset.filter_subset _ _)
    (fun r _ hr ↦ by
      simp only [mem_filter] at hr
      split_ifs with h
      · exact False.elim (hr ⟨‹_›, h⟩)
      · rfl)]
  symm
  refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [mem_filter, mem_range]
    exact ⟨by omega, ⟨j, by omega⟩⟩
  · intro _ _ _ _ h; omega
  · intro r hr
    rw [mem_filter, mem_range] at hr
    rcases hr with ⟨hr_le, ⟨j, hj⟩⟩
    exact ⟨j, mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp only [show Even (2 * j) from ⟨j, by ring⟩, ↓reduceIte,
      show (2 * j) / 2 = j by omega, show 2 * d - 2 * j = 2 * (d - j) by omega]

private lemma natDegree_chebyshev_T_le (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).natDegree ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (n : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((ih n (by omega)).trans (by omega)))
      refine (natDegree_mul_le).trans ?_
      have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
      exact (Nat.add_le_add h2X (ih (n + 1) (by omega))).trans (by omega)

private lemma homogPoly_chebyshev_eval {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (homogPoly d (Polynomial.Chebyshev.T ℝ d)).eval
        ((Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) =
      ∑ j ∈ range (d + 1),
        (-1 : ℝ) ^ (d - j) * (Nat.choose (2 * d) (2 * j) : ℝ) *
          ((Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) ^ j := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := ne_of_gt hsin_pos
  set x : ℝ := (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2
  have htrig := Real.sin_sq_add_cos_sq (θ / 2)
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hx_add : x + 1 = 1 / Real.sin (θ / 2) ^ 2 := by dsimp [x]; field_simp [hsin_ne]; linarith
  have hx_sub : x - 1 = Real.cos θ / Real.sin (θ / 2) ^ 2 := by
    dsimp [x]; field_simp [hsin_ne]; linarith
  unfold homogPoly
  rw [eval_finsetSum]
  have hlhs :
      ∑ k ∈ range (d + 1),
        (C ((Polynomial.Chebyshev.T ℝ d).coeff k) * (X - 1) ^ k * (X + 1) ^ (d - k)).eval x =
      (Polynomial.Chebyshev.T ℝ d).eval (Real.cos θ) * (Real.sin (θ / 2) ^ (2 * d))⁻¹ := by
    have hterm : ∀ k ∈ range (d + 1),
        (C ((Polynomial.Chebyshev.T ℝ d).coeff k) * (X - 1) ^ k * (X + 1) ^ (d - k)).eval x =
          (Polynomial.Chebyshev.T ℝ d).coeff k * Real.cos θ ^ k *
            (Real.sin (θ / 2) ^ (2 * d))⁻¹ := fun k hk ↦ by
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one, hx_sub, hx_add]
      rw [div_pow, div_pow, one_pow, ← div_eq_mul_inv]
      have hpow_sin : (Real.sin (θ / 2) ^ 2) ^ k * (Real.sin (θ / 2) ^ 2) ^ (d - k) =
          Real.sin (θ / 2) ^ (2 * d) := by
        rw [← pow_add, Nat.add_sub_of_le hkd, ← pow_mul]
      field_simp [hsin_ne]; rw [← hpow_sin]; ring
    rw [sum_congr rfl hterm, ← Finset.sum_mul,
      ← eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le (natDegree_chebyshev_T_le d))]
  rw [hlhs, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, cos_nat_mul_eq_sum_choose,
    Finset.sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  dsimp [x]
  rw [← pow_mul, div_pow, ← div_eq_mul_inv]
  conv_lhs => arg 2; rw [show 2 * d = 2 * j + 2 * (d - j) by omega, pow_add]
  field_simp [hsin_ne]

private lemma chebCoeffFunctional_chebyshev_T {d m : ℕ} (hm : m ≤ d) :
    chebCoeffFunctional d m (Polynomial.Chebyshev.T ℝ d) =
      (-1 : ℝ) ^ (d - m) * (Nat.choose (2 * d) (2 * m) : ℝ) := by
  let P : ℝ[X] := homogPoly d (Polynomial.Chebyshev.T ℝ d)
  let Q : ℝ[X] :=
    ∑ j ∈ range (d + 1), C ((-1 : ℝ) ^ (d - j) * (Nat.choose (2 * d) (2 * j) : ℝ)) * X ^ j
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ?_
    let f : ℝ → ℝ := fun θ ↦ (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2
    have hstrict : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Set.Ioo (0 : ℝ) Real.pi →
        θ₂ ∈ Set.Ioo (0 : ℝ) Real.pi → θ₁ < θ₂ → f θ₂ < f θ₁ := by
      intro θ₁ θ₂ hθ₁ hθ₂ hlt
      have hθ₁_pos : 0 < θ₁ := (Set.mem_Ioo.mp hθ₁).1
      have hθ₁_lt : θ₁ < Real.pi := (Set.mem_Ioo.mp hθ₁).2
      have hθ₂_pos : 0 < θ₂ := (Set.mem_Ioo.mp hθ₂).1
      have hθ₂_lt : θ₂ < Real.pi := (Set.mem_Ioo.mp hθ₂).2
      have hθ₁0 : 0 < θ₁ / 2 := half_pos hθ₁_pos
      have hθ₁π2 : θ₁ / 2 < Real.pi / 2 := by linarith
      have hθ₂0 : 0 < θ₂ / 2 := half_pos hθ₂_pos
      have hθ₂π2 : θ₂ / 2 < Real.pi / 2 := by linarith
      have hπ2 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
      have hs1 := Real.sin_pos_of_pos_of_lt_pi hθ₁0 (lt_trans hθ₁π2 hπ2)
      have hs2 := Real.sin_pos_of_pos_of_lt_pi hθ₂0 (lt_trans hθ₂π2 hπ2)
      have hc2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂π2⟩
      have hlt2 : θ₁ / 2 < θ₂ / 2 := by linarith
      have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (le_of_lt hθ₂π2) hlt2
      have hcos_lt := Real.strictAntiOn_cos ⟨le_of_lt hθ₁0, le_of_lt (lt_trans hθ₁π2 hπ2)⟩
        ⟨le_of_lt hθ₂0, le_of_lt (lt_trans hθ₂π2 hπ2)⟩ hlt2
      have hq_lt : Real.cos (θ₂ / 2) / Real.sin (θ₂ / 2) <
          Real.cos (θ₁ / 2) / Real.sin (θ₁ / 2) := by
        rw [div_lt_div_iff₀ hs2 hs1]; nlinarith
      dsimp [f]
      nlinarith [div_pos hc2 hs2]
    have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) Real.pi) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
      · linarith [hstrict hθ₁ hθ₂ hlt]
      · rfl
      · linarith [hstrict hθ₂ hθ₁ hgt]
    refine ((Set.Ioo_infinite Real.pi_pos).image hinj).mono ?_
    rintro _ ⟨θ, ⟨hθ0, hθπ⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, P, Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact homogPoly_chebyshev_eval hθ0 hθπ
  have hcoeff := congr_arg (fun R : ℝ[X] ↦ R.coeff m) hPQ
  dsimp only [P, Q] at hcoeff
  rw [coeff_finset_sum] at hcoeff
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
  rw [sum_eq_single m] at hcoeff
  · change chebCoeffFunctional d m (Polynomial.Chebyshev.T ℝ d) = _ at hcoeff
    simpa using hcoeff
  · intro j _ hjm; simp [Ne.symm hjm]
  · intro hnotmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) hnotmem

end ChebyshevAction

section MainTheorems

private noncomputable def bernsteinChebPoly (d : ℕ) (b : Fin (d + 1) → ℂ) : ℂ[X] :=
  C ((1 / 2 : ℂ) ^ d) *
    ∑ r : Fin (d + 1), C (b r * (Nat.choose d r : ℂ)) * (1 + X) ^ (r : ℕ) * (1 - X) ^ (d - r)

private lemma eval_bernsteinChebPoly (d : ℕ) (b : Fin (d + 1) → ℂ) (s : ℝ) :
    (bernsteinChebPoly d b).eval (s : ℂ) = bernsteinPolyEval d b ((1 + s) / 2) := by
  simp only [bernsteinChebPoly, bernsteinPolyEval_apply, eval_mul, eval_C, eval_finsetSum,
    eval_pow, eval_add, eval_one, eval_X, eval_sub, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hr : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.isLt
  have hu : (1 + (s : ℂ)) / 2 = (1 / 2 : ℂ) * (1 + (s : ℂ)) := by ring
  have hv : (1 : ℂ) - 1 / 2 * (1 + (s : ℂ)) = (1 / 2 : ℂ) * (1 - (s : ℂ)) := by ring
  rw [hu, hv, mul_pow, mul_pow,
    show (1 / 2 : ℂ) ^ d = (1 / 2 : ℂ) ^ (r : ℕ) * (1 / 2 : ℂ) ^ (d - r) by
      rw [← pow_add, Nat.add_sub_of_le hr]]
  ring

private lemma natDegree_bernsteinChebPoly_le (d : ℕ) (b : Fin (d + 1) → ℂ) :
    (bernsteinChebPoly d b).natDegree ≤ d := by
  unfold bernsteinChebPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun r _ ↦ ?_⟩
  have hr : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.isLt
  have h1 : (C (b r * (Nat.choose d r : ℂ)) * (1 + X) ^ (r : ℕ)).natDegree ≤ (r : ℕ) :=
    (natDegree_C_mul_le _ _).trans
      (natDegree_pow_le.trans (by simp))
  have h2 : ((1 - X : ℂ[X]) ^ (d - r)).natDegree ≤ d - r :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - r) natDegree_one_sub_X_le)
  exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans (by omega))

private lemma chebCoeffFunctional_bernsteinChebPoly {d m : ℕ} (hm : m ≤ d)
    (b : Fin (d + 1) → ℂ) :
    chebCoeffFunctional d m (bernsteinChebPoly d b) =
      b ⟨m, Nat.lt_succ_of_le hm⟩ * (Nat.choose d m : ℂ) := by
  unfold bernsteinChebPoly
  rw [chebCoeffFunctional_C_mul, chebCoeffFunctional_sum]
  have hterm : ∀ r : Fin (d + 1),
      chebCoeffFunctional d m
          (C (b r * (Nat.choose d r : ℂ)) * (1 + X) ^ (r : ℕ) * (1 - X) ^ (d - r)) =
        if (r : ℕ) = m then b r * (Nat.choose d r : ℂ) * (2 : ℂ) ^ d else 0 := fun r ↦ by
    rw [mul_assoc, chebCoeffFunctional_C_mul]
    unfold chebCoeffFunctional
    rw [homogPoly_one_add_X_pow_mul_one_sub_X_pow ℂ (Nat.lt_succ_iff.mp r.isLt),
      coeff_C_mul, coeff_X_pow]
    by_cases hrm : (r : ℕ) = m
    · subst hrm; simp
    · simp [hrm, Ne.symm hrm]
  simp_rw [hterm]
  let mFin : Fin (d + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  rw [sum_eq_single mFin]
  · simp only [mFin, ↓reduceIte]
    have h2 : ((1 / 2 : ℂ) ^ d) * ((2 : ℂ) ^ d) = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℂ) ^ d * (b mFin * (Nat.choose d m : ℂ) * (2 : ℂ) ^ d) =
          b mFin * (Nat.choose d m : ℂ) * ((1 / 2 : ℂ) ^ d * (2 : ℂ) ^ d) := by ring
      _ = b mFin * (Nat.choose d m : ℂ) := by rw [h2, mul_one]
  · intro r _ hrm
    have hne : (r : ℕ) ≠ m := Fin.val_ne_of_ne hrm
    simp [hne]
  · intro hnotmem; exact absurd (mem_univ mFin) hnotmem

/-- **Chebyshev–Bernstein Coefficient Inequality** (Defant–Mastyło–Pérez, 2019):
if a complex polynomial of degree at most $d$ written in the Bernstein basis satisfies
$\lVert \sum_{r=0}^d b_r \binom{d}{r} t^r (1 - t)^{d - r} \rVert \le M$ for all $t \in [0, 1]$,
then for every $0 \le m \le d$,
$\binom{d}{m} \lVert b_m \rVert \le \binom{2d}{2m} M$. -/
theorem bernstein_coeff_le_chebyshev_sup {d m : ℕ} (hm : m ≤ d) (b : Fin (d + 1) → ℂ)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖bernsteinPolyEval d b t‖ ≤ M) :
    (Nat.choose d m : ℝ) * ‖b ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
      (Nat.choose (2 * d) (2 * m) : ℝ) * M := by
  by_cases hd0 : d = 0
  · subst hd0; rw [Nat.le_zero] at hm; subst hm
    have h0 := hM 0 ⟨le_rfl, zero_le_one⟩
    rw [bernsteinPolyEval_apply, Fin.sum_univ_succ] at h0
    simpa using h0
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let mFin : Fin (d + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    let H : ℂ[X] := bernsteinChebPoly d b
    have hH_bound : ∀ j : Fin (d + 1), ‖H.eval (chebNode d j : ℂ)‖ ≤ M := fun j ↦ by
      rw [eval_bernsteinChebPoly]
      have hj := chebNode_mem_Icc d j
      exact hM _ ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hτ_inj : Set.InjOn (chebNode d) (Finset.univ : Finset (Fin (d + 1))) :=
      (chebNode_strictAnti hd).injective.injOn
    have hτC_inj : Set.InjOn (fun j : Fin (d + 1) ↦ (chebNode d j : ℂ))
        (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h ↦
      hτ_inj (mem_univ i) (mem_univ j) (Complex.ofReal_injective h)
    have hH_deg : H.degree < #(Finset.univ : Finset (Fin (d + 1))) := by
      rw [card_univ, Fintype.card_fin]
      exact degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_bernsteinChebPoly_le d b)))
    have hH_interp : H = ∑ j : Fin (d + 1), C (H.eval (chebNode d j : ℂ)) *
        (Lagrange.basis Finset.univ (chebNode d) j).map (algebraMap ℝ ℂ) := by
      conv_lhs => rw [Lagrange.eq_interpolate hτC_inj hH_deg, Lagrange.interpolate_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [← Polynomial.coe_mapRingHom, Lagrange.basis, Lagrange.basis, map_prod]
      refine prod_congr rfl fun k _ ↦ ?_
      simp [Lagrange.basisDivisor]
    have hcoeff_H : b mFin * (Nat.choose d m : ℂ) = ∑ j : Fin (d + 1),
        H.eval (chebNode d j : ℂ) *
          ((chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j) : ℝ) : ℂ) := by
      rw [← chebCoeffFunctional_bernsteinChebPoly hm b]
      change chebCoeffFunctional d m H = _
      conv_lhs => rw [hH_interp]
      rw [chebCoeffFunctional_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [chebCoeffFunctional_C_mul, chebCoeffFunctional_map_ofReal]
    have hT_deg : (Polynomial.Chebyshev.T ℝ d).degree <
        #(Finset.univ : Finset (Fin (d + 1))) := by
      rw [card_univ, Fintype.card_fin]
      exact degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_chebyshev_T_le d)))
    have hT_interp : Polynomial.Chebyshev.T ℝ d = ∑ j : Fin (d + 1),
        C ((-1 : ℝ) ^ (j : ℕ)) * Lagrange.basis Finset.univ (chebNode d) j := by
      rw [Lagrange.eq_interpolate hτ_inj hT_deg, Lagrange.interpolate_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      congr 2
      dsimp [chebNode]
      rw [Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div hd0, Int.cast_negOnePow_natCast]
    have hcoeff_T : ∑ j : Fin (d + 1), (-1 : ℝ) ^ (j : ℕ) *
        chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j) =
        (-1 : ℝ) ^ (d - m) * (Nat.choose (2 * d) (2 * m) : ℝ) := by
      rw [← chebCoeffFunctional_chebyshev_T hm]
      conv_rhs => rw [hT_interp, chebCoeffFunctional_sum]
      exact sum_congr rfl fun j _ ↦ (chebCoeffFunctional_C_mul d m _ _).symm
    have habs_eq : ∀ j : Fin (d + 1),
        |chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j)| =
          (-1 : ℝ) ^ (d - m + (j : ℕ)) *
            chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j) := fun j ↦ by
      have habs := abs_of_nonneg (chebCoeffFunctional_lagrange_basis_sign hd hm j)
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
    have hsq : (-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ (d - m) = 1 := by
      rw [← pow_add]; exact (Even.add_self (d - m)).neg_one_pow
    calc (Nat.choose d m : ℝ) * ‖b mFin‖ = ‖b mFin * (Nat.choose d m : ℂ)‖ := by
          rw [norm_mul, Complex.norm_natCast, mul_comm]
      _ ≤ ∑ j : Fin (d + 1), ‖H.eval (chebNode d j : ℂ)‖ *
            |chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j)| := by
          rw [hcoeff_H]
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin (d + 1), M * ((-1 : ℝ) ^ (d - m + (j : ℕ)) *
            chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j)) := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [habs_eq j]
          exact mul_le_mul_of_nonneg_right (hH_bound j)
            (chebCoeffFunctional_lagrange_basis_sign hd hm j)
      _ = M * (-1 : ℝ) ^ (d - m) * ∑ j : Fin (d + 1), (-1 : ℝ) ^ (j : ℕ) *
            chebCoeffFunctional d m (Lagrange.basis Finset.univ (chebNode d) j) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      _ = M * ((-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ (d - m)) *
            (Nat.choose (2 * d) (2 * m) : ℝ) := by rw [hcoeff_T]; ring
      _ = (Nat.choose (2 * d) (2 * m) : ℝ) * M := by rw [hsq, mul_one, mul_comm]

/-- Expanded form of `bernstein_coeff_le_chebyshev_sup` expressing $\binom{2d}{2m}$ as the
positive binomial sum $\sum_{j=0}^{\min(m, d - m)} 4^j \binom{d}{2j} \binom{d - 2j}{m - j}$. -/
theorem bernstein_coeff_le_sum_chebyshev_sup {d m : ℕ} (hm : m ≤ d) (b : Fin (d + 1) → ℂ)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖bernsteinPolyEval d b t‖ ≤ M) :
    (Nat.choose d m : ℝ) * ‖b ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
      (∑ j ∈ Finset.range (min m (d - m) + 1),
        (4 ^ j * Nat.choose d (2 * j) * Nat.choose (d - 2 * j) (m - j) : ℝ)) * M := by
  have h := bernstein_coeff_le_chebyshev_sup hm b hM
  rw [choose_two_mul_eq_sum_four_pow d m hm, Nat.cast_sum] at h
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Sharpness witness for `bernstein_coeff_le_chebyshev_sup`: for $d = 2$, $m = 1$,
$b = (1, -3, 1)$, and $M = 1$ (corresponding to $T_2(2t - 1) = 8t^2 - 8t + 1$), the supremum
norm on $[0, 1]$ is at most $1$ and equality $\binom{2}{1} \lVert b_1 \rVert = \binom{4}{2} \cdot 1$
holds with positive right-hand side $6$. -/
theorem exists_bernstein_coeff_chebyshev_equality :
    ∃ (d m : ℕ) (hm : m ≤ d) (b : Fin (d + 1) → ℂ) (M : ℝ),
      0 < M ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖bernsteinPolyEval d b t‖ ≤ M) ∧
        (Nat.choose d m : ℝ) * ‖b ⟨m, Nat.lt_succ_of_le hm⟩‖ =
          (Nat.choose (2 * d) (2 * m) : ℝ) * M := by
  refine ⟨2, 1, by decide, ![1, -3, 1], 1, zero_lt_one, ?_, ?_⟩
  · intro t ht
    have heval : bernsteinPolyEval 2 ![1, -3, 1] t = (((8 * t ^ 2 - 8 * t + 1 : ℝ)) : ℂ) := by
      rw [bernsteinPolyEval_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, Fin.val_succ,
        Matrix.cons_val_zero]
      norm_num; ring
    rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (2 * t - 1), ht.1, ht.2]
  · change (Nat.choose 2 1 : ℝ) * ‖(-3 : ℂ)‖ = (Nat.choose (2 * 2) (2 * 1) : ℝ) * 1
    rw [norm_neg, Complex.norm_ofNat]
    simp [Nat.choose]
    norm_num

end MainTheorems

end Polynomial
