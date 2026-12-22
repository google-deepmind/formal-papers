module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hilbert, Bernstein Transition, and Bernstein Gram Matrices on `[0, 1]`

Connects the canonical `L²([0, 1])` monomial Gram matrix `Matrix.hilbertMatrix ℝ n` to
`∫ x in Icc (0 : ℝ) 1, x ^ a * x ^ b`, constructs the upper-triangular Bernstein-to-monomial
change-of-basis matrix `Polynomial.bernsteinMatrix K`, proves invertibility of `B` and `B * S`, and
establishes the factorization `Polynomial.bernsteinGramMatrix L = B * S * Bᵀ`.

## Main declarations

* `Polynomial.integral_Icc_pow_mul_pow`.
* `Polynomial.bernsteinMatrix`, `Polynomial.bernsteinMatrix_apply_of_lt`,
  `Polynomial.bernsteinMatrix_apply_le`, `Polynomial.bernsteinMatrix_apply_sub`,
  `Polynomial.bernsteinPolynomial_eq_sum_bernsteinMatrix`,
  `Polynomial.isUnit_bernsteinMatrix_det`,
  `Polynomial.isUnit_bernsteinMatrix_mul_hilbertMatrix_det`.
* `Polynomial.bernsteinGramMatrix`, `Polynomial.bernsteinGramMatrix_apply`,
  `Polynomial.bernsteinGramMatrix_eq`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators Nat Matrix

namespace Polynomial

/-! ### Monomial `L²([0, 1])` integral formula -/

/-- Monomial inner product on `[0, 1]`, matching entry `(a, b)` of `Matrix.hilbertMatrix ℝ n`. -/
theorem integral_Icc_pow_mul_pow (a b : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ a * x ^ b = ((a : ℝ) + b + 1)⁻¹ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [← pow_add]
  rw [integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow, sub_zero]
  push_cast
  ring

/-! ### Bernstein change-of-basis matrix -/

/-- The `(K + 1) × (K + 1)` change-of-basis matrix whose `i`-th row lists the monomial
coefficients of `bernsteinPolynomial ℝ K i`. -/
def bernsteinMatrix (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j ↦ (bernsteinPolynomial ℝ K i).coeff j

@[simp]
theorem bernsteinMatrix_apply (K : ℕ) (i j : Fin (K + 1)) :
    bernsteinMatrix K i j = (bernsteinPolynomial ℝ K i).coeff j := (rfl)

private lemma bernsteinPolynomial_eq_sum_pow (K i : ℕ) :
    bernsteinPolynomial ℝ K i =
      ∑ l ∈ Finset.range (K - i + 1),
        C ((K.choose i : ℝ) * ((K - i).choose l : ℝ) * (-1 : ℝ) ^ (K - i - l)) *
          X ^ (K - l) := by
  by_cases hiK : i ≤ K
  · rw [bernsteinPolynomial, show (1 - X : ℝ[X]) = 1 + (-X) by ring, add_pow]
    simp_rw [one_pow, one_mul, mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlK : l ≤ K - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpow : i + (K - i - l) = K - l := by omega
    rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← map_pow,
      ← map_natCast C (K.choose i), ← map_natCast C ((K - i).choose l)]
    calc
      (C (K.choose i : ℝ) * X ^ i) *
          (C ((-1 : ℝ) ^ (K - i - l)) * X ^ (K - i - l) * C ((K - i).choose l : ℝ))
          = (C (K.choose i : ℝ) * C ((K - i).choose l : ℝ) * C ((-1 : ℝ) ^ (K - i - l))) *
              (X ^ i * X ^ (K - i - l)) := by ring
      _ = C ((K.choose i : ℝ) * ((K - i).choose l : ℝ) * (-1 : ℝ) ^ (K - i - l)) *
            X ^ (K - l) := by
          rw [← map_mul, ← map_mul, ← pow_add, hpow]
  · have hKlt : K < i := Nat.lt_of_not_ge hiK
    rw [bernsteinPolynomial.eq_zero_of_lt ℝ hKlt, show K - i = 0 by omega, Finset.range_one,
      sum_singleton, Nat.choose_eq_zero_of_lt hKlt]
    simp

theorem bernsteinMatrix_apply_of_lt (K : ℕ) {i j : Fin (K + 1)} (hij : j < i) :
    bernsteinMatrix K i j = 0 := by
  rw [bernsteinMatrix_apply, bernsteinPolynomial, mul_assoc, coeff_natCast_mul]
  have hcoeff : (X ^ (i : ℕ) * (1 - X : ℝ[X]) ^ (K - i)).coeff (j : ℕ) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hji
    · exact absurd (lt_of_lt_of_le hij hji) (lt_irrefl _)
    · rfl
  rw [hcoeff, mul_zero]

theorem bernsteinMatrix_apply_sub (K : ℕ) (i l : Fin (K + 1)) (hl : (l : ℕ) ≤ K - i) :
    bernsteinMatrix K i ⟨K - l, by omega⟩ =
      (K.choose i : ℝ) * ((K - i).choose l : ℝ) * (-1 : ℝ) ^ (K - i - l) := by
  rw [bernsteinMatrix_apply, bernsteinPolynomial_eq_sum_pow]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (l : ℕ)]
  · simp
  · intro m hm hml
    have hmle : m ≤ K - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : K - m ≠ K - (l : ℕ) := by omega
    simp [hne.symm]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hn

theorem bernsteinMatrix_apply_le (K : ℕ) {i j : Fin (K + 1)} (hij : i ≤ j) :
    bernsteinMatrix K i j =
      (-1 : ℝ) ^ ((j : ℕ) - i) * (K.choose i : ℝ) * ((K - i).choose ((j : ℕ) - i) : ℝ) := by
  have hjK : (j : ℕ) ≤ K := Nat.lt_succ_iff.mp j.isLt
  have hl_le : K - (j : ℕ) ≤ K - (i : ℕ) := by omega
  let l : Fin (K + 1) := ⟨K - j, by omega⟩
  have hj_eq : j = ⟨K - l, by omega⟩ := by
    ext
    simp only [l]
    omega
  nth_rw 1 [hj_eq]
  rw [bernsteinMatrix_apply_sub K i l hl_le]
  have hsub1 : K - (i : ℕ) - (l : ℕ) = (j : ℕ) - i := by
    simp only [l]
    omega
  have hsub2 : ((K - i).choose (l : ℕ) : ℝ) = ((K - i).choose ((j : ℕ) - i) : ℝ) := by
    congr 1
    rw [← Nat.choose_symm hl_le, hsub1]
  rw [hsub1, hsub2]
  ring

theorem bernsteinMatrix_diag (K : ℕ) (i : Fin (K + 1)) :
    bernsteinMatrix K i i = (K.choose i : ℝ) := by
  rw [bernsteinMatrix_apply_le K le_rfl]
  simp

theorem bernsteinPolynomial_eq_sum_bernsteinMatrix (K : ℕ) (i : Fin (K + 1)) :
    bernsteinPolynomial ℝ K i =
      ∑ j : Fin (K + 1), C (bernsteinMatrix K i j) * X ^ (j : ℕ) := by
  have hdeg : (bernsteinPolynomial ℝ K i).natDegree ≤ K := by
    rw [bernsteinPolynomial, ← map_natCast C (K.choose (i : ℕ)), mul_assoc]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_mul_le).trans ?_
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
    calc (X ^ (i : ℕ) : ℝ[X]).natDegree + ((1 - X : ℝ[X]) ^ (K - i)).natDegree
        ≤ i + (K - i) := by
          gcongr
          · exact natDegree_X_pow_le i
          · exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (K - i) h1X)
      _ = K := Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)
  rw [as_sum_range_C_mul_X_pow' (bernsteinPolynomial ℝ K i) (Nat.lt_succ_of_le hdeg),
    ← Fin.sum_univ_eq_sum_range (fun j ↦ C ((bernsteinPolynomial ℝ K i).coeff j) * X ^ j)]
  rfl

theorem isUnit_bernsteinMatrix_det (K : ℕ) : IsUnit (bernsteinMatrix K).det := by
  have htri : (bernsteinMatrix K).IsUpperTriangular := fun i j hij ↦
    bernsteinMatrix_apply_of_lt K hij
  rw [Matrix.det_of_isUpperTriangular htri]
  refine IsUnit.of_mul_eq_one (∏ i : Fin (K + 1), (bernsteinMatrix K i i)⁻¹) ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [bernsteinMatrix_diag]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne')

theorem isUnit_bernsteinMatrix_mul_hilbertMatrix_det (K : ℕ) :
    IsUnit (bernsteinMatrix K * Matrix.hilbertMatrix ℝ (K + 1)).det := by
  rw [Matrix.det_mul]
  exact (isUnit_bernsteinMatrix_det K).mul
    (Matrix.det_hilbertMatrix_ne_zero (K := ℝ) (K + 1)).isUnit


/-- The `(L + 1) × (L + 1)` Gram matrix of degree-`L` Bernstein polynomials on `[0, 1]`. -/
def bernsteinGramMatrix (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Icc (0 : ℝ) 1, (bernsteinPolynomial ℝ L i).eval x * (bernsteinPolynomial ℝ L j).eval x

@[simp]
theorem bernsteinGramMatrix_apply (L : ℕ) (i j : Fin (L + 1)) :
    bernsteinGramMatrix L i j =
      ∫ x in Icc (0 : ℝ) 1,
        (bernsteinPolynomial ℝ L i).eval x * (bernsteinPolynomial ℝ L j).eval x := (rfl)

theorem bernsteinGramMatrix_eq (L : ℕ) :
    bernsteinGramMatrix L =
      bernsteinMatrix L * Matrix.hilbertMatrix ℝ (L + 1) * (bernsteinMatrix L)ᵀ := by
  ext i j
  simp only [bernsteinGramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∀ x : ℝ, (bernsteinPolynomial ℝ L i).eval x =
      ∑ r : Fin (L + 1), bernsteinMatrix L i r * x ^ (r : ℕ) := fun x ↦ by
    rw [bernsteinPolynomial_eq_sum_bernsteinMatrix L i, eval_finsetSum]
    simp [eval_mul, eval_C, eval_pow, eval_X]
  have hR : ∀ x : ℝ, (bernsteinPolynomial ℝ L j).eval x =
      ∑ s : Fin (L + 1), bernsteinMatrix L j s * x ^ (s : ℕ) := fun x ↦ by
    rw [bernsteinPolynomial_eq_sum_bernsteinMatrix L j, eval_finsetSum]
    simp [eval_mul, eval_C, eval_pow, eval_X]
  have hcongr : ∀ x : ℝ, (bernsteinPolynomial ℝ L i).eval x * (bernsteinPolynomial ℝ L j).eval x =
      ∑ r : Fin (L + 1), ∑ s : Fin (L + 1),
        (bernsteinMatrix L i r * bernsteinMatrix L j s) * (x ^ (r : ℕ) * x ^ (s : ℕ)) := by
    intro x
    rw [hL x, hR x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hint : ∀ r s : Fin (L + 1),
      IntegrableOn (fun x : ℝ ↦
        (bernsteinMatrix L i r * bernsteinMatrix L j s) * (x ^ (r : ℕ) * x ^ (s : ℕ)))
        (Icc 0 1) volume :=
    fun r s ↦ (ContinuousOn.integrableOn_Icc (by fun_prop))
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s]
  simp_rw [integral_finsetSum _ fun s _ ↦ hint _ s, integral_const_mul, integral_Icc_pow_mul_pow]
  simp only [Matrix.hilbertMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring


end Polynomial
