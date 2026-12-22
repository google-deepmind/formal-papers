module

public import PaperLib.Analysis.Polynomial.DualBernstein.OrthogonalAtoms

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Univariate Dual Bernstein Basis and Jüttler's Cross-Degree Formula

Constructs Jüttler's (1998) explicit univariate dual Bernstein polynomials
`Polynomial.dualBernsteinPoly L j` on `[0, 1]`, proves exact `L²([0, 1])` biorthogonality and
uniqueness, derives the monomial-basis matrix inversion formula via `(B * S)⁻¹`, proves Jüttler's
cross-degree pairing formula against `bernsteinPolynomial ℝ K i`, and establishes the unit
integral and constant-sum (`L + 1`) identities.

## Main declarations

* `Polynomial.dualBernsteinCoeff`, `Polynomial.dualBernsteinPoly`,
  `Polynomial.dualBernsteinPoly_def`, `Polynomial.natDegree_dualBernsteinPoly_le`.
* `Polynomial.integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly`,
  `Polynomial.dualBernsteinPoly_eq_sum_inv_mul`,
  `Polynomial.eq_dualBernsteinPoly_of_integral_eq`.
* `Polynomial.integral_Icc_bernsteinPolynomial`,
  `Polynomial.integral_Icc_bernsteinPolynomial_mul_bernsteinPolynomial`,
  `Polynomial.integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly_general`.
* `Polynomial.integral_Icc_dualBernsteinPoly`, `Polynomial.sum_dualBernsteinPoly`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators Nat Matrix

namespace Polynomial

/-- Jüttler's (1998) explicit coefficient `C_{L, ℓ, j}` expressing the `j`-th dual Bernstein
polynomial `dualBernsteinPoly L j` in the degree-`L` Bernstein basis `bernsteinPolynomial ℝ L ℓ`. -/
def dualBernsteinCoeff (L ℓ j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j + ℓ) / ((L.choose j : ℝ) * (L.choose ℓ : ℝ)) *
    ∑ k ∈ Finset.range (min j ℓ + 1),
      (2 * (k : ℝ) + 1) * ((L + k + 1).choose (L - j) : ℝ) * ((L - k).choose (L - j) : ℝ) *
        ((L + k + 1).choose (L - ℓ) : ℝ) * ((L - k).choose (L - ℓ) : ℝ)

/-- Jüttler's explicit `j`-th dual Bernstein polynomial of degree `L` on `[0, 1]`. -/
def dualBernsteinPoly (L j : ℕ) : ℝ[X] :=
  ∑ ℓ : Fin (L + 1), C (dualBernsteinCoeff L ℓ j) * bernsteinPolynomial ℝ L ℓ

theorem dualBernsteinPoly_def (L j : ℕ) :
    dualBernsteinPoly L j =
      ∑ ℓ : Fin (L + 1), C (dualBernsteinCoeff L ℓ j) * bernsteinPolynomial ℝ L ℓ := (rfl)

theorem natDegree_dualBernsteinPoly_le (L j : ℕ) : (dualBernsteinPoly L j).natDegree ≤ L := by
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
  rw [dualBernsteinPoly_def]
  refine natDegree_sum_le_of_forall_le _ _ fun ℓ _ ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [bernsteinPolynomial, ← map_natCast C (L.choose (ℓ : ℕ)), mul_assoc]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  calc (X ^ (ℓ : ℕ) : ℝ[X]).natDegree + ((1 - X : ℝ[X]) ^ (L - ℓ)).natDegree
      ≤ (ℓ : ℕ) + (L - ℓ) := by
        gcongr
        · exact natDegree_X_pow_le _
        · exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (L - ℓ) h1X)
    _ = L := Nat.add_sub_of_le (Nat.lt_succ_iff.mp ℓ.isLt)

private lemma dualBernsteinCoeff_eq_atomMat_prod (L : ℕ) (ℓ j : Fin (L + 1)) :
    dualBernsteinCoeff L ℓ j =
      ((dualBernsteinAtomMat L)ᵀ *
        (Matrix.diagonal fun k : Fin (L + 1) ↦ (2 * (k : ℝ) + 1)) *
        dualBernsteinAtomMat L) ℓ j := by
  rw [dualBernsteinCoeff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Finset.mul_sum]
  have hdiag : ∀ x : Fin (L + 1),
      (∑ j_1 : Fin (L + 1), dualBernsteinAtomMat L j_1 ℓ * if j_1 = x then 2 * ↑↑j_1 + 1 else 0) =
        dualBernsteinAtomMat L x ℓ * (2 * (x : ℝ) + 1) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro k _ hkx
      simp [hkx]
    · simp
  simp_rw [hdiag]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (L + 1) ↦ (k : ℕ) ≤ min (j : ℕ) ℓ)]
  have hzero :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) ↦ ¬ (k : ℕ) ≤ min (j : ℕ) ℓ),
        dualBernsteinAtomMat L k ℓ * (2 * (k : ℝ) + 1) * dualBernsteinAtomMat L k j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hgt : ¬ (k : ℕ) ≤ min (j : ℕ) ℓ := (Finset.mem_filter.mp hk).2
    have hcases : ¬ (k : ℕ) ≤ ℓ ∨ ¬ (k : ℕ) ≤ j := by omega
    rcases hcases with h1 | h2
    · simp only [dualBernsteinAtomMat_apply, ite_eq_right h1, zero_mul]
    · simp only [dualBernsteinAtomMat_apply, ite_eq_right h2, mul_zero]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (k : Fin (L + 1)) _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
  · intro k₁ _ k₂ _ h
    exact Fin.ext h
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have hjL : (j : ℕ) < L + 1 := j.isLt
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only
      omega⟩, rfl⟩
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hkleℓ : (k : ℕ) ≤ ℓ := by omega
    have hklej : (k : ℕ) ≤ j := by omega
    have hsign : (-1 : ℝ) ^ (ℓ : ℕ) * (-1 : ℝ) ^ (j : ℕ) = (-1 : ℝ) ^ ((j : ℕ) + ℓ) := by
      rw [← pow_add, add_comm]
    simp only [dualBernsteinAtomMat_apply, ite_eq_left hkleℓ, ite_eq_left hklej]
    calc
      ((-1 : ℝ) ^ (ℓ : ℕ) * ((L + k + 1).choose (L - ℓ) : ℝ) *
          ((L - k).choose (L - ℓ) : ℝ) / (L.choose (ℓ : ℕ) : ℝ)) *
          (2 * (k : ℝ) + 1) *
          ((-1 : ℝ) ^ (j : ℕ) * ((L + k + 1).choose (L - j) : ℝ) *
            ((L - k).choose (L - j) : ℝ) / (L.choose (j : ℕ) : ℝ))
          = (-1 : ℝ) ^ ((j : ℕ) + ℓ) / ((L.choose (j : ℕ) : ℝ) * (L.choose (ℓ : ℕ) : ℝ)) *
              ((2 * (k : ℝ) + 1) * ((L + k + 1).choose (L - j) : ℝ) *
                ((L - k).choose (L - j) : ℝ) * ((L + k + 1).choose (L - ℓ) : ℝ) *
                ((L - k).choose (L - ℓ) : ℝ)) := by
            rw [← hsign]
            ring

private lemma bernsteinGramMatrix_mul_dualCoeff_eq_one (L : ℕ) :
    bernsteinGramMatrix L * Matrix.of (fun ℓ j : Fin (L + 1) ↦ dualBernsteinCoeff L ℓ j) = 1 := by
  let A := dualBernsteinAtomMat L
  let G := bernsteinGramMatrix L
  let Dinv : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
    Matrix.diagonal fun k : Fin (L + 1) ↦ (2 * (k : ℝ) + 1)
  have hDDinv : (Matrix.diagonal fun k : Fin (L + 1) ↦ (2 * (k : ℝ) + 1)⁻¹) * Dinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Dinv, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ (by positivity)]
    · simp [hij]
  have hright : A * (G * Aᵀ * Dinv) = 1 := by
    calc
      A * (G * Aᵀ * Dinv)
          = (A * G * Aᵀ) * Dinv := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal fun k : Fin (L + 1) ↦ (2 * (k : ℝ) + 1)⁻¹) * Dinv := by
          rw [dualBernsteinAtomMat_mul_gram_mul_transpose L]
      _ = 1 := hDDinv
  have hleft : (G * Aᵀ * Dinv) * A = 1 := mul_eq_one_comm.mp hright
  have hC : Matrix.of (fun ℓ j : Fin (L + 1) ↦ dualBernsteinCoeff L ℓ j) = Aᵀ * Dinv * A := by
    ext ℓ j
    exact dualBernsteinCoeff_eq_atomMat_prod L ℓ j
  rw [hC, show G * (Aᵀ * Dinv * A) = (G * Aᵀ * Dinv) * A by simp only [Matrix.mul_assoc], hleft]

/-- Exact biorthogonality of the degree-`L` Bernstein basis and Jüttler's dual Bernstein basis on
`[0, 1]`. -/
theorem integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly (L : ℕ) (i j : Fin (L + 1)) :
    ∫ x in Icc (0 : ℝ) 1,
      (bernsteinPolynomial ℝ L i).eval x * (dualBernsteinPoly L j).eval x =
      if i = j then 1 else 0 := by
  have hcongr : ∀ x : ℝ,
      (bernsteinPolynomial ℝ L i).eval x * (dualBernsteinPoly L j).eval x =
        ∑ ℓ : Fin (L + 1), dualBernsteinCoeff L ℓ j *
          ((bernsteinPolynomial ℝ L i).eval x * (bernsteinPolynomial ℝ L ℓ).eval x) := by
    intro x
    rw [dualBernsteinPoly_def, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [eval_mul, eval_C]
    ring
  have hint : ∀ ℓ : Fin (L + 1),
      IntegrableOn (fun x : ℝ ↦ dualBernsteinCoeff L ℓ j *
        ((bernsteinPolynomial ℝ L i).eval x * (bernsteinPolynomial ℝ L ℓ).eval x))
        (Icc 0 1) volume :=
    fun ℓ ↦ (((bernsteinPolynomial ℝ L i).continuous.mul
      (bernsteinPolynomial ℝ L ℓ).continuous).const_mul _).continuousOn.integrableOn_Icc
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
    integral_finsetSum _ fun ℓ _ ↦ hint ℓ]
  simp_rw [integral_const_mul]
  have hmat := congrArg (fun M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ ↦ M i j)
    (bernsteinGramMatrix_mul_dualCoeff_eq_one L)
  simpa only [Matrix.mul_apply, bernsteinGramMatrix_apply, Matrix.of_apply, Matrix.one_apply,
    mul_comm] using hmat

/-- Representation of `dualBernsteinPoly L j` in the monomial basis via `(B * S)⁻¹`. -/
theorem dualBernsteinPoly_eq_sum_inv_mul (L : ℕ) (j : Fin (L + 1)) :
    dualBernsteinPoly L j =
      ∑ r : Fin (L + 1),
        C (((bernsteinMatrix L * Matrix.hilbertMatrix ℝ (L + 1))⁻¹) r j) * X ^ (r : ℕ) := by
  let B := bernsteinMatrix L
  let S := Matrix.hilbertMatrix ℝ (L + 1)
  let Cmat := Matrix.of fun ℓ m : Fin (L + 1) ↦ dualBernsteinCoeff L ℓ m
  have hBS_inv : (B * S)⁻¹ = Bᵀ * Cmat := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (B * S) * (Bᵀ * Cmat) = (B * S * Bᵀ) * Cmat := by simp only [Matrix.mul_assoc]
      _ = bernsteinGramMatrix L * Cmat := by rw [bernsteinGramMatrix_eq L]
      _ = 1 := bernsteinGramMatrix_mul_dualCoeff_eq_one L
  rw [dualBernsteinPoly_def]
  simp_rw [bernsteinPolynomial_eq_sum_bernsteinMatrix L _, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [← map_mul, ← map_sum]
  congr 1
  have hcol := congrArg (fun M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ ↦ M r j) hBS_inv
  rw [hcol, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by
    simp [B, Cmat, Matrix.transpose_apply, mul_comm]

private lemma eq_zero_of_integral_bernsteinPolynomial_mul_eq_zero {L : ℕ} {D : ℝ[X]}
    (hDdeg : D.natDegree ≤ L)
    (hint : ∀ i : Fin (L + 1),
      ∫ x in Icc (0 : ℝ) 1, (bernsteinPolynomial ℝ L i).eval x * D.eval x = 0) :
    D = 0 := by
  have hDsum : D = ∑ r : Fin (L + 1), C (D.coeff r) * X ^ (r : ℕ) := by
    conv_lhs =>
      rw [as_sum_range_C_mul_X_pow' D (Nat.lt_succ_of_le hDdeg),
        ← Fin.sum_univ_eq_sum_range (fun r ↦ C (D.coeff r) * X ^ r)]
  let v : Fin (L + 1) → ℝ := fun r ↦ D.coeff r
  have hBSv : (bernsteinMatrix L * Matrix.hilbertMatrix ℝ (L + 1)).mulVec v = 0 := by
    ext i
    have hBi : ∀ x : ℝ, (bernsteinPolynomial ℝ L i).eval x =
        ∑ s : Fin (L + 1), bernsteinMatrix L i s * x ^ (s : ℕ) := fun x ↦ by
      rw [bernsteinPolynomial_eq_sum_bernsteinMatrix L i, eval_finsetSum]
      simp [eval_mul, eval_C, eval_pow, eval_X]
    have hDx : ∀ x : ℝ, D.eval x = ∑ r : Fin (L + 1), v r * x ^ (r : ℕ) := fun x ↦ by
      conv_lhs => rw [hDsum]
      simp [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, v]
    have hmul : ∫ x in Icc (0 : ℝ) 1, (bernsteinPolynomial ℝ L i).eval x * D.eval x =
        ((bernsteinMatrix L * Matrix.hilbertMatrix ℝ (L + 1)).mulVec v) i := by
      have hcongr : ∀ x : ℝ, (bernsteinPolynomial ℝ L i).eval x * D.eval x =
          ∑ s : Fin (L + 1), ∑ r : Fin (L + 1),
            (bernsteinMatrix L i s * v r) * (x ^ (s : ℕ) * x ^ (r : ℕ)) := fun x ↦ by
        rw [hBi x, hDx x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hterm : ∀ s r : Fin (L + 1),
          IntegrableOn (fun x : ℝ ↦ (bernsteinMatrix L i s * v r) * (x ^ (s : ℕ) * x ^ (r : ℕ)))
            (Icc 0 1) volume := fun s r ↦
        (((continuous_pow (s : ℕ)).mul
          (continuous_pow (r : ℕ))).const_mul _).continuousOn.integrableOn_Icc
      rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
        integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun r _ ↦ hterm s r]
      simp_rw [integral_finsetSum _ fun r _ ↦ hterm _ r, integral_const_mul,
        integral_Icc_pow_mul_pow]
      simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.hilbertMatrix_apply, dotProduct,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    simp [← hmul, hint i]
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero
    (isUnit_bernsteinMatrix_mul_hilbertMatrix_det L).ne_zero hBSv
  rw [hDsum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr := congrFun hv0 r
  simp [v] at hr
  simp [hr]

/-- Uniqueness of the dual Bernstein polynomial among polynomials of degree `≤ L`. -/
theorem eq_dualBernsteinPoly_of_integral_eq (L : ℕ) (j : Fin (L + 1)) {P : ℝ[X]}
    (hdeg : P.natDegree ≤ L)
    (hint : ∀ i : Fin (L + 1),
      ∫ x in Icc (0 : ℝ) 1, (bernsteinPolynomial ℝ L i).eval x * P.eval x =
        if i = j then 1 else 0) :
    P = dualBernsteinPoly L j := by
  refine sub_eq_zero.mp (eq_zero_of_integral_bernsteinPolynomial_mul_eq_zero
    ((natDegree_sub_le _ _).trans (max_le hdeg (natDegree_dualBernsteinPoly_le L j))) fun i ↦ ?_)
  have hcongr : ∀ x : ℝ, (bernsteinPolynomial ℝ L i).eval x * (P - dualBernsteinPoly L j).eval x =
      (bernsteinPolynomial ℝ L i).eval x * P.eval x -
        (bernsteinPolynomial ℝ L i).eval x * (dualBernsteinPoly L j).eval x := fun x ↦ by
    simp [mul_sub]
  have h1 : IntegrableOn (fun x : ℝ ↦ (bernsteinPolynomial ℝ L i).eval x * P.eval x)
      (Icc 0 1) volume :=
    ((bernsteinPolynomial ℝ L i).continuous.mul P.continuous).continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (fun x : ℝ ↦
      (bernsteinPolynomial ℝ L i).eval x * (dualBernsteinPoly L j).eval x)
      (Icc 0 1) volume :=
    ((bernsteinPolynomial ℝ L i).continuous.mul
      (dualBernsteinPoly L j).continuous).continuousOn.integrableOn_Icc
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x, integral_sub h1 h2,
    hint i, integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly L i j, sub_self]

theorem integral_Icc_bernsteinPolynomial (K : ℕ) (i : Fin (K + 1)) :
    ∫ x in Icc (0 : ℝ) 1, (bernsteinPolynomial ℝ K i).eval x = ((K + 1 : ℕ) : ℝ)⁻¹ := by
  have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
  have hcongr : ∀ x : ℝ, (bernsteinPolynomial ℝ K i).eval x =
      (K.choose (i : ℕ) : ℝ) * (x ^ (i : ℕ) * (1 - x) ^ (K - i)) := fun x ↦ by
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x, integral_const_mul,
    integral_Icc_pow_mul_one_sub_pow]
  have hch : (K.choose (i : ℕ) : ℝ) * (((i : ℕ)! : ℝ) * ((K - i)! : ℝ)) = (K ! : ℝ) := by
    exact_mod_cast (by
      rw [← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hiK : K.choose i * (i ! * (K - i)!) = K !)
  have hadd : (i : ℕ) + (K - i) + 1 = K + 1 := by omega
  rw [hadd, Nat.factorial_succ]
  push_cast
  have hK_ne : (K ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hK1_ne : ((K : ℝ) + 1) ≠ 0 := by positivity
  calc
    (K.choose (i : ℕ) : ℝ) * (((i : ℕ)! : ℝ) * ((K - i)! : ℝ) / (((K : ℝ) + 1) * (K ! : ℝ)))
        = ((K.choose (i : ℕ) : ℝ) * (((i : ℕ)! : ℝ) * ((K - i)! : ℝ))) /
            (((K : ℝ) + 1) * (K ! : ℝ)) := by ring
    _ = (K ! : ℝ) / (((K : ℝ) + 1) * (K ! : ℝ)) := by rw [hch]
    _ = ((K : ℝ) + 1)⁻¹ := by field_simp [hK_ne, hK1_ne]

theorem integral_Icc_bernsteinPolynomial_mul_bernsteinPolynomial (K L : ℕ) (i : Fin (K + 1))
    (ℓ : Fin (L + 1)) :
    ∫ x in Icc (0 : ℝ) 1,
      (bernsteinPolynomial ℝ K i).eval x * (bernsteinPolynomial ℝ L ℓ).eval x =
      (K.choose (i : ℕ) : ℝ) * (L.choose (ℓ : ℕ) : ℝ) /
        (((K + L + 1 : ℕ) : ℝ) * ((K + L).choose ((i : ℕ) + ℓ) : ℝ)) := by
  have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
  have hℓL : (ℓ : ℕ) ≤ L := Nat.lt_succ_iff.mp ℓ.isLt
  have hcongr : ∀ x : ℝ,
      (bernsteinPolynomial ℝ K i).eval x * (bernsteinPolynomial ℝ L ℓ).eval x =
        ((K.choose (i : ℕ) : ℝ) * (L.choose (ℓ : ℕ) : ℝ)) *
          (x ^ ((i : ℕ) + ℓ) * (1 - x) ^ (K - i + (L - ℓ))) := fun x ↦ by
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
    rw [pow_add, pow_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x, integral_const_mul,
    integral_Icc_pow_mul_one_sub_pow]
  have hsub : K - (i : ℕ) + (L - ℓ) = K + L - ((i : ℕ) + ℓ) := by omega
  have hadd : (i : ℕ) + ℓ + (K - i + (L - ℓ)) + 1 = K + L + 1 := by omega
  have hch : ((K + L).choose ((i : ℕ) + ℓ) : ℝ) *
      ((((i : ℕ) + ℓ)! : ℝ) * ((K + L - ((i : ℕ) + ℓ))! : ℝ)) = ((K + L)! : ℝ) := by
    exact_mod_cast (by
      rw [← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : (i : ℕ) + ℓ ≤ K + L) :
        (K + L).choose (i + ℓ) * ((i + ℓ)! * (K + L - (i + ℓ))!) = (K + L)!)
  rw [hadd, hsub, Nat.factorial_succ (K + L)]
  push_cast
  have hch_ne : ((K + L).choose ((i : ℕ) + ℓ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← hch]
  have h1 : (((K : ℝ) + L + 1) * (((K + L).choose ((i : ℕ) + ℓ) : ℝ) *
      ((((i : ℕ) + ℓ)! : ℝ) * ((K + L - ((i : ℕ) + ℓ))! : ℝ)))) ≠ 0 := by
    have hfac1 : (((i : ℕ) + ℓ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((K + L - ((i : ℕ) + ℓ))! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    positivity
  field_simp [hch_ne, h1]

/-- **Jüttler's cross-degree formula** for integrating `bernsteinPolynomial ℝ K i` against
`dualBernsteinPoly L j` on `[0, 1]`. -/
theorem integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly_general (K L : ℕ)
    (i : Fin (K + 1)) (j : Fin (L + 1)) :
    ∫ x in Icc (0 : ℝ) 1,
      (bernsteinPolynomial ℝ K i).eval x * (dualBernsteinPoly L j).eval x =
      (K.choose (i : ℕ) : ℝ) / (((K + L + 1 : ℕ) : ℝ) * (L.choose (j : ℕ) : ℝ)) *
        ∑ ℓ : Fin (L + 1), ((-1 : ℝ) ^ ((j : ℕ) + ℓ) / ((K + L).choose ((i : ℕ) + ℓ) : ℝ)) *
          ∑ k ∈ Finset.range (min (j : ℕ) ℓ + 1),
            (2 * (k : ℝ) + 1) * ((L + k + 1).choose (L - j) : ℝ) * ((L - k).choose (L - j) : ℝ) *
              ((L + k + 1).choose (L - ℓ) : ℝ) * ((L - k).choose (L - ℓ) : ℝ) := by
  have hcongr : ∀ x : ℝ,
      (bernsteinPolynomial ℝ K i).eval x * (dualBernsteinPoly L j).eval x =
        ∑ ℓ : Fin (L + 1), dualBernsteinCoeff L ℓ j *
          ((bernsteinPolynomial ℝ K i).eval x * (bernsteinPolynomial ℝ L ℓ).eval x) := fun x ↦ by
    rw [dualBernsteinPoly_def, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [eval_mul, eval_C]
    ring
  have hint : ∀ ℓ : Fin (L + 1),
      IntegrableOn (fun x : ℝ ↦ dualBernsteinCoeff L ℓ j *
        ((bernsteinPolynomial ℝ K i).eval x * (bernsteinPolynomial ℝ L ℓ).eval x))
        (Icc 0 1) volume :=
    fun ℓ ↦ (((bernsteinPolynomial ℝ K i).continuous.mul
      (bernsteinPolynomial ℝ L ℓ).continuous).const_mul _).continuousOn.integrableOn_Icc
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
    integral_finsetSum _ fun ℓ _ ↦ hint ℓ]
  simp_rw [integral_const_mul, integral_Icc_bernsteinPolynomial_mul_bernsteinPolynomial K L i _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hjL : (j : ℕ) ≤ L := Nat.lt_succ_iff.mp j.isLt
  have hℓL : (ℓ : ℕ) ≤ L := Nat.lt_succ_iff.mp ℓ.isLt
  have hch_ℓ : (L.choose (ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hℓL).ne'
  have hch_j : (L.choose (j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjL).ne'
  rw [dualBernsteinCoeff]
  field_simp [hch_ℓ, hch_j]

/-- Every dual Bernstein polynomial `dualBernsteinPoly L j` integrates to `1` on `[0, 1]`. -/
theorem integral_Icc_dualBernsteinPoly (L : ℕ) (j : Fin (L + 1)) :
    ∫ x in Icc (0 : ℝ) 1, (dualBernsteinPoly L j).eval x = 1 := by
  have hsum : (fun x : ℝ ↦ (dualBernsteinPoly L j).eval x) =
      fun x ↦ ∑ i : Fin (L + 1), (bernsteinPolynomial ℝ L i).eval x *
        (dualBernsteinPoly L j).eval x := by
    ext x
    rw [← Finset.sum_mul, ← eval_finsetSum, Fin.sum_univ_eq_sum_range,
      bernsteinPolynomial.sum ℝ L, eval_one, one_mul]
  have hint : ∀ i : Fin (L + 1),
      IntegrableOn (fun x : ℝ ↦ (bernsteinPolynomial ℝ L i).eval x *
        (dualBernsteinPoly L j).eval x) (Icc 0 1) volume :=
    fun i ↦ ((bernsteinPolynomial ℝ L i).continuous.mul
      (dualBernsteinPoly L j).continuous).continuousOn.integrableOn_Icc
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly L _ j]
  simp

/-- The sum of the degree-`L` dual Bernstein polynomials is the constant `L + 1`. -/
theorem sum_dualBernsteinPoly (L : ℕ) :
    ∑ j : Fin (L + 1), dualBernsteinPoly L j = C ((L + 1 : ℕ) : ℝ) := by
  have hPdeg : (∑ j : Fin (L + 1), dualBernsteinPoly L j).natDegree ≤ L :=
    natDegree_sum_le_of_forall_le _ _ fun j _ ↦ natDegree_dualBernsteinPoly_le L j
  refine sub_eq_zero.mp (eq_zero_of_integral_bernsteinPolynomial_mul_eq_zero
    ((natDegree_sub_le _ _).trans (max_le hPdeg (by simp))) fun i ↦ ?_)
  have hcongr : ∀ x : ℝ,
      (bernsteinPolynomial ℝ L i).eval x *
          (∑ j : Fin (L + 1), dualBernsteinPoly L j - C ((L + 1 : ℕ) : ℝ)).eval x =
        (∑ j : Fin (L + 1), (bernsteinPolynomial ℝ L i).eval x *
          (dualBernsteinPoly L j).eval x) -
          ((L + 1 : ℕ) : ℝ) * (bernsteinPolynomial ℝ L i).eval x := fun x ↦ by
    simp only [eval_sub, eval_finsetSum, eval_C]
    rw [mul_sub, Finset.mul_sum]
    ring
  have hint1 : ∀ j : Fin (L + 1),
      IntegrableOn (fun x : ℝ ↦ (bernsteinPolynomial ℝ L i).eval x *
        (dualBernsteinPoly L j).eval x) (Icc 0 1) volume :=
    fun j ↦ ((bernsteinPolynomial ℝ L i).continuous.mul
      (dualBernsteinPoly L j).continuous).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun x : ℝ ↦
      ((L + 1 : ℕ) : ℝ) * (bernsteinPolynomial ℝ L i).eval x) (Icc 0 1) volume :=
    ((bernsteinPolynomial ℝ L i).continuous.const_mul _).continuousOn.integrableOn_Icc
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
    integral_sub (integrable_finsetSum _ fun j _ ↦ hint1 j) hint2,
    integral_finsetSum _ fun j _ ↦ hint1 j, integral_const_mul,
    integral_Icc_bernsteinPolynomial L i]
  simp_rw [integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly L i _]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_inv_cancel₀ (by positivity), sub_self]

end Polynomial

