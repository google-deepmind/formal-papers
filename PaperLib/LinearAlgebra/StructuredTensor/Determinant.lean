module

public import PaperLib.LinearAlgebra.StructuredTensor.GeneralProduct
public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.ZeroLocus

import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition

/-!
# Determinants of Cubic Tensors via Multivariate Resultants

Theory of the Hu–Huang–Ling–Qi (2013) resultant determinant of an order-`m`, dimension-`n` cubic
tensor `A : CubicTensor m n R` over an arbitrary commutative ring `R`, built on
`PaperLib.LinearAlgebra.StructuredTensor.GeneralProduct` and
`PaperLib.RingTheory.MvPolynomial.MacaulayResultant.ZeroLocus`.

## Main declarations

* `CubicTensor.det`, `CubicTensor.det_def`, `CubicTensor.det_eq_multivariateResultant`,
  `CubicTensor.det_of_dimension_zero`, `CubicTensor.det_castOrder`, `CubicTensor.map_det`:
  resultant-based tensor determinant, order-cast invariance, and ring-homomorphism functoriality.
* `CubicTensor.det_two_eq_toMatrix_det`, `CubicTensor.det_ofMatrix`,
  `CubicTensor.det_eq_zero_iff`: order-2 coincidence with `Matrix.det` and projective contraction
  zero-locus theorem over algebraically closed fields.
* `CubicTensor.det_diagonal`, `CubicTensor.det_identity`: Hu–Huang–Ling–Qi (2013) diagonal and
  identity tensor determinant formulas.
* `CubicTensor.det_genProd`, `CubicTensor.det_ofMatrix_genProd_ofMatrix_eq`,
  `CubicTensor.det_ofMatrix_genProd_ofMatrix`, `CubicTensor.det_allModeMatrixProd`,
  `CubicTensor.det_allModeMatrixProd_of_det_eq_one`, `CubicTensor.IsPermCongruent.det_eq`:
  Shao–Shan–Zhang (2013) multiplicativity under `genProd`, Shao's (2013) two-sided matrix product
  identities, all-mode congruence scaling, unimodular invariance, and permutational congruence
  invariance.
* `CubicTensor.det_diagonal_three_two_witness`,
  `CubicTensor.det_allModeMatrixProd_three_two_witness`,
  `CubicTensor.det_allModeMatrixProd_three_two_singular_witness`,
  `CubicTensor.exists_det_ne_zero_and_eq_zero_three_two`: explicit order-3, dimension-2 witnesses.

## References

* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace CubicTensor

open PaperLib.CubicTensor

/-! ### Section 1: Definition, order cast, and ring-homomorphism functoriality -/

section Defs
variable {m m₁ m₂ n : ℕ} {R : Type*} [CommRing R]

/-- Resultant determinant of an order-`m`, dimension-`n` cubic tensor `A : CubicTensor m n R`,
defined for `2 ≤ m` and `1 ≤ n` as the Macaulay multivariate resultant of its degree-`(m - 1)`
homogeneous slice polynomials `PaperLib.CubicTensor.sliceHomogPoly A` (`1` when `2 ≤ m` and
`n = 0`, and `0` when `m < 2`). -/
@[expose] noncomputable def det (A : CubicTensor m n R) : R :=
  if hm : 2 ≤ m then
    if hn : 1 ≤ n then
      PaperLib.MvPolynomial.multivariateResultant hn
        (fun _ : Fin n ↦ Nat.le_sub_of_add_le (a := 1) (b := 1) hm) (sliceHomogPoly A)
    else 1
  else 0

theorem det_def (A : CubicTensor m n R) :
    A.det = if hm : 2 ≤ m then
      if hn : 1 ≤ n then
        PaperLib.MvPolynomial.multivariateResultant hn
          (fun _ : Fin n ↦ Nat.le_sub_of_add_le (a := 1) (b := 1) hm) (sliceHomogPoly A)
      else 1
    else 0 := rfl

/-- Explicit expression of `A.det` as the Macaulay multivariate resultant of `sliceHomogPoly A`
when `2 ≤ m` and `1 ≤ n`. -/
theorem det_eq_multivariateResultant (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n R) :
    A.det = PaperLib.MvPolynomial.multivariateResultant hn
      (fun _ : Fin n ↦ Nat.le_sub_of_add_le (a := 1) (b := 1) hm) (sliceHomogPoly A) := by
  simp only [det_def, hm, hn, ↓reduceDIte]

/-- In ambient dimension `n = 0`, any cubic tensor of order `2 ≤ m` has determinant `1` (matching
the empty product and the `0 × 0` matrix determinant). -/
theorem det_of_dimension_zero (hm : 2 ≤ m) (A : CubicTensor m 0 R) : A.det = 1 := by
  simp [det_def, hm]

/-- `det` is invariant under `castOrder`. -/
@[simp, grind =] theorem det_castOrder (h : m₁ = m₂) (A : CubicTensor m₁ n R) :
    (castOrder h A).det = A.det := by
  subst h; rfl

/-- Ring-homomorphism functoriality of `det` for tensors of order `2 ≤ m`. -/
theorem map_det {S : Type*} [CommRing S] (hm : 2 ≤ m) (φ : R →+* S) (A : CubicTensor m n R) :
    φ A.det = det (fun idx ↦ φ (A idx)) := by
  by_cases hn : 1 ≤ n
  · have hm1 : 1 ≤ m := by omega
    rw [det_eq_multivariateResultant hm hn, det_eq_multivariateResultant hm hn,
      PaperLib.MvPolynomial.map_multivariateResultant]
    congr 1; funext i
    rw [sliceHomogPoly_eq_of_pos hm1, sliceHomogPoly_eq_of_pos hm1, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, MvPolynomial.map_C, map_prod, MvPolynomial.map_X]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [det_of_dimension_zero hm, det_of_dimension_zero hm, map_one]

end Defs

/-! ### Section 2: Order-2 coincidence, zero locus, and diagonal formulas -/

section CoreLaws

/-- For every order-2 cubic tensor `A : CubicTensor 2 n R` (for all `n : ℕ`, including `n = 0`),
`A.det` coincides with the classical matrix determinant `A.toMatrix.det`. -/
theorem det_two_eq_toMatrix_det {n : ℕ} {R : Type*} [CommRing R] (A : CubicTensor 2 n R) :
    A.det = A.toMatrix.det := by
  by_cases hn : 1 ≤ n
  · rw [det_eq_multivariateResultant (le_refl 2) hn,
      PaperLib.MvPolynomial.multivariateResultant_one_eq_det hn
        (fun i ↦ isHomogeneous_sliceHomogPoly (by decide) A i)]
    congr 1
    ext i j
    exact coeff_sliceHomogPoly_two A i j
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [det_of_dimension_zero (le_refl 2)]
    simp

/-- Viewing an `n × n` matrix `M` as an order-2 cubic tensor preserves its determinant. -/
@[simp, grind =] theorem det_ofMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : (ofMatrix M).det = M.det := by
  rw [det_two_eq_toMatrix_det, toMatrix_ofMatrix]

/-- Over an algebraically closed field `K`, an order-`m` (`2 ≤ m`), dimension-`n` (`1 ≤ n`) cubic
tensor `A` has `A.det = 0` iff `A.vecContract x = 0` admits a nonzero solution `x ≠ 0`. -/
theorem det_eq_zero_iff {m n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n K) :
    A.det = 0 ↔ ∃ x : Fin n → K, x ≠ 0 ∧ A.vecContract x = 0 := by
  have hm1 : 1 ≤ m := by omega
  rw [det_eq_multivariateResultant hm hn,
    PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff hn
      (fun _ ↦ Nat.le_sub_of_add_le (a := 1) (b := 1) hm)
      (fun i ↦ isHomogeneous_sliceHomogPoly hm1 A i)]
  simp only [eval_sliceHomogPoly hm1, funext_iff, Pi.zero_apply]

/-- Determinant formula for a diagonal cubic tensor of order `2 ≤ m` (for all `n : ℕ`):
`(diagonal d).det = ∏ i : Fin n, (d i) ^ ((m - 1) ^ (n - 1))`. -/
theorem det_diagonal {m n : ℕ} {R : Type*} [CommRing R] (hm : 2 ≤ m) (d : Fin n → R) :
    (diagonal (m := m) d).det = ∏ i : Fin n, (d i) ^ ((m - 1) ^ (n - 1)) := by
  by_cases hn : 1 ≤ n
  · have hm1 : 1 ≤ m := by omega
    rw [det_eq_multivariateResultant hm hn,
      show sliceHomogPoly (diagonal (m := m) d) = fun i : Fin n ↦
        MvPolynomial.C (d i) * (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (m - 1) from
        funext (sliceHomogPoly_diagonal hm1 d)]
    exact PaperLib.MvPolynomial.multivariateResultant_diagonal_const hn
      (Nat.le_sub_of_add_le (a := 1) (b := 1) hm) d
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [det_of_dimension_zero hm]

/-- The order-`m` (`2 ≤ m`), dimension-`n` identity cubic tensor has determinant `1`. -/
@[simp, grind =] theorem det_identity {m n : ℕ} {R : Type*} [CommRing R] (hm : 2 ≤ m) :
    (identity m n : CubicTensor m n R).det = 1 := by
  rw [identity_def, det_diagonal hm]
  simp

end CoreLaws

/-! ### Section 3: Multiplicativity under `genProd` and congruence laws -/

section MultiplicativityAndCongruence
variable {m k n : ℕ} {R : Type*} [CommRing R]

/-- Multiplicativity of the tensor determinant under Shao's general product (`2 ≤ m`, `2 ≤ k`,
`1 ≤ n`): `(genProd A B).det = A.det ^ ((k - 1) ^ (n - 1)) * B.det ^ ((m - 1) ^ n)`. -/
theorem det_genProd (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (A : CubicTensor m n R) (B : CubicTensor k n R) :
    (genProd A B).det = A.det ^ ((k - 1) ^ (n - 1)) * B.det ^ ((m - 1) ^ n) := by
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  have hd₁ : 1 ≤ m - 1 := Nat.le_sub_of_add_le (a := 1) (b := 1) hm
  have hd₂ : 1 ≤ k - 1 := Nat.le_sub_of_add_le (a := 1) (b := 1) hk
  have hmk : 2 ≤ (m - 1) * (k - 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul hd₁ hd₂)
  rw [det_eq_multivariateResultant hmk hn, det_eq_multivariateResultant hm hn,
    det_eq_multivariateResultant hk hn,
    show sliceHomogPoly (genProd A B) =
      fun i ↦ MvPolynomial.aeval (sliceHomogPoly B) (sliceHomogPoly A i) from
      funext (sliceHomogPoly_genProd hm1 hk1 A B)]
  exact PaperLib.MvPolynomial.multivariateResultant_comp hn hd₁ hd₂
    (fun i ↦ isHomogeneous_sliceHomogPoly hm1 A i)
    (fun i ↦ isHomogeneous_sliceHomogPoly hk1 B i)

/-- Explicit determinant formula for a two-sided matrix general product `Q₁ · A · Q₂` (`2 ≤ m`,
`1 ≤ n`). -/
theorem det_ofMatrix_genProd_ofMatrix_eq (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n R)
    (Q₁ Q₂ : Matrix (Fin n) (Fin n) R) :
    (genProd (genProd (ofMatrix Q₁) A) (ofMatrix Q₂)).det =
      Q₁.det ^ ((m - 1) ^ (n - 1)) * A.det * Q₂.det ^ ((m - 1) ^ n) := by
  have hm' : 2 ≤ (2 - 1) * (m - 1) + 1 := by omega
  rw [det_genProd hm' (le_refl 2) hn, det_genProd (le_refl 2) hm hn, det_ofMatrix, det_ofMatrix]
  have hsub : ((2 - 1) * (m - 1) + 1) - 1 = m - 1 := by omega
  rw [hsub]
  simp only [show 2 - 1 = 1 from rfl, one_pow, pow_one]

/-- Factorization of the determinant of `Q₁ · A · Q₂` through the identity tensor (`2 ≤ m`,
`1 ≤ n`). -/
theorem det_ofMatrix_genProd_ofMatrix (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n R)
    (Q₁ Q₂ : Matrix (Fin n) (Fin n) R) :
    (genProd (genProd (ofMatrix Q₁) A) (ofMatrix Q₂)).det =
      (genProd (genProd (ofMatrix Q₁) (identity m n : CubicTensor m n R)) (ofMatrix Q₂)).det *
        A.det := by
  rw [det_ofMatrix_genProd_ofMatrix_eq hm hn A Q₁ Q₂,
    det_ofMatrix_genProd_ofMatrix_eq hm hn (identity m n) Q₁ Q₂, det_identity hm]
  ring

/-- Congruence scaling law for `det` under `allModeMatrixProd` (`2 ≤ m`, `1 ≤ n`):
`(A.allModeMatrixProd Q).det = Q.det ^ (m * (m - 1) ^ (n - 1)) * A.det`. -/
theorem det_allModeMatrixProd (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n R)
    (Q : Matrix (Fin n) (Fin n) R) :
    (A.allModeMatrixProd Q).det = Q.det ^ (m * (m - 1) ^ (n - 1)) * A.det := by
  rw [allModeMatrixProd_eq_genProd (by omega : 1 ≤ m), det_castOrder,
    det_ofMatrix_genProd_ofMatrix_eq hm hn A Q Qᵀ, Matrix.det_transpose]
  have hexp : (m - 1) ^ (n - 1) + (m - 1) ^ n = m * (m - 1) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    calc (m - 1) ^ (n - 1) + (m - 1) ^ (n - 1) * (m - 1)
        = (1 + (m - 1)) * (m - 1) ^ (n - 1) := by ring
      _ = m * (m - 1) ^ (n - 1) := by rw [show 1 + (m - 1) = m by omega]
  calc Q.det ^ ((m - 1) ^ (n - 1)) * A.det * Q.det ^ ((m - 1) ^ n)
      = (Q.det ^ ((m - 1) ^ (n - 1)) * Q.det ^ ((m - 1) ^ n)) * A.det := by ring
    _ = Q.det ^ (m * (m - 1) ^ (n - 1)) * A.det := by rw [← pow_add, hexp]

/-- Unimodular matrices (`Q.det = 1`) preserve the determinant of any cubic tensor of order `2 ≤ m`
(for all `n : ℕ`, including `n = 0`). -/
theorem det_allModeMatrixProd_of_det_eq_one (hm : 2 ≤ m) (A : CubicTensor m n R)
    {Q : Matrix (Fin n) (Fin n) R} (hQ : Q.det = 1) :
    (A.allModeMatrixProd Q).det = A.det := by
  by_cases hn : 1 ≤ n
  · rw [det_allModeMatrixProd hm hn, hQ, one_pow, one_mul]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [det_of_dimension_zero hm, det_of_dimension_zero hm]

/-- Permutationally congruent cubic tensors of order `2 ≤ m` have equal determinants. -/
theorem IsPermCongruent.det_eq (hm : 2 ≤ m) {A B : CubicTensor m n R}
    (h : IsPermCongruent A B) : A.det = B.det := by
  rcases (isPermCongruent_iff A B).mp h with ⟨σ, rfl⟩
  by_cases hn : 1 ≤ n
  · have hm1 : 1 ≤ m := by omega
    have hI := congrArg det (permMatrix_genProd_identity_transpose (R := R) hm1 σ)
    rw [det_castOrder, det_identity hm] at hI
    rw [allModeMatrixProd_eq_genProd hm1, det_castOrder,
      det_ofMatrix_genProd_ofMatrix hm hn, hI, one_mul]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [det_of_dimension_zero hm, det_of_dimension_zero hm]

end MultiplicativityAndCongruence

/-! ### Section 4: Concrete order-3, dimension-2 witnesses -/

section Witnesses

/-- Order-3, dimension-2 diagonal tensor `diagonal ![2, 3]` has determinant `2 ^ 2 * 3 ^ 2 = 36`. -/
theorem det_diagonal_three_two_witness {R : Type*} [CommRing R] :
    (diagonal (m := 3) ![(2 : R), 3]).det = 36 := by
  rw [det_diagonal (by decide), Fin.prod_univ_two]
  norm_num

/-- Congruent order-3, dimension-2 tensor `(diagonal ![2, 3]).allModeMatrixProd [[1, 1], [0, 2]]`
has determinant `2 ^ 6 * 36 = 2304`. -/
theorem det_allModeMatrixProd_three_two_witness {R : Type*} [CommRing R] :
    ((diagonal (m := 3) ![(2 : R), 3]).allModeMatrixProd
      (Matrix.of ![![(1 : R), 1], ![0, 2]])).det = 2304 := by
  have hQ : (Matrix.of ![![(1 : R), 1], ![0, 2]]).det = 2 := by
    rw [Matrix.det_fin_two]
    simp
  rw [det_allModeMatrixProd (by decide) (by decide), hQ, det_diagonal_three_two_witness]
  norm_num

/-- Congruent order-3, dimension-2 tensor under a singular matrix `[[1, 1], [1, 1]]` has
determinant `0`. -/
theorem det_allModeMatrixProd_three_two_singular_witness {R : Type*} [CommRing R] :
    ((diagonal (m := 3) ![(2 : R), 3]).allModeMatrixProd
      (Matrix.of ![![(1 : R), 1], ![1, 1]])).det = 0 := by
  have hQ : (Matrix.of ![![(1 : R), 1], ![1, 1]]).det = 0 := by
    rw [Matrix.det_fin_two]
    simp
  rw [det_allModeMatrixProd (by decide) (by decide), hQ]
  norm_num

/-- Non-vacuity witness on `CubicTensor 3 2 ℝ` exhibiting tensors with both nonzero and zero
determinants. -/
theorem exists_det_ne_zero_and_eq_zero_three_two :
    ∃ A B : CubicTensor 3 2 ℝ, A.det ≠ 0 ∧ B.det = 0 := by
  refine ⟨diagonal ![(2 : ℝ), 3],
    (diagonal ![(2 : ℝ), 3]).allModeMatrixProd (Matrix.of ![![(1 : ℝ), 1], ![1, 1]]), ?_, ?_⟩
  · rw [det_diagonal_three_two_witness]; norm_num
  · exact det_allModeMatrixProd_three_two_singular_witness

end Witnesses

end CubicTensor
