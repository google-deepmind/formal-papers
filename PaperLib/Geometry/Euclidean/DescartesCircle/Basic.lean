module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Descartes Circle Theorem, Soddy--Gosset Formula, and Complex Descartes Theorem

This module develops the Euclidean, algebraic, and Clifford-algebraic theory of Descartes' Circle
Theorem, its $n$-dimensional Soddy--Gosset generalization, and the Lagarias--Mallows--Wilks
Complex Descartes Theorem under standard Lean axioms:

1. **Descartes matrix, quadratic forms, and Lorentzian $(3, 1)$ signature**:
   `descartesMatrix`, `descartesQuadForm`, `descartesQuadraticMap`, `descartesComplexQuadForm`,
   `dotProduct_descartesMatrix_mulVec`, `descartesMatrix_two_sq`, `det_descartesMatrix`, and the
   orthonormal Lorentzian $(3, 1)$ eigenbasis `lorentzEigenbasis`.
2. **Descartes radius polynomial and $5 \times 5$ Cayley--Menger determinant**:
   `descartesRadiusPoly`, `descartesRadiusPoly_eq_curvatures`, `circleCayleyMengerMatrix`,
   `det_circleCayleyMengerMatrix`, `borderedSqDistMatrix`, `det_borderedSqDistMatrix_eq_zero`,
   and `descartes_of_planar_extTangent`.
3. **Pentacyclic matrix identity and general $n$-dimensional Soddy--Gosset theorem**:
   `pentacyclicGram`, `pentacyclicMatrix`, `pentacyclicMatrix_mul_gram_mul_transpose`,
   `transpose_pentacyclicMatrix_mul_descartesMatrix_mul`, `soddy_gosset_of_signedTangency`,
   `lagarias_center_coupling`, and `soddy_gosset_of_extTangent`.
4. **Lagarias Complex Descartes theorem, Vieta root-flipping, and Clifford isotropy**:
   `complex_descartes_of_signedTangency`, `complex_descartes_of_extTangent`,
   `complex_descartes_of_intTangent`, `vieta_curvature_flip`, `vieta_curvature_flip_mul`,
   `vieta_complex_center_flip`, `vieta_complex_center_coupling_flip`, and
   `clifford_descartes_isotropic`.
5. **Concrete Gaussian-integer witness and non-tangent counterexample**:
   `descartesWitnessCenters`, `descartesWitnessRadii`, `descartesWitnessCircles`,
   `descartesWitnessCircles_isExtTangent`, `descartesWitnessCircles_descartesQuadForm`,
   `descartesWitnessCircles_complexDescartes`, `descartesWitnessCircles_cayleyMengerDet`, and
   `descartesCounterexampleCircles`.

## References

* Daniel Parrochia, *Descartes' Circle Theorem, Princess Elizabeth, and Spinors*,
  arXiv:2609.22388 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate EuclideanSpace Matrix RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Section 1: Descartes Matrix, Quadratic Forms, and Lorentzian Signature -/

section DescartesMatrix

/-- The $(n + 2) \times (n + 2)$ Descartes matrix $Q_n = I_{n+2} - \frac{1}{n} J_{n+2}$. -/
@[expose] noncomputable def descartesMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `EuclideanGeometry.descartesMatrix`. -/
theorem descartesMatrix_def (n : ℕ) :
    descartesMatrix n = 1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ ↦ 1) := rfl

/-- Entrywise formula for `EuclideanGeometry.descartesMatrix`. -/
@[simp]
theorem descartesMatrix_apply (n : ℕ) (i j : Fin (n + 2)) :
    descartesMatrix n i j = (if i = j then 1 else 0) - 1 / (n : ℝ) := by
  simp [descartesMatrix, Matrix.one_apply]

/-- The Descartes matrix `descartesMatrix n` is symmetric for every `n`. -/
theorem descartesMatrix_isSymm (n : ℕ) : (descartesMatrix n).IsSymm := by
  ext i j; simp [eq_comm]

/-- The planar $4 \times 4$ Descartes matrix `descartesMatrix 2` is symmetric. -/
theorem descartesMatrix_two_isSymm : (descartesMatrix 2).IsSymm :=
  descartesMatrix_isSymm 2

/-- The planar $4 \times 4$ Descartes matrix `descartesMatrix 2` is an involution:
$(I_4 - \frac{1}{2} J_4)^2 = I_4$. -/
theorem descartesMatrix_two_sq : descartesMatrix 2 * descartesMatrix 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The real $n$-dimensional Descartes quadratic form
$Q_n(b) = \sum_{j=0}^{n+1} b_j^2 - \frac{1}{n} \left(\sum_{j=0}^{n+1} b_j\right)^2$. -/
@[expose] noncomputable def descartesQuadForm (n : ℕ) (b : Fin (n + 2) → ℝ) : ℝ :=
  ∑ j, b j ^ 2 - (1 / (n : ℝ)) * (∑ j, b j) ^ 2

/-- Definitional unfolding of `EuclideanGeometry.descartesQuadForm`. -/
theorem descartesQuadForm_def (n : ℕ) (b : Fin (n + 2) → ℝ) :
    descartesQuadForm n b = ∑ j, b j ^ 2 - (1 / (n : ℝ)) * (∑ j, b j) ^ 2 := rfl

/-- Bilinear evaluation $x \cdot (Q_n y)$ of `descartesMatrix n`. -/
theorem dotProduct_descartesMatrix_mulVec_eq (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    x ⬝ᵥ (descartesMatrix n *ᵥ y) =
      (∑ j, x j * y j) - (1 / (n : ℝ)) * (∑ j, x j) * (∑ j, y j) := by
  simp only [dotProduct, Matrix.mulVec, descartesMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, mul_sub, ← Finset.sum_mul]
  ring

/-- Quadratic-form identity $b \cdot (Q_n b) = \mathrm{descartesQuadForm}_n(b)$. -/
theorem dotProduct_descartesMatrix_mulVec (n : ℕ) (b : Fin (n + 2) → ℝ) :
    b ⬝ᵥ (descartesMatrix n *ᵥ b) = descartesQuadForm n b := by
  rw [dotProduct_descartesMatrix_mulVec_eq, descartesQuadForm_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · ring

/-- The Descartes quadratic form on $\mathbb{R}^{n+2}$ packaged as a Mathlib `QuadraticMap`. -/
@[expose] noncomputable def descartesQuadraticMap (n : ℕ) :
    QuadraticMap ℝ (Fin (n + 2) → ℝ) ℝ :=
  (Matrix.toBilin' (descartesMatrix n)).toQuadraticMap

/-- Definitional unfolding of `EuclideanGeometry.descartesQuadraticMap`. -/
theorem descartesQuadraticMap_def (n : ℕ) :
    descartesQuadraticMap n = (Matrix.toBilin' (descartesMatrix n)).toQuadraticMap := rfl

/-- Evaluation of `EuclideanGeometry.descartesQuadraticMap` matches `descartesQuadForm`. -/
@[simp]
theorem descartesQuadraticMap_apply (n : ℕ) (b : Fin (n + 2) → ℝ) :
    descartesQuadraticMap n b = descartesQuadForm n b := by
  rw [descartesQuadraticMap_def, LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toBilin'_apply', dotProduct_descartesMatrix_mulVec]

/-- The planar complex Descartes quadratic form
$Q_2^{\mathbb{C}}(c) = \sum_{j=0}^3 c_j^2 - \frac{1}{2} \left(\sum_{j=0}^3 c_j\right)^2$. -/
@[expose] noncomputable def descartesComplexQuadForm (c : Fin 4 → ℂ) : ℂ :=
  ∑ j, c j ^ 2 - (1 / 2 : ℂ) * (∑ j, c j) ^ 2

/-- Definitional unfolding of `EuclideanGeometry.descartesComplexQuadForm`. -/
theorem descartesComplexQuadForm_def (c : Fin 4 → ℂ) :
    descartesComplexQuadForm c = ∑ j, c j ^ 2 - (1 / 2 : ℂ) * (∑ j, c j) ^ 2 := rfl

/-- Restriction of `descartesComplexQuadForm` to real vectors agrees with `descartesQuadForm 2`. -/
@[simp]
theorem descartesComplexQuadForm_ofReal (b : Fin 4 → ℝ) :
    descartesComplexQuadForm (fun j ↦ (b j : ℂ)) = (descartesQuadForm 2 b : ℂ) := by
  simp [descartesComplexQuadForm, descartesQuadForm]

private lemma det_one_sub_smul_allOnes (m : ℕ) (c : ℝ) :
    (1 - c • Matrix.of (fun (_ _ : Fin (m + 1)) ↦ (1 : ℝ))).det =
      1 - ((m + 1 : ℕ) : ℝ) * c := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1 - c • Matrix.of (fun _ _ ↦ 1)
  have hsum_col : ∀ j : Fin (m + 1),
      (∑ k : Fin (m + 1), (1 : ℝ) • A k) j = 1 - ((m + 1 : ℕ) : ℝ) * c := fun j ↦ by
    simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, mul_one, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else (if i = j then 1 else 0) - c
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal fun i ↦ if i = 0 then 1 - ((m + 1 : ℕ) : ℝ) * c else 1
  have hA_upd : A.updateRow 0 (∑ k, (1 : ℝ) • A k) = D * N := by
    ext i j
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [D, N] using hsum_col j
    · simp [A, D, N, hi0, Matrix.one_apply]
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i ≠ 0 ∧ j = 0 then c else 0)
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if i = j then 1 else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [L]
    · simp [L, hi0]
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
    simp [U, hi0, hne]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [U]
    · simp [U, hi0]
  have hLN : L * N = U := by
    ext i j
    rw [Matrix.mul_apply]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [Finset.sum_eq_single 0]
      · simp [L, N, U]
      · intro k _ hk0; simp [L, hk0.symm]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · have hsum : (∑ k : Fin (m + 1), L i k * N k j) = L i 0 * N 0 j + L i i * N i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase 0).erase i, L i x * N x j = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp [L, hx.1.symm, hx.2.1]
        rw [hrest, add_zero]
      rw [hsum]
      rcases eq_or_ne i j with rfl | hij
      · simp [L, N, U, hi0]
      · simp [L, N, U, hi0, hij]
  have hN_det : N.det = 1 := by
    have h := congrArg Matrix.det hLN
    rw [Matrix.det_mul, hL_det, hU_det, one_mul] at h; exact h
  have hA_det : A.det = (A.updateRow 0 (∑ k, (1 : ℝ) • A k)).det := by
    rw [Matrix.det_updateRow_sum A 0 (fun _ ↦ 1), one_smul]
  rw [hA_det, hA_upd, Matrix.det_mul, Matrix.det_diagonal, hN_det, mul_one]; simp

/-- Determinant of the $n$-dimensional Descartes matrix for $n \ge 1$:
$\det(Q_n) = -\frac{2}{n}$. -/
theorem det_descartesMatrix (n : ℕ) (hn : 0 < n) :
    (descartesMatrix n).det = -2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [descartesMatrix_def, det_one_sub_smul_allOnes (n + 1) (1 / (n : ℝ))]
  push_cast; field_simp; ring

/-- Determinant of the planar $4 \times 4$ Descartes matrix: $\det(Q_2) = -1$. -/
theorem det_descartesMatrix_two : (descartesMatrix 2).det = -1 := by
  rw [det_descartesMatrix 2 (by decide)]; norm_num

/-- First $+1$-eigenvector $\frac{1}{2}(1, -1, 1, -1)$ of `descartesMatrix 2`. -/
@[expose] noncomputable def lorentzEigenvec₀ : Fin 4 → ℝ := ![1 / 2, -1 / 2, 1 / 2, -1 / 2]

/-- Second $+1$-eigenvector $\frac{1}{2}(1, 1, -1, -1)$ of `descartesMatrix 2`. -/
@[expose] noncomputable def lorentzEigenvec₁ : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]

/-- Third $+1$-eigenvector $\frac{1}{2}(1, -1, -1, 1)$ of `descartesMatrix 2`. -/
@[expose] noncomputable def lorentzEigenvec₂ : Fin 4 → ℝ := ![1 / 2, -1 / 2, -1 / 2, 1 / 2]

/-- Unique $-1$-eigenvector $\frac{1}{2}(1, 1, 1, 1)$ of `descartesMatrix 2`. -/
@[expose] noncomputable def lorentzEigenvec₃ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Explicit Walsh--Hadamard orthonormal Lorentzian $(3, 1)$ eigenbasis of `descartesMatrix 2`. -/
@[expose] noncomputable def lorentzEigenbasis : Fin 4 → Fin 4 → ℝ :=
  ![lorentzEigenvec₀, lorentzEigenvec₁, lorentzEigenvec₂, lorentzEigenvec₃]

/-- Definitional unfolding of `EuclideanGeometry.lorentzEigenbasis`. -/
theorem lorentzEigenbasis_def :
    lorentzEigenbasis =
      ![lorentzEigenvec₀, lorentzEigenvec₁, lorentzEigenvec₂, lorentzEigenvec₃] := rfl

/-- The four vectors `lorentzEigenvec₀..₃` form an orthonormal basis of $\mathbb{R}^4$. -/
theorem lorentzEigenbasis_orthonormal (i j : Fin 4) :
    lorentzEigenbasis i ⬝ᵥ lorentzEigenbasis j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [lorentzEigenbasis, lorentzEigenvec₀, lorentzEigenvec₁, lorentzEigenvec₂,
      lorentzEigenvec₃, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- `lorentzEigenvec₀` is a $+1$-eigenvector of `descartesMatrix 2`. -/
theorem descartesMatrix_two_mulVec_eigenvec₀ :
    descartesMatrix 2 *ᵥ lorentzEigenvec₀ = lorentzEigenvec₀ := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, lorentzEigenvec₀, Fin.sum_univ_four] <;> norm_num

/-- `lorentzEigenvec₁` is a $+1$-eigenvector of `descartesMatrix 2`. -/
theorem descartesMatrix_two_mulVec_eigenvec₁ :
    descartesMatrix 2 *ᵥ lorentzEigenvec₁ = lorentzEigenvec₁ := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, lorentzEigenvec₁, Fin.sum_univ_four] <;> norm_num

/-- `lorentzEigenvec₂` is a $+1$-eigenvector of `descartesMatrix 2`. -/
theorem descartesMatrix_two_mulVec_eigenvec₂ :
    descartesMatrix 2 *ᵥ lorentzEigenvec₂ = lorentzEigenvec₂ := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, lorentzEigenvec₂, Fin.sum_univ_four] <;> norm_num

/-- `lorentzEigenvec₃` is a $-1$-eigenvector of `descartesMatrix 2`. -/
theorem descartesMatrix_two_mulVec_eigenvec₃ :
    descartesMatrix 2 *ᵥ lorentzEigenvec₃ = -lorentzEigenvec₃ := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, lorentzEigenvec₃, Fin.sum_univ_four] <;> norm_num

/-- Signature evaluation of `descartesQuadForm 2` on `lorentzEigenbasis`:
$(+1, +1, +1, -1)$. -/
theorem descartesQuadForm_two_eigenbasis :
    descartesQuadForm 2 lorentzEigenvec₀ = 1 ∧
    descartesQuadForm 2 lorentzEigenvec₁ = 1 ∧
    descartesQuadForm 2 lorentzEigenvec₂ = 1 ∧
    descartesQuadForm 2 lorentzEigenvec₃ = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [descartesQuadForm, lorentzEigenvec₀, lorentzEigenvec₁, lorentzEigenvec₂,
      lorentzEigenvec₃, Fin.sum_univ_four] <;> norm_num

end DescartesMatrix

/-! ### Section 2: Descartes Radius Polynomial and 5x5 Cayley--Menger Determinant -/

section CayleyMenger

private lemma det_fin_three_of (a : Fin 3 → Fin 3 → ℝ) :
    (Matrix.of a).det =
      a 0 0 * a 1 1 * a 2 2 + a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 -
      a 0 0 * a 1 2 * a 2 1 - a 0 1 * a 1 0 * a 2 2 - a 0 2 * a 1 1 * a 2 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

private lemma det_fin_four_of (a : Fin 4 → Fin 4 → ℝ) :
    (Matrix.of a).det =
      a 0 0 * (Matrix.of ![![a 1 1, a 1 2, a 1 3], ![a 2 1, a 2 2, a 2 3],
        ![a 3 1, a 3 2, a 3 3]]).det -
      a 0 1 * (Matrix.of ![![a 1 0, a 1 2, a 1 3], ![a 2 0, a 2 2, a 2 3],
        ![a 3 0, a 3 2, a 3 3]]).det +
      a 0 2 * (Matrix.of ![![a 1 0, a 1 1, a 1 3], ![a 2 0, a 2 1, a 2 3],
        ![a 3 0, a 3 1, a 3 3]]).det -
      a 0 3 * (Matrix.of ![![a 1 0, a 1 1, a 1 2], ![a 2 0, a 2 1, a 2 2],
        ![a 3 0, a 3 1, a 3 2]]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : (Matrix.of a).submatrix Fin.succ (0 : Fin 4).succAbove =
      Matrix.of ![![a 1 1, a 1 2, a 1 3], ![a 2 1, a 2 2, a 2 3],
        ![a 3 1, a 3 2, a 3 3]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : (Matrix.of a).submatrix Fin.succ (1 : Fin 4).succAbove =
      Matrix.of ![![a 1 0, a 1 2, a 1 3], ![a 2 0, a 2 2, a 2 3],
        ![a 3 0, a 3 2, a 3 3]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : (Matrix.of a).submatrix Fin.succ (2 : Fin 4).succAbove =
      Matrix.of ![![a 1 0, a 1 1, a 1 3], ![a 2 0, a 2 1, a 2 3],
        ![a 3 0, a 3 1, a 3 3]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : (Matrix.of a).submatrix Fin.succ (3 : Fin 4).succAbove =
      Matrix.of ![![a 1 0, a 1 1, a 1 2], ![a 2 0, a 2 1, a 2 2],
        ![a 3 0, a 3 1, a 3 2]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [h0, h1, h2, h3, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

private lemma det_fin_five_of (a : Fin 5 → Fin 5 → ℝ) :
    (Matrix.of a).det =
      a 0 0 * (Matrix.of ![![a 1 1, a 1 2, a 1 3, a 1 4], ![a 2 1, a 2 2, a 2 3, a 2 4],
        ![a 3 1, a 3 2, a 3 3, a 3 4], ![a 4 1, a 4 2, a 4 3, a 4 4]]).det -
      a 0 1 * (Matrix.of ![![a 1 0, a 1 2, a 1 3, a 1 4], ![a 2 0, a 2 2, a 2 3, a 2 4],
        ![a 3 0, a 3 2, a 3 3, a 3 4], ![a 4 0, a 4 2, a 4 3, a 4 4]]).det +
      a 0 2 * (Matrix.of ![![a 1 0, a 1 1, a 1 3, a 1 4], ![a 2 0, a 2 1, a 2 3, a 2 4],
        ![a 3 0, a 3 1, a 3 3, a 3 4], ![a 4 0, a 4 1, a 4 3, a 4 4]]).det -
      a 0 3 * (Matrix.of ![![a 1 0, a 1 1, a 1 2, a 1 4], ![a 2 0, a 2 1, a 2 2, a 2 4],
        ![a 3 0, a 3 1, a 3 2, a 3 4], ![a 4 0, a 4 1, a 4 2, a 4 4]]).det +
      a 0 4 * (Matrix.of ![![a 1 0, a 1 1, a 1 2, a 1 3], ![a 2 0, a 2 1, a 2 2, a 2 3],
        ![a 3 0, a 3 1, a 3 2, a 3 3], ![a 4 0, a 4 1, a 4 2, a 4 3]]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have h0 : (Matrix.of a).submatrix Fin.succ (0 : Fin 5).succAbove =
      Matrix.of ![![a 1 1, a 1 2, a 1 3, a 1 4], ![a 2 1, a 2 2, a 2 3, a 2 4],
        ![a 3 1, a 3 2, a 3 3, a 3 4], ![a 4 1, a 4 2, a 4 3, a 4 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : (Matrix.of a).submatrix Fin.succ (1 : Fin 5).succAbove =
      Matrix.of ![![a 1 0, a 1 2, a 1 3, a 1 4], ![a 2 0, a 2 2, a 2 3, a 2 4],
        ![a 3 0, a 3 2, a 3 3, a 3 4], ![a 4 0, a 4 2, a 4 3, a 4 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : (Matrix.of a).submatrix Fin.succ (2 : Fin 5).succAbove =
      Matrix.of ![![a 1 0, a 1 1, a 1 3, a 1 4], ![a 2 0, a 2 1, a 2 3, a 2 4],
        ![a 3 0, a 3 1, a 3 3, a 3 4], ![a 4 0, a 4 1, a 4 3, a 4 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : (Matrix.of a).submatrix Fin.succ (3 : Fin 5).succAbove =
      Matrix.of ![![a 1 0, a 1 1, a 1 2, a 1 4], ![a 2 0, a 2 1, a 2 2, a 2 4],
        ![a 3 0, a 3 1, a 3 2, a 3 4], ![a 4 0, a 4 1, a 4 2, a 4 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h4 : (Matrix.of a).submatrix Fin.succ (4 : Fin 5).succAbove =
      Matrix.of ![![a 1 0, a 1 1, a 1 2, a 1 3], ![a 2 0, a 2 1, a 2 2, a 2 3],
        ![a 3 0, a 3 1, a 3 2, a 3 3], ![a 4 0, a 4 1, a 4 2, a 4 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [h0, h1, h2, h3, h4, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- The homogeneous degree-6 Descartes radius polynomial in four circle radii $(d, e, f, x)$. -/
@[expose] def descartesRadiusPoly (d e f x : ℝ) : ℝ :=
  d ^ 2 * e ^ 2 * f ^ 2 + d ^ 2 * e ^ 2 * x ^ 2 + d ^ 2 * f ^ 2 * x ^ 2 +
    e ^ 2 * f ^ 2 * x ^ 2 - 2 * d * e * f ^ 2 * x ^ 2 - 2 * d * e ^ 2 * f ^ 2 * x -
    2 * d * e ^ 2 * f * x ^ 2 - 2 * d ^ 2 * e * f ^ 2 * x - 2 * d ^ 2 * e * f * x ^ 2 -
    2 * d ^ 2 * e ^ 2 * f * x

/-- Definitional unfolding of `EuclideanGeometry.descartesRadiusPoly`. -/
theorem descartesRadiusPoly_def (d e f x : ℝ) :
    descartesRadiusPoly d e f x =
      d ^ 2 * e ^ 2 * f ^ 2 + d ^ 2 * e ^ 2 * x ^ 2 + d ^ 2 * f ^ 2 * x ^ 2 +
        e ^ 2 * f ^ 2 * x ^ 2 - 2 * d * e * f ^ 2 * x ^ 2 - 2 * d * e ^ 2 * f ^ 2 * x -
        2 * d * e ^ 2 * f * x ^ 2 - 2 * d ^ 2 * e * f ^ 2 * x - 2 * d ^ 2 * e * f * x ^ 2 -
        2 * d ^ 2 * e ^ 2 * f * x := rfl

/-- Exact rational relation between `descartesQuadForm 2` on reciprocal radii and
`descartesRadiusPoly`. -/
theorem descartesQuadForm_two_inv_eq {d e f x : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hx : x ≠ 0) :
    descartesQuadForm 2 ![d⁻¹, e⁻¹, f⁻¹, x⁻¹] =
      descartesRadiusPoly d e f x / (2 * d ^ 2 * e ^ 2 * f ^ 2 * x ^ 2) := by
  rw [descartesQuadForm_def, descartesRadiusPoly_def, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num; field_simp; ring

/-- Vanishing of the Descartes radius polynomial is equivalent to vanishing of the Descartes
curvature quadratic form for nonzero radii. -/
theorem descartesRadiusPoly_eq_curvatures {d e f x : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hx : x ≠ 0) :
    descartesRadiusPoly d e f x = 0 ↔ descartesQuadForm 2 ![d⁻¹, e⁻¹, f⁻¹, x⁻¹] = 0 := by
  rw [descartesQuadForm_two_inv_eq hd he hf hx, div_eq_zero_iff]
  have hden : 2 * d ^ 2 * e ^ 2 * f ^ 2 * x ^ 2 ≠ 0 := by positivity
  tauto

/-- The $5 \times 5$ bordered Cayley--Menger matrix of four mutually externally tangent circles
with radii $(d, e, f, x)$, having squared center distances $(r_i + r_j)^2$ for $i \ne j$. -/
@[expose] def circleCayleyMengerMatrix (d e f x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let r : Fin 4 → ℝ := ![d, e, f, x]
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.lastCases 1 (fun j' ↦ if i' = j' then 0 else (r i' + r j') ^ 2) j) i

/-- Definitional unfolding of `EuclideanGeometry.circleCayleyMengerMatrix`. -/
theorem circleCayleyMengerMatrix_def (d e f x : ℝ) :
    circleCayleyMengerMatrix d e f x =
      let r : Fin 4 → ℝ := ![d, e, f, x]
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.lastCases 1 (fun j' ↦ if i' = j' then 0 else (r i' + r j') ^ 2) j)
          i := rfl

@[simp]
theorem circleCayleyMengerMatrix_castSucc_castSucc (d e f x : ℝ) (i j : Fin 4) :
    circleCayleyMengerMatrix d e f x i.castSucc j.castSucc =
      if i = j then 0 else ((![d, e, f, x] : Fin 4 → ℝ) i + (![d, e, f, x] : Fin 4 → ℝ) j) ^ 2 := by
  simp [circleCayleyMengerMatrix]

@[simp]
theorem circleCayleyMengerMatrix_castSucc_last (d e f x : ℝ) (i : Fin 4) :
    circleCayleyMengerMatrix d e f x i.castSucc (Fin.last 4) = 1 := by
  simp only [circleCayleyMengerMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
    Fin.lastCases_last]

@[simp]
theorem circleCayleyMengerMatrix_last_castSucc (d e f x : ℝ) (j : Fin 4) :
    circleCayleyMengerMatrix d e f x (Fin.last 4) j.castSucc = 1 := by
  simp only [circleCayleyMengerMatrix, Matrix.of_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc]

@[simp]
theorem circleCayleyMengerMatrix_last_last (d e f x : ℝ) :
    circleCayleyMengerMatrix d e f x (Fin.last 4) (Fin.last 4) = 0 := by
  simp only [circleCayleyMengerMatrix, Matrix.of_apply, Fin.lastCases_last]

private lemma circleCayleyMengerMatrix_eq_explicit (d e f x : ℝ) :
    circleCayleyMengerMatrix d e f x =
      Matrix.of ![![0, (d + e) ^ 2, (d + f) ^ 2, (d + x) ^ 2, 1],
                  ![(e + d) ^ 2, 0, (e + f) ^ 2, (e + x) ^ 2, 1],
                  ![(f + d) ^ 2, (f + e) ^ 2, 0, (f + x) ^ 2, 1],
                  ![(x + d) ^ 2, (x + e) ^ 2, (x + f) ^ 2, 0, 1],
                  ![1, 1, 1, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact $5 \times 5$ Cayley--Menger determinant identity:
$\det(\mathrm{circleCayleyMengerMatrix}(d, e, f, x)) =
-32 \cdot \mathrm{descartesRadiusPoly}(d, e, f, x)$. -/
theorem det_circleCayleyMengerMatrix (d e f x : ℝ) :
    (circleCayleyMengerMatrix d e f x).det = -32 * descartesRadiusPoly d e f x := by
  rw [circleCayleyMengerMatrix_eq_explicit, det_fin_five_of]
  simp only [det_fin_four_of, det_fin_three_of, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, descartesRadiusPoly_def]
  ring

/-- The $(n + 3) \times (n + 3)$ bordered squared-distance matrix of $n + 2$ points in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def borderedSqDistMatrix {n : ℕ}
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (p i') (p j') ^ 2) j) i

/-- Definitional unfolding of `EuclideanGeometry.borderedSqDistMatrix`. -/
theorem borderedSqDistMatrix_def {n : ℕ}
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) :
    borderedSqDistMatrix p =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (p i') (p j') ^ 2) j) i := rfl

@[simp]
theorem borderedSqDistMatrix_castSucc_castSucc {n : ℕ}
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (i j : Fin (n + 2)) :
    borderedSqDistMatrix p i.castSucc j.castSucc = dist (p i) (p j) ^ 2 := by
  simp [borderedSqDistMatrix]

@[simp]
theorem borderedSqDistMatrix_castSucc_last {n : ℕ}
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (i : Fin (n + 2)) :
    borderedSqDistMatrix p i.castSucc (Fin.last (n + 2)) = 1 := by
  simp only [borderedSqDistMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp]
theorem borderedSqDistMatrix_last_castSucc {n : ℕ}
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (j : Fin (n + 2)) :
    borderedSqDistMatrix p (Fin.last (n + 2)) j.castSucc = 1 := by
  simp only [borderedSqDistMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp]
theorem borderedSqDistMatrix_last_last {n : ℕ}
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) :
    borderedSqDistMatrix p (Fin.last (n + 2)) (Fin.last (n + 2)) = 0 := by
  simp only [borderedSqDistMatrix, Matrix.of_apply, Fin.lastCases_last]

/-- Congruence relating the $5 \times 5$ planar bordered squared-distance determinant to the
$3 \times 3$ Gram determinant of the edge vectors `fun i : Fin 3 ↦ p i.succ - p 0`. -/
theorem det_borderedSqDistMatrix_eq_eight_mul_det_gram
    (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    (borderedSqDistMatrix p).det =
      8 * (Matrix.gram ℝ (fun i : Fin 3 ↦ p i.succ - p 0)).det := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ p i.succ - p 0
  let r : Fin 3 → ℝ := fun i ↦ ‖v i‖ ^ 2
  let L : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![1, 0, 0, 0, 0],
                ![-1, 1, 0, 0, -r 0],
                ![-1, 0, 1, 0, -r 1],
                ![-1, 0, 0, 1, -r 2],
                ![0, 0, 0, 0, 1]]
  have hL_det : L.det = 1 := by
    dsimp [L]; rw [det_fin_five_of]
    simp only [det_fin_four_of, det_fin_three_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hdist0 : ∀ i : Fin 3, dist (p 0) (p i.succ) ^ 2 = r i := fun i ↦ by
    rw [dist_comm, dist_eq_norm]
  have hdist0' : ∀ i : Fin 3, dist (p i.succ) (p 0) ^ 2 = r i := fun i ↦ by
    rw [dist_eq_norm]
  have hdist_ij : ∀ i j : Fin 3,
      dist (p i.succ) (p j.succ) ^ 2 = r i + r j - 2 * ⟪v i, v j⟫ := fun i j ↦ by
    have hsub : p i.succ - p j.succ = v i - v j := by simp [v]
    rw [dist_eq_norm, hsub, norm_sub_sq_real]; dsimp [r]; ring
  have hb_eval : ∀ a b : Fin 5,
      borderedSqDistMatrix p a b =
        if ha : a.val < 4 then
          if hb : b.val < 4 then dist (p ⟨a.val, ha⟩) (p ⟨b.val, hb⟩) ^ 2 else 1
        else if b.val < 4 then 1 else 0 := by
    intro a b
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simp
    · erw [borderedSqDistMatrix_castSucc_last]; simp
    · erw [borderedSqDistMatrix_last_castSucc]; simp
    · erw [borderedSqDistMatrix_last_last]; simp
  let M : Matrix (Fin 5) (Fin 5) ℝ := L * borderedSqDistMatrix p * Lᵀ
  have hM_eq : M =
      Matrix.of ![![0, 0, 0, 0, 1],
                  ![0, -2 * ⟪v 0, v 0⟫, -2 * ⟪v 0, v 1⟫, -2 * ⟪v 0, v 2⟫, 0],
                  ![0, -2 * ⟪v 1, v 0⟫, -2 * ⟪v 1, v 1⟫, -2 * ⟪v 1, v 2⟫, 0],
                  ![0, -2 * ⟪v 2, v 0⟫, -2 * ⟪v 2, v 1⟫, -2 * ⟪v 2, v 2⟫, 0],
                  ![1, 0, 0, 0, 0]] := by
    have h01 : dist (p 0) (p 1) ^ 2 = r 0 := hdist0 0
    have h02 : dist (p 0) (p 2) ^ 2 = r 1 := hdist0 1
    have h03 : dist (p 0) (p 3) ^ 2 = r 2 := hdist0 2
    have h10 : dist (p 1) (p 0) ^ 2 = r 0 := hdist0' 0
    have h20 : dist (p 2) (p 0) ^ 2 = r 1 := hdist0' 1
    have h30 : dist (p 3) (p 0) ^ 2 = r 2 := hdist0' 2
    have h12 : dist (p 1) (p 2) ^ 2 = r 0 + r 1 - 2 * ⟪v 0, v 1⟫ := hdist_ij 0 1
    have h13 : dist (p 1) (p 3) ^ 2 = r 0 + r 2 - 2 * ⟪v 0, v 2⟫ := hdist_ij 0 2
    have h21 : dist (p 2) (p 1) ^ 2 = r 1 + r 0 - 2 * ⟪v 1, v 0⟫ := hdist_ij 1 0
    have h23 : dist (p 2) (p 3) ^ 2 = r 1 + r 2 - 2 * ⟪v 1, v 2⟫ := hdist_ij 1 2
    have h31 : dist (p 3) (p 1) ^ 2 = r 2 + r 0 - 2 * ⟪v 2, v 0⟫ := hdist_ij 2 0
    have h32 : dist (p 3) (p 2) ^ 2 = r 2 + r 1 - 2 * ⟪v 2, v 1⟫ := hdist_ij 2 1
    ext i j
    dsimp only [M]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [L, Fin.sum_univ_five, hb_eval] <;>
      simp only [h01, h02, h03, h10, h20, h30, h12, h13, h21, h23, h31, h32] <;>
      ring
  have hM_det : M.det = 8 * (Matrix.gram ℝ v).det := by
    have hgram_eq : (Matrix.gram ℝ v).det = (Matrix.of fun i j : Fin 3 ↦ ⟪v i, v j⟫).det := rfl
    rw [hM_eq, hgram_eq, det_fin_five_of, det_fin_three_of]
    simp only [det_fin_four_of, det_fin_three_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hML : M.det = (borderedSqDistMatrix p).det := by
    simp [M, Matrix.det_mul, Matrix.det_transpose, hL_det]
  rw [← hML, hM_det]

/-- The $5 \times 5$ planar bordered squared-distance matrix of any four points in
`EuclideanSpace ℝ (Fin 2)` is singular, because the $3 \times 3$ Gram matrix of
`fun i : Fin 3 ↦ p i.succ - p 0` in 2-dimensional `EuclideanSpace ℝ (Fin 2)` has determinant `0`. -/
theorem det_borderedSqDistMatrix_eq_zero (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    (borderedSqDistMatrix p).det = 0 := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ p i.succ - p 0
  have hli : ¬ LinearIndependent ℝ v := fun h ↦ by
    have hcard := h.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard; omega
  have hgram : (Matrix.gram ℝ v).det = 0 := by
    by_contra hne; exact hli (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne)
  rw [det_borderedSqDistMatrix_eq_eight_mul_det_gram p, hgram, mul_zero]

/-- **Planar Descartes Circle Theorem** via the $5 \times 5$ Cayley--Menger determinant:
for four mutually externally tangent circles in `EuclideanSpace ℝ (Fin 2)` with positive radii,
both `descartesRadiusPoly` and `descartesQuadForm 2` on reciprocal radii vanish. -/
theorem descartes_of_planar_extTangent
    (c : Fin 4 → Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    descartesRadiusPoly (c 0).radius (c 1).radius (c 2).radius (c 3).radius = 0 ∧
      descartesQuadForm 2 (fun j ↦ (c j).radius⁻¹) = 0 := by
  let r : Fin 4 → ℝ := fun j ↦ (c j).radius
  have hmat : borderedSqDistMatrix (fun j ↦ (c j).center) =
      circleCayleyMengerMatrix (r 0) (r 1) (r 2) (r 3) := by
    ext i j
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [borderedSqDistMatrix_castSucc_castSucc,
        circleCayleyMengerMatrix_castSucc_castSucc]
      split_ifs with hij
      · subst hij; simp
      · rw [(htan i' j' hij).dist_center]
        fin_cases i' <;> fin_cases j' <;> rfl
    · erw [borderedSqDistMatrix_castSucc_last, circleCayleyMengerMatrix_castSucc_last]
    · erw [borderedSqDistMatrix_last_castSucc, circleCayleyMengerMatrix_last_castSucc]
    · erw [borderedSqDistMatrix_last_last, circleCayleyMengerMatrix_last_last]
  have hcm := congrArg Matrix.det hmat
  rw [det_borderedSqDistMatrix_eq_zero, det_circleCayleyMengerMatrix] at hcm
  have hpoly : descartesRadiusPoly (r 0) (r 1) (r 2) (r 3) = 0 := by linarith
  have hquad : descartesQuadForm 2 ![(r 0)⁻¹, (r 1)⁻¹, (r 2)⁻¹, (r 3)⁻¹] = 0 :=
    (descartesRadiusPoly_eq_curvatures (hr 0).ne' (hr 1).ne' (hr 2).ne' (hr 3).ne').mp hpoly
  have hfun : (fun j : Fin 4 ↦ (c j).radius⁻¹) = ![(r 0)⁻¹, (r 1)⁻¹, (r 2)⁻¹, (r 3)⁻¹] := by
    ext j; fin_cases j <;> rfl
  exact ⟨hpoly, hfun ▸ hquad⟩

end CayleyMenger

/-! ### Section 3: Pentacyclic Matrix Identity and General n-Dimensional Soddy--Gosset -/

section SoddyGosset

private lemma sum_univ_fin_add_two {n : ℕ} (f : Fin (n + 2) → ℝ) :
    ∑ x : Fin (n + 2), f x =
      f (0 : Fin (n + 1)).castSucc + (∑ k : Fin n, f k.succ.castSucc) +
        f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]

private lemma fin_add_two_split {n : ℕ} {P : Fin (n + 2) → Prop}
    (h0 : P 0) (hs : ∀ k : Fin n, P k.succ.castSucc) (hl : P (Fin.last (n + 1)))
    (a : Fin (n + 2)) : P a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact h0
  · rcases eq_or_ne a (Fin.last (n + 1)) with rfl | hal
    · exact hl
    · have ha_lt := a.isLt
      have h0' : a.val ≠ 0 := by intro h; apply ha0; ext; exact h
      have hl' : a.val ≠ n + 1 := by intro h; apply hal; ext; simpa using h
      have hk : a.val - 1 < n := by omega
      have ha_eq : (⟨a.val - 1, hk⟩ : Fin n).succ.castSucc = a := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      exact ha_eq ▸ hs ⟨a.val - 1, hk⟩

/-- The $(n + 2) \times (n + 2)$ Lorentzian pentacyclic Gram matrix $G_n$ on
$\mathbb{R} \oplus \mathbb{R}^n \oplus \mathbb{R}$ with quadratic form
$2 \|y\|^2 - 2 x_0 x_{n+1}$. -/
@[expose] noncomputable def pentacyclicGram (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun a b ↦
    if (a = 0 ∧ b = Fin.last (n + 1)) ∨ (a = Fin.last (n + 1) ∧ b = 0) then -1
    else if a = b ∧ a ≠ 0 ∧ a ≠ Fin.last (n + 1) then 2
    else 0

/-- Definitional unfolding of `EuclideanGeometry.pentacyclicGram`. -/
theorem pentacyclicGram_def (n : ℕ) :
    pentacyclicGram n =
      Matrix.of fun a b ↦
        if (a = 0 ∧ b = Fin.last (n + 1)) ∨ (a = Fin.last (n + 1) ∧ b = 0) then -1
        else if a = b ∧ a ≠ 0 ∧ a ≠ Fin.last (n + 1) then 2
        else 0 := rfl

/-- The explicit inverse $G_n^{-1}$ of `pentacyclicGram n`. -/
@[expose] noncomputable def pentacyclicGramInv (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun a b ↦
    if (a = 0 ∧ b = Fin.last (n + 1)) ∨ (a = Fin.last (n + 1) ∧ b = 0) then -1
    else if a = b ∧ a ≠ 0 ∧ a ≠ Fin.last (n + 1) then 1 / 2
    else 0

/-- Definitional unfolding of `EuclideanGeometry.pentacyclicGramInv`. -/
theorem pentacyclicGramInv_def (n : ℕ) :
    pentacyclicGramInv n =
      Matrix.of fun a b ↦
        if (a = 0 ∧ b = Fin.last (n + 1)) ∨ (a = Fin.last (n + 1) ∧ b = 0) then -1
        else if a = b ∧ a ≠ 0 ∧ a ≠ Fin.last (n + 1) then 1 / 2
        else 0 := rfl

private lemma succ_castSucc_ne_zero {n : ℕ} (k : Fin n) : k.succ.castSucc ≠ 0 := by
  simp [Fin.ext_iff]

private lemma succ_castSucc_ne_last {n : ℕ} (k : Fin n) :
    k.succ.castSucc ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]; omega

@[simp]
theorem pentacyclicGram_zero_last (n : ℕ) :
    pentacyclicGram n 0 (Fin.last (n + 1)) = -1 := by
  simp [pentacyclicGram]

@[simp]
theorem pentacyclicGram_last_zero (n : ℕ) :
    pentacyclicGram n (Fin.last (n + 1)) 0 = -1 := by
  simp [pentacyclicGram]

theorem pentacyclicGram_succ_succ (n : ℕ) (i j : Fin n) :
    pentacyclicGram n i.succ.castSucc j.succ.castSucc = if i = j then 2 else 0 := by
  simp only [pentacyclicGram, Matrix.of_apply, succ_castSucc_ne_zero, succ_castSucc_ne_last,
    and_false, or_self, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem pentacyclicGramInv_zero_zero (n : ℕ) :
    pentacyclicGramInv n 0 0 = 0 := by
  simp [pentacyclicGramInv]

theorem pentacyclicGramInv_zero_succ (n : ℕ) (k : Fin n) :
    pentacyclicGramInv n 0 k.succ.castSucc = 0 := by
  have hl : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  simp [pentacyclicGramInv, hl]

@[simp]
theorem pentacyclicGramInv_zero_last (n : ℕ) :
    pentacyclicGramInv n 0 (Fin.last (n + 1)) = -1 := by
  simp [pentacyclicGramInv]

theorem pentacyclicGramInv_succ_succ (n : ℕ) (i j : Fin n) :
    pentacyclicGramInv n i.succ.castSucc j.succ.castSucc = if i = j then 1 / 2 else 0 := by
  simp only [pentacyclicGramInv, Matrix.of_apply, succ_castSucc_ne_zero, succ_castSucc_ne_last,
    and_false, or_self, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma pentacyclicGram_mul_aux (n : ℕ) (c₁ c₂ : ℝ) (hc : c₁ * c₂ = 1) :
    (Matrix.of fun a b : Fin (n + 2) ↦
        if (a = 0 ∧ b = Fin.last (n + 1)) ∨ (a = Fin.last (n + 1) ∧ b = 0) then (-1 : ℝ)
        else if a = b ∧ a ≠ 0 ∧ a ≠ Fin.last (n + 1) then c₁ else 0) *
      (Matrix.of fun a b : Fin (n + 2) ↦
        if (a = 0 ∧ b = Fin.last (n + 1)) ∨ (a = Fin.last (n + 1) ∧ b = 0) then (-1 : ℝ)
        else if a = b ∧ a ≠ 0 ∧ a ≠ Fin.last (n + 1) then c₂ else 0) = 1 := by
  ext a b
  rw [Matrix.mul_apply, sum_univ_fin_add_two]
  simp only [Fin.castSucc_zero, Matrix.of_apply]
  revert a b
  refine fin_add_two_split ?_ (fun i ↦ ?_) ?_ <;>
    refine fin_add_two_split ?_ (fun j ↦ ?_) ?_
  · simp
  · simp [Fin.ext_iff, fun x : Fin n ↦ Nat.ne_of_lt (Fin.prop x)]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff, fun x : Fin n ↦ Nat.ne_of_lt (Fin.prop x)]
  · simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, add_left_inj]
    rw [Finset.sum_eq_single i]
    · simp [Nat.ne_of_lt (Fin.prop i), hc]
    · intro k _ hki
      have hik : (i : ℕ) ≠ k := fun h ↦ hki (Fin.ext h.symm)
      simp [hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp [Fin.ext_iff, Nat.ne_of_lt (Fin.prop i)]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff, Nat.ne_of_lt (Fin.prop j), (Nat.ne_of_lt (Fin.prop j)).symm]
  · simp [Fin.ext_iff]

/-- Right inverse identity $G_n G_n^{-1} = I_{n+2}$. -/
theorem pentacyclicGram_mul_inv (n : ℕ) :
    pentacyclicGram n * pentacyclicGramInv n = 1 :=
  pentacyclicGram_mul_aux n 2 (1 / 2) (by norm_num)

/-- Left inverse identity $G_n^{-1} G_n = I_{n+2}$. -/
theorem pentacyclicGramInv_mul (n : ℕ) :
    pentacyclicGramInv n * pentacyclicGram n = 1 :=
  pentacyclicGram_mul_aux n (1 / 2) 2 (by norm_num)

/-- The $(n + 2) \times (n + 2)$ pentacyclic coordinate matrix $U$ of $n + 2$ spheres in
`EuclideanSpace ℝ (Fin n)` with centers `p` and nonzero curvatures `b`. -/
@[expose] noncomputable def pentacyclicMatrix (n : ℕ)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun j a ↦
    if ha0 : a = 0 then b j
    else if hal : a = Fin.last (n + 1) then b j * ‖p j‖ ^ 2 - (b j)⁻¹
    else b j * p j ⟨a.val - 1, by
      have ha_lt := a.isLt
      have h0 : a.val ≠ 0 := by intro h; apply ha0; ext; exact h
      have hl : a.val ≠ n + 1 := by intro h; apply hal; ext; simpa using h
      omega⟩

/-- Definitional unfolding of `EuclideanGeometry.pentacyclicMatrix`. -/
theorem pentacyclicMatrix_def (n : ℕ) (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (b : Fin (n + 2) → ℝ) :
    pentacyclicMatrix n p b =
      Matrix.of fun j a ↦
        if ha0 : a = 0 then b j
        else if hal : a = Fin.last (n + 1) then b j * ‖p j‖ ^ 2 - (b j)⁻¹
        else b j * p j ⟨a.val - 1, by
          have ha_lt := a.isLt
          have h0 : a.val ≠ 0 := by intro h; apply ha0; ext; exact h
          have hl : a.val ≠ n + 1 := by intro h; apply hal; ext; simpa using h
          omega⟩ := rfl

@[simp]
theorem pentacyclicMatrix_apply_zero (n : ℕ) (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (b : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    pentacyclicMatrix n p b j 0 = b j := by
  simp only [pentacyclicMatrix, Matrix.of_apply, ↓reduceDIte]

theorem pentacyclicMatrix_apply_succ (n : ℕ) (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (b : Fin (n + 2) → ℝ) (j : Fin (n + 2)) (k : Fin n) :
    pentacyclicMatrix n p b j k.succ.castSucc = b j * p j k := by
  simp only [pentacyclicMatrix, Matrix.of_apply]
  split_ifs with h0 hl
  · exact absurd h0 (succ_castSucc_ne_zero k)
  · exact absurd hl (succ_castSucc_ne_last k)
  · rfl

@[simp]
theorem pentacyclicMatrix_apply_last (n : ℕ) (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (b : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    pentacyclicMatrix n p b j (Fin.last (n + 1)) = b j * ‖p j‖ ^ 2 - (b j)⁻¹ := by
  simp only [pentacyclicMatrix, Matrix.of_apply]
  split_ifs with h0
  · exact absurd h0 (by simp [Fin.ext_iff])
  · rfl

/-- **Pentacyclic Lorentzian Congruence Identity**:
for any $n + 2$ spheres in $\mathbb{R}^n$ with nonzero signed curvatures $b$ satisfying
$\|p_j - p_k\|^2 = (b_j^{-1} + b_k^{-1})^2$ for all $j \ne k$,
$$U G_n U^T = 4 \left(I_{n+2} - \frac{1}{2} J_{n+2}\right).$$ -/
theorem pentacyclicMatrix_mul_gram_mul_transpose (n : ℕ)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    pentacyclicMatrix n p b * pentacyclicGram n * (pentacyclicMatrix n p b)ᵀ =
      4 • (1 - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)) := by
  let U := pentacyclicMatrix n p b
  let G := pentacyclicGram n
  have hUG0 : ∀ j : Fin (n + 2), (U * G) j 0 = -(b j * ‖p j‖ ^ 2 - (b j)⁻¹) := fun j ↦ by
    rw [Matrix.mul_apply, sum_univ_fin_add_two]
    simp [U, G, pentacyclicGram]
  have hUGl : ∀ j : Fin (n + 2), (U * G) j (Fin.last (n + 1)) = -b j := fun j ↦ by
    rw [Matrix.mul_apply, sum_univ_fin_add_two]
    simp [U, G, pentacyclicGram]
  have hUGs : ∀ (j : Fin (n + 2)) (k : Fin n),
      (U * G) j k.succ.castSucc = 2 * (b j * p j k) := fun j k ↦ by
    rw [Matrix.mul_apply, sum_univ_fin_add_two]
    simp only [Fin.castSucc_zero, U, G, pentacyclicMatrix_apply_zero, pentacyclicMatrix_apply_succ,
      pentacyclicMatrix_apply_last, pentacyclicGram_succ_succ]
    have h0 : pentacyclicGram n 0 k.succ.castSucc = 0 := by
      simp [pentacyclicGram]
    have hl : pentacyclicGram n (Fin.last (n + 1)) k.succ.castSucc = 0 := by
      simp [pentacyclicGram]
    rw [h0, hl, mul_zero, mul_zero, zero_add, add_zero, Finset.sum_eq_single k]
    · simp; ring
    · intro i _ hik; simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  dsimp only [U, G] at hUG0 hUGs hUGl
  ext j l
  rw [Matrix.mul_apply, sum_univ_fin_add_two]
  simp only [Fin.castSucc_zero, Matrix.transpose_apply, hUG0, hUGs, hUGl,
    pentacyclicMatrix_apply_zero, pentacyclicMatrix_apply_succ, pentacyclicMatrix_apply_last]
  have hinner :
      (∑ k : Fin n, 2 * (b j * p j k) * (b l * p l k)) = 2 * b j * b l * ⟪p j, p l⟫ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hdist : ‖p j‖ ^ 2 - 2 * ⟪p j, p l⟫ + ‖p l‖ ^ 2 = dist (p j) (p l) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  have hcalc :
      -(b j * ‖p j‖ ^ 2 - (b j)⁻¹) * b l +
          (∑ k : Fin n, 2 * (b j * p j k) * (b l * p l k)) +
          -b j * (b l * ‖p l‖ ^ 2 - (b l)⁻¹) =
        -(b j * b l) * dist (p j) (p l) ^ 2 + b j * (b l)⁻¹ + (b j)⁻¹ * b l := by
    rw [hinner, ← hdist]; ring
  rw [hcalc]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  rcases eq_or_ne j l with rfl | hjl
  · simp only [↓reduceIte, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, mul_inv_cancel₀ (hb j)]
    rw [inv_mul_cancel₀ (hb j)]; norm_num
  · split_ifs with h
    · exact absurd h hjl
    · rw [htan j l hjl]
      field_simp [hb j, hb l]
      ring

/-- Planar specialization ($n = 2$) of `pentacyclicMatrix_mul_gram_mul_transpose`:
$U G_2 U^T = 4 \cdot \mathrm{descartesMatrix}(2)$. -/
theorem pentacyclicMatrix_two_mul_gram_mul_transpose
    (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (b : Fin 4 → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    pentacyclicMatrix 2 p b * pentacyclicGram 2 * (pentacyclicMatrix 2 p b)ᵀ =
      4 • descartesMatrix 2 := by
  rw [pentacyclicMatrix_mul_gram_mul_transpose 2 p b hb htan, descartesMatrix_def]
  norm_num

/-- The Descartes-transformed pentacyclic matrix $V = Q_n U$. -/
@[expose] noncomputable def descartesPentacyclicMatrix (n : ℕ)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  descartesMatrix n * pentacyclicMatrix n p b

/-- Definitional unfolding of `EuclideanGeometry.descartesPentacyclicMatrix`. -/
theorem descartesPentacyclicMatrix_def (n : ℕ)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ) :
    descartesPentacyclicMatrix n p b = descartesMatrix n * pentacyclicMatrix n p b := rfl

private lemma one_sub_half_allOnes_mul_descartesMatrix (n : ℕ) (hn : 0 < n) :
    (1 - (1 / 2 : ℝ) • Matrix.of (fun (_ _ : Fin (n + 2)) ↦ (1 : ℝ))) *
      descartesMatrix n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j; rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, descartesMatrix_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; ring

/-- General $n$-dimensional pentacyclic congruence with `descartesMatrix n` on the right:
for $n \ge 1$, $V G_n V^T = 4 \cdot \mathrm{descartesMatrix}(n)$ where $V = Q_n U$. -/
theorem descartesPentacyclicMatrix_mul_gram_mul_transpose (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    descartesPentacyclicMatrix n p b * pentacyclicGram n *
        (descartesPentacyclicMatrix n p b)ᵀ =
      4 • descartesMatrix n := by
  let D := descartesMatrix n; let U := pentacyclicMatrix n p b; let G := pentacyclicGram n
  let M₀ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := 1 - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  have hD_symm : Dᵀ = D := descartesMatrix_isSymm n
  have hM₀D : M₀ * D = 1 := one_sub_half_allOnes_mul_descartesMatrix n hn
  have hUGU : U * G * Uᵀ = 4 • M₀ := pentacyclicMatrix_mul_gram_mul_transpose n p b hb htan
  calc (D * U) * G * (D * U)ᵀ
      = D * (U * G * Uᵀ) * Dᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 4 • (D * (M₀ * D)) := by
        rw [hUGU, hD_symm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = 4 • D := by rw [hM₀D, Matrix.mul_one]

/-- **Dual Pentacyclic Quadratic Identity**:
for $n \ge 1$ and any $n + 2$ mutually signed-tangent spheres,
$$U^T \cdot \mathrm{descartesMatrix}(n) \cdot U = 4 \cdot G_n^{-1}.$$ -/
theorem transpose_pentacyclicMatrix_mul_descartesMatrix_mul (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    (pentacyclicMatrix n p b)ᵀ * descartesMatrix n * pentacyclicMatrix n p b =
      4 • pentacyclicGramInv n := by
  let U := pentacyclicMatrix n p b; let G := pentacyclicGram n
  let Ginv := pentacyclicGramInv n; let D := descartesMatrix n
  let M₀ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := 1 - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  have hUGU : U * G * Uᵀ = (4 : ℝ) • M₀ := by
    rw [pentacyclicMatrix_mul_gram_mul_transpose n p b hb htan, ← Nat.cast_smul_eq_nsmul ℝ]
    rfl
  have hM₀D : M₀ * D = 1 := one_sub_half_allOnes_mul_descartesMatrix n hn
  let R : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := (1 / 4 : ℝ) • (G * Uᵀ * D)
  have hUR : U * R = 1 := by
    calc U * ((1 / 4 : ℝ) • (G * Uᵀ * D))
        = (1 / 4 : ℝ) • (U * (G * Uᵀ * D)) := Matrix.mul_smul _ _ _
      _ = (1 / 4 : ℝ) • ((U * G * Uᵀ) * D) := by simp only [Matrix.mul_assoc]
      _ = (1 / 4 : ℝ) • ((4 : ℝ) • (M₀ * D)) := by rw [hUGU, Matrix.smul_mul]
      _ = 1 := by rw [hM₀D, smul_smul]; norm_num
  have hRU : R * U = 1 := mul_eq_one_comm.mp hUR
  calc Uᵀ * D * U
      = (Ginv * G) * (Uᵀ * D * U) := by rw [pentacyclicGramInv_mul, Matrix.one_mul]
    _ = Ginv * ((4 : ℝ) • (((1 / 4 : ℝ) • (G * Uᵀ * D)) * U)) := by
        simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
    _ = (4 : ℝ) • Ginv := by
        change Ginv * ((4 : ℝ) • (R * U)) = (4 : ℝ) • Ginv
        rw [hRU, Matrix.mul_smul, Matrix.mul_one]
    _ = 4 • Ginv := by
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        norm_num

private lemma transpose_pentacyclicMatrix_mul_descartesMatrix_mul_apply (n : ℕ)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (a c : Fin (n + 2)) :
    ((pentacyclicMatrix n p b)ᵀ * descartesMatrix n * pentacyclicMatrix n p b) a c =
      (fun j ↦ pentacyclicMatrix n p b j a) ⬝ᵥ
        (descartesMatrix n *ᵥ fun j ↦ pentacyclicMatrix n p b j c) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]

/-- **General $n$-Dimensional Soddy--Gosset Theorem** (signed curvatures):
for $n \ge 1$ and $n + 2$ spheres in $\mathbb{R}^n$ with centers $p_j$ and nonzero signed
curvatures $b_j$ satisfying $\|p_j - p_k\|^2 = (b_j^{-1} + b_k^{-1})^2$ for all $j \ne k$,
$$\sum_{j=0}^{n+1} b_j^2 = \frac{1}{n} \left(\sum_{j=0}^{n+1} b_j\right)^2.$$ -/
theorem soddy_gosset_of_signedTangency (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    ∑ j, b j ^ 2 = (1 / (n : ℝ)) * (∑ j, b j) ^ 2 := by
  have hmat := congrArg (fun M ↦ M 0 0)
    (transpose_pentacyclicMatrix_mul_descartesMatrix_mul n hn p b hb htan)
  rw [transpose_pentacyclicMatrix_mul_descartesMatrix_mul_apply] at hmat
  have hcol : (fun j : Fin (n + 2) ↦ pentacyclicMatrix n p b j 0) = b := by
    ext j; exact pentacyclicMatrix_apply_zero n p b j
  rw [hcol, dotProduct_descartesMatrix_mulVec, descartesQuadForm_def] at hmat
  simp only [Matrix.smul_apply, pentacyclicGramInv_zero_zero, smul_zero] at hmat
  linarith

/-- **General $n$-Dimensional Lagarias Center Coupling**:
under the hypotheses of `soddy_gosset_of_signedTangency`,
$$\sum_{j=0}^{n+1} b_j^2 p_j =
\frac{1}{n} \left(\sum_{j=0}^{n+1} b_j\right) \left(\sum_{j=0}^{n+1} b_j p_j\right).$$ -/
theorem lagarias_center_coupling (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    ∑ j, (b j ^ 2) • p j = (1 / (n : ℝ)) • ((∑ j, b j) • ∑ j, b j • p j) := by
  ext k
  have hmat := congrArg (fun M ↦ M 0 k.succ.castSucc)
    (transpose_pentacyclicMatrix_mul_descartesMatrix_mul n hn p b hb htan)
  rw [transpose_pentacyclicMatrix_mul_descartesMatrix_mul_apply,
    dotProduct_descartesMatrix_mulVec_eq] at hmat
  simp only [pentacyclicMatrix_apply_zero, pentacyclicMatrix_apply_succ, Matrix.smul_apply,
    pentacyclicGramInv_zero_succ, smul_zero] at hmat
  have hsq : (∑ j : Fin (n + 2), b j ^ 2 * p j k) = ∑ j : Fin (n + 2), b j * (b j * p j k) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  simpa [PiLp.smul_apply, smul_eq_mul, hsq, mul_assoc] using sub_eq_zero.mp hmat

private lemma pentacyclic_center_inner_coupling (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (b : Fin (n + 2) → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2)
    (i k : Fin n) :
    (∑ j, (b j * p j i) * (b j * p j k)) -
        (1 / (n : ℝ)) * (∑ j, b j * p j i) * (∑ j, b j * p j k) =
      if i = k then 2 else 0 := by
  have hmat := congrArg (fun M ↦ M i.succ.castSucc k.succ.castSucc)
    (transpose_pentacyclicMatrix_mul_descartesMatrix_mul n hn p b hb htan)
  rw [transpose_pentacyclicMatrix_mul_descartesMatrix_mul_apply,
    dotProduct_descartesMatrix_mulVec_eq] at hmat
  simp only [pentacyclicMatrix_apply_succ, Matrix.smul_apply, pentacyclicGramInv_succ_succ] at hmat
  rw [hmat]; split_ifs <;> norm_num

/-- **Soddy--Gosset Theorem for Mutually Externally Tangent Spheres**
in $\mathbb{R}^n$ ($n \ge 1$). -/
theorem soddy_gosset_of_extTangent (n : ℕ) (hn : 0 < n)
    (c : Fin (n + 2) → Sphere (EuclideanSpace ℝ (Fin n)))
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    descartesQuadForm n (fun j ↦ (c j).radius⁻¹) = 0 ∧
      ∑ j, ((c j).radius⁻¹ ^ 2) • (c j).center =
        (1 / (n : ℝ)) • ((∑ j, (c j).radius⁻¹) • ∑ j, (c j).radius⁻¹ • (c j).center) := by
  let p : Fin (n + 2) → EuclideanSpace ℝ (Fin n) := fun j ↦ (c j).center
  let b : Fin (n + 2) → ℝ := fun j ↦ (c j).radius⁻¹
  have hb : ∀ j, b j ≠ 0 := fun j ↦ inv_ne_zero (hr j).ne'
  have htan' : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2 := fun j k hjk ↦ by
    simp only [p, b, inv_inv, (htan j k hjk).dist_center]
  have hsg := soddy_gosset_of_signedTangency n hn p b hb htan'
  refine ⟨by rw [descartesQuadForm_def]; linarith, lagarias_center_coupling n hn p b hb htan'⟩

end SoddyGosset

/-! ### Section 4: Complex Descartes Theorem, Vieta Flipping, and Clifford Isotropy -/

section ComplexDescartes

private noncomputable def complexToEuclidean (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.re, z.im]

private lemma complexToEuclidean_dist_sq (w z : ℂ) :
    dist (complexToEuclidean w) (complexToEuclidean z) ^ 2 = dist w z ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [complexToEuclidean, dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]

/-- **Lagarias--Mallows--Wilks Complex Descartes Theorem** (signed curvatures). -/
theorem complex_descartes_of_signedTangency (c : Fin 4 → Sphere ℂ) (b : Fin 4 → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (htan : ∀ j k, j ≠ k → dist (c j).center (c k).center ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2) :
    descartesQuadForm 2 b = 0 ∧
      descartesComplexQuadForm (fun j ↦ (b j : ℂ) * (c j).center) = 0 ∧
      ∑ j, ((b j ^ 2 : ℝ) : ℂ) * (c j).center =
        (1 / 2 : ℂ) * (∑ j, (b j : ℂ)) * (∑ j, (b j : ℂ) * (c j).center) := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun j ↦ complexToEuclidean (c j).center
  have htan' : ∀ j k, j ≠ k → dist (p j) (p k) ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2 := fun j k hjk ↦ by
    dsimp [p]; rw [complexToEuclidean_dist_sq, htan j k hjk]
  have hsg := soddy_gosset_of_signedTangency 2 (by decide) p b hb htan'
  have hreal : descartesQuadForm 2 b = 0 := by rw [descartesQuadForm_def]; linarith
  have hcc := lagarias_center_coupling 2 (by decide) p b hb htan'
  have hcc_re : (∑ j, b j ^ 2 * (c j).center.re) =
      (1 / 2 : ℝ) * (∑ j, b j) * (∑ j, b j * (c j).center.re) := by
    simpa [p, complexToEuclidean, mul_assoc] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcc
  have hcc_im : (∑ j, b j ^ 2 * (c j).center.im) =
      (1 / 2 : ℝ) * (∑ j, b j) * (∑ j, b j * (c j).center.im) := by
    simpa [p, complexToEuclidean, mul_assoc] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcc
  have hcomplex_cc :
      ∑ j, ((b j ^ 2 : ℝ) : ℂ) * (c j).center =
        (1 / 2 : ℂ) * (∑ j, (b j : ℂ)) * (∑ j, (b j : ℂ) * (c j).center) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, Complex.im_sum]
      norm_num; linarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum, Complex.re_sum]
      norm_num; linarith
  have h00 := pentacyclic_center_inner_coupling 2 (by decide) p b hb htan' 0 0
  have h11 := pentacyclic_center_inner_coupling 2 (by decide) p b hb htan' 1 1
  have h01 := pentacyclic_center_inner_coupling 2 (by decide) p b hb htan' 0 1
  simp only [p, complexToEuclidean, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    Fin.zero_eq_one_iff] at h00 h11 h01
  have him_eq :
      (∑ x : Fin 4, (b x * (c x).center.re * (b x * (c x).center.im) +
          b x * (c x).center.im * (b x * (c x).center.re))) -
        (1 / 2 : ℝ) *
          ((∑ x : Fin 4, b x * (c x).center.re) * (∑ x : Fin 4, b x * (c x).center.im) +
            (∑ x : Fin 4, b x * (c x).center.im) * (∑ x : Fin 4, b x * (c x).center.re)) =
      2 * ((∑ j : Fin 4, (b j * (c j).center.re) * (b j * (c j).center.im)) -
        (1 / 2 : ℝ) * (∑ j : Fin 4, b j * (c j).center.re) *
          (∑ j : Fin 4, b j * (c j).center.im)) := by
    have hterm : ∀ x : Fin 4,
        b x * (c x).center.re * (b x * (c x).center.im) +
          b x * (c x).center.im * (b x * (c x).center.re) =
        2 * ((b x * (c x).center.re) * (b x * (c x).center.im)) := fun x ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have hcomplex_quad : descartesComplexQuadForm (fun j ↦ (b j : ℂ) * (c j).center) = 0 := by
    rw [descartesComplexQuadForm_def]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_sum, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.im_sum, Complex.zero_re]
      norm_num at h00 h11 ⊢; linarith
    · simp only [Complex.sub_im, Complex.im_sum, sq, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.re_sum,
        Complex.zero_im]
      norm_num at h01 ⊢
      rw [him_eq, h01, mul_zero]
  exact ⟨hreal, hcomplex_quad, hcomplex_cc⟩

/-- **Lagarias Complex Descartes Theorem for Mutually Externally Tangent Circles**. -/
theorem complex_descartes_of_extTangent (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    descartesQuadForm 2 (fun j ↦ (c j).radius⁻¹) = 0 ∧
      descartesComplexQuadForm (fun j ↦ ((c j).radius⁻¹ : ℂ) * (c j).center) = 0 ∧
      ∑ j, (((c j).radius⁻¹ ^ 2 : ℝ) : ℂ) * (c j).center =
        (1 / 2 : ℂ) * (∑ j, ((c j).radius⁻¹ : ℂ)) *
          (∑ j, ((c j).radius⁻¹ : ℂ) * (c j).center) := by
  simpa only [Complex.ofReal_inv] using
    complex_descartes_of_signedTangency c (fun j ↦ (c j).radius⁻¹)
      (fun j ↦ inv_ne_zero (hr j).ne') (fun j k hjk ↦ by
        simp only [inv_inv, (htan j k hjk).dist_center])

/-- **Lagarias Complex Descartes Theorem with an Internally Tangent Enclosing Circle**. -/
theorem complex_descartes_of_intTangent (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (hext : ∀ j k : Fin 3, j ≠ k → (c j.castSucc).IsExtTangent (c k.castSucc))
    (hint : ∀ j : Fin 3, (c j.castSucc).IsIntTangent (c 3)) :
    let b : Fin 4 → ℝ := fun j ↦ if j = 3 then -(c 3).radius⁻¹ else (c j).radius⁻¹
    descartesQuadForm 2 b = 0 ∧
      descartesComplexQuadForm (fun j ↦ (b j : ℂ) * (c j).center) = 0 := by
  let b : Fin 4 → ℝ := fun j ↦ if j = 3 then -(c 3).radius⁻¹ else (c j).radius⁻¹
  have hb : ∀ j : Fin 4, b j ≠ 0 := fun j ↦ by
    dsimp [b]; split_ifs <;> simp [(hr j).ne', (hr 3).ne']
  have htan' : ∀ j k : Fin 4, j ≠ k →
      dist (c j).center (c k).center ^ 2 = ((b j)⁻¹ + (b k)⁻¹) ^ 2 := by
    intro j k hjk
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · have hne : j' ≠ k' := fun h ↦ hjk (congrArg Fin.castSucc h)
      have hj3 : j'.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j').ne
      have hk3 : k'.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last k').ne
      rw [(hext j' k' hne).dist_center]
      simp [b, hj3, hk3]
    · have hj3 : j'.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j').ne
      change dist (c j'.castSucc).center (c 3).center ^ 2 = ((b j'.castSucc)⁻¹ + (b 3)⁻¹) ^ 2
      rw [(hint j').dist_center]
      simp [b, hj3]; ring
    · have hk3 : k'.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last k').ne
      change dist (c 3).center (c k'.castSucc).center ^ 2 = ((b 3)⁻¹ + (b k'.castSucc)⁻¹) ^ 2
      rw [dist_comm, (hint k').dist_center]
      simp [b, hk3]; ring
    · exact absurd rfl hjk
  have hres := complex_descartes_of_signedTangency c b hb htan'
  exact ⟨hres.1, hres.2.1⟩

private lemma descartesQuadForm_two_vec (a b c d : ℝ) :
    descartesQuadForm 2 ![a, b, c, d] =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - (1 / (2 : ℝ)) * (a + b + c + d) ^ 2 := by
  rw [descartesQuadForm_def]; simp [Fin.sum_univ_four]

private lemma descartesComplexQuadForm_vec (a b c d : ℂ) :
    descartesComplexQuadForm ![a, b, c, d] =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - (1 / 2 : ℂ) * (a + b + c + d) ^ 2 := by
  rw [descartesComplexQuadForm_def]; simp [Fin.sum_univ_four]

/-- **Vieta Curvature Root-Flipping Identity**. -/
theorem vieta_curvature_flip (b₀ b₁ b₂ b₃ : ℝ) :
    descartesQuadForm 2 ![b₀, b₁, b₂, 2 * (b₀ + b₁ + b₂) - b₃] =
      descartesQuadForm 2 ![b₀, b₁, b₂, b₃] := by
  rw [descartesQuadForm_two_vec, descartesQuadForm_two_vec]; ring

/-- Vieta product identity for two conjugate fourth curvatures in `descartesQuadForm 2`. -/
theorem vieta_curvature_flip_mul {b₀ b₁ b₂ b₃ : ℝ}
    (hb : descartesQuadForm 2 ![b₀, b₁, b₂, b₃] = 0) :
    b₃ * (2 * (b₀ + b₁ + b₂) - b₃) =
      b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 - 2 * b₀ * b₁ - 2 * b₀ * b₂ - 2 * b₁ * b₂ := by
  rw [descartesQuadForm_two_vec] at hb; linarith

/-- **Vieta Complex Curvature-Center Root-Flipping Identity**. -/
theorem vieta_complex_center_flip (c₀ c₁ c₂ c₃ : ℂ) :
    descartesComplexQuadForm ![c₀, c₁, c₂, 2 * (c₀ + c₁ + c₂) - c₃] =
      descartesComplexQuadForm ![c₀, c₁, c₂, c₃] := by
  rw [descartesComplexQuadForm_vec, descartesComplexQuadForm_vec]; ring

/-- Vieta complex center-coupling preservation under simultaneous curvature and
curvature-center flipping. -/
theorem vieta_complex_center_coupling_flip {b₀ b₁ b₂ b₃ : ℝ} {c₀ c₁ c₂ c₃ : ℂ}
    (hc : (b₀ : ℂ) * c₀ + (b₁ : ℂ) * c₁ + (b₂ : ℂ) * c₂ + (b₃ : ℂ) * c₃ =
      (1 / 2 : ℂ) * ((b₀ : ℂ) + (b₁ : ℂ) + (b₂ : ℂ) + (b₃ : ℂ)) *
        (c₀ + c₁ + c₂ + c₃)) :
    let b'₃ : ℝ := 2 * (b₀ + b₁ + b₂) - b₃
    let c'₃ : ℂ := 2 * (c₀ + c₁ + c₂) - c₃
    (b₀ : ℂ) * c₀ + (b₁ : ℂ) * c₁ + (b₂ : ℂ) * c₂ + (b'₃ : ℂ) * c'₃ =
      (1 / 2 : ℂ) * ((b₀ : ℂ) + (b₁ : ℂ) + (b₂ : ℂ) + (b'₃ : ℂ)) *
        (c₀ + c₁ + c₂ + c'₃) := by
  dsimp only; push_cast; linear_combination hc

/-- **Clifford Algebra Isotropicity of the Descartes Quadratic Form**:
for any $n \ge 0$ and $b \in \mathbb{R}^{n+2}$ satisfying `descartesQuadForm n b = 0`, the image
$\iota(b)$ in `CliffordAlgebra (descartesQuadraticMap n)` is isotropic ($\iota(b)^2 = 0$). -/
theorem clifford_descartes_isotropic (n : ℕ) (b : Fin (n + 2) → ℝ)
    (hb : descartesQuadForm n b = 0) :
    CliffordAlgebra.ι (descartesQuadraticMap n) b *
      CliffordAlgebra.ι (descartesQuadraticMap n) b = 0 := by
  rw [CliffordAlgebra.ι_sq_scalar, descartesQuadraticMap_apply, hb, map_zero]

/-- **Clifford Algebra Isotropicity for Soddy--Gosset Spheres**. -/
theorem clifford_soddy_gosset_isotropic (n : ℕ) (hn : 0 < n)
    (c : Fin (n + 2) → Sphere (EuclideanSpace ℝ (Fin n)))
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    CliffordAlgebra.ι (descartesQuadraticMap n) (fun j ↦ (c j).radius⁻¹) *
      CliffordAlgebra.ι (descartesQuadraticMap n) (fun j ↦ (c j).radius⁻¹) = 0 :=
  clifford_descartes_isotropic n _ (soddy_gosset_of_extTangent n hn c hr htan).1

end ComplexDescartes

/-! ### Section 5: Concrete Gaussian-Integer Witness and Non-Tangent Counterexample -/

section Witnesses

/-- Centers of the concrete Gaussian-integer Descartes 4-circle configuration:
$(4,\; -5 + 12i,\; -5 - 12i,\; 0)$. -/
@[expose] noncomputable def descartesWitnessCenters : Fin 4 → ℂ :=
  ![4, -5 + 12 * Complex.I, -5 - 12 * Complex.I, 0]

/-- Definitional unfolding of `EuclideanGeometry.descartesWitnessCenters`. -/
theorem descartesWitnessCenters_def :
    descartesWitnessCenters = ![4, -5 + 12 * Complex.I, -5 - 12 * Complex.I, 0] := rfl

/-- Radii of the concrete Gaussian-integer Descartes 4-circle configuration: $(3, 12, 12, 1)$. -/
@[expose] noncomputable def descartesWitnessRadii : Fin 4 → ℝ := ![3, 12, 12, 1]

/-- Definitional unfolding of `EuclideanGeometry.descartesWitnessRadii`. -/
theorem descartesWitnessRadii_def :
    descartesWitnessRadii = ![3, 12, 12, 1] := rfl

/-- The four mutually externally tangent circles in `ℂ` with Gaussian-integer centers
`descartesWitnessCenters` and integer radii `descartesWitnessRadii`. -/
@[expose] noncomputable def descartesWitnessCircles : Fin 4 → Sphere ℂ :=
  fun j ↦ ⟨descartesWitnessCenters j, descartesWitnessRadii j⟩

/-- Definitional unfolding of `EuclideanGeometry.descartesWitnessCircles`. -/
theorem descartesWitnessCircles_def (j : Fin 4) :
    descartesWitnessCircles j = ⟨descartesWitnessCenters j, descartesWitnessRadii j⟩ := rfl

@[simp]
theorem descartesWitnessCircles_center (j : Fin 4) :
    (descartesWitnessCircles j).center = descartesWitnessCenters j := rfl

@[simp]
theorem descartesWitnessCircles_radius (j : Fin 4) :
    (descartesWitnessCircles j).radius = descartesWitnessRadii j := rfl

private lemma complex_dist_eq_of_sq {w z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 = r ^ 2) :
    dist w z = r := by
  rw [Complex.dist_eq]
  have hnorm_sq : ‖w - z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hnorm_sq

/-- All six distinct pairs of `descartesWitnessCircles` are mutually externally tangent. -/
theorem descartesWitnessCircles_isExtTangent (j k : Fin 4) (hjk : j ≠ k) :
    (descartesWitnessCircles j).IsExtTangent (descartesWitnessCircles k) := by
  rw [Sphere.isExtTangent_iff_dist_center]
  fin_cases j <;> fin_cases k <;>
    simp only [descartesWitnessCircles, descartesWitnessCenters, descartesWitnessRadii]
  all_goals first
    | exact absurd rfl hjk
    | (refine ⟨complex_dist_eq_of_sq (by norm_num) ?_, by norm_num, by norm_num⟩
       simp [-add_zero, -sub_zero]; ring)

/-- Real Descartes quadratic form vanishes on `descartesWitnessCircles` with curvatures
$(1/3, 1/12, 1/12, 1)$. -/
theorem descartesWitnessCircles_descartesQuadForm :
    descartesQuadForm 2 (fun j ↦ (descartesWitnessCircles j).radius⁻¹) = 0 := by
  have h : (fun j : Fin 4 ↦ (descartesWitnessCircles j).radius⁻¹) =
      ![(3 : ℝ)⁻¹, 12⁻¹, 12⁻¹, 1] := by
    ext j; fin_cases j <;> simp [descartesWitnessCircles, descartesWitnessRadii]
  rw [h, descartesQuadForm_two_vec]; norm_num

/-- Complex Descartes quadratic form vanishes on `descartesWitnessCircles` with curvature-center
products $(4/3,\; -5/12 + i,\; -5/12 - i,\; 0)$. -/
theorem descartesWitnessCircles_complexDescartes :
    descartesComplexQuadForm
        (fun j ↦ ((descartesWitnessCircles j).radius⁻¹ : ℂ) *
          (descartesWitnessCircles j).center) = 0 := by
  have h : (fun j : Fin 4 ↦ ((descartesWitnessCircles j).radius⁻¹ : ℂ) *
        (descartesWitnessCircles j).center) =
      ![((3 : ℝ)⁻¹ : ℂ) * 4, ((12 : ℝ)⁻¹ : ℂ) * (-5 + 12 * Complex.I),
        ((12 : ℝ)⁻¹ : ℂ) * (-5 - 12 * Complex.I), 0] := by
    ext j; fin_cases j <;>
      simp [descartesWitnessCircles, descartesWitnessCenters, descartesWitnessRadii]
  rw [h, descartesComplexQuadForm_vec]
  apply Complex.ext <;> simp [sq]; norm_num

/-- $5 \times 5$ Cayley--Menger determinant vanishes on `descartesWitnessCircles`. -/
theorem descartesWitnessCircles_cayleyMengerDet :
    (circleCayleyMengerMatrix (descartesWitnessCircles 0).radius
      (descartesWitnessCircles 1).radius (descartesWitnessCircles 2).radius
      (descartesWitnessCircles 3).radius).det = 0 := by
  rw [det_circleCayleyMengerMatrix]
  change -32 * descartesRadiusPoly 3 12 12 1 = 0
  norm_num [descartesRadiusPoly_def]

/-- Non-tangent counterexample: four unit circles along the real axis at centers $(0, 2, 4, 6)$
fail pairwise tangency and have `descartesQuadForm 2` equal to $-4 \ne 0$. -/
@[expose] noncomputable def descartesCounterexampleCircles : Fin 4 → Sphere ℂ :=
  fun j ↦ ⟨(![0, 2, 4, 6] : Fin 4 → ℂ) j, 1⟩

/-- Definitional unfolding of `EuclideanGeometry.descartesCounterexampleCircles`. -/
theorem descartesCounterexampleCircles_def (j : Fin 4) :
    descartesCounterexampleCircles j = ⟨(![0, 2, 4, 6] : Fin 4 → ℂ) j, 1⟩ := rfl

@[simp]
theorem descartesCounterexampleCircles_center (j : Fin 4) :
    (descartesCounterexampleCircles j).center = (![0, 2, 4, 6] : Fin 4 → ℂ) j := rfl

@[simp]
theorem descartesCounterexampleCircles_radius (j : Fin 4) :
    (descartesCounterexampleCircles j).radius = 1 := rfl

/-- Circles `0` and `2` of `descartesCounterexampleCircles` are not externally tangent. -/
theorem descartesCounterexampleCircles_not_isExtTangent :
    ¬ (descartesCounterexampleCircles 0).IsExtTangent (descartesCounterexampleCircles 2) := by
  intro h
  have hd := h.dist_center
  simp only [descartesCounterexampleCircles, Matrix.cons_val_zero, Matrix.cons_val_two,
    Complex.dist_eq, zero_sub, norm_neg] at hd
  norm_num at hd

/-- The Descartes quadratic form `descartesQuadForm 2` is nonzero on
`descartesCounterexampleCircles`. -/
theorem descartesCounterexampleCircles_descartesQuadForm_ne_zero :
    descartesQuadForm 2 (fun j ↦ (descartesCounterexampleCircles j).radius⁻¹) ≠ 0 := by
  have h : (fun j : Fin 4 ↦ (descartesCounterexampleCircles j).radius⁻¹) = ![1, 1, 1, 1] := by
    ext j; fin_cases j <;> simp [descartesCounterexampleCircles]
  rw [h, descartesQuadForm_two_vec]; norm_num

end Witnesses

end EuclideanGeometry
