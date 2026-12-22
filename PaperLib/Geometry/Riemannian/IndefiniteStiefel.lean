/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Level.CylindricalGraph
public import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The Indefinite Stiefel Manifold $\mathrm{St}_{A, J}(n, k)$

Geometry and linear-algebraic analysis of the real indefinite Stiefel manifold
$\mathrm{St}_{A, J}(n, k) = \{X \in \mathbb{R}^{n \times k} \mid X^\top A X = J\}$ for symmetric
nonsingular $A \in \mathbb{R}^{n \times n}$ and symmetric involutory $J \in \mathbb{R}^{k \times k}$
($J^\top = J$, $J^2 = I_k$), equipped with the pseudo-Riemannian metric
$\langle Z_1, Z_2 \rangle_{A, J} = \mathrm{tr}(Z_1^\top A Z_2 J)$.

## Main declarations

* Set & predicate: `IndefiniteStiefel.IsIndefiniteStiefel`,
  `IndefiniteStiefel.indefiniteStiefelSet`, `IndefiniteStiefel.isClosed_indefiniteStiefelSet`,
  `IndefiniteStiefel.card_le_of_isIndefiniteStiefel`, and specialization bridges to
  `WeightedStiefel.IsWeightedStiefel` and `Matrix.stiefelMatrixSet`.
* Inertia nonemptiness: `IndefiniteStiefel.nonempty_indefiniteStiefelSet_iff`,
  `IndefiniteStiefel.nonempty_indefiniteStiefelSet_one_iff`.
* Smooth embedded submanifold: `IndefiniteStiefel.symMatrixSubmodule`,
  `IndefiniteStiefel.finrank_symMatrixSubmodule`, `IndefiniteStiefel.gramMap`,
  `IndefiniteStiefel.contDiff_gramMap`, `IndefiniteStiefel.fderiv_gramMap_apply`,
  `IndefiniteStiefel.isRegularValue_gramMap`, `IndefiniteStiefel.IndefiniteStiefelManifold`,
  `IndefiniteStiefel.indefiniteStiefelChartedSpace`,
  `IndefiniteStiefel.isManifold_indefiniteStiefelManifold`,
  `IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold`,
  `IndefiniteStiefel.isEmbeddedSubmanifold_indefiniteStiefelSet`,
  `IndefiniteStiefel.range_mfderiv_coe_indefiniteStiefelManifold`,
  `IndefiniteStiefel.submanifoldTangentSubspace_indefiniteStiefelSet`.
* Tangent space, metric, and projection: `IndefiniteStiefel.tangentSpaceSubmodule`,
  `IndefiniteStiefel.mem_tangentSpaceSubmodule_iff_exists_decompose`,
  `IndefiniteStiefel.indefiniteMetric`,
  `IndefiniteStiefel.eq_zero_of_forall_indefiniteMetric_eq_zero`,
  `IndefiniteStiefel.tangentProj`, `IndefiniteStiefel.indefiniteMetric_tangentProj_selfAdjoint`,
  `IndefiniteStiefel.eq_zero_of_mem_tangentSpaceSubmodule_of_forall_indefiniteMetric_eq_zero`.
* Group actions: `IndefiniteStiefel.IsIndefiniteOrthogonal`,
  `IndefiniteStiefel.indefiniteOrthogonalGroup`, left $O(A)$ and right $O(J)$ invariance
  and projection equivariance.

## References

* Dinh Van Tiep, Duong Thi Viet An, Nguyen Thi Ngoc Oanh, Nguyen Thanh Son, *A generalized
  canonical metric for optimization on the indefinite Stiefel manifold*, arXiv:2509.16113 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff Finset Manifold Matrix

namespace IndefiniteStiefel

/-! ### 1. Indefinite Stiefel predicate, set, closedness, and bridges -/

section Base

variable {n k : Type*} [Fintype n]

/-- Predicate asserting that $X \in \mathrm{St}_{A, J}(n, k)$, i.e. $X^\top A X = J$. -/
def IsIndefiniteStiefel (A : Matrix n n ℝ) (J : Matrix k k ℝ) (X : Matrix n k ℝ) : Prop :=
  Xᵀ * A * X = J

/-- Definitional expansion of `IndefiniteStiefel.IsIndefiniteStiefel`. -/
theorem isIndefiniteStiefel_def (A : Matrix n n ℝ) (J : Matrix k k ℝ) (X : Matrix n k ℝ) :
    IsIndefiniteStiefel A J X ↔ Xᵀ * A * X = J := Iff.rfl

/-- Characterization of `IndefiniteStiefel.IsIndefiniteStiefel`. -/
@[simp, grind =] theorem isIndefiniteStiefel_iff (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (X : Matrix n k ℝ) : IsIndefiniteStiefel A J X ↔ Xᵀ * A * X = J := Iff.rfl

/-- The indefinite Stiefel set $\{X \in \mathbb{R}^{n \times k} \mid X^\top A X = J\}$. -/
def indefiniteStiefelSet (A : Matrix n n ℝ) (J : Matrix k k ℝ) : Set (Matrix n k ℝ) :=
  {X : Matrix n k ℝ | IsIndefiniteStiefel A J X}

/-- Definitional expansion of `IndefiniteStiefel.indefiniteStiefelSet`. -/
theorem indefiniteStiefelSet_def (A : Matrix n n ℝ) (J : Matrix k k ℝ) :
    indefiniteStiefelSet A J = {X : Matrix n k ℝ | IsIndefiniteStiefel A J X} := rfl

/-- Membership criterion for `IndefiniteStiefel.indefiniteStiefelSet`. -/
@[simp, grind =] theorem mem_indefiniteStiefelSet_iff {A : Matrix n n ℝ} {J : Matrix k k ℝ}
    {X : Matrix n k ℝ} : X ∈ indefiniteStiefelSet A J ↔ IsIndefiniteStiefel A J X := Iff.rfl

/-- The indefinite Stiefel set $\mathrm{St}_{A, J}(n, k)$ is closed in $\mathbb{R}^{n \times k}$. -/
theorem isClosed_indefiniteStiefelSet (A : Matrix n n ℝ) (J : Matrix k k ℝ) :
    IsClosed (indefiniteStiefelSet A J) := by
  rw [show indefiniteStiefelSet A J =
      (fun X : Matrix n k ℝ ↦ Xᵀ * A * X) ⁻¹' {J} by ext X; simp]
  exact isClosed_singleton.preimage
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

section Bridges

variable [DecidableEq k]

/-- At $J = I_k$, `IsIndefiniteStiefel A 1 X` coincides with `WeightedStiefel.IsWeightedStiefel`. -/
theorem isIndefiniteStiefel_one_iff_isWeightedStiefel (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    IsIndefiniteStiefel A (1 : Matrix k k ℝ) X ↔ WeightedStiefel.IsWeightedStiefel A X := Iff.rfl

/-- At $J = I_k$, `indefiniteStiefelSet A 1` coincides with
`WeightedStiefel.WeightedStiefelSet k A`. -/
theorem indefiniteStiefelSet_one_eq_weightedStiefelSet (A : Matrix n n ℝ) :
    indefiniteStiefelSet A (1 : Matrix k k ℝ) = WeightedStiefel.WeightedStiefelSet k A := rfl

/-- At $A = I_n$ and $J = I_k$, `IsIndefiniteStiefel 1 1 X` coincides with
`Matrix.IsOrthonormalCols X`. -/
theorem isIndefiniteStiefel_one_one_iff_isOrthonormalCols [DecidableEq n] (X : Matrix n k ℝ) :
    IsIndefiniteStiefel (1 : Matrix n n ℝ) (1 : Matrix k k ℝ) X ↔ X.IsOrthonormalCols := by
  rw [isIndefiniteStiefel_one_iff_isWeightedStiefel,
    WeightedStiefel.isWeightedStiefel_one_iff_isOrthonormalCols]

/-- At $A = I_n$ and $J = I_k$, `indefiniteStiefelSet 1 1` coincides with
`Matrix.stiefelMatrixSet n k`. -/
theorem indefiniteStiefelSet_one_one_eq_stiefelMatrixSet [DecidableEq n] :
    indefiniteStiefelSet (1 : Matrix n n ℝ) (1 : Matrix k k ℝ) = Matrix.stiefelMatrixSet n k :=
  WeightedStiefel.weightedStiefelSet_one_eq_stiefelMatrixSet

/-- Left-invertibility: when $J^2 = I_k$ and $X^\top A X = J$, the matrix $J X^\top A$ is a left
inverse of $X$. -/
theorem IsIndefiniteStiefel.mul_left_inv_of_sq_eq_one [Fintype k] {A : Matrix n n ℝ}
    {J : Matrix k k ℝ} {X : Matrix n k ℝ} (hJ2 : J * J = 1) (hX : IsIndefiniteStiefel A J X) :
    (J * Xᵀ * A) * X = 1 := by
  calc (J * Xᵀ * A) * X = J * (Xᵀ * A * X) := by simp only [Matrix.mul_assoc]
    _ = J * J := by rw [(isIndefiniteStiefel_iff A J X).mp hX]
    _ = 1 := hJ2

/-- When $J^2 = I_k$ and $X \in \mathrm{St}_{A, J}(n, k)$, left multiplication by $X$ is
injective. -/
theorem IsIndefiniteStiefel.mulVec_injective_of_sq_eq_one [Fintype k] {A : Matrix n n ℝ}
    {J : Matrix k k ℝ} {X : Matrix n k ℝ} (hJ2 : J * J = 1) (hX : IsIndefiniteStiefel A J X) :
    Function.Injective X.mulVec := by
  intro u v huv
  have h := congrArg ((J * Xᵀ * A).mulVec) huv
  rwa [Matrix.mulVec_mulVec, hX.mul_left_inv_of_sq_eq_one hJ2, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, hX.mul_left_inv_of_sq_eq_one hJ2, Matrix.one_mulVec] at h

/-- Necessary dimension inequality: if $J^2 = I_k$ and $\mathrm{St}_{A, J}(n, k)$ is inhabited,
then $|k| \le |n|$. -/
theorem card_le_of_isIndefiniteStiefel [Fintype k] {A : Matrix n n ℝ} {J : Matrix k k ℝ}
    {X : Matrix n k ℝ} (hJ2 : J * J = 1) (hX : IsIndefiniteStiefel A J X) :
    Fintype.card k ≤ Fintype.card n := by
  have hinj : Function.Injective X.mulVecLin := hX.mulVec_injective_of_sq_eq_one hJ2
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hinj

end Bridges

end Base

/-! ### 2. Nonemptiness via Hermitian inertia -/

section Inertia

open QuadraticMap

/-- For a real symmetric matrix $A$, the positive index of inertia of its quadratic form equals
`(Matrix.isHermitian_iff_isSymm.mpr hA).posInertia`. -/
theorem sigPos_toQuadraticForm'_eq_posInertia {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    sigPos A.toQuadraticForm' = (Matrix.isHermitian_iff_isSymm.mpr hA).posInertia := by
  have hreal : A.realify = Matrix.fromBlocks A 0 0 A := by
    conv_lhs => rw [show A = A.map (algebraMap ℝ ℝ) from by simp]
    exact Matrix.realify_map_ofReal A
  have h := (Matrix.isHermitian_iff_isSymm.mpr hA).sigPos_toQuadraticForm'_realify
  rw [hreal, Equivalent.sigPos_eq ⟨Matrix.isometryEquivFromBlocks A A⟩,
    QuadraticForm.sigPos_prod] at h
  omega

/-- For a real symmetric matrix $A$, the negative index of inertia of its quadratic form equals
`(Matrix.isHermitian_iff_isSymm.mpr hA).negInertia`. -/
theorem sigNeg_toQuadraticForm'_eq_negInertia {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    sigNeg A.toQuadraticForm' = (Matrix.isHermitian_iff_isSymm.mpr hA).negInertia := by
  have hreal : A.realify = Matrix.fromBlocks A 0 0 A := by
    conv_lhs => rw [show A = A.map (algebraMap ℝ ℝ) from by simp]
    exact Matrix.realify_map_ofReal A
  have h := (Matrix.isHermitian_iff_isSymm.mpr hA).sigNeg_toQuadraticForm'_realify
  rw [hreal, Equivalent.sigNeg_eq ⟨Matrix.isometryEquivFromBlocks A A⟩,
    QuadraticForm.sigNeg_prod] at h
  omega

private lemma sq_eigenvalues_eq_one_of_sq_eq_one {k : Type*} [Fintype k] [DecidableEq k]
    {J : Matrix k k ℝ} (hJ : J.IsSymm) (hJ2 : J * J = 1) (j : k) :
    (Matrix.isHermitian_iff_isSymm.mpr hJ).eigenvalues j ^ 2 = 1 := by
  set hJh := Matrix.isHermitian_iff_isSymm.mpr hJ
  let U : Matrix k k ℝ := (hJh.eigenvectorUnitary : Matrix k k ℝ)
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hJh.eigenvectorUnitary
  have hdiag : Uᵀ * J * U = Matrix.diagonal hJh.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hJh.conjStarAlgAut_star_eigenvectorUnitary
  have hsq : Matrix.diagonal (fun i ↦ hJh.eigenvalues i ^ 2) = 1 := by
    calc Matrix.diagonal (fun i ↦ hJh.eigenvalues i ^ 2)
        = Matrix.diagonal hJh.eigenvalues * Matrix.diagonal hJh.eigenvalues := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
      _ = (Uᵀ * J * U) * (Uᵀ * J * U) := by rw [← hdiag]
      _ = Uᵀ * J * (U * Uᵀ) * J * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (J * J) * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hJ2, Matrix.mul_one]
      _ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_star_mul_self hJh.eigenvectorUnitary
  simpa using congr_fun (congr_fun hsq j) j

/-- **Inertia characterization of nonemptiness.** Let $A \in \mathbb{R}^{n \times n}$ be symmetric
and nonsingular, and let $J \in \mathbb{R}^{k \times k}$ be symmetric and involutory ($J^2 = I_k$).
Then $\mathrm{St}_{A, J}(n, k)$ is nonempty if and only if the positive and negative inertia indices
of $J$ do not exceed those of $A$: $i_+(J) \le i_+(A)$ and $i_-(J) \le i_-(A)$. -/
theorem nonempty_indefiniteStiefelSet_iff {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} {J : Matrix k k ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    (indefiniteStiefelSet A J).Nonempty ↔
      (Matrix.isHermitian_iff_isSymm.mpr hJ).posInertia ≤
        (Matrix.isHermitian_iff_isSymm.mpr hA).posInertia ∧
      (Matrix.isHermitian_iff_isSymm.mpr hJ).negInertia ≤
        (Matrix.isHermitian_iff_isSymm.mpr hA).negInertia := by
  classical
  set hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  set hJh := Matrix.isHermitian_iff_isSymm.mpr hJ
  constructor
  · rintro ⟨X, hX⟩
    have hinj : Function.Injective X.mulVecLin := hX.mulVec_injective_of_sq_eq_one hJ2
    let W := LinearMap.range X.mulVecLin
    let e : (k → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofInjective X.mulVecLin hinj
    have hequiv : J.toQuadraticForm'.Equivalent (A.toQuadraticForm'.restrict W) := by
      refine ⟨⟨e, fun y ↦ ?_⟩⟩
      rw [QuadraticMap.restrict_apply, Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
      change (X *ᵥ y) ⬝ᵥ A *ᵥ (X *ᵥ y) = y ⬝ᵥ J *ᵥ y
      calc (X *ᵥ y) ⬝ᵥ A *ᵥ (X *ᵥ y)
          = (y ᵥ* Xᵀ) ⬝ᵥ A *ᵥ (X *ᵥ y) := by rw [← Matrix.vecMul_transpose]
        _ = y ⬝ᵥ Xᵀ *ᵥ (A *ᵥ (X *ᵥ y)) := (Matrix.dotProduct_mulVec y Xᵀ _).symm
        _ = y ⬝ᵥ (Xᵀ * A * X) *ᵥ y := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = y ⬝ᵥ J *ᵥ y := by rw [(isIndefiniteStiefel_iff A J X).mp hX]
    constructor
    · rw [← sigPos_toQuadraticForm'_eq_posInertia hJ, ← sigPos_toQuadraticForm'_eq_posInertia hA,
        hequiv.sigPos_eq]
      exact QuadraticForm.sigPos_restrict_le A.toQuadraticForm' W
    · rw [← sigNeg_toQuadraticForm'_eq_negInertia hJ, ← sigNeg_toQuadraticForm'_eq_negInertia hA,
        hequiv.sigNeg_eq]
      exact QuadraticForm.sigNeg_restrict_le A.toQuadraticForm' W
  · rintro ⟨hpos, hneg⟩
    let U_A : Matrix n n ℝ := (hAh.eigenvectorUnitary : Matrix n n ℝ)
    let U_J : Matrix k k ℝ := (hJh.eigenvectorUnitary : Matrix k k ℝ)
    let lamA := hAh.eigenvalues
    let lamJ := hJh.eigenvalues
    have hA_ne : ∀ i : n, lamA i ≠ 0 := by
      have hdet0 : A.det ≠ 0 := hAdet.ne_zero
      rw [hAh.det_eq_prod_eigenvalues] at hdet0
      simpa [Finset.prod_ne_zero_iff] using hdet0
    have hJ_sq : ∀ j : k, lamJ j ^ 2 = 1 := fun j ↦ sq_eigenvalues_eq_one_of_sq_eq_one hJ hJ2 j
    have hJ_ne : ∀ j : k, lamJ j ≠ 0 := fun j h0 ↦ by have := hJ_sq j; simp [h0] at this
    have hJ_sign : ∀ j : k, (if 0 < lamJ j then (1 : ℝ) else -1) = lamJ j := fun j ↦ by
      rcases sq_eq_one_iff.mp (hJ_sq j) with hj | hj <;> simp [hj]
    let ε_A : n → ℝ := fun i ↦ if 0 < lamA i then 1 else -1
    have hpos_card :
        Fintype.card {j : k // 0 < lamJ j} ≤ Fintype.card {i : n // 0 < lamA i} := by
      simpa [hJh.posInertia_def, hAh.posInertia_def, Fintype.card_subtype] using hpos
    have hneg_card :
        Fintype.card {j : k // lamJ j < 0} ≤ Fintype.card {i : n // lamA i < 0} := by
      simpa [hJh.negInertia_def, hAh.negInertia_def, Fintype.card_subtype] using hneg
    obtain ⟨φ₁⟩ := Function.Embedding.nonempty_of_card_le hpos_card
    obtain ⟨φ₂⟩ := Function.Embedding.nonempty_of_card_le hneg_card
    let φFun : k → n := fun j ↦ if hj : 0 < lamJ j then (φ₁ ⟨j, hj⟩).val
      else (φ₂ ⟨j, lt_of_le_of_ne (not_lt.mp hj) (hJ_ne j)⟩).val
    have hφ_inj : Function.Injective φFun := fun j₁ j₂ h12 ↦ by
      by_cases h1 : 0 < lamJ j₁ <;> by_cases h2 : 0 < lamJ j₂
      · simp only [φFun, h1, ↓reduceDIte, h2] at h12
        exact congrArg Subtype.val (φ₁.injective (Subtype.ext h12))
      · simp only [φFun, h1, ↓reduceDIte, h2] at h12
        have hp := (φ₁ ⟨j₁, h1⟩).property
        have hn := (φ₂ ⟨j₂, lt_of_le_of_ne (not_lt.mp h2) (hJ_ne j₂)⟩).property
        rw [h12] at hp; exact False.elim (lt_asymm hp hn)
      · simp only [φFun, h1, ↓reduceDIte, h2] at h12
        have hn := (φ₂ ⟨j₁, lt_of_le_of_ne (not_lt.mp h1) (hJ_ne j₁)⟩).property
        have hp := (φ₁ ⟨j₂, h2⟩).property
        rw [h12] at hn; exact False.elim (lt_asymm hp hn)
      · simp only [φFun, h1, ↓reduceDIte, h2] at h12
        exact congrArg Subtype.val (φ₂.injective (Subtype.ext h12))
    let φ : k ↪ n := ⟨φFun, hφ_inj⟩
    have hφ : ∀ j : k, ε_A (φ j) = lamJ j := fun j ↦ by
      by_cases hj : 0 < lamJ j
      · have hφ_pos : φ j = (φ₁ ⟨j, hj⟩).val := by dsimp [φ, φFun]; split_ifs; rfl
        have hp : 0 < lamA (φ j) := hφ_pos ▸ (φ₁ ⟨j, hj⟩).property
        rw [← hJ_sign j]
        dsimp [ε_A]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj))]
      · have hφ_neg : φ j = (φ₂ ⟨j, lt_of_le_of_ne (not_lt.mp hj) (hJ_ne j)⟩).val := by
          dsimp [φ, φFun]; split_ifs; rfl
        have hn : lamA (φ j) < 0 := hφ_neg ▸ (φ₂ ⟨j, _⟩).property
        rw [← hJ_sign j]
        dsimp [ε_A]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hn h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]
    let D_A : Matrix n n ℝ := Matrix.diagonal fun i ↦ (Real.sqrt |lamA i|)⁻¹
    let S_φ : Matrix n k ℝ := Matrix.of fun i j ↦ if i = φ j then 1 else 0
    let X : Matrix n k ℝ := U_A * D_A * S_φ * U_Jᵀ
    refine ⟨X, ?_⟩
    rw [mem_indefiniteStiefelSet_iff, isIndefiniteStiefel_iff]
    have hUA : U_Aᵀ * A * U_A = Matrix.diagonal lamA := by
      simpa [U_A, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        hAh.conjStarAlgAut_star_eigenvectorUnitary
    have hJeq : U_J * Matrix.diagonal lamJ * U_Jᵀ = J := by
      simpa [U_J, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hJh.spectral_theorem.symm
    have hDA_mul : D_Aᵀ * Matrix.diagonal lamA * D_A = Matrix.diagonal ε_A := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      have hpos_abs : 0 < |lamA i| := abs_pos.mpr (hA_ne i)
      have hsq_sqrt : (Real.sqrt |lamA i|)⁻¹ * (Real.sqrt |lamA i|)⁻¹ = |lamA i|⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hpos_abs.le]
      calc (Real.sqrt |lamA i|)⁻¹ * lamA i * (Real.sqrt |lamA i|)⁻¹
          = lamA i * ((Real.sqrt |lamA i|)⁻¹ * (Real.sqrt |lamA i|)⁻¹) := by ring
        _ = lamA i * |lamA i|⁻¹ := by rw [hsq_sqrt]
        _ = ε_A i := by
          rcases lt_or_gt_of_ne (hA_ne i) with hlt | hgt
          · simp [ε_A, hlt.not_gt, abs_of_neg hlt, mul_inv_cancel₀ hlt.ne]
          · simp [ε_A, hgt, abs_of_pos hgt, mul_inv_cancel₀ hgt.ne']
    have hSφ : S_φᵀ * Matrix.diagonal ε_A * S_φ = Matrix.diagonal lamJ := by
      ext j₁ j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, S_φ,
        Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h12 : j₁ = j₂
      · subst h12; simp [hφ j₁]
      · simp [h12, φ.injective.ne (Ne.symm h12)]
    calc Xᵀ * A * X
        = (U_J * S_φᵀ * D_Aᵀ * (U_Aᵀ * A * U_A) * D_A * S_φ * U_Jᵀ) := by
          simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = U_J * S_φᵀ * (D_Aᵀ * Matrix.diagonal lamA * D_A) * S_φ * U_Jᵀ := by
          rw [hUA]; simp only [Matrix.mul_assoc]
      _ = U_J * (S_φᵀ * Matrix.diagonal ε_A * S_φ) * U_Jᵀ := by
          rw [hDA_mul]; simp only [Matrix.mul_assoc]
      _ = U_J * Matrix.diagonal lamJ * U_Jᵀ := by rw [hSφ]
      _ = J := hJeq

/-- Specialization to $J = I_k$: $\mathrm{St}_{A, I_k}(n, k)$ is nonempty iff
$|k| \le i_+(A)$. -/
theorem nonempty_indefiniteStiefelSet_one_iff {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) :
    (indefiniteStiefelSet A (1 : Matrix k k ℝ)).Nonempty ↔
      Fintype.card k ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).posInertia := by
  have h1 : (1 : Matrix k k ℝ).IsSymm := Matrix.isSymm_one
  have hpos1 : (Matrix.isHermitian_iff_isSymm.mpr h1).posInertia = Fintype.card k := by
    rw [← sigPos_toQuadraticForm'_eq_posInertia h1]
    have h1q : (1 : Matrix k k ℝ).toQuadraticForm' =
        QuadraticMap.weightedSumSquares ℝ (fun _ : k ↦ (1 : ℝ)) := by
      ext y
      simp [Matrix.toQuadraticForm'_apply, dotProduct, QuadraticMap.weightedSumSquares_apply]
    rw [h1q, QuadraticForm.sigPos_weightedSumSquares]
    simp
  have hneg1 : (Matrix.isHermitian_iff_isSymm.mpr h1).negInertia = 0 := by
    rw [← sigNeg_toQuadraticForm'_eq_negInertia h1]
    have h1q : (1 : Matrix k k ℝ).toQuadraticForm' =
        QuadraticMap.weightedSumSquares ℝ (fun _ : k ↦ (1 : ℝ)) := by
      ext y
      simp [Matrix.toQuadraticForm'_apply, dotProduct, QuadraticMap.weightedSumSquares_apply]
    rw [h1q, QuadraticForm.sigNeg_weightedSumSquares]
    simp [not_lt_of_gt zero_lt_one]
  rw [nonempty_indefiniteStiefelSet_iff hA hAdet h1 (Matrix.one_mul 1), hpos1, hneg1]
  simp

end Inertia

/-! ### 3. Smooth embedded submanifold structure -/

section Manifold

/-- The linear subspace of real symmetric $k \times k$ matrices. -/
def symMatrixSubmodule (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := {S : Matrix (Fin k) (Fin k) ℝ | S.IsSymm}
  zero_mem' := by exact Matrix.isSymm_zero
  add_mem' := by intro _ _ h₁ h₂; exact h₁.add h₂
  smul_mem' := by intro c _ h; exact h.smul c

/-- Membership criterion for `IndefiniteStiefel.symMatrixSubmodule`. -/
@[simp, grind =]
theorem mem_symMatrixSubmodule_iff {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} :
    S ∈ symMatrixSubmodule k ↔ S.IsSymm :=
  Iff.rfl

/-- Linear equivalence identifying symmetric $k \times k$ matrices with functions on unordered
pairs `Sym2 (Fin k)`. -/
def symMatrixSubmoduleEquiv (k : ℕ) :
    symMatrixSubmodule k ≃ₗ[ℝ] (Sym2 (Fin k) → ℝ) where
  toFun S := Sym2.lift ⟨fun i j ↦ S.val i j, fun i j ↦
      (mem_symMatrixSubmodule_iff.mp S.property).apply j i⟩
  map_add' S T := by
    ext z
    induction z using Sym2.ind
    simp
  map_smul' c S := by
    ext z
    induction z using Sym2.ind
    simp
  invFun f := ⟨Matrix.of fun i j ↦ f s(i, j), by
    rw [mem_symMatrixSubmodule_iff]
    ext i j
    simp [Sym2.eq_swap]⟩
  left_inv S := by
    ext i j
    simp
  right_inv f := by
    ext z
    induction z using Sym2.ind
    simp

/-- Dimension of the real symmetric matrix space: $\dim \mathrm{Sym}_k(\mathbb{R}) = k(k+1)/2$. -/
theorem finrank_symMatrixSubmodule (k : ℕ) :
    Module.finrank ℝ (symMatrixSubmodule k) = k * (k + 1) / 2 := by
  rw [(symMatrixSubmoduleEquiv k).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem finrank_matrix (n k : ℕ) :
    Module.finrank ℝ (Matrix (Fin n) (Fin k) ℝ) = n * k := by
  let e : Matrix (Fin n) (Fin k) ℝ ≃ₗ[ℝ] (Fin n × Fin k → ℝ) :=
    { toFun := fun M p ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Remaining ambient dimension: $\dim \mathbb{R}^{n \times k} - \dim \mathrm{Sym}_k(\mathbb{R}) =
n k - k(k+1)/2$. -/
theorem finrank_matrix_sub_finrank_symMatrixSubmodule (n k : ℕ) :
    Module.finrank ℝ (Matrix (Fin n) (Fin k) ℝ) - Module.finrank ℝ (symMatrixSubmodule k) =
      n * k - k * (k + 1) / 2 := by
  rw [finrank_symMatrixSubmodule, finrank_matrix]

/-- The symmetric Gram map $X \mapsto X^\top A X$ into `symMatrixSubmodule k`. -/
def gramMap {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (X : Matrix (Fin n) (Fin k) ℝ) : symMatrixSubmodule k :=
  ⟨Xᵀ * A * X, by
    rw [mem_symMatrixSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]⟩

/-- Defining formula for `IndefiniteStiefel.gramMap`. -/
@[simp, grind =]
theorem coe_gramMap_apply {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    ((gramMap k A hA X : symMatrixSubmodule k) : Matrix (Fin k) (Fin k) ℝ) = Xᵀ * A * X :=
  rfl

/-- Level-set identification: `gramMap k A hA X = ⟨J, hJ⟩ ↔ IsIndefiniteStiefel A J X`. -/
theorem gramMap_eq_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ : J.IsSymm) (X : Matrix (Fin n) (Fin k) ℝ) :
    gramMap k A hA X = ⟨J, hJ⟩ ↔ IsIndefiniteStiefel A J X := by
  simp [Subtype.ext_iff, isIndefiniteStiefel_iff]

section Calculus
open scoped Matrix.Norms.Frobenius

/-- The topology induced by the Frobenius norm on real matrices, definitionally equal to the
entrywise product topology. -/
noncomputable abbrev frobeniusTopologicalSpace (m p : Type*) [Fintype m] [Fintype p] :
    TopologicalSpace (Matrix m p ℝ) :=
  (Matrix.frobeniusNormedAddCommGroup (m := m) (n := p) (α := ℝ)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

attribute [local instance] frobeniusTopologicalSpace

private noncomputable def symGramBilin {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin n) (Fin k) ℝ →L[ℝ] symMatrixSubmodule k :=
  let B : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] symMatrixSubmodule k :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ ⟨Matrix.symPart (Xᵀ * A * Y), Matrix.isSymm_symPart _⟩
          map_add' := fun Y₁ Y₂ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.symPart_add])
          map_smul' := fun c Y ↦ Subtype.ext (by simp [Matrix.mul_smul, Matrix.symPart_smul]) }
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦
        Subtype.ext (by simp [Matrix.transpose_add, Matrix.add_mul, Matrix.symPart_add])
      map_smul' := fun c X ↦ LinearMap.ext fun Y ↦
        Subtype.ext (by simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.symPart_smul]) }
  B.mkContinuous₂ ‖A‖ fun X Y ↦ by
    change ‖Matrix.symPart (Xᵀ * A * Y)‖ ≤ ‖A‖ * ‖X‖ * ‖Y‖
    have hnorm : ‖Xᵀ * A * Y‖ ≤ ‖A‖ * ‖X‖ * ‖Y‖ := by
      calc ‖Xᵀ * A * Y‖ ≤ ‖Xᵀ * A‖ * ‖Y‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Xᵀ‖ * ‖A‖) * ‖Y‖ := mul_le_mul_of_nonneg_right
            (Matrix.frobenius_norm_mul _ _) (norm_nonneg Y)
        _ = ‖A‖ * ‖X‖ * ‖Y‖ := by rw [Matrix.frobenius_norm_transpose]; ring
    calc ‖Matrix.symPart (Xᵀ * A * Y)‖
        = ‖(2 : ℝ)⁻¹ • (Xᵀ * A * Y + (Xᵀ * A * Y)ᵀ)‖ := rfl
      _ = (2 : ℝ)⁻¹ * ‖Xᵀ * A * Y + (Xᵀ * A * Y)ᵀ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2 : ℝ)⁻¹ * (‖Xᵀ * A * Y‖ + ‖(Xᵀ * A * Y)ᵀ‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖Xᵀ * A * Y‖ := by rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ ‖A‖ * ‖X‖ * ‖Y‖ := hnorm

private theorem gramMap_eq_symGramBilin {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    gramMap k A hA X = symGramBilin A X X := by
  ext i j
  have hsym : (Xᵀ * A * X).IsSymm := (gramMap k A hA X).property
  change (Xᵀ * A * X) i j = Matrix.symPart (Xᵀ * A * X) i j
  rw [(Matrix.symPart_eq_self_iff _).mpr hsym]

/-- Smoothness (`C^m` for every regularity order $m$) of `IndefiniteStiefel.gramMap`. -/
theorem contDiff_gramMap {n k : ℕ} {m : WithTop ℕ∞} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : ContDiff ℝ m (gramMap k A hA) := by
  have heq : gramMap k A hA = fun X ↦ symGramBilin A X X :=
    funext (gramMap_eq_symGramBilin A hA)
  rw [heq]
  exact (symGramBilin A).contDiff.clm_apply contDiff_id

private theorem symGramBilin_add_flip {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (X Z : Matrix (Fin n) (Fin k) ℝ) :
    ((symGramBilin A X + (symGramBilin A).flip X) Z : Matrix (Fin k) (Fin k) ℝ) =
      Zᵀ * A * X + Xᵀ * A * Z := by
  have htr : (Xᵀ * A * Z)ᵀ = Zᵀ * A * X := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  change Matrix.symPart (Xᵀ * A * Z) + Matrix.symPart (Zᵀ * A * X) = Zᵀ * A * X + Xᵀ * A * Z
  rw [← htr]
  ext i j
  simp only [Matrix.add_apply, Matrix.symPart_apply, Matrix.transpose_apply]
  ring

/-- Differential of `gramMap k A hA` at $X$ applied to $Z$:
$\mathrm{D}_X(\mathrm{gramMap})(Z) = Z^\top A X + X^\top A Z$. -/
@[simp]
theorem fderiv_gramMap_apply {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (X Z : Matrix (Fin n) (Fin k) ℝ) :
    ((fderiv ℝ (gramMap k A hA) X Z : symMatrixSubmodule k) : Matrix (Fin k) (Fin k) ℝ) =
      Zᵀ * A * X + Xᵀ * A * Z := by
  have h := ((symGramBilin A).hasFDerivAt (x := X)).clm_apply (hasFDerivAt_id X)
  have h' : HasFDerivAt (gramMap k A hA)
      ((symGramBilin A X).comp (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin k) ℝ)) +
        (symGramBilin A).flip X) X :=
    h.congr_of_eventuallyEq (.of_forall fun Y ↦ gramMap_eq_symGramBilin A hA Y)
  rw [h'.fderiv, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_id]
  exact symGramBilin_add_flip hA X Z

/-- Every symmetric involutory matrix $J$ ($J^\top = J$, $J^2 = I_k$) is a regular value of
`gramMap k A hA`, with explicit right inverse $S \mapsto \frac{1}{2} X J S$ at any
$X \in \mathrm{St}_{A, J}(n, k)$. -/
theorem isRegularValue_gramMap {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) 𝓘(ℝ, symMatrixSubmodule k)
      (gramMap k A hA) ⟨J, hJ⟩ := by
  refine TauCeti.isRegularValue_iff.2 fun X hX ↦ ?_
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  have hXeq : Xᵀ * A * X = J :=
    (isIndefiniteStiefel_iff A J X).mp ((gramMap_eq_iff A hA J hJ X).1 hX)
  intro S
  refine ⟨(2 : ℝ)⁻¹ • (X * J * S.val), Subtype.ext ?_⟩
  rw [fderiv_gramMap_apply]
  have hS : S.valᵀ = S.val := (mem_symMatrixSubmodule_iff.mp S.property).eq
  calc ((2 : ℝ)⁻¹ • (X * J * S.val))ᵀ * A * X + Xᵀ * A * ((2 : ℝ)⁻¹ • (X * J * S.val))
      = (2 : ℝ)⁻¹ • (S.val * J * (Xᵀ * A * X) + (Xᵀ * A * X) * J * S.val) := by
          simp only [Matrix.transpose_smul, Matrix.transpose_mul, hS, hJ.eq,
            Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_assoc]
    _ = (2 : ℝ)⁻¹ • (S.val * (J * J) + (J * J) * S.val) := by
          rw [hXeq]; simp only [Matrix.mul_assoc]
    _ = (2 : ℝ)⁻¹ • (S.val + S.val) := by rw [hJ2, Matrix.mul_one, Matrix.one_mul]
    _ = S.val := by ext i j; simp; ring

end Calculus

/-- The indefinite Stiefel manifold $\mathrm{St}_{A, J}(n, k)$ as a subtype of
$\mathbb{R}^{n \times k}$, equipped with the regular-level smooth atlas when $A$ is symmetric and
$J$ is symmetric involutory. -/
abbrev IndefiniteStiefelManifold {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) : Type :=
  {X : Matrix (Fin n) (Fin k) ℝ // IsIndefiniteStiefel A J X}

section SubmanifoldStructure
open scoped Matrix.Norms.Frobenius
attribute [local instance] frobeniusTopologicalSpace

/-- Topological identification between `IndefiniteStiefelManifold A J` and the level set
`gramMap k A hA ⁻¹' {⟨J, hJ⟩}`. -/
noncomputable def indefiniteStiefelHomeomorph {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) :
    IndefiniteStiefelManifold A J ≃ₜ
      {X : Matrix (Fin n) (Fin k) ℝ // gramMap k A hA X = ⟨J, hJ⟩} :=
  (Homeomorph.refl _).subtype fun X ↦ (gramMap_eq_iff A hA J hJ X).symm

@[simp]
theorem coe_indefiniteStiefelHomeomorph_apply {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm)
    (X : IndefiniteStiefelManifold A J) :
    ((indefiniteStiefelHomeomorph hA hJ X :
      {X : Matrix (Fin n) (Fin k) ℝ // gramMap k A hA X = ⟨J, hJ⟩}) :
        Matrix (Fin n) (Fin k) ℝ) = X.val :=
  rfl

@[simp]
theorem coe_indefiniteStiefelHomeomorph_symm_apply {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm)
    (X : {X : Matrix (Fin n) (Fin k) ℝ // gramMap k A hA X = ⟨J, hJ⟩}) :
    ((indefiniteStiefelHomeomorph hA hJ).symm X : Matrix (Fin n) (Fin k) ℝ) = X.val :=
  rfl

private noncomputable abbrev gramLevelChartedSpace {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    ChartedSpace (Fin (n * k - k * (k + 1) / 2) → ℝ)
      {X : Matrix (Fin n) (Fin k) ℝ // gramMap k A hA X = ⟨J, hJ⟩} :=
  TauCeti.regularLevelChartedSpace (n := n * k - k * (k + 1) / 2)
    (fun _ _ ↦ (contDiff_gramMap (k := k) hA).contMDiff.contMDiffAt)
    (isRegularValue_gramMap hA hJ hJ2)
    (finrank_matrix_sub_finrank_symMatrixSubmodule n k)

private theorem isManifold_gramLevel {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    let _ := gramLevelChartedSpace hA hJ hJ2
    IsManifold 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞
      {X : Matrix (Fin n) (Fin k) ℝ // gramMap k A hA X = ⟨J, hJ⟩} := by
  let _ := gramLevelChartedSpace hA hJ hJ2
  dsimp only
  exact TauCeti.isManifold_regularLevel (m := ∞) (by simp)
    (fun _ _ ↦ (contDiff_gramMap (k := k) hA).contMDiff.contMDiffAt)
    (isRegularValue_gramMap hA hJ hJ2)
    (finrank_matrix_sub_finrank_symMatrixSubmodule n k)

/-- The smooth atlas of `IndefiniteStiefelManifold A J`, modelled on
$\mathbb{R}^{n k - k(k+1)/2}$, transported from `TauCeti.regularLevelChartedSpace`. -/
@[instance_reducible]
noncomputable def indefiniteStiefelChartedSpace {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    ChartedSpace (Fin (n * k - k * (k + 1) / 2) → ℝ) (IndefiniteStiefelManifold A J) :=
  let cL := TauCeti.regularLevelChartedSpace (n := n * k - k * (k + 1) / 2)
    (fun _ _ ↦ (contDiff_gramMap (k := k) hA).contMDiff.contMDiffAt)
    (isRegularValue_gramMap hA hJ hJ2)
    (finrank_matrix_sub_finrank_symMatrixSubmodule n k)
  (indefiniteStiefelHomeomorph hA hJ).pullbackChartedSpace (cM := cL)

/-- **Smooth manifold structure on $\mathrm{St}_{A, J}(n, k)$.** When $A$ is symmetric and $J$
is symmetric involutory, `IndefiniteStiefelManifold A J` is a $C^\infty$ manifold of dimension
$n k - k(k+1)/2$. -/
theorem isManifold_indefiniteStiefelManifold {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    let _ := indefiniteStiefelChartedSpace hA hJ hJ2
    IsManifold 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ (IndefiniteStiefelManifold A J) := by
  let _ := indefiniteStiefelChartedSpace hA hJ hJ2
  have hML := isManifold_gramLevel hA hJ hJ2
  dsimp only at hML ⊢
  exact (indefiniteStiefelHomeomorph hA hJ).pullback_isManifold
    (cM := gramLevelChartedSpace hA hJ hJ2) (manifoldM := hML) _ _

noncomputable instance instChartedSpaceIndefiniteStiefelManifold
    {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] :
    ChartedSpace (Fin (n * k - k * (k + 1) / 2) → ℝ) (IndefiniteStiefelManifold A J) :=
  indefiniteStiefelChartedSpace Fact.out Fact.out Fact.out

instance instIsManifoldIndefiniteStiefelManifold
    {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] :
    IsManifold 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ (IndefiniteStiefelManifold A J) :=
  isManifold_indefiniteStiefelManifold Fact.out Fact.out Fact.out

/-- **Smooth embedding of $\mathrm{St}_{A, J}(n, k)$ into $\mathbb{R}^{n \times k}$.** -/
theorem isSmoothEmbedding_coe_indefiniteStiefelManifold {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    let _ := indefiniteStiefelChartedSpace hA hJ hJ2
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) ∞
      (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) := by
  let K := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  let cL := gramLevelChartedSpace hA hJ hJ2
  have hML := isManifold_gramLevel hA hJ hJ2
  let _ := indefiniteStiefelChartedSpace hA hJ hJ2
  have hM := isManifold_indefiniteStiefelManifold hA hJ hJ2
  dsimp only at hML hM ⊢
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  have hcoe : (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) =
      Subtype.val ∘ (indefiniteStiefelHomeomorph hA hJ).pullbackDiffeomorph (cM := cL) K ∞ := by
    funext X
    rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph]
    rfl
  rw [hcoe]
  exact (TauCeti.isImmersionOfComplement_comp_diffeomorph
    (e := (indefiniteStiefelHomeomorph hA hJ).pullbackDiffeomorph (cM := cL) K ∞)
    (TauCeti.isImmersionOfComplement_coe_regularLevel (m := ∞) (by simp)
      (fun _ _ ↦ (contDiff_gramMap (k := k) hA).contMDiff.contMDiffAt)
      (isRegularValue_gramMap hA hJ hJ2)
      (finrank_matrix_sub_finrank_symMatrixSubmodule n k))).isImmersion

/-- **Embedded submanifold theorem.** For every symmetric $A \in \mathbb{R}^{n \times n}$ and
symmetric involutory $J \in \mathbb{R}^{k \times k}$, `indefiniteStiefelSet A J` is a
$(n k - k(k+1)/2)$-dimensional $C^\infty$ embedded submanifold of $\mathbb{R}^{n \times k}$. -/
theorem isEmbeddedSubmanifold_indefiniteStiefelSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) ∞
      (n * k - k * (k + 1) / 2) (indefiniteStiefelSet A J) := by
  have hpre : indefiniteStiefelSet A J = (gramMap k A hA) ⁻¹' {⟨J, hJ⟩} := by
    ext X
    simp only [mem_indefiniteStiefelSet_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact (gramMap_eq_iff A hA J hJ X).symm
  by_cases hdim : k * (k + 1) / 2 ≤ n * k
  · have hdim' : Module.finrank ℝ (symMatrixSubmodule k) ≤
        Module.finrank ℝ (Matrix (Fin n) (Fin k) ℝ) := by
      rw [finrank_symMatrixSubmodule, finrank_matrix]; exact hdim
    rw [hpre, ← finrank_matrix_sub_finrank_symMatrixSubmodule n k]
    exact Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp)
      (contDiff_gramMap (k := k) (m := ∞) hA).contMDiff
      BoundarylessManifold.isInteriorPoint
      (isRegularValue_gramMap hA hJ hJ2) hdim'
  · have hkn : ¬ k ≤ n := by
      intro hle
      apply hdim
      calc k * (k + 1) / 2 ≤ k * k := by
            rcases k with _ | k
            · simp
            · exact Nat.div_le_of_le_mul (by nlinarith)
        _ ≤ n * k := Nat.mul_le_mul_right k hle
    have hempty : indefiniteStiefelSet A J = ∅ := by
      ext X
      simp only [Set.mem_empty_iff_false, iff_false, mem_indefiniteStiefelSet_iff]
      intro hX
      exact hkn (by simpa using card_le_of_isIndefiniteStiefel hJ2 hX)
    rw [hempty]
    refine Manifold.isEmbeddedSubmanifold_empty _ _ ?_
    have hzero : n * k - k * (k + 1) / 2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hdim)
    rw [hzero]
    exact Nat.zero_le _

/-- **Tangent space of $\mathrm{St}_{A, J}(n, k)$** (vector-valued derivative): at any
$X \in \mathrm{St}_{A, J}(n, k)$, the range of `mvfderiv` of the inclusion equals
$\ker(\mathrm{D}_X(\mathrm{gramMap}))$. -/
theorem range_mvfderiv_coe_indefiniteStiefelManifold {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (X : IndefiniteStiefelManifold A J) :
    let _ := indefiniteStiefelChartedSpace hA hJ hJ2
    (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X).range =
      LinearMap.ker (fderiv ℝ (gramMap k A hA) X.val).toLinearMap := by
  let K := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  let cL := gramLevelChartedSpace hA hJ hJ2
  have hML := isManifold_gramLevel hA hJ hJ2
  let _ := indefiniteStiefelChartedSpace hA hJ hJ2
  have hM := isManifold_indefiniteStiefelManifold hA hJ hJ2
  dsimp only at hML hM ⊢
  let e := (indefiniteStiefelHomeomorph hA hJ).pullbackDiffeomorph (cM := cL) K ∞
  have hcoe : (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) =
      Subtype.val ∘ e := by
    funext Y
    rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph]
    rfl
  have hex : ((e X : {Y // gramMap k A hA Y = ⟨J, hJ⟩}) : Matrix (Fin n) (Fin k) ℝ) = X.val := by
    rw [Homeomorph.coe_pullbackDiffeomorph]
    rfl
  have he_diff : MDifferentiableAt K K e X := e.mdifferentiable (by simp) X
  have hval_diff : MDifferentiableAt K 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
      (Subtype.val : {Y // gramMap k A hA Y = ⟨J, hJ⟩} → _) (e X) :=
    (TauCeti.isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp)
      (fun _ _ ↦ (contDiff_gramMap (k := k) hA).contMDiff.contMDiffAt)
      (isRegularValue_gramMap hA hJ hJ2)
      (finrank_matrix_sub_finrank_symMatrixSubmodule n k)).contMDiff.mdifferentiable
        (by simp) (e X)
  have hm_eq : mvfderiv K
      (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X =
      (mvfderiv K (Subtype.val : {Y // gramMap k A hA Y = ⟨J, hJ⟩} → _) (e X)).comp
        (mfderiv K K e X) := by
    rw [hcoe]
    change (NormedSpace.fromTangentSpace (Subtype.val (e X))).toContinuousLinearMap.comp
        (mfderiv K 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) (Subtype.val ∘ e) X) = _
    rw [mfderiv_comp X hval_diff he_diff]
    rfl
  have hrange_e : (mvfderiv K
      (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X).range =
      (mvfderiv K (Subtype.val : {Y // gramMap k A hA Y = ⟨J, hJ⟩} → _) (e X)).range := by
    have hsurj : Function.Surjective (mfderiv K K e X) := by
      have hid : (⇑e) ∘ (⇑e.symm) = id := funext fun y ↦ e.apply_symm_apply y
      have hcomp := mfderiv_comp (e X)
        (by simpa [e.symm_apply_apply] using e.mdifferentiable (by simp) X)
        (e.symm.mdifferentiable (by simp) (e X))
      rw [e.symm_apply_apply, hid, mfderiv_id] at hcomp
      intro v
      refine ⟨mfderiv K K e.symm (e X) v, ?_⟩
      simp
    rw [hm_eq]
    change LinearMap.range ((mvfderiv K (Subtype.val : {Y // gramMap k A hA Y = ⟨J, hJ⟩} → _)
        (e X)).toLinearMap.comp (mfderiv K K e X).toLinearMap) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  rw [hrange_e, TauCeti.range_mvfderiv, TauCeti.range_mfderiv_coe_regularLevel, mfderiv_eq_fderiv]
  rw [← hex]
  ext Z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨W, hW, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      map_eq_zero_iff _ (NormedSpace.fromTangentSpace _).symm.injective] at hW
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hW
  · intro hZ
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hZ
    refine ⟨(NormedSpace.fromTangentSpace (e X).val).symm Z, ?_, by simp⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      map_eq_zero_iff _ (NormedSpace.fromTangentSpace _).symm.injective,
      NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]
    exact hZ

/-- **Tangent space of $\mathrm{St}_{A, J}(n, k)$** (set form):
the range of the differential of the inclusion equals
$\{Z \in \mathbb{R}^{n \times k} \mid Z^\top A X + X^\top A Z = 0\}$. -/
theorem range_mfderiv_coe_indefiniteStiefelManifold {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (X : IndefiniteStiefelManifold A J) :
    let _ := indefiniteStiefelChartedSpace hA hJ hJ2
    ((mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
        (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X).range :
      Set (TangentSpace 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) X.val)) =
        {Z : Matrix (Fin n) (Fin k) ℝ | Zᵀ * A * X.val + X.valᵀ * A * Z = 0} := by
  let _ := indefiniteStiefelChartedSpace hA hJ hJ2
  have hmv := range_mvfderiv_coe_indefiniteStiefelManifold hA hJ hJ2 X
  dsimp only at hmv ⊢
  rw [TauCeti.range_mvfderiv] at hmv
  ext Z
  have hmem : Z ∈ (mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
      (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X).range ↔
      (NormedSpace.fromTangentSpace X.val Z) ∈
        (mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
          (Subtype.val : IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X).range.map
          (NormedSpace.fromTangentSpace X.val).toLinearMap := by
    simp
  rw [SetLike.mem_coe, hmem, hmv, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Subtype.ext_iff, fderiv_gramMap_apply]
  exact Iff.rfl

/-- Intrinsic submanifold tangent subspace of `indefiniteStiefelSet A J` at
$X \in \mathrm{St}_{A, J}(n, k)$. -/
theorem submanifoldTangentSubspace_indefiniteStiefelSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X ∈ indefiniteStiefelSet A J) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
        (indefiniteStiefelSet A J) X :
      Set (TangentSpace 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) X)) =
        {Z : Matrix (Fin n) (Fin k) ℝ | Zᵀ * A * X + Xᵀ * A * Z = 0} := by
  have hpre : indefiniteStiefelSet A J = (gramMap k A hA) ⁻¹' {⟨J, hJ⟩} := by
    ext Y
    simp only [mem_indefiniteStiefelSet_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact (gramMap_eq_iff A hA J hJ Y).symm
  have hXpre : X ∈ (gramMap k A hA) ⁻¹' {⟨J, hJ⟩} := hpre ▸ hX
  rw [hpre, Manifold.submanifoldTangentSubspace_preimage_regularValue (by simp)
    (contDiff_gramMap (k := k) (m := ∞) hA).contMDiff
    BoundarylessManifold.isInteriorPoint
    (isRegularValue_gramMap hA hJ hJ2) hXpre, mfderiv_eq_fderiv]
  ext Z
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    map_eq_zero_iff _ (NormedSpace.fromTangentSpace (gramMap k A hA X)).symm.injective,
    Subtype.ext_iff, fderiv_gramMap_apply]
  exact Iff.rfl

end SubmanifoldStructure

end Manifold

/-! ### 4. Tangent space, pseudo-Riemannian metric, and orthogonal projection -/

section MetricAndProjection

variable {n k : Type*} [Fintype n]

/-- The tangent submodule $T_X \mathrm{St}_{A, J}(n, k) =
\{Z \in \mathbb{R}^{n \times k} \mid Z^\top A X + X^\top A Z = 0\}$. -/
def tangentSpaceSubmodule (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    Submodule ℝ (Matrix n k ℝ) where
  carrier := {Z : Matrix n k ℝ | Zᵀ * A * X + Xᵀ * A * Z = 0}
  zero_mem' := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ := by
    change Z₁ᵀ * A * X + Xᵀ * A * Z₁ = 0 at h₁
    change Z₂ᵀ * A * X + Xᵀ * A * Z₂ = 0 at h₂
    change (Z₁ + Z₂)ᵀ * A * X + Xᵀ * A * (Z₁ + Z₂) = 0
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc Z₁ᵀ * A * X + Z₂ᵀ * A * X + (Xᵀ * A * Z₁ + Xᵀ * A * Z₂)
        = (Z₁ᵀ * A * X + Xᵀ * A * Z₁) + (Z₂ᵀ * A * X + Xᵀ * A * Z₂) := by abel
      _ = 0 := by rw [h₁, h₂, add_zero]
  smul_mem' c {Z} h := by
    change Zᵀ * A * X + Xᵀ * A * Z = 0 at h
    change (c • Z)ᵀ * A * X + Xᵀ * A * (c • Z) = 0
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h, smul_zero]

/-- Membership criterion for `IndefiniteStiefel.tangentSpaceSubmodule`. -/
@[simp, grind =]
theorem mem_tangentSpaceSubmodule_iff {A : Matrix n n ℝ} {X Z : Matrix n k ℝ} :
    Z ∈ tangentSpaceSubmodule A X ↔ Zᵀ * A * X + Xᵀ * A * Z = 0 :=
  Iff.rfl

section WithFintypeK

variable [Fintype k]

/-- Explicit parameterization of $T_X \mathrm{St}_{A, J}(n, k)$: $Z$ is tangent at
$X \in \mathrm{St}_{A, J}(n, k)$ iff $Z = X B + Y$ for some $B$ with $B^\top J + J B = 0$ and
some $Y$ with $X^\top A Y = 0$. -/
theorem mem_tangentSpaceSubmodule_iff_exists_decompose [DecidableEq k]
    {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix n k ℝ} (hX : IsIndefiniteStiefel A J X) (Z : Matrix n k ℝ) :
    Z ∈ tangentSpaceSubmodule A X ↔
      ∃ (B : Matrix k k ℝ) (Y : Matrix n k ℝ),
        Bᵀ * J + J * B = 0 ∧ Xᵀ * A * Y = 0 ∧ Z = X * B + Y := by
  have hXeq : Xᵀ * A * X = J := (isIndefiniteStiefel_iff A J X).mp hX
  constructor
  · intro hZ
    rw [mem_tangentSpaceSubmodule_iff] at hZ
    let B : Matrix k k ℝ := J * Xᵀ * A * Z
    let Y : Matrix n k ℝ := Z - X * B
    refine ⟨B, Y, ?_, ?_, by simp [Y]⟩
    · have hB_tr : Bᵀ = Zᵀ * A * X * J := by
        simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hJ.eq,
          Matrix.mul_assoc]
      calc Bᵀ * J + J * B
          = Zᵀ * A * X * (J * J) + (J * J) * Xᵀ * A * Z := by
              rw [hB_tr]; simp only [B, Matrix.mul_assoc]
        _ = Zᵀ * A * X + Xᵀ * A * Z := by rw [hJ2, Matrix.mul_one, Matrix.one_mul]
        _ = 0 := hZ
    · calc Xᵀ * A * Y = Xᵀ * A * Z - (Xᵀ * A * X) * (J * Xᵀ * A * Z) := by
            simp only [Y, B, Matrix.mul_sub, Matrix.mul_assoc]
        _ = Xᵀ * A * Z - (J * J) * Xᵀ * A * Z := by
            rw [hXeq]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hJ2, Matrix.one_mul, sub_self]
  · rintro ⟨B, Y, hB, hY, rfl⟩
    rw [mem_tangentSpaceSubmodule_iff]
    have hY_tr : Yᵀ * A * X = 0 := by
      calc Yᵀ * A * X = (Xᵀ * A * Y)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
        _ = 0 := by rw [hY, Matrix.transpose_zero]
    calc (X * B + Y)ᵀ * A * X + Xᵀ * A * (X * B + Y)
        = Bᵀ * (Xᵀ * A * X) + Yᵀ * A * X + (Xᵀ * A * X) * B + Xᵀ * A * Y := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul,
              Matrix.mul_add, Matrix.mul_assoc]
            abel
      _ = Bᵀ * J + J * B := by rw [hXeq, hY_tr, hY]; simp only [add_zero]
      _ = 0 := hB

/-- The canonical pseudo-Riemannian metric $\langle Z_1, Z_2 \rangle_{A, J} =
\mathrm{tr}(Z_1^\top A Z_2 J)$. -/
def indefiniteMetric (A : Matrix n n ℝ) (J : Matrix k k ℝ) (Z₁ Z₂ : Matrix n k ℝ) : ℝ :=
  (Z₁ᵀ * A * Z₂ * J).trace

/-- Definitional formula for `IndefiniteStiefel.indefiniteMetric`. -/
theorem indefiniteMetric_def (A : Matrix n n ℝ) (J : Matrix k k ℝ) (Z₁ Z₂ : Matrix n k ℝ) :
    indefiniteMetric A J Z₁ Z₂ = (Z₁ᵀ * A * Z₂ * J).trace :=
  rfl

/-- Symmetry of `indefiniteMetric` when $A$ and $J$ are symmetric. -/
theorem indefiniteMetric_symm {A : Matrix n n ℝ} {J : Matrix k k ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (Z₁ Z₂ : Matrix n k ℝ) :
    indefiniteMetric A J Z₁ Z₂ = indefiniteMetric A J Z₂ Z₁ := by
  calc indefiniteMetric A J Z₁ Z₂
      = (Z₁ᵀ * A * Z₂ * J).trace := rfl
    _ = ((Z₁ᵀ * A * Z₂ * J)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (J * (Z₂ᵀ * A * Z₁)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hJ.eq,
          Matrix.mul_assoc]
    _ = (Z₂ᵀ * A * Z₁ * J).trace := Matrix.trace_mul_comm J (Z₂ᵀ * A * Z₁)

@[simp] theorem indefiniteMetric_add_left (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (Z₁ Z₂ W : Matrix n k ℝ) :
    indefiniteMetric A J (Z₁ + Z₂) W =
      indefiniteMetric A J Z₁ W + indefiniteMetric A J Z₂ W := by
  simp [indefiniteMetric, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

@[simp] theorem indefiniteMetric_add_right (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (Z W₁ W₂ : Matrix n k ℝ) :
    indefiniteMetric A J Z (W₁ + W₂) =
      indefiniteMetric A J Z W₁ + indefiniteMetric A J Z W₂ := by
  simp [indefiniteMetric, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

@[simp] theorem indefiniteMetric_smul_left (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (c : ℝ) (Z W : Matrix n k ℝ) :
    indefiniteMetric A J (c • Z) W = c * indefiniteMetric A J Z W := by
  simp [indefiniteMetric, Matrix.transpose_smul, Matrix.smul_mul]

@[simp] theorem indefiniteMetric_smul_right (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (c : ℝ) (Z W : Matrix n k ℝ) :
    indefiniteMetric A J Z (c • W) = c * indefiniteMetric A J Z W := by
  simp [indefiniteMetric, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem indefiniteMetric_zero_left (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (W : Matrix n k ℝ) : indefiniteMetric A J 0 W = 0 := by simp [indefiniteMetric]

@[simp] theorem indefiniteMetric_zero_right (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (Z : Matrix n k ℝ) : indefiniteMetric A J Z 0 = 0 := by simp [indefiniteMetric]

/-- Ambient nondegeneracy: when $A$ is nonsingular and $J^2 = I_k$, the pairing
`indefiniteMetric A J` on $\mathbb{R}^{n \times k}$ is nondegenerate. -/
theorem eq_zero_of_forall_indefiniteMetric_eq_zero [DecidableEq n] [DecidableEq k]
    {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {Z₁ : Matrix n k ℝ} (h : ∀ Z₂ : Matrix n k ℝ, indefiniteMetric A J Z₁ Z₂ = 0) :
    Z₁ = 0 := by
  have htr : (Z₁ᵀ * Z₁).trace = 0 := by
    have hZ := h (A⁻¹ * Z₁ * J)
    rw [indefiniteMetric_def] at hZ
    have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
    calc (Z₁ᵀ * Z₁).trace
        = (Z₁ᵀ * (A * A⁻¹) * Z₁ * (J * J)).trace := by
            rw [hAinv, hJ2, Matrix.mul_one, Matrix.mul_one]
      _ = (Z₁ᵀ * A * (A⁻¹ * Z₁ * J) * J).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := hZ
  have hsum : ∑ i : k, ∑ j : n, (Z₁ j i) ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq] using htr
  ext j i
  have hi : ∑ j' : n, (Z₁ j' i) ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)
      |>.mp hsum i (Finset.mem_univ i)
  have hj : (Z₁ j i) ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj

/-- Orthogonal projection from the ambient space $\mathbb{R}^{n \times k}$ onto
$T_X \mathrm{St}_{A, J}(n, k)$: $\pi_X(W) = W - X J\,\mathrm{sym}(X^\top A W)$. -/
noncomputable def tangentProj (A : Matrix n n ℝ) (J : Matrix k k ℝ)
    (X W : Matrix n k ℝ) : Matrix n k ℝ :=
  W - X * J * Matrix.symPart (Xᵀ * A * W)

/-- Definitional formula for `IndefiniteStiefel.tangentProj`. -/
theorem tangentProj_def (A : Matrix n n ℝ) (J : Matrix k k ℝ) (X W : Matrix n k ℝ) :
    tangentProj A J X W = W - X * J * Matrix.symPart (Xᵀ * A * W) :=
  rfl

@[simp]
theorem tangentProj_add (A : Matrix n n ℝ) (J : Matrix k k ℝ) (X W₁ W₂ : Matrix n k ℝ) :
    tangentProj A J X (W₁ + W₂) = tangentProj A J X W₁ + tangentProj A J X W₂ := by
  simp only [tangentProj, Matrix.mul_add, Matrix.symPart_add]
  abel

@[simp]
theorem tangentProj_smul (A : Matrix n n ℝ) (J : Matrix k k ℝ) (X : Matrix n k ℝ)
    (c : ℝ) (W : Matrix n k ℝ) :
    tangentProj A J X (c • W) = c • tangentProj A J X W := by
  simp only [tangentProj, Matrix.mul_smul, Matrix.symPart_smul, smul_sub]

/-- The image of `tangentProj A J X` lies in `tangentSpaceSubmodule A X`. -/
theorem tangentProj_mem_tangentSpaceSubmodule [DecidableEq k]
    {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix n k ℝ} (hX : IsIndefiniteStiefel A J X) (W : Matrix n k ℝ) :
    tangentProj A J X W ∈ tangentSpaceSubmodule A X := by
  rw [mem_tangentSpaceSubmodule_iff, tangentProj_def]
  set S := Matrix.symPart (Xᵀ * A * W)
  have hS : Sᵀ = S := (Matrix.isSymm_symPart _).eq
  have hXeq : Xᵀ * A * X = J := (isIndefiniteStiefel_iff A J X).mp hX
  have h1 : (X * J * S)ᵀ * A * X = S * (J * J) := by
    calc (X * J * S)ᵀ * A * X = S * J * (Xᵀ * A * X) := by
          simp only [Matrix.transpose_mul, hS, hJ.eq, Matrix.mul_assoc]
      _ = S * (J * J) := by rw [hXeq]; simp only [Matrix.mul_assoc]
  have h2 : Xᵀ * A * (X * J * S) = (J * J) * S := by
    calc Xᵀ * A * (X * J * S) = (Xᵀ * A * X) * J * S := by simp only [Matrix.mul_assoc]
      _ = (J * J) * S := by rw [hXeq]
  have hsym : Wᵀ * A * X + Xᵀ * A * W = 2 • S := by
    have htr : Wᵀ * A * X = (Xᵀ * A * W)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
    rw [htr]
    ext i j
    simp only [S, Matrix.add_apply, Matrix.symPart_apply, Matrix.transpose_apply,
      nsmul_eq_mul, Nat.cast_ofNat, Matrix.smul_apply]
    ring
  calc (W - X * J * S)ᵀ * A * X + Xᵀ * A * (W - X * J * S)
      = (Wᵀ * A * X + Xᵀ * A * W) - ((X * J * S)ᵀ * A * X + Xᵀ * A * (X * J * S)) := by
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
          abel
    _ = 2 • S - (S + S) := by rw [hsym, h1, h2, hJ2, Matrix.mul_one, Matrix.one_mul]
    _ = 0 := by rw [two_smul, sub_self]

/-- `tangentProj A J X` acts as the identity on `tangentSpaceSubmodule A X`. -/
theorem tangentProj_eq_self_of_mem {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hA : A.IsSymm)
    {X Z : Matrix n k ℝ} (hZ : Z ∈ tangentSpaceSubmodule A X) :
    tangentProj A J X Z = Z := by
  rw [mem_tangentSpaceSubmodule_iff] at hZ
  have hsym : Matrix.symPart (Xᵀ * A * Z) = 0 := by
    have htr : (Xᵀ * A * Z)ᵀ = Zᵀ * A * X := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.symPart_apply, Matrix.zero_apply]
    have hij := congr_fun (congr_fun hZ i) j
    have hij' : (Zᵀ * A * X) i j + (Xᵀ * A * Z) i j = 0 := by simpa using hij
    have htr_ij : (Xᵀ * A * Z) j i = (Zᵀ * A * X) i j := by
      rw [← htr]; rfl
    linarith
  simp [tangentProj_def, hsym]

/-- Idempotence of `tangentProj A J X`. -/
theorem tangentProj_tangentProj [DecidableEq k] {A : Matrix n n ℝ} {J : Matrix k k ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix n k ℝ} (hX : IsIndefiniteStiefel A J X) (W : Matrix n k ℝ) :
    tangentProj A J X (tangentProj A J X W) = tangentProj A J X W :=
  tangentProj_eq_self_of_mem hA (tangentProj_mem_tangentSpaceSubmodule hA hJ hJ2 hX W)

private lemma trace_skew_mul_symm_eq_zero {K M : Matrix k k ℝ}
    (hK : Kᵀ = -K) (hM : Mᵀ = M) : (K * M).trace = 0 := by
  have htr : (K * M).trace = -(K * M).trace := by
    calc (K * M).trace = ((K * M)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (M * Kᵀ).trace := by rw [Matrix.transpose_mul, hM]
      _ = -(M * K).trace := by rw [hK, Matrix.mul_neg, Matrix.trace_neg]
      _ = -(K * M).trace := by rw [Matrix.trace_mul_comm M K]
  linarith

/-- Orthogonality of the residual $W - \pi_X(W)$ to $T_X \mathrm{St}_{A, J}(n, k)$ under
`indefiniteMetric A J`. -/
theorem indefiniteMetric_tangent_sub_tangentProj_eq_zero
    {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hA : A.IsSymm) (hJ : J.IsSymm)
    {X Z : Matrix n k ℝ} (hZ : Z ∈ tangentSpaceSubmodule A X) (W : Matrix n k ℝ) :
    indefiniteMetric A J Z (W - tangentProj A J X W) = 0 := by
  rw [mem_tangentSpaceSubmodule_iff] at hZ
  have hsub : W - tangentProj A J X W = X * J * Matrix.symPart (Xᵀ * A * W) := by
    simp [tangentProj_def]
  rw [hsub, indefiniteMetric_def]
  have hK : (Zᵀ * A * X)ᵀ = -(Zᵀ * A * X) := by
    calc (Zᵀ * A * X)ᵀ = Xᵀ * A * Z := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
      _ = -(Zᵀ * A * X) := eq_neg_of_add_eq_zero_right hZ
  have hM : (J * Matrix.symPart (Xᵀ * A * W) * J)ᵀ =
      J * Matrix.symPart (Xᵀ * A * W) * J := by
    simp only [Matrix.transpose_mul, (Matrix.isSymm_symPart _).eq, hJ.eq, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using trace_skew_mul_symm_eq_zero hK hM

/-- Compatibility of `indefiniteMetric` with `tangentProj`:
$\langle Z, \pi_X(W) \rangle_{A, J} = \langle Z, W \rangle_{A, J}$ for $Z \in T_X$. -/
theorem indefiniteMetric_tangent_tangentProj_right
    {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hA : A.IsSymm) (hJ : J.IsSymm)
    {X Z : Matrix n k ℝ} (hZ : Z ∈ tangentSpaceSubmodule A X) (W : Matrix n k ℝ) :
    indefiniteMetric A J Z (tangentProj A J X W) = indefiniteMetric A J Z W := by
  have h := indefiniteMetric_tangent_sub_tangentProj_eq_zero hA hJ hZ W
  have hsub : W - tangentProj A J X W = W + (-1 : ℝ) • tangentProj A J X W := by
    simp [sub_eq_add_neg]
  rw [hsub, indefiniteMetric_add_right, indefiniteMetric_smul_right] at h
  linarith

/-- Self-adjointness of `tangentProj A J X` with respect to `indefiniteMetric A J`. -/
theorem indefiniteMetric_tangentProj_selfAdjoint [DecidableEq k]
    {A : Matrix n n ℝ} {J : Matrix k k ℝ} (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix n k ℝ} (hX : IsIndefiniteStiefel A J X) (W₁ W₂ : Matrix n k ℝ) :
    indefiniteMetric A J (tangentProj A J X W₁) W₂ =
      indefiniteMetric A J W₁ (tangentProj A J X W₂) := by
  have h1 := indefiniteMetric_tangent_tangentProj_right hA hJ
    (tangentProj_mem_tangentSpaceSubmodule hA hJ hJ2 hX W₁) W₂
  have h2 := indefiniteMetric_tangent_tangentProj_right hA hJ
    (tangentProj_mem_tangentSpaceSubmodule hA hJ hJ2 hX W₂) W₁
  rw [← h1, indefiniteMetric_symm hA hJ (tangentProj A J X W₁) (tangentProj A J X W₂), h2,
    indefiniteMetric_symm hA hJ (tangentProj A J X W₂) W₁]

/-- **Tangent-space nondegeneracy.** On any $X \in \mathrm{St}_{A, J}(n, k)$, the restriction of
`indefiniteMetric A J` to `tangentSpaceSubmodule A X` is nondegenerate whenever $A$ is symmetric
nonsingular and $J$ is symmetric involutory. -/
theorem eq_zero_of_mem_tangentSpaceSubmodule_of_forall_indefiniteMetric_eq_zero
    [DecidableEq n] [DecidableEq k] {A : Matrix n n ℝ} {J : Matrix k k ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z₁ : Matrix n k ℝ} (hX : IsIndefiniteStiefel A J X)
    (hZ₁ : Z₁ ∈ tangentSpaceSubmodule A X)
    (h : ∀ Z₂ ∈ tangentSpaceSubmodule A X, indefiniteMetric A J Z₁ Z₂ = 0) :
    Z₁ = 0 := by
  refine eq_zero_of_forall_indefiniteMetric_eq_zero hAdet hJ2 fun W ↦ ?_
  rw [← indefiniteMetric_tangent_tangentProj_right hA hJ hZ₁ W]
  exact h _ (tangentProj_mem_tangentSpaceSubmodule hA hJ hJ2 hX W)

end WithFintypeK

end MetricAndProjection

/-! ### 5. Indefinite orthogonal group actions and equivariance -/

section GroupActions

variable {n k : Type*} [Fintype n]

/-- Predicate asserting that $Q$ preserves the indefinite inner product $A$, i.e.
$Q^\top A Q = A$. -/
def IsIndefiniteOrthogonal (A Q : Matrix n n ℝ) : Prop := Qᵀ * A * Q = A

/-- Definitional expansion of `IndefiniteStiefel.IsIndefiniteOrthogonal`. -/
theorem isIndefiniteOrthogonal_def (A Q : Matrix n n ℝ) :
    IsIndefiniteOrthogonal A Q ↔ Qᵀ * A * Q = A := Iff.rfl

/-- Characterization of `IndefiniteStiefel.IsIndefiniteOrthogonal`. -/
@[simp, grind =] theorem isIndefiniteOrthogonal_iff (A Q : Matrix n n ℝ) :
    IsIndefiniteOrthogonal A Q ↔ Qᵀ * A * Q = A := Iff.rfl

theorem isIndefiniteOrthogonal_one [DecidableEq n] (A : Matrix n n ℝ) :
    IsIndefiniteOrthogonal A (1 : Matrix n n ℝ) := by simp [IsIndefiniteOrthogonal]

theorem IsIndefiniteOrthogonal.mul {A Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsIndefiniteOrthogonal A Q₁) (h₂ : IsIndefiniteOrthogonal A Q₂) :
    IsIndefiniteOrthogonal A (Q₁ * Q₂) := by
  rw [isIndefiniteOrthogonal_iff] at h₁ h₂ ⊢
  calc (Q₁ * Q₂)ᵀ * A * (Q₁ * Q₂)
      = Q₂ᵀ * (Q₁ᵀ * A * Q₁) * Q₂ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q₂ᵀ * A * Q₂ := by rw [h₁]
    _ = A := h₂

theorem IsIndefiniteOrthogonal.isUnit_det [DecidableEq n] {A Q : Matrix n n ℝ}
    (hAdet : IsUnit A.det) (hQ : IsIndefiniteOrthogonal A Q) : IsUnit Q.det := by
  have hdet : (Q.det * Q.det) * A.det = A.det := by
    have := congrArg Matrix.det ((isIndefiniteOrthogonal_iff A Q).1 hQ)
    simp only [Matrix.det_mul, Matrix.det_transpose] at this
    linarith
  have hq2 : Q.det * Q.det = 1 := by
    have := congrArg (· * (A.det)⁻¹) hdet
    simpa [mul_assoc, hAdet.mul_inv_cancel] using this
  exact ⟨⟨Q.det, Q.det, hq2, hq2⟩, rfl⟩

theorem IsIndefiniteOrthogonal.mul_inv_eq [DecidableEq n] {A Q : Matrix n n ℝ}
    (hAdet : IsUnit A.det) (hQ : IsIndefiniteOrthogonal A Q) :
    (A⁻¹ * Qᵀ * A) * Q = 1 := by
  calc (A⁻¹ * Qᵀ * A) * Q = A⁻¹ * (Qᵀ * A * Q) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * A := by rw [(isIndefiniteOrthogonal_iff A Q).1 hQ]
    _ = 1 := Matrix.nonsing_inv_mul A hAdet

theorem IsIndefiniteOrthogonal.inv [DecidableEq n] {A Q : Matrix n n ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hQ : IsIndefiniteOrthogonal A Q) :
    IsIndefiniteOrthogonal A Q⁻¹ := by
  have hQinv : Q⁻¹ = A⁻¹ * Qᵀ * A := Matrix.inv_eq_left_inv (hQ.mul_inv_eq hAdet)
  have hQinv_right : Q * (A⁻¹ * Qᵀ * A) = 1 := by
    rw [← hQinv]
    exact Matrix.mul_nonsing_inv Q (hQ.isUnit_det hAdet)
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA.eq]
  rw [isIndefiniteOrthogonal_iff, hQinv]
  calc (A⁻¹ * Qᵀ * A)ᵀ * A * (A⁻¹ * Qᵀ * A)
      = (A * Q * A⁻¹) * A * (A⁻¹ * Qᵀ * A) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hAinv_symm,
            Matrix.mul_assoc]
    _ = A * Q * (A⁻¹ * A) * (A⁻¹ * Qᵀ * A) := by simp only [Matrix.mul_assoc]
    _ = A * (Q * (A⁻¹ * Qᵀ * A)) := by
          rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = A := by rw [hQinv_right, Matrix.mul_one]

/-- The indefinite orthogonal subgroup $O(A) \le \mathrm{GL}_n(\mathbb{R})$ when $A$ is
symmetric and nonsingular. -/
def indefiniteOrthogonalGroup [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsSymm) (hAdet : IsUnit A.det) : Subgroup (GL n ℝ) where
  carrier := {Q : GL n ℝ | IsIndefiniteOrthogonal A (Q : Matrix n n ℝ)}
  one_mem' := isIndefiniteOrthogonal_one A
  mul_mem' h₁ h₂ := by
    change IsIndefiniteOrthogonal A ((_ * _ : GL n ℝ) : Matrix n n ℝ)
    simpa using h₁.mul h₂
  inv_mem' h := by
    change IsIndefiniteOrthogonal A ((_⁻¹ : GL n ℝ) : Matrix n n ℝ)
    simpa [Matrix.coe_units_inv] using h.inv hA hAdet

/-- Left multiplication by $Q \in O(A)$ preserves `IsIndefiniteStiefel A J`. -/
theorem isIndefiniteStiefel_mul_left {A Q : Matrix n n ℝ} {J : Matrix k k ℝ}
    {X : Matrix n k ℝ} (hQ : IsIndefiniteOrthogonal A Q) (hX : IsIndefiniteStiefel A J X) :
    IsIndefiniteStiefel A J (Q * X) := by
  rw [isIndefiniteStiefel_iff] at hX ⊢
  calc (Q * X)ᵀ * A * (Q * X) = Xᵀ * (Qᵀ * A * Q) * X := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Xᵀ * A * X := by rw [(isIndefiniteOrthogonal_iff A Q).1 hQ]
    _ = J := hX

/-- Left multiplication by $Q \in O(A)$ maps $T_X \mathrm{St}_{A, J}(n, k)$ into
$T_{QX} \mathrm{St}_{A, J}(n, k)$. -/
theorem mul_left_mem_tangentSpaceSubmodule {A Q : Matrix n n ℝ} {X Z : Matrix n k ℝ}
    (hQ : IsIndefiniteOrthogonal A Q) (hZ : Z ∈ tangentSpaceSubmodule A X) :
    Q * Z ∈ tangentSpaceSubmodule A (Q * X) := by
  rw [mem_tangentSpaceSubmodule_iff] at hZ ⊢
  calc (Q * Z)ᵀ * A * (Q * X) + (Q * X)ᵀ * A * (Q * Z)
      = Zᵀ * (Qᵀ * A * Q) * X + Xᵀ * (Qᵀ * A * Q) * Z := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Zᵀ * A * X + Xᵀ * A * Z := by rw [(isIndefiniteOrthogonal_iff A Q).1 hQ]
    _ = 0 := hZ

/-- Left multiplication by $Q \in O(A)$ preserves `indefiniteMetric A J`. -/
theorem indefiniteMetric_mul_left [Fintype k] {A Q : Matrix n n ℝ} (J : Matrix k k ℝ)
    (Z₁ Z₂ : Matrix n k ℝ) (hQ : IsIndefiniteOrthogonal A Q) :
    indefiniteMetric A J (Q * Z₁) (Q * Z₂) = indefiniteMetric A J Z₁ Z₂ := by
  rw [indefiniteMetric_def, indefiniteMetric_def]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  calc Z₁ᵀ * (Qᵀ * (A * (Q * (Z₂ * J))))
      = Z₁ᵀ * ((Qᵀ * A * Q) * (Z₂ * J)) := by simp only [Matrix.mul_assoc]
    _ = Z₁ᵀ * (A * (Z₂ * J)) := by rw [(isIndefiniteOrthogonal_iff A Q).1 hQ]

/-- Left multiplication by $Q \in O(A)$ commutes with `tangentProj A J`. -/
theorem tangentProj_mul_left [Fintype k] {A Q : Matrix n n ℝ} (J : Matrix k k ℝ)
    (X W : Matrix n k ℝ) (hQ : IsIndefiniteOrthogonal A Q) :
    tangentProj A J (Q * X) (Q * W) = Q * tangentProj A J X W := by
  have hgram : (Q * X)ᵀ * A * (Q * W) = Xᵀ * A * W := by
    calc (Q * X)ᵀ * A * (Q * W) = Xᵀ * (Qᵀ * A * Q) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Xᵀ * A * W := by rw [(isIndefiniteOrthogonal_iff A Q).1 hQ]
  simp only [tangentProj_def, hgram, Matrix.mul_sub, Matrix.mul_assoc]

/-- Right multiplication by $R \in O(J)$ preserves `IsIndefiniteStiefel A J`. -/
theorem isIndefiniteStiefel_mul_right [Fintype k] {A : Matrix n n ℝ} {J R : Matrix k k ℝ}
    {X : Matrix n k ℝ} (hR : IsIndefiniteOrthogonal J R) (hX : IsIndefiniteStiefel A J X) :
    IsIndefiniteStiefel A J (X * R) := by
  rw [isIndefiniteStiefel_iff] at hX ⊢
  calc (X * R)ᵀ * A * (X * R) = Rᵀ * (Xᵀ * A * X) * R := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Rᵀ * J * R := by rw [hX]
    _ = J := (isIndefiniteOrthogonal_iff J R).1 hR

/-- Right multiplication by $R \in O(J)$ maps $T_X \mathrm{St}_{A, J}(n, k)$ into
$T_{XR} \mathrm{St}_{A, J}(n, k)$. -/
theorem mul_right_mem_tangentSpaceSubmodule [Fintype k] {A : Matrix n n ℝ} {R : Matrix k k ℝ}
    {X Z : Matrix n k ℝ} (hZ : Z ∈ tangentSpaceSubmodule A X) :
    Z * R ∈ tangentSpaceSubmodule A (X * R) := by
  rw [mem_tangentSpaceSubmodule_iff] at hZ ⊢
  calc (Z * R)ᵀ * A * (X * R) + (X * R)ᵀ * A * (Z * R)
      = Rᵀ * (Zᵀ * A * X + Xᵀ * A * Z) * R := by
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]

private lemma mul_conj_eq_of_sq_eq_one [Fintype k] [DecidableEq k]
    {J R : Matrix k k ℝ} (hJ2 : J * J = 1) (hR : IsIndefiniteOrthogonal J R) :
    R * J * Rᵀ = J := by
  have hJdet : IsUnit J.det := by
    have h := congrArg Matrix.det hJ2
    simp only [Matrix.det_mul, Matrix.det_one] at h
    exact ⟨⟨J.det, J.det, h, h⟩, rfl⟩
  have hR_inv : R⁻¹ = J * Rᵀ * J := Matrix.inv_eq_left_inv (by
    calc (J * Rᵀ * J) * R = J * (Rᵀ * J * R) := by simp only [Matrix.mul_assoc]
      _ = J * J := by rw [(isIndefiniteOrthogonal_iff J R).1 hR]
      _ = 1 := hJ2)
  have hright : R * (J * Rᵀ * J) = 1 := by
    rw [← hR_inv]; exact Matrix.mul_nonsing_inv R (hR.isUnit_det hJdet)
  calc R * J * Rᵀ = R * J * Rᵀ * (J * J) := by rw [hJ2, Matrix.mul_one]
    _ = (R * (J * Rᵀ * J)) * J := by simp only [Matrix.mul_assoc]
    _ = J := by rw [hright, Matrix.one_mul]

/-- Right multiplication by $R \in O(J)$ preserves `indefiniteMetric A J` when $J^2 = I_k$. -/
theorem indefiniteMetric_mul_right [Fintype k] [DecidableEq k] (A : Matrix n n ℝ)
    {J R : Matrix k k ℝ} (hJ2 : J * J = 1) (hR : IsIndefiniteOrthogonal J R)
    (Z₁ Z₂ : Matrix n k ℝ) :
    indefiniteMetric A J (Z₁ * R) (Z₂ * R) = indefiniteMetric A J Z₁ Z₂ := by
  have hRJR := mul_conj_eq_of_sq_eq_one hJ2 hR
  calc indefiniteMetric A J (Z₁ * R) (Z₂ * R)
      = (Rᵀ * (Z₁ᵀ * A * Z₂ * R * J)).trace := by
          simp only [indefiniteMetric_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Z₁ᵀ * A * Z₂ * (R * J * Rᵀ)).trace := by
          rw [Matrix.trace_mul_comm Rᵀ (Z₁ᵀ * A * Z₂ * R * J)]; simp only [Matrix.mul_assoc]
    _ = indefiniteMetric A J Z₁ Z₂ := by rw [hRJR]; rfl

/-- Right multiplication by $R \in O(J)$ commutes with `tangentProj A J` when $J^2 = I_k$. -/
theorem tangentProj_mul_right [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} {J R : Matrix k k ℝ}
    (hJ2 : J * J = 1) (hR : IsIndefiniteOrthogonal J R) (X W : Matrix n k ℝ) :
    tangentProj A J (X * R) (W * R) = tangentProj A J X W * R := by
  have hRJ := mul_conj_eq_of_sq_eq_one hJ2 hR
  have hsym : Matrix.symPart ((X * R)ᵀ * A * (W * R)) =
      Rᵀ * Matrix.symPart (Xᵀ * A * W) * R := by
    simp only [Matrix.symPart_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  calc tangentProj A J (X * R) (W * R)
      = W * R - X * R * J * (Rᵀ * Matrix.symPart (Xᵀ * A * W) * R) := by
          rw [tangentProj_def, hsym]
    _ = W * R - X * (R * J * Rᵀ) * Matrix.symPart (Xᵀ * A * W) * R := by
          simp only [Matrix.mul_assoc]
    _ = tangentProj A J X W * R := by rw [hRJ, tangentProj_def, Matrix.sub_mul]

end GroupActions

/-! ### 6. Concrete non-degenerate witnesses -/

section Examples

/-- Minkowski signature $\mathrm{diag}(1, -1)$ on $\mathbb{R}^2$. -/
def minkowskiTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]

lemma minkowskiTwo_isSymm : minkowskiTwo.IsSymm := by
  simp [minkowskiTwo, Matrix.isSymm_diagonal]

lemma minkowskiTwo_isUnit_det : IsUnit minkowskiTwo.det := by simp [minkowskiTwo]

/-- Hyperbola witness $X = \begin{pmatrix} 5/3 \\ 4/3 \end{pmatrix} \in
\mathrm{St}_{\mathrm{diag}(1, -1), (1)}(2, 1)$. -/
theorem exists_mem_indefiniteStiefelSet_minkowskiTwo_one :
    ∃ X : Matrix (Fin 2) (Fin 1) ℝ,
      X ∈ indefiniteStiefelSet minkowskiTwo (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨!![5 / 3; 4 / 3], ?_⟩
  rw [mem_indefiniteStiefelSet_iff, isIndefiniteStiefel_iff]
  ext i j; fin_cases i; fin_cases j
  simp [minkowskiTwo, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Lorentz boost $Q = \begin{pmatrix} 5/3 & 4/3 \\ 4/3 & 5/3 \end{pmatrix}$ belongs to
$O(\mathrm{diag}(1, -1))$. -/
theorem lorentzBoost_isIndefiniteOrthogonal :
    IsIndefiniteOrthogonal minkowskiTwo !![5 / 3, 4 / 3; 4 / 3, 5 / 3] := by
  rw [isIndefiniteOrthogonal_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Non-empty $(3, 2)$ signature witness: $A = \mathrm{diag}(1, -1, 1)$, $J = \mathrm{diag}(1, -1)$,
showing both positive-norm and negative-norm tangent vectors on $\mathrm{St}_{A, J}(3, 2)$. -/
theorem exists_pos_and_neg_metric_tangent_fin3_fin2 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    ∃ (X : Matrix (Fin 3) (Fin 2) ℝ) (Z₁ Z₂ : Matrix (Fin 3) (Fin 2) ℝ),
      X ∈ indefiniteStiefelSet A J ∧ Z₁ ∈ tangentSpaceSubmodule A X ∧
      Z₂ ∈ tangentSpaceSubmodule A X ∧ 0 < indefiniteMetric A J Z₁ Z₁ ∧
      indefiniteMetric A J Z₂ Z₂ < 0 := by
  intro A J
  refine ⟨!![1, 0; 0, 1; 0, 0], !![0, 0; 0, 0; 1, 0], !![0, 1; 1, 0; 1, 1], ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_indefiniteStiefelSet_iff, isIndefiniteStiefel_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, J, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [mem_tangentSpaceSubmodule_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [mem_tangentSpaceSubmodule_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [A, J, indefiniteMetric, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]
  · simp [A, J, indefiniteMetric, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]

/-- Emptiness witness via inertia bound:
$\mathrm{St}_{\mathrm{diag}(1, -1), I_2}(2, 2) = \emptyset$. -/
theorem indefiniteStiefelSet_minkowskiTwo_two_eq_empty :
    indefiniteStiefelSet minkowskiTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  have hne : (indefiniteStiefelSet minkowskiTwo (1 : Matrix (Fin 2) (Fin 2) ℝ)).Nonempty :=
    ⟨X, hX⟩
  rw [nonempty_indefiniteStiefelSet_one_iff minkowskiTwo_isSymm minkowskiTwo_isUnit_det] at hne
  have hpos : (Matrix.isHermitian_iff_isSymm.mpr minkowskiTwo_isSymm).posInertia = 1 := by
    have hneg_eq : (Matrix.isHermitian_iff_isSymm.mpr minkowskiTwo_isSymm).negInertia =
        (Matrix.isHermitian_iff_isSymm.mpr minkowskiTwo_isSymm).posInertia := by
      rw [← sigNeg_toQuadraticForm'_eq_negInertia minkowskiTwo_isSymm,
        ← sigPos_toQuadraticForm'_eq_posInertia minkowskiTwo_isSymm]
      let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun y ↦ ![y 1, y 0]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun c u ↦ by ext i; fin_cases i <;> rfl
          invFun := fun y ↦ ![y 1, y 0]
          left_inv := fun y ↦ by ext i; fin_cases i <;> simp
          right_inv := fun y ↦ by ext i; fin_cases i <;> simp }
      refine QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg _ e fun y ↦ ?_
      simp [e, minkowskiTwo, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]
    have hsum : (Matrix.isHermitian_iff_isSymm.mpr minkowskiTwo_isSymm).posInertia +
        (Matrix.isHermitian_iff_isSymm.mpr minkowskiTwo_isSymm).negInertia = 2 := by
      let hAh := Matrix.isHermitian_iff_isSymm.mpr minkowskiTwo_isSymm
      have hdet0 : minkowskiTwo.det ≠ 0 := minkowskiTwo_isUnit_det.ne_zero
      rw [hAh.det_eq_prod_eigenvalues] at hdet0
      have hne0 : ∀ i : Fin 2, hAh.eigenvalues i ≠ 0 := by
        simpa [Finset.prod_ne_zero_iff] using hdet0
      rw [hAh.posInertia_def, hAh.negInertia_def]
      have hcompl : Finset.univ.filter (fun i ↦ hAh.eigenvalues i < 0) =
          (Finset.univ.filter (fun i ↦ 0 < hAh.eigenvalues i))ᶜ := by
        ext i
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (hne0 i)⟩
      rw [hcompl, Finset.card_add_card_compl]
      simp
    omega
  simp at hne
  omega

end Examples

end IndefiniteStiefel
