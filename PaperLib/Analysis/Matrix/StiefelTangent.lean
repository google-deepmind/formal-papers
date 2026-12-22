module

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tangent and Normal Subspaces and Polar Retraction on the Real Stiefel Manifold

This module develops the Euclidean (Frobenius) tangent and normal subspaces of the real Stiefel
matrix set `Matrix.stiefelMatrixSet n p`, the closed-form orthogonal projection
`Matrix.stiefelTangentProj`, and first- and second-order Frobenius error bounds for the polar
retraction `Matrix.stiefelPolarFactor` along tangent directions inside `namespace Matrix`.

## Main declarations

* `Matrix.stiefelTangentSubspace`, `Matrix.stiefelNormalSubspace`,
  `Matrix.inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace`,
  `Matrix.stiefelNormalSubspace_le_orthogonal`,
  `Matrix.orthogonal_stiefelTangentSubspace_eq_stiefelNormalSubspace`: tangent and normal
  subspaces at `Z : Matrix n p ℝ` and their exact Frobenius orthogonal complementarity on
  `Matrix.stiefelMatrixSet n p`.
* `Matrix.stiefelTangentProj`, `Matrix.stiefelTangentProj_eq_sub_symm`,
  `Matrix.stiefelTangentProj_mem_stiefelTangentSubspace`,
  `Matrix.sub_stiefelTangentProj_mem_stiefelNormalSubspace`,
  `Matrix.starProjection_stiefelTangentSubspace_apply`,
  `Matrix.stiefelTangentProj_eq_self_of_mem`, `Matrix.stiefelTangentProj_idempotent`,
  `Matrix.stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace`,
  `Matrix.stiefelTangentProj_eq_zero_iff_exists_isSymm`,
  `Matrix.norm_stiefelTangentProj_sq`, `Matrix.stiefelTangentProj_mul_of_isSymm`: closed-form
  orthogonal projection onto the Stiefel tangent subspace, Pythagorean norm decomposition, and
  symmetric-matrix simplification.
* `Matrix.stiefelPolarFactor`, `Matrix.stiefelPolarFactor_self`,
  `Matrix.transpose_add_mul_add_of_mem_stiefelTangentSubspace`,
  `Matrix.rank_add_eq_card_of_mem_stiefelTangentSubspace`,
  `Matrix.one_le_singularValue_add_of_mem_stiefelTangentSubspace`,
  `Matrix.metricProjSet_stiefelMatrixSet_add_eq_singleton`,
  `Matrix.stiefelPolarFactor_add_mem_stiefelMatrixSet`,
  `Matrix.norm_stiefelPolarFactor_add_sub_le`,
  `Matrix.norm_sub_le_of_mem_metricProjSet_stiefelMatrixSet_add`,
  `Matrix.norm_stiefelPolarFactor_add_sub_add_le`,
  `Matrix.norm_sub_add_le_of_mem_metricProjSet_stiefelMatrixSet_add`: polar retraction on the
  Stiefel manifold, singular value lower bound `σ_k(Z + D) ≥ 1`, and first- and second-order
  retraction error bounds `‖P(Z + D) - Z‖ ≤ ‖D‖` and `‖P(Z + D) - (Z + D)‖ ≤ (1 / 2) * ‖D‖ ^ 2`.
* `Matrix.stiefelTangent_witness_fin2_fin1`: concrete positive and negative witnesses on
  `Matrix (Fin 2) (Fin 1) ℝ`.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

/-! ### 1. Stiefel tangent and normal subspaces -/

section TangentAndNormal

/-- The Euclidean tangent subspace to the real Stiefel manifold at `Z : Matrix n p ℝ`:
`{D : Matrix n p ℝ | Dᵀ * Z + Zᵀ * D = 0}`. -/
def stiefelTangentSubspace {n p : Type*} [Fintype n] [Fintype p] (Z : Matrix n p ℝ) :
    @Submodule ℝ (Matrix n p ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk ℝ (Matrix n p ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := {D : Matrix n p ℝ | Dᵀ * Z + Zᵀ * D = 0}
      add_mem' := fun {A B} hA hB ↦ by
        change (A + B)ᵀ * Z + Zᵀ * (A + B) = 0
        rw [transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc Aᵀ * Z + Bᵀ * Z + (Zᵀ * A + Zᵀ * B)
            = (Aᵀ * Z + Zᵀ * A) + (Bᵀ * Z + Zᵀ * B) := by abel
          _ = 0 := by rw [hA, hB, add_zero]
      zero_mem' := by change (0 : Matrix n p ℝ)ᵀ * Z + Zᵀ * 0 = 0; simp }
    (fun c {A} hA ↦ by
      have hsmul : frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A = c • A := by
        refine ext_inner_right ℝ fun B ↦ ?_
        rw [frobenius_inner_smul_left]
        exact @real_inner_smul_left (Matrix n p ℝ) frobeniusSeminormedAddCommGroup
          frobeniusInnerProductSpace A B c
      change (frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A)ᵀ * Z +
        Zᵀ * frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A = 0
      rw [hsmul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero])

/-- Definitional expansion of `Matrix.stiefelTangentSubspace`. -/
theorem stiefelTangentSubspace_def {n p : Type*} [Fintype n] [Fintype p] (Z : Matrix n p ℝ) :
    (stiefelTangentSubspace Z : Set (Matrix n p ℝ)) =
      {D : Matrix n p ℝ | Dᵀ * Z + Zᵀ * D = 0} := rfl

/-- Membership criterion for `Matrix.stiefelTangentSubspace`. -/
@[simp, grind =]
theorem mem_stiefelTangentSubspace_iff {n p : Type*} [Fintype n] [Fintype p] {Z D : Matrix n p ℝ} :
    D ∈ stiefelTangentSubspace Z ↔ Dᵀ * Z + Zᵀ * D = 0 := Iff.rfl

/-- The Euclidean normal subspace to the real Stiefel manifold at `Z : Matrix n p ℝ`:
`{Z * S | S : Matrix p p ℝ, S.IsSymm}`. -/
def stiefelNormalSubspace {n p : Type*} [Fintype n] [Fintype p] (Z : Matrix n p ℝ) :
    @Submodule ℝ (Matrix n p ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk ℝ (Matrix n p ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := {N : Matrix n p ℝ | ∃ S : Matrix p p ℝ, S.IsSymm ∧ N = Z * S}
      add_mem' := by
        rintro _ _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
        exact ⟨S₁ + S₂, hS₁.add hS₂, (Matrix.mul_add Z S₁ S₂).symm⟩
      zero_mem' := ⟨0, isSymm_zero, (Matrix.mul_zero Z).symm⟩ }
    (by
      rintro c _ ⟨S, hS, rfl⟩
      have hsmul : frobeniusInnerProductSpace.toNormedSpace.toModule.smul c (Z * S) =
          c • (Z * S) := by
        refine ext_inner_right ℝ fun B ↦ ?_
        rw [frobenius_inner_smul_left]
        exact @real_inner_smul_left (Matrix n p ℝ) frobeniusSeminormedAddCommGroup
          frobeniusInnerProductSpace (Z * S) B c
      refine ⟨c • S, by rw [IsSymm, transpose_smul, hS.eq], ?_⟩
      change frobeniusInnerProductSpace.toNormedSpace.toModule.smul c (Z * S) = Z * (c • S)
      rw [hsmul, Matrix.mul_smul])

/-- Definitional expansion of `Matrix.stiefelNormalSubspace`. -/
theorem stiefelNormalSubspace_def {n p : Type*} [Fintype n] [Fintype p] (Z : Matrix n p ℝ) :
    (stiefelNormalSubspace Z : Set (Matrix n p ℝ)) =
      {N : Matrix n p ℝ | ∃ S : Matrix p p ℝ, S.IsSymm ∧ N = Z * S} := rfl

/-- Membership criterion for `Matrix.stiefelNormalSubspace`. -/
@[simp, grind =]
theorem mem_stiefelNormalSubspace_iff {n p : Type*} [Fintype n] [Fintype p] {Z N : Matrix n p ℝ} :
    N ∈ stiefelNormalSubspace Z ↔ ∃ S : Matrix p p ℝ, S.IsSymm ∧ N = Z * S := Iff.rfl

/-- Right multiplication of `Z` by any symmetric matrix belongs to
`Matrix.stiefelNormalSubspace`. -/
theorem mul_mem_stiefelNormalSubspace_of_isSymm {n p : Type*} [Fintype n] [Fintype p]
    (Z : Matrix n p ℝ) {S : Matrix p p ℝ} (hS : S.IsSymm) : Z * S ∈ stiefelNormalSubspace Z :=
  ⟨S, hS, rfl⟩

private lemma real_frobenius_inner_eq_trace {n p : Type*} [Fintype n] [Fintype p]
    (A B : Matrix n p ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

/-- Every tangent matrix at `Z` is Frobenius-orthogonal to every normal matrix at `Z`. -/
theorem inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
    {n p : Type*} [Fintype n] [Fintype p] {Z D N : Matrix n p ℝ}
    (hD : D ∈ stiefelTangentSubspace Z) (hN : N ∈ stiefelNormalSubspace Z) : ⟪D, N⟫ = 0 := by
  rcases hN with ⟨S, hS, rfl⟩
  rw [real_frobenius_inner_eq_trace, ← Matrix.mul_assoc]
  have hswap : ((Dᵀ * Z) * S).trace = ((Zᵀ * D) * S).trace := by
    calc ((Dᵀ * Z) * S).trace
        = (((Dᵀ * Z) * S)ᵀ).trace := (trace_transpose _).symm
      _ = (S * (Zᵀ * D)).trace := by rw [transpose_mul, transpose_mul, transpose_transpose, hS.eq]
      _ = ((Zᵀ * D) * S).trace := trace_mul_comm S (Zᵀ * D)
  have hsum : ((Dᵀ * Z) * S).trace + ((Zᵀ * D) * S).trace = 0 := by
    rw [← trace_add, ← Matrix.add_mul, mem_stiefelTangentSubspace_iff.mp hD, Matrix.zero_mul,
      trace_zero]
  linarith

/-! ### 2. Closed-form orthogonal projection onto the Stiefel tangent subspace -/

/-- Closed-form orthogonal projection of `Y : Matrix n p ℝ` onto the Stiefel tangent subspace at
`Z : Matrix n p ℝ`: `(1 - Z * Zᵀ) * Y + (1 / 2) • (Z * (Zᵀ * Y - Yᵀ * Z))`. -/
noncomputable def stiefelTangentProj {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z Y : Matrix n p ℝ) : Matrix n p ℝ :=
  (1 - Z * Zᵀ) * Y + (1 / 2 : ℝ) • (Z * (Zᵀ * Y - Yᵀ * Z))

/-- Definitional expansion of `Matrix.stiefelTangentProj`. -/
theorem stiefelTangentProj_def {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z Y : Matrix n p ℝ) :
    stiefelTangentProj Z Y = (1 - Z * Zᵀ) * Y + (1 / 2 : ℝ) • (Z * (Zᵀ * Y - Yᵀ * Z)) := rfl

/-- Equivalent symmetric-part subtraction formula for `Matrix.stiefelTangentProj`:
`stiefelTangentProj Z Y = Y - Z * ((1 / 2) • (Zᵀ * Y + Yᵀ * Z))`. -/
theorem stiefelTangentProj_eq_sub_symm {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z Y : Matrix n p ℝ) :
    stiefelTangentProj Z Y = Y - Z * ((1 / 2 : ℝ) • (Zᵀ * Y + Yᵀ * Z)) := by
  rw [stiefelTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_sub,
    smul_sub, Matrix.mul_smul, Matrix.mul_add, smul_add]
  ext i j
  change Y i j - (Z * (Zᵀ * Y)) i j +
      ((1 / 2 : ℝ) * (Z * (Zᵀ * Y)) i j - (1 / 2 : ℝ) * (Z * (Yᵀ * Z)) i j) =
    Y i j - ((1 / 2 : ℝ) * (Z * (Zᵀ * Y)) i j + (1 / 2 : ℝ) * (Z * (Yᵀ * Z)) i j)
  ring

/-- `Matrix.stiefelTangentProj` sends `0` to `0`. -/
@[simp]
theorem stiefelTangentProj_zero_right {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z : Matrix n p ℝ) : stiefelTangentProj Z 0 = 0 := by
  simp [stiefelTangentProj_eq_sub_symm]

/-- At `Z = 0`, `Matrix.stiefelTangentProj` is the identity map. -/
@[simp]
theorem stiefelTangentProj_zero_left {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Y : Matrix n p ℝ) : stiefelTangentProj 0 Y = Y := by
  simp [stiefelTangentProj_eq_sub_symm]

/-- `Matrix.stiefelTangentProj` commutes with negation in its second argument. -/
@[simp]
theorem stiefelTangentProj_neg_right {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z Y : Matrix n p ℝ) : stiefelTangentProj Z (-Y) = -stiefelTangentProj Z Y := by
  rw [stiefelTangentProj_eq_sub_symm, stiefelTangentProj_eq_sub_symm, Matrix.mul_neg, transpose_neg,
    Matrix.neg_mul, ← neg_add, smul_neg, Matrix.mul_neg, sub_neg_eq_add, neg_sub]
  abel

/-- `Matrix.stiefelTangentProj` is additive in its second argument. -/
@[simp]
theorem stiefelTangentProj_add_right {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z Y₁ Y₂ : Matrix n p ℝ) :
    stiefelTangentProj Z (Y₁ + Y₂) = stiefelTangentProj Z Y₁ + stiefelTangentProj Z Y₂ := by
  rw [stiefelTangentProj_eq_sub_symm, stiefelTangentProj_eq_sub_symm,
    stiefelTangentProj_eq_sub_symm]
  have hmid : Zᵀ * (Y₁ + Y₂) + (Y₁ + Y₂)ᵀ * Z = (Zᵀ * Y₁ + Y₁ᵀ * Z) + (Zᵀ * Y₂ + Y₂ᵀ * Z) := by
    rw [Matrix.mul_add, transpose_add, Matrix.add_mul]; abel
  rw [hmid, smul_add, Matrix.mul_add]
  abel

/-- `Matrix.stiefelTangentProj` is homogeneous in its second argument. -/
@[simp]
theorem stiefelTangentProj_smul_right {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z : Matrix n p ℝ) (c : ℝ) (Y : Matrix n p ℝ) :
    stiefelTangentProj Z (c • Y) = c • stiefelTangentProj Z Y := by
  rw [stiefelTangentProj_eq_sub_symm, stiefelTangentProj_eq_sub_symm, Matrix.mul_smul,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_smul,
    smul_comm (1 / 2 : ℝ) c, Matrix.mul_smul, smul_sub]

/-- `Matrix.stiefelTangentProj` preserves subtraction in its second argument. -/
theorem stiefelTangentProj_sub_right {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z Y₁ Y₂ : Matrix n p ℝ) :
    stiefelTangentProj Z (Y₁ - Y₂) = stiefelTangentProj Z Y₁ - stiefelTangentProj Z Y₂ := by
  rw [sub_eq_add_neg, stiefelTangentProj_add_right, stiefelTangentProj_neg_right, ← sub_eq_add_neg]

/-- The residual `Y - stiefelTangentProj Z Y` always lies in `Matrix.stiefelNormalSubspace Z`. -/
theorem sub_stiefelTangentProj_mem_stiefelNormalSubspace {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (Z Y : Matrix n p ℝ) :
    Y - stiefelTangentProj Z Y ∈ stiefelNormalSubspace Z := by
  refine ⟨(1 / 2 : ℝ) • (Zᵀ * Y + Yᵀ * Z), ?_, ?_⟩
  · rw [IsSymm, transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  · rw [stiefelTangentProj_eq_sub_symm, sub_sub_cancel]

/-- For `Z ∈ stiefelMatrixSet n p`, `stiefelTangentProj Z Y` belongs to the tangent subspace at
`Z`. -/
theorem stiefelTangentProj_mem_stiefelTangentSubspace {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (Y : Matrix n p ℝ) : stiefelTangentProj Z Y ∈ stiefelTangentSubspace Z := by
  have hZtZ : Zᵀ * Z = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ)
  rw [mem_stiefelTangentSubspace_iff, stiefelTangentProj_eq_sub_symm]
  have hS : ((1 / 2 : ℝ) • (Zᵀ * Y + Yᵀ * Z))ᵀ = (1 / 2 : ℝ) • (Zᵀ * Y + Yᵀ * Z) := by
    rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  rw [transpose_sub, transpose_mul, hS, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hZtZ,
    Matrix.mul_one, ← Matrix.mul_assoc Zᵀ, hZtZ, Matrix.one_mul]
  ext i j
  change (Yᵀ * Z) i j - (1 / 2 : ℝ) * ((Zᵀ * Y) i j + (Yᵀ * Z) i j) +
      ((Zᵀ * Y) i j - (1 / 2 : ℝ) * ((Zᵀ * Y) i j + (Yᵀ * Z) i j)) = 0
  ring

/-- The Stiefel normal subspace is contained in the Frobenius orthogonal complement of the
Stiefel tangent subspace. -/
theorem stiefelNormalSubspace_le_orthogonal {n p : Type*} [Fintype n] [Fintype p]
    (Z : Matrix n p ℝ) :
    stiefelNormalSubspace Z ≤ (stiefelTangentSubspace Z)ᗮ := fun _ hN ↦
  (Submodule.mem_orthogonal _ _).mpr fun _ hD ↦
    inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace hD hN

/-- For `Z ∈ stiefelMatrixSet n p`, the Frobenius orthogonal complement of
`stiefelTangentSubspace Z` equals `stiefelNormalSubspace Z`. -/
theorem orthogonal_stiefelTangentSubspace_eq_stiefelNormalSubspace {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p) :
    (stiefelTangentSubspace Z)ᗮ = stiefelNormalSubspace Z := by
  classical
  refine le_antisymm (fun Y hY ↦ ?_) (stiefelNormalSubspace_le_orthogonal Z)
  have hP_mem : stiefelTangentProj Z Y ∈ stiefelTangentSubspace Z :=
    stiefelTangentProj_mem_stiefelTangentSubspace hZ Y
  have hY_orth : ⟪Y, stiefelTangentProj Z Y⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hY _ hP_mem
  have hres_orth : ⟪Y - stiefelTangentProj Z Y, stiefelTangentProj Z Y⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp
      (stiefelNormalSubspace_le_orthogonal Z (sub_stiefelTangentProj_mem_stiefelNormalSubspace Z Y))
      _ hP_mem
  have hself : ⟪stiefelTangentProj Z Y, stiefelTangentProj Z Y⟫ = 0 := by
    rw [inner_sub_left, hY_orth, zero_sub, neg_eq_zero] at hres_orth
    exact hres_orth
  have hP0 : stiefelTangentProj Z Y = 0 := inner_self_eq_zero.mp hself
  simpa only [hP0, sub_zero] using sub_stiefelTangentProj_mem_stiefelNormalSubspace Z Y

/-- Every Stiefel tangent subspace at any `Z : Matrix n p ℝ` is closed in the Frobenius topology,
hence complete and equipped with a Frobenius orthogonal projection. -/
instance instHasOrthogonalProjectionStiefelTangentSubspace {n p : Type*} [Fintype n] [Fintype p]
    (Z : Matrix n p ℝ) : (stiefelTangentSubspace Z).HasOrthogonalProjection := by
  have hclosed : IsClosed (stiefelTangentSubspace Z : Set (Matrix n p ℝ)) := by
    rw [stiefelTangentSubspace_def]
    have hcont : Continuous (fun D : Matrix n p ℝ ↦ Dᵀ * Z + Zᵀ * D) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_const).add
        (continuous_const.matrix_mul continuous_id)
    exact isClosed_singleton.preimage hcont
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Matrix n p ℝ) _ _ _
    (stiefelTangentSubspace Z) hclosed.completeSpace_coe

/-- On `Matrix n p ℝ` with the Frobenius inner product, `Submodule.starProjection` onto
`stiefelTangentSubspace Z` at `Z ∈ stiefelMatrixSet n p` agrees with `stiefelTangentProj Z`. -/
theorem starProjection_stiefelTangentSubspace_apply {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (Y : Matrix n p ℝ) :
    (stiefelTangentSubspace Z).starProjection Y = stiefelTangentProj Z Y :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (stiefelTangentProj_mem_stiefelTangentSubspace hZ Y)
    (stiefelNormalSubspace_le_orthogonal Z (sub_stiefelTangentProj_mem_stiefelNormalSubspace Z Y))

/-- `Matrix.stiefelTangentProj Z` fixes every element of `Matrix.stiefelTangentSubspace Z`. -/
theorem stiefelTangentProj_eq_self_of_mem {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    {Z D : Matrix n p ℝ} (hD : D ∈ stiefelTangentSubspace Z) : stiefelTangentProj Z D = D := by
  rw [stiefelTangentProj_eq_sub_symm, add_comm (Zᵀ * D), mem_stiefelTangentSubspace_iff.mp hD,
    smul_zero, Matrix.mul_zero, sub_zero]

/-- For `Z ∈ stiefelMatrixSet n p`, `Matrix.stiefelTangentProj Z` is idempotent. -/
theorem stiefelTangentProj_idempotent {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p) (Y : Matrix n p ℝ) :
    stiefelTangentProj Z (stiefelTangentProj Z Y) = stiefelTangentProj Z Y :=
  stiefelTangentProj_eq_self_of_mem (stiefelTangentProj_mem_stiefelTangentSubspace hZ Y)

/-- For `Z ∈ stiefelMatrixSet n p`, `stiefelTangentProj Z Y = 0` if and only if
`Y ∈ stiefelNormalSubspace Z`. -/
theorem stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (Y : Matrix n p ℝ) : stiefelTangentProj Z Y = 0 ↔ Y ∈ stiefelNormalSubspace Z := by
  have hZtZ : Zᵀ * Z = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ)
  refine ⟨fun h0 ↦ ?_, fun hN ↦ ?_⟩
  · simpa only [h0, sub_zero] using sub_stiefelTangentProj_mem_stiefelNormalSubspace Z Y
  · rcases mem_stiefelNormalSubspace_iff.mp hN with ⟨S, hS, rfl⟩
    rw [stiefelTangentProj_eq_sub_symm, ← Matrix.mul_assoc Zᵀ, hZtZ, Matrix.one_mul,
      transpose_mul, hS.eq, Matrix.mul_assoc, hZtZ, Matrix.mul_one]
    have hhalf : (1 / 2 : ℝ) • (S + S) = S := by
      ext i j
      change (1 / 2 : ℝ) * (S i j + S i j) = S i j
      ring
    rw [hhalf, sub_self]

/-- For `Z ∈ stiefelMatrixSet n p`, `stiefelTangentProj Z Y = 0` if and only if `Y = Z * S` for
some symmetric matrix `S : Matrix p p ℝ`. -/
theorem stiefelTangentProj_eq_zero_iff_exists_isSymm {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (Y : Matrix n p ℝ) :
    stiefelTangentProj Z Y = 0 ↔ ∃ S : Matrix p p ℝ, S.IsSymm ∧ Y = Z * S :=
  (stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace hZ Y).trans
    mem_stiefelNormalSubspace_iff

/-- **Pythagorean norm decomposition** of the Stiefel tangent projection at
`Z ∈ stiefelMatrixSet n p`:
`‖stiefelTangentProj Z Y‖ ^ 2 = ‖(1 - Z * Zᵀ) * Y‖ ^ 2 + (1 / 4) * ‖Zᵀ * Y - Yᵀ * Z‖ ^ 2`. -/
theorem norm_stiefelTangentProj_sq {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p) (Y : Matrix n p ℝ) :
    ‖stiefelTangentProj Z Y‖ ^ 2 =
      ‖(1 - Z * Zᵀ) * Y‖ ^ 2 + (1 / 4 : ℝ) * ‖Zᵀ * Y - Yᵀ * Z‖ ^ 2 := by
  have hZtZ : Zᵀ * Z = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ)
  have horth : ⟪(1 - Z * Zᵀ) * Y, (1 / 2 : ℝ) • (Z * (Zᵀ * Y - Yᵀ * Z))⟫ = 0 := by
    rw [real_frobenius_inner_eq_trace, Matrix.mul_smul, trace_smul, ← Matrix.mul_assoc,
      transpose_mul, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.mul_assoc Yᵀ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Z, hZtZ,
      Matrix.mul_one, sub_self, Matrix.mul_zero, Matrix.zero_mul, trace_zero, smul_zero]
  rw [stiefelTangentProj_def, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow,
    (mem_stiefelMatrixSet_iff.mp hZ).frobenius_norm_mul_left_eq]
  ring

/-- For any symmetric matrix `M : Matrix n n ℝ`, `stiefelTangentProj Z (M * Z)` simplifies to
`(1 - Z * Zᵀ) * (M * Z)`. -/
theorem stiefelTangentProj_mul_of_isSymm {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Z : Matrix n p ℝ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    stiefelTangentProj Z (M * Z) = (1 - Z * Zᵀ) * (M * Z) := by
  rw [stiefelTangentProj_def, transpose_mul, hM.eq, Matrix.mul_assoc Zᵀ M Z, sub_self,
    Matrix.mul_zero, smul_zero, add_zero]

end TangentAndNormal

/-! ### 3. Polar retraction on the Stiefel manifold and second-order error bounds -/

section PolarRetraction

/-- The canonical polar factor of `A : Matrix n p ℝ` as an `n × p` real matrix, obtained by
converting `A.toEuclideanLin.polarFactor` back through `Matrix.toEuclideanLin`. -/
noncomputable def stiefelPolarFactor {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n p ℝ) : Matrix n p ℝ :=
  toEuclideanLin.symm A.toEuclideanLin.polarFactor

/-- Definitional expansion of `Matrix.stiefelPolarFactor`. -/
theorem stiefelPolarFactor_def {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n p ℝ) :
    stiefelPolarFactor A = toEuclideanLin.symm A.toEuclideanLin.polarFactor := rfl

/-- Converting `stiefelPolarFactor A` to a Euclidean linear map recovers
`A.toEuclideanLin.polarFactor`. -/
@[simp]
theorem toEuclideanLin_stiefelPolarFactor {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n p ℝ) :
    (stiefelPolarFactor A).toEuclideanLin = A.toEuclideanLin.polarFactor :=
  toEuclideanLin.apply_symm_apply _

/-- The polar factor of the zero matrix is zero. -/
@[simp]
theorem stiefelPolarFactor_zero {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] : stiefelPolarFactor (0 : Matrix n p ℝ) = 0 := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_stiefelPolarFactor, map_zero, LinearMap.polarFactor_zero]

/-- Any matrix in `Matrix.stiefelMatrixSet n p` is fixed by `Matrix.stiefelPolarFactor`. -/
theorem stiefelPolarFactor_self {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p) :
    stiefelPolarFactor Z = Z := by
  have hmem : Z ∈ NormedSpace.metricProjSet (stiefelMatrixSet n p) Z :=
    (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨Z, hZ⟩).mpr
      ⟨hZ, fun _ _ ↦ by rw [dist_self]; exact dist_nonneg⟩
  rw [metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor
    (mem_stiefelMatrixSet_iff.mp hZ).rank_eq_card, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- For `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`, the Gram matrix of `Z + D`
is `1 + Dᵀ * D`. -/
theorem transpose_add_mul_add_of_mem_stiefelTangentSubspace {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) : (Z + D)ᵀ * (Z + D) = 1 + Dᵀ * D := by
  have hZtZ : Zᵀ * Z = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ)
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hZtZ]
  calc 1 + Zᵀ * D + (Dᵀ * Z + Dᵀ * D)
      = 1 + (Dᵀ * Z + Zᵀ * D) + Dᵀ * D := by abel
    _ = 1 + Dᵀ * D := by rw [mem_stiefelTangentSubspace_iff.mp hD, add_zero]

private lemma norm_toEuclideanLin_add_sq_of_mem_stiefelTangentSubspace {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] {Z D : Matrix n p ℝ}
    (hZ : Z ∈ stiefelMatrixSet n p) (hD : D ∈ stiefelTangentSubspace Z)
    (x : EuclideanSpace ℝ p) :
    ‖(Z + D).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖D.toEuclideanLin x‖ ^ 2 := by
  classical
  have hgram : ((Z + D).toEuclideanLin.adjoint ∘ₗ (Z + D).toEuclideanLin) x =
      x + (D.toEuclideanLin.adjoint ∘ₗ D.toEuclideanLin) x := by
    have hmul : ∀ (A B : Matrix n p ℝ),
        (A.toEuclideanLin.adjoint ∘ₗ B.toEuclideanLin) x = (Aᵀ * B).toEuclideanLin x := fun A B ↦ by
      rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_eq_transpose_of_trivial]
      ext i
      exact congrFun (Matrix.mulVec_mulVec x.ofLp Aᵀ B) i
    rw [hmul, hmul, transpose_add_mul_add_of_mem_stiefelTangentSubspace hZ hD, map_add,
      LinearMap.add_apply]
    congr 1
    ext i
    exact congrFun (Matrix.one_mulVec x.ofLp) i
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    hgram, inner_add_right, real_inner_self_eq_norm_sq, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- For `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`, the matrix `Z + D` has
full column rank `Fintype.card p`. -/
theorem rank_add_eq_card_of_mem_stiefelTangentSubspace {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) : (Z + D).rank = Fintype.card p := by
  rw [rank_eq_card_iff_ker_toEuclideanLin_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : ‖(Z + D).toEuclideanLin x‖ ^ 2 = 0 := by
    rw [LinearMap.mem_ker.mp hx, norm_zero, zero_pow two_ne_zero]
  rw [norm_toEuclideanLin_add_sq_of_mem_stiefelTangentSubspace hZ hD x] at h0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg (D.toEuclideanLin x)])

/-- For `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`, every singular value
`σ_k(Z + D)` for `k : Fin (Fintype.card p)` is at least `1`. -/
theorem one_le_singularValue_add_of_mem_stiefelTangentSubspace {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] {Z D : Matrix n p ℝ}
    (hZ : Z ∈ stiefelMatrixSet n p) (hD : D ∈ stiefelTangentSubspace Z)
    (k : Fin (Fintype.card p)) : 1 ≤ (Z + D).toEuclideanLin.singularValues k := by
  let T := (Z + D).toEuclideanLin
  let ik : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨k.val, by simp [finrank_euclideanSpace]⟩
  let v := T.rightSingularBasis ik
  have hv_norm : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one ik
  have hTv_sq : ‖T v‖ ^ 2 = (T.singularValues k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      T.adjoint_comp_self_rightSingularBasis ik, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rfl
  have hge : 1 ≤ (T.singularValues k) ^ 2 := by
    rw [← hTv_sq, norm_toEuclideanLin_add_sq_of_mem_stiefelTangentSubspace hZ hD v, hv_norm,
      one_pow]
    linarith [sq_nonneg ‖D.toEuclideanLin v‖]
  nlinarith [T.singularValues_nonneg k]

/-- For `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`, the Frobenius metric
projection of `Z + D` onto `stiefelMatrixSet n p` is the singleton `{stiefelPolarFactor (Z + D)}`.
-/
theorem metricProjSet_stiefelMatrixSet_add_eq_singleton {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) :
    NormedSpace.metricProjSet (stiefelMatrixSet n p) (Z + D) =
      {stiefelPolarFactor (Z + D)} :=
  metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor
    (rank_add_eq_card_of_mem_stiefelTangentSubspace hZ hD)

/-- For `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`, the polar retraction
`stiefelPolarFactor (Z + D)` belongs to `Matrix.stiefelMatrixSet n p`. -/
theorem stiefelPolarFactor_add_mem_stiefelMatrixSet {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) :
    stiefelPolarFactor (Z + D) ∈ stiefelMatrixSet n p := by
  obtain ⟨Q, hQ⟩ := metricProjSet_stiefelMatrixSet_nonempty
    (mem_stiefelMatrixSet_iff.mp hZ).card_le (Z + D)
  have hQ_mem : Q ∈ stiefelMatrixSet n p := hQ.1
  rw [metricProjSet_stiefelMatrixSet_add_eq_singleton hZ hD, Set.mem_singleton_iff] at hQ
  exact hQ ▸ hQ_mem

private lemma frobenius_norm_sq_eq_trace_transpose_mul {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n p ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace]

private lemma frobenius_norm_sq_diagonal {r : Type*} [Fintype r] [DecidableEq r] (d : r → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ k : r, (d k) ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, diagonal_transpose, diagonal_mul_diagonal,
    trace_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ (sq (d k)).symm

private lemma thinSVD_polarFactor_norm_identities {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) :
    ∃ (U : Matrix n (Fin (Fintype.card p)) ℝ) (V : Matrix p (Fin (Fintype.card p)) ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧
        Z + D = U * Matrix.diagonal (fun k : Fin (Fintype.card p) ↦
          (Z + D).toEuclideanLin.singularValues k) * Vᵀ ∧
        stiefelPolarFactor (Z + D) = U * Vᵀ ∧
        ‖D‖ ^ 2 = ∑ k : Fin (Fintype.card p),
          ((Z + D).toEuclideanLin.singularValues k ^ 2 - 1) := by
  obtain ⟨U, V, hU, hV, hVVt, hSVD, _⟩ :=
    exists_thinSVD_of_card_le (mem_stiefelMatrixSet_iff.mp hZ).card_le (Z + D)
  let σ : Fin (Fintype.card p) → ℝ := fun k ↦ (Z + D).toEuclideanLin.singularValues k
  have hσ_nonneg : ∀ k, 0 ≤ σ k := fun k ↦ (Z + D).toEuclideanLin.singularValues_nonneg k
  have hUV_mem : U * Vᵀ ∈ NormedSpace.metricProjSet (stiefelMatrixSet n p) (Z + D) :=
    mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt hσ_nonneg hSVD
  rw [metricProjSet_stiefelMatrixSet_add_eq_singleton hZ hD, Set.mem_singleton_iff] at hUV_mem
  have hnorm_add : ‖Z + D‖ ^ 2 = (Fintype.card p : ℝ) + ‖D‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul,
      transpose_add_mul_add_of_mem_stiefelTangentSubspace hZ hD, trace_add, trace_one,
      ← frobenius_norm_sq_eq_trace_transpose_mul]
  have hnorm_svd : ‖Z + D‖ ^ 2 = ∑ k : Fin (Fintype.card p), (σ k) ^ 2 := by
    rw [hSVD, Matrix.mul_assoc, hU.frobenius_norm_mul_left_eq,
      hV.frobenius_norm_mul_transpose_right, frobenius_norm_sq_diagonal]
  have hD_sq : ‖D‖ ^ 2 = ∑ k : Fin (Fintype.card p), ((σ k) ^ 2 - 1) := by
    rw [Finset.sum_sub_distrib, ← hnorm_svd, hnorm_add]
    simp
  exact ⟨U, V, hU, hV, hVVt, hSVD, hUV_mem.symm, hD_sq⟩

/-- **First-order polar retraction bound on the Stiefel manifold**:
for `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`,
`‖stiefelPolarFactor (Z + D) - Z‖ ≤ ‖D‖`. -/
theorem norm_stiefelPolarFactor_add_sub_le {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) :
    ‖stiefelPolarFactor (Z + D) - Z‖ ≤ ‖D‖ := by
  obtain ⟨U, V, _, hV, _, hSVD, hPF, hD_sq⟩ := thinSVD_polarFactor_norm_identities hZ hD
  let σ : Fin (Fintype.card p) → ℝ := fun k ↦ (Z + D).toEuclideanLin.singularValues k
  have hσ1 : ∀ k, 1 ≤ σ k := one_le_singularValue_add_of_mem_stiefelTangentSubspace hZ hD
  let Sinv : Matrix p p ℝ := V * Matrix.diagonal (fun k ↦ (σ k)⁻¹) * Vᵀ
  have hSinv_symm : Sinv.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      ← Matrix.mul_assoc]
  have hPF_eq : U * Vᵀ = (Z + D) * Sinv := by
    have hdiag : Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (by linarith [hσ1 i] : σ i ≠ 0)]
      · simp [hij]
    calc U * Vᵀ = U * (1 : Matrix _ _ ℝ) * Vᵀ := by rw [Matrix.mul_one]
      _ = U * (Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) * Vᵀ := by rw [hdiag]
      _ = U * (Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) * Vᵀ := by
          rw [isOrthonormalCols_iff.mp hV, Matrix.mul_one]
      _ = (U * Matrix.diagonal σ * Vᵀ) * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹) * Vᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (Z + D) * Sinv := by rw [← hSVD]
  have htr_skew : (Sinv * (Dᵀ * Z)).trace = 0 := by
    have hskew : (Dᵀ * Z)ᵀ = -(Dᵀ * Z) := by
      rw [transpose_mul, transpose_transpose]
      exact eq_neg_of_add_eq_zero_right (mem_stiefelTangentSubspace_iff.mp hD)
    have hneg : (Sinv * (Dᵀ * Z)).trace = -(Sinv * (Dᵀ * Z)).trace := by
      calc (Sinv * (Dᵀ * Z)).trace
          = ((Sinv * (Dᵀ * Z))ᵀ).trace := (trace_transpose _).symm
        _ = ((-(Dᵀ * Z)) * Sinv).trace := by rw [transpose_mul, hskew, hSinv_symm.eq]
        _ = -((Dᵀ * Z) * Sinv).trace := by rw [Matrix.neg_mul, trace_neg]
        _ = -(Sinv * (Dᵀ * Z)).trace := by rw [trace_mul_comm]
    linarith
  have htr_Sinv : Sinv.trace = ∑ k : Fin (Fintype.card p), (σ k)⁻¹ := by
    calc (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹) * Vᵀ).trace
        = (Vᵀ * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹))).trace := trace_mul_comm _ Vᵀ
      _ = ((Vᵀ * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun k ↦ (σ k)⁻¹)).trace := by
          rw [isOrthonormalCols_iff.mp hV, Matrix.one_mul]
      _ = ∑ k : Fin (Fintype.card p), (σ k)⁻¹ := trace_diagonal _
  have htr_prod : ((stiefelPolarFactor (Z + D))ᵀ * Z).trace =
      ∑ k : Fin (Fintype.card p), (σ k)⁻¹ := by
    rw [hPF, hPF_eq, transpose_mul, hSinv_symm.eq, Matrix.mul_assoc, transpose_add, Matrix.add_mul,
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ), Matrix.mul_add, Matrix.mul_one,
      trace_add, htr_skew, add_zero, htr_Sinv]
  have hdist_sq : ‖stiefelPolarFactor (Z + D) - Z‖ ^ 2 =
      ∑ k : Fin (Fintype.card p), (2 - 2 * (σ k)⁻¹) := by
    rw [norm_sub_rev,
      frobenius_dist_sq_eq_of_stiefelMatrixSet Z
        (stiefelPolarFactor_add_mem_stiefelMatrixSet hZ hD),
      frobenius_norm_sq_of_mem_unitColNormSet (stiefelMatrixSet_subset_unitColNormSet n p hZ),
      htr_prod, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hdist_sq, hD_sq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_pos : 0 < σ k := by linarith [hσ1 k]
  refine le_of_mul_le_mul_right ?_ hk_pos
  have hinv : (σ k)⁻¹ * σ k = 1 := inv_mul_cancel₀ hk_pos.ne'
  have hident : ((σ k) ^ 2 - 1) * σ k - (2 - 2 * (σ k)⁻¹) * σ k =
      (σ k - 1) ^ 2 * (σ k + 2) := by
    calc ((σ k) ^ 2 - 1) * σ k - (2 - 2 * (σ k)⁻¹) * σ k
        = (σ k) ^ 3 - σ k - (2 * σ k - 2 * ((σ k)⁻¹ * σ k)) := by ring
      _ = (σ k - 1) ^ 2 * (σ k + 2) := by rw [hinv]; ring
  nlinarith [sq_nonneg (σ k - 1), hσ1 k]

/-- **First-order metric projection bound on the Stiefel manifold**:
every Frobenius metric projection `Z'` of `Z + D` (`Z ∈ stiefelMatrixSet n p`,
`D ∈ stiefelTangentSubspace Z`) onto `stiefelMatrixSet n p` satisfies `‖Z' - Z‖ ≤ ‖D‖`. -/
theorem norm_sub_le_of_mem_metricProjSet_stiefelMatrixSet_add {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] {Z D Z' : Matrix n p ℝ}
    (hZ : Z ∈ stiefelMatrixSet n p) (hD : D ∈ stiefelTangentSubspace Z)
    (hZ' : Z' ∈ NormedSpace.metricProjSet (stiefelMatrixSet n p) (Z + D)) :
    ‖Z' - Z‖ ≤ ‖D‖ := by
  rw [metricProjSet_stiefelMatrixSet_add_eq_singleton hZ hD, Set.mem_singleton_iff] at hZ'
  exact hZ' ▸ norm_stiefelPolarFactor_add_sub_le hZ hD

/-- **Second-order polar retraction bound on the Stiefel manifold**:
for `Z ∈ stiefelMatrixSet n p` and `D ∈ stiefelTangentSubspace Z`,
`‖stiefelPolarFactor (Z + D) - (Z + D)‖ ≤ (1 / 2) * ‖D‖ ^ 2`. -/
theorem norm_stiefelPolarFactor_add_sub_add_le {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Z D : Matrix n p ℝ} (hZ : Z ∈ stiefelMatrixSet n p)
    (hD : D ∈ stiefelTangentSubspace Z) :
    ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ≤ (1 / 2 : ℝ) * ‖D‖ ^ 2 := by
  obtain ⟨U, V, hU, hV, _, hSVD, hPF, hD_sq⟩ := thinSVD_polarFactor_norm_identities hZ hD
  let σ : Fin (Fintype.card p) → ℝ := fun k ↦ (Z + D).toEuclideanLin.singularValues k
  have hσ1 : ∀ k, 1 ≤ σ k := one_le_singularValue_add_of_mem_stiefelTangentSubspace hZ hD
  have hdiff_eq : stiefelPolarFactor (Z + D) - (Z + D) =
      U * (Matrix.diagonal (fun k ↦ 1 - σ k) * Vᵀ) := by
    have hdiag_sub : (1 : Matrix (Fin (Fintype.card p)) _ ℝ) - Matrix.diagonal σ =
        Matrix.diagonal (fun k ↦ 1 - σ k) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc stiefelPolarFactor (Z + D) - (Z + D)
        = U * (1 : Matrix _ _ ℝ) * Vᵀ - U * Matrix.diagonal σ * Vᵀ := by
          rw [hPF, Matrix.mul_one, ← hSVD]
      _ = U * (((1 : Matrix _ _ ℝ) - Matrix.diagonal σ) * Vᵀ) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ 1 - σ k) * Vᵀ) := by rw [hdiag_sub]
  have hdiff_sq : ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 =
      ∑ k : Fin (Fintype.card p), (σ k - 1) ^ 2 := by
    rw [hdiff_eq, hU.frobenius_norm_mul_left_eq, hV.frobenius_norm_mul_transpose_right,
      frobenius_norm_sq_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_sq_le : ∑ k : Fin (Fintype.card p), ((σ k) ^ 2 - 1) ^ 2 ≤
      (∑ k : Fin (Fintype.card p), ((σ k) ^ 2 - 1)) ^ 2 := by
    have ha_nonneg : ∀ k : Fin (Fintype.card p), 0 ≤ (σ k) ^ 2 - 1 := fun k ↦ by
      nlinarith [hσ1 k]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [sq, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun j ↦ ((σ k) ^ 2 - 1) * ((σ j) ^ 2 - 1))
      (fun j _ ↦ mul_nonneg (ha_nonneg k) (ha_nonneg j)) (Finset.mem_univ k)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2
      = ∑ k : Fin (Fintype.card p), (σ k - 1) ^ 2 := hdiff_sq
    _ ≤ ∑ k : Fin (Fintype.card p), (1 / 4 : ℝ) * ((σ k) ^ 2 - 1) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by nlinarith [hσ1 k]
    _ = (1 / 4 : ℝ) * ∑ k : Fin (Fintype.card p), ((σ k) ^ 2 - 1) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 4 : ℝ) * (∑ k : Fin (Fintype.card p), ((σ k) ^ 2 - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
    _ = ((1 / 2 : ℝ) * ‖D‖ ^ 2) ^ 2 := by rw [← hD_sq]; ring

/-- **Second-order metric projection bound on the Stiefel manifold**:
every Frobenius metric projection `Z'` of `Z + D` (`Z ∈ stiefelMatrixSet n p`,
`D ∈ stiefelTangentSubspace Z`) onto `stiefelMatrixSet n p` satisfies
`‖Z' - (Z + D)‖ ≤ (1 / 2) * ‖D‖ ^ 2`. -/
theorem norm_sub_add_le_of_mem_metricProjSet_stiefelMatrixSet_add {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] {Z D Z' : Matrix n p ℝ}
    (hZ : Z ∈ stiefelMatrixSet n p) (hD : D ∈ stiefelTangentSubspace Z)
    (hZ' : Z' ∈ NormedSpace.metricProjSet (stiefelMatrixSet n p) (Z + D)) :
    ‖Z' - (Z + D)‖ ≤ (1 / 2 : ℝ) * ‖D‖ ^ 2 := by
  rw [metricProjSet_stiefelMatrixSet_add_eq_singleton hZ hD, Set.mem_singleton_iff] at hZ'
  exact hZ' ▸ norm_stiefelPolarFactor_add_sub_add_le hZ hD

end PolarRetraction

/-! ### 4. Nontrivial positive and negative witnesses on `Fin 2 × Fin 1` -/

section Witnesses

/-- Concrete positive and negative witness on `Matrix (Fin 2) (Fin 1) ℝ`:
for `Z = (1, 0)ᵀ` and `D = (0, 1)ᵀ`, we have `Z ∈ stiefelMatrixSet (Fin 2) (Fin 1)`,
`D ≠ 0`, `D ∈ stiefelTangentSubspace Z`, `Z ∉ stiefelTangentSubspace Z`,
`Z ∈ stiefelNormalSubspace Z`, `stiefelTangentProj Z (Z + D) = D`, and
`stiefelPolarFactor (Z + D) = (Real.sqrt 2)⁻¹ • (Z + D)`. -/
theorem stiefelTangent_witness_fin2_fin1 :
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    Z ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧ D ≠ 0 ∧ D ∈ stiefelTangentSubspace Z ∧
      Z ∉ stiefelTangentSubspace Z ∧ Z ∈ stiefelNormalSubspace Z ∧
      stiefelTangentProj Z (Z + D) = D ∧
      stiefelPolarFactor (Z + D) = (Real.sqrt 2)⁻¹ • (Z + D) := by
  intro Z D
  have hZ : Z ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Z, Matrix.mul_apply]
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun h0 1) 0
    simp [D] at h1
  have hD : D ∈ stiefelTangentSubspace Z := by
    rw [mem_stiefelTangentSubspace_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Z, D, Matrix.mul_apply, Function.swap]
  have hZ_not_tan : Z ∉ stiefelTangentSubspace Z := fun hmem ↦ by
    have h00 := congr_fun (congr_fun (mem_stiefelTangentSubspace_iff.mp hmem) 0) 0
    simp [Z, Matrix.mul_apply] at h00
  have hZ_norm : Z ∈ stiefelNormalSubspace Z := by
    simpa only [Matrix.mul_one] using mul_mem_stiefelNormalSubspace_of_isSymm Z isSymm_one
  have hproj : stiefelTangentProj Z (Z + D) = D := by
    rw [stiefelTangentProj_add_right,
      (stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace hZ Z).mpr hZ_norm, zero_add,
      stiefelTangentProj_eq_self_of_mem hD]
  have hpolar : stiefelPolarFactor (Z + D) = (Real.sqrt 2)⁻¹ • (Z + D) := by
    let Q : Matrix (Fin 2) (Fin 1) ℝ := (Real.sqrt 2)⁻¹ • (Z + D)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hQ_orth : Q.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff]
      ext i j
      fin_cases i; fin_cases j
      change ∑ k : Fin 2, Q k 0 * Q k 0 = 1
      rw [Fin.sum_univ_two]
      have hQ0 : Q 0 0 = (Real.sqrt 2)⁻¹ := by simp [Q, Z, D]
      have hQ1 : Q 1 0 = (Real.sqrt 2)⁻¹ := by simp [Q, Z, D]
      rw [hQ0, hQ1]
      field_simp [hne]
      linarith
    have hSVD : Z + D = Q * Matrix.diagonal (fun _ : Fin 1 ↦ Real.sqrt 2) *
        (1 : Matrix (Fin 1) _ ℝ)ᵀ := by
      rw [transpose_one, Matrix.mul_one]
      ext i j
      fin_cases j
      rw [mul_diagonal]
      change (Z + D) i 0 = ((Real.sqrt 2)⁻¹ * (Z + D) i 0) * Real.sqrt 2
      field_simp [hne]
    have hQ_mem : Q * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ ∈
        NormedSpace.metricProjSet (stiefelMatrixSet (Fin 2) (Fin 1)) (Z + D) :=
      mul_transpose_mem_metricProjSet_stiefelMatrixSet hQ_orth isOrthonormalCols_one (by simp)
        (fun _ ↦ Real.sqrt_nonneg 2) hSVD
    rw [transpose_one, Matrix.mul_one, metricProjSet_stiefelMatrixSet_add_eq_singleton hZ hD,
      Set.mem_singleton_iff] at hQ_mem
    exact hQ_mem.symm
  exact ⟨hZ, hD_ne, hD, hZ_not_tan, hZ_norm, hproj, hpolar⟩

end Witnesses

end Matrix
