module

public import PaperLib.Analysis.Matrix.GrassmannMultiplier

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.VanLoanGsvd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance

/-!
# Principal Angles, Grassmann Geodesic Distance, Mirsky Bounds, and CS Decomposition

This module develops the real matrix theory of subspace principal angles, Grassmann geodesic
distance, Mirsky's Frobenius principal-angle perturbation inequality, and the two-regime
cosine–sine (CS) decomposition with its associated Grassmann geodesic frame on top of
`PaperLib.Analysis.Matrix.GrassmannMultiplier` and `PaperLib.Analysis.Matrix.CompactSVD`.

## Main declarations

* **Principal angles (`Matrix.principalAngle`)**: definition via singular values of `Xᵀ * Y`,
  range in `[0, π / 2]`, monotonicity, symmetry, orthogonal and projector invariance,
  trigonometric identities (`Matrix.cos_principalAngle`, `Matrix.sin_principalAngle`,
  `Matrix.sin_sq_principalAngle`), invertibility characterization
  `Matrix.principalAngle_lt_pi_div_two_iff_isUnit`, chordal Parseval identity
  `Matrix.sum_sin_sq_principalAngle_eq_half_grassmannChordalDistSq`, projected singular-value
  identities (`Matrix.singularValue_orthonormalProjMat_mul`,
  `Matrix.singularValue_orthonormalComplProjMat_mul`), forced dimension-intersection zeros
  `Matrix.principalAngle_eq_zero_of_lt_two_mul_card_sub`, and projector-gap identity
  `Matrix.spectralNorm_grassmannProjDiff_eq_sin_principalAngle`.
* **Grassmann geodesic distance & Mirsky perturbation**: `Matrix.grassmannGeodesicDistSq`,
  `Matrix.grassmannGeodesicDist`, metric/invariance/zero-characterization API, chordal–geodesic
  equivalence bounds (`Matrix.four_div_pi_sq_mul_grassmannGeodesicDistSq_le_sum_sin_sq`,
  `Matrix.sum_sin_sq_le_grassmannGeodesicDistSq`,
  `Matrix.eight_div_pi_sq_mul_grassmannGeodesicDistSq_le_grassmannChordalDistSq`,
  `Matrix.grassmannChordalDistSq_le_two_mul_grassmannGeodesicDistSq`), and Mirsky's
  principal-angle perturbation theorem `Matrix.sum_four_mul_sin_half_sub_principalAngle_sq_le`
  with angular corollaries `Matrix.sum_principalAngle_sub_sq_le_pi_sq_div_four_mul_norm_sub_sq`
  and `Matrix.grassmannGeodesicDist_le_pi_div_two_mul_norm_sub_mul_orthogonal`.
* **Two-regime CS decomposition & Grassmann geodesic frame**:
  `Matrix.exists_csDecomposition_of_le`, `Matrix.exists_csDecomposition_of_lt`, and
  `Matrix.exists_grassmann_geodesic_frame`.
* **Concrete low-dimensional examples**: `Matrix.principalAngles_witness_fin4_fin2` (`k ≤ d - k`
  regime), and `Matrix.principalAngles_witness_fin3_fin2` (`d - k < k` regime).

## References

* Xiaolu Wang, Jiang Hu, Hoi-To Wai, *Incremental Aggregation on the Grassmannian for
  Asynchronous Eigenspace Computation*, arXiv:2608.04406 (2026) (source licensed under CC BY
  4.0).
-/

open scoped InnerProductSpace

namespace Matrix

/-! ### Private Euclidean and Spectral Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_entries {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma singularValue_one_of_lt {p : Type*} [Fintype p] [DecidableEq p] {i : ℕ}
    (hi : i < Fintype.card p) : (1 : Matrix p p ℝ).singularValue i = 1 := by
  obtain ⟨U, V, hU, hV, _, h1, _⟩ :=
    exists_thinSVD_of_card_le (le_refl (Fintype.card p)) (1 : Matrix p p ℝ)
  have hAtA : (1 : Matrix p p ℝ)ᵀ * 1 = V * Matrix.diagonal
      (fun k : Fin (Fintype.card p) ↦ (1 : Matrix p p ℝ).singularValue k ^ 2) * Vᵀ := by
    conv_lhs => rw [h1]
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ U, isOrthonormalCols_iff.mp hU,
      Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_mul_diagonal]
    congr 2; ext k₁ k₂; simp [singularValue_def, sq]
  have hVtV : Vᵀ * V = 1 := isOrthonormalCols_iff.mp hV
  have hdiag : Matrix.diagonal
      (fun k : Fin (Fintype.card p) ↦ (1 : Matrix p p ℝ).singularValue k ^ 2) = 1 := by
    rw [show Matrix.diagonal (fun k : Fin (Fintype.card p) ↦
        (1 : Matrix p p ℝ).singularValue k ^ 2) = Vᵀ * ((1 : Matrix p p ℝ)ᵀ * 1) * V by
      rw [hAtA]; simp only [Matrix.mul_assoc]
      rw [hVtV, Matrix.mul_one, ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul]]
    simp [hVtV]
  have hsq : (1 : Matrix p p ℝ).singularValue i ^ 2 = 1 := by
    simpa using congrFun (congrFun hdiag ⟨i, hi⟩) ⟨i, hi⟩
  nlinarith [singularValue_nonneg (1 : Matrix p p ℝ) i]

private lemma isUnit_iff_pos_singularValue_last {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] (A : Matrix p p ℝ) :
    0 < A.singularValue (Fintype.card p - 1) ↔ IsUnit A := by
  refine ⟨fun hpos ↦ ?_, fun hunit ↦ ?_⟩
  · obtain ⟨U, V, hU, hV, _, hA, _⟩ := exists_thinSVD_of_card_le (le_refl (Fintype.card p)) A
    let e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
    let U₁ : Matrix p p ℝ := U.submatrix id e
    let V₁ : Matrix p p ℝ := V.submatrix id e
    let σ : p → ℝ := fun k ↦ A.singularValue (e k)
    have hA' : A = U₁ * Matrix.diagonal σ * V₁ᵀ := by
      rw [hA]; ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [U₁, V₁, σ, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, singularValue_def]
      exact (Equiv.sum_comp e fun k ↦ U a k * A.toEuclideanLin.singularValues k * V b k).symm
    have hU₁tU₁ : U₁ᵀ * U₁ = 1 := by
      ext a b
      simpa [U₁, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
        congrFun (congrFun (isOrthonormalCols_iff.mp hU) (e a)) (e b)
    have hV₁tV₁ : V₁ᵀ * V₁ = 1 := by
      ext a b
      simpa [V₁, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
        congrFun (congrFun (isOrthonormalCols_iff.mp hV) (e a)) (e b)
    have hU₁ : IsUnit U₁ := isUnit_iff_exists_inv.mpr ⟨U₁ᵀ, mul_eq_one_comm.mp hU₁tU₁⟩
    have hV₁t : IsUnit V₁ᵀ := isUnit_iff_exists_inv.mpr ⟨V₁, hV₁tV₁⟩
    have hσ_pos : ∀ k : p, 0 < σ k := fun k ↦
      lt_of_lt_of_le hpos (A.singularValue_antitone (by have := (e k).isLt; omega))
    have hD : IsUnit (Matrix.diagonal σ) := isUnit_iff_exists_inv.mpr
      ⟨Matrix.diagonal (fun k ↦ (σ k)⁻¹), by
        rw [diagonal_mul_diagonal]
        convert diagonal_one (n := p) (α := ℝ) with k
        exact mul_inv_cancel₀ (hσ_pos k).ne'⟩
    rw [hA']; exact (hU₁.mul hD).mul hV₁t
  · rw [singularValue_pos_iff, A.rank_of_isUnit hunit]
    have hcard : 0 < Fintype.card p := Fintype.card_pos
    omega

private lemma cos_sub_sq_add_sin_sub_sq (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  have h1 : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      2 - 2 * Real.cos (a - b) := by
    rw [Real.cos_sub]; linear_combination Real.cos_sq_add_sin_sq a + Real.cos_sq_add_sin_sq b
  have h2 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    conv_lhs => rw [show a - b = (a - b) / 2 + (a - b) / 2 by ring, Real.cos_add]
    linear_combination Real.cos_sq_add_sin_sq ((a - b) / 2)
  rw [h1, h2]; ring

private lemma exists_square_svd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ Q₁ R : Matrix (Fin k) (Fin k) ℝ,
      Q₁ᵀ * Q₁ = 1 ∧ Q₁ * Q₁ᵀ = 1 ∧ Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      A = Q₁ * Matrix.diagonal (fun i : Fin k ↦ A.singularValue i) * Rᵀ := by
  obtain ⟨U, V, hU, hV, _, hA, _⟩ := exists_thinSVD_of_card_le (le_refl (Fintype.card (Fin k))) A
  let e : Fin k ≃ Fin (Fintype.card (Fin k)) := finCongr (Fintype.card_fin k).symm
  let Q₁ : Matrix (Fin k) (Fin k) ℝ := U.submatrix id e
  let R : Matrix (Fin k) (Fin k) ℝ := V.submatrix id e
  have hQ₁t : Q₁ᵀ * Q₁ = 1 := by
    ext a b
    simpa [Q₁, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun (isOrthonormalCols_iff.mp hU) (e a)) (e b)
  have hRt : Rᵀ * R = 1 := by
    ext a b
    simpa [R, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun (isOrthonormalCols_iff.mp hV) (e a)) (e b)
  refine ⟨Q₁, R, hQ₁t, mul_eq_one_comm.mp hQ₁t, hRt, mul_eq_one_comm.mp hRt, ?_⟩
  conv_lhs => rw [hA]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Q₁, R, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    singularValue_def]
  exact (Equiv.sum_comp e fun j ↦ U a j * A.toEuclideanLin.singularValues j * V b j).symm

end PrivateHelpers

public section

/-! ### 1. Principal Angles and Spectral/Projector Identities -/

section PrincipalAngles

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- The `i`-th principal angle (0-indexed, nondecreasing) between `X, Y : Matrix n p ℝ`, defined
as `arccos (σᵢ(Xᵀ Y))`. For Stiefel matrices `X, Y ∈ stiefelMatrixSet n p`, these are the
canonical principal angles in `[0, π / 2]` between their column subspaces. -/
@[expose] noncomputable def principalAngle (X Y : Matrix n p ℝ) (i : ℕ) : ℝ :=
  Real.arccos ((Xᵀ * Y).singularValue i)

/-- Definitional expansion of `Matrix.principalAngle`. -/
theorem principalAngle_def (X Y : Matrix n p ℝ) (i : ℕ) :
    principalAngle X Y i = Real.arccos ((Xᵀ * Y).singularValue i) := rfl

/-- Every principal angle is nonnegative. -/
theorem principalAngle_nonneg (X Y : Matrix n p ℝ) (i : ℕ) : 0 ≤ principalAngle X Y i :=
  Real.arccos_nonneg _

/-- Every principal angle is at most `π / 2`. -/
theorem principalAngle_le_pi_div_two (X Y : Matrix n p ℝ) (i : ℕ) :
    principalAngle X Y i ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (singularValue_nonneg (Xᵀ * Y) i)

/-- Principal angles lie in the interval `[0, π / 2]`. -/
theorem principalAngle_mem_Icc (X Y : Matrix n p ℝ) (i : ℕ) :
    principalAngle X Y i ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨principalAngle_nonneg X Y i, principalAngle_le_pi_div_two X Y i⟩

/-- Principal angles are nondecreasing in the index `i`. -/
theorem principalAngle_monotone (X Y : Matrix n p ℝ) : Monotone (principalAngle X Y) := by
  intro i j hij
  rw [principalAngle_def, principalAngle_def, Real.arccos, Real.arccos]
  linarith [Real.monotone_arcsin ((Xᵀ * Y).singularValue_antitone hij)]

/-- Principal angles at indices `i ≥ |p|` equal `π / 2`. -/
theorem principalAngle_eq_pi_div_two_of_card_le (X Y : Matrix n p ℝ) {i : ℕ}
    (hi : Fintype.card p ≤ i) : principalAngle X Y i = Real.pi / 2 := by
  rw [principalAngle_def, singularValue_eq_zero_of_rank_le
    ((Xᵀ * Y).rank_le_card_width.trans hi), Real.arccos_zero]

/-- Symmetry of principal angles in the two matrix arguments. -/
theorem principalAngle_comm (X Y : Matrix n p ℝ) (i : ℕ) :
    principalAngle X Y i = principalAngle Y X i := by
  rw [principalAngle_def, principalAngle_def,
    show Yᵀ * X = (Xᵀ * Y)ᵀ by rw [transpose_mul, transpose_transpose],
    singularValue_transpose]

/-- Right-multiplying `Y` by an orthogonal matrix `Q` preserves all principal angles. -/
theorem principalAngle_mul_orthogonal_right (X Y : Matrix n p ℝ) {Q : Matrix p p ℝ}
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (i : ℕ) :
    principalAngle X (Y * Q) i = principalAngle X Y i := by
  have hQ : Q.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQtQ
  have hmul : (Xᵀ * (Y * Q)) * Qᵀ = Xᵀ * Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  rw [principalAngle_def, principalAngle_def, ← hmul, hQ.singularValue_mul_transpose_right]

/-- Right-multiplying `X` by an orthogonal matrix `Q` preserves all principal angles. -/
theorem principalAngle_mul_orthogonal_left (X Y : Matrix n p ℝ) {Q : Matrix p p ℝ}
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (i : ℕ) :
    principalAngle (X * Q) Y i = principalAngle X Y i := by
  rw [principalAngle_comm, principalAngle_mul_orthogonal_right Y X hQtQ hQQt, principalAngle_comm]

/-- Independent right-multiplications by orthogonal matrices `Q₁, Q₂ ∈ O(p)` preserve all
principal angles. -/
theorem principalAngle_mul_orthogonal_left_right (X Y : Matrix n p ℝ) {Q₁ Q₂ : Matrix p p ℝ}
    (hQ₁ : Q₁ ∈ orthogonalGroup p ℝ) (hQ₂ : Q₂ ∈ orthogonalGroup p ℝ) (i : ℕ) :
    principalAngle (X * Q₁) (Y * Q₂) i = principalAngle X Y i := by
  rw [principalAngle_mul_orthogonal_left _ _ ((mem_orthogonalGroup_iff' p ℝ).mp hQ₁)
      ((mem_orthogonalGroup_iff p ℝ).mp hQ₁),
    principalAngle_mul_orthogonal_right _ _ ((mem_orthogonalGroup_iff' p ℝ).mp hQ₂)
      ((mem_orthogonalGroup_iff p ℝ).mp hQ₂)]

/-- Left-multiplying both arguments by an isometric matrix `U` (`Uᵀ * U = 1`) preserves all
principal angles. -/
theorem principalAngle_isometry_left {m : Type*} [Fintype m] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) (X Y : Matrix n p ℝ) (i : ℕ) :
    principalAngle (U * X) (U * Y) i = principalAngle X Y i := by
  have hgram : (U * X)ᵀ * (U * Y) = Xᵀ * Y := by
    calc
      (U * X)ᵀ * (U * Y) = Xᵀ * (Uᵀ * U) * Y := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Xᵀ * Y := by rw [hU, Matrix.mul_one]
  rw [principalAngle_def, principalAngle_def, hgram]

/-- Principal angles on `Matrix.stiefelMatrixSet` depend only on the associated orthogonal
projectors `Matrix.orthonormalProjMat`. -/
theorem principalAngle_eq_of_orthonormalProjMat_eq {X₁ X₂ Y₁ Y₂ : Matrix n p ℝ}
    (hX₁ : X₁ ∈ stiefelMatrixSet n p) (hX₂ : X₂ ∈ stiefelMatrixSet n p)
    (hY₁ : Y₁ ∈ stiefelMatrixSet n p) (hY₂ : Y₂ ∈ stiefelMatrixSet n p)
    (hPX : orthonormalProjMat X₁ = orthonormalProjMat X₂)
    (hPY : orthonormalProjMat Y₁ = orthonormalProjMat Y₂) (i : ℕ) :
    principalAngle X₁ Y₁ i = principalAngle X₂ Y₂ i := by
  let Q₁ : Matrix p p ℝ := X₁ᵀ * X₂
  let Q₂ : Matrix p p ℝ := Y₁ᵀ * Y₂
  have hX₂_eq : X₂ = X₁ * Q₁ := by
    rw [← Matrix.mul_assoc, ← orthonormalProjMat_def X₁, hPX, orthonormalProjMat_mul_stiefel hX₂]
  have hY₂_eq : Y₂ = Y₁ * Q₂ := by
    rw [← Matrix.mul_assoc, ← orthonormalProjMat_def Y₁, hPY, orthonormalProjMat_mul_stiefel hY₂]
  have hQ₁tQ₁ : Q₁ᵀ * Q₁ = 1 := by
    rw [show Q₁ᵀ * Q₁ = X₂ᵀ * (orthonormalProjMat X₁ * X₂) by
      simp [Q₁, orthonormalProjMat_def, transpose_mul, Matrix.mul_assoc],
      hPX, orthonormalProjMat_mul_stiefel hX₂, isOrthonormalCols_iff.mp hX₂]
  have hQ₁Q₁t : Q₁ * Q₁ᵀ = 1 := by
    rw [show Q₁ * Q₁ᵀ = X₁ᵀ * (orthonormalProjMat X₂ * X₁) by
      simp [Q₁, orthonormalProjMat_def, transpose_mul, Matrix.mul_assoc],
      ← hPX, orthonormalProjMat_mul_stiefel hX₁, isOrthonormalCols_iff.mp hX₁]
  have hQ₂tQ₂ : Q₂ᵀ * Q₂ = 1 := by
    rw [show Q₂ᵀ * Q₂ = Y₂ᵀ * (orthonormalProjMat Y₁ * Y₂) by
      simp [Q₂, orthonormalProjMat_def, transpose_mul, Matrix.mul_assoc],
      hPY, orthonormalProjMat_mul_stiefel hY₂, isOrthonormalCols_iff.mp hY₂]
  have hQ₂Q₂t : Q₂ * Q₂ᵀ = 1 := by
    rw [show Q₂ * Q₂ᵀ = Y₁ᵀ * (orthonormalProjMat Y₂ * Y₁) by
      simp [Q₂, orthonormalProjMat_def, transpose_mul, Matrix.mul_assoc],
      ← hPY, orthonormalProjMat_mul_stiefel hY₁, isOrthonormalCols_iff.mp hY₁]
  rw [hX₂_eq, hY₂_eq, principalAngle_mul_orthogonal_left _ _ hQ₁tQ₁ hQ₁Q₁t,
    principalAngle_mul_orthogonal_right _ _ hQ₂tQ₂ hQ₂Q₂t]

/-- Every principal angle of `X ∈ stiefelMatrixSet n p` with itself at index `i < |p|` vanishes. -/
theorem principalAngle_self_of_lt {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) {i : ℕ}
    (hi : i < Fintype.card p) : principalAngle X X i = 0 := by
  rw [principalAngle_def, isOrthonormalCols_iff.mp hX, singularValue_one_of_lt hi,
    Real.arccos_one]

/-- Cosine of the `i`-th principal angle of a Stiefel pair equals `σᵢ(Xᵀ Y)`. -/
theorem cos_principalAngle {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p)
    (hY : Y ∈ stiefelMatrixSet n p) (i : ℕ) :
    Real.cos (principalAngle X Y i) = (Xᵀ * Y).singularValue i :=
  Real.cos_arccos (by linarith [singularValue_nonneg (Xᵀ * Y) i])
    (singularValue_transpose_mul_le_one hX hY i)

/-- Squared sine of the `i`-th principal angle of a Stiefel pair equals `1 - σᵢ(Xᵀ Y)²`. -/
theorem sin_sq_principalAngle {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p)
    (hY : Y ∈ stiefelMatrixSet n p) (i : ℕ) :
    Real.sin (principalAngle X Y i) ^ 2 = 1 - (Xᵀ * Y).singularValue i ^ 2 := by
  rw [Real.sin_sq, cos_principalAngle hX hY i]

/-- Sine of the `i`-th principal angle of a Stiefel pair equals `√(1 - σᵢ(Xᵀ Y)²)`. -/
theorem sin_principalAngle {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p)
    (hY : Y ∈ stiefelMatrixSet n p) (i : ℕ) :
    Real.sin (principalAngle X Y i) = Real.sqrt (1 - (Xᵀ * Y).singularValue i ^ 2) := by
  have hsin_nn : 0 ≤ Real.sin (principalAngle X Y i) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (principalAngle_nonneg X Y i)
      ((principalAngle_le_pi_div_two X Y i).trans (by linarith [Real.pi_pos]))
  rw [← Real.sqrt_sq hsin_nn, sin_sq_principalAngle hX hY i]

/-- On a nonempty column index type `p`, the largest principal angle of a Stiefel pair is strictly
less than `π / 2` if and only if the cross-Gram matrix `Xᵀ * Y` is invertible. -/
theorem principalAngle_lt_pi_div_two_iff_isUnit [Nonempty p] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    principalAngle X Y (Fintype.card p - 1) < Real.pi / 2 ↔ IsUnit (Xᵀ * Y) := by
  rw [← isUnit_iff_pos_singularValue_last (Xᵀ * Y), ← cos_principalAngle hX hY]
  refine ⟨fun hlt ↦ Real.cos_pos_of_mem_Ioo ⟨?_, hlt⟩, fun hpos ↦ ?_⟩
  · linarith [principalAngle_nonneg X Y (Fintype.card p - 1), Real.pi_pos]
  · refine lt_of_le_of_ne (principalAngle_le_pi_div_two X Y _) fun heq ↦ ?_
    rw [heq, Real.cos_pi_div_two] at hpos
    exact lt_irrefl 0 hpos

/-- `Fin k` specialization of `Matrix.principalAngle_lt_pi_div_two_iff_isUnit` for `0 < k`. -/
theorem principalAngle_fin_lt_pi_div_two_iff_isUnit {k : ℕ} (hk : 0 < k)
    {X Y : Matrix n (Fin k) ℝ} (hX : X ∈ stiefelMatrixSet n (Fin k))
    (hY : Y ∈ stiefelMatrixSet n (Fin k)) :
    principalAngle X Y (k - 1) < Real.pi / 2 ↔ IsUnit (Xᵀ * Y) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [Fintype.card_fin] using principalAngle_lt_pi_div_two_iff_isUnit hX hY

open scoped Matrix.Norms.Frobenius in
/-- Sum of squared sines of principal angles equals half the squared Grassmann chordal distance. -/
theorem sum_sin_sq_principalAngle_eq_half_grassmannChordalDistSq {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    ∑ i : Fin (Fintype.card p), Real.sin (principalAngle X Y i) ^ 2 =
      (1 / 2 : ℝ) * grassmannChordalDistSq X Y := by
  rw [grassmannChordalDistSq_eq_two_mul_sum_one_sub_singularValue_sq hX hY,
    show (1 / 2 : ℝ) * (2 * ∑ k : Fin (Fintype.card p), (1 - (Xᵀ * Y).singularValue k ^ 2)) =
      ∑ k : Fin (Fintype.card p), (1 - (Xᵀ * Y).singularValue k ^ 2) by ring]
  exact Finset.sum_congr rfl fun i _ ↦ sin_sq_principalAngle hX hY i

open scoped Matrix.Norms.Frobenius in
/-- `Fin k` specialization of `Matrix.sum_sin_sq_principalAngle_eq_half_grassmannChordalDistSq`. -/
theorem sum_sin_sq_principalAngle_fin_eq_half_grassmannChordalDistSq {k : ℕ}
    {X Y : Matrix n (Fin k) ℝ} (hX : X ∈ stiefelMatrixSet n (Fin k))
    (hY : Y ∈ stiefelMatrixSet n (Fin k)) :
    ∑ i : Fin k, Real.sin (principalAngle X Y i) ^ 2 =
      (1 / 2 : ℝ) * grassmannChordalDistSq X Y := by
  rw [← sum_sin_sq_principalAngle_eq_half_grassmannChordalDistSq hX hY]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin k)).symm _ _ fun _ ↦ rfl

/-- Projecting `Y` onto `col(X)` via `Matrix.orthonormalProjMat X` preserves the singular values of
`Xᵀ * Y`. -/
theorem singularValue_orthonormalProjMat_mul {q : Type*} [Fintype q] [DecidableEq q]
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (Y : Matrix n q ℝ) (i : ℕ) :
    (orthonormalProjMat X * Y).singularValue i = (Xᵀ * Y).singularValue i := by
  rw [orthonormalProjMat_def, hX.singularValue_mul_transpose_mul]

/-- The `i`-th singular value of `orthonormalComplProjMat X * Y` for a Stiefel pair equals the
sine of the `(card p - 1 - i)`-th principal angle `sin (principalAngle X Y i.rev)`. -/
theorem singularValue_orthonormalComplProjMat_mul [DecidableEq n] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p)
    (i : Fin (Fintype.card p)) :
    (orthonormalComplProjMat X * Y).singularValue i = Real.sin (principalAngle X Y i.rev) := by
  let _ : Nonempty (Fin (Fintype.card p)) := ⟨i⟩
  let A : Matrix p p ℝ := Xᵀ * Y
  let B : Matrix n p ℝ := orthonormalComplProjMat X * Y
  let σ : Fin (Fintype.card p) → ℝ := fun k ↦ A.singularValue k
  obtain ⟨U, V, hU, hV, hVVt, hA, _⟩ := exists_thinSVD_of_card_le (le_refl (Fintype.card p)) A
  change A = U * Matrix.diagonal σ * Vᵀ at hA
  have hVtV : Vᵀ * V = 1 := isOrthonormalCols_iff.mp hV
  have hBtB : Bᵀ * B = V * Matrix.diagonal (fun k ↦ 1 - σ k ^ 2) * Vᵀ := by
    have h1 : Bᵀ * B = 1 - Aᵀ * A := by
      calc
        Bᵀ * B = Yᵀ * (orthonormalComplProjMat X * orthonormalComplProjMat X) * Y := by
          simp only [B, transpose_mul, orthonormalComplProjMat_transpose, Matrix.mul_assoc]
        _ = Yᵀ * (1 - X * Xᵀ) * Y := by
          rw [orthonormalComplProjMat_mul_self hX, orthonormalComplProjMat_def]
        _ = 1 - Aᵀ * A := by
          simp only [A, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, isOrthonormalCols_iff.mp hY, Matrix.mul_assoc]
    have hAtA : Aᵀ * A = V * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
      rw [hA, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, isOrthonormalCols_iff.mp hU, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal σ), diagonal_mul_diagonal]
      congr 2; congr 1; ext k; exact (sq (σ k)).symm
    rw [h1, hAtA, ← hVVt,
      show V * Vᵀ - V * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vᵀ =
          V * (1 - Matrix.diagonal (fun k ↦ σ k ^ 2)) * Vᵀ by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one],
      ← diagonal_one, ← diagonal_sub]
  let v : Fin (Fintype.card p) → EuclideanSpace ℝ p :=
    fun k ↦ WithLp.toLp 2 (fun l ↦ V l k.rev)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro k₁ k₂
    have hentry := congrFun (congrFun hVtV k₁.rev) k₂.rev
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Fin.rev_inj, mul_comm] using hentry
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ p) = Fintype.card (Fin (Fintype.card p)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard.symm
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b : OrthonormalBasis (Fin (Fintype.card p)) ℝ (EuclideanSpace ℝ p) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  have hb_apply : ∀ k, b k = v k := fun k ↦ by simp [b, hb0]
  have heig : ∀ k : Fin (Fintype.card p),
      (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) (b k) =
        (Real.sin (principalAngle X Y k.rev) ^ 2) • b k := by
    intro k
    rw [hb_apply, LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, ← mul_toEuclideanLin_apply, hBtB,
      sin_sq_principalAngle hX hY k.rev]
    have hVtv : Vᵀ *ᵥ (fun l ↦ V l k.rev) = Pi.single k.rev 1 := by
      ext m
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hVtV m) k.rev
    have hdiag : Matrix.diagonal (fun m ↦ 1 - σ m ^ 2) *ᵥ Pi.single k.rev (1 : ℝ) =
        (1 - σ k.rev ^ 2) • Pi.single k.rev 1 := by
      ext m; rw [Matrix.mulVec_diagonal]
      by_cases hmk : m = k.rev
      · subst hmk; simp
      · simp [Pi.single_eq_of_ne hmk]
    ext l
    change ((V * Matrix.diagonal (fun m ↦ 1 - σ m ^ 2) * Vᵀ) *ᵥ (fun m ↦ V m k.rev)) l =
      (1 - σ k.rev ^ 2) * V l k.rev
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVtv, hdiag, Matrix.mulVec_smul,
      Matrix.mulVec_single]
    simp
  have hsin_nn : ∀ k : Fin (Fintype.card p), 0 ≤ Real.sin (principalAngle X Y k.rev) := fun k ↦
    Real.sin_nonneg_of_nonneg_of_le_pi (principalAngle_nonneg X Y k.rev)
      ((principalAngle_le_pi_div_two X Y k.rev).trans (by linarith [Real.pi_pos]))
  have hanti : Antitone (fun k : Fin (Fintype.card p) ↦
      Real.sin (principalAngle X Y k.rev) ^ 2) := by
    intro k₁ k₂ hk
    have hrev : (k₂.rev : ℕ) ≤ k₁.rev := Fin.rev_le_rev.mpr hk
    exact pow_le_pow_left₀ (hsin_nn k₂)
      (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [principalAngle_nonneg X Y k₂.rev, Real.pi_pos])
        (principalAngle_le_pi_div_two X Y k₁.rev) (principalAngle_monotone X Y hrev)) 2
  have hsq : B.singularValue i ^ 2 = Real.sin (principalAngle X Y i.rev) ^ 2 :=
    B.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti heig i
  exact (sq_eq_sq₀ (B.singularValue_nonneg i) (hsin_nn i)).mp hsq

/-- Dimension-intersection vanishing: if `i < 2 |p| - |n|`, the `i`-th principal angle of any
Stiefel pair `X, Y ∈ stiefelMatrixSet n p` is forced to be `0`. -/
theorem principalAngle_eq_zero_of_lt_two_mul_card_sub {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) {i : ℕ}
    (hi : i < 2 * Fintype.card p - Fintype.card n) :
    principalAngle X Y i = 0 := by
  classical
  have hip : i < Fintype.card p := by have := hX.card_le; omega
  let j : Fin (Fintype.card p) := ⟨i, hip⟩
  have hrank : (orthonormalComplProjMat X * Y).rank ≤ Fintype.card n - Fintype.card p := by
    obtain ⟨X_perp, hXp, _, hsum⟩ := exists_isOrthonormalCols_compl_of_fintype hX
    have hcompl : orthonormalComplProjMat X = X_perp * X_perpᵀ := by
      rw [orthonormalComplProjMat_def, eq_sub_of_add_eq' hsum]
    calc
      (orthonormalComplProjMat X * Y).rank
          = (X_perp * (X_perpᵀ * Y)).rank := by rw [hcompl, Matrix.mul_assoc]
      _ ≤ X_perp.rank := Matrix.rank_mul_le_left _ _
      _ = Fintype.card n - Fintype.card p := by rw [hXp.rank_eq_card, Fintype.card_fin]
  have hjrev : (orthonormalComplProjMat X * Y).rank ≤ (j.rev : ℕ) := by
    have hrev_val : (j.rev : ℕ) = Fintype.card p - (i + 1) := Fin.val_rev j
    have hcard := hX.card_le
    omega
  have hsin0 : Real.sin (principalAngle X Y i) = 0 := by
    have hsv := singularValue_orthonormalComplProjMat_mul hX hY j.rev
    rw [Fin.rev_rev] at hsv
    simpa only [j] using hsv.symm.trans (singularValue_eq_zero_of_rank_le hjrev)
  by_contra hne
  have hpos : 0 < principalAngle X Y i :=
    lt_of_le_of_ne (principalAngle_nonneg X Y i) (Ne.symm hne)
  have hlt : principalAngle X Y i < Real.pi :=
    lt_of_le_of_lt (principalAngle_le_pi_div_two X Y i) (by linarith [Real.pi_pos])
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin0

/-- The spectral norm of the Grassmann projector difference `X * Xᵀ - Y * Yᵀ` of a Stiefel pair on
a nonempty column index type equals the sine of the largest principal angle. -/
theorem spectralNorm_grassmannProjDiff_eq_sin_principalAngle [DecidableEq n] [Nonempty p]
    {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    spectralNorm (grassmannProjDiff X Y) =
      Real.sin (principalAngle X Y (Fintype.card p - 1)) := by
  let LX := LinearMap.range X.toEuclideanLin
  let LY := LinearMap.range Y.toEuclideanLin
  have hfin : Module.finrank ℝ LY = Module.finrank ℝ LX := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hY.rank_eq_card, hX.rank_eq_card]
  have hgap : spectralNorm (grassmannProjDiff X Y) =
      spectralNorm (orthonormalComplProjMat X * Y) := by
    rw [grassmannProjDiff_def, spectralNorm_def, map_sub, map_sub,
      hX.toEuclideanLin_mul_transpose_eq_starProjection,
      hY.toEuclideanLin_mul_transpose_eq_starProjection, ← Submodule.projectionGap_def,
      Submodule.projectionGap_comm,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq LY LX hfin,
      Submodule.directedProjectionGap_def,
      show LXᗮ.starProjection ∘L LY.starProjection =
        LinearMap.toContinuousLinearMap ((1 - X * Xᵀ) * (Y * Yᵀ)).toEuclideanLin by
        rw [← hX.toEuclideanLin_one_sub_mul_transpose_eq_starProjection,
          ← hY.toEuclideanLin_mul_transpose_eq_starProjection]
        exact ContinuousLinearMap.ext fun x ↦ (mul_toEuclideanLin_apply _ _ x).symm,
      ← spectralNorm_def, ← orthonormalComplProjMat_def, ← Matrix.mul_assoc,
      hY.spectralNorm_mul_transpose_right]
  let i₀ : Fin (Fintype.card p) := ⟨0, Fintype.card_pos⟩
  have hi₀_rev : (i₀.rev : ℕ) = Fintype.card p - 1 := by simp [i₀, Fin.val_rev]
  rw [hgap, ← singularValue_zero_eq_spectralNorm,
    show (0 : ℕ) = (i₀ : ℕ) from rfl, singularValue_orthonormalComplProjMat_mul hX hY i₀,
    hi₀_rev]

/-- `Fin k` specialization of `Matrix.spectralNorm_grassmannProjDiff_eq_sin_principalAngle` for
`0 < k`. -/
theorem spectralNorm_grassmannProjDiff_fin_eq_sin_principalAngle [DecidableEq n] {k : ℕ}
    (hk : 0 < k) {X Y : Matrix n (Fin k) ℝ} (hX : X ∈ stiefelMatrixSet n (Fin k))
    (hY : Y ∈ stiefelMatrixSet n (Fin k)) :
    spectralNorm (grassmannProjDiff X Y) = Real.sin (principalAngle X Y (k - 1)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [Fintype.card_fin] using spectralNorm_grassmannProjDiff_eq_sin_principalAngle hX hY

end PrincipalAngles

/-! ### 2. Grassmann Geodesic Distance, Chordal Equivalence, and Mirsky Inequality -/

section GeodesicDistanceAndMirsky

section GeodesicDistance

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- Squared Grassmann geodesic distance `∑_{i < |p|} θᵢ(X, Y)²`. -/
@[expose] noncomputable def grassmannGeodesicDistSq (X Y : Matrix n p ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card p), principalAngle X Y i ^ 2

/-- Definitional expansion of `Matrix.grassmannGeodesicDistSq`. -/
theorem grassmannGeodesicDistSq_def (X Y : Matrix n p ℝ) :
    grassmannGeodesicDistSq X Y = ∑ i : Fin (Fintype.card p), principalAngle X Y i ^ 2 := rfl

/-- Grassmann geodesic distance `(∑_{i < |p|} θᵢ(X, Y)²)^{1/2}`. -/
@[expose] noncomputable def grassmannGeodesicDist (X Y : Matrix n p ℝ) : ℝ :=
  Real.sqrt (grassmannGeodesicDistSq X Y)

/-- Definitional expansion of `Matrix.grassmannGeodesicDist`. -/
theorem grassmannGeodesicDist_def (X Y : Matrix n p ℝ) :
    grassmannGeodesicDist X Y = Real.sqrt (grassmannGeodesicDistSq X Y) := rfl

@[simp, grind =] theorem grassmannGeodesicDistSq_fin {k : ℕ} (X Y : Matrix n (Fin k) ℝ) :
    grassmannGeodesicDistSq X Y = ∑ i : Fin k, principalAngle X Y i ^ 2 :=
  Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl

/-- Nonnegativity of `Matrix.grassmannGeodesicDistSq`. -/
theorem grassmannGeodesicDistSq_nonneg (X Y : Matrix n p ℝ) : 0 ≤ grassmannGeodesicDistSq X Y :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (principalAngle X Y i)

/-- Nonnegativity of `Matrix.grassmannGeodesicDist`. -/
theorem grassmannGeodesicDist_nonneg (X Y : Matrix n p ℝ) : 0 ≤ grassmannGeodesicDist X Y :=
  Real.sqrt_nonneg _

@[simp] theorem sq_grassmannGeodesicDist (X Y : Matrix n p ℝ) :
    grassmannGeodesicDist X Y ^ 2 = grassmannGeodesicDistSq X Y :=
  Real.sq_sqrt (grassmannGeodesicDistSq_nonneg X Y)

/-- Symmetry of `Matrix.grassmannGeodesicDistSq`. -/
theorem grassmannGeodesicDistSq_comm (X Y : Matrix n p ℝ) :
    grassmannGeodesicDistSq X Y = grassmannGeodesicDistSq Y X :=
  Finset.sum_congr rfl fun i _ ↦ by rw [principalAngle_comm]

/-- Symmetry of `Matrix.grassmannGeodesicDist`. -/
theorem grassmannGeodesicDist_comm (X Y : Matrix n p ℝ) :
    grassmannGeodesicDist X Y = grassmannGeodesicDist Y X :=
  congrArg Real.sqrt (grassmannGeodesicDistSq_comm X Y)

@[simp] theorem grassmannGeodesicDistSq_self_of_mem_stiefelMatrixSet {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : grassmannGeodesicDistSq X X = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [principalAngle_self_of_lt hX i.isLt, sq, mul_zero]

@[simp] theorem grassmannGeodesicDist_self_of_mem_stiefelMatrixSet {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : grassmannGeodesicDist X X = 0 := by
  rw [grassmannGeodesicDist_def, grassmannGeodesicDistSq_self_of_mem_stiefelMatrixSet hX,
    Real.sqrt_zero]

/-- Right-multiplying `Y` by an orthogonal matrix `Q` preserves `Matrix.grassmannGeodesicDistSq`. -/
theorem grassmannGeodesicDistSq_mul_orthogonal_right (X Y : Matrix n p ℝ) {Q : Matrix p p ℝ}
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    grassmannGeodesicDistSq X (Y * Q) = grassmannGeodesicDistSq X Y :=
  Finset.sum_congr rfl fun i _ ↦ by rw [principalAngle_mul_orthogonal_right X Y hQtQ hQQt i]

/-- Right-multiplying `Y` by an orthogonal matrix `Q` preserves `Matrix.grassmannGeodesicDist`. -/
theorem grassmannGeodesicDist_mul_orthogonal_right (X Y : Matrix n p ℝ) {Q : Matrix p p ℝ}
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    grassmannGeodesicDist X (Y * Q) = grassmannGeodesicDist X Y :=
  congrArg Real.sqrt (grassmannGeodesicDistSq_mul_orthogonal_right X Y hQtQ hQQt)

/-- Independent right-multiplications by `Q₁, Q₂ ∈ O(p)` preserve
`Matrix.grassmannGeodesicDistSq`. -/
theorem grassmannGeodesicDistSq_mul_orthogonal_left_right (X Y : Matrix n p ℝ)
    {Q₁ Q₂ : Matrix p p ℝ} (hQ₁ : Q₁ ∈ orthogonalGroup p ℝ) (hQ₂ : Q₂ ∈ orthogonalGroup p ℝ) :
    grassmannGeodesicDistSq (X * Q₁) (Y * Q₂) = grassmannGeodesicDistSq X Y :=
  Finset.sum_congr rfl fun i _ ↦ by rw [principalAngle_mul_orthogonal_left_right X Y hQ₁ hQ₂ i]

/-- Independent right-multiplications by `Q₁, Q₂ ∈ O(p)` preserve
`Matrix.grassmannGeodesicDist`. -/
theorem grassmannGeodesicDist_mul_orthogonal_left_right (X Y : Matrix n p ℝ)
    {Q₁ Q₂ : Matrix p p ℝ} (hQ₁ : Q₁ ∈ orthogonalGroup p ℝ) (hQ₂ : Q₂ ∈ orthogonalGroup p ℝ) :
    grassmannGeodesicDist (X * Q₁) (Y * Q₂) = grassmannGeodesicDist X Y :=
  congrArg Real.sqrt (grassmannGeodesicDistSq_mul_orthogonal_left_right X Y hQ₁ hQ₂)

/-- Projector invariance of `Matrix.grassmannGeodesicDistSq` on `Matrix.stiefelMatrixSet`. -/
theorem grassmannGeodesicDistSq_eq_of_orthonormalProjMat_eq {X₁ X₂ Y₁ Y₂ : Matrix n p ℝ}
    (hX₁ : X₁ ∈ stiefelMatrixSet n p) (hX₂ : X₂ ∈ stiefelMatrixSet n p)
    (hY₁ : Y₁ ∈ stiefelMatrixSet n p) (hY₂ : Y₂ ∈ stiefelMatrixSet n p)
    (hPX : orthonormalProjMat X₁ = orthonormalProjMat X₂)
    (hPY : orthonormalProjMat Y₁ = orthonormalProjMat Y₂) :
    grassmannGeodesicDistSq X₁ Y₁ = grassmannGeodesicDistSq X₂ Y₂ :=
  Finset.sum_congr rfl fun i _ ↦
    by rw [principalAngle_eq_of_orthonormalProjMat_eq hX₁ hX₂ hY₁ hY₂ hPX hPY i]

/-- Projector invariance of `Matrix.grassmannGeodesicDist` on `Matrix.stiefelMatrixSet`. -/
theorem grassmannGeodesicDist_eq_of_orthonormalProjMat_eq {X₁ X₂ Y₁ Y₂ : Matrix n p ℝ}
    (hX₁ : X₁ ∈ stiefelMatrixSet n p) (hX₂ : X₂ ∈ stiefelMatrixSet n p)
    (hY₁ : Y₁ ∈ stiefelMatrixSet n p) (hY₂ : Y₂ ∈ stiefelMatrixSet n p)
    (hPX : orthonormalProjMat X₁ = orthonormalProjMat X₂)
    (hPY : orthonormalProjMat Y₁ = orthonormalProjMat Y₂) :
    grassmannGeodesicDist X₁ Y₁ = grassmannGeodesicDist X₂ Y₂ :=
  congrArg Real.sqrt (grassmannGeodesicDistSq_eq_of_orthonormalProjMat_eq hX₁ hX₂ hY₁ hY₂ hPX hPY)

/-- Every principal angle at index `i < |p|` is bounded above by `Matrix.grassmannGeodesicDist`. -/
theorem principalAngle_le_grassmannGeodesicDist (X Y : Matrix n p ℝ) {i : ℕ}
    (hi : i < Fintype.card p) : principalAngle X Y i ≤ grassmannGeodesicDist X Y := by
  let j : Fin (Fintype.card p) := ⟨i, hi⟩
  have hle : principalAngle X Y j ^ 2 ≤ grassmannGeodesicDistSq X Y := by
    rw [grassmannGeodesicDistSq_def]
    exact Finset.single_le_sum (f := fun k : Fin (Fintype.card p) ↦ principalAngle X Y k ^ 2)
      (fun k _ ↦ sq_nonneg (principalAngle X Y k)) (Finset.mem_univ j)
  refine (sq_le_sq₀ (principalAngle_nonneg X Y i) (grassmannGeodesicDist_nonneg X Y)).mp ?_
  rw [sq_grassmannGeodesicDist]
  exact hle

/-- `Matrix.grassmannGeodesicDist X Y` is at most `√|p|` times `principalAngle X Y (|p| - 1)`
(and vanishes when `p` is empty). -/
theorem grassmannGeodesicDist_le_sqrt_card_mul_principalAngle_last
    (X Y : Matrix n p ℝ) :
    grassmannGeodesicDist X Y ≤
      Real.sqrt (Fintype.card p) * principalAngle X Y (Fintype.card p - 1) := by
  have hsq : grassmannGeodesicDistSq X Y ≤
      (Fintype.card p : ℝ) * principalAngle X Y (Fintype.card p - 1) ^ 2 := by
    calc
      grassmannGeodesicDistSq X Y
          ≤ ∑ _ : Fin (Fintype.card p), principalAngle X Y (Fintype.card p - 1) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (principalAngle_nonneg X Y i)
              (principalAngle_monotone X Y (by have := i.isLt; omega)) 2
      _ = (Fintype.card p : ℝ) * principalAngle X Y (Fintype.card p - 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (sq_le_sq₀ (grassmannGeodesicDist_nonneg X Y)
    (mul_nonneg (Real.sqrt_nonneg _) (principalAngle_nonneg X Y _))).mp ?_
  rw [sq_grassmannGeodesicDist, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsq

/-- `Fin k` specialization of
`Matrix.grassmannGeodesicDist_le_sqrt_card_mul_principalAngle_last`. -/
theorem grassmannGeodesicDist_fin_le_sqrt_mul_principalAngle_last {k : ℕ}
    (X Y : Matrix n (Fin k) ℝ) :
    grassmannGeodesicDist X Y ≤ Real.sqrt k * principalAngle X Y (k - 1) := by
  simpa only [Fintype.card_fin] using
    grassmannGeodesicDist_le_sqrt_card_mul_principalAngle_last X Y

/-- Jordan lower bound `(4 / π²) dist_Gr(X, Y)² ≤ ∑_{i < |p|} sin² θᵢ(X, Y)`. -/
theorem four_div_pi_sq_mul_grassmannGeodesicDistSq_le_sum_sin_sq (X Y : Matrix n p ℝ) :
    (4 / Real.pi ^ 2) * grassmannGeodesicDistSq X Y ≤
      ∑ i : Fin (Fintype.card p), Real.sin (principalAngle X Y i) ^ 2 := by
  rw [grassmannGeodesicDistSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hθ0 : 0 ≤ principalAngle X Y i := principalAngle_nonneg X Y i
  have hjordan : 2 / Real.pi * principalAngle X Y i ≤ Real.sin (principalAngle X Y i) :=
    Real.mul_le_sin hθ0 (principalAngle_le_pi_div_two X Y i)
  calc
    (4 / Real.pi ^ 2) * principalAngle X Y i ^ 2
        = (2 / Real.pi * principalAngle X Y i) ^ 2 := by ring
    _ ≤ Real.sin (principalAngle X Y i) ^ 2 := pow_le_pow_left₀ (by positivity) hjordan 2

/-- Elementary upper bound `∑_{i < |p|} sin² θᵢ(X, Y) ≤ dist_Gr(X, Y)²`. -/
theorem sum_sin_sq_le_grassmannGeodesicDistSq (X Y : Matrix n p ℝ) :
    ∑ i : Fin (Fintype.card p), Real.sin (principalAngle X Y i) ^ 2 ≤
      grassmannGeodesicDistSq X Y := by
  rw [grassmannGeodesicDistSq_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsin_nn : 0 ≤ Real.sin (principalAngle X Y i) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (principalAngle_nonneg X Y i)
      ((principalAngle_le_pi_div_two X Y i).trans (by linarith [Real.pi_pos]))
  exact pow_le_pow_left₀ hsin_nn (Real.sin_le (principalAngle_nonneg X Y i)) 2

open scoped Matrix.Norms.Frobenius in
/-- Lower chordal–geodesic bound `(8 / π²) dist_Gr(X, Y)² ≤ dist_chord(X, Y)²` on
`Matrix.stiefelMatrixSet`. -/
theorem eight_div_pi_sq_mul_grassmannGeodesicDistSq_le_grassmannChordalDistSq
    {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    (8 / Real.pi ^ 2) * grassmannGeodesicDistSq X Y ≤ grassmannChordalDistSq X Y := by
  have h1 := four_div_pi_sq_mul_grassmannGeodesicDistSq_le_sum_sin_sq X Y
  rw [sum_sin_sq_principalAngle_eq_half_grassmannChordalDistSq hX hY] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_two : (0 : ℝ) ≤ 2)
  exact (le_of_eq (by ring)).trans (h2.trans_eq (by ring))

open scoped Matrix.Norms.Frobenius in
/-- Upper chordal–geodesic bound `dist_chord(X, Y)² ≤ 2 dist_Gr(X, Y)²` on
`Matrix.stiefelMatrixSet`. -/
theorem grassmannChordalDistSq_le_two_mul_grassmannGeodesicDistSq
    {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannChordalDistSq X Y ≤ 2 * grassmannGeodesicDistSq X Y := by
  have h1 := sum_sin_sq_le_grassmannGeodesicDistSq X Y
  rw [sum_sin_sq_principalAngle_eq_half_grassmannChordalDistSq hX hY] at h1
  linarith

open scoped Matrix.Norms.Frobenius in
/-- On `Matrix.stiefelMatrixSet`, `Matrix.grassmannGeodesicDistSq X Y` vanishes if and only if `X`
and `Y` have the same orthogonal projector. -/
theorem grassmannGeodesicDistSq_eq_zero_iff {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannGeodesicDistSq X Y = 0 ↔ orthonormalProjMat X = orthonormalProjMat Y := by
  refine ⟨fun h0 ↦ ?_, fun hP ↦ ?_⟩
  · have hle := grassmannChordalDistSq_le_two_mul_grassmannGeodesicDistSq hX hY
    rw [h0, mul_zero] at hle
    exact (grassmannChordalDistSq_eq_zero_iff X Y).mp
      (le_antisymm hle (grassmannChordalDistSq_nonneg X Y))
  · rw [grassmannGeodesicDistSq_eq_of_orthonormalProjMat_eq hX hY hY hY hP rfl,
      grassmannGeodesicDistSq_self_of_mem_stiefelMatrixSet hY]

/-- On `Matrix.stiefelMatrixSet`, `Matrix.grassmannGeodesicDist X Y` vanishes if and only if `X`
and `Y` have the same orthogonal projector. -/
theorem grassmannGeodesicDist_eq_zero_iff {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannGeodesicDist X Y = 0 ↔ orthonormalProjMat X = orthonormalProjMat Y := by
  rw [← grassmannGeodesicDistSq_eq_zero_iff hX hY]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [grassmannGeodesicDist_def, h, Real.sqrt_zero]⟩
  rw [← sq_grassmannGeodesicDist X Y, h, sq, mul_zero]

end GeodesicDistance

section MirskyPerturbation

open scoped Matrix.Norms.Frobenius

/-- Orthogonal-complement Pythagorean Frobenius decomposition
`‖orthonormalProjMat X * M‖² + ‖orthonormalComplProjMat X * M‖² = ‖M‖²` for
`X ∈ stiefelMatrixSet n p`. -/
theorem norm_orthonormalProjMat_mul_sq_add_compl_eq {n p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (M : Matrix n q ℝ) :
    ‖orthonormalProjMat X * M‖ ^ 2 + ‖orthonormalComplProjMat X * M‖ ^ 2 = ‖M‖ ^ 2 := by
  have hsum : orthonormalProjMat X * M + orthonormalComplProjMat X * M = M := by
    rw [← Matrix.add_mul, orthonormalProjMat_add_compl, Matrix.one_mul]
  have horth : ⟪orthonormalProjMat X * M, orthonormalComplProjMat X * M⟫_ℝ = 0 := by
    have h1 : ⟪orthonormalProjMat X * M, orthonormalComplProjMat X * M⟫_ℝ =
        ((orthonormalProjMat X * M)ᵀ * (orthonormalComplProjMat X * M)).trace := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        frobenius_inner_eq_trace_conjTranspose_mul
          (orthonormalProjMat X * M) (orthonormalComplProjMat X * M)
    rw [h1, transpose_mul, orthonormalProjMat_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (orthonormalProjMat X) (orthonormalComplProjMat X),
      orthonormalProjMat_mul_compl hX, Matrix.zero_mul, Matrix.mul_zero, trace_zero]
  conv_rhs => rw [← hsum]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- **Mirsky's principal-angle perturbation inequality**: for any Stiefel matrices
`X, U, U' ∈ stiefelMatrixSet (Fin d) (Fin k)` and orthogonal matrix `Q ∈ O(k)`,
`∑_{i < k} 4 sin²((θᵢ(X, U) - θᵢ(X, U')) / 2) ≤ ‖U - U' Q‖_F²`. -/
theorem sum_four_mul_sin_half_sub_principalAngle_sq_le {d k : ℕ}
    {X U U' : Matrix (Fin d) (Fin k) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin d) (Fin k))
    (hU : U ∈ stiefelMatrixSet (Fin d) (Fin k))
    (hU' : U' ∈ stiefelMatrixSet (Fin d) (Fin k))
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    ∑ i : Fin k, 4 * Real.sin ((principalAngle X U i - principalAngle X U' i) / 2) ^ 2 ≤
      ‖U - U' * Q‖ ^ 2 := by
  let V : Matrix (Fin d) (Fin k) ℝ := U' * Q
  have hV : V ∈ stiefelMatrixSet (Fin d) (Fin k) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    calc
      (U' * Q)ᵀ * (U' * Q) = Qᵀ * (U'ᵀ * U') * Q := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [isOrthonormalCols_iff.mp hU', Matrix.mul_one, hQtQ]
  have hθV : ∀ i : ℕ, principalAngle X V i = principalAngle X U' i :=
    principalAngle_mul_orthogonal_right X U' hQtQ hQQt
  have hkd : k ≤ d := by simpa only [Fintype.card_fin] using hX.card_le
  have hmin : min d k = k := min_eq_right hkd
  let D₁ := canonicalThinSVD (orthonormalProjMat X * U)
  let D₂ := canonicalThinSVD (orthonormalProjMat X * V)
  have hD₁ : D₁.IsOrderedThinSVD (orthonormalProjMat X * U) := isOrderedThinSVD_canonicalThinSVD _
  have hD₂ : D₂.IsOrderedThinSVD (orthonormalProjMat X * V) := isOrderedThinSVD_canonicalThinSVD _
  have hcos_le : ∑ i : Fin k, (Real.cos (principalAngle X U i) -
        Real.cos (principalAngle X U' i)) ^ 2 ≤ ‖orthonormalProjMat X * (U - V)‖ ^ 2 := by
    have hmir := hD₁.sum_sq_sub_le_sum_sq_entries hD₂
    have hLHS : ∑ j : Fin (min d k), (D₁.s j - D₂.s j) ^ 2 =
        ∑ i : Fin k, (Real.cos (principalAngle X U i) - Real.cos (principalAngle X U' i)) ^ 2 := by
      refine Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ ?_
      rw [hD₁.singularValues_eq j, hD₂.singularValues_eq j, ← singularValue_def,
        ← singularValue_def, singularValue_orthonormalProjMat_mul hX,
        singularValue_orthonormalProjMat_mul hX, ← cos_principalAngle hX hU,
        ← cos_principalAngle hX hV, hθV]; rfl
    have hRHS : (∑ r : Fin d, ∑ c : Fin k,
        ((orthonormalProjMat X * U) r c - (orthonormalProjMat X * V) r c) ^ 2) =
        ‖orthonormalProjMat X * (U - V)‖ ^ 2 := by
      rw [Matrix.mul_sub, frobenius_norm_sq_eq_sum_entries]; rfl
    rwa [hLHS, hRHS] at hmir
  let E₁ := canonicalThinSVD (orthonormalComplProjMat X * U)
  let E₂ := canonicalThinSVD (orthonormalComplProjMat X * V)
  have hE₁ : E₁.IsOrderedThinSVD (orthonormalComplProjMat X * U) :=
    isOrderedThinSVD_canonicalThinSVD _
  have hE₂ : E₂.IsOrderedThinSVD (orthonormalComplProjMat X * V) :=
    isOrderedThinSVD_canonicalThinSVD _
  have hsin_le : ∑ i : Fin k, (Real.sin (principalAngle X U i) -
        Real.sin (principalAngle X U' i)) ^ 2 ≤ ‖orthonormalComplProjMat X * (U - V)‖ ^ 2 := by
    have hmir := hE₁.sum_sq_sub_le_sum_sq_entries hE₂
    have hLHS : ∑ j : Fin (min d k), (E₁.s j - E₂.s j) ^ 2 =
        ∑ i : Fin k, (Real.sin (principalAngle X U i) - Real.sin (principalAngle X U' i)) ^ 2 := by
      have h1 : ∑ j : Fin (min d k), (E₁.s j - E₂.s j) ^ 2 =
          ∑ i : Fin k, (Real.sin (principalAngle X U i.rev) -
            Real.sin (principalAngle X U' i.rev)) ^ 2 := by
        refine Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ ?_
        let i' : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm (finCongr hmin j)
        have hi' : (i' : ℕ) = (j : ℕ) := rfl
        have hrev : (i'.rev : ℕ) = ((finCongr hmin j).rev : ℕ) := by simp [i', Fin.val_rev]
        rw [hE₁.singularValues_eq j, hE₂.singularValues_eq j, ← singularValue_def,
          ← singularValue_def, hi'.symm, singularValue_orthonormalComplProjMat_mul hX hU i',
          singularValue_orthonormalComplProjMat_mul hX hV i', hrev, hθV]
      rw [h1]
      exact Equiv.sum_comp Fin.revPerm fun i ↦
        (Real.sin (principalAngle X U i) - Real.sin (principalAngle X U' i)) ^ 2
    have hRHS : (∑ r : Fin d, ∑ c : Fin k,
        ((orthonormalComplProjMat X * U) r c - (orthonormalComplProjMat X * V) r c) ^ 2) =
        ‖orthonormalComplProjMat X * (U - V)‖ ^ 2 := by
      rw [Matrix.mul_sub, frobenius_norm_sq_eq_sum_entries]; rfl
    rwa [hLHS, hRHS] at hmir
  have htrig : ∑ i : Fin k, 4 * Real.sin ((principalAngle X U i - principalAngle X U' i) / 2) ^ 2 =
      ∑ i : Fin k, (Real.cos (principalAngle X U i) - Real.cos (principalAngle X U' i)) ^ 2 +
        ∑ i : Fin k, (Real.sin (principalAngle X U i) - Real.sin (principalAngle X U' i)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (cos_sub_sq_add_sin_sub_sq _ _).symm
  rw [htrig, ← norm_orthonormalProjMat_mul_sq_add_compl_eq hX (U - V)]
  exact add_le_add hcos_le hsin_le

/-- Angular corollary of Mirsky's perturbation bound:
`∑_{i < k} (θᵢ(X, U) - θᵢ(X, U'))² ≤ (π² / 4) ‖U - U' Q‖_F²`. -/
theorem sum_principalAngle_sub_sq_le_pi_sq_div_four_mul_norm_sub_sq {d k : ℕ}
    {X U U' : Matrix (Fin d) (Fin k) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin d) (Fin k))
    (hU : U ∈ stiefelMatrixSet (Fin d) (Fin k))
    (hU' : U' ∈ stiefelMatrixSet (Fin d) (Fin k))
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    ∑ i : Fin k, (principalAngle X U i - principalAngle X U' i) ^ 2 ≤
      (Real.pi ^ 2 / 4) * ‖U - U' * Q‖ ^ 2 := by
  have hmir := sum_four_mul_sin_half_sub_principalAngle_sq_le hX hU hU' hQtQ hQQt
  have hsum : ∑ i : Fin k, (4 / Real.pi ^ 2) * (principalAngle X U i - principalAngle X U' i) ^ 2 ≤
      ∑ i : Fin k, 4 * Real.sin ((principalAngle X U i - principalAngle X U' i) / 2) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let δ : ℝ := |principalAngle X U i - principalAngle X U' i| / 2
    have hδ0 : 0 ≤ δ := by positivity
    have hδpi : δ ≤ Real.pi / 2 := by
      have h1 := principalAngle_nonneg X U i; have h2 := principalAngle_le_pi_div_two X U i
      have h3 := principalAngle_nonneg X U' i; have h4 := principalAngle_le_pi_div_two X U' i
      dsimp only [δ]; rw [div_le_div_iff_of_pos_right two_pos, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hjordan : 2 / Real.pi * δ ≤ Real.sin δ := Real.mul_le_sin hδ0 hδpi
    have hsin_eq : Real.sin δ ^ 2 =
        Real.sin ((principalAngle X U i - principalAngle X U' i) / 2) ^ 2 := by
      rcases abs_cases (principalAngle X U i - principalAngle X U' i) with ⟨h, _⟩ | ⟨h, _⟩
      · dsimp only [δ]; rw [h]
      · dsimp only [δ]; rw [h, neg_div, Real.sin_neg, neg_sq]
    have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
    rw [hsin_eq] at hsq
    have h4 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
    refine le_trans (le_of_eq ?_) h4
    dsimp only [δ]
    have habs : |principalAngle X U i - principalAngle X U' i| ^ 2 =
        (principalAngle X U i - principalAngle X U' i) ^ 2 := sq_abs _
    calc
      (4 / Real.pi ^ 2) * (principalAngle X U i - principalAngle X U' i) ^ 2
          = (4 / Real.pi ^ 2) * |principalAngle X U i - principalAngle X U' i| ^ 2 := by rw [habs]
      _ = 4 * (2 / Real.pi * (|principalAngle X U i - principalAngle X U' i| / 2)) ^ 2 := by ring
  rw [← Finset.mul_sum] at hsum
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans hmir)
    (div_nonneg hpi.le (by norm_num : (0 : ℝ) ≤ 4))
  refine le_trans (le_of_eq ?_) hmul
  field_simp [hpi.ne']

/-- Frobenius alignment Lipschitz bound for Grassmann geodesic distance:
`dist_Gr(U, U') ≤ (π / 2) ‖U - U' Q‖_F` for `U, U' ∈ stiefelMatrixSet (Fin d) (Fin k)` and
`Q ∈ O(k)`. -/
theorem grassmannGeodesicDist_le_pi_div_two_mul_norm_sub_mul_orthogonal {d k : ℕ}
    {U U' : Matrix (Fin d) (Fin k) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin d) (Fin k))
    (hU' : U' ∈ stiefelMatrixSet (Fin d) (Fin k))
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    grassmannGeodesicDist U U' ≤ (Real.pi / 2) * ‖U - U' * Q‖ := by
  have h1 := sum_principalAngle_sub_sq_le_pi_sq_div_four_mul_norm_sub_sq hU' hU hU' hQtQ hQQt
  have hLHS : ∑ i : Fin k, (principalAngle U' U i - principalAngle U' U' i) ^ 2 =
      grassmannGeodesicDistSq U U' := by
    rw [grassmannGeodesicDistSq_comm, grassmannGeodesicDistSq_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [principalAngle_self_of_lt hU' (by simpa only [Fintype.card_fin] using i.isLt), sub_zero]
  rw [hLHS] at h1
  refine (sq_le_sq₀ (grassmannGeodesicDist_nonneg U U')
    (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_
  rw [sq_grassmannGeodesicDist]
  exact h1.trans_eq (by ring)

end MirskyPerturbation

end GeodesicDistanceAndMirsky

end

end Matrix

@[expose] public section

namespace Matrix

/-! ### 3. Two-Regime CS Decomposition and Grassmann Geodesic Frame -/

section CSDecompositionAndGeodesicFrame

private lemma singularValue_le_one_of_gram_add_eq_one {k m : ℕ}
    {Z₁ : Matrix (Fin k) (Fin k) ℝ} {Z₂ : Matrix (Fin m) (Fin k) ℝ}
    (hGram : Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1) (i : ℕ) :
    Z₁.singularValue i ≤ 1 := by
  have hspec : spectralNorm Z₁ ≤ 1 := (spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hsum : ‖Z₁.toEuclideanLin x‖ ^ 2 + ‖Z₂.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, inner_toEuclideanLin_left,
        ← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply, ← inner_add_right,
        ← LinearMap.add_apply, ← map_add, hGram,
        show (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x = x by
          ext j; exact congrFun (Matrix.one_mulVec x.ofLp) j]
    nlinarith [sq_nonneg ‖Z₂.toEuclideanLin x‖]
  exact (Z₁.singularValue_antitone (Nat.zero_le i)).trans
    ((singularValue_zero_eq_spectralNorm Z₁).trans_le hspec)

private lemma gram_mul_right_svd_eq_diag_sin_sq {k m : ℕ}
    {Z₁ Q₁ R : Matrix (Fin k) (Fin k) ℝ} {Z₂ : Matrix (Fin m) (Fin k) ℝ}
    (hQ₁t : Q₁ᵀ * Q₁ = 1) (hRt : Rᵀ * R = 1)
    (hZ₁ : Z₁ = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Z₁.singularValue i) * Rᵀ)
    (hGram : Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1) :
    (Z₂ * R)ᵀ * (Z₂ * R) =
      Matrix.diagonal (fun i : Fin k ↦ Real.sin (Real.arccos (Z₁.singularValue i)) ^ 2) := by
  have hZ₂tZ₂ : Z₂ᵀ * Z₂ = 1 - Z₁ᵀ * Z₁ := eq_sub_of_add_eq' hGram
  have hZ₁R : Z₁ * R = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Z₁.singularValue i) := by
    conv_lhs => rw [hZ₁]
    rw [Matrix.mul_assoc, hRt, Matrix.mul_one]
  have hZ₁R_gram : (Z₁ * R)ᵀ * (Z₁ * R) =
      Matrix.diagonal (fun i : Fin k ↦ Z₁.singularValue i ^ 2) := by
    rw [hZ₁R, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul, diagonal_mul_diagonal]
    congr 1; ext i; exact (sq _).symm
  have hLHS : (Z₂ * R)ᵀ * (Z₂ * R) = 1 - (Z₁ * R)ᵀ * (Z₁ * R) := by
    calc
      (Z₂ * R)ᵀ * (Z₂ * R) = Rᵀ * (Z₂ᵀ * Z₂) * R := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * R - (Z₁ * R)ᵀ * (Z₁ * R) := by
        rw [hZ₂tZ₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 - (Z₁ * R)ᵀ * (Z₁ * R) := by rw [hRt]
  rw [hLHS, hZ₁R_gram]
  ext a b
  by_cases hab : a = b
  · subst hab
    have hle1 : Z₁.singularValue a ≤ 1 := singularValue_le_one_of_gram_add_eq_one hGram a
    have hcos : Real.cos (Real.arccos (Z₁.singularValue a)) = Z₁.singularValue a :=
      Real.cos_arccos (by linarith [Z₁.singularValue_nonneg a]) hle1
    simp [Real.sin_sq, hcos]
  · simp [hab]

private lemma col_eq_zero_of_gram_diag_zero {m p : ℕ} {W : Matrix (Fin m) (Fin p) ℝ}
    {d : Fin p → ℝ} (hW : Wᵀ * W = Matrix.diagonal d) {j : Fin p} (hd0 : d j = 0) (i : Fin m) :
    W i j = 0 := by
  have hsum : ∑ l : Fin m, W l j ^ 2 = 0 := by
    have hentry := congrFun (congrFun hW j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hd0, ← sq]
      using hentry
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (W l j)).mp hsum i (Finset.mem_univ i))

private lemma isOrthonormalCols_activeCols {m p : ℕ} {W : Matrix (Fin m) (Fin p) ℝ}
    {s : Fin p → ℝ} (hW : Wᵀ * W = Matrix.diagonal (fun j ↦ s j ^ 2)) :
    (Matrix.of fun (l : Fin m) (j : ↥(Finset.univ.filter fun j : Fin p ↦ 0 < s j)) ↦
      (s j.val)⁻¹ * W l j.val).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
  have hj₁_pos : 0 < s j₁ := (Finset.mem_filter.mp hj₁).2
  have hw_entry : ∑ l : Fin m, W l j₁ * W l j₂ = (Matrix.diagonal (fun j ↦ s j ^ 2)) j₁ j₂ := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hW j₁) j₂
  have hmul_sum : ∑ l : Fin m, ((s j₁)⁻¹ * W l j₁) * ((s j₂)⁻¹ * W l j₂) =
      (s j₁)⁻¹ * (s j₂)⁻¹ * ∑ l : Fin m, W l j₁ * W l j₂ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    Subtype.mk.injEq, hmul_sum, hw_entry]
  by_cases h12 : j₁ = j₂
  · subst h12; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    have hne : s j₁ ≠ 0 := hj₁_pos.ne'
    field_simp [hne]
  · simp [h12]

private lemma exists_orthogonal_mul_rect_of_gram_eq_diag_sq {m p : ℕ} (hpm : p ≤ m)
    (W : Matrix (Fin m) (Fin p) ℝ) (s : Fin p → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hW : Wᵀ * W = Matrix.diagonal (fun j ↦ s j ^ 2)) :
    ∃ Q₂ : Matrix (Fin m) (Fin m) ℝ,
      Q₂ᵀ * Q₂ = 1 ∧ Q₂ * Q₂ᵀ = 1 ∧
      W = Q₂ * Matrix.of (fun (r : Fin m) (j : Fin p) ↦ if r.val = j.val then s j else 0) := by
  let S_pos : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ 0 < s j
  let U_pos : Matrix (Fin m) S_pos ℝ := Matrix.of fun i j ↦ (s j.val)⁻¹ * W i j.val
  have hU_pos : U_pos.IsOrthonormalCols := isOrthonormalCols_activeCols hW
  obtain ⟨U_perp, hU_perp, horth, _⟩ := exists_isOrthonormalCols_compl_of_fintype hU_pos
  let T : Finset (Fin m) := S_pos.map ⟨Fin.castLE hpm, Fin.castLE_injective hpm⟩
  let e₁_inv : S_pos ≃ T :=
    { toFun := fun j ↦ ⟨Fin.castLE hpm j.val, Finset.mem_map_of_mem _ j.property⟩
      invFun := fun r ↦
        have hrp : r.val.val < p := by
          rcases Finset.mem_map.mp r.property with ⟨j, _, hjr⟩
          rw [← hjr]; exact j.isLt
        ⟨⟨r.val.val, hrp⟩, by
          rcases Finset.mem_map.mp r.property with ⟨j, hjS, hjr⟩
          have hj_eq : (⟨r.val.val, hrp⟩ : Fin p) = j := Fin.ext (congrArg Fin.val hjr).symm
          rwa [hj_eq]⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  let e₁ : T ≃ S_pos := e₁_inv.symm
  have hcard_compl : Fintype.card ↥(Tᶜ) = Fintype.card (Fin m) - Fintype.card S_pos := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_coe, Finset.card_map]
  let e₂ : ↥(Tᶜ) ≃ Fin (Fintype.card (Fin m) - Fintype.card S_pos) :=
    (Fintype.equivFin ↥(Tᶜ)).trans (finCongr hcard_compl)
  let Q₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i r ↦
    if hr : r ∈ T then U_pos i (e₁ ⟨r, hr⟩) else U_perp i (e₂ ⟨r, Finset.mem_compl.mpr hr⟩)
  have hQ₂t : Q₂ᵀ * Q₂ = 1 := by
    ext r₁ r₂
    by_cases hr₁ : r₁ ∈ T <;> by_cases hr₂ : r₂ ∈ T
    · have h := congrFun (congrFun (isOrthonormalCols_iff.mp hU_pos) (e₁ ⟨r₁, hr₁⟩))
        (e₁ ⟨r₂, hr₂⟩)
      simpa [Q₂, hr₁, hr₂, Matrix.mul_apply, Matrix.one_apply, e₁.injective.eq_iff,
        Subtype.ext_iff] using h
    · have hne : r₁ ≠ r₂ := fun h ↦ hr₂ (h ▸ hr₁)
      have h := congrFun (congrFun horth (e₁ ⟨r₁, hr₁⟩)) (e₂ ⟨r₂, Finset.mem_compl.mpr hr₂⟩)
      simpa [Q₂, hr₁, hr₂, hne, Matrix.mul_apply, Matrix.one_apply] using h
    · have hne : r₁ ≠ r₂ := fun h ↦ hr₁ (h.symm ▸ hr₂)
      have horth' : U_perpᵀ * U_pos = 0 := by
        simpa only [transpose_mul, transpose_transpose, transpose_zero] using
          congrArg transpose horth
      have h := congrFun (congrFun horth' (e₂ ⟨r₁, Finset.mem_compl.mpr hr₁⟩)) (e₁ ⟨r₂, hr₂⟩)
      simpa [Q₂, hr₁, hr₂, hne, Matrix.mul_apply, Matrix.one_apply] using h
    · have h := congrFun (congrFun (isOrthonormalCols_iff.mp hU_perp)
        (e₂ ⟨r₁, Finset.mem_compl.mpr hr₁⟩)) (e₂ ⟨r₂, Finset.mem_compl.mpr hr₂⟩)
      simpa [Q₂, hr₁, hr₂, Matrix.mul_apply, Matrix.one_apply, e₂.injective.eq_iff,
        Subtype.ext_iff] using h
  refine ⟨Q₂, hQ₂t, mul_eq_one_comm.mp hQ₂t, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.castLE hpm j)
    (fun r _ hne ↦ by
      have hval : r.val ≠ j.val := fun hv ↦ hne (Fin.ext hv)
      simp [hval])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Matrix.of_apply, Fin.val_castLE, ↓reduceIte]
  by_cases hj : 0 < s j
  · have hjS : j ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hrT : Fin.castLE hpm j ∈ T := Finset.mem_map_of_mem _ hjS
    have he₁ : e₁ ⟨Fin.castLE hpm j, hrT⟩ = ⟨j, hjS⟩ := e₁_inv.symm_apply_apply ⟨j, hjS⟩
    simp only [Q₂, Matrix.of_apply, hrT, ↓reduceDIte, he₁, U_pos]
    have hne : s j ≠ 0 := hj.ne'
    field_simp [hne]
  · have hs0 : s j = 0 := le_antisymm (not_lt.mp hj) (hs j)
    have hw0 : W i j = 0 := col_eq_zero_of_gram_diag_zero hW (by simp [hs0]) i
    rw [hs0, hw0, mul_zero]

/-- **CS decomposition (`k ≤ m` regime)**: if `Z₁ : Matrix (Fin k) (Fin k) ℝ` and
`Z₂ : Matrix (Fin m) (Fin k) ℝ` (`k ≤ m`) satisfy `Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1`, there exist orthogonal
matrices `Q₁, R ∈ O(k)` and `Q₂ ∈ O(m)` simultaneously diagonalizing `Z₁` as `cos θᵢ` and `Z₂` as
the top-block `sin θᵢ` rectangular diagonal matrix, where `θᵢ = arccos (σᵢ(Z₁))`. -/
theorem exists_csDecomposition_of_le {k m : ℕ} (hkm : k ≤ m)
    (Z₁ : Matrix (Fin k) (Fin k) ℝ) (Z₂ : Matrix (Fin m) (Fin k) ℝ)
    (hGram : Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1) :
    ∃ (Q₁ R : Matrix (Fin k) (Fin k) ℝ) (Q₂ : Matrix (Fin m) (Fin m) ℝ),
      Q₁ᵀ * Q₁ = 1 ∧ Q₁ * Q₁ᵀ = 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ Q₂ * Q₂ᵀ = 1 ∧
      Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      Z₁ = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (Real.arccos (Z₁.singularValue i))) *
        Rᵀ ∧
      Z₂ = Q₂ * (Matrix.of fun (r : Fin m) (j : Fin k) ↦
        if r.val = j.val then Real.sin (Real.arccos (Z₁.singularValue j)) else 0) * Rᵀ := by
  obtain ⟨Q₁, R, hQ₁t, hQ₁, hRt, hR, hZ₁⟩ := exists_square_svd Z₁
  let s : Fin k → ℝ := fun j ↦ Real.sin (Real.arccos (Z₁.singularValue j))
  have hs_nn : ∀ j : Fin k, 0 ≤ s j := fun j ↦
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hW := gram_mul_right_svd_eq_diag_sin_sq hQ₁t hRt hZ₁ hGram
  obtain ⟨Q₂, hQ₂t, hQ₂, hZ₂R⟩ :=
    exists_orthogonal_mul_rect_of_gram_eq_diag_sq hkm (Z₂ * R) s hs_nn hW
  refine ⟨Q₁, R, Q₂, hQ₁t, hQ₁, hQ₂t, hQ₂, hRt, hR, ?_, ?_⟩
  · conv_lhs => rw [hZ₁]
    congr 2; congr 1; ext j
    exact (Real.cos_arccos (by linarith [Z₁.singularValue_nonneg j])
      (singularValue_le_one_of_gram_add_eq_one hGram j)).symm
  · calc
      Z₂ = (Z₂ * R) * Rᵀ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
      _ = Q₂ * (Matrix.of fun (r : Fin m) (j : Fin k) ↦ if r.val = j.val then s j else 0) * Rᵀ := by
        rw [hZ₂R]

/-- **CS decomposition (`m < k` regime)**: if `Z₁ : Matrix (Fin k) (Fin k) ℝ` and
`Z₂ : Matrix (Fin m) (Fin k) ℝ` (`m < k`) satisfy `Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1`, then the first `k - m`
singular values of `Z₁` equal `1` (with `arccos = 0`), and there exist `Q₁, R ∈ O(k)` and
`Q₂ ∈ O(m)` diagonalizing `Z₁` as `cos θᵢ` and `Z₂` with `sin θᵢ` placed in the trailing `m`
columns `j = (k - m) + r`. -/
theorem exists_csDecomposition_of_lt {k m : ℕ} (hmk : m < k)
    (Z₁ : Matrix (Fin k) (Fin k) ℝ) (Z₂ : Matrix (Fin m) (Fin k) ℝ)
    (hGram : Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1) :
    (∀ i : Fin k, i.val < k - m →
      Z₁.singularValue i = 1 ∧ Real.arccos (Z₁.singularValue i) = 0) ∧
    ∃ (Q₁ R : Matrix (Fin k) (Fin k) ℝ) (Q₂ : Matrix (Fin m) (Fin m) ℝ),
      Q₁ᵀ * Q₁ = 1 ∧ Q₁ * Q₁ᵀ = 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ Q₂ * Q₂ᵀ = 1 ∧
      Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      Z₁ = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (Real.arccos (Z₁.singularValue i))) *
        Rᵀ ∧
      Z₂ = Q₂ * (Matrix.of fun (r : Fin m) (j : Fin k) ↦
        if j.val = (k - m) +
            r.val then Real.sin (Real.arccos (Z₁.singularValue j)) else 0) * Rᵀ := by
  obtain ⟨Q₁, R, hQ₁t, hQ₁, hRt, hR, hZ₁⟩ := exists_square_svd Z₁
  let W : Matrix (Fin m) (Fin k) ℝ := Z₂ * R
  let s : Fin k → ℝ := fun j ↦ Real.sin (Real.arccos (Z₁.singularValue j))
  have hs_nn : ∀ j : Fin k, 0 ≤ s j := fun j ↦
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hW : Wᵀ * W = Matrix.diagonal (fun j ↦ s j ^ 2) :=
    gram_mul_right_svd_eq_diag_sin_sq hQ₁t hRt hZ₁ hGram
  have hfirst : ∀ i : Fin k, i.val < k - m →
      Z₁.singularValue i = 1 ∧ Real.arccos (Z₁.singularValue i) = 0 := by
    let S_pos : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ 0 < s j
    have hcard_le : Fintype.card S_pos ≤ m := by
      simpa only [Fintype.card_fin] using (isOrthonormalCols_activeCols hW).card_le
    intro i hi
    have hσ1 : Z₁.singularValue i = 1 := by
      refine le_antisymm (singularValue_le_one_of_gram_add_eq_one hGram i) ?_
      by_contra hlt
      push Not at hlt
      let emb : Fin (m + 1) → S_pos := fun t ↦
        let jt : Fin k := ⟨i.val + t.val, by omega⟩
        ⟨jt, Finset.mem_filter.mpr ⟨Finset.mem_univ jt, by
          have hσ_lt : Z₁.singularValue jt < 1 :=
            lt_of_le_of_lt (Z₁.singularValue_antitone (by simp [jt])) hlt
          have hcos : Real.cos (Real.arccos (Z₁.singularValue jt)) = Z₁.singularValue jt :=
            Real.cos_arccos (by linarith [Z₁.singularValue_nonneg jt]) hσ_lt.le
          have hsq_pos : 0 < s jt ^ 2 := by
            dsimp only [s]; rw [Real.sin_sq, hcos]
            nlinarith [Z₁.singularValue_nonneg jt]
          nlinarith [hs_nn jt]⟩⟩
      have hinj : Function.Injective emb := fun t₁ t₂ h ↦ by
        have hv : i.val + t₁.val = i.val + t₂.val := congrArg (fun x : S_pos ↦ x.val.val) h
        exact Fin.ext (by omega)
      have hle' : m + 1 ≤ Fintype.card S_pos := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective emb hinj
      omega
    exact ⟨hσ1, by rw [hσ1, Real.arccos_one]⟩
  let W_tail : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun l (r : Fin m) ↦ W l ⟨(k - m) + r.val, by omega⟩
  let s_tail : Fin m → ℝ := fun r ↦ s ⟨(k - m) + r.val, by omega⟩
  have hW_tail : W_tailᵀ * W_tail = Matrix.diagonal (fun r ↦ s_tail r ^ 2) := by
    ext r₁ r₂
    have h := congrFun (congrFun hW ⟨(k - m) + r₁.val, by omega⟩) ⟨(k - m) + r₂.val, by omega⟩
    by_cases h12 : r₁ = r₂
    · subst h12
      simpa [W_tail, s_tail, Matrix.mul_apply] using h
    · have hne : (⟨(k - m) + r₁.val, by omega⟩ : Fin k) ≠ ⟨(k - m) + r₂.val, by omega⟩ :=
        fun hv ↦ h12 (Fin.ext (by have := Fin.mk.inj hv; omega))
      simpa [W_tail, s_tail, h12, hne, Matrix.mul_apply] using h
  obtain ⟨Q₂, hQ₂t, hQ₂, hWt_eq⟩ := exists_orthogonal_mul_rect_of_gram_eq_diag_sq (le_refl m)
    W_tail s_tail (fun r ↦ hs_nn _) hW_tail
  have hW_eq : W = Q₂ * (Matrix.of fun (r : Fin m) (j : Fin k) ↦
      if j.val = (k - m) + r.val then s j else 0) := by
    ext l j
    by_cases hj : j.val < k - m
    · have hs0 : s j = 0 := by
        dsimp only [s]; rw [(hfirst j hj).2, Real.sin_zero]
      have hw0 : W l j = 0 := col_eq_zero_of_gram_diag_zero hW (by simp [hs0]) l
      rw [hw0, Matrix.mul_apply]
      symm
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hne : j.val ≠ (k - m) + r.val := by omega
        simp [hne]
    · let r₀ : Fin m := ⟨j.val - (k - m), by omega⟩
      have hj_eq : j = ⟨(k - m) + r₀.val, by omega⟩ := Fin.ext (by dsimp [r₀]; omega)
      have h1 : W l j = W_tail l r₀ := by simp [W_tail, ← hj_eq]
      rw [h1, hWt_eq, Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single r₀
        (fun r _ hne ↦ by
          have hv : r.val ≠ r₀.val := fun h ↦ hne (Fin.ext h)
          simp [hv])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      symm
      rw [Finset.sum_eq_single r₀
        (fun r _ hne ↦ by
          have hv : j.val ≠ (k - m) + r.val := fun h ↦ hne (Fin.ext (by dsimp [r₀]; omega))
          simp [hv])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hj_val : j.val = (k - m) + r₀.val := by dsimp [r₀]; omega
      simp [hj_val, s_tail, ← hj_eq]
  refine ⟨hfirst, Q₁, R, Q₂, hQ₁t, hQ₁, hQ₂t, hQ₂, hRt, hR, ?_, ?_⟩
  · conv_lhs => rw [hZ₁]
    congr 2; congr 1; ext j
    exact (Real.cos_arccos (by linarith [Z₁.singularValue_nonneg j])
      (singularValue_le_one_of_gram_add_eq_one hGram j)).symm
  · calc
      Z₂ = W * Rᵀ := by dsimp only [W]; rw [Matrix.mul_assoc, hR, Matrix.mul_one]
      _ = Q₂ * (Matrix.of fun (r : Fin m) (j : Fin k) ↦
            if j.val = (k - m) + r.val then s j else 0) * Rᵀ := by rw [hW_eq]

/-- **Grassmann geodesic frame**: for any `Y, Z ∈ stiefelMatrixSet (Fin d) (Fin k)`, there exist
`Q₁, R ∈ O(k)` and a horizontal frame `W : Matrix (Fin d) (Fin k) ℝ` (`Yᵀ * W = 0`) whose columns
are orthonormal on the active indices `0 < θᵢ(Y, Z)` and zero when `θᵢ(Y, Z) = 0`, satisfying
`Z * R = Y * Q₁ * diag(cos θ) + W * diag(sin θ)`. -/
theorem exists_grassmann_geodesic_frame {d k : ℕ} {Y Z : Matrix (Fin d) (Fin k) ℝ}
    (hY : Y ∈ stiefelMatrixSet (Fin d) (Fin k))
    (hZ : Z ∈ stiefelMatrixSet (Fin d) (Fin k)) :
    ∃ (Q₁ R : Matrix (Fin k) (Fin k) ℝ) (W : Matrix (Fin d) (Fin k) ℝ),
      Q₁ᵀ * Q₁ = 1 ∧ Q₁ * Q₁ᵀ = 1 ∧
      Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      Yᵀ * W = 0 ∧
      (∀ i j : Fin k, (Wᵀ * W) i j = if i = j ∧ 0 < principalAngle Y Z i then 1 else 0) ∧
      Z * R = Y * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (principalAngle Y Z i)) +
        W * Matrix.diagonal (fun i : Fin k ↦ Real.sin (principalAngle Y Z i)) := by
  obtain ⟨Q₁, R, hQ₁t, hQ₁, hRt, hR, hYZ⟩ := exists_square_svd (Yᵀ * Z)
  have hZR_proj : orthonormalProjMat Y * (Z * R) =
      Y * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (principalAngle Y Z i)) := by
    have hYtZR : Yᵀ * (Z * R) =
        Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (principalAngle Y Z i)) := by
      calc
        Yᵀ * (Z * R) = (Yᵀ * Z) * R := (Matrix.mul_assoc _ _ _).symm
        _ = Q₁ * Matrix.diagonal (fun i : Fin k ↦ (Yᵀ * Z).singularValue i) * (Rᵀ * R) := by
          conv_lhs => rw [hYZ]
          rw [Matrix.mul_assoc]
        _ = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (principalAngle Y Z i)) := by
          rw [hRt, Matrix.mul_one]
          congr 2; ext i; exact (cos_principalAngle hY hZ i).symm
    rw [orthonormalProjMat_def, Matrix.mul_assoc, hYtZR, ← Matrix.mul_assoc]
  let G : Matrix (Fin d) (Fin k) ℝ := orthonormalComplProjMat Y * (Z * R)
  have hYG : Yᵀ * G = 0 := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, transpose_stiefel_mul_orthonormalComplProjMat hY, Matrix.zero_mul]
  have hGtG : Gᵀ * G = Matrix.diagonal (fun i : Fin k ↦ Real.sin (principalAngle Y Z i) ^ 2) := by
    have h1 : Gᵀ * G = Rᵀ * R - (Yᵀ * Z * R)ᵀ * (Yᵀ * Z * R) := by
      calc
        Gᵀ * G = Rᵀ * Zᵀ * (orthonormalComplProjMat Y * orthonormalComplProjMat Y) * (Z * R) := by
          simp only [G, transpose_mul, orthonormalComplProjMat_transpose, Matrix.mul_assoc]
        _ = Rᵀ * Zᵀ * (1 - Y * Yᵀ) * (Z * R) := by
          rw [orthonormalComplProjMat_mul_self hY, orthonormalComplProjMat_def]
        _ = Rᵀ * (Zᵀ * Z) * R - (Yᵀ * Z * R)ᵀ * (Yᵀ * Z * R) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, transpose_mul,
            transpose_transpose, Matrix.mul_assoc]
        _ = Rᵀ * R - (Yᵀ * Z * R)ᵀ * (Yᵀ * Z * R) := by
          rw [isOrthonormalCols_iff.mp hZ, Matrix.mul_one]
    have hYZR : Yᵀ * Z * R = Q₁ * Matrix.diagonal (fun i : Fin k ↦ (Yᵀ * Z).singularValue i) := by
      conv_lhs => rw [hYZ]
      rw [Matrix.mul_assoc, hRt, Matrix.mul_one]
    have h2 : (Yᵀ * Z * R)ᵀ * (Yᵀ * Z * R) =
        Matrix.diagonal (fun i : Fin k ↦ (Yᵀ * Z).singularValue i ^ 2) := by
      rw [hYZR, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul, diagonal_mul_diagonal]
      congr 1; ext i; exact (sq _).symm
    rw [h1, hRt, h2]; ext a b
    by_cases hab : a = b
    · subst hab; simp [sin_sq_principalAngle hY hZ a]
    · simp [hab]
  let invS : Fin k → ℝ := fun i ↦
    if 0 < principalAngle Y Z i then (Real.sin (principalAngle Y Z i))⁻¹ else 0
  let W : Matrix (Fin d) (Fin k) ℝ := G * Matrix.diagonal invS
  have hYW : Yᵀ * W = 0 := by rw [← Matrix.mul_assoc, hYG, Matrix.zero_mul]
  have hsin_ne_of_pos : ∀ {i : Fin k}, 0 < principalAngle Y Z i →
      Real.sin (principalAngle Y Z i) ≠ 0 := fun {i} hpos ↦
    (Real.sin_pos_of_pos_of_lt_pi hpos
      (lt_of_le_of_lt (principalAngle_le_pi_div_two Y Z i) (by linarith [Real.pi_pos]))).ne'
  have hWtW : ∀ i j : Fin k,
      (Wᵀ * W) i j = if i = j ∧ 0 < principalAngle Y Z i then 1 else 0 := by
    have hdiag : Wᵀ * W = Matrix.diagonal
        (fun i : Fin k ↦ invS i * Real.sin (principalAngle Y Z i) ^ 2 * invS i) := by
      simp only [W, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gᵀ G, hGtG, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; ring
    intro i j; rw [hdiag]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, true_and]
      by_cases hpos : 0 < principalAngle Y Z i
      · have hne := hsin_ne_of_pos hpos
        simp only [invS, hpos, ↓reduceIte]; field_simp [hne]
      · simp [invS, hpos]
    · simp [hij]
  have hWsin : W * Matrix.diagonal (fun i : Fin k ↦ Real.sin (principalAngle Y Z i)) = G := by
    rw [show W * Matrix.diagonal (fun i : Fin k ↦ Real.sin (principalAngle Y Z i)) =
        G * Matrix.diagonal (fun i : Fin k ↦ invS i * Real.sin (principalAngle Y Z i)) by
      simp only [W, Matrix.mul_assoc, diagonal_mul_diagonal]]
    ext l i; rw [Matrix.mul_diagonal]
    by_cases hpos : 0 < principalAngle Y Z i
    · simp [invS, hpos, inv_mul_cancel₀ (hsin_ne_of_pos hpos)]
    · have hθ0 : principalAngle Y Z i = 0 :=
        le_antisymm (not_lt.mp hpos) (principalAngle_nonneg Y Z i)
      simp [invS, hpos, col_eq_zero_of_gram_diag_zero (j := i) hGtG (by simp [hθ0]) l]
  refine ⟨Q₁, R, W, hQ₁t, hQ₁, hRt, hR, hYW, hWtW, ?_⟩
  rw [hWsin, ← hZR_proj, ← Matrix.add_mul, orthonormalProjMat_add_compl, Matrix.one_mul]

end CSDecompositionAndGeodesicFrame

/-! ### 4. Concrete Benchmark Witnesses -/

section Witnesses

/-- Concrete benchmark witness in the `k ≤ d - k` regime (`d = 4, k = 2`), attaining distinct
principal angles `θ₀ = 0` and `θ₁ = π / 4` with `grassmannGeodesicDist X Y = π / 4`. -/
theorem principalAngles_witness_fin4_fin2 :
    ∃ X Y : Matrix (Fin 4) (Fin 2) ℝ,
      X ∈ stiefelMatrixSet (Fin 4) (Fin 2) ∧
      Y ∈ stiefelMatrixSet (Fin 4) (Fin 2) ∧
      principalAngle X Y 0 = 0 ∧
      principalAngle X Y 1 = Real.pi / 4 ∧
      principalAngle X Y 0 < principalAngle X Y 1 ∧
      grassmannGeodesicDist X Y = Real.pi / 4 := by
  let X : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let Y : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1
    else if (i.val = 1 ∨ i.val = 2) ∧ j.val = 1 then Real.sqrt 2 / 2 else 0
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 4 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hX : X ∈ stiefelMatrixSet (Fin 4) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hY : Y ∈ stiefelMatrixSet (Fin 4) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, Matrix.mul_apply, Fin.sum_univ_four, Function.swap, hsq2]
    norm_num
  have hXY : Xᵀ * Y = Matrix.diagonal (![1, Real.sqrt 2 / 2] : Fin 2 → ℝ) := by
    ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  have hd_nn : ∀ i : Fin 2, 0 ≤ (![1, Real.sqrt 2 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    · norm_num
    · exact div_nonneg (Real.sqrt_nonneg 2) zero_le_two
  have hd_anti : Antitone (![1, Real.sqrt 2 / 2] : Fin 2 → ℝ) := by
    have hle : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hle
    · exact absurd hij (by decide)
    · exact le_rfl
  have hθ0 : principalAngle X Y 0 = 0 := by
    have hsv0 := singularValue_diagonal_of_antitone hd_nn hd_anti (0 : Fin 2)
    change (Matrix.diagonal _).singularValue 0 = _ at hsv0
    rw [principalAngle_def, hXY, hsv0]; simp
  have hθ1 : principalAngle X Y 1 = Real.pi / 4 := by
    have hsv1 := singularValue_diagonal_of_antitone hd_nn hd_anti (1 : Fin 2)
    change (Matrix.diagonal _).singularValue 1 = _ at hsv1
    rw [principalAngle_def, hXY, hsv1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Real.cos_pi_div_four]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdist : grassmannGeodesicDist X Y = Real.pi / 4 := by
    rw [grassmannGeodesicDist_def, grassmannGeodesicDistSq_fin, Fin.sum_univ_two]
    change Real.sqrt (principalAngle X Y 0 ^ 2 + principalAngle X Y 1 ^ 2) = Real.pi / 4
    rw [hθ0, hθ1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith [Real.pi_pos])]
  exact ⟨X, Y, hX, hY, hθ0, hθ1, by rw [hθ0, hθ1]; positivity, hdist⟩

/-- Concrete benchmark witness in the `d - k < k` regime (`d = 3, k = 2`), verifying the forced
zero angle `θ₀ = 0` alongside strictly positive angle `θ₁ = π / 3 > 0`. -/
theorem principalAngles_witness_fin3_fin2 :
    ∃ X Y : Matrix (Fin 3) (Fin 2) ℝ,
      X ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      Y ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      principalAngle X Y 0 = 0 ∧
      principalAngle X Y 1 = Real.pi / 3 ∧
      0 < principalAngle X Y 1 ∧
      grassmannGeodesicDist X Y = Real.pi / 3 := by
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then 1 / 2
    else if i.val = 2 ∧ j.val = 1 then Real.sqrt 3 / 2 else 0
  have hsq3 : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [show (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 4 by ring,
      Real.sq_sqrt (by norm_num)]
  have hX : X ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three]
  have hY : Y ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, Matrix.mul_apply, Fin.sum_univ_three, Function.swap, hsq3]
    norm_num
  have hXY : Xᵀ * Y = Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ) := by
    ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hd_nn : ∀ i : Fin 2, 0 ≤ (![1, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hd_anti : Antitone (![1, 1 / 2] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  have hθ0 : principalAngle X Y 0 = 0 := by
    have hsv0 := singularValue_diagonal_of_antitone hd_nn hd_anti (0 : Fin 2)
    change (Matrix.diagonal _).singularValue 0 = _ at hsv0
    rw [principalAngle_def, hXY, hsv0]; simp
  have hθ1 : principalAngle X Y 1 = Real.pi / 3 := by
    have hsv1 := singularValue_diagonal_of_antitone hd_nn hd_anti (1 : Fin 2)
    change (Matrix.diagonal _).singularValue 1 = _ at hsv1
    rw [principalAngle_def, hXY, hsv1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdist : grassmannGeodesicDist X Y = Real.pi / 3 := by
    rw [grassmannGeodesicDist_def, grassmannGeodesicDistSq_fin, Fin.sum_univ_two]
    change Real.sqrt (principalAngle X Y 0 ^ 2 + principalAngle X Y 1 ^ 2) = Real.pi / 3
    rw [hθ0, hθ1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith [Real.pi_pos])]
  exact ⟨X, Y, hX, hY, hθ0, hθ1, by rw [hθ1]; positivity, hdist⟩

end Witnesses

end Matrix
