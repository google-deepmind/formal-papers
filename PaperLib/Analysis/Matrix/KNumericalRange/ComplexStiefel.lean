module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

/-!
# Complex, Weighted, and Subspace-Restricted Stiefel Manifolds and Stationarity

For rectangular matrices over scalar rings and `RCLike` fields (`ℝ` or `ℂ`), this module develops
the complex Stiefel manifold `Matrix.stiefelSet ι κ 𝕜`, the `B`-weighted Stiefel manifold
`Matrix.weightedComplexStiefelSet B κ`, the subspace-restricted `B`-weighted Stiefel manifold
`Matrix.subspaceWeightedStiefelSet S B κ`, and first-order Riemannian stationarity for local
extrema of `U ↦ ‖(Uᴴ * A * U).trace‖` under standard Lean axioms.

## Main declarations

- `Matrix.stiefelSet`, `Matrix.stiefelSet_def`, `Matrix.mem_stiefelSet_iff`,
  `Matrix.weightedComplexStiefelSet`, `Matrix.weightedComplexStiefelSet_def`,
  `Matrix.mem_weightedComplexStiefelSet_iff`, `Matrix.weightedComplexStiefelSet_one_eq`,
  `Matrix.mul_mem_stiefelSet_of_mem_unitaryGroup`,
  `Matrix.mul_mem_weightedComplexStiefelSet_of_mem_unitaryGroup`:
  core definitions and right unitary action invariance.
- `Matrix.norm_apply_le_one_of_mem_stiefelSet`, `Matrix.isClosed_stiefelSet`,
  `Matrix.isCompact_stiefelSet`, `Matrix.frobenius_norm_sq_of_mem_stiefelSet`,
  `Matrix.submatrix_mem_stiefelSet_of_mem_unitaryGroup`,
  `Matrix.exists_unitaryGroup_submatrix_eq_of_mem_stiefelSet`,
  `Matrix.nonempty_stiefelSet_iff`, `Matrix.isPathConnected_stiefelSet`:
  entrywise bounds, closedness, compactness, Frobenius norm, unitary column-selection extension,
  nonemptiness, and path connectedness over `ℂ`.
- `Matrix.isClosed_weightedComplexStiefelSet`, `Matrix.weightedComplexStiefelSet_eq_preimage_sqrt`,
  `Matrix.weightedComplexStiefelHomeomorph`, `Matrix.isCompact_weightedComplexStiefelSet`,
  `Matrix.nonempty_weightedComplexStiefelSet_iff`,
  `Matrix.isPathConnected_weightedComplexStiefelSet`,
  `Matrix.frobenius_norm_sq_le_of_mem_weightedComplexStiefelSet`:
  `CFC.sqrt B` congruence homeomorphism, compactness, nonemptiness, path connectedness, and
  Frobenius norm bound for positive-definite `B`.
- `Matrix.subspaceWeightedStiefelSet`, `Matrix.subspaceWeightedStiefelSet_def`,
  `Matrix.mem_subspaceWeightedStiefelSet_iff`, `Matrix.exists_stiefelSet_range_eq`,
  `Matrix.subspaceWeightedStiefelHomeomorph`, `Matrix.conjTranspose_mul_mul_frame_mul`,
  `Matrix.isClosed_subspaceWeightedStiefelSet`, `Matrix.isCompact_subspaceWeightedStiefelSet`,
  `Matrix.nonempty_subspaceWeightedStiefelSet_iff`,
  `Matrix.isPathConnected_subspaceWeightedStiefelSet`:
  subspace-restricted weighted Stiefel manifold and isometric-frame homeomorphism.
- `Matrix.stationarity_of_isLocalExtr_norm_trace`,
  `Matrix.exists_unitary_mul_diag_eigen_of_isLocalExtr_norm_trace`,
  `Matrix.weighted_stationarity_of_isLocalExtr`:
  first-order exponential-curve stationarity and Hermitian block diagonalization at local extrema
  of `U ↦ ‖(Uᴴ * A * U).trace‖` and `X ↦ ‖(Xᴴ * A * X).trace‖`.

## References

* Maksim V. Kukushkin, Mikhail S. Arbatskiy, Dmitriy E. Balandin, Alexey V. Churov, *Diagonal
  Multi-omics Integration of Heterogeneous Datasets*, arXiv:2608.16968 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Complex and Weighted Stiefel Sets and Right Unitary Action -/

section Defs

/-- The Stiefel set `{U : Matrix ι κ 𝕜 | Uᴴ * U = 1}` of `ι × κ` matrices with orthonormal
columns over a commutative star-ring `𝕜`. -/
def stiefelSet (ι κ 𝕜 : Type*) [Fintype ι] [DecidableEq κ] [CommRing 𝕜] [StarRing 𝕜] :
    Set (Matrix ι κ 𝕜) :=
  {U | Uᴴ * U = 1}

/-- Definitional expansion of `Matrix.stiefelSet`. -/
theorem stiefelSet_def (ι κ 𝕜 : Type*) [Fintype ι] [DecidableEq κ] [CommRing 𝕜]
    [StarRing 𝕜] : stiefelSet ι κ 𝕜 = {U : Matrix ι κ 𝕜 | Uᴴ * U = 1} := rfl

/-- Membership criterion for `Matrix.stiefelSet`. -/
@[simp, grind =]
theorem mem_stiefelSet_iff {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq κ] [CommRing 𝕜]
    [StarRing 𝕜] {U : Matrix ι κ 𝕜} : U ∈ stiefelSet ι κ 𝕜 ↔ Uᴴ * U = 1 := Iff.rfl

/-- The `B`-weighted Stiefel set `{X : Matrix ι κ 𝕜 | Xᴴ * B * X = 1}` of `ι × κ` matrices whose
columns are `B`-orthonormal. -/
def weightedComplexStiefelSet {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix ι ι 𝕜) (κ : Type*) [DecidableEq κ] : Set (Matrix ι κ 𝕜) :=
  {X | Xᴴ * B * X = 1}

/-- Definitional expansion of `Matrix.weightedComplexStiefelSet`. -/
theorem weightedComplexStiefelSet_def {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix ι ι 𝕜) (κ : Type*) [DecidableEq κ] :
    weightedComplexStiefelSet B κ = {X : Matrix ι κ 𝕜 | Xᴴ * B * X = 1} := rfl

/-- Membership criterion for `Matrix.weightedComplexStiefelSet`. -/
@[simp, grind =]
theorem mem_weightedComplexStiefelSet_iff {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq κ] [CommRing 𝕜]
    [StarRing 𝕜] {B : Matrix ι ι 𝕜} {X : Matrix ι κ 𝕜} :
    X ∈ weightedComplexStiefelSet B κ ↔ Xᴴ * B * X = 1 := Iff.rfl

/-- For the identity weight `1`, `Matrix.weightedComplexStiefelSet` coincides with
`Matrix.stiefelSet`. -/
@[simp]
theorem weightedComplexStiefelSet_one_eq (ι κ 𝕜 : Type*) [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] [CommRing 𝕜] [StarRing 𝕜] :
    weightedComplexStiefelSet (1 : Matrix ι ι 𝕜) κ = stiefelSet ι κ 𝕜 := by
  ext U; simp [weightedComplexStiefelSet, stiefelSet]

/-- Right multiplication by a unitary matrix preserves `Matrix.stiefelSet`. -/
theorem mul_mem_stiefelSet_of_mem_unitaryGroup {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [CommRing 𝕜] [StarRing 𝕜] {U : Matrix ι κ 𝕜}
    (hU : U ∈ stiefelSet ι κ 𝕜) {Q : Matrix κ κ 𝕜} (hQ : Q ∈ unitaryGroup κ 𝕜) :
    U * Q ∈ stiefelSet ι κ 𝕜 := by
  have hQ' : Qᴴ * Q = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  rw [mem_stiefelSet_iff, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U Q, mem_stiefelSet_iff.mp hU, Matrix.one_mul, hQ']

/-- Right multiplication by a unitary matrix preserves `Matrix.weightedComplexStiefelSet`. -/
theorem mul_mem_weightedComplexStiefelSet_of_mem_unitaryGroup {ι κ 𝕜 : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [CommRing 𝕜] [StarRing 𝕜] {B : Matrix ι ι 𝕜} {X : Matrix ι κ 𝕜}
    (hX : X ∈ weightedComplexStiefelSet B κ) {Q : Matrix κ κ 𝕜} (hQ : Q ∈ unitaryGroup κ 𝕜) :
    X * Q ∈ weightedComplexStiefelSet B κ := by
  have hQ' : Qᴴ * Q = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  rw [mem_weightedComplexStiefelSet_iff, conjTranspose_mul]
  calc Qᴴ * Xᴴ * B * (X * Q) = Qᴴ * (Xᴴ * B * X) * Q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mem_weightedComplexStiefelSet_iff.mp hX, Matrix.mul_one, hQ']

end Defs

/-! ### 2. Topology, Unitary Extension, and Connectedness of `stiefelSet` -/

section ComplexStiefelRCLike

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq κ]

/-- Every entry of a matrix in `Matrix.stiefelSet` has norm at most `1`. -/
theorem norm_apply_le_one_of_mem_stiefelSet {U : Matrix ι κ 𝕜}
    (hU : U ∈ stiefelSet ι κ 𝕜) (i : ι) (j : κ) : ‖U i j‖ ≤ 1 := by
  have hdiag := congr_arg RCLike.re (congr_fun (congr_fun (mem_stiefelSet_iff.mp hU) j) j)
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq, RCLike.one_re, map_sum,
    RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hdiag
  have hle : ‖U i j‖ ^ 2 ≤ 1 :=
    hdiag ▸ Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖U i' j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- `Matrix.stiefelSet` is a closed subset of `Matrix ι κ 𝕜`. -/
theorem isClosed_stiefelSet : IsClosed (stiefelSet ι κ 𝕜) :=
  isClosed_singleton.preimage (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)

/-- `Matrix.stiefelSet` is compact over `ℝ` or `ℂ`. -/
theorem isCompact_stiefelSet : IsCompact (stiefelSet ι κ 𝕜) := by
  have _ : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact (isCompact_closedBall (0 : 𝕜) 1).matrix.of_isClosed_subset isClosed_stiefelSet
    fun U hU i j ↦ Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using norm_apply_le_one_of_mem_stiefelSet hU i j)

open scoped Matrix.Norms.Frobenius in
/-- Every matrix in `Matrix.stiefelSet ι κ 𝕜` has squared Frobenius norm `Fintype.card κ`. -/
theorem frobenius_norm_sq_of_mem_stiefelSet [Fintype κ] {U : Matrix ι κ 𝕜}
    (hU : U ∈ stiefelSet ι κ 𝕜) : ‖U‖ ^ 2 = Fintype.card κ := by
  have htr : ((‖U‖ ^ 2 : ℝ) : 𝕜) = (Uᴴ * U).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [mem_stiefelSet_iff.mp hU, trace_one] at htr
  exact RCLike.ofReal_injective (htr.trans (RCLike.ofReal_natCast (Fintype.card κ)).symm)

/-- Restricting columns of a unitary matrix along an injection `e : κ → ι` produces an element of
`Matrix.stiefelSet ι κ 𝕜`. -/
theorem submatrix_mem_stiefelSet_of_mem_unitaryGroup [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q ∈ unitaryGroup ι 𝕜) {e : κ → ι} (he : Function.Injective e) :
    Q.submatrix id e ∈ stiefelSet ι κ 𝕜 := by
  have hQ' : Qᴴ * Q = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  rw [mem_stiefelSet_iff]
  have hsub : (Q.submatrix id e)ᴴ * Q.submatrix id e = (Qᴴ * Q).submatrix e e := by
    ext j₁ j₂; simp [Matrix.mul_apply, submatrix_apply]
  rw [hsub, hQ', submatrix_one _ he]

/-- Every matrix `U ∈ stiefelSet ι κ 𝕜` is obtained by selecting columns `e : κ → ι` from
some unitary matrix `Q ∈ unitaryGroup ι 𝕜`, for any injection `e : κ → ι`. -/
theorem exists_unitaryGroup_submatrix_eq_of_mem_stiefelSet [DecidableEq ι]
    {U : Matrix ι κ 𝕜} (hU : U ∈ stiefelSet ι κ 𝕜) {e : κ → ι}
    (he : Function.Injective e) :
    ∃ Q ∈ unitaryGroup ι 𝕜, Q.submatrix id e = U := by
  have hUH : Uᴴ * (Uᴴ)ᴴ = 1 := by simpa using mem_stiefelSet_iff.mp hU
  obtain ⟨P, hP, hsub⟩ := exists_mul_conjTranspose_eq_one_and_submatrix_eq Uᴴ he hUH
  refine ⟨Pᴴ, mem_unitaryGroup_iff'.mpr (by simpa [star_eq_conjTranspose] using hP), ?_⟩
  ext i j
  simpa [conjTranspose_apply, submatrix_apply] using
    congr_arg star (congr_fun (congr_fun hsub j) i)

/-- `Matrix.stiefelSet ι κ 𝕜` is nonempty if and only if
`Fintype.card κ ≤ Fintype.card ι`. -/
theorem nonempty_stiefelSet_iff [Fintype κ] :
    (stiefelSet ι κ 𝕜).Nonempty ↔ Fintype.card κ ≤ Fintype.card ι := by
  classical
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hrk1 : U.rank = Fintype.card κ := by
      have h1 := congr_arg Matrix.rank (mem_stiefelSet_iff.mp hU)
      rwa [rank_conjTranspose_mul_self, rank_one] at h1
    exact hrk1 ▸ U.rank_le_card_height
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨(1 : Matrix ι ι 𝕜).submatrix id e,
      submatrix_mem_stiefelSet_of_mem_unitaryGroup (Submonoid.one_mem _) e.injective⟩

end ComplexStiefelRCLike

/-- Over `ℂ`, `Matrix.stiefelSet ι κ ℂ` is path connected whenever
`Fintype.card κ ≤ Fintype.card ι`. -/
theorem isPathConnected_stiefelSet {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hle : Fintype.card κ ≤ Fintype.card ι) : IsPathConnected (stiefelSet ι κ ℂ) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let f : unitaryGroup ι ℂ → Matrix ι κ ℂ := fun Q ↦ (Q : Matrix ι ι ℂ).submatrix id e
  have hf_cont : Continuous f := by fun_prop
  have hrange : range f = stiefelSet ι κ ℂ := by
    ext U
    refine ⟨fun ⟨Q, hQ⟩ ↦ hQ ▸ submatrix_mem_stiefelSet_of_mem_unitaryGroup Q.property e.injective,
      fun hU ↦ ?_⟩
    obtain ⟨Q, hQ, rfl⟩ := exists_unitaryGroup_submatrix_eq_of_mem_stiefelSet hU e.injective
    exact ⟨⟨Q, hQ⟩, rfl⟩
  rw [← hrange, ← image_univ]
  exact isPathConnected_univ.image hf_cont

/-! ### 3. Congruence via `CFC.sqrt B` for `weightedComplexStiefelSet` -/

section WeightedStiefel

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq κ]

/-- `Matrix.weightedComplexStiefelSet B κ` is closed in `Matrix ι κ 𝕜`. -/
theorem isClosed_weightedComplexStiefelSet (B : Matrix ι ι 𝕜) :
    IsClosed (weightedComplexStiefelSet B κ) :=
  isClosed_singleton.preimage
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)

/-- For positive-definite `B`, `weightedComplexStiefelSet B κ` is both the preimage of
`stiefelSet ι κ 𝕜` under `X ↦ CFC.sqrt B * X` and the image of `stiefelSet ι κ 𝕜`
under `U ↦ (CFC.sqrt B)⁻¹ * U`. -/
theorem weightedComplexStiefelSet_eq_preimage_sqrt [DecidableEq ι] {B : Matrix ι ι 𝕜}
    (hB : B.PosDef) :
    weightedComplexStiefelSet B κ =
        (fun X : Matrix ι κ 𝕜 ↦ CFC.sqrt B * X) ⁻¹' stiefelSet ι κ 𝕜 ∧
      weightedComplexStiefelSet B κ =
        (fun U : Matrix ι κ 𝕜 ↦ (CFC.sqrt B)⁻¹ * U) '' stiefelSet ι κ 𝕜 := by
  have hH : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  refine ⟨?_, ?_⟩
  · ext X
    simp only [mem_preimage, mem_weightedComplexStiefelSet_iff, mem_stiefelSet_iff,
      conjTranspose_mul, hH.eq]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ (CFC.sqrt B) (CFC.sqrt B), hsq]
  · ext X
    rw [mem_weightedComplexStiefelSet_iff]
    constructor
    · intro hX
      refine ⟨CFC.sqrt B * X, ?_, ?_⟩
      · rw [mem_stiefelSet_iff, conjTranspose_mul, hH.eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B) X, hsq, ← Matrix.mul_assoc, hX]
      · dsimp only
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
    · rintro ⟨U, hU, rfl⟩
      dsimp only
      rw [conjTranspose_mul, hH.inv.eq]
      calc (Uᴴ * (CFC.sqrt B)⁻¹) * B * ((CFC.sqrt B)⁻¹ * U)
          = Uᴴ * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (CFC.sqrt B * (CFC.sqrt B)⁻¹) * U := by
            nth_rw 2 [← hsq]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [nonsing_inv_mul _ hunit, mul_nonsing_inv _ hunit, Matrix.mul_one, Matrix.mul_one,
              mem_stiefelSet_iff.mp hU]

private lemma image_inv_sqrt_stiefelSet [DecidableEq ι] {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    weightedComplexStiefelSet B κ =
      (fun U : Matrix ι κ 𝕜 ↦ (CFC.sqrt B)⁻¹ * U) '' stiefelSet ι κ 𝕜 :=
  (weightedComplexStiefelSet_eq_preimage_sqrt hB).2

/-- Left multiplication by `(CFC.sqrt B)⁻¹` and `CFC.sqrt B` yields a homeomorphism between
`stiefelSet ι κ 𝕜` and `weightedComplexStiefelSet B κ` when `B` is positive definite. -/
noncomputable def weightedComplexStiefelHomeomorph [DecidableEq ι] {B : Matrix ι ι 𝕜}
    (hB : B.PosDef) : stiefelSet ι κ 𝕜 ≃ₜ weightedComplexStiefelSet B κ where
  toFun U := ⟨(CFC.sqrt B)⁻¹ * U.val, by
    rw [(weightedComplexStiefelSet_eq_preimage_sqrt hB).2]
    exact ⟨U.val, U.property, rfl⟩⟩
  invFun X := ⟨CFC.sqrt B * X.val, by
    have hH : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
    rw [mem_stiefelSet_iff, conjTranspose_mul, hH.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B) X.val, hsq, ← Matrix.mul_assoc,
      mem_weightedComplexStiefelSet_iff.mp X.property]⟩
  left_inv U := by
    apply Subtype.ext
    have hunit := (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
    dsimp only
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.one_mul]
  right_inv X := by
    apply Subtype.ext
    have hunit := (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
    dsimp only
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  continuous_toFun := by
    exact (continuous_const.matrix_mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    exact (continuous_const.matrix_mul continuous_subtypeVal).subtype_mk _

/-- For positive-definite `B`, `weightedComplexStiefelSet B κ` is compact. -/
theorem isCompact_weightedComplexStiefelSet {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    IsCompact (weightedComplexStiefelSet B κ) := by
  classical
  rw [image_inv_sqrt_stiefelSet hB]
  exact isCompact_stiefelSet.image (continuous_const.matrix_mul continuous_id)

/-- For positive-definite `B`, `weightedComplexStiefelSet B κ` is nonempty if and only if
`Fintype.card κ ≤ Fintype.card ι`. -/
theorem nonempty_weightedComplexStiefelSet_iff [Fintype κ] {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    (weightedComplexStiefelSet B κ).Nonempty ↔ Fintype.card κ ≤ Fintype.card ι := by
  classical
  rw [← nonempty_coe_sort, (weightedComplexStiefelHomeomorph (κ := κ) hB).symm.nonempty_congr,
    nonempty_coe_sort, nonempty_stiefelSet_iff]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius norm bound on `weightedComplexStiefelSet`**: if `B` is positive definite on a
nonempty index type `ι` and `X ∈ weightedComplexStiefelSet B κ`, then
`‖X‖ ^ 2 ≤ Fintype.card κ / λ_min(B)`. -/
theorem frobenius_norm_sq_le_of_mem_weightedComplexStiefelSet [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {B : Matrix ι ι 𝕜} (hB : B.PosDef) {X : Matrix ι κ 𝕜}
    (hX : X ∈ weightedComplexStiefelSet B κ) :
    ‖X‖ ^ 2 ≤
      (Fintype.card κ : ℝ) /
        hB.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let idx : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lam_min : ℝ := hB.isHermitian.eigenvalues₀ idx
  have hpos : 0 < lam_min := by
    simpa only [lam_min, hB.isHermitian.eigenvalues_apply_equivOfCardEq] using
      hB.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) idx)
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hcol_le : ∀ j : κ, lam_min * ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι)‖ ^ 2 ≤
      RCLike.re ⟪(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι),
        B.toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_𝕜 := fun j ↦ by
    let x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (X.col j)
    have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
    have hdiag : RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 =
        ∑ k : Fin (Fintype.card ι), hB.isHermitian.eigenvalues₀ k * ‖b.repr x k‖ ^ 2 := by
      rw [inner_re_symm]
      simpa only [IsHermitian.eigenvalues₀] using
        hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
    rw [hdiag, ← hparseval, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (hB.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idx]; omega)) (sq_nonneg _)
  have hsum_norm : ∑ j : κ, ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι)‖ ^ 2 = ‖X‖ ^ 2 := by
    have hcol : ∀ j : κ, ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι)‖ ^ 2 =
        ∑ i : ι, ‖X i j‖ ^ 2 := fun j ↦ EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (X.col j))
    have hmat : ‖X‖ ^ 2 = ∑ j : κ, ∑ i : ι, ‖X i j‖ ^ 2 := by
      have h1 : ((‖X‖ ^ 2 : ℝ) : 𝕜) = (Xᴴ * X).trace := by
        rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_pow]
      have h2 := congr_arg RCLike.re h1
      simpa only [RCLike.ofReal_re, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        map_sum, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow] using h2
    simp_rw [hcol, hmat]
  have hsum_B : ∑ j : κ, RCLike.re ⟪(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι),
      B.toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_𝕜 = Fintype.card κ := by
    have htr : (Xᴴ * B * X).trace =
        ∑ j : κ, ⟪(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι),
          B.toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_𝕜 := by
      change (Xᴴ * B * X).trace = ∑ j : κ, ⟪(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι),
        (WithLp.toLp 2 (B *ᵥ X.col j) : EuclideanSpace 𝕜 ι)⟫_𝕜
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hre := congr_arg RCLike.re htr
    rw [mem_weightedComplexStiefelSet_iff.mp hX, trace_one, map_sum] at hre
    simpa using hre.symm
  have hineq : lam_min * ‖X‖ ^ 2 ≤ Fintype.card κ := by
    calc lam_min * ‖X‖ ^ 2
        = ∑ j : κ, lam_min * ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι)‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum_norm]
      _ ≤ ∑ j : κ, RCLike.re ⟪(WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 ι),
            B.toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_𝕜 := Finset.sum_le_sum fun j _ ↦ hcol_le j
      _ = Fintype.card κ := hsum_B
  rwa [le_div_iff₀ hpos, mul_comm]

end WeightedStiefel

/-- Over `ℂ`, for positive-definite `B`, `weightedComplexStiefelSet B κ` is path connected
whenever `Fintype.card κ ≤ Fintype.card ι`. -/
theorem isPathConnected_weightedComplexStiefelSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {B : Matrix ι ι ℂ} (hB : B.PosDef) (hle : Fintype.card κ ≤ Fintype.card ι) :
    IsPathConnected (weightedComplexStiefelSet B κ) := by
  classical
  rw [image_inv_sqrt_stiefelSet hB]
  exact (isPathConnected_stiefelSet hle).image (continuous_const.matrix_mul continuous_id)

/-! ### 4. Subspace-Restricted Weighted Stiefel Set and Isometric-Frame Bridge -/

section SubspaceWeightedStiefel

/-- The subspace-restricted `B`-weighted complex Stiefel set: matrices `X : Matrix ι κ ℂ` whose
columns lie in `S : Submodule ℂ (EuclideanSpace ℂ ι)` and satisfy `Xᴴ * B * X = 1`. -/
def subspaceWeightedStiefelSet {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Matrix ι ι ℂ) (κ : Type*) [DecidableEq κ] :
    Set (Matrix ι κ ℂ) :=
  {X | (∀ j : κ, WithLp.toLp 2 (X.col j) ∈ S) ∧ Xᴴ * B * X = 1}

/-- Definitional expansion of `Matrix.subspaceWeightedStiefelSet`. -/
theorem subspaceWeightedStiefelSet_def {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Matrix ι ι ℂ) (κ : Type*) [DecidableEq κ] :
    subspaceWeightedStiefelSet S B κ =
      {X : Matrix ι κ ℂ | (∀ j : κ, WithLp.toLp 2 (X.col j) ∈ S) ∧ Xᴴ * B * X = 1} := rfl

/-- Membership criterion for `Matrix.subspaceWeightedStiefelSet`. -/
@[simp, grind =]
theorem mem_subspaceWeightedStiefelSet_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {B : Matrix ι ι ℂ} {X : Matrix ι κ ℂ} :
    X ∈ subspaceWeightedStiefelSet S B κ ↔
      (∀ j : κ, WithLp.toLp 2 (X.col j) ∈ S) ∧ Xᴴ * B * X = 1 := Iff.rfl

/-- Columns of `X : Matrix ι κ ℂ` lie in `LinearMap.range V.toEuclideanLin` for an orthonormal
frame `V ∈ stiefelSet ι (Fin d) ℂ` if and only if `X` factors as `V * Y`. -/
theorem col_toLp_mem_range_toEuclideanLin_iff {ι : Type*} [Fintype ι] {d : ℕ}
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ) {κ : Type*}
    (X : Matrix ι κ ℂ) :
    (∀ j : κ, WithLp.toLp 2 (X.col j) ∈ LinearMap.range V.toEuclideanLin) ↔
      ∃ Y : Matrix (Fin d) κ ℂ, V * Y = X := by
  refine ⟨fun hcols ↦ ⟨Vᴴ * X, ?_⟩, fun ⟨Y, hY⟩ j ↦ ⟨WithLp.toLp 2 (Y.col j), ?_⟩⟩
  · ext i j
    obtain ⟨y, hy⟩ := hcols j
    have hy' : V *ᵥ y.ofLp = X.col j := congr_arg WithLp.ofLp hy
    have hVHY : (Vᴴ * X).col j = y.ofLp := by
      have h1 : Vᴴ *ᵥ (X.col j) = y.ofLp := by
        rw [← hy', mulVec_mulVec, mem_stiefelSet_iff.mp hV, one_mulVec]
      ext r
      have hr := congr_fun h1 r
      simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply] using hr
    have hmul : (V * (Vᴴ * X)) i j = (V *ᵥ (Vᴴ * X).col j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hVHY, hy', col_apply]
  · subst hY
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Every subspace `S : Submodule ℂ (EuclideanSpace ℂ ι)` admits an orthonormal frame matrix
`V ∈ stiefelSet ι (Fin (Module.finrank ℂ S)) ℂ` with `LinearMap.range V.toEuclideanLin = S`.
-/
theorem exists_stiefelSet_range_eq {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    ∃ V ∈ stiefelSet ι (Fin (Module.finrank ℂ S)) ℂ,
      LinearMap.range V.toEuclideanLin = S := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S := stdOrthonormalBasis ℂ S
  let V : Matrix ι (Fin (Module.finrank ℂ S)) ℂ := Matrix.of fun i r ↦ (b r : EuclideanSpace ℂ ι) i
  have hV : V ∈ stiefelSet ι (Fin (Module.finrank ℂ S)) ℂ := by
    rw [mem_stiefelSet_iff]
    ext r₁ r₂
    have horth := orthonormal_iff_ite.mp b.orthonormal r₁ r₂
    have hinner : ⟪(b r₁ : EuclideanSpace ℂ ι), (b r₂ : EuclideanSpace ℂ ι)⟫_ℂ =
        ⟪b r₁, b r₂⟫_ℂ := Submodule.coe_inner S (b r₁) (b r₂)
    rw [← hinner, PiLp.inner_apply] at horth
    simpa [V, Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
      using horth
  refine ⟨V, hV, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    have hlin : V.toEuclideanLin y = ∑ r, y r • (b r : EuclideanSpace ℂ ι) := by
      ext i; simp [V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    exact hlin ▸ S.sum_mem fun r _ ↦ S.smul_mem (y r) (b r).property
  · intro x hx
    refine ⟨WithLp.toLp 2 (b.repr ⟨x, hx⟩), ?_⟩
    have hsum := congr_arg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at hsum
    ext i
    simpa [V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congr_fun (congr_arg WithLp.ofLp hsum) i

/-- **Quadratic-form compression identity along a frame `V`**: for `X = V * Y`,
`Xᴴ * A * X = Yᴴ * (Vᴴ * A * V) * Y`. -/
theorem conjTranspose_mul_mul_frame_mul {ι κ : Type*} [Fintype ι] {d : ℕ}
    (V : Matrix ι (Fin d) ℂ) (A : Matrix ι ι ℂ) (Y : Matrix (Fin d) κ ℂ) :
    (V * Y)ᴴ * A * (V * Y) = Yᴴ * (Vᴴ * A * V) * Y := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Isometric-frame homeomorphism**: given `V ∈ stiefelSet ι (Fin d) ℂ` whose Euclidean
range equals `S`, left multiplication `Y ↦ V * Y` maps
`weightedComplexStiefelSet (Vᴴ * B * V) κ` homeomorphically onto
`subspaceWeightedStiefelSet S B κ`, with inverse `X ↦ Vᴴ * X`. -/
noncomputable def subspaceWeightedStiefelHomeomorph {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {d : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)} (B : Matrix ι ι ℂ)
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) :
    weightedComplexStiefelSet (Vᴴ * B * V) κ ≃ₜ subspaceWeightedStiefelSet S B κ where
  toFun Y := ⟨V * Y.val, by
    rw [mem_subspaceWeightedStiefelSet_iff]
    refine ⟨fun j ↦ (Submodule.ext_iff.mp hrange _).mp
      ((col_toLp_mem_range_toEuclideanLin_iff hV (V * Y.val)).mpr ⟨Y.val, rfl⟩ j), ?_⟩
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using
      mem_weightedComplexStiefelSet_iff.mp Y.property⟩
  invFun X := ⟨Vᴴ * X.val, by
    obtain ⟨hcols, hXBX⟩ := mem_subspaceWeightedStiefelSet_iff.mp X.property
    have hcols' : ∀ j : κ, WithLp.toLp 2 (X.val.col j) ∈ LinearMap.range V.toEuclideanLin :=
      fun j ↦ (Submodule.ext_iff.mp hrange _).mpr (hcols j)
    obtain ⟨Y, hVY⟩ := (col_toLp_mem_range_toEuclideanLin_iff hV X.val).mp hcols'
    have hY : Vᴴ * X.val = Y := by
      rw [← hVY, ← Matrix.mul_assoc, mem_stiefelSet_iff.mp hV, Matrix.one_mul]
    rw [mem_weightedComplexStiefelSet_iff, hY]
    simpa only [← hVY, conjTranspose_mul, Matrix.mul_assoc] using hXBX⟩
  left_inv Y := by
    apply Subtype.ext
    dsimp only
    rw [← Matrix.mul_assoc, mem_stiefelSet_iff.mp hV, Matrix.one_mul]
  right_inv X := by
    apply Subtype.ext
    obtain ⟨hcols, -⟩ := mem_subspaceWeightedStiefelSet_iff.mp X.property
    have hcols' : ∀ j : κ, WithLp.toLp 2 (X.val.col j) ∈ LinearMap.range V.toEuclideanLin :=
      fun j ↦ (Submodule.ext_iff.mp hrange _).mpr (hcols j)
    obtain ⟨Y, hVY⟩ := (col_toLp_mem_range_toEuclideanLin_iff hV X.val).mp hcols'
    dsimp only
    calc V * (Vᴴ * X.val) = V * ((Vᴴ * V) * Y) := by rw [← hVY, Matrix.mul_assoc]
      _ = X.val := by rw [mem_stiefelSet_iff.mp hV, Matrix.one_mul, hVY]
  continuous_toFun := by
    exact (continuous_const.matrix_mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    exact (continuous_const.matrix_mul continuous_subtypeVal).subtype_mk _

private lemma posDef_frame_conjTranspose_mul_mul {ι : Type*} [Fintype ι] {d : ℕ}
    {B : Matrix ι ι ℂ} (hB : B.PosDef) {V : Matrix ι (Fin d) ℂ}
    (hV : V ∈ stiefelSet ι (Fin d) ℂ) : (Vᴴ * B * V).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_mul V hB.isHermitian)
    fun x hx ↦ ?_
  have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (Vᴴ * V) *ᵥ x := by rw [mem_stiefelSet_iff.mp hV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ x) := (mulVec_mulVec x Vᴴ V).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hdot : star x ⬝ᵥ ((Vᴴ * B * V) *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (B *ᵥ (V *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]; simp [mulVec_mulVec]
  exact hdot ▸ (posDef_iff_dotProduct_mulVec.mp hB).2 hVx

/-- `Matrix.subspaceWeightedStiefelSet S B κ` is closed in `Matrix ι κ ℂ`. -/
theorem isClosed_subspaceWeightedStiefelSet {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Matrix ι ι ℂ) :
    IsClosed (subspaceWeightedStiefelSet S B κ) := by
  have h1 : IsClosed {X : Matrix ι κ ℂ | ∀ j : κ, WithLp.toLp 2 (X.col j) ∈ S} := by
    rw [show {X : Matrix ι κ ℂ | ∀ j : κ, WithLp.toLp 2 (X.col j) ∈ S} =
        ⋂ j : κ, (fun X : Matrix ι κ ℂ ↦ (WithLp.toLp 2 (X.col j) : EuclideanSpace ℂ ι)) ⁻¹' S
      by ext X; simp]
    exact isClosed_iInter fun j ↦ S.isClosed_of_finiteDimensional.preimage <|
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i))
  exact h1.inter (isClosed_weightedComplexStiefelSet B)

/-- For positive-definite `B`, `subspaceWeightedStiefelSet S B κ` is compact. -/
theorem isCompact_subspaceWeightedStiefelSet {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    IsCompact (subspaceWeightedStiefelSet S B κ) := by
  classical
  obtain ⟨V, hV, hrange⟩ := exists_stiefelSet_range_eq S
  let e := subspaceWeightedStiefelHomeomorph (κ := κ) B hV hrange
  have _ : CompactSpace (weightedComplexStiefelSet (Vᴴ * B * V) κ) :=
    isCompact_iff_compactSpace.mp
      (isCompact_weightedComplexStiefelSet (posDef_frame_conjTranspose_mul_mul hB hV))
  exact isCompact_iff_compactSpace.mpr e.compactSpace

/-- For positive-definite `B`, `subspaceWeightedStiefelSet S B κ` is nonempty if and only if
`Fintype.card κ ≤ Module.finrank ℂ S`. -/
theorem nonempty_subspaceWeightedStiefelSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ ι)) {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    (subspaceWeightedStiefelSet S B κ).Nonempty ↔ Fintype.card κ ≤ Module.finrank ℂ S := by
  classical
  obtain ⟨V, hV, hrange⟩ := exists_stiefelSet_range_eq S
  rw [← nonempty_coe_sort,
    (subspaceWeightedStiefelHomeomorph (κ := κ) B hV hrange).symm.nonempty_congr,
    nonempty_coe_sort, nonempty_weightedComplexStiefelSet_iff
      (posDef_frame_conjTranspose_mul_mul hB hV), Fintype.card_fin]

/-- For positive-definite `B`, `subspaceWeightedStiefelSet S B κ` is path connected whenever
`Fintype.card κ ≤ Module.finrank ℂ S`. -/
theorem isPathConnected_subspaceWeightedStiefelSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ ι)) {B : Matrix ι ι ℂ} (hB : B.PosDef)
    (hle : Fintype.card κ ≤ Module.finrank ℂ S) :
    IsPathConnected (subspaceWeightedStiefelSet S B κ) := by
  classical
  obtain ⟨V, hV, hrange⟩ := exists_stiefelSet_range_eq S
  have hpath := isPathConnected_weightedComplexStiefelSet (κ := κ)
    (posDef_frame_conjTranspose_mul_mul hB hV) (by simpa using hle)
  have himg : (fun Y : Matrix (Fin (Module.finrank ℂ S)) κ ℂ ↦ V * Y) ''
      weightedComplexStiefelSet (Vᴴ * B * V) κ = subspaceWeightedStiefelSet S B κ := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      dsimp only
      rw [mem_subspaceWeightedStiefelSet_iff]
      refine ⟨fun j ↦ (Submodule.ext_iff.mp hrange _).mp
        ((col_toLp_mem_range_toEuclideanLin_iff hV (V * Y)).mpr ⟨Y, rfl⟩ j), ?_⟩
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using
        mem_weightedComplexStiefelSet_iff.mp hY
    · intro hX
      obtain ⟨hcols, hXBX⟩ := mem_subspaceWeightedStiefelSet_iff.mp hX
      have hcols' : ∀ j : κ, WithLp.toLp 2 (X.col j) ∈ LinearMap.range V.toEuclideanLin :=
        fun j ↦ (Submodule.ext_iff.mp hrange _).mpr (hcols j)
      obtain ⟨Y, rfl⟩ := (col_toLp_mem_range_toEuclideanLin_iff hV X).mp hcols'
      refine ⟨Y, ?_, rfl⟩
      rw [mem_weightedComplexStiefelSet_iff]
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using hXBX
  exact himg ▸ hpath.image (continuous_const.matrix_mul continuous_id)

end SubspaceWeightedStiefel

/-! ### 5. First-Order Exponential Stationarity and Block Diagonalization -/

section Stationarity

open scoped Matrix.Norms.Operator in
private lemma exp_ofReal_smul_skewHermitian_mul_mem_stiefelSet {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq κ] {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) {U : Matrix ι κ ℂ}
    (hU : U ∈ stiefelSet ι κ ℂ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • K) * U ∈ stiefelSet ι κ ℂ := by
  have hskew : (t : ℂ) • K ∈ skewAdjoint (Matrix ι ι ℂ) := by
    rw [skewAdjoint.mem_iff, star_smul, RCLike.star_def, Complex.conj_ofReal,
      star_eq_conjTranspose, hK, smul_neg]
  have hQ : NormedSpace.exp ((t : ℂ) • K) ∈ unitaryGroup ι ℂ :=
    @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (Matrix ι ι ℂ) _ _ _ _
      (Matrix.linftyOpContinuousStar ι ℂ) _ hskew
  have hQ' : (NormedSpace.exp ((t : ℂ) • K))ᴴ * NormedSpace.exp ((t : ℂ) • K) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  rw [mem_stiefelSet_iff, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ U, hQ', Matrix.one_mul, mem_stiefelSet_iff.mp hU]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_ofReal_smul_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • K)) K 0 := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℂ) K (0 : ℂ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  exact ((hexp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt Complex.ofReal_zero).congr_deriv (one_smul ℂ K)

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_trace_exp_curve {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℂ) {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) (U₀ : Matrix ι κ ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ ((NormedSpace.exp ((t : ℂ) • K) * U₀)ᴴ * A *
        (NormedSpace.exp ((t : ℂ) • K) * U₀)).trace)
      ((U₀ᴴ * (A * K - K * A) * U₀).trace) 0 := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := .restrictScalars ℝ ℂ _
  have hrew : (fun t : ℝ ↦ ((NormedSpace.exp ((t : ℂ) • K) * U₀)ᴴ * A *
      (NormedSpace.exp ((t : ℂ) • K) * U₀)).trace) = fun t : ℝ ↦
        (U₀ᴴ * (NormedSpace.exp ((t : ℂ) • (-K)) * A *
          NormedSpace.exp ((t : ℂ) • K)) * U₀).trace := by
    funext t
    have hconj : (NormedSpace.exp ((t : ℂ) • K))ᴴ = NormedSpace.exp ((t : ℂ) • (-K)) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        hK, smul_neg]
    simp only [conjTranspose_mul, hconj, Matrix.mul_assoc]
  rw [hrew]
  have hd1 := (hasDerivAt_exp_ofReal_smul_zero (-K)).mul_const A
  have hd2 := hasDerivAt_exp_ofReal_smul_zero K
  have hprod : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • (-K)) * A * NormedSpace.exp ((t : ℂ) • K))
      ((-K) * A * (NormedSpace.exp (((0 : ℝ) : ℂ) • K)) +
        (NormedSpace.exp (((0 : ℝ) : ℂ) • (-K)) * A) * K) 0 :=
    hd1.mul hd2
  have hprod' : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • (-K)) * A * NormedSpace.exp ((t : ℂ) • K))
      (A * K - K * A) 0 := by
    refine hprod.congr_deriv ?_
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    noncomm_ring
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ (U₀ᴴ * M * U₀).trace
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := Llin.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt 0 hprod'

private lemma hasDerivAt_normSq_of_hasDerivAt_zero {g : ℝ → ℂ} {w : ℂ} (hg : HasDerivAt g w 0) :
    HasDerivAt (fun t : ℝ ↦ ‖g t‖ ^ 2) (2 * (star (g 0) * w).re) 0 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (g t).re ^ 2 + (g t).im ^ 2)
      (2 * (g 0).re ^ (2 - 1) * w.re + 2 * (g 0).im ^ (2 - 1) * w.im) 0 :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg).pow 2)
  have hfun : (fun t : ℝ ↦ (g t).re ^ 2 + (g t).im ^ 2) = fun t ↦ ‖g t‖ ^ 2 := by
    funext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hfun] at hsq
  refine hsq.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma eq_zero_of_re_trace_conjTranspose_mul_self_le_zero {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℂ} (hZ : (Zᴴ * Z).trace.re ≤ 0) : Z = 0 := by
  have htr : (Zᴴ * Z).trace.re = ∑ i : ι, ∑ j : ι, ‖Z j i‖ ^ 2 := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      Complex.conj_mul', Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : ∑ i : ι, ∑ j : ι, ‖Z j i‖ ^ 2 = 0 :=
    le_antisymm (htr ▸ hZ) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖Z b a‖).mp hsum j (Finset.mem_univ j)
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg ‖Z b j‖).mp hj i (Finset.mem_univ i)

private lemma isHermitian_star_smul_add_smul_conjTranspose {ι : Type*} (z : ℂ)
    (A : Matrix ι ι ℂ) : (star z • A + z • Aᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_star,
    conjTranspose_conjTranspose, add_comm]

/-- **First-order Riemannian stationarity on `stiefelSet`**: if
`U₀ ∈ stiefelSet ι κ ℂ` is a local extremum (`IsLocalExtrOn`, hence in particular any
`IsLocalMinOn` or `IsLocalMaxOn`) of `U ↦ ‖(Uᴴ * A * U).trace‖` on `stiefelSet ι κ ℂ`,
then for `H := star (U₀ᴴ * A * U₀).trace • A + (U₀ᴴ * A * U₀).trace • Aᴴ` one has the
tangent-vanishing stationarity equation `H * U₀ = U₀ * (U₀ᴴ * H * U₀)`. -/
theorem stationarity_of_isLocalExtr_norm_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℂ} {U₀ : Matrix ι κ ℂ}
    (hU₀ : U₀ ∈ stiefelSet ι κ ℂ)
    (hextr : IsLocalExtrOn (fun U : Matrix ι κ ℂ ↦ ‖(Uᴴ * A * U).trace‖)
      (stiefelSet ι κ ℂ) U₀) :
    let H := star (U₀ᴴ * A * U₀).trace • A + (U₀ᴴ * A * U₀).trace • Aᴴ
    H * U₀ = U₀ * (U₀ᴴ * H * U₀) := by
  classical
  intro H
  have hH_herm : H.IsHermitian := isHermitian_star_smul_add_smul_conjTranspose _ A
  have hextr_sq : IsLocalExtrOn (fun U : Matrix ι κ ℂ ↦ ‖(Uᴴ * A * U).trace‖ ^ 2)
      (stiefelSet ι κ ℂ) U₀ := by
    have hmono : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Ici 0) :=
      fun a ha _ _ hab ↦ sq_le_sq' (by linarith [mem_Ici.mp ha]) hab
    rcases hextr with hmin | hmax
    · exact Or.inl <| hmin.mono fun _ hU ↦ hmono (norm_nonneg _) (norm_nonneg _) hU
    · exact Or.inr <| hmax.mono fun _ hU ↦ hmono (norm_nonneg _) (norm_nonneg _) hU
  let P : Matrix ι ι ℂ := U₀ * U₀ᴴ
  have hPH : P.IsHermitian := by
    dsimp only [P]; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hskew_zero : ∀ K : Matrix ι ι ℂ, Kᴴ = -K → ((P * H - H * P) * K).trace.re = 0 := by
    intro K hK
    let γ : ℝ → Matrix ι κ ℂ := fun t ↦ NormedSpace.exp ((t : ℂ) • K) * U₀
    have hγ0 : γ 0 = U₀ := by simp [γ]
    have hγ_cont : Continuous γ := by
      open scoped Matrix.Norms.Operator in
      let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
      exact (NormedSpace.exp_continuous.comp
        (Complex.continuous_ofReal.smul continuous_const)).matrix_mul continuous_const
    have hloc : IsLocalExtr (fun t : ℝ ↦ ‖((γ t)ᴴ * A * γ t).trace‖ ^ 2) 0 := by
      have hsub : (univ : Set ℝ) ⊆ γ ⁻¹' stiefelSet ι κ ℂ :=
        fun t _ ↦ exp_ofReal_smul_skewHermitian_mul_mem_stiefelSet hK hU₀ t
      have hextr_univ := IsLocalExtrOn.comp_continuousOn γ (b := (0 : ℝ))
        (hγ0.symm ▸ hextr_sq) hsub hγ_cont.continuousOn (mem_univ 0)
      exact isLocalExtrOn_univ_iff.mp hextr_univ
    have hderiv_sq := hasDerivAt_normSq_of_hasDerivAt_zero (hasDerivAt_trace_exp_curve A hK U₀)
    have hf0 : 2 * (star ((γ 0)ᴴ * A * γ 0).trace * (U₀ᴴ * (A * K - K * A) * U₀).trace).re = 0 := by
      have hd := hloc.deriv_eq_zero
      rwa [hderiv_sq.deriv] at hd
    rw [hγ0] at hf0
    have hre0 : (star (U₀ᴴ * A * U₀).trace * (U₀ᴴ * (A * K - K * A) * U₀).trace).re = 0 := by
      linarith
    set z₀ : ℂ := (U₀ᴴ * A * U₀).trace
    have htr1 : star z₀ * (U₀ᴴ * (A * K - K * A) * U₀).trace =
        ((P * (star z₀ • A) - (star z₀ • A) * P) * K).trace := by
      have hcyc : (U₀ᴴ * (A * K - K * A) * U₀).trace = (P * (A * K) - P * (K * A)).trace := by
        rw [trace_mul_cycle U₀ᴴ, Matrix.mul_assoc U₀, Matrix.mul_sub, Matrix.mul_sub]
        simp only [P, Matrix.mul_assoc]
      rw [hcyc, trace_sub, mul_sub, Matrix.sub_mul, trace_sub]
      congr 1
      · rw [← smul_eq_mul, ← trace_smul]
        congr 1
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      · have hpk : (P * (K * A)).trace = (A * P * K).trace := by
          rw [← Matrix.mul_assoc P K A, trace_mul_cycle P K A]
        rw [hpk, ← smul_eq_mul, ← trace_smul]
        congr 1
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have htr2 : (((P * (z₀ • Aᴴ) - (z₀ • Aᴴ) * P) * K).trace).re =
        (((P * (star z₀ • A) - (star z₀ • A) * P) * K).trace).re := by
      have hconj := Complex.conj_re (((P * (star z₀ • A) - (star z₀ • A) * P) * K).trace)
      rw [← RCLike.star_def, ← trace_conjTranspose] at hconj
      have hct : (((P * (star z₀ • A) - (star z₀ • A) * P) * K)ᴴ).trace =
          ((P * (z₀ • Aᴴ) - (z₀ • Aᴴ) * P) * K).trace := by
        have hsub_ct : (P * (star z₀ • A) - (star z₀ • A) * P)ᴴ =
            (z₀ • Aᴴ) * P - P * (z₀ • Aᴴ) := by
          generalize hP_gen : P = M
          have hMH : Mᴴ = M := hP_gen ▸ hPH.eq
          rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_smul,
            star_star, hMH]
        rw [conjTranspose_mul, hK, hsub_ct, trace_mul_comm (-K)]
        congr 1; noncomm_ring
      rwa [hct] at hconj
    have hsum_H : (P * H - H * P) * K =
        (P * (star z₀ • A) - (star z₀ • A) * P) * K +
          (P * (z₀ • Aᴴ) - (z₀ • Aᴴ) * P) * K := by dsimp only [H]; noncomm_ring
    rw [hsum_H, trace_add, Complex.add_re, htr2, ← htr1, hre0, add_zero]
  let K₀ : Matrix ι ι ℂ := P * H - H * P
  have hK₀ : K₀ᴴ = -K₀ := by
    change (P * H - H * P)ᴴ = -(P * H - H * P)
    generalize hP_gen : P = M
    have hMH : Mᴴ = M := hP_gen ▸ hPH.eq
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH_herm.eq, hMH]; abel
  have hcomm : P * H = H * P := sub_eq_zero.mp <|
    eq_zero_of_re_trace_conjTranspose_mul_self_le_zero (Z := K₀) <| by
      rw [hK₀, Matrix.neg_mul, trace_neg, Complex.neg_re, hskew_zero K₀ hK₀, neg_zero]
  calc H * U₀ = (H * P) * U₀ := by
        dsimp only [P]; rw [Matrix.mul_assoc, Matrix.mul_assoc, mem_stiefelSet_iff.mp hU₀,
          Matrix.mul_one]
    _ = U₀ * (U₀ᴴ * H * U₀) := by rw [← hcomm]; dsimp only [P]; simp only [Matrix.mul_assoc]

/-- **First-order stationarity and Hermitian block diagonalization on `stiefelSet`**:
if `U₀ ∈ stiefelSet ι κ ℂ` is a local extremum (`IsLocalExtrOn`, e.g., `IsLocalMinOn` or
`IsLocalMaxOn`) of `U ↦ ‖(Uᴴ * A * U).trace‖` on `stiefelSet ι κ ℂ`, then for
`H := star (U₀ᴴ * A * U₀).trace • A + (U₀ᴴ * A * U₀).trace • Aᴴ` one has
`H * U₀ = U₀ * (U₀ᴴ * H * U₀)` and there exist `Q ∈ unitaryGroup κ ℂ` and `lam : κ → ℝ` such that
`U₁ := U₀ * Q ∈ stiefelSet ι κ ℂ` satisfies
`H * U₁ = U₁ * diagonal (fun j ↦ (lam j : ℂ))`. -/
theorem exists_unitary_mul_diag_eigen_of_isLocalExtr_norm_trace {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {U₀ : Matrix ι κ ℂ}
    (hU₀ : U₀ ∈ stiefelSet ι κ ℂ)
    (hextr : IsLocalExtrOn (fun U : Matrix ι κ ℂ ↦ ‖(Uᴴ * A * U).trace‖)
      (stiefelSet ι κ ℂ) U₀) :
    let H := star (U₀ᴴ * A * U₀).trace • A + (U₀ᴴ * A * U₀).trace • Aᴴ
    H * U₀ = U₀ * (U₀ᴴ * H * U₀) ∧
      ∃ Q ∈ unitaryGroup κ ℂ, ∃ lam : κ → ℝ,
        let U₁ := U₀ * Q
        U₁ ∈ stiefelSet ι κ ℂ ∧ H * U₁ = U₁ * diagonal (fun j ↦ (lam j : ℂ)) := by
  intro H
  have hstat : H * U₀ = U₀ * (U₀ᴴ * H * U₀) := stationarity_of_isLocalExtr_norm_trace hU₀ hextr
  have hH_herm : H.IsHermitian := isHermitian_star_smul_add_smul_conjTranspose _ A
  have hM_herm : (U₀ᴴ * H * U₀).IsHermitian := isHermitian_conjTranspose_mul_mul U₀ hH_herm
  let Q : Matrix κ κ ℂ := hM_herm.eigenvectorUnitary
  have hQ_mem : Q ∈ unitaryGroup κ ℂ := hM_herm.eigenvectorUnitary.property
  let lam : κ → ℝ := hM_herm.eigenvalues
  refine ⟨hstat, Q, hQ_mem, lam,
    mul_mem_stiefelSet_of_mem_unitaryGroup hU₀ hQ_mem, ?_⟩
  have hspec : (U₀ᴴ * H * U₀) * Q = Q * diagonal (fun j ↦ (lam j : ℂ)) := by
    have h1 : U₀ᴴ * H * U₀ = Q * diagonal (fun j ↦ (lam j : ℂ)) * star Q := by
      simpa only [Q, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hM_herm.spectral_theorem
    calc (U₀ᴴ * H * U₀) * Q
        = Q * diagonal (fun j ↦ (lam j : ℂ)) * (star Q * Q) := by
          nth_rw 1 [h1]; simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun j ↦ (lam j : ℂ)) := by
          rw [mem_unitaryGroup_iff'.mp hQ_mem, Matrix.mul_one]
  calc H * (U₀ * Q) = (H * U₀) * Q := (Matrix.mul_assoc H U₀ Q).symm
    _ = U₀ * ((U₀ᴴ * H * U₀) * Q) := by rw [hstat, Matrix.mul_assoc]
    _ = (U₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) := by
        rw [hspec, Matrix.mul_assoc]

/-- **First-order stationarity and generalized block diagonalization on
`weightedComplexStiefelSet`**: for positive-definite `B` (`hB : B.PosDef`), if
`X₀ ∈ weightedComplexStiefelSet B κ` is a local extremum (`IsLocalExtrOn`) of
`X ↦ ‖(Xᴴ * A * X).trace‖` on `weightedComplexStiefelSet B κ`, then for
`H := star (X₀ᴴ * A * X₀).trace • A + (X₀ᴴ * A * X₀).trace • Aᴴ` one has
`H * X₀ = B * X₀ * (X₀ᴴ * H * X₀)` and there exist `Q ∈ unitaryGroup κ ℂ` and `lam : κ → ℝ`
such that `X₁ := X₀ * Q ∈ weightedComplexStiefelSet B κ` satisfies
`H * X₁ = B * X₁ * diagonal (fun j ↦ (lam j : ℂ))`. -/
theorem weighted_stationarity_of_isLocalExtr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {B : Matrix ι ι ℂ} (hB : B.PosDef) (A : Matrix ι ι ℂ)
    {X₀ : Matrix ι κ ℂ} (hX₀ : X₀ ∈ weightedComplexStiefelSet B κ)
    (hextr : IsLocalExtrOn (fun X : Matrix ι κ ℂ ↦ ‖(Xᴴ * A * X).trace‖)
      (weightedComplexStiefelSet B κ) X₀) :
    let H := star (X₀ᴴ * A * X₀).trace • A + (X₀ᴴ * A * X₀).trace • Aᴴ
    H * X₀ = B * X₀ * (X₀ᴴ * H * X₀) ∧
      ∃ Q ∈ unitaryGroup κ ℂ, ∃ lam : κ → ℝ,
        let X₁ := X₀ * Q
        X₁ ∈ weightedComplexStiefelSet B κ ∧
          H * X₁ = B * X₁ * diagonal (fun j ↦ (lam j : ℂ)) := by
  classical
  intro H
  let S : Matrix ι ι ℂ := CFC.sqrt B
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hSinv_herm : S⁻¹.IsHermitian := hS_herm.inv
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_unit : IsUnit S.det :=
    (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  let U₀ : Matrix ι κ ℂ := S * X₀
  have hU₀ : U₀ ∈ stiefelSet ι κ ℂ := by
    rw [mem_stiefelSet_iff]
    dsimp only [U₀]
    rw [conjTranspose_mul, hS_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc S S X₀, hS_sq,
      ← Matrix.mul_assoc, mem_weightedComplexStiefelSet_iff.mp hX₀]
  have hX₀_eq : S⁻¹ * U₀ = X₀ := by
    dsimp only [U₀]; rw [← Matrix.mul_assoc, nonsing_inv_mul _ hS_unit, Matrix.one_mul]
  let A' : Matrix ι ι ℂ := S⁻¹ * A * S⁻¹
  have hcomp_eq : ∀ U : Matrix ι κ ℂ, (S⁻¹ * U)ᴴ * A * (S⁻¹ * U) = Uᴴ * A' * U := fun U ↦ by
    dsimp only [A']; simp only [conjTranspose_mul, hSinv_herm.eq, Matrix.mul_assoc]
  have hextr' : IsLocalExtrOn (fun U : Matrix ι κ ℂ ↦ ‖(Uᴴ * A' * U).trace‖)
      (stiefelSet ι κ ℂ) U₀ := by
    let φ : Matrix ι κ ℂ → Matrix ι κ ℂ := fun U ↦ S⁻¹ * U
    have hφU₀ : φ U₀ = X₀ := hX₀_eq
    have hsub : stiefelSet ι κ ℂ ⊆ φ ⁻¹' weightedComplexStiefelSet B κ := by
      intro U hU
      rw [mem_preimage, image_inv_sqrt_stiefelSet hB]
      exact ⟨U, hU, rfl⟩
    have hpull := IsLocalExtrOn.comp_continuousOn φ (b := U₀) (hφU₀.symm ▸ hextr) hsub
      (continuous_const.matrix_mul continuous_id).continuousOn hU₀
    have hfun : ((fun X : Matrix ι κ ℂ ↦ ‖(Xᴴ * A * X).trace‖) ∘ φ) =
        fun U : Matrix ι κ ℂ ↦ ‖(Uᴴ * A' * U).trace‖ := by
      funext U; simp only [Function.comp_apply, φ, hcomp_eq]
    rwa [hfun] at hpull
  obtain ⟨hstatU, Q, hQ_mem, lam, -, hdiagU⟩ :=
    exists_unitary_mul_diag_eigen_of_isLocalExtr_norm_trace hU₀ hextr'
  have htr_eq : (U₀ᴴ * A' * U₀).trace = (X₀ᴴ * A * X₀).trace := by rw [← hcomp_eq U₀, hX₀_eq]
  let H' : Matrix ι ι ℂ := star (U₀ᴴ * A' * U₀).trace • A' + (U₀ᴴ * A' * U₀).trace • A'ᴴ
  have hH'_eq : H' = S⁻¹ * H * S⁻¹ := by
    dsimp only [H', H, A']
    have hA'_ct : (S⁻¹ * A * S⁻¹)ᴴ = S⁻¹ * Aᴴ * S⁻¹ := by
      simp only [conjTranspose_mul, hSinv_herm.eq, Matrix.mul_assoc]
    rw [htr_eq, hA'_ct, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hU₀H'U₀ : U₀ᴴ * H' * U₀ = X₀ᴴ * H * X₀ := by
    rw [hH'_eq]; dsimp only [U₀]; rw [conjTranspose_mul, hS_herm.eq]
    calc (X₀ᴴ * S) * (S⁻¹ * H * S⁻¹) * (S * X₀)
        = X₀ᴴ * (S * S⁻¹) * H * (S⁻¹ * S) * X₀ := by simp only [Matrix.mul_assoc]
      _ = X₀ᴴ * H * X₀ := by
        rw [mul_nonsing_inv _ hS_unit, nonsing_inv_mul _ hS_unit, Matrix.mul_one, Matrix.mul_one]
  have hstatX : H * X₀ = B * X₀ * (X₀ᴴ * H * X₀) := by
    have h1 : H' * U₀ = U₀ * (X₀ᴴ * H * X₀) := by
      change H' * U₀ = U₀ * (U₀ᴴ * H' * U₀) at hstatU
      rwa [hU₀H'U₀] at hstatU
    rw [hH'_eq] at h1
    have h2 := congr_arg (S * ·) h1
    have hlhs : S * (S⁻¹ * H * S⁻¹ * U₀) = H * X₀ := by
      calc S * (S⁻¹ * H * S⁻¹ * U₀) = (S * S⁻¹) * H * (S⁻¹ * U₀) := by simp only [Matrix.mul_assoc]
        _ = H * X₀ := by rw [mul_nonsing_inv _ hS_unit, Matrix.one_mul, hX₀_eq]
    have hrhs : S * (U₀ * (X₀ᴴ * H * X₀)) = B * X₀ * (X₀ᴴ * H * X₀) := by
      dsimp only [U₀]
      calc S * (S * X₀ * (X₀ᴴ * H * X₀)) = (S * S) * X₀ * (X₀ᴴ * H * X₀) := by
            simp only [Matrix.mul_assoc]
        _ = B * X₀ * (X₀ᴴ * H * X₀) := by rw [hS_sq]
    rwa [hlhs, hrhs] at h2
  refine ⟨hstatX, Q, hQ_mem, lam,
    mul_mem_weightedComplexStiefelSet_of_mem_unitaryGroup hX₀ hQ_mem, ?_⟩
  have hdiag1 : S⁻¹ * H * S⁻¹ * (U₀ * Q) = (U₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) := by
    change H' * (U₀ * Q) = (U₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) at hdiagU
    rwa [hH'_eq] at hdiagU
  have h2 := congr_arg (S * ·) hdiag1
  have hlhs : S * (S⁻¹ * H * S⁻¹ * (U₀ * Q)) = H * (X₀ * Q) := by
    calc S * (S⁻¹ * H * S⁻¹ * (U₀ * Q)) = (S * S⁻¹) * H * (S⁻¹ * U₀) * Q := by
          simp only [Matrix.mul_assoc]
      _ = H * (X₀ * Q) := by
        rw [mul_nonsing_inv _ hS_unit, Matrix.one_mul, hX₀_eq, Matrix.mul_assoc]
  have hrhs : S * (U₀ * Q * diagonal (fun j ↦ (lam j : ℂ))) =
      B * (X₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) := by
    dsimp only [U₀]
    calc S * (S * X₀ * Q * diagonal (fun j ↦ (lam j : ℂ))) =
          (S * S) * (X₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = B * (X₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) := by rw [hS_sq]
  rwa [hlhs, hrhs] at h2

end Stationarity

/-! ### 6. Concrete Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `2 × 1` complex Stiefel witness and `2 × 3` empty-set witness verifying non-vacuity
and non-tautology of `stiefelSet` and `weightedComplexStiefelSet`. -/
theorem stiefelSet_witness_fin2 :
    (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℂ) else 0) ∈
        stiefelSet (Fin 2) (Fin 1) ℂ ∧
      (0 : Matrix (Fin 2) (Fin 1) ℂ) ∉ stiefelSet (Fin 2) (Fin 1) ℂ ∧
      stiefelSet (Fin 2) (Fin 3) ℂ = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  · rw [mem_stiefelSet_iff]
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp at h00
  · rw [eq_empty_iff_forall_notMem]
    intro U hU
    have hle := (nonempty_stiefelSet_iff (ι := Fin 2) (κ := Fin 3) (𝕜 := ℂ)).mp ⟨U, hU⟩
    norm_num at hle

end Witnesses

end Matrix
