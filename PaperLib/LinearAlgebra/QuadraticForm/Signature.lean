module

public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Bilinear-Form and Block-Matrix Indices of Inertia

This module extends `Mathlib.LinearAlgebra.QuadraticForm.Signature`,
`TauCeti.LinearAlgebra.QuadraticForm.Signature`, and `TauCeti.LinearAlgebra.Matrix.Signature`
with bilinear-form and block-matrix indices of inertia (`sigPos`, `sigNeg`, `Matrix.signature`)
over commutative rings and linearly ordered fields:

- **Totally isotropic bounds and inertia sum**
  (`LinearMap.BilinForm.sigPos_add_sigNeg_of_nondegenerate`,
  `LinearMap.BilinForm.finrank_le_sigPos_of_isTotallyIsotropic`,
  `LinearMap.BilinForm.finrank_le_sigNeg_of_isTotallyIsotropic`, and
  `LinearMap.BilinForm.finrank_le_sigPos_and_sigNeg_of_isTotallyIsotropic`).
- **Orthogonal complementary splittings** (`LinearMap.BilinForm.isometryEquivOfIsComplOrthogonal`,
  `LinearMap.BilinForm.sigPos_of_isCompl_orthogonal`,
  `LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal`).
- **Symmetric matrix nondegeneracy and inverse-Gram invariance**
  (`Matrix.isSymm_toBilin'_of_isSymm`, `Matrix.nondegenerate_toBilin'_of_isUnit_det`,
  `Matrix.nondegenerate_toQuadraticForm'_of_isSymm`, `Matrix.sigPos_add_sigNeg_of_isSymm`,
  `Matrix.sigPos_inv_of_isSymm`, `Matrix.sigNeg_inv_of_isSymm`,
  `Matrix.signature_inv_of_isSymm`, `Matrix.sigPos_and_sigNeg_of_signature`,
  `Matrix.isUnit_det_inv`, `Matrix.isUnit_det_of_mul_eq_one`).
- **Two-block and dependent block-diagonal matrices** (`Matrix.sigPos_fromBlocks_zero`,
  `Matrix.sigNeg_fromBlocks_zero`, `Matrix.isSymm_blockDiagonal'`,
  `Matrix.isUnit_det_blockDiagonal'`, `Matrix.blockDiagonal'_inv`,
  `Matrix.nondegenerate_blockDiagonal'`, `Matrix.sigPos_blockDiagonal'`,
  `Matrix.sigNeg_blockDiagonal'`, `Matrix.signature_blockDiagonal'`).
- **Boundary and hyperbolic-plane witnesses** (`Matrix.sigPos_of_isEmpty`,
  `Matrix.sigNeg_of_isEmpty`, `Matrix.hyperbolicPlaneGram`, `Matrix.sigPos_hyperbolicPlaneGram`,
  `Matrix.sigNeg_hyperbolicPlaneGram`, `Matrix.signature_hyperbolicPlaneGram`,
  `Matrix.inv_hyperbolicPlaneGram`, `Matrix.finrank_isotropic_hyperbolicPlaneGram`).

## Main declarations

* `LinearMap.BilinForm.sigPos_add_sigNeg_of_nondegenerate`: for a symmetric nondegenerate bilinear
  form over a linearly ordered field, `sigPos + sigNeg = finrank`.
* `LinearMap.BilinForm.finrank_le_sigPos_of_isTotallyIsotropic`,
  `LinearMap.BilinForm.finrank_le_sigNeg_of_isTotallyIsotropic`,
  `LinearMap.BilinForm.finrank_le_sigPos_and_sigNeg_of_isTotallyIsotropic`: any totally isotropic
  subspace of a symmetric nondegenerate bilinear form over a linearly ordered field has dimension
  bounded above by both `sigPos` and `sigNeg`.
* `LinearMap.BilinForm.isometryEquivOfIsComplOrthogonal`,
  `LinearMap.BilinForm.sigPos_of_isCompl_orthogonal`,
  `LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal`: orthogonal complementary splitting isometry
  and additivity of `sigPos` and `sigNeg`.
* `Matrix.isSymm_toBilin'_of_isSymm`, `Matrix.nondegenerate_toBilin'_of_isUnit_det`,
  `Matrix.nondegenerate_toQuadraticForm'_of_isSymm`: symmetry and unit-determinant nondegeneracy
  of coordinate bilinear and quadratic forms over arbitrary commutative rings.
* `Matrix.isUnit_det_inv`, `Matrix.isUnit_det_of_mul_eq_one`, `Matrix.sigPos_add_sigNeg_of_isSymm`,
  `Matrix.sigPos_inv_of_isSymm`, `Matrix.sigNeg_inv_of_isSymm`,
  `Matrix.signature_inv_of_isSymm`, `Matrix.sigPos_and_sigNeg_of_signature`: inverse-Gram
  invariance of `sigPos`, `sigNeg`, and `Matrix.signature` for symmetric invertible matrices over
  any linearly ordered field.
* `Matrix.sigPos_fromBlocks_zero`, `Matrix.sigNeg_fromBlocks_zero`, `Matrix.isSymm_blockDiagonal'`,
  `Matrix.isUnit_det_blockDiagonal'`, `Matrix.blockDiagonal'_inv`,
  `Matrix.nondegenerate_blockDiagonal'`, `Matrix.sigPos_blockDiagonal'`,
  `Matrix.sigNeg_blockDiagonal'`, `Matrix.signature_blockDiagonal'`: symmetry, blockwise inversion,
  nondegeneracy, and additivity of inertia indices and signature for `Matrix.fromBlocks` and
  dependent `Matrix.blockDiagonal'`.
* `Matrix.sigPos_of_isEmpty`, `Matrix.sigNeg_of_isEmpty`, `Matrix.hyperbolicPlaneGram`,
  `Matrix.sigPos_hyperbolicPlaneGram`, `Matrix.sigNeg_hyperbolicPlaneGram`,
  `Matrix.signature_hyperbolicPlaneGram`, `Matrix.inv_hyperbolicPlaneGram`,
  `Matrix.finrank_isotropic_hyperbolicPlaneGram`: empty-index boundary identities and nontrivial
  hyperbolic-plane witnesses saturating the totally isotropic dimension bound.
-/

@[expose] public section

/-! ### Bilinear-form inertia, totally isotropic bounds, and orthogonal splittings -/

namespace LinearMap.BilinForm

section OrthogonalIsometry

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An orthogonal complementary decomposition `IsCompl S T` of a symmetric bilinear form induces a
quadratic-form isometry from the orthogonal product of the restrictions onto the ambient form. -/
noncomputable def isometryEquivOfIsComplOrthogonal {B : LinearMap.BilinForm R M} (hBs : B.IsSymm)
    {S T : Submodule R M} (hST : IsCompl S T) (hO : ∀ x ∈ S, ∀ y ∈ T, B x y = 0) :
    ((B.restrict S).toQuadraticMap.prod (B.restrict T).toQuadraticMap).IsometryEquiv
      B.toQuadraticMap where
  toLinearEquiv := Submodule.prodEquivOfIsCompl S T hST
  map_app' p := by
    change B (p.1.val + p.2.val) (p.1.val + p.2.val) = B p.1.val p.1.val + B p.2.val p.2.val
    simp only [map_add, LinearMap.add_apply, hO p.1.val p.1.property p.2.val p.2.property,
      hBs.eq p.2.val p.1.val]
    ring

@[simp]
theorem isometryEquivOfIsComplOrthogonal_apply {B : LinearMap.BilinForm R M} (hBs : B.IsSymm)
    {S T : Submodule R M} (hST : IsCompl S T) (hO : ∀ x ∈ S, ∀ y ∈ T, B x y = 0) (p : S × T) :
    isometryEquivOfIsComplOrthogonal hBs hST hO p = (p.1 : M) + (p.2 : M) :=
  rfl

end OrthogonalIsometry

section OrderedFieldBilin

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

/-- The positive and negative indices of inertia of a symmetric nondegenerate bilinear form over a
linearly ordered field sum to the dimension of the ambient space. (When `V` is not
finite-dimensional, both sides are `0` by convention.) -/
theorem sigPos_add_sigNeg_of_nondegenerate {B : LinearMap.BilinForm 𝕜 V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) :
    _root_.sigPos B.toQuadraticMap + _root_.sigNeg B.toQuadraticMap = Module.finrank 𝕜 V := by
  let _ : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  have hflip : LinearMap.flip B = B := LinearMap.ext₂ fun x y ↦ hBs.eq y x
  exact QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    (hB.toQuadraticMap hflip)

variable [FiniteDimensional 𝕜 V]

/-- Any totally isotropic subspace `W ≤ B.orthogonal W` for a symmetric nondegenerate bilinear form
over a linearly ordered field has dimension at most both the positive and negative indices of
inertia. -/
theorem finrank_le_sigPos_and_sigNeg_of_isTotallyIsotropic {B : LinearMap.BilinForm 𝕜 V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) {W : Submodule 𝕜 V} (hW : W ≤ B.orthogonal W) :
    Module.finrank 𝕜 W ≤ _root_.sigPos B.toQuadraticMap ∧
      Module.finrank 𝕜 W ≤ _root_.sigNeg B.toQuadraticMap := by
  have hzero : ∀ x ∈ W, B.toQuadraticMap x = 0 := fun x hx ↦ by
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
      (LinearMap.BilinForm.mem_orthogonal_iff.mp (hW hx)) x hx
  have hlePos := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := B.toQuadraticMap) (V := W) (fun x hx ↦ (hzero x hx).le)
  have hleNeg := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := -B.toQuadraticMap) (V := W) (fun x hx ↦ by simp [hzero x hx])
  rw [sigPos_neg] at hleNeg
  have hsum := sigPos_add_sigNeg_of_nondegenerate hBs hB
  omega

/-- Any totally isotropic subspace `W ≤ B.orthogonal W` for a symmetric nondegenerate bilinear form
over a linearly ordered field has dimension at most the positive index of inertia. -/
theorem finrank_le_sigPos_of_isTotallyIsotropic {B : LinearMap.BilinForm 𝕜 V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) {W : Submodule 𝕜 V} (hW : W ≤ B.orthogonal W) :
    Module.finrank 𝕜 W ≤ _root_.sigPos B.toQuadraticMap :=
  (finrank_le_sigPos_and_sigNeg_of_isTotallyIsotropic hBs hB hW).1

/-- Any totally isotropic subspace `W ≤ B.orthogonal W` for a symmetric nondegenerate bilinear form
over a linearly ordered field has dimension at most the negative index of inertia. -/
theorem finrank_le_sigNeg_of_isTotallyIsotropic {B : LinearMap.BilinForm 𝕜 V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) {W : Submodule 𝕜 V} (hW : W ≤ B.orthogonal W) :
    Module.finrank 𝕜 W ≤ _root_.sigNeg B.toQuadraticMap :=
  (finrank_le_sigPos_and_sigNeg_of_isTotallyIsotropic hBs hB hW).2

/-- The positive index of inertia is additive across an orthogonal complementary decomposition of a
symmetric bilinear form over a linearly ordered field. -/
theorem sigPos_of_isCompl_orthogonal {B : LinearMap.BilinForm 𝕜 V} (hBs : B.IsSymm)
    {S T : Submodule 𝕜 V} (hST : IsCompl S T) (hO : ∀ x ∈ S, ∀ y ∈ T, B x y = 0) :
    _root_.sigPos B.toQuadraticMap =
      _root_.sigPos (B.restrict S).toQuadraticMap +
        _root_.sigPos (B.restrict T).toQuadraticMap := by
  have heq := (isometryEquivOfIsComplOrthogonal hBs hST hO).symm
  rw [QuadraticMap.Equivalent.sigPos_eq ⟨heq⟩, QuadraticForm.sigPos_prod]

/-- The negative index of inertia is additive across an orthogonal complementary decomposition of a
symmetric bilinear form over a linearly ordered field. -/
theorem sigNeg_of_isCompl_orthogonal {B : LinearMap.BilinForm 𝕜 V} (hBs : B.IsSymm)
    {S T : Submodule 𝕜 V} (hST : IsCompl S T) (hO : ∀ x ∈ S, ∀ y ∈ T, B x y = 0) :
    _root_.sigNeg B.toQuadraticMap =
      _root_.sigNeg (B.restrict S).toQuadraticMap +
        _root_.sigNeg (B.restrict T).toQuadraticMap := by
  have heq := (isometryEquivOfIsComplOrthogonal hBs hST hO).symm
  rw [QuadraticMap.Equivalent.sigNeg_eq ⟨heq⟩, QuadraticForm.sigNeg_prod]

end OrderedFieldBilin

end LinearMap.BilinForm

/-! ### Symmetric matrix nondegeneracy, inverse-Gram invariance, and block diagonals -/

namespace Matrix

section CommRingMatrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A symmetric matrix over a commutative ring induces a symmetric bilinear form on coordinate
space. -/
theorem isSymm_toBilin'_of_isSymm {G : Matrix ι ι R} (hGs : G.IsSymm) :
    (Matrix.toBilin' G).IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.mpr hGs

/-- A matrix with unit determinant over an arbitrary commutative ring induces a nondegenerate
bilinear form on coordinate space (requiring neither a field nor a domain). -/
theorem nondegenerate_toBilin'_of_isUnit_det {G : Matrix ι ι R} (hG : IsUnit G.det) :
    (Matrix.toBilin' G).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hGx : Gᵀ *ᵥ x = 0 := by
      ext j
      have hj := hx (Pi.single j 1)
      simp only [Matrix.toBilin'_apply', mulVec_single_one, dotProduct] at hj
      simpa [mulVec, dotProduct, mul_comm] using hj
    have hG' : IsUnit Gᵀ.det := by rwa [det_transpose]
    calc
      x = (Gᵀ⁻¹ * Gᵀ) *ᵥ x := by rw [nonsing_inv_mul _ hG', one_mulVec]
      _ = Gᵀ⁻¹ *ᵥ (Gᵀ *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGx, mulVec_zero]
  · have hGy : G *ᵥ y = 0 := by
      ext i
      have hi := hy (Pi.single i 1)
      simpa [Matrix.toBilin'_apply'] using hi
    calc
      y = (G⁻¹ * G) *ᵥ y := by rw [nonsing_inv_mul _ hG, one_mulVec]
      _ = G⁻¹ *ᵥ (G *ᵥ y) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGy, mulVec_zero]

/-- The quadratic form attached to a symmetric matrix with unit determinant is nondegenerate over
any commutative ring in which `2` is invertible. -/
theorem nondegenerate_toQuadraticForm'_of_isSymm [Invertible (2 : R)] {G : Matrix ι ι R}
    (hGs : G.IsSymm) (hG : IsUnit G.det) :
    G.toQuadraticForm'.Nondegenerate := by
  have hB : (Matrix.toBilin' G).Nondegenerate := nondegenerate_toBilin'_of_isUnit_det hG
  have hBs : (Matrix.toBilin' G).IsSymm := isSymm_toBilin'_of_isSymm hGs
  have hflip : LinearMap.flip (Matrix.toBilin' G) = Matrix.toBilin' G :=
    LinearMap.ext₂ fun x y ↦ hBs.eq y x
  exact hB.toQuadraticMap hflip

/-- The inverse of a matrix with unit determinant has unit determinant over any commutative
ring. -/
theorem isUnit_det_inv {G : Matrix ι ι R} (hG : IsUnit G.det) : IsUnit G⁻¹.det :=
  isUnit_nonsing_inv_det G hG

/-- A matrix `M` with a right inverse `N` (`M * N = 1`) has unit determinant over any commutative
ring. -/
theorem isUnit_det_of_mul_eq_one {M N : Matrix ι ι R} (h : M * N = 1) : IsUnit M.det :=
  isUnit_det_of_right_inverse h

/-- A symmetric matrix with unit determinant satisfies the congruence identity
`G⁻¹ * G * (G⁻¹)ᵀ = G⁻¹`. -/
private theorem inv_mul_self_mul_inv_transpose {G : Matrix ι ι R} (hGs : G.IsSymm)
    (hG : IsUnit G.det) :
    G⁻¹ * G * (G⁻¹)ᵀ = G⁻¹ := by
  rw [nonsing_inv_mul _ hG, one_mul, transpose_nonsing_inv, hGs.eq]

end CommRingMatrix

section LinearOrderMatrix

variable {R ι : Type*} [CommRing R] [LinearOrder R] [Fintype ι] [DecidableEq ι]

/-- A matrix indexed by an empty type has positive index of inertia `0`. -/
@[simp]
theorem sigPos_of_isEmpty [IsEmpty ι] [StrongRankCondition R] (A : Matrix ι ι R) :
    _root_.sigPos A.toQuadraticForm' = 0 := by
  have hfin : Module.finrank R (ι → R) = 0 := by simp
  have hle := _root_.sigPos_le_finrank A.toQuadraticForm'
  omega

/-- A matrix indexed by an empty type has negative index of inertia `0`. -/
@[simp]
theorem sigNeg_of_isEmpty [IsEmpty ι] [StrongRankCondition R] (A : Matrix ι ι R) :
    _root_.sigNeg A.toQuadraticForm' = 0 := by
  rw [← sigPos_neg, ← Matrix.toQuadraticForm'_neg]
  exact sigPos_of_isEmpty (-A)

/-- Inverting a symmetric matrix with unit determinant over a linearly ordered commutative ring
preserves its positive index of inertia. -/
theorem sigPos_inv_of_isSymm {G : Matrix ι ι R} (hGs : G.IsSymm) (hG : IsUnit G.det) :
    _root_.sigPos G⁻¹.toQuadraticForm' = _root_.sigPos G.toQuadraticForm' := by
  have heq : (G⁻¹ * G * (G⁻¹)ᵀ).toQuadraticForm'.Equivalent G.toQuadraticForm' :=
    ⟨Matrix.isometryEquivCongr (isUnit_det_inv hG) G⟩
  rw [inv_mul_self_mul_inv_transpose hGs hG] at heq
  exact heq.sigPos_eq

/-- Inverting a symmetric matrix with unit determinant over a linearly ordered commutative ring
preserves its negative index of inertia. -/
theorem sigNeg_inv_of_isSymm {G : Matrix ι ι R} (hGs : G.IsSymm) (hG : IsUnit G.det) :
    _root_.sigNeg G⁻¹.toQuadraticForm' = _root_.sigNeg G.toQuadraticForm' := by
  have heq : (G⁻¹ * G * (G⁻¹)ᵀ).toQuadraticForm'.Equivalent G.toQuadraticForm' :=
    ⟨Matrix.isometryEquivCongr (isUnit_det_inv hG) G⟩
  rw [inv_mul_self_mul_inv_transpose hGs hG] at heq
  exact heq.sigNeg_eq

end LinearOrderMatrix

section OrderedFieldMatrix

variable {𝕜 ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [Fintype ι] [DecidableEq ι]

/-- Inverting a symmetric matrix with unit determinant over a linearly ordered field preserves its
signature. -/
theorem signature_inv_of_isSymm {G : Matrix ι ι 𝕜} (hGs : G.IsSymm) (hG : IsUnit G.det) :
    G⁻¹.signature = G.signature := by
  rw [Matrix.signature_def, Matrix.signature_def, sigPos_inv_of_isSymm hGs hG,
    sigNeg_inv_of_isSymm hGs hG]

variable [IsStrictOrderedRing 𝕜]

/-- The positive and negative indices of inertia of a symmetric matrix with unit determinant over a
linearly ordered field sum to the cardinality of its index type. -/
theorem sigPos_add_sigNeg_of_isSymm {G : Matrix ι ι 𝕜} (hGs : G.IsSymm) (hG : IsUnit G.det) :
    _root_.sigPos G.toQuadraticForm' + _root_.sigNeg G.toQuadraticForm' = Fintype.card ι := by
  let _ : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate G.toQuadraticForm'
    (nondegenerate_toQuadraticForm'_of_isSymm hGs hG)
  simpa [Module.finrank_pi] using hsum

/-- For a symmetric matrix with unit determinant over a linearly ordered field, its signature and
size determine both `sigPos` and `sigNeg` via the difference and sum equations. -/
theorem sigPos_and_sigNeg_of_signature {G : Matrix ι ι 𝕜} (hGs : G.IsSymm) (hG : IsUnit G.det) :
    (_root_.sigPos G.toQuadraticForm' : ℤ) - (_root_.sigNeg G.toQuadraticForm' : ℤ) =
        G.signature ∧
      _root_.sigPos G.toQuadraticForm' + _root_.sigNeg G.toQuadraticForm' = Fintype.card ι :=
  ⟨(Matrix.signature_def G).symm, sigPos_add_sigNeg_of_isSymm hGs hG⟩

variable [Fintype κ] [DecidableEq κ]

/-- The positive index of inertia is additive along a two-block diagonal matrix
`fromBlocks A 0 0 B`. -/
@[simp]
theorem sigPos_fromBlocks_zero (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) :
    _root_.sigPos (fromBlocks A 0 0 B).toQuadraticForm' =
      _root_.sigPos A.toQuadraticForm' + _root_.sigPos B.toQuadraticForm' := by
  have h : (fromBlocks A 0 0 B).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod B.toQuadraticForm') := ⟨Matrix.isometryEquivFromBlocks A B⟩
  rw [h.sigPos_eq, QuadraticForm.sigPos_prod]

/-- The negative index of inertia is additive along a two-block diagonal matrix
`fromBlocks A 0 0 B`. -/
@[simp]
theorem sigNeg_fromBlocks_zero (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) :
    _root_.sigNeg (fromBlocks A 0 0 B).toQuadraticForm' =
      _root_.sigNeg A.toQuadraticForm' + _root_.sigNeg B.toQuadraticForm' := by
  have h : (fromBlocks A 0 0 B).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod B.toQuadraticForm') := ⟨Matrix.isometryEquivFromBlocks A B⟩
  rw [h.sigNeg_eq, QuadraticForm.sigNeg_prod]

end OrderedFieldMatrix

/-! ### Dependent block-diagonal matrices -/

section BlockDiagonalCommRing

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {α : σ → Type*}

/-- A dependent block-diagonal matrix whose diagonal blocks are symmetric is symmetric. -/
theorem isSymm_blockDiagonal' {M : ∀ s, Matrix (α s) (α s) R} (hM : ∀ s, (M s).IsSymm) :
    (Matrix.blockDiagonal' M).IsSymm := by
  change (Matrix.blockDiagonal' M)ᵀ = Matrix.blockDiagonal' M
  rw [Matrix.blockDiagonal'_transpose]
  congr 1
  funext s
  exact (hM s).eq

variable [Fintype σ] [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]

/-- A dependent block-diagonal matrix of matrices with unit determinants has unit determinant. -/
theorem isUnit_det_blockDiagonal' {M : ∀ s, Matrix (α s) (α s) R} (hM : ∀ s, IsUnit (M s).det) :
    IsUnit (Matrix.blockDiagonal' M).det := by
  rw [Matrix.det_blockDiagonal', IsUnit.prod_iff]
  exact fun s _ ↦ hM s

/-- The inverse of a dependent block-diagonal matrix whose blocks have unit determinants is taken
blockwise. -/
theorem blockDiagonal'_inv {M : ∀ s, Matrix (α s) (α s) R} (hM : ∀ s, IsUnit (M s).det) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' fun s ↦ (M s)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul]
  convert Matrix.blockDiagonal'_one (o := σ) (m' := α) (α := R) using 1
  exact congrArg Matrix.blockDiagonal' (funext fun s ↦ mul_nonsing_inv _ (hM s))

/-- A dependent block-diagonal matrix of symmetric matrices with unit determinants has a
nondegenerate quadratic form over any commutative ring with `Invertible (2 : R)`. -/
theorem nondegenerate_blockDiagonal' [Invertible (2 : R)] {M : ∀ s, Matrix (α s) (α s) R}
    (hMs : ∀ s, (M s).IsSymm) (hM : ∀ s, IsUnit (M s).det) :
    (Matrix.blockDiagonal' M).toQuadraticForm'.Nondegenerate :=
  nondegenerate_toQuadraticForm'_of_isSymm (isSymm_blockDiagonal' hMs)
    (isUnit_det_blockDiagonal' hM)

end BlockDiagonalCommRing

section BlockDiagonalReindex

/-- Equivalence splitting `Σ i : Fin (n + 1), α i` into `α 0` and the remaining tail. -/
private def sigmaFinSuccEquiv {n : ℕ} (α : Fin (n + 1) → Type*) :
    (Σ i : Fin (n + 1), α i) ≃ α 0 ⊕ (Σ i : Fin n, α i.succ) where
  toFun p := Fin.cases (fun a ↦ Sum.inl a) (fun i a ↦ Sum.inr ⟨i, a⟩) p.1 p.2
  invFun := Sum.elim (fun a ↦ ⟨0, a⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
  left_inv p := by
    rcases p with ⟨i, a⟩
    exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i a
  right_inv x := by
    rcases x with a | ⟨i, a⟩ <;> rfl

/-- Reindexing `blockDiagonal'` on `Fin (n + 1)` splits off the `0`-th block via `fromBlocks`. -/
private theorem reindex_blockDiagonal'_finSucc {R : Type*} [Zero R] {n : ℕ}
    {α : Fin (n + 1) → Type*} (M : ∀ i : Fin (n + 1), Matrix (α i) (α i) R) :
    reindex (sigmaFinSuccEquiv α) (sigmaFinSuccEquiv α) (Matrix.blockDiagonal' M) =
      fromBlocks (M 0) 0 0 (Matrix.blockDiagonal' fun i : Fin n ↦ M i.succ) := by
  ext x y
  rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
  · simp [reindex_apply, submatrix_apply, sigmaFinSuccEquiv]
  · simp [reindex_apply, submatrix_apply, sigmaFinSuccEquiv, Matrix.blockDiagonal'_apply_ne,
      (Fin.succ_ne_zero j).symm]
  · simp [reindex_apply, submatrix_apply, sigmaFinSuccEquiv, Matrix.blockDiagonal'_apply_ne,
      Fin.succ_ne_zero i]
  · simp only [reindex_apply, submatrix_apply, sigmaFinSuccEquiv, fromBlocks_apply₂₂]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.blockDiagonal'_apply_eq]
    · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      simp [Matrix.blockDiagonal'_apply_ne, hij, hij']

/-- Reindexing `blockDiagonal'` along an equivalence of the outer index type. -/
private theorem reindex_blockDiagonal'_sigmaCongrLeft {R σ τ : Type*} [Zero R] [DecidableEq σ]
    [DecidableEq τ] (e : σ ≃ τ) {α : τ → Type*} (M : ∀ t, Matrix (α t) (α t) R) :
    reindex (Equiv.sigmaCongrLeft e) (Equiv.sigmaCongrLeft e)
        (Matrix.blockDiagonal' fun s : σ ↦ M (e s)) =
      Matrix.blockDiagonal' M := by
  let φ : (Σ s : σ, α (e s)) ≃ (Σ t : τ, α t) := Equiv.sigmaCongrLeft e
  ext ⟨t₁, a₁⟩ ⟨t₂, a₂⟩
  obtain ⟨s₁, rfl⟩ := e.surjective t₁
  obtain ⟨s₂, rfl⟩ := e.surjective t₂
  simp only [reindex_apply, submatrix_apply]
  have h1 : φ.symm ⟨e s₁, a₁⟩ = ⟨s₁, a₁⟩ := φ.symm_apply_apply ⟨s₁, a₁⟩
  have h2 : φ.symm ⟨e s₂, a₂⟩ = ⟨s₂, a₂⟩ := φ.symm_apply_apply ⟨s₂, a₂⟩
  change Matrix.blockDiagonal' (fun s ↦ M (e s)) (φ.symm ⟨e s₁, a₁⟩) (φ.symm ⟨e s₂, a₂⟩) = _
  rw [h1, h2]
  by_cases h : s₁ = s₂
  · subst h
    simp [Matrix.blockDiagonal'_apply_eq]
  · have h' : e s₁ ≠ e s₂ := fun hs ↦ h (e.injective hs)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h']

end BlockDiagonalReindex

section BlockDiagonalOrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Additivity of `sigPos` for `blockDiagonal'` indexed by `Fin n`. -/
private theorem sigPos_blockDiagonal'_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : ∀ i : Fin n, Matrix (α i) (α i) 𝕜) :
    _root_.sigPos (Matrix.blockDiagonal' M).toQuadraticForm' =
      ∑ i : Fin n, _root_.sigPos (M i).toQuadraticForm' := by
  induction n with
  | zero =>
    rw [sigPos_of_isEmpty]
    simp
  | succ n ih =>
    have heq : (reindex (sigmaFinSuccEquiv α) (sigmaFinSuccEquiv α)
        (Matrix.blockDiagonal' M)).toQuadraticForm'.Equivalent
        (Matrix.blockDiagonal' M).toQuadraticForm' :=
      ⟨Matrix.isometryEquivReindex (sigmaFinSuccEquiv α) (Matrix.blockDiagonal' M)⟩
    rw [← heq.sigPos_eq, reindex_blockDiagonal'_finSucc, sigPos_fromBlocks_zero,
      ih (fun i ↦ M i.succ), Fin.sum_univ_succ]

/-- The positive index of inertia of a dependent block-diagonal matrix is the sum of the positive
indices of its blocks. -/
@[simp]
theorem sigPos_blockDiagonal' {σ : Type*} [Fintype σ] [DecidableEq σ]
    {α : σ → Type*} [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
    (M : ∀ s, Matrix (α s) (α s) 𝕜) :
    _root_.sigPos (Matrix.blockDiagonal' M).toQuadraticForm' =
      ∑ s : σ, _root_.sigPos (M s).toQuadraticForm' := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  have heq : (reindex (Equiv.sigmaCongrLeft e) (Equiv.sigmaCongrLeft e)
      (Matrix.blockDiagonal' fun i ↦ M (e i))).toQuadraticForm'.Equivalent
      (Matrix.blockDiagonal' fun i ↦ M (e i)).toQuadraticForm' :=
    ⟨Matrix.isometryEquivReindex (Equiv.sigmaCongrLeft e) _⟩
  rw [reindex_blockDiagonal'_sigmaCongrLeft e M] at heq
  rw [heq.sigPos_eq, sigPos_blockDiagonal'_fin]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- The negative index of inertia of a dependent block-diagonal matrix is the sum of the negative
indices of its blocks. -/
@[simp]
theorem sigNeg_blockDiagonal' {σ : Type*} [Fintype σ] [DecidableEq σ]
    {α : σ → Type*} [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
    (M : ∀ s, Matrix (α s) (α s) 𝕜) :
    _root_.sigNeg (Matrix.blockDiagonal' M).toQuadraticForm' =
      ∑ s : σ, _root_.sigNeg (M s).toQuadraticForm' := by
  have hneg : -(Matrix.blockDiagonal' M) = Matrix.blockDiagonal' fun s ↦ -(M s) :=
    (Matrix.blockDiagonal'_neg M).symm
  rw [← sigPos_neg, ← Matrix.toQuadraticForm'_neg, hneg, sigPos_blockDiagonal']
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.toQuadraticForm'_neg, sigPos_neg]

/-- The signature of a dependent block-diagonal matrix is the sum of the signatures of its
blocks. -/
@[simp]
theorem signature_blockDiagonal' {σ : Type*} [Fintype σ] [DecidableEq σ]
    {α : σ → Type*} [∀ s, Fintype (α s)] (M : ∀ s, Matrix (α s) (α s) 𝕜) :
    (Matrix.blockDiagonal' M).signature = ∑ s : σ, (M s).signature := by
  classical
  rw [Matrix.signature_def, sigPos_blockDiagonal', sigNeg_blockDiagonal', Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ (Matrix.signature_def (M s)).symm

end BlockDiagonalOrderedField

/-! ### Hyperbolic-plane witness -/

section HyperbolicWitness

/-- The `2 × 2` off-diagonal hyperbolic-plane Gram matrix `((0, 1), (1, 0))` over any semiring `R`,
defined via `Matrix.of`. -/
def hyperbolicPlaneGram (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

@[simp]
theorem hyperbolicPlaneGram_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    hyperbolicPlaneGram R i j = if i = j then 0 else 1 :=
  rfl

/-- The hyperbolic-plane Gram matrix is symmetric. -/
theorem isSymm_hyperbolicPlaneGram (R : Type*) [Zero R] [One R] :
    (hyperbolicPlaneGram R).IsSymm := by
  ext i j
  simp [eq_comm]

/-- The determinant of the hyperbolic-plane Gram matrix is `-1`. -/
@[simp]
theorem det_hyperbolicPlaneGram (R : Type*) [CommRing R] :
    (hyperbolicPlaneGram R).det = -1 := by
  rw [det_fin_two]
  simp

/-- The hyperbolic-plane Gram matrix has unit determinant over any commutative ring. -/
theorem isUnit_det_hyperbolicPlaneGram (R : Type*) [CommRing R] :
    IsUnit (hyperbolicPlaneGram R).det := by
  rw [det_hyperbolicPlaneGram]
  exact isUnit_one.neg

/-- The hyperbolic-plane Gram matrix is involutory (`H⁻¹ = H`) over any commutative ring. -/
@[simp]
theorem inv_hyperbolicPlaneGram (R : Type*) [CommRing R] :
    (hyperbolicPlaneGram R)⁻¹ = hyperbolicPlaneGram R := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The hyperbolic-plane Gram matrix has signature `0` over any linearly ordered field. -/
@[simp]
theorem signature_hyperbolicPlaneGram :
    (hyperbolicPlaneGram 𝕜).signature = 0 := by
  let P : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : 𝕜) else 1
  have hP : IsUnit P.det := by
    rw [det_fin_two, isUnit_iff_ne_zero]
    simp only [P, of_apply]
    norm_num
  have hd : P * hyperbolicPlaneGram 𝕜 * Pᵀ = diagonal fun i : Fin 2 ↦ if i = 0 then (2 : 𝕜)
      else -2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [signature_eq_of_congr_diagonal hP hd, Fin.sum_univ_two]
  norm_num

/-- The hyperbolic-plane Gram matrix has positive index of inertia `1` over any linearly ordered
field. -/
@[simp]
theorem sigPos_hyperbolicPlaneGram :
    _root_.sigPos (hyperbolicPlaneGram 𝕜).toQuadraticForm' = 1 := by
  have ⟨hdiff, hsum⟩ := sigPos_and_sigNeg_of_signature (isSymm_hyperbolicPlaneGram 𝕜)
    (isUnit_det_hyperbolicPlaneGram 𝕜)
  rw [signature_hyperbolicPlaneGram] at hdiff
  rw [Fintype.card_fin] at hsum
  omega

/-- The hyperbolic-plane Gram matrix has negative index of inertia `1` over any linearly ordered
field. -/
@[simp]
theorem sigNeg_hyperbolicPlaneGram :
    _root_.sigNeg (hyperbolicPlaneGram 𝕜).toQuadraticForm' = 1 := by
  have ⟨hdiff, hsum⟩ := sigPos_and_sigNeg_of_signature (isSymm_hyperbolicPlaneGram 𝕜)
    (isUnit_det_hyperbolicPlaneGram 𝕜)
  rw [signature_hyperbolicPlaneGram] at hdiff
  rw [Fintype.card_fin] at hsum
  omega

/-- Sharpness witness for `LinearMap.BilinForm.finrank_le_sigPos_and_sigNeg_of_isTotallyIsotropic`:
the first coordinate axis is a `1`-dimensional totally isotropic subspace for the hyperbolic-plane
bilinear form, saturating `finrank W = sigPos = sigNeg = 1`. -/
theorem finrank_isotropic_hyperbolicPlaneGram :
    let B := Matrix.toBilin' (hyperbolicPlaneGram 𝕜)
    let W : Submodule 𝕜 (Fin 2 → 𝕜) := Submodule.span 𝕜 {Pi.single (0 : Fin 2) (1 : 𝕜)}
    W ≤ B.orthogonal W ∧
      Module.finrank 𝕜 W = _root_.sigPos B.toQuadraticMap ∧
      Module.finrank 𝕜 W = _root_.sigNeg B.toQuadraticMap ∧
      Module.finrank 𝕜 W = 1 := by
  intro B W
  have h0ne : (Pi.single (0 : Fin 2) (1 : 𝕜) : Fin 2 → 𝕜) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hfin : Module.finrank 𝕜 W = 1 := finrank_span_singleton h0ne
  have hiso : W ≤ B.orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [B, Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_two]
  have hpos : _root_.sigPos B.toQuadraticMap = 1 := sigPos_hyperbolicPlaneGram 𝕜
  have hneg : _root_.sigNeg B.toQuadraticMap = 1 := sigNeg_hyperbolicPlaneGram 𝕜
  exact ⟨hiso, by omega, by omega, hfin⟩

end HyperbolicWitness

end Matrix
