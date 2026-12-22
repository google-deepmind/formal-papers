module

public import PaperLib.Analysis.Matrix.RectangularSVD
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Moore–Penrose Orthogonal Projectors, Gram Eigenspaces, and Cubic Commutation

Develops the orthogonal projection calculus of `A * A.pinv`, `1 - A * A.pinv`, `A.pinv * A`, and
`1 - A.pinv * A` for arbitrary rectangular matrices `A : Matrix m n 𝕜` over `[RCLike 𝕜]`,
connecting `Matrix.pinv` to `Submodule.starProjectionMatrix`, `Matrix.reindex` naturality, the
spectral decomposition of `A * Aᴴ`, and positive-semidefinite cube idempotency:

1. **Range and kernel orthogonal projectors**: `Matrix.mul_pinv_eq_starProjectionMatrix`,
   `Matrix.one_sub_mul_pinv_eq_starProjectionMatrix`, `Matrix.pinv_mul_eq_starProjectionMatrix`,
   `Matrix.one_sub_pinv_mul_eq_starProjectionMatrix`, annihilation, range, kernel, rank, and
   `Matrix.reindex_pinv` identities.
2. **SVD projector factorizations and orthogonality**: `1 - W * W.pinv` and `1 - W.pinv * W` in
   `UnitarySVD` coordinates, annihilating cross-terms in `(V * Σ⁺ * D * Uᴴ) + (1 - W⁺W) * Y *
   (1 - WW⁺)` solutions.
3. **Gram eigenspaces**: diagonalizability of `(W * Wᴴ).mulVecLin`, kernel identification of the
   `0`-eigenspace, exact multiplicity equality between `(s ^ 2)`-eigenspaces of `W * Wᴴ` and
   singular values `s > 0`, and the eigenspace identity `W.pinv *ᵥ u = (s ^ 2)⁻¹ • Wᴴ *ᵥ u`.
4. **Positive-semidefinite cube idempotency and projection commutation**:
   `Matrix.PosSemidef.pow_two_eq_self_of_pow_three_eq_self` (`H ^ 3 = H → H ^ 2 = H`) and
   `Matrix.pow_three_eq_self_iff_commute_of_isHermitian_of_isIdempotentElem`
   (`(P * Q) ^ 3 = P * Q ↔ P * Q = Q * P`).
5. **Non-square and non-commuting witnesses**: `2 × 3` complex projector and rank verification
   plus a non-commuting Hermitian projection pair witness.

## Main declarations

- `Matrix.ker_toEuclideanLin_eq_orthogonal_range_conjTranspose`,
  `Matrix.orthogonal_range_toEuclideanLin_eq_ker_conjTranspose`.
- `Matrix.mul_pinv_eq_starProjectionMatrix`,
  `Matrix.one_sub_mul_pinv_eq_starProjectionMatrix`,
  `Matrix.pinv_mul_eq_starProjectionMatrix`,
  `Matrix.one_sub_pinv_mul_eq_starProjectionMatrix`,
  `Matrix.reindex_pinv`.
- `Matrix.mul_one_sub_pinv_mul`, `Matrix.one_sub_pinv_mul_mul_conjTranspose`,
  `Matrix.one_sub_mul_pinv_mul`, `Matrix.conjTranspose_mul_one_sub_mul_pinv`,
  `Matrix.one_sub_pinv_mul_mul_pinv`, `Matrix.pinv_mul_one_sub_mul_pinv`,
  `Matrix.range_mulVecLin_pinv`, `Matrix.ker_mulVecLin_pinv`,
  `Matrix.rank_mul_pinv`, `Matrix.rank_pinv_mul`,
  `Matrix.rank_one_sub_pinv_mul`, `Matrix.rank_one_sub_mul_pinv`.
- `Matrix.UnitarySVD.IsUnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.one_sub_mul_pinv_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.one_sub_pinv_mul_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.one_sub_pinv_mul_mul_svd_term`,
  `Matrix.UnitarySVD.IsUnitarySVD.svd_term_mul_one_sub_mul_pinv`,
  `Matrix.UnitarySVD.IsUnitarySVD.range_mulVecLin_svd_term_le`.
- `Matrix.IsHermitian.iSup_eigenspace_mulVecLin_eq_top`,
  `Matrix.iSup_eigenspace_mul_conjTranspose_eq_top`,
  `Matrix.eigenspace_mul_conjTranspose_zero_eq_ker`,
  `Matrix.UnitarySVD.IsUnitarySVD.finrank_eigenspace_mul_conjTranspose_eq_card`,
  `Matrix.pinv_mulVec_of_mem_eigenspace_mul_conjTranspose`.
- `Matrix.PosSemidef.pow_two_eq_self_of_pow_three_eq_self`,
  `Matrix.PosSemidef.isIdempotentElem_of_pow_three_eq_self`,
  `Matrix.pow_three_eq_self_iff_commute_of_isHermitian_of_isIdempotentElem`.
- `Matrix.projectors_complex_two_three_witness`,
  `Matrix.exists_noncommuting_orthogonal_projectors_fin_two`.

## References

* Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*, arXiv:2409.09035 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Orthogonal Projectors via Moore–Penrose Pseudoinverses -/

section ProjectorsBasic

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Orthogonality of a column vector in `range Aᴴ.mulVecLin` and one in `ker A.mulVecLin`. -/
theorem star_dotProduct_eq_zero_of_mem_range_conjTranspose_of_mem_ker {A : Matrix m n 𝕜}
    {u v : n → 𝕜} (hu : u ∈ LinearMap.range Aᴴ.mulVecLin) (hv : v ∈ LinearMap.ker A.mulVecLin) :
    star u ⬝ᵥ v = 0 := by
  rcases hu with ⟨y, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv
  calc star (Aᴴ *ᵥ y) ⬝ᵥ v
      = (star y ᵥ* A) ⬝ᵥ v := by simp [star_mulVec]
    _ = star y ⬝ᵥ (A *ᵥ v) := (dotProduct_mulVec _ _ _).symm
    _ = 0 := by rw [hv, dotProduct_zero]

/-- If `X₁` has columns in `range Aᴴ` and `X₂` has columns in `ker A`, then `X₁ᴴ * X₂ = 0`. -/
theorem conjTranspose_mul_eq_zero_of_range_le_of_range_le {p q : Type*} [Fintype p] [Fintype q]
    {A : Matrix m n 𝕜} {X₁ : Matrix n p 𝕜} {X₂ : Matrix n q 𝕜}
    (h₁ : LinearMap.range X₁.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin)
    (h₂ : LinearMap.range X₂.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    X₁ᴴ * X₂ = 0 := by
  ext i j
  have hcol₁ : X₁.col i ∈ LinearMap.range Aᴴ.mulVecLin :=
    h₁ (Matrix.col_mem_range_mulVecLin X₁ i)
  have hcol₂ : X₂.col j ∈ LinearMap.ker A.mulVecLin :=
    h₂ (Matrix.col_mem_range_mulVecLin X₂ j)
  simpa only [Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply, col_apply,
    Matrix.zero_apply] using
    star_dotProduct_eq_zero_of_mem_range_conjTranspose_of_mem_ker hcol₁ hcol₂

/-- `(A * A.pinv) *ᵥ v = v` if and only if `v` lies in the column space of `A`. -/
theorem mul_pinv_mulVec_eq_self_iff (A : Matrix m n 𝕜) (v : m → 𝕜) :
    (A * A.pinv) *ᵥ v = v ↔ v ∈ LinearMap.range A.mulVecLin := by
  constructor
  · intro hv
    refine ⟨A.pinv *ᵥ v, ?_⟩
    rwa [mulVecLin_apply, mulVec_mulVec]
  · rintro ⟨x, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]

/-- `(A.pinv * A) *ᵥ v = v` if and only if `v` lies in the column space of `Aᴴ`. -/
theorem pinv_mul_mulVec_eq_self_iff (A : Matrix m n 𝕜) (v : n → 𝕜) :
    (A.pinv * A) *ᵥ v = v ↔ v ∈ LinearMap.range Aᴴ.mulVecLin := by
  have h : A.pinv * A = Aᴴ * Aᴴ.pinv := by
    calc A.pinv * A = (A.pinv * A)ᴴ := (isHermitian_pinv_mul A).eq.symm
      _ = Aᴴ * A.pinvᴴ := conjTranspose_mul _ _
      _ = Aᴴ * Aᴴ.pinv := by rw [pinv_conjTranspose]
  rw [h]
  exact mul_pinv_mulVec_eq_self_iff Aᴴ v

/-- The column space of `A.pinv` equals the column space of `Aᴴ`. -/
@[simp]
theorem range_mulVecLin_pinv (A : Matrix m n 𝕜) :
    LinearMap.range A.pinv.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  ext v
  have hAA : LinearMap.range (A.pinv * A).mulVecLin = LinearMap.range A.pinv.mulVecLin := by
    apply le_antisymm
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨x, rfl⟩
      refine ⟨A.pinv *ᵥ x, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, pinv_mul_self_mul_pinv]
  have hAA' : LinearMap.range (A.pinv * A).mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [mulVecLin_apply]
      exact (pinv_mul_mulVec_eq_self_iff A ((A.pinv * A) *ᵥ y)).mp (by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv])
    · intro hx
      exact ⟨x, (pinv_mul_mulVec_eq_self_iff A x).mpr hx⟩
  rw [← hAA, hAA']

/-- `(A * A.pinv).rank = A.rank`. -/
@[simp]
theorem rank_mul_pinv (A : Matrix m n 𝕜) : (A * A.pinv).rank = A.rank :=
  (isReflexiveInverse_pinv A).isInnerInverse.rank_mul_left

/-- `(A.pinv * A).rank = A.rank`. -/
@[simp]
theorem rank_pinv_mul (A : Matrix m n 𝕜) : (A.pinv * A).rank = A.rank :=
  (isReflexiveInverse_pinv A).isInnerInverse.rank_mul_right

end ProjectorsBasic

section EuclideanProjectors

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Euclidean kernel of `A` is the orthogonal complement of the Euclidean range of `Aᴴ`. -/
theorem ker_toEuclideanLin_eq_orthogonal_range_conjTranspose (A : Matrix m n 𝕜) :
    LinearMap.ker A.toEuclideanLin = (LinearMap.range Aᴴ.toEuclideanLin)ᗮ := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hx y hy
    rcases hy with ⟨z, rfl⟩
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hx,
      inner_zero_right]
  · intro h
    rw [← inner_self_eq_zero (𝕜 := 𝕜)]
    have hmem : Aᴴ.toEuclideanLin (A.toEuclideanLin x) ∈ LinearMap.range Aᴴ.toEuclideanLin :=
      ⟨A.toEuclideanLin x, rfl⟩
    have horth := h _ hmem
    rwa [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left] at horth

/-- The orthogonal complement of the Euclidean range of `A` is the Euclidean kernel of `Aᴴ`. -/
theorem orthogonal_range_toEuclideanLin_eq_ker_conjTranspose (A : Matrix m n 𝕜) :
    (LinearMap.range A.toEuclideanLin)ᗮ = LinearMap.ker Aᴴ.toEuclideanLin := by
  have h := ker_toEuclideanLin_eq_orthogonal_range_conjTranspose Aᴴ
  simpa only [conjTranspose_conjTranspose] using h.symm

/-- `A * A.pinv` is the orthogonal projection matrix onto the Euclidean column space of `A`. -/
theorem mul_pinv_eq_starProjectionMatrix (A : Matrix m n 𝕜) :
    A * A.pinv = (LinearMap.range A.toEuclideanLin).starProjectionMatrix := by
  apply toEuclideanLin.injective
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  let f := A.toEuclideanLin
  let g := A.pinv.toEuclideanLin
  have hfg_symm : (f ∘ₗ g).IsSymmetric := by
    rw [← toLpLin_mul_same]
    exact isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_pinv A)
  have hfg_idem : (f ∘ₗ g) ∘ₗ (f ∘ₗ g) = f ∘ₗ g := by
    rw [← toLpLin_mul_same, ← toLpLin_mul_same]
    congr 1
    exact (isReflexiveInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left.eq
  have hp : (f ∘ₗ g).IsSymmetricProjection := ⟨hfg_idem, hfg_symm⟩
  have hrange : LinearMap.range (f ∘ₗ g) = f.range := by
    apply le_antisymm (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    change (A.toEuclideanLin (A.pinv.toEuclideanLin (A.toEuclideanLin x))) = A.toEuclideanLin x
    have hmul : A.toEuclideanLin (A.pinv.toEuclideanLin (A.toEuclideanLin x)) =
        (A * A.pinv * A).toEuclideanLin x := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
    rw [hmul, mul_pinv_mul_self]
  change (A * A.pinv).toLpLin 2 2 = _
  rw [toLpLin_mul_same]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection f.range) (by simpa using hrange)

/-- `A.pinv * A` is the orthogonal projection matrix onto the Euclidean range of `Aᴴ`. -/
theorem pinv_mul_eq_starProjectionMatrix (A : Matrix m n 𝕜) :
    A.pinv * A = (LinearMap.range Aᴴ.toEuclideanLin).starProjectionMatrix := by
  have h : A.pinv * A = Aᴴ * Aᴴ.pinv := by
    calc A.pinv * A = (A.pinv * A)ᴴ := (isHermitian_pinv_mul A).eq.symm
      _ = Aᴴ * A.pinvᴴ := conjTranspose_mul _ _
      _ = Aᴴ * Aᴴ.pinv := by rw [pinv_conjTranspose]
  rw [h]
  exact mul_pinv_eq_starProjectionMatrix Aᴴ

end EuclideanProjectors

section ProjectorsLeft

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]

/-- `1 - A * A.pinv` is the orthogonal projection matrix onto the Euclidean kernel of `Aᴴ`. -/
theorem one_sub_mul_pinv_eq_starProjectionMatrix (A : Matrix m n 𝕜) :
    1 - A * A.pinv = (LinearMap.ker Aᴴ.toEuclideanLin).starProjectionMatrix := by
  classical
  rw [← orthogonal_range_toEuclideanLin_eq_ker_conjTranspose,
    Submodule.starProjectionMatrix_orthogonal, mul_pinv_eq_starProjectionMatrix]

/-- `(1 - A * A.pinv) * A = 0`. -/
@[simp]
theorem one_sub_mul_pinv_mul (A : Matrix m n 𝕜) : (1 - A * A.pinv) * A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]

/-- `Aᴴ * (1 - A * A.pinv) = 0`. -/
@[simp]
theorem conjTranspose_mul_one_sub_mul_pinv (A : Matrix m n 𝕜) :
    Aᴴ * (1 - A * A.pinv) = 0 := by
  have h : (1 - A * A.pinv)ᴴ = 1 - A * A.pinv := by
    rw [conjTranspose_sub, conjTranspose_one, (isHermitian_mul_pinv A).eq]
  simpa only [conjTranspose_mul, h, conjTranspose_conjTranspose, conjTranspose_zero] using
    congrArg Matrix.conjTranspose (one_sub_mul_pinv_mul A)

/-- `A.pinv * (1 - A * A.pinv) = 0`. -/
@[simp]
theorem pinv_mul_one_sub_mul_pinv (A : Matrix m n 𝕜) : A.pinv * (1 - A * A.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv, sub_self]

/-- `1 - A * A.pinv` is Hermitian. -/
theorem isHermitian_one_sub_mul_pinv (A : Matrix m n 𝕜) : (1 - A * A.pinv).IsHermitian := by
  classical
  rw [one_sub_mul_pinv_eq_starProjectionMatrix]
  exact Submodule.isHermitian_starProjectionMatrix _

/-- `1 - A * A.pinv` is idempotent. -/
theorem isIdempotentElem_one_sub_mul_pinv (A : Matrix m n 𝕜) :
    IsIdempotentElem (1 - A * A.pinv) := by
  classical
  rw [one_sub_mul_pinv_eq_starProjectionMatrix]
  exact Submodule.isIdempotentElem_starProjectionMatrix _

/-- `(1 - A * A.pinv) *ᵥ v = v` if and only if `Aᴴ *ᵥ v = 0`. -/
theorem one_sub_mul_pinv_mulVec_eq_self_iff (A : Matrix m n 𝕜) (v : m → 𝕜) :
    (1 - A * A.pinv) *ᵥ v = v ↔ v ∈ LinearMap.ker Aᴴ.mulVecLin := by
  rw [sub_mulVec, one_mulVec, sub_eq_self, LinearMap.mem_ker, mulVecLin_apply]
  have h : A * A.pinv = Aᴴ.pinv * Aᴴ := by
    calc A * A.pinv = (A * A.pinv)ᴴ := (isHermitian_mul_pinv A).eq.symm
      _ = Aᴴ.pinv * Aᴴ := by rw [conjTranspose_mul, pinv_conjTranspose]
  rw [h]
  constructor
  · intro hv
    have hmul := congrArg (Aᴴ *ᵥ ·) hv
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_mul_self, mulVec_zero] at hmul
  · intro hv
    rw [← mulVec_mulVec, hv, mulVec_zero]

/-- The column space of `1 - A * A.pinv` equals the kernel of `Aᴴ`. -/
theorem range_mulVecLin_one_sub_mul_pinv (A : Matrix m n 𝕜) :
    LinearMap.range (1 - A * A.pinv).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      conjTranspose_mul_one_sub_mul_pinv, zero_mulVec]
  · intro hv
    exact ⟨v, (one_sub_mul_pinv_mulVec_eq_self_iff A v).mpr hv⟩

end ProjectorsLeft

/-- The kernel of `A.pinv` equals the kernel of `Aᴴ`. -/
@[simp]
theorem ker_mulVecLin_pinv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    LinearMap.ker A.pinv.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  classical
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
  constructor
  · intro hv
    have hpinv : (A * A.pinv) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
    have hsub : (1 - A * A.pinv) *ᵥ v = v := by rw [sub_mulVec, one_mulVec, hpinv, sub_zero]
    exact (one_sub_mul_pinv_mulVec_eq_self_iff A v).mp hsub
  · intro hv
    have hsub : (1 - A * A.pinv) *ᵥ v = v := (one_sub_mul_pinv_mulVec_eq_self_iff A v).mpr hv
    have hmul := congrArg (A.pinv *ᵥ ·) hsub
    rw [mulVec_mulVec, pinv_mul_one_sub_mul_pinv, zero_mulVec] at hmul
    exact hmul.symm

section ProjectorsRight

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- `1 - A.pinv * A` is the orthogonal projection matrix onto the Euclidean kernel of `A`. -/
theorem one_sub_pinv_mul_eq_starProjectionMatrix (A : Matrix m n 𝕜) :
    1 - A.pinv * A = (LinearMap.ker A.toEuclideanLin).starProjectionMatrix := by
  classical
  rw [ker_toEuclideanLin_eq_orthogonal_range_conjTranspose,
    Submodule.starProjectionMatrix_orthogonal, pinv_mul_eq_starProjectionMatrix]

/-- `A * (1 - A.pinv * A) = 0`. -/
@[simp]
theorem mul_one_sub_pinv_mul (A : Matrix m n 𝕜) : A * (1 - A.pinv * A) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]

/-- `(1 - A.pinv * A) * Aᴴ = 0`. -/
@[simp]
theorem one_sub_pinv_mul_mul_conjTranspose (A : Matrix m n 𝕜) :
    (1 - A.pinv * A) * Aᴴ = 0 := by
  have h : (1 - A.pinv * A)ᴴ = 1 - A.pinv * A := by
    rw [conjTranspose_sub, conjTranspose_one, (isHermitian_pinv_mul A).eq]
  simpa only [conjTranspose_mul, h, conjTranspose_zero] using
    congrArg Matrix.conjTranspose (mul_one_sub_pinv_mul A)

/-- `(1 - A.pinv * A) * A.pinv = 0`. -/
@[simp]
theorem one_sub_pinv_mul_mul_pinv (A : Matrix m n 𝕜) : (1 - A.pinv * A) * A.pinv = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, pinv_mul_self_mul_pinv, sub_self]

/-- `1 - A.pinv * A` is Hermitian. -/
theorem isHermitian_one_sub_pinv_mul (A : Matrix m n 𝕜) : (1 - A.pinv * A).IsHermitian := by
  classical
  rw [one_sub_pinv_mul_eq_starProjectionMatrix]
  exact Submodule.isHermitian_starProjectionMatrix _

/-- `1 - A.pinv * A` is idempotent. -/
theorem isIdempotentElem_one_sub_pinv_mul (A : Matrix m n 𝕜) :
    IsIdempotentElem (1 - A.pinv * A) := by
  classical
  rw [one_sub_pinv_mul_eq_starProjectionMatrix]
  exact Submodule.isIdempotentElem_starProjectionMatrix _

/-- `(1 - A.pinv * A) *ᵥ v = v` if and only if `A *ᵥ v = 0`. -/
theorem one_sub_pinv_mul_mulVec_eq_self_iff (A : Matrix m n 𝕜) (v : n → 𝕜) :
    (1 - A.pinv * A) *ᵥ v = v ↔ v ∈ LinearMap.ker A.mulVecLin := by
  rw [sub_mulVec, one_mulVec, sub_eq_self, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hv
    have hmul := congrArg (A *ᵥ ·) hv
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_mul_self, mulVec_zero] at hmul
  · intro hv
    rw [← mulVec_mulVec, hv, mulVec_zero]

/-- The column space of `1 - A.pinv * A` equals the kernel of `A`. -/
theorem range_mulVecLin_one_sub_pinv_mul (A : Matrix m n 𝕜) :
    LinearMap.range (1 - A.pinv * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mul_one_sub_pinv_mul,
      zero_mulVec]
  · intro hv
    exact ⟨v, (one_sub_pinv_mul_mulVec_eq_self_iff A v).mpr hv⟩

/-- `(1 - A.pinv * A).rank = Fintype.card n - A.rank`. -/
theorem rank_one_sub_pinv_mul (A : Matrix m n 𝕜) :
    (1 - A.pinv * A).rank = Fintype.card n - A.rank := by
  have hsum := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, ← range_mulVecLin_one_sub_pinv_mul,
    Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hsum
  omega

end ProjectorsRight

/-- `(1 - A * A.pinv).rank = Fintype.card m - A.rank`. -/
theorem rank_one_sub_mul_pinv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n 𝕜) :
    (1 - A * A.pinv).rank = Fintype.card m - A.rank := by
  have hsub : 1 - A * A.pinv = (1 - Aᴴ.pinv * Aᴴ)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, pinv_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [hsub, rank_conjTranspose, rank_one_sub_pinv_mul Aᴴ, rank_conjTranspose]

private lemma reindex_mul_reindex {𝕜 m k n m' k' n' : Type*} [Semiring 𝕜]
    [Fintype k] [Fintype k'] (e₁ : m ≃ m') (e₂ : k ≃ k') (e₃ : n ≃ n')
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    reindex e₁ e₂ A * reindex e₂ e₃ B = reindex e₁ e₃ (A * B) := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e₂.symm (fun x ↦ A (e₁.symm i) x * B x (e₃.symm j))

/-- Reindexing commutes with `Matrix.pinv`. -/
theorem reindex_pinv {𝕜 m n m' n' : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n') (W : Matrix m n 𝕜) :
    (reindex e₁ e₂ W).pinv = reindex e₂ e₁ W.pinv := by
  have hmp := isMoorePenroseInverse_pinv W
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc reindex e₁ e₂ W * reindex e₂ e₁ W.pinv * reindex e₁ e₂ W
        = reindex e₁ e₁ (W * W.pinv) * reindex e₁ e₂ W := by
            rw [reindex_mul_reindex e₁ e₂ e₁]
      _ = reindex e₁ e₂ (W * W.pinv * W) := by rw [reindex_mul_reindex e₁ e₁ e₂]
      _ = reindex e₁ e₂ W := by rw [hmp.1]
  · calc reindex e₂ e₁ W.pinv * reindex e₁ e₂ W * reindex e₂ e₁ W.pinv
        = reindex e₂ e₂ (W.pinv * W) * reindex e₂ e₁ W.pinv := by
            rw [reindex_mul_reindex e₂ e₁ e₂]
      _ = reindex e₂ e₁ (W.pinv * W * W.pinv) := by rw [reindex_mul_reindex e₂ e₂ e₁]
      _ = reindex e₂ e₁ W.pinv := by rw [hmp.2.1]
  · rw [reindex_mul_reindex e₁ e₂ e₁]
    rw [IsHermitian, conjTranspose_reindex]
    exact congrArg (reindex e₁ e₁) hmp.2.2.1.eq
  · rw [reindex_mul_reindex e₂ e₁ e₂]
    rw [IsHermitian, conjTranspose_reindex]
    exact congrArg (reindex e₂ e₂) hmp.2.2.2.eq


/-! ### 2. SVD Projector Factorizations and Orthogonality -/

section SVDProjectors

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Rank-truncated diagonal formula `D.sigmaMatrix * D.pinvSigmaMatrix = diag(i < W.rank)`. -/
theorem UnitarySVD.IsUnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix_eq {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) :
    D.sigmaMatrix * D.pinvSigmaMatrix =
      diagonal fun i : Fin m ↦ if i.val < W.rank then (1 : 𝕜) else 0 := by
  rw [D.sigmaMatrix_mul_pinvSigmaMatrix]
  congr 1
  funext i
  by_cases hi : i.val < min m n
  · rw [dite_eq_left hi]
    have hpos : D.σ ⟨i.val, hi⟩ ≠ 0 ↔ i.val < W.rank := by
      have hp := h.sigma_pos_iff_lt_rank ⟨i.val, hi⟩
      exact ⟨fun hne ↦ hp.mp (lt_of_le_of_ne (h.nonneg _) hne.symm), fun hr ↦ (hp.mpr hr).ne'⟩
    by_cases hlt : i.val < W.rank
    · rw [ite_eq_left (hpos.mpr hlt), ite_eq_left hlt]
    · rw [ite_eq_right (mt hpos.mp hlt), ite_eq_right hlt]
  · rw [dite_eq_right hi]
    have hr : W.rank ≤ min m n :=
      le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
    have hge : ¬ i.val < W.rank := fun hlt ↦ hi (lt_of_lt_of_le hlt hr)
    rw [ite_eq_right hge]

/-- Rank-truncated diagonal formula `D.pinvSigmaMatrix * D.sigmaMatrix = diag(j < W.rank)`. -/
theorem UnitarySVD.IsUnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix_eq {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) :
    D.pinvSigmaMatrix * D.sigmaMatrix =
      diagonal fun j : Fin n ↦ if j.val < W.rank then (1 : 𝕜) else 0 := by
  rw [D.pinvSigmaMatrix_mul_sigmaMatrix]
  congr 1
  funext j
  by_cases hj : j.val < min m n
  · rw [dite_eq_left hj]
    have hpos : D.σ ⟨j.val, hj⟩ ≠ 0 ↔ j.val < W.rank := by
      have hp := h.sigma_pos_iff_lt_rank ⟨j.val, hj⟩
      exact ⟨fun hne ↦ hp.mp (lt_of_le_of_ne (h.nonneg _) hne.symm), fun hr ↦ (hp.mpr hr).ne'⟩
    by_cases hlt : j.val < W.rank
    · rw [ite_eq_left (hpos.mpr hlt), ite_eq_left hlt]
    · rw [ite_eq_right (mt hpos.mp hlt), ite_eq_right hlt]
  · rw [dite_eq_right hj]
    have hr : W.rank ≤ min m n :=
      le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
    have hge : ¬ j.val < W.rank := fun hlt ↦ hj (lt_of_lt_of_le hlt hr)
    rw [ite_eq_right hge]

/-- SVD factorization of `1 - W * W.pinv`:
`D.U * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ`. -/
theorem UnitarySVD.IsUnitarySVD.one_sub_mul_pinv_eq {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) :
    1 - W * W.pinv = D.U * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
  rw [h.mul_pinv_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.mul_conjTranspose_left]

/-- SVD factorization of `1 - W.pinv * W`:
`D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ`. -/
theorem UnitarySVD.IsUnitarySVD.one_sub_pinv_mul_eq {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) :
    1 - W.pinv * W = D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ := by
  rw [h.pinv_mul_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.mul_conjTranspose_right]

/-- `(1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.pinvSigmaMatrix = 0`. -/
theorem UnitarySVD.one_sub_pinvSigmaMatrix_mul_sigmaMatrix_mul_pinvSigmaMatrix
    (D : UnitarySVD 𝕜 m n) :
    (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.pinvSigmaMatrix = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul,
    D.pinvSigmaMatrix_mul_sigmaMatrix_mul_pinvSigmaMatrix, sub_self]

/-- `D.pinvSigmaMatrix * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) = 0`. -/
theorem UnitarySVD.pinvSigmaMatrix_mul_one_sub_sigmaMatrix_mul_pinvSigmaMatrix
    (D : UnitarySVD 𝕜 m n) :
    D.pinvSigmaMatrix * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    D.pinvSigmaMatrix_mul_sigmaMatrix_mul_pinvSigmaMatrix, sub_self]

/-- Left kernel projector kills `D.V * D.pinvSigmaMatrix * M * D.Uᴴ` for any `M`. -/
theorem UnitarySVD.IsUnitarySVD.one_sub_pinv_mul_mul_svd_term {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) (M : Matrix (Fin m) (Fin m) 𝕜) :
    (1 - W.pinv * W) * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) = 0 := by
  rw [h.one_sub_pinv_mul_eq]
  calc D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ *
        (D.V * D.pinvSigmaMatrix * M * D.Uᴴ)
      = D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * D.V) *
          D.pinvSigmaMatrix * M * D.Uᴴ := by simp only [Matrix.mul_assoc]
    _ = D.V * ((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.pinvSigmaMatrix) * M * D.Uᴴ := by
          rw [h.conjTranspose_mul_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [D.one_sub_pinvSigmaMatrix_mul_sigmaMatrix_mul_pinvSigmaMatrix,
            Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- The column space of `D.V * D.pinvSigmaMatrix * M * D.Uᴴ` lies in `range Wᴴ.mulVecLin`. -/
theorem UnitarySVD.IsUnitarySVD.range_mulVecLin_svd_term_le {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) (M : Matrix (Fin m) (Fin m) 𝕜) :
    LinearMap.range (D.V * D.pinvSigmaMatrix * M * D.Uᴴ).mulVecLin ≤
      LinearMap.range Wᴴ.mulVecLin := by
  rintro y ⟨x, rfl⟩
  have hzero : (1 - W.pinv * W) * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) = 0 :=
    h.one_sub_pinv_mul_mul_svd_term M
  have hproj : (W.pinv * W) * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) =
      D.V * D.pinvSigmaMatrix * M * D.Uᴴ := by
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hzero
  have hher : W.pinv * W = Wᴴ * W.pinvᴴ := by
    calc W.pinv * W = (W.pinv * W)ᴴ := (isHermitian_pinv_mul W).eq.symm
      _ = Wᴴ * W.pinvᴴ := conjTranspose_mul _ _
  refine ⟨W.pinvᴴ *ᵥ ((D.V * D.pinvSigmaMatrix * M * D.Uᴴ) *ᵥ x), ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hher, mulVec_mulVec, hproj]

/-- Right kernel projector `1 - W * W.pinv` kills `D.V * D.pinvSigmaMatrix * M * D.Uᴴ` whenever `M`
has zero top-right `(W.rank × (m - W.rank))` block. -/
theorem UnitarySVD.IsUnitarySVD.svd_term_mul_one_sub_mul_pinv {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) {M : Matrix (Fin m) (Fin m) 𝕜}
    (hM : ∀ i j : Fin m, i.val < W.rank → W.rank ≤ j.val → M i j = 0) :
    (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) * (1 - W * W.pinv) = 0 := by
  have hP : D.Uᴴ * (1 - W * W.pinv) = (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
    rw [h.one_sub_mul_pinv_eq]
    calc D.Uᴴ * (D.U * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ)
        = (D.Uᴴ * D.U) * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
            rw [h.conjTranspose_mul_left, Matrix.one_mul]
  have hmid : D.pinvSigmaMatrix * M * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) = 0 := by
    rw [h.sigmaMatrix_mul_pinvSigmaMatrix_eq]
    ext j k
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hk : k.val < W.rank
    · simp [hk]
    · have hkge : W.rank ≤ k.val := not_lt.mp hk
      rw [ite_eq_right hk, mul_zero, sub_zero, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i.val < W.rank
      · rw [hM i k hi hkge, mul_zero]
      · have hige : W.rank ≤ i.val := not_lt.mp hi
        by_cases hij : j.val = i.val
        · have hjmin : j.val < min m n := Nat.lt_min.2 ⟨hij ▸ i.isLt, j.isLt⟩
          have himin : i.val < min m n := Nat.lt_min.2 ⟨i.isLt, hij ▸ j.isLt⟩
          have hσ0 : D.σ ⟨j.val, hjmin⟩ = 0 := (h.sigma_eq_zero_iff ⟨j.val, hjmin⟩).mpr (hij ▸ hige)
          have hσeq : D.σ ⟨j.val, Nat.lt_min.2 ⟨hij ▸ i.isLt, j.isLt⟩⟩ = D.σ ⟨j.val, hjmin⟩ := rfl
          have hσeq2 : D.σ ⟨i.val, himin⟩ = D.σ ⟨j.val, hjmin⟩ := congrArg D.σ (Fin.ext hij.symm)
          rw [UnitarySVD.pinvSigmaMatrix_apply, dite_eq_left hij, hσeq, hσ0]
          simp
        · simp [UnitarySVD.pinvSigmaMatrix_apply, hij]
  calc (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) * (1 - W * W.pinv)
      = D.V * D.pinvSigmaMatrix * M * (D.Uᴴ * (1 - W * W.pinv)) := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.pinvSigmaMatrix * M * (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
          rw [hP]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]

end SVDProjectors

/-! ### 3. Gram Eigenspaces and Singular-Value Multiplicities -/

section GramEigenspaces

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Every Hermitian matrix `A : Matrix (Fin m) (Fin m) 𝕜` has `mulVecLin` spanned by its
eigenspaces. -/
theorem IsHermitian.iSup_eigenspace_mulVecLin_eq_top {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) :
    ⨆ μ : 𝕜, Module.End.eigenspace A.mulVecLin μ = ⊤ := by
  let e : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 (Fin m)) := hA.eigenvectorBasis
  let b : Module.Basis (Fin m) 𝕜 (Fin m → 𝕜) :=
    e.toBasis.map (WithLp.linearEquiv 2 𝕜 (Fin m → 𝕜))
  refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun j ↦ ?_
  refine Submodule.mem_iSup_of_mem ((hA.eigenvalues j : ℝ) : 𝕜) ?_
  have hbj : b j = ⇑(hA.eigenvectorBasis j) := rfl
  rw [hbj, Module.End.mem_eigenspace_iff, mulVecLin_apply, hA.mulVec_eigenvectorBasis j,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- For any matrix `W : Matrix (Fin m) (Fin n) 𝕜`, the eigenspaces of `(W * Wᴴ).mulVecLin` span
`Fin m → 𝕜`. -/
theorem iSup_eigenspace_mul_conjTranspose_eq_top (W : Matrix (Fin m) (Fin n) 𝕜) :
    ⨆ μ : 𝕜, Module.End.eigenspace (W * Wᴴ).mulVecLin μ = ⊤ :=
  (isHermitian_mul_conjTranspose_self W).iSup_eigenspace_mulVecLin_eq_top

/-- The `0`-eigenspace of `(W * Wᴴ).mulVecLin` coincides with `LinearMap.ker Wᴴ.mulVecLin`. -/
theorem eigenspace_mul_conjTranspose_zero_eq_ker (W : Matrix (Fin m) (Fin n) 𝕜) :
    Module.End.eigenspace (W * Wᴴ).mulVecLin 0 = LinearMap.ker Wᴴ.mulVecLin := by
  ext x
  rw [Module.End.mem_eigenspace_iff, zero_smul, LinearMap.mem_ker, mulVecLin_apply,
    mulVecLin_apply]
  constructor
  · intro hx
    have hdot : star (Wᴴ *ᵥ x) ⬝ᵥ (Wᴴ *ᵥ x) = 0 := by
      calc star (Wᴴ *ᵥ x) ⬝ᵥ (Wᴴ *ᵥ x)
          = (star x ᵥ* W) ⬝ᵥ (Wᴴ *ᵥ x) := by simp [star_mulVec]
        _ = star x ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ x)) := (dotProduct_mulVec _ _ _).symm
        _ = star x ⬝ᵥ ((W * Wᴴ) *ᵥ x) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hx, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp hdot
  · intro hx
    rw [← mulVec_mulVec, hx, mulVec_zero]

/-- For a strictly positive singular value `s > 0`, the dimension of the `(s ^ 2)`-eigenspace of
`(W * Wᴴ).mulVecLin` equals the multiplicity of `s` among the singular values of `W`. -/
theorem UnitarySVD.IsUnitarySVD.finrank_eigenspace_mul_conjTranspose_eq_card
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    {s : ℝ} (hs : 0 < s) :
    Module.finrank 𝕜 (Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜)) =
      (Finset.univ.filter fun i : Fin (min m n) ↦ D.σ i = s).card := by
  let d : Fin m → 𝕜 := fun i ↦
    if hi : i.val < min m n then ((D.σ ⟨i.val, hi⟩ ^ 2 : ℝ) : 𝕜) else 0
  have hWW : W * Wᴴ = D.U * diagonal d * D.Uᴴ := by
    rw [h.mul_conjTranspose_eq, D.sigmaMatrix_mul_conjTranspose_self]
  let eU : (Fin m → 𝕜) ≃ₗ[𝕜] (Fin m → 𝕜) :=
    { toFun := fun v ↦ D.U *ᵥ v
      invFun := fun v ↦ D.Uᴴ *ᵥ v
      map_add' := fun u v ↦ D.U.mulVec_add u v
      map_smul' := fun c v ↦ D.U.mulVec_smul c v
      left_inv := fun v ↦ by dsimp only; rw [mulVec_mulVec, h.conjTranspose_mul_left, one_mulVec]
      right_inv := fun v ↦ by dsimp only; rw [mulVec_mulVec, h.mul_conjTranspose_left, one_mulVec] }
  let μ : 𝕜 := ((s ^ 2 : ℝ) : 𝕜)
  have hmap : Submodule.map eU.toLinearMap (Module.End.eigenspace (diagonal d).mulVecLin μ) =
      Module.End.eigenspace (W * Wᴴ).mulVecLin μ := by
    ext u
    rw [Submodule.mem_map, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hv
      simp only [eU, mulVecLin_apply, hWW]
      calc (D.U * diagonal d * D.Uᴴ) *ᵥ (D.U *ᵥ v)
          = (D.U * diagonal d) *ᵥ (D.Uᴴ *ᵥ (D.U *ᵥ v)) := (mulVec_mulVec _ _ _).symm
        _ = (D.U * diagonal d) *ᵥ ((D.Uᴴ * D.U) *ᵥ v) :=
              congrArg ((D.U * diagonal d) *ᵥ ·) (mulVec_mulVec v D.Uᴴ D.U)
        _ = (D.U * diagonal d) *ᵥ v := by rw [h.conjTranspose_mul_left, one_mulVec]
        _ = D.U *ᵥ (diagonal d *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = D.U *ᵥ (μ • v) := congrArg (D.U *ᵥ ·) hv
        _ = μ • (D.U *ᵥ v) := D.U.mulVec_smul μ v
    · intro hu
      refine ⟨D.Uᴴ *ᵥ u, ?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
        have hu' : D.U *ᵥ (diagonal d *ᵥ (D.Uᴴ *ᵥ u)) = D.U *ᵥ (μ • (D.Uᴴ *ᵥ u)) := by
          calc D.U *ᵥ (diagonal d *ᵥ (D.Uᴴ *ᵥ u))
              = (W * Wᴴ) *ᵥ u := by rw [hWW, ← mulVec_mulVec, ← mulVec_mulVec]
            _ = μ • u := by simpa only [mulVecLin_apply] using hu
            _ = μ • (D.U *ᵥ (D.Uᴴ *ᵥ u)) := by
                  rw [mulVec_mulVec, h.mul_conjTranspose_left, one_mulVec]
            _ = D.U *ᵥ (μ • (D.Uᴴ *ᵥ u)) := (D.U.mulVec_smul μ _).symm
        exact eU.injective hu'
      · simp [eU, mulVec_mulVec, h.mul_conjTranspose_left]
  rw [← hmap, LinearEquiv.finrank_map_eq]
  let S : Set (Fin m) := {i | d i = μ}
  let eDiag : Module.End.eigenspace (diagonal d).mulVecLin μ ≃ₗ[𝕜] (S → 𝕜) :=
    { toFun := fun v i ↦ v.val i.val
      invFun := fun g ↦
        ⟨fun j ↦ if hj : d j = μ then g ⟨j, hj⟩ else 0, by
          rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
          ext j
          rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hj : d j = μ
          · rw [dite_eq_left hj, hj]
          · rw [dite_eq_right hj, mul_zero, mul_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        ext j
        have hv := congrFun (Module.End.mem_eigenspace_iff.mp v.property) j
        rw [mulVecLin_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hv
        by_cases hj : d j = μ
        · dsimp only; rw [dite_eq_left hj]
        · have hsub : (d j - μ) * v.val j = 0 := by linear_combination hv
          have hvj : v.val j = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hj)
          dsimp only; rw [dite_eq_right hj, hvj]
      right_inv := fun g ↦ by
        ext ⟨j, hj⟩
        have hj' : d j = μ := hj
        dsimp only
        rw [dite_eq_left hj'] }
  rw [LinearEquiv.finrank_eq eDiag, Module.finrank_fintype_fun_eq_card,
    Fintype.card_of_subtype (Finset.univ.filter fun i : Fin m ↦ d i = μ) (by simp [S])]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i.val, ?_⟩)
    (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
    (fun k hk ↦ ?_)
  · by_contra hge
    have hdi0 : d i = 0 := dite_eq_right hge
    have hdeq : d i = μ := (Finset.mem_filter.mp hi).2
    have hsq0 : ((s ^ 2 : ℝ) : 𝕜) = 0 := hdi0 ▸ hdeq.symm
    have hs0 : s ^ 2 = 0 := RCLike.ofReal_eq_zero.mp hsq0
    exact (pow_pos hs 2).ne' hs0
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hi_min : i.val < min m n := by
      by_contra hge
      have hdi0 : d i = 0 := dite_eq_right hge
      exact (pow_pos hs 2).ne' (RCLike.ofReal_eq_zero.mp (hdi0 ▸ hi.symm))
    have hd_sq : D.σ ⟨i.val, hi_min⟩ ^ 2 = s ^ 2 := by
      have hdeq : ((D.σ ⟨i.val, hi_min⟩ ^ 2 : ℝ) : 𝕜) = ((s ^ 2 : ℝ) : 𝕜) := by
        dsimp only [d] at hi
        rwa [dite_eq_left hi_min] at hi
      exact RCLike.ofReal_injective hdeq
    exact (sq_eq_sq₀ (h.nonneg _) hs.le).mp hd_sq
  · refine ⟨Fin.castLE (min_le_left m n) k, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hks : D.σ k = s := hk
    have hk_min : (Fin.castLE (min_le_left m n) k).val < min m n := k.isLt
    have hdeq : d (Fin.castLE (min_le_left m n) k) = ((D.σ k ^ 2 : ℝ) : 𝕜) := by
      dsimp only [d]
      rw [dite_eq_left hk_min]
      exact congrArg (fun x ↦ ((D.σ x ^ 2 : ℝ) : 𝕜)) (Fin.ext rfl)
    rw [hdeq, hks]

/-- On the `(s ^ 2)`-eigenspace of `W * Wᴴ` (`s ≠ 0`), `W.pinv` acts by
`W.pinv *ᵥ u = ((s ^ 2 : ℝ) : 𝕜)⁻¹ • Wᴴ *ᵥ u`. -/
theorem pinv_mulVec_of_mem_eigenspace_mul_conjTranspose (W : Matrix (Fin m) (Fin n) 𝕜)
    {s : ℝ} (hs : s ≠ 0) {u : Fin m → 𝕜}
    (hu : u ∈ Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜)) :
    W.pinv *ᵥ u = ((s ^ 2 : ℝ) : 𝕜)⁻¹ • (Wᴴ *ᵥ u) := by
  have heig : (W * Wᴴ) *ᵥ u = ((s ^ 2 : ℝ) : 𝕜) • u := by
    simpa only [Module.End.mem_eigenspace_iff, mulVecLin_apply] using hu
  have hmul : (W.pinv * W * Wᴴ) = Wᴴ := by
    have h1 : W.pinv * W = (W.pinv * W)ᴴ := (isHermitian_pinv_mul W).eq.symm
    calc W.pinv * W * Wᴴ = (W.pinv * W)ᴴ * Wᴴ := by rw [← h1]
      _ = (W * (W.pinv * W))ᴴ := (conjTranspose_mul W (W.pinv * W)).symm
      _ = (W * W.pinv * W)ᴴ := by rw [Matrix.mul_assoc]
      _ = Wᴴ := by rw [mul_pinv_mul_self]
  have hs2 : ((s ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    simpa only [ne_eq, RCLike.ofReal_eq_zero, sq_eq_zero_iff] using hs
  have hact : ((s ^ 2 : ℝ) : 𝕜) • (W.pinv *ᵥ u) = Wᴴ *ᵥ u := by
    calc ((s ^ 2 : ℝ) : 𝕜) • (W.pinv *ᵥ u)
        = W.pinv *ᵥ (((s ^ 2 : ℝ) : 𝕜) • u) := (W.pinv.mulVec_smul _ u).symm
      _ = W.pinv *ᵥ ((W * Wᴴ) *ᵥ u) := by rw [heig]
      _ = (W.pinv * W * Wᴴ) *ᵥ u := by rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = Wᴴ *ᵥ u := by rw [hmul]
  rw [← hact, smul_smul, inv_mul_cancel₀ hs2, one_smul]

end GramEigenspaces

/-! ### 4. Positive-Semidefinite Cube Idempotency and Hermitian Projection Commutation -/

section CubicIdempotency

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Any positive-semidefinite matrix `H` satisfying `H ^ 3 = H` is idempotent (`H ^ 2 = H`). -/
theorem PosSemidef.pow_two_eq_self_of_pow_three_eq_self {H : Matrix m m 𝕜}
    (hH : H.PosSemidef) (h3 : H ^ 3 = H) : H ^ 2 = H := by
  let U : Matrix m m 𝕜 := (hH.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  let d : m → ℝ := hH.isHermitian.eigenvalues
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp hH.isHermitian.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.property
  have hspec : H = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def, U, d] using
      hH.isHermitian.spectral_theorem
  have hpow : ∀ k : ℕ, H ^ k = U * (diagonal (fun i ↦ (d i : 𝕜))) ^ k * Uᴴ := by
    intro k
    induction k with
    | zero => simpa [pow_zero] using hU1.symm
    | succ n ih =>
        calc H ^ (n + 1) = H ^ n * H := pow_succ H n
          _ = (U * (diagonal fun i ↦ (d i : 𝕜)) ^ n * Uᴴ) *
                (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) := by
                rw [ih]; nth_rw 1 [hspec]
          _ = U * (diagonal fun i ↦ (d i : 𝕜)) ^ n * (Uᴴ * U) *
                diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * ((diagonal fun i ↦ (d i : 𝕜)) ^ n *
                diagonal (fun i ↦ (d i : 𝕜))) * Uᴴ := by
                rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (diagonal fun i ↦ (d i : 𝕜)) ^ (n + 1) * Uᴴ := by rw [← pow_succ]
  have hmul : Uᴴ * (U * (diagonal (fun i ↦ (d i : 𝕜))) ^ 3 * Uᴴ) * U =
      Uᴴ * (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) * U := by
    congr 1; congr 1
    rw [← hpow 3, h3, hspec]
  have hdiag3 : (diagonal (fun i ↦ (d i : 𝕜))) ^ 3 = diagonal (fun i ↦ (d i : 𝕜)) := by
    have hsimp : Uᴴ * (U * diagonal (fun i ↦ (d i : 𝕜)) ^ 3 * Uᴴ) * U =
        diagonal (fun i ↦ (d i : 𝕜)) ^ 3 := by
      calc Uᴴ * (U * diagonal (fun i ↦ (d i : 𝕜)) ^ 3 * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun i ↦ (d i : 𝕜)) ^ 3 * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ (d i : 𝕜)) ^ 3 := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    have hsimp1 : Uᴴ * (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) * U =
        diagonal (fun i ↦ (d i : 𝕜)) := by
      calc Uᴴ * (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun i ↦ (d i : 𝕜)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ (d i : 𝕜)) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp, hsimp1] at hmul
  have hd2 : ∀ i, d i ^ 2 = d i := by
    intro i
    have hdi3 : ((d i ^ 3 : ℝ) : 𝕜) = (d i : 𝕜) := by
      have h0 := congrFun (congrFun hdiag3 i) i
      rw [diagonal_pow] at h0
      simpa only [diagonal_apply_eq, Pi.pow_apply, ← RCLike.ofReal_pow] using h0
    have hreal : d i ^ 3 = d i := RCLike.ofReal_injective hdi3
    have hnonneg : 0 ≤ d i := hH.eigenvalues_nonneg i
    have hfac : d i * (d i - 1) * (d i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h01 | hneg
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · simp [h0]
      · simp [sub_eq_zero.mp h1]
    · linarith
  have hdiag2 : (diagonal (fun i ↦ (d i : 𝕜))) ^ 2 = diagonal (fun i ↦ (d i : 𝕜)) := by
    rw [diagonal_pow]
    congr 1; funext i; rw [Pi.pow_apply, ← RCLike.ofReal_pow, hd2 i]
  rw [hpow 2, hdiag2, ← hspec]

/-- Any positive-semidefinite matrix `H` satisfying `H ^ 3 = H` is idempotent. -/
theorem PosSemidef.isIdempotentElem_of_pow_three_eq_self {H : Matrix m m 𝕜}
    (hH : H.PosSemidef) (h3 : H ^ 3 = H) : IsIdempotentElem H := by
  simpa [IsIdempotentElem, sq] using hH.pow_two_eq_self_of_pow_three_eq_self h3

/-- For two Hermitian orthogonal projection matrices `P, Q`, `(P * Q) ^ 3 = P * Q` holds if and
only if `P * Q = Q * P`. -/
theorem pow_three_eq_self_iff_commute_of_isHermitian_of_isIdempotentElem {P Q : Matrix m m 𝕜}
    (hPH : P.IsHermitian) (hPI : IsIdempotentElem P)
    (hQH : Q.IsHermitian) (hQI : IsIdempotentElem Q) :
    (P * Q) ^ 3 = P * Q ↔ P * Q = Q * P := by
  have hPP : P * P = P := hPI.eq
  have hQQ : Q * Q = Q := hQI.eq
  constructor
  · intro h3
    let H : Matrix m m 𝕜 := Q * P * Q
    have hHpsd : H.PosSemidef := by
      have hHfact : (P * Q)ᴴ * (P * Q) = H := by
        calc (P * Q)ᴴ * (P * Q) = Qᴴ * Pᴴ * (P * Q) := by rw [conjTranspose_mul]
          _ = Q * P * (P * Q) := by rw [hQH.eq, hPH.eq]
          _ = Q * (P * P) * Q := by simp only [Matrix.mul_assoc]
          _ = H := by rw [hPP]
      rw [← hHfact]
      exact posSemidef_conjTranspose_mul_self (P * Q)
    have hH3 : H ^ 3 = H := by
      have hPQ3 : P * Q * P * Q * P * Q = P * Q := by
        have h3' : (P * Q) ^ 2 * (P * Q) = P * Q := h3
        rw [sq] at h3'
        simpa only [Matrix.mul_assoc] using h3'
      calc H ^ 3 = H ^ 2 * H := rfl
        _ = (Q * P * Q) * (Q * P * Q) * (Q * P * Q) := by rw [sq]
        _ = Q * P * (Q * Q) * P * (Q * Q) * P * Q := by simp only [Matrix.mul_assoc]
        _ = Q * (P * Q * P * Q * P * Q) := by rw [hQQ]; simp only [Matrix.mul_assoc]
        _ = Q * (P * Q) := by rw [hPQ3]
        _ = H := (Matrix.mul_assoc Q P Q).symm
    have hH2 : H * H = H := by
      simpa only [sq] using hHpsd.pow_two_eq_self_of_pow_three_eq_self hH3
    have hQPQPQ : Q * P * Q * P * Q = Q * P * Q := by
      calc Q * P * Q * P * Q = Q * P * (Q * Q) * P * Q := by rw [hQQ]
        _ = H * H := by simp only [H, Matrix.mul_assoc]
        _ = Q * P * Q := hH2
    let D : Matrix m m 𝕜 := P * Q - Q * P * Q
    have hDH : Dᴴ = Q * P - Q * P * Q := by
      simp only [D, conjTranspose_sub, conjTranspose_mul, hPH.eq, hQH.eq, Matrix.mul_assoc]
    have hDD : Dᴴ * D = 0 := by
      dsimp only [D]
      rw [hDH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Q P P, hPP, Matrix.mul_assoc (Q * P) Q Q, hQQ]
      simp only [hQPQPQ]
      abel
    have hPQ : P * Q = Q * P * Q := sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hDD)
    have hQP : Q * P = Q * P * Q := by
      have hct := congrArg Matrix.conjTranspose hPQ
      simpa only [conjTranspose_mul, hPH.eq, hQH.eq, Matrix.mul_assoc] using hct
    exact hPQ.trans hQP.symm
  · intro hcomm
    have h2 : (P * Q) * (P * Q) = P * Q := by
      calc (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
        _ = P * (P * Q) * Q := by rw [hcomm]
        _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
        _ = P * Q := by rw [hPP, hQQ]
    calc (P * Q) ^ 3 = (P * Q) ^ 2 * (P * Q) := pow_succ (P * Q) 2
      _ = ((P * Q) * (P * Q)) * (P * Q) := by rw [sq]
      _ = (P * Q) * (P * Q) := congrArg (· * (P * Q)) h2
      _ = P * Q := h2

end CubicIdempotency

/-! ### 5. Concrete Non-Square and Non-Commuting Projector Witnesses -/

section Witnesses

/-- Concrete `2 × 3` complex verification of the four orthogonal projectors `W * W.pinv`,
`1 - W * W.pinv`, `W.pinv * W`, `1 - W.pinv * W` and their ranks. -/
theorem projectors_complex_two_three_witness :
    let W : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 * Complex.I else 0
    W.rank = 1 ∧
      (W * W.pinv).rank = 1 ∧ (1 - W * W.pinv).rank = 1 ∧
      (W.pinv * W).rank = 1 ∧ (1 - W.pinv * W).rank = 2 ∧
      W * W.pinv = (LinearMap.range W.toEuclideanLin).starProjectionMatrix := by
  intro W
  obtain ⟨D, hSVD, hrank, _, _, _⟩ := exists_unitarySVD_complex_two_three_witness
  have hWWp : (W * W.pinv).rank = 1 := by rw [rank_mul_pinv, hrank]
  have h1WWp : (1 - W * W.pinv).rank = 1 := by
    rw [rank_one_sub_mul_pinv, Fintype.card_fin, hrank]
  have hWpW : (W.pinv * W).rank = 1 := by rw [rank_pinv_mul, hrank]
  have h1WpW : (1 - W.pinv * W).rank = 2 := by
    rw [rank_one_sub_pinv_mul, Fintype.card_fin, hrank]
  exact ⟨hrank, hWWp, h1WWp, hWpW, h1WpW, mul_pinv_eq_starProjectionMatrix W⟩

/-- Explicit pair of `2 × 2` Hermitian orthogonal projection matrices `P, Q` over `ℝ` that fail to
commute (`P * Q ≠ Q * P`) and fail `(P * Q) ^ 3 = P * Q`. -/
theorem exists_noncommuting_orthogonal_projectors_fin_two :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P.IsHermitian ∧ IsIdempotentElem P ∧
      Q.IsHermitian ∧ IsIdempotentElem Q ∧
      P * Q ≠ Q * P ∧ (P * Q) ^ 3 ≠ P * Q := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hPH : P.IsHermitian := isHermitian_diagonal _
  have hPI : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hQH : Q.IsHermitian := by
    rw [IsHermitian]
    ext i j
    simp [Q]
  have hQI : IsIdempotentElem Q := by
    rw [IsIdempotentElem]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hPQne : P * Q ≠ Q * P := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hcube : (P * Q) ^ 3 ≠ P * Q := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    norm_num [pow_succ, P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨P, Q, hPH, hPI, hQH, hQI, hPQne, hcube⟩

end Witnesses

end Matrix
