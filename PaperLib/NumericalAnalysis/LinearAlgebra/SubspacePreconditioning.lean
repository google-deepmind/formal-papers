module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Null-Space Projectors, Block-Row Pseudoinverses, and Subspace Preconditioning

This module develops subspace-projection, block-row Moore–Penrose, singular-value interlacing, and
Frobenius orthogonal-elimination theory over star-ordered fields and `RCLike` scalar fields:

1. **Null-space projector (`Matrix.nullSpaceProj`) and Euclidean affine projection**:
   `B.nullSpaceProj = 1 - B.pinv * B` is a Hermitian, idempotent, PSD projector onto `ker B` of
   rank `|n| - B.rank`, equals `(ker B.toEuclideanLin).starProjection`, and gives the unique
   closest-point projection onto `{z | B z = d}`.
2. **Row-orthogonal stacked pseudoinverse**: `B * Cᴴ = 0` implies
   `(fromRows B C).pinv = fromCols B.pinv C.pinv`, projector additivity, and rank additivity.
3. **Block elimination and subspace preconditioning**: unitriangular left factorization relates
   `fromRows B (C * B.nullSpaceProj)` to `fromRows B C`, yielding unconditional row orthogonality,
   solution-set equivalence, projector/rank additivity, and consistent minimum-norm decomposition.
4. **Singular-value interlacing & conditioning**: for all `i : ℕ`,
   `σ_{i + rank(B)}(fromRows B C) ≤ σ_i(C * B.nullSpaceProj) ≤ σ_i(fromRows B C)`, giving
   non-increase of spectral/Frobenius norms and condition numbers and non-decrease of
   `minPosSingularValue` when `C * B.nullSpaceProj ≠ 0`.
5. **Frobenius splitting, CPQR step (`Matrix.rowOrthStep`), and Eckart–Young tail bounds**:
   `‖A‖_F^2 = ‖A B⁺ B‖_F^2 + ‖A P‖_F^2`, exact rank-1 energy drop, greedy max-row contraction,
   tail lower bound for `B.rank ≤ k`, and a strict-improvement `Fin 2` witness.

## Main declarations

- `Matrix.nullSpaceProj`, `Matrix.toEuclideanLin_nullSpaceProj_eq_starProjection_ker`,
  `Matrix.norm_sub_sq_eq_affine_proj`, `Matrix.existsUnique_affine_proj_min_norm`.
- `Matrix.pinv_fromRows_of_mul_conjTranspose_eq_zero`, `Matrix.fromRows_mulVec_eq_iff`,
  `Matrix.pinv_mul_fromRows_eq_add_nullSpaceProj`, `Matrix.rank_fromRows_eq_add_nullSpaceProj`,
  `Matrix.pinv_mulVec_fromRows_of_consistent`.
- `Matrix.singularValues_mul_nullSpaceProj_interlaces`,
  `Matrix.l2_opNorm_div_minPosSingularValue_mul_nullSpaceProj_le`,
  `Matrix.frobenius_norm_div_minPosSingularValue_mul_nullSpaceProj_le`.
- `Matrix.frobenius_norm_sq_eq_add_nullSpaceProj`, `Matrix.rowOrthStep`,
  `Matrix.frobenius_norm_sq_rowOrthStep_max_pivot_le`,
  `Matrix.sum_Ico_sq_singularValues_le_frobenius_norm_mul_nullSpaceProj_sq`,
  `Matrix.exists_subspacePrecond_strict_improvement_fin_two`.

## References

* Jamie Haddock, Benjamin Jarman, Chen Yap, *Paving the Way for Consensus: Convergence of Block
  Gossip Algorithms*, arXiv:2110.14609 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Complementary Row-Space (Null-Space) Projector -/

section NullSpaceProjAlgebra

variable {R p n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype p] [Fintype n] [DecidableEq n]

/-- The *null-space orthogonal projector* `B.nullSpaceProj = 1 - B.pinv * B : Matrix n n R` of a
rectangular matrix `B : Matrix p n R` over a star-ordered field `R`. -/
noncomputable def nullSpaceProj (B : Matrix p n R) : Matrix n n R := 1 - B.pinv * B

/-- Definitional expansion of `Matrix.nullSpaceProj`. -/
theorem nullSpaceProj_def (B : Matrix p n R) : B.nullSpaceProj = 1 - B.pinv * B := rfl

/-- The null-space projector of the zero matrix is the identity. -/
@[simp, grind =] theorem nullSpaceProj_zero : (0 : Matrix p n R).nullSpaceProj = 1 := by
  simp [nullSpaceProj_def]

/-- The null-space projector of the identity matrix is zero. -/
@[simp, grind =] theorem nullSpaceProj_one : (1 : Matrix n n R).nullSpaceProj = 0 := by
  simp [nullSpaceProj_def]

@[simp, grind =] theorem pinv_mul_add_nullSpaceProj (B : Matrix p n R) :
    B.pinv * B + B.nullSpaceProj = 1 := by simp [nullSpaceProj_def]

@[simp, grind =] theorem nullSpaceProj_add_pinv_mul (B : Matrix p n R) :
    B.nullSpaceProj + B.pinv * B = 1 := by simp [nullSpaceProj_def]

/-- `B.nullSpaceProj` is Hermitian. -/
@[simp] theorem isHermitian_nullSpaceProj (B : Matrix p n R) : B.nullSpaceProj.IsHermitian :=
  isHermitian_one.sub (isHermitian_pinv_mul B)

/-- Conjugate-transpose invariance `(B.nullSpaceProj)ᴴ = B.nullSpaceProj`. -/
@[simp, grind =] theorem conjTranspose_nullSpaceProj (B : Matrix p n R) :
    B.nullSpaceProjᴴ = B.nullSpaceProj := (isHermitian_nullSpaceProj B).eq

/-- Idempotence of `Matrix.nullSpaceProj`: `P * P = P`. -/
@[simp, grind =] theorem nullSpaceProj_mul_self (B : Matrix p n R) :
    B.nullSpaceProj * B.nullSpaceProj = B.nullSpaceProj := by
  have hidem : (B.pinv * B) * (B.pinv * B) = B.pinv * B := by
    rw [Matrix.mul_assoc B.pinv B, ← Matrix.mul_assoc B B.pinv B, mul_pinv_mul_self]
  rw [nullSpaceProj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, hidem, sub_self, sub_zero]

/-- `B.nullSpaceProj` annihilates `B` on the right: `B * B.nullSpaceProj = 0`. -/
@[simp, grind =] theorem mul_nullSpaceProj_eq_zero (B : Matrix p n R) :
    B * B.nullSpaceProj = 0 := by
  rw [nullSpaceProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self,
    sub_self]

/-- `B.nullSpaceProj` annihilates `Bᴴ` on the left: `B.nullSpaceProj * Bᴴ = 0`. -/
@[simp, grind =] theorem nullSpaceProj_mul_conjTranspose (B : Matrix p n R) :
    B.nullSpaceProj * Bᴴ = 0 := by
  simpa only [conjTranspose_mul, conjTranspose_nullSpaceProj, conjTranspose_zero] using
    congrArg conjTranspose (mul_nullSpaceProj_eq_zero B)

/-- `B.nullSpaceProj` annihilates `B.pinv` on the left: `B.nullSpaceProj * B.pinv = 0`. -/
@[simp, grind =] theorem nullSpaceProj_mul_pinv (B : Matrix p n R) :
    B.nullSpaceProj * B.pinv = 0 := by
  rw [nullSpaceProj_def, Matrix.sub_mul, Matrix.one_mul, pinv_mul_self_mul_pinv, sub_self]

/-- Orthogonality of row-space and null-space projectors: `B.pinv * B * B.nullSpaceProj = 0`. -/
@[simp, grind =] theorem pinv_mul_nullSpaceProj (B : Matrix p n R) :
    B.pinv * B * B.nullSpaceProj = 0 := by
  rw [Matrix.mul_assoc, mul_nullSpaceProj_eq_zero, Matrix.mul_zero]

@[simp, grind =] theorem nullSpaceProj_mul_pinv_mul (B : Matrix p n R) :
    B.nullSpaceProj * (B.pinv * B) = 0 := by
  rw [← Matrix.mul_assoc, nullSpaceProj_mul_pinv, Matrix.zero_mul]

/-- `B.nullSpaceProj` is positive semidefinite. -/
theorem posSemidef_nullSpaceProj (B : Matrix p n R) : B.nullSpaceProj.PosSemidef := by
  have h : B.nullSpaceProj = B.nullSpaceProjᴴ * B.nullSpaceProj := by
    rw [conjTranspose_nullSpaceProj, nullSpaceProj_mul_self]
  rw [h]; exact posSemidef_conjTranspose_mul_self B.nullSpaceProj

/-- `B.nullSpaceProj *ᵥ x = x` if and only if `B *ᵥ x = 0`. -/
theorem nullSpaceProj_mulVec_eq_self_iff (B : Matrix p n R) (x : n → R) :
    B.nullSpaceProj *ᵥ x = x ↔ B *ᵥ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hx, mulVec_mulVec, mul_nullSpaceProj_eq_zero, zero_mulVec]
  · rw [nullSpaceProj_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]

/-- The range of `B.nullSpaceProj.mulVecLin` is precisely the kernel of `B.mulVecLin`. -/
theorem range_mulVecLin_nullSpaceProj (B : Matrix p n R) :
    LinearMap.range B.nullSpaceProj.mulVecLin = LinearMap.ker B.mulVecLin := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hx ↦ ⟨x, (nullSpaceProj_mulVec_eq_self_iff B x).mpr hx⟩⟩
  rintro ⟨y, rfl⟩; rw [mulVec_mulVec, mul_nullSpaceProj_eq_zero, zero_mulVec]

/-- The rank of `B.nullSpaceProj` is the nullity `Fintype.card n - B.rank`. -/
theorem rank_nullSpaceProj (B : Matrix p n R) :
    B.nullSpaceProj.rank = Fintype.card n - B.rank := by
  have hsum := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Matrix.finrank_range_mulVecLin] at hsum
  have hker : B.nullSpaceProj.rank = Module.finrank R (LinearMap.ker B.mulVecLin) := by
    rw [← Matrix.finrank_range_mulVecLin, range_mulVecLin_nullSpaceProj]
  omega

/-- Algebraic form of the residual projection `A - A * B.pinv * B = A * B.nullSpaceProj`. -/
theorem sub_mul_pinv_mul_eq_mul_nullSpaceProj {m : Type*} (A : Matrix m n R) (B : Matrix p n R) :
    A - A * B.pinv * B = A * B.nullSpaceProj := by
  rw [nullSpaceProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

end NullSpaceProjAlgebra

/-! ### Euclidean Orthogonal Projection onto `ker B` and Affine Solution Spaces -/

section EuclideanAffineProj

variable {𝕜 p n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Over `[RCLike 𝕜]`, `B.nullSpaceProj.toEuclideanLin` coincides with the orthogonal projection
onto `LinearMap.ker B.toEuclideanLin`. -/
theorem toEuclideanLin_nullSpaceProj_eq_starProjection_ker [Fintype p] (B : Matrix p n 𝕜) :
    B.nullSpaceProj.toEuclideanLin =
      (LinearMap.ker B.toEuclideanLin).starProjection.toLinearMap := by
  classical
  refine LinearMap.ext fun x ↦ ?_
  have hmem : B.nullSpaceProj.toEuclideanLin x ∈ LinearMap.ker B.toEuclideanLin := by
    rw [LinearMap.mem_ker, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nullSpaceProj_eq_zero, map_zero, LinearMap.zero_apply]
  have horth : (B.pinv * B).toEuclideanLin x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; rw [LinearMap.mem_ker] at hz
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_pinv_mul B).eq, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hz,
      map_zero, inner_zero_left]
  have hsplit : x = (B.pinv * B).toEuclideanLin x + B.nullSpaceProj.toEuclideanLin x := by
    rw [← LinearMap.add_apply, ← map_add, pinv_mul_add_nullSpaceProj, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply]
  have hproj : (LinearMap.ker B.toEuclideanLin).starProjection x =
      B.nullSpaceProj.toEuclideanLin x := by
    conv_lhs => rw [hsplit]
    rw [map_add, (Submodule.starProjection_apply_eq_zero_iff _).mpr horth, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hmem]
  simpa only [ContinuousLinearMap.coe_coe] using hproj.symm

/-- Algebraic decomposition `y - B⁺ (B y - d) = B⁺ d + (1 - B⁺ B) y`. -/
theorem sub_pinv_toEuclideanLin_sub_eq [Fintype p] [DecidableEq p] (B : Matrix p n 𝕜)
    (y : EuclideanSpace 𝕜 n) (d : EuclideanSpace 𝕜 p) :
    y - B.pinv.toEuclideanLin (B.toEuclideanLin y - d) =
      B.pinv.toEuclideanLin d + B.nullSpaceProj.toEuclideanLin y := by
  have hP : B.nullSpaceProj.toEuclideanLin y = y - B.pinv.toEuclideanLin (B.toEuclideanLin y) := by
    rw [nullSpaceProj_def, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, toLpLin_mul_same, LinearMap.comp_apply]
  rw [map_sub, hP]; abel

/-- Feasibility of the affine projection: if `B x₀ = d`, then `B (y - B⁺ (B y - d)) = d`. -/
theorem toEuclideanLin_sub_pinv_sub_eq [Fintype p] [DecidableEq p] {B : Matrix p n 𝕜}
    {d : EuclideanSpace 𝕜 p} (hd : ∃ x₀ : EuclideanSpace 𝕜 n, B.toEuclideanLin x₀ = d)
    (y : EuclideanSpace 𝕜 n) :
    B.toEuclideanLin (y - B.pinv.toEuclideanLin (B.toEuclideanLin y - d)) = d := by
  obtain ⟨x₀, rfl⟩ := hd
  have hBB : B.toEuclideanLin (B.pinv.toEuclideanLin (B.toEuclideanLin (y - x₀))) =
      B.toEuclideanLin (y - x₀) := by
    rw [show B.toEuclideanLin (B.pinv.toEuclideanLin (B.toEuclideanLin (y - x₀))) =
      (B * B.pinv * B).toEuclideanLin (y - x₀) by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply], mul_pinv_mul_self]
  rw [map_sub, ← map_sub B.toEuclideanLin y x₀, hBB, map_sub, sub_sub_cancel]

/-- **Pythagorean identity for Euclidean affine projection**: for `B z = d` and
`p := y - B⁺ (B y - d)`, one has `‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - z‖ ^ 2`. -/
theorem norm_sub_sq_eq_affine_proj [Fintype p] [DecidableEq p] (B : Matrix p n 𝕜)
    (y : EuclideanSpace 𝕜 n) {d : EuclideanSpace 𝕜 p} {z : EuclideanSpace 𝕜 n}
    (hz : B.toEuclideanLin z = d) :
    let p := y - B.pinv.toEuclideanLin (B.toEuclideanLin y - d)
    ‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - z‖ ^ 2 := by
  intro p
  have hyp : y - p = (B.pinv * B).toEuclideanLin (y - z) := by
    dsimp only [p]
    rw [sub_sub_cancel, ← hz, ← map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hpz : p - z = B.nullSpaceProj.toEuclideanLin (y - z) := by
    have hsplit : z = (B.pinv * B).toEuclideanLin z + B.nullSpaceProj.toEuclideanLin z := by
      rw [← LinearMap.add_apply, ← map_add, pinv_mul_add_nullSpaceProj, toEuclideanLin, toLpLin_one,
        LinearMap.id_apply]
    dsimp only [p]; rw [sub_pinv_toEuclideanLin_sub_eq, ← hz, map_sub]
    have hPB : B.pinv.toEuclideanLin (B.toEuclideanLin z) = (B.pinv * B).toEuclideanLin z := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hPB]; conv_lhs => enter [2]; rw [hsplit]
    abel
  have horth : ⟪y - p, p - z⟫_𝕜 = 0 := by
    rw [hyp, hpz, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_pinv_mul B).eq, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      pinv_mul_nullSpaceProj, map_zero, LinearMap.zero_apply, inner_zero_right]
  rw [show y - z = (y - p) + (p - z) by abel, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]

/-- Closest-point optimality: if `B z = d`, then `‖y - (y - B⁺ (B y - d))‖ ≤ ‖y - z‖`. -/
theorem norm_sub_affine_proj_le [Fintype p] [DecidableEq p] (B : Matrix p n 𝕜)
    (y : EuclideanSpace 𝕜 n) {d : EuclideanSpace 𝕜 p} {z : EuclideanSpace 𝕜 n}
    (hz : B.toEuclideanLin z = d) :
    ‖y - (y - B.pinv.toEuclideanLin (B.toEuclideanLin y - d))‖ ≤ ‖y - z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_eq_affine_proj B y hz]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- Whenever `B x₀ = d` is consistent, `y - B⁺ (B y - d)` is the unique closest point to `y` in
the affine solution set `{z | B z = d}`. -/
theorem existsUnique_affine_proj_min_norm [Finite p] {B : Matrix p n 𝕜} {d : EuclideanSpace 𝕜 p}
    (hd : ∃ x₀ : EuclideanSpace 𝕜 n, B.toEuclideanLin x₀ = d) (y : EuclideanSpace 𝕜 n) :
    ∃! p : EuclideanSpace 𝕜 n,
      B.toEuclideanLin p = d ∧
        ∀ z : EuclideanSpace 𝕜 n, B.toEuclideanLin z = d → ‖y - p‖ ≤ ‖y - z‖ := by
  classical
  have := Fintype.ofFinite p
  set p₀ := y - B.pinv.toEuclideanLin (B.toEuclideanLin y - d)
  refine ⟨p₀, ⟨toEuclideanLin_sub_pinv_sub_eq hd y, fun z hz ↦ norm_sub_affine_proj_le B y hz⟩,
    fun p ⟨hp, hmin⟩ ↦ ?_⟩
  have hle_sq : ‖y - p‖ ^ 2 ≤ ‖y - p₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin p₀ (toEuclideanLin_sub_pinv_sub_eq hd y)) 2
  have hsq := norm_sub_sq_eq_affine_proj B y hp
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (p₀ - p)]) (norm_nonneg _)))).symm

end EuclideanAffineProj

/-! ### Row-Orthogonal Stacked Moore–Penrose Pseudoinverse -/

section RowOrthogonalPinv

variable {R p q n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]

/-- If `B * Cᴴ = 0`, then `B * C.pinv = 0`. -/
theorem mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero [Fintype q]
    {B : Matrix p n R} {C : Matrix q n R} (hBC : B * Cᴴ = 0) : B * C.pinv = 0 := by
  have hC : C.pinv = Cᴴ * C.pinvᴴ * C.pinv := by
    calc C.pinv = C.pinv * C * C.pinv := (pinv_mul_self_mul_pinv C).symm
      _ = (C.pinv * C)ᴴ * C.pinv := by rw [(isHermitian_pinv_mul C).eq]
      _ = Cᴴ * C.pinvᴴ * C.pinv := by rw [conjTranspose_mul]
  calc B * C.pinv = B * (Cᴴ * C.pinvᴴ * C.pinv) := congrArg (B * ·) hC
    _ = (B * Cᴴ) * (C.pinvᴴ * C.pinv) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hBC, Matrix.zero_mul]

/-- **Row-orthogonal stacked Moore–Penrose pseudoinverse**: if `B * Cᴴ = 0`, then
`(fromRows B C).pinv = fromCols B.pinv C.pinv`. -/
theorem pinv_fromRows_of_mul_conjTranspose_eq_zero [Fintype p] [Fintype q]
    {B : Matrix p n R} {C : Matrix q n R} (hBC : B * Cᴴ = 0) :
    (fromRows B C).pinv = fromCols B.pinv C.pinv := by
  have hCB : C * Bᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose hBC
  have hAG : fromRows B C * fromCols B.pinv C.pinv =
      fromBlocks (B * B.pinv) 0 0 (C * C.pinv) := by
    rw [fromRows_mul_fromCols, mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero hBC,
      mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero hCB]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul, add_zero, zero_add, mul_pinv_mul_self]
  · rw [Matrix.mul_assoc, hAG, fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  · rw [hAG]
    exact IsHermitian.fromBlocks (isHermitian_mul_pinv B) (by simp) (isHermitian_mul_pinv C)
  · rw [fromCols_mul_fromRows]; exact (isHermitian_pinv_mul B).add (isHermitian_pinv_mul C)

/-- When `B * Cᴴ = 0`, `(fromRows B C).pinv * fromRows B C = B.pinv * B + C.pinv * C`. -/
theorem pinv_mul_fromRows_of_mul_conjTranspose_eq_zero [Fintype p] [Fintype q]
    {B : Matrix p n R} {C : Matrix q n R} (hBC : B * Cᴴ = 0) :
    (fromRows B C).pinv * fromRows B C = B.pinv * B + C.pinv * C := by
  rw [pinv_fromRows_of_mul_conjTranspose_eq_zero hBC, fromCols_mul_fromRows]

/-- When `B * Cᴴ = 0`, `(fromRows B C).rank = B.rank + C.rank`. -/
theorem rank_fromRows_of_mul_conjTranspose_eq_zero [Finite p] [Finite q]
    {B : Matrix p n R} {C : Matrix q n R} (hBC : B * Cᴴ = 0) :
    (fromRows B C).rank = B.rank + C.rank := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have hCB : C * Bᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose hBC
  let P₁ : Matrix n n R := B.pinv * B; let P₂ : Matrix n n R := C.pinv * C
  have hP₁₂ : P₁ * P₂ = 0 := by
    rw [show P₁ * P₂ = B.pinv * (B * C.pinv) * C by simp [P₁, P₂, Matrix.mul_assoc],
      mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero hBC, Matrix.mul_zero, Matrix.zero_mul]
  have hP₂₁ : P₂ * P₁ = 0 := by
    rw [show P₂ * P₁ = C.pinv * (C * B.pinv) * B by simp [P₁, P₂, Matrix.mul_assoc],
      mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero hCB, Matrix.mul_zero, Matrix.zero_mul]
  have hP₁_sq : P₁ * P₁ = P₁ := by
    rw [show P₁ * P₁ = B.pinv * (B * B.pinv * B) by simp [P₁, Matrix.mul_assoc], mul_pinv_mul_self]
  have hP₂_sq : P₂ * P₂ = P₂ := by
    rw [show P₂ * P₂ = C.pinv * (C * C.pinv * C) by simp [P₂, Matrix.mul_assoc], mul_pinv_mul_self]
  have hsup : LinearMap.range (P₁ + P₂).mulVecLin =
      LinearMap.range P₁.mulVecLin ⊔ LinearMap.range P₂.mulVecLin := by
    refine le_antisymm (by rintro _ ⟨x, rfl⟩; rw [mulVecLin_apply, add_mulVec]
                           exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)
      (sup_le (by rintro _ ⟨x, rfl⟩; exact ⟨P₁ *ᵥ x, by simp [mulVec_mulVec, hP₁_sq, hP₂₁]⟩)
              (by rintro _ ⟨x, rfl⟩; exact ⟨P₂ *ᵥ x, by simp [mulVec_mulVec, hP₁₂, hP₂_sq]⟩))
  have hinf : LinearMap.range P₁.mulVecLin ⊓ LinearMap.range P₂.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; rw [Submodule.mem_bot]
    rw [mulVecLin_apply] at hu hv
    calc y = P₁ *ᵥ u := hu.symm
      _ = P₁ *ᵥ (P₁ *ᵥ u) := by rw [mulVec_mulVec, hP₁_sq]
      _ = P₁ *ᵥ (P₂ *ᵥ v) := by rw [hu, ← hv]
      _ = 0 := by rw [mulVec_mulVec, hP₁₂, zero_mulVec]
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range P₁.mulVecLin) (LinearMap.range P₂.mulVecLin)
  rw [← hsup, hinf, finrank_bot, add_zero] at hfin
  rw [← (isMoorePenroseInverse_pinv (fromRows B C)).isInnerInverse.rank_mul_right,
    pinv_mul_fromRows_of_mul_conjTranspose_eq_zero hBC]
  change (P₁ + P₂).rank = B.rank + C.rank
  rw [← Matrix.finrank_range_mulVecLin, hfin, Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin]
  exact congrArg₂ (· + ·) (isMoorePenroseInverse_pinv B).isInnerInverse.rank_mul_right
    (isMoorePenroseInverse_pinv C).isInnerInverse.rank_mul_right

end RowOrthogonalPinv

/-! ### Block Elimination and QR-Like Subspace Preconditioning -/

section BlockElimination

variable {R p q n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]

/-- Left multiplication by an invertible matrix leaves `A.pinv * A` invariant. -/
theorem pinv_mul_of_isUnit_left {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m R} (hU : IsUnit U) (A : Matrix m n R) :
    (U * A).pinv * (U * A) = A.pinv * A := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hprod : A.pinv * U⁻¹ * (U * A) = A.pinv * A := by
    rw [show A.pinv * U⁻¹ * (U * A) = A.pinv * (U⁻¹ * U) * A by simp [Matrix.mul_assoc],
      nonsing_inv_mul U hdet, Matrix.mul_one]
  have hmin : IsMinNormInverse (U * A) (A.pinv * U⁻¹) := ⟨by
    rw [show (U * A) * (A.pinv * U⁻¹) * (U * A) = U * (A * A.pinv) * (U⁻¹ * U) * A by
      simp [Matrix.mul_assoc], nonsing_inv_mul U hdet, Matrix.mul_one, Matrix.mul_assoc,
      mul_pinv_mul_self], hprod.symm ▸ isHermitian_pinv_mul A⟩
  exact ((isMinNormInverse_pinv (U * A)).mul_eq hmin).trans hprod

/-- Left inverse relation for the block elimination unitriangular matrix. -/
theorem fromBlocks_neg_mul_fromBlocks_eq_one [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (B : Matrix p n R) (C : Matrix q n R) :
    fromBlocks (1 : Matrix p p R) 0 (-(C * B.pinv)) (1 : Matrix q q R) *
        fromBlocks (1 : Matrix p p R) 0 (C * B.pinv) (1 : Matrix q q R) = 1 := by
  rw [fromBlocks_multiply]; simp [← fromBlocks_one]

/-- Right inverse relation for the block elimination unitriangular matrix. -/
theorem fromBlocks_mul_fromBlocks_neg_eq_one [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (B : Matrix p n R) (C : Matrix q n R) :
    fromBlocks (1 : Matrix p p R) 0 (C * B.pinv) (1 : Matrix q q R) *
        fromBlocks (1 : Matrix p p R) 0 (-(C * B.pinv)) (1 : Matrix q q R) = 1 := by
  rw [fromBlocks_multiply]; simp [← fromBlocks_one]

variable [Fintype p] [DecidableEq n]

/-- **Block elimination factorization**: left multiplication by `fromBlocks 1 0 (C * B.pinv) 1`
recovers `fromRows B C` from `fromRows B (C * B.nullSpaceProj)`. -/
theorem fromBlocks_mul_fromRows_nullSpaceProj [Fintype q] [DecidableEq p] [DecidableEq q]
    (B : Matrix p n R) (C : Matrix q n R) :
    fromBlocks (1 : Matrix p p R) 0 (C * B.pinv) (1 : Matrix q q R) *
        fromRows B (C * B.nullSpaceProj) = fromRows B C := by
  rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.one_mul,
    Matrix.mul_assoc C B.pinv B, ← Matrix.mul_add, pinv_mul_add_nullSpaceProj, Matrix.mul_one]

/-- Inverse block elimination identity:
`fromBlocks 1 0 (-(C * B.pinv)) 1 * fromRows B C = fromRows B (C * B.nullSpaceProj)`. -/
theorem fromBlocks_neg_mul_fromRows [Fintype q] [DecidableEq p] [DecidableEq q]
    (B : Matrix p n R) (C : Matrix q n R) :
    fromBlocks (1 : Matrix p p R) 0 (-(C * B.pinv)) (1 : Matrix q q R) * fromRows B C =
      fromRows B (C * B.nullSpaceProj) := by
  rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.one_mul,
    Matrix.neg_mul, neg_add_eq_sub, sub_mul_pinv_mul_eq_mul_nullSpaceProj]

/-- Unconditional row orthogonality after null-space projection:
`B * (C * B.nullSpaceProj)ᴴ = 0`. -/
@[grind =] theorem mul_conjTranspose_mul_nullSpaceProj (B : Matrix p n R)
    (C : Matrix q n R) : B * (C * B.nullSpaceProj)ᴴ = 0 := by
  rw [conjTranspose_mul, conjTranspose_nullSpaceProj, ← Matrix.mul_assoc,
    mul_nullSpaceProj_eq_zero, Matrix.zero_mul]

/-- Closed-form Moore–Penrose pseudoinverse of `fromRows B (C * B.nullSpaceProj)`. -/
theorem pinv_fromRows_nullSpaceProj [Fintype q] (B : Matrix p n R) (C : Matrix q n R) :
    (fromRows B (C * B.nullSpaceProj)).pinv = fromCols B.pinv (C * B.nullSpaceProj).pinv :=
  pinv_fromRows_of_mul_conjTranspose_eq_zero (mul_conjTranspose_mul_nullSpaceProj B C)

/-- **Unconditional solution-set equivalence**: `fromRows B C *ᵥ x = Sum.elim d₁ d₂` holds if and
only if `B *ᵥ x = d₁` and `(C * B.nullSpaceProj) *ᵥ x = d₂ - (C * B.pinv) *ᵥ d₁`. -/
theorem fromRows_mulVec_eq_iff (B : Matrix p n R) (C : Matrix q n R)
    (d₁ : p → R) (d₂ : q → R) (x : n → R) :
    fromRows B C *ᵥ x = Sum.elim d₁ d₂ ↔
      B *ᵥ x = d₁ ∧ (C * B.nullSpaceProj) *ᵥ x = d₂ - (C * B.pinv) *ᵥ d₁ := by
  have hrow : fromRows B C *ᵥ x = Sum.elim d₁ d₂ ↔ B *ᵥ x = d₁ ∧ C *ᵥ x = d₂ := by
    rw [fromRows_mulVec]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
    · ext i; simpa using congrFun h (Sum.inl i)
    · ext j; simpa using congrFun h (Sum.inr j)
  rw [hrow, ← sub_mul_pinv_mul_eq_mul_nullSpaceProj, sub_mulVec, ← mulVec_mulVec]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by rw [h₁, h₂]⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩⟩
  rw [h₁] at h₂; exact sub_left_inj.mp h₂

/-- **Unconditional row-space projector additivity**:
`(fromRows B C).pinv * fromRows B C =
  B.pinv * B + (C * B.nullSpaceProj).pinv * (C * B.nullSpaceProj)`. -/
theorem pinv_mul_fromRows_eq_add_nullSpaceProj [Fintype q] (B : Matrix p n R) (C : Matrix q n R) :
    (fromRows B C).pinv * fromRows B C =
      B.pinv * B + (C * B.nullSpaceProj).pinv * (C * B.nullSpaceProj) := by
  classical
  let U := fromBlocks (1 : Matrix p p R) 0 (C * B.pinv) (1 : Matrix q q R)
  let V := fromBlocks (1 : Matrix p p R) 0 (-(C * B.pinv)) (1 : Matrix q q R)
  have hU : IsUnit U :=
    ⟨⟨U, V, fromBlocks_mul_fromBlocks_neg_eq_one B C, fromBlocks_neg_mul_fromBlocks_eq_one B C⟩,
      rfl⟩
  rw [← fromBlocks_mul_fromRows_nullSpaceProj B C, pinv_mul_of_isUnit_left hU,
    pinv_mul_fromRows_of_mul_conjTranspose_eq_zero (mul_conjTranspose_mul_nullSpaceProj B C)]

/-- **Unconditional rank additivity**: `(fromRows B C).rank = B.rank + (C * B.nullSpaceProj).rank`.
-/
theorem rank_fromRows_eq_add_nullSpaceProj [Finite q] (B : Matrix p n R) (C : Matrix q n R) :
    (fromRows B C).rank = B.rank + (C * B.nullSpaceProj).rank := by
  have := Fintype.ofFinite q
  rw [← (isMoorePenroseInverse_pinv (fromRows B C)).isInnerInverse.rank_mul_right,
    pinv_mul_fromRows_eq_add_nullSpaceProj,
    ← pinv_mul_fromRows_of_mul_conjTranspose_eq_zero (mul_conjTranspose_mul_nullSpaceProj B C),
    (isMoorePenroseInverse_pinv (fromRows B (C * B.nullSpaceProj))).isInnerInverse.rank_mul_right,
    rank_fromRows_of_mul_conjTranspose_eq_zero (mul_conjTranspose_mul_nullSpaceProj B C)]

/-- Rank of the null-space projected block:
`(C * B.nullSpaceProj).rank = (fromRows B C).rank - B.rank`. -/
theorem rank_mul_nullSpaceProj [Finite q] (B : Matrix p n R) (C : Matrix q n R) :
    (C * B.nullSpaceProj).rank = (fromRows B C).rank - B.rank := by
  have h := rank_fromRows_eq_add_nullSpaceProj B C; omega

/-- **Consistent minimum-norm solution decomposition**: whenever
`fromRows B C *ᵥ x = Sum.elim d₁ d₂` is consistent, its minimum-norm solution splits as
`B.pinv *ᵥ d₁ + (C * B.nullSpaceProj).pinv *ᵥ (d₂ - (C * B.pinv) *ᵥ d₁)`. -/
theorem pinv_mulVec_fromRows_of_consistent [Fintype q] {B : Matrix p n R} {C : Matrix q n R}
    {d₁ : p → R} {d₂ : q → R} (hcons : ∃ x : n → R, fromRows B C *ᵥ x = Sum.elim d₁ d₂) :
    (fromRows B C).pinv *ᵥ Sum.elim d₁ d₂ =
      B.pinv *ᵥ d₁ + (C * B.nullSpaceProj).pinv *ᵥ (d₂ - (C * B.pinv) *ᵥ d₁) := by
  obtain ⟨x, hx⟩ := hcons
  obtain ⟨hx₁, hx₂⟩ := (fromRows_mulVec_eq_iff B C d₁ d₂ x).mp hx
  rw [← hx, mulVec_mulVec, pinv_mul_fromRows_eq_add_nullSpaceProj, add_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, hx₁, hx₂]

end BlockElimination

/-! ### Singular-Value Interlacing and Conditioning Improvement -/

section SingularValueInterlacing

variable {𝕜 p q n : Type*} [RCLike 𝕜] [Fintype p] [Fintype q] [Fintype n]

private lemma inner_fromRows_toEuclideanLin_self [DecidableEq n] (B : Matrix p n 𝕜)
    (C : Matrix q n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ⟪(fromRows B C).toEuclideanLin x, (fromRows B C).toEuclideanLin x⟫_𝕜 =
      ⟪B.toEuclideanLin x, B.toEuclideanLin x⟫_𝕜 +
        ⟪C.toEuclideanLin x, C.toEuclideanLin x⟫_𝕜 := by
  simp only [PiLp.inner_apply, toLpLin_apply, fromRows_mulVec, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

variable [DecidableEq n]

/-- **Singular-value interlacing for subspace preconditioning**: for any `B : Matrix p n 𝕜`,
`C : Matrix q n 𝕜`, and `i : ℕ`,
`σ_{i + rank(B)}(fromRows B C) ≤ σ_i(C * B.nullSpaceProj) ≤ σ_i(fromRows B C)`. -/
theorem singularValues_mul_nullSpaceProj_interlaces (B : Matrix p n 𝕜) (C : Matrix q n 𝕜)
    (i : ℕ) :
    (fromRows B C).toEuclideanLin.singularValues (i + B.rank) ≤
        (C * B.nullSpaceProj).toEuclideanLin.singularValues i ∧
      (C * B.nullSpaceProj).toEuclideanLin.singularValues i ≤
        (fromRows B C).toEuclideanLin.singularValues i := by
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 n) := LinearMap.ker B.toEuclideanLin
  let ι : K →ₗᵢ[𝕜] EuclideanSpace 𝕜 n := K.subtypeₗᵢ
  let A_map : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 (p ⊕ q) := (fromRows B C).toEuclideanLin
  let S_map : K →ₗ[𝕜] EuclideanSpace 𝕜 q := C.toEuclideanLin ∘ₗ ι.toLinearMap
  have hSV_eq : (C * B.nullSpaceProj).toEuclideanLin.singularValues = S_map.singularValues := by
    have hcomp : (C * B.nullSpaceProj).toEuclideanLin =
        ((C.toEuclideanLin.toContinuousLinearMap ∘L K.subtypeL.range.starProjection :
          EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 q) :
          EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 q) := by
      have hrange : K.subtypeL.range = K := Submodule.range_subtype K
      refine LinearMap.ext fun x ↦ ?_
      have hpx : K.subtypeL.range.starProjection x = K.starProjection x := by simp only [hrange]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', hpx]
      exact congrArg (C.toEuclideanLin ·)
        (congrFun (congrArg DFunLike.coe (toEuclideanLin_nullSpaceProj_eq_starProjection_ker B)) x)
    rw [hcomp, ContinuousLinearMap.singularValues_comp_starProjection_range
      (X := K.subtypeL) K.subtypeₗᵢ.isometry C.toEuclideanLin.toContinuousLinearMap]; rfl
  rw [hSV_eq]
  have hdim_sum : B.rank + Module.finrank 𝕜 K = Fintype.card n := by
    have hfn := B.toEuclideanLin.finrank_range_add_finrank_ker
    rwa [← B.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at hfn
  have hE : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hMN : Module.finrank 𝕜 K ≤ Fintype.card n := by omega
  rcases lt_or_ge i (Module.finrank 𝕜 K) with hi | hi
  · let T := LinearMap.adjoint A_map ∘ₗ A_map
    let S := LinearMap.adjoint S_map ∘ₗ S_map
    have hST : ∀ x : K, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜 := fun x ↦ by
      have hBx : B.toEuclideanLin (ι x) = 0 := LinearMap.mem_ker.mp x.property
      simp only [S, T, LinearMap.comp_apply, LinearMap.adjoint_inner_left, S_map, A_map,
        inner_fromRows_toEuclideanLin_self, hBx, inner_zero_left, zero_add]; rfl
    have hTA := A_map.isSymmetric_adjoint_comp_self
    have hTS := S_map.isSymmetric_adjoint_comp_self
    have hlow := hTA.eigenvalues_le_eigenvalues_of_isometry' hTS hE rfl ι hST hMN ⟨i, hi⟩
    have hup := hTA.eigenvalues_le_eigenvalues_of_isometry hTS hE rfl ι hST hMN ⟨i, hi⟩
    have hidx : (Fin.cast (Nat.add_sub_of_le hMN)
        ((⟨i, hi⟩ : Fin (Module.finrank 𝕜 K)).addNat (Fintype.card n - Module.finrank 𝕜 K)) :
        Fin (Fintype.card n)) = ⟨i + B.rank, by omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_addNat]; omega
    rw [hidx, ← A_map.sq_singularValues_of_lt hE (by omega : i + B.rank < Fintype.card n),
      ← S_map.sq_singularValues_of_lt rfl hi] at hlow
    rw [show Fin.castLE hMN ⟨i, hi⟩ = ⟨i, lt_of_lt_of_le hi hMN⟩ from rfl,
      ← S_map.sq_singularValues_of_lt rfl hi,
      ← A_map.sq_singularValues_of_lt hE (lt_of_lt_of_le hi hMN)] at hup
    exact ⟨(sq_le_sq₀ (A_map.singularValues_nonneg _) (S_map.singularValues_nonneg _)).mp hlow,
      (sq_le_sq₀ (S_map.singularValues_nonneg _) (A_map.singularValues_nonneg _)).mp hup⟩
  · rw [A_map.singularValues_of_finrank_le (by rw [hE]; omega),
      S_map.singularValues_of_finrank_le hi]
    exact ⟨le_rfl, A_map.singularValues_nonneg i⟩

/-- Subspace preconditioning does not decrease `minPosSingularValue` when
`C * B.nullSpaceProj ≠ 0`. -/
theorem minPosSingularValue_fromRows_le_mul_nullSpaceProj (B : Matrix p n 𝕜) (C : Matrix q n 𝕜)
    (hCP : C * B.nullSpaceProj ≠ 0) :
    (fromRows B C).minPosSingularValue ≤ (C * B.nullSpaceProj).minPosSingularValue := by
  have hrCP : 0 < (C * B.nullSpaceProj).rank :=
    Nat.pos_iff_ne_zero.mpr (mt Matrix.rank_eq_zero_iff.mp hCP)
  have hrA := rank_fromRows_eq_add_nullSpaceProj B C
  rw [minPosSingularValue_def, minPosSingularValue_def,
    show (fromRows B C).rank - 1 = (C * B.nullSpaceProj).rank - 1 + B.rank by omega]
  exact (singularValues_mul_nullSpaceProj_interlaces B C ((C * B.nullSpaceProj).rank - 1)).1

open scoped Matrix.Norms.L2Operator in
/-- Subspace preconditioning does not increase the spectral operator norm:
`‖C * B.nullSpaceProj‖ ≤ ‖fromRows B C‖`. -/
theorem l2_opNorm_mul_nullSpaceProj_le (B : Matrix p n 𝕜) (C : Matrix q n 𝕜) :
    ‖C * B.nullSpaceProj‖ ≤ ‖fromRows B C‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  exact (singularValues_mul_nullSpaceProj_interlaces B C 0).2

open scoped Matrix.Norms.L2Operator in
/-- **Spectral condition-number improvement**: whenever `C * B.nullSpaceProj ≠ 0`,
`‖C * B.nullSpaceProj‖ / (C * B.nullSpaceProj).minPosSingularValue ≤
  ‖fromRows B C‖ / (fromRows B C).minPosSingularValue`. -/
theorem l2_opNorm_div_minPosSingularValue_mul_nullSpaceProj_le (B : Matrix p n 𝕜)
    (C : Matrix q n 𝕜) (hCP : C * B.nullSpaceProj ≠ 0) :
    ‖C * B.nullSpaceProj‖ / (C * B.nullSpaceProj).minPosSingularValue ≤
      ‖fromRows B C‖ / (fromRows B C).minPosSingularValue := by
  have hrCP : 0 < (C * B.nullSpaceProj).rank :=
    Nat.pos_iff_ne_zero.mpr (mt Matrix.rank_eq_zero_iff.mp hCP)
  have hA_ne : fromRows B C ≠ 0 :=
    mt Matrix.rank_eq_zero_iff.mpr (by rw [rank_fromRows_eq_add_nullSpaceProj]; omega)
  exact div_le_div₀ (norm_nonneg _) (l2_opNorm_mul_nullSpaceProj_le B C)
    (minPosSingularValue_pos_iff.mpr hA_ne)
    (minPosSingularValue_fromRows_le_mul_nullSpaceProj B C hCP)

end SingularValueInterlacing

/-! ### Frobenius Norm Identities and Eckart–Young Residual Lower Bounds -/

section FrobeniusNullSpace

open scoped Matrix.Norms.Frobenius

variable {𝕜 m p q n : Type*} [RCLike 𝕜] [Fintype m] [Fintype p] [Fintype q] [Fintype n]
  [DecidableEq n]

/-- **Pythagorean Frobenius splitting**:
`‖A‖ ^ 2 = ‖A * B.pinv * B‖ ^ 2 + ‖A * B.nullSpaceProj‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_add_nullSpaceProj (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) :
    ‖A‖ ^ 2 = ‖A * B.pinv * B‖ ^ 2 + ‖A * B.nullSpaceProj‖ ^ 2 := by
  have hsplit : A = A * B.pinv * B + A * B.nullSpaceProj := by
    rw [Matrix.mul_assoc A B.pinv B, ← Matrix.mul_add, pinv_mul_add_nullSpaceProj, Matrix.mul_one]
  have horth : ⟪A * B.pinv * B, A * B.nullSpaceProj⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_assoc A B.pinv B,
      conjTranspose_mul, (isHermitian_pinv_mul B).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (B.pinv * B) Aᴴ,
      trace_mul_cycle (B.pinv * B) Aᴴ (A * B.nullSpaceProj), Matrix.mul_assoc A,
      nullSpaceProj_mul_pinv_mul, Matrix.mul_zero, Matrix.zero_mul, trace_zero]
  conv_lhs => rw [hsplit]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]

/-- Null-space projection does not increase the Frobenius norm: `‖A * B.nullSpaceProj‖ ≤ ‖A‖`. -/
theorem frobenius_norm_mul_nullSpaceProj_le (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) :
    ‖A * B.nullSpaceProj‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_add_nullSpaceProj A B]; exact le_add_of_nonneg_left (sq_nonneg _)

/-- Because `B * B.nullSpaceProj = 0`, the squared Frobenius norm of
`fromRows B C * B.nullSpaceProj` equals `‖C * B.nullSpaceProj‖ ^ 2`. -/
theorem frobenius_norm_fromRows_mul_nullSpaceProj_sq (B : Matrix p n 𝕜) (C : Matrix q n 𝕜) :
    ‖fromRows B C * B.nullSpaceProj‖ ^ 2 = ‖C * B.nullSpaceProj‖ ^ 2 := by
  have hmul : fromRows B C * B.nullSpaceProj = fromRows 0 (C * B.nullSpaceProj) := by
    rw [fromRows_mul, mul_nullSpaceProj_eq_zero]
  rw [hmul, frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Fintype.sum_sum_type]

/-- Subspace preconditioning does not increase the Frobenius norm:
`‖C * B.nullSpaceProj‖ ≤ ‖fromRows B C‖`. -/
theorem frobenius_norm_mul_nullSpaceProj_le_fromRows (B : Matrix p n 𝕜) (C : Matrix q n 𝕜) :
    ‖C * B.nullSpaceProj‖ ≤ ‖fromRows B C‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobenius_norm_fromRows_mul_nullSpaceProj_sq B C]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_nullSpaceProj_le (fromRows B C) B) 2

/-- **Frobenius (Demmel) condition-number improvement**: whenever `C * B.nullSpaceProj ≠ 0`,
`‖C * B.nullSpaceProj‖ / (C * B.nullSpaceProj).minPosSingularValue ≤
  ‖fromRows B C‖ / (fromRows B C).minPosSingularValue`. -/
theorem frobenius_norm_div_minPosSingularValue_mul_nullSpaceProj_le (B : Matrix p n 𝕜)
    (C : Matrix q n 𝕜) (hCP : C * B.nullSpaceProj ≠ 0) :
    ‖C * B.nullSpaceProj‖ / (C * B.nullSpaceProj).minPosSingularValue ≤
      ‖fromRows B C‖ / (fromRows B C).minPosSingularValue := by
  have hrCP : 0 < (C * B.nullSpaceProj).rank :=
    Nat.pos_iff_ne_zero.mpr (mt Matrix.rank_eq_zero_iff.mp hCP)
  have hA_ne : fromRows B C ≠ 0 :=
    mt Matrix.rank_eq_zero_iff.mpr (by rw [rank_fromRows_eq_add_nullSpaceProj]; omega)
  exact div_le_div₀ (norm_nonneg _) (frobenius_norm_mul_nullSpaceProj_le_fromRows B C)
    (minPosSingularValue_pos_iff.mpr hA_ne)
    (minPosSingularValue_fromRows_le_mul_nullSpaceProj B C hCP)

/-- **Eckart–Young comparison for null-space residuals**: if `B.rank ≤ k`, then
`‖A - A.truncatedSVD k‖ ^ 2 ≤ ‖A * B.nullSpaceProj‖ ^ 2`. -/
theorem frobenius_norm_sub_truncatedSVD_sq_le_mul_nullSpaceProj (A : Matrix m n 𝕜)
    {B : Matrix p n 𝕜} {k : ℕ} (hB : B.rank ≤ k) :
    ‖A - A.truncatedSVD k‖ ^ 2 ≤ ‖A * B.nullSpaceProj‖ ^ 2 := by
  rw [frobenius_norm_sub_truncatedSVD_sq, ← sub_mul_pinv_mul_eq_mul_nullSpaceProj]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A
    ((rank_mul_le_right (A * B.pinv) B).trans hB)

/-- **Singular-value tail lower bound for null-space residuals**: if `B.rank ≤ k`, then
`∑ i ∈ Finset.Ico k (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ 2 ≤
  ‖A * B.nullSpaceProj‖ ^ 2`. -/
theorem sum_Ico_sq_singularValues_le_frobenius_norm_mul_nullSpaceProj_sq (A : Matrix m n 𝕜)
    {B : Matrix p n 𝕜} {k : ℕ} (hB : B.rank ≤ k) :
    ∑ i ∈ Finset.Ico k (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ 2 ≤
      ‖A * B.nullSpaceProj‖ ^ 2 := by
  have htail :
      ∑ i ∈ Finset.Ico k (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ 2 =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
          (A.toEuclideanLin.singularValues j) ^ 2 := by
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ (j : ℕ)) ?_ (fun _ _ _ _ _ _ h ↦ Fin.ext h)
      ?_ (fun _ _ _ ↦ rfl)
    · intro j hj _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr ⟨hj, lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)⟩
    · intro i hi hne
      obtain ⟨hki, hin⟩ := Finset.mem_Ico.mp hi
      have him : i < Fintype.card m := by
        by_contra hge; push Not at hge
        have h0 : A.toEuclideanLin.singularValues i = 0 :=
          A.toEuclideanLin.singularValues_of_finrank_le_right
            (by rw [finrank_euclideanSpace]; exact hge)
        exact hne (by rw [h0, zero_pow two_ne_zero])
      exact ⟨⟨i, lt_min hin him⟩, by simp [hki], hne, rfl⟩
  rw [htail, ← frobenius_norm_sub_truncatedSVD_sq A k]
  exact frobenius_norm_sub_truncatedSVD_sq_le_mul_nullSpaceProj A hB

end FrobeniusNullSpace

/-! ### Rank-1 Row-Orthogonal Elimination (CPQR Step) -/

section RowOrthStep

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- One step of rank-1 row-orthogonal elimination (CPQR / Cholesky-QR update): subtracts from each
row of `R : Matrix m n 𝕜` its orthogonal projection onto `u : EuclideanSpace 𝕜 n` (leaving `R`
unchanged when `u = 0`). -/
noncomputable def rowOrthStep (R : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ R i j - (⟪u, WithLp.toLp 2 (R i)⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) * u j

/-- Definitional formula for `Matrix.rowOrthStep`. -/
theorem rowOrthStep_def (R : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    R.rowOrthStep u = Matrix.of fun i j ↦
      R i j - (⟪u, WithLp.toLp 2 (R i)⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) * u j := rfl

@[simp, grind =] theorem rowOrthStep_apply (R : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n)
    (i : m) (j : n) :
    R.rowOrthStep u i j =
      R i j - (⟪u, WithLp.toLp 2 (R i)⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) * u j := rfl

@[simp, grind =] theorem rowOrthStep_zero_left (u : EuclideanSpace 𝕜 n) :
    (0 : Matrix m n 𝕜).rowOrthStep u = 0 := by
  ext i j; have h0 : WithLp.toLp 2 ((0 : Matrix m n 𝕜) i) = 0 := rfl; simp [rowOrthStep_apply, h0]

@[simp, grind =] theorem rowOrthStep_zero_right (R : Matrix m n 𝕜) : R.rowOrthStep 0 = R := by
  ext i j; simp [rowOrthStep_apply]

/-- Matrix representation: `R.rowOrthStep u` equals right multiplication by the null-space
projector of the `1 × n` row matrix `u`. -/
theorem rowOrthStep_eq_mul_nullSpaceProj [DecidableEq n] (R : Matrix m n 𝕜)
    (u : EuclideanSpace 𝕜 n) :
    R.rowOrthStep u = R * (Matrix.of fun (_ : Unit) (j : n) ↦ u j).nullSpaceProj := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [rowOrthStep_zero_right,
      show (Matrix.of fun (_ : Unit) (j : n) ↦ (0 : EuclideanSpace 𝕜 n) j) = 0 by ext i j; simp,
      nullSpaceProj_zero, Matrix.mul_one]
  · set U : Matrix Unit n 𝕜 := Matrix.of fun _ j ↦ u j
    have hu2 : ((‖u‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (pow_pos (norm_pos_iff.mpr hu) 2).ne'
    have hUU : U * Uᴴ = Matrix.of fun _ _ ↦ ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
      ext _ _; simp only [U, Matrix.mul_apply, of_apply, conjTranspose_apply, RCLike.star_def]
      rw [show ((‖u‖ ^ 2 : ℝ) : 𝕜) = ⟪u, u⟫_𝕜 by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow], PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply', mul_comm]
    have hUpinv : U.pinv = (((‖u‖ ^ 2 : ℝ) : 𝕜)⁻¹) • Uᴴ := by
      have hUG : U * ((((‖u‖ ^ 2 : ℝ) : 𝕜)⁻¹) • Uᴴ) = 1 := by
        rw [Matrix.mul_smul, hUU]; ext a b; cases a; cases b
        exact inv_mul_cancel₀ hu2
      refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [hUG, Matrix.one_mul],
        by rw [Matrix.mul_assoc, hUG, Matrix.mul_one], by rw [hUG]; exact isHermitian_one, ?_⟩
      rw [Matrix.smul_mul, IsHermitian, conjTranspose_smul,
        show star (((‖u‖ ^ 2 : ℝ) : 𝕜)⁻¹) = (((‖u‖ ^ 2 : ℝ) : 𝕜)⁻¹) by simp,
        conjTranspose_mul, conjTranspose_conjTranspose]
    ext i j
    rw [rowOrthStep_apply, nullSpaceProj_def, Matrix.mul_sub, Matrix.mul_one, hUpinv,
      Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc R Uᴴ U, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply,
      show ∑ k : n, R i k * Uᴴ k () = ⟪u, WithLp.toLp 2 (R i)⟫_𝕜 by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [U, RCLike.star_def]]
    simp only [U, of_apply, div_eq_inv_mul]; ring

/-- Eliminating against a pivot row `R i₀` annihilates row `i₀`. -/
theorem rowOrthStep_pivot_row (R : Matrix m n 𝕜) (i₀ : m) :
    (R.rowOrthStep (WithLp.toLp 2 (R i₀))) i₀ = 0 := by
  ext j; set u : EuclideanSpace 𝕜 n := WithLp.toLp 2 (R i₀)
  rcases eq_or_ne u 0 with hu0 | hu
  · have hRi : R i₀ j = 0 := by simpa [u] using congrArg (fun v : EuclideanSpace 𝕜 n ↦ v j) hu0
    simp [rowOrthStep_apply, hu0, hRi]
  · have hu2 : ((‖u‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (pow_pos (norm_pos_iff.mpr hu) 2).ne'
    have hinner : ⟪u, WithLp.toLp 2 (R i₀)⟫_𝕜 = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
      change ⟪u, u⟫_𝕜 = ((‖u‖ ^ 2 : ℝ) : 𝕜); rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    simp only [rowOrthStep_apply, Pi.zero_apply]
    rw [hinner, div_self hu2, one_mul, sub_self]

/-- Every row of `R.rowOrthStep u` is Euclidean-orthogonal to `u`. -/
theorem inner_rowOrthStep_row (R : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) (i : m) :
    ⟪u, WithLp.toLp 2 ((R.rowOrthStep u) i)⟫_𝕜 = 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hu2 : ((‖u‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (pow_pos (norm_pos_iff.mpr hu) 2).ne'
    rw [show WithLp.toLp 2 ((R.rowOrthStep u) i) =
      WithLp.toLp 2 (R i) - (⟪u, WithLp.toLp 2 (R i)⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) • u by
        ext j; simp [rowOrthStep_apply],
      inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      div_mul_cancel₀ _ hu2, sub_self]

open scoped Matrix.Norms.Frobenius
variable [Fintype m]

private lemma frobenius_norm_sq_eq_sum_row_norm_sq (M : Matrix m n 𝕜) :
    ‖M‖ ^ 2 = ∑ i : m, ‖WithLp.toLp 2 (M i)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]; simp

/-- **Exact Frobenius energy drop for a rank-1 row-orthogonal elimination step**:
`‖R.rowOrthStep u‖ ^ 2 = ‖R‖ ^ 2 - ∑ i, ‖⟪u, WithLp.toLp 2 (R i)⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2`. -/
theorem frobenius_norm_sq_rowOrthStep (R : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖R.rowOrthStep u‖ ^ 2 =
      ‖R‖ ^ 2 - ∑ i : m, ‖⟪u, WithLp.toLp 2 (R i)⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hu2_pos : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
    rw [frobenius_norm_sq_eq_sum_row_norm_sq, frobenius_norm_sq_eq_sum_row_norm_sq,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set r : EuclideanSpace 𝕜 n := WithLp.toLp 2 (R i)
    set r' : EuclideanSpace 𝕜 n := WithLp.toLp 2 ((R.rowOrthStep u) i)
    set c : 𝕜 := ⟪u, r⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)
    have horth : ⟪r', c • u⟫_𝕜 = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, inner_rowOrthStep_row, map_zero, mul_zero]
    have hpyth : ‖r‖ ^ 2 = ‖r'‖ ^ 2 + ‖c • u‖ ^ 2 := by
      rw [show r = r' + c • u by ext j; simp [r, r', c, rowOrthStep_apply], sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]
    have hcu : ‖c • u‖ ^ 2 = ‖⟪u, r⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_div, RCLike.norm_ofReal, abs_of_pos hu2_pos, div_pow]
      field_simp [hu2_pos.ne']
    linarith

/-- Pivoting on row `i₀` decreases `‖R‖_F ^ 2` by at least `‖R i₀‖₂ ^ 2`. -/
theorem frobenius_norm_sq_rowOrthStep_pivot_le (R : Matrix m n 𝕜) (i₀ : m) :
    ‖R.rowOrthStep (WithLp.toLp 2 (R i₀))‖ ^ 2 ≤ ‖R‖ ^ 2 - ‖WithLp.toLp 2 (R i₀)‖ ^ 2 := by
  set u : EuclideanSpace 𝕜 n := WithLp.toLp 2 (R i₀)
  rw [frobenius_norm_sq_rowOrthStep]
  have hterm : ‖⟪u, u⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2 = ‖u‖ ^ 2 := by
    rcases eq_or_ne u 0 with hu0 | hu
    · simp [hu0]
    · have hu2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_pos hu2]
      field_simp [hu2.ne']
  have hsingle : ‖u‖ ^ 2 ≤ ∑ i : m, ‖⟪u, WithLp.toLp 2 (R i)⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2 :=
    hterm.symm.le.trans (Finset.single_le_sum
      (f := fun i : m ↦ ‖⟪u, WithLp.toLp 2 (R i)⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2)
      (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  linarith

/-- **Greedy maximum-norm row pivoting contraction**: if row `i₀` maximizes the Euclidean row norm
of `R` on a nonempty row index set `m`, then
`‖R.rowOrthStep (WithLp.toLp 2 (R i₀))‖ ^ 2 ≤ (1 - (Fintype.card m : ℝ)⁻¹) * ‖R‖ ^ 2`. -/
theorem frobenius_norm_sq_rowOrthStep_max_pivot_le [Nonempty m] (R : Matrix m n 𝕜) (i₀ : m)
    (hmax : ∀ i : m, ‖WithLp.toLp 2 (R i)‖ ≤ ‖WithLp.toLp 2 (R i₀)‖) :
    ‖R.rowOrthStep (WithLp.toLp 2 (R i₀))‖ ^ 2 ≤ (1 - (Fintype.card m : ℝ)⁻¹) * ‖R‖ ^ 2 := by
  have hsum_le : ‖R‖ ^ 2 ≤ (Fintype.card m : ℝ) * ‖WithLp.toLp 2 (R i₀)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_row_norm_sq]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2).trans
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hpivot : (Fintype.card m : ℝ)⁻¹ * ‖R‖ ^ 2 ≤ ‖WithLp.toLp 2 (R i₀)‖ ^ 2 :=
    (inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hsum_le
  linarith [frobenius_norm_sq_rowOrthStep_pivot_le R i₀]

end RowOrthStep

/-! ### Non-Vacuity and Strict-Improvement Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma sq_singularValues_of_gram_diagonal_fin_two {m : Type*} [Fintype m]
    (M : Matrix m (Fin 2) ℝ) (d : Fin 2 → ℝ)
    (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 2 → ℝ) (hμ : Antitone μ)
    (hgram : Mᴴ * M = Matrix.diagonal d)
    (heig : ∀ i : Fin 2, (Matrix.diagonal d).toEuclideanLin (e i) = (μ i : ℝ) • e i)
    (k : Fin 2) : M.toEuclideanLin.singularValues k ^ 2 = μ k := by
  classical
  have hcomp : LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin =
      (Matrix.diagonal d).toEuclideanLin := by
    rw [← hgram, ← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin, toLpLin_mul_same]
  exact M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ
    (fun i ↦ by rw [hcomp]; exact heig i) k

/-- Concrete `[Nontrivial]` `Fin 2` witness demonstrating nontrivial `Matrix.nullSpaceProj`
(`≠ 0`, `≠ 1`) and strict singular-value and spectral condition-number improvement for
`B = ![![2, 0]]`, `C = ![![0, 1]]`: `‖C * B.nullSpaceProj‖ = 1 < 2 = ‖fromRows B C‖` and
`κ₂(C * B.nullSpaceProj) = 1 < 2 = κ₂(fromRows B C)`. -/
theorem exists_subspacePrecond_strict_improvement_fin_two :
    ∃ (B C : Matrix (Fin 1) (Fin 2) ℝ),
      B.nullSpaceProj ≠ 0 ∧ B.nullSpaceProj ≠ 1 ∧ C * B.nullSpaceProj ≠ 0 ∧
      ‖C * B.nullSpaceProj‖ < ‖fromRows B C‖ ∧
      ‖C * B.nullSpaceProj‖ / (C * B.nullSpaceProj).minPosSingularValue <
        ‖fromRows B C‖ / (fromRows B C).minPosSingularValue := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 0]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := fromRows B C
  have hBpinv : B.pinv = Matrix.of ![![(1 : ℝ) / 2], ![0]] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j <;> simp [B, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
    · refine IsHermitian.ext fun i j ↦ ?_; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hP : B.nullSpaceProj = Matrix.of ![![(0 : ℝ), 0], ![0, 1]] := by
    rw [nullSpaceProj_def, hBpinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hCP : C * B.nullSpaceProj = C := by
    rw [hP]; ext i j; fin_cases i; fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_sq : ∀ k : Fin 2, A.toEuclideanLin.singularValues k ^ 2 = (![4, 1] : Fin 2 → ℝ) k :=
    sq_singularValues_of_gram_diagonal_fin_two A ![4, 1] (EuclideanSpace.basisFun (Fin 2) ℝ) ![4, 1]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, C, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num)
      (fun i ↦ by ext k; fin_cases i <;> fin_cases k <;>
        simp [EuclideanSpace.basisFun_apply, toLpLin_apply])
  have hC_sq : ∀ k : Fin 2, C.toEuclideanLin.singularValues k ^ 2 = (![1, 0] : Fin 2 → ℝ) k :=
    sq_singularValues_of_gram_diagonal_fin_two C ![0, 1]
      ((EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)) ![1, 0]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply])
      (fun i ↦ by ext k; fin_cases i <;> fin_cases k <;>
        simp [EuclideanSpace.basisFun_apply, toLpLin_apply])
  have hA0 : A.toEuclideanLin.singularValues 0 = 2 :=
    (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 0) (by norm_num)).mp
      ((hA_sq 0).trans (by norm_num))
  have hA1 : A.toEuclideanLin.singularValues 1 = 1 :=
    (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 1) (by norm_num)).mp
      ((hA_sq 1).trans (by norm_num))
  have hC0 : C.toEuclideanLin.singularValues 0 = 1 :=
    (sq_eq_sq₀ (C.toEuclideanLin.singularValues_nonneg 0) (by norm_num)).mp
      ((hC_sq 0).trans (by norm_num))
  have hArank : A.rank = 2 := by
    have hpos : 0 < A.toEuclideanLin.singularValues 1 := by rw [hA1]; norm_num
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin] at hpos
    have hle : A.rank ≤ 2 := by simpa using A.rank_le_card_width
    omega
  have hCrank : C.rank = 1 := by
    have hpos : 0 < C.toEuclideanLin.singularValues 0 := by rw [hC0]; norm_num
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← C.rank_eq_finrank_range_toEuclideanLin] at hpos
    have hle : C.rank ≤ 1 := by simpa using C.rank_le_card_height
    omega
  refine ⟨B, C,
    fun h ↦ by have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hP.symm.trans h)
               norm_num at this,
    fun h ↦ by have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hP.symm.trans h)
               norm_num at this,
    fun h ↦ by have := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1) (hCP.symm.trans h)
               norm_num [C] at this, ?_, ?_⟩
  · change ‖C * B.nullSpaceProj‖ < ‖A‖
    rw [hCP, l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero, hC0, hA0]; norm_num
  · change ‖C * B.nullSpaceProj‖ / (C * B.nullSpaceProj).minPosSingularValue <
      ‖A‖ / A.minPosSingularValue
    rw [hCP, l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
      minPosSingularValue_def, minPosSingularValue_def, hArank, hCrank, hA0, hA1, hC0]
    norm_num

end Witnesses

end Matrix
