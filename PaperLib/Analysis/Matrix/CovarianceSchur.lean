module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Covariance Pseudoinverses, Range Characterizations, and Albert's Schur Criterion

This module connects the spectral covariance pseudoinverse `Matrix.covariancePseudoInverse` of real
positive semidefinite matrices with the algebraic Moore–Penrose pseudoinverse `Matrix.pinv` over
star-ordered fields, and establishes reusable rank, range, linear-system, and generalized
Schur-complement characterizations under standard Lean axioms:

1. **Coincidence and full-rank identities**: `Matrix.covariancePseudoInverse_eq_pinv` identifies
   `C.covariancePseudoInverse = C.pinv` for every real positive semidefinite matrix `C`, yielding
   rank invariance and full-column/full-row-rank characterizations of `A.pinv * A = 1` and
   `A * A.pinv = 1`.
2. **Column-space inclusion via pseudoinverse projection**: `LinearMap.range B.mulVecLin ≤
   LinearMap.range A.mulVecLin ↔ A * A.pinv * B = B` over star-ordered fields, together with its
   `Matrix.toEuclideanLin` and real positive semidefinite `covariancePseudoInverse` forms.
3. **Albert's generalized Schur-complement criterion**: necessary and sufficient conditions for a
   partitioned symmetric real block matrix `Matrix.fromBlocks A B Bᴴ D` to be positive semidefinite
   in terms of either the `(2, 2)` or `(1, 1)` pivot block, Euclidean range inclusion, and positive
   semidefiniteness of the corresponding generalized Schur complement.
4. **Consistent matrix linear systems and sharpness witnesses**: solvability and affine kernel
   parametrization `X = A.pinv * B + (1 - A.pinv * A) * T`, together with concrete `2 × 2` real
   rank-deficient witnesses and range-condition sharpness counterexamples.

## Main declarations

- `Matrix.covariancePseudoInverse_eq_pinv`: `C.covariancePseudoInverse = C.pinv` for `C.PosSemidef`.
- `Matrix.pinv_mul_self_eq_one_iff_rank_eq`, `Matrix.mul_pinv_self_eq_one_iff_rank_eq`: full-rank
  characterizations of `A.pinv * A = 1` and `A * A.pinv = 1`, with real positive semidefinite
  specializations `Matrix.PosSemidef.covariancePseudoInverse_mul_self_eq_one_iff_rank_eq` and
  `Matrix.PosSemidef.mul_covariancePseudoInverse_self_eq_one_iff_rank_eq`.
- `Matrix.range_mulVecLin_le_iff_mul_pinv_eq`, `Matrix.range_toEuclideanLin_le_iff_mul_pinv_eq`,
  `Matrix.PosSemidef.range_toEuclideanLin_le_iff_mul_covariancePseudoInverse_eq`: operator-range
  inclusion characterizations via Moore–Penrose projection.
- `Matrix.PosSemidef.fromBlocks_iff_schur_complement₂₂`,
  `Matrix.PosSemidef.fromBlocks_iff_schur_complement₁₁`: Albert's generalized Schur-complement
  positive-semidefiniteness criteria.
- `Matrix.exists_mul_eq_iff_mul_pinv_eq`, `Matrix.mul_eq_iff_exists_pinv_add`,
  `Matrix.PosSemidef.exists_mul_eq_iff_mul_covariancePseudoInverse_eq`,
  `Matrix.PosSemidef.mul_eq_iff_exists_covariancePseudoInverse_add`: consistency and general
  affine solution parametrization of `A * X = B`.
- `Matrix.not_posSemidef_fromBlocks_one_zero_of_ne_zero`,
  `Matrix.exists_singular_covariance_schur_fin_two`,
  `Matrix.exists_fromBlocks_schur_posSemidef_not_posSemidef_fin_two`: non-vacuity and sharpness
  theorems on `2 × 2` real matrices.

## References

* Cassandra Bird, Daniel Williamson, Sabina Leonelli, *On the meaning of uncertainty for ethical
  AI: philosophy and practice*, arXiv:2309.05529 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Covariance pseudoinverse coincidence, rank, and range characterizations -/

section RankAndRange

/-- For a real positive-semidefinite matrix `C`, the spectral `C.covariancePseudoInverse`
coincides with the algebraic Moore–Penrose pseudoinverse `C.pinv`. -/
theorem covariancePseudoInverse_eq_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse = C.pinv :=
  eq_pinv_iff_isMoorePenroseInverse.mpr <| isMoorePenroseInverse_iff.mpr
    ⟨mul_covariancePseudoInverse_mul hC, covariancePseudoInverse_mul_self_mul C,
      isHermitian_mul_covariancePseudoInverse C, isHermitian_covariancePseudoInverse_mul C⟩

/-- For a real positive-semidefinite matrix `C`, `C.covariancePseudoInverse` has the same rank as
`C`. -/
theorem PosSemidef.rank_covariancePseudoInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse.rank = C.rank := by
  rw [covariancePseudoInverse_eq_pinv hC, rank_pinv]

/-- Over a star-ordered field, `A.pinv * A = 1` holds if and only if `A` has full column rank
`A.rank = Fintype.card n`. -/
theorem pinv_mul_self_eq_one_iff_rank_eq {R m n : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n R) :
    A.pinv * A = 1 ↔ A.rank = Fintype.card n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr := (isMoorePenroseInverse_pinv A).isInnerInverse.rank_mul_right
    rw [h, rank_one] at hr
    exact hr.symm
  · have hinj : Function.Injective A.mulVec := A.rank_eq_card_iff_mulVec_injective.mp h
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    apply hinj
    simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_mul_self, one_mulVec]

/-- Over a star-ordered field, `A * A.pinv = 1` holds if and only if `A` has full row rank
`A.rank = Fintype.card m`. -/
theorem mul_pinv_self_eq_one_iff_rank_eq {R m n : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n R) :
    A * A.pinv = 1 ↔ A.rank = Fintype.card m := by
  have hconj : A * A.pinv = 1 ↔ Aᴴ.pinv * Aᴴ = 1 := by
    rw [pinv_conjTranspose, ← conjTranspose_mul]
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    simpa only [conjTranspose_conjTranspose, conjTranspose_one] using congrArg conjTranspose h
  rw [hconj, pinv_mul_self_eq_one_iff_rank_eq, rank_conjTranspose]

/-- For a real positive-semidefinite matrix `C`, `C.covariancePseudoInverse * C = 1` holds if and
only if `C.rank = Fintype.card n`. -/
theorem PosSemidef.covariancePseudoInverse_mul_self_eq_one_iff_rank_eq
    {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse * C = 1 ↔ C.rank = Fintype.card n := by
  rw [covariancePseudoInverse_eq_pinv hC, pinv_mul_self_eq_one_iff_rank_eq]

/-- For a real positive-semidefinite matrix `C`, `C * C.covariancePseudoInverse = 1` holds if and
only if `C.rank = Fintype.card n`. -/
theorem PosSemidef.mul_covariancePseudoInverse_self_eq_one_iff_rank_eq
    {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    C * C.covariancePseudoInverse = 1 ↔ C.rank = Fintype.card n := by
  rw [covariancePseudoInverse_eq_pinv hC, mul_pinv_self_eq_one_iff_rank_eq]

/-- Over a star-ordered field, the column space of `B` is contained in the column space of `A`
if and only if `A * A.pinv * B = B`. -/
theorem range_mulVecLin_le_iff_mul_pinv_eq {R m n p : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n R) (B : Matrix m p R) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ A * A.pinv * B = B := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    change (A * A.pinv * B) *ᵥ x = B *ᵥ x
    have hy' : A *ᵥ y = B *ᵥ x := hy
    rw [← Matrix.mulVec_mulVec, ← hy', Matrix.mulVec_mulVec, mul_pinv_mul_self]
  · rw [← h]
    rintro _ ⟨x, rfl⟩
    exact ⟨(A.pinv * B) *ᵥ x, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩

/-- Range-inclusion characterization on `EuclideanSpace` via `Matrix.pinv`:
`LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ↔ A * A.pinv * B = B`. -/
theorem range_toEuclideanLin_le_iff_mul_pinv_eq {𝕜 m n p : Type*} [RCLike 𝕜]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ↔
      A * A.pinv * B = B := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    have hmul : (A * A.pinv * B).toEuclideanLin x =
        A.toEuclideanLin (A.pinv.toEuclideanLin (B.toEuclideanLin x)) := by
      simp only [toLpLin_mul_same, LinearMap.comp_apply]
    have hmulA : A.toEuclideanLin (A.pinv.toEuclideanLin (A.toEuclideanLin y)) =
        (A * A.pinv * A).toEuclideanLin y := by
      simp only [toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, ← hy, hmulA, mul_pinv_mul_self]
  · rw [← h]
    simp only [toLpLin_mul_same, LinearMap.comp_assoc]
    exact LinearMap.range_comp_le_range _ _

/-- Range-inclusion characterization via `Matrix.covariancePseudoInverse` for real
positive-semidefinite matrices:
`LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ↔
  A * A.covariancePseudoInverse * B = B`. -/
theorem PosSemidef.range_toEuclideanLin_le_iff_mul_covariancePseudoInverse_eq
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix n p ℝ) :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ↔
      A * A.covariancePseudoInverse * B = B := by
  rw [covariancePseudoInverse_eq_pinv hA, range_toEuclideanLin_le_iff_mul_pinv_eq]

end RankAndRange

/-! ### 2. Albert's generalized Schur-complement positive-semidefiniteness criteria -/

section AlbertSchur

private lemma posSemidef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosSemidef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, conjTranspose_zero, conjTranspose_zero,
    hD.isHermitian⟩, fun x ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr x]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Function.star_sumElim, Matrix.dotProduct_block]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- **Albert's generalized Schur-complement criterion (`(2, 2)`-pivot)**: a partitioned real block
matrix `fromBlocks A B Bᴴ D` is positive semidefinite if and only if `D` is positive semidefinite,
`LinearMap.range Bᴴ.toEuclideanLin ≤ LinearMap.range D.toEuclideanLin`, and the generalized Schur
complement `A - B * D.covariancePseudoInverse * Bᴴ` is positive semidefinite. -/
theorem PosSemidef.fromBlocks_iff_schur_complement₂₂ {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔
      D.PosSemidef ∧
        LinearMap.range Bᴴ.toEuclideanLin ≤ LinearMap.range D.toEuclideanLin ∧
        (A - B * D.covariancePseudoInverse * Bᴴ).PosSemidef := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hD, hrange, hSchur⟩ ↦ ?_⟩
  · exact h.submatrix Sum.inr
  · simpa only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] using
      h.range_toEuclideanLin_toBlocks₂₁_le
  · exact h.schur_complement₂₂_covariancePseudoInverse
  · let H := D.covariancePseudoInverse
    have hC : D * H * Bᴴ = Bᴴ :=
      (hD.range_toEuclideanLin_le_iff_mul_covariancePseudoInverse_eq Bᴴ).mp hrange
    have hH : H.IsHermitian := (posSemidef_covariancePseudoInverse D).isHermitian
    have hB : B * H * D = B := by
      have hT := congrArg (fun M ↦ Mᴴ) hC
      simpa only [conjTranspose_mul, hD.isHermitian.eq, hH.eq, conjTranspose_conjTranspose,
        Matrix.mul_assoc] using hT
    let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 (B * H) 0 1
    let S : Matrix m m ℝ := A - B * H * Bᴴ
    have hmid : (fromBlocks S 0 0 D).PosSemidef := posSemidef_fromBlocks_zero hSchur hD
    have hrecon : U * fromBlocks S 0 0 D * Uᴴ = fromBlocks A B Bᴴ D := by
      have hUconj : Uᴴ = fromBlocks 1 0 (H * Bᴴ) 1 := by
        dsimp [U]
        simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
          conjTranspose_mul, hH.eq]
      rw [hUconj]
      simp only [U, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, add_zero,
        Matrix.zero_mul, zero_add, Matrix.mul_one, hB]
      have h11 : S + B * (H * Bᴴ) = A := by
        simp [S, Matrix.mul_assoc]
      have h21 : D * (H * Bᴴ) = Bᴴ := by
        simpa only [Matrix.mul_assoc] using hC
      rw [h11, h21]
    rw [← hrecon]
    exact hmid.mul_mul_conjTranspose_same U

/-- **Albert's generalized Schur-complement criterion (`(1, 1)`-pivot)**: a partitioned real block
matrix `fromBlocks A B Bᴴ D` is positive semidefinite if and only if `A` is positive semidefinite,
`LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin`, and the generalized Schur
complement `D - Bᴴ * A.covariancePseudoInverse * B` is positive semidefinite. -/
theorem PosSemidef.fromBlocks_iff_schur_complement₁₁ {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔
      A.PosSemidef ∧
        LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ∧
        (D - Bᴴ * A.covariancePseudoInverse * B).PosSemidef := by
  have hswap : (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔
      (Matrix.fromBlocks D Bᴴ B A).PosSemidef := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [fromBlocks_submatrix_sum_swap_sum_swap] using h.submatrix Sum.swap
    · have h' := h.submatrix Sum.swap
      simpa only [fromBlocks_submatrix_sum_swap_sum_swap] using h'
  rw [hswap]
  simpa only [conjTranspose_conjTranspose] using
    PosSemidef.fromBlocks_iff_schur_complement₂₂ D Bᴴ A

end AlbertSchur

/-! ### 3. Consistent matrix linear equations and affine kernel parametrization -/

section LinearSystems

/-- Over a star-ordered field, `A * X = B` admits a solution `X` if and only if
`A * A.pinv * B = B`. -/
theorem exists_mul_eq_iff_mul_pinv_eq {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] (A : Matrix m n R) (B : Matrix m p R) :
    (∃ X : Matrix n p R, A * X = B) ↔ A * A.pinv * B = B := by
  refine ⟨?_, fun h ↦ ⟨A.pinv * B, by rw [← Matrix.mul_assoc, h]⟩⟩
  rintro ⟨X, rfl⟩
  rw [← Matrix.mul_assoc, mul_pinv_mul_self]

/-- General solution of a consistent matrix linear equation `A * X = B` over a star-ordered field
using `A.pinv`: when `A * A.pinv * B = B`, `A * X = B` holds if and only if
`X = A.pinv * B + (1 - A.pinv * A) * T` for some `T`. -/
theorem mul_eq_iff_exists_pinv_add {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R} {B : Matrix m p R} (hB : A * A.pinv * B = B) {X : Matrix n p R} :
    A * X = B ↔ ∃ T : Matrix n p R, X = A.pinv * B + (1 - A.pinv * A) * T := by
  refine ⟨fun hX ↦ ⟨X, ?_⟩, ?_⟩
  · rw [← hX, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, add_sub_cancel]
  · rintro ⟨T, rfl⟩
    have hzero : A * ((1 - A.pinv * A) * T) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_pinv_mul_self, sub_self, Matrix.zero_mul]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hB, hzero, add_zero]

/-- For a real positive-semidefinite matrix `A`, `A * X = B` admits a solution `X` if and only if
`A * A.covariancePseudoInverse * B = B`. -/
theorem PosSemidef.exists_mul_eq_iff_mul_covariancePseudoInverse_eq
    {n p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix n p ℝ) :
    (∃ X : Matrix n p ℝ, A * X = B) ↔ A * A.covariancePseudoInverse * B = B := by
  rw [covariancePseudoInverse_eq_pinv hA, exists_mul_eq_iff_mul_pinv_eq]

/-- General solution of a consistent matrix linear equation `A * X = B` for a real
positive-semidefinite matrix `A` using `A.covariancePseudoInverse`: when
`A * A.covariancePseudoInverse * B = B`, `A * X = B` holds if and only if
`X = A.covariancePseudoInverse * B + (1 - A.covariancePseudoInverse * A) * T` for some `T`. -/
theorem PosSemidef.mul_eq_iff_exists_covariancePseudoInverse_add
    {n p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {B : Matrix n p ℝ}
    (hB : A * A.covariancePseudoInverse * B = B) {X : Matrix n p ℝ} :
    A * X = B ↔ ∃ T : Matrix n p ℝ,
      X = A.covariancePseudoInverse * B + (1 - A.covariancePseudoInverse * A) * T := by
  rw [covariancePseudoInverse_eq_pinv hA] at hB ⊢
  exact mul_eq_iff_exists_pinv_add hB

end LinearSystems

/-! ### 4. Rank-deficient `2 × 2` realization and range-inclusion sharpness -/

section Witnesses

/-- **Sharpness of the range-inclusion condition in Albert's criterion**: whenever `B ≠ 0`,
`fromBlocks 1 B Bᴴ 0` fails to be positive semidefinite even though both `(0 : Matrix n n ℝ)` and
the generalized Schur complement `1 - B * (0 : Matrix n n ℝ).covariancePseudoInverse * Bᴴ = 1`
are positive semidefinite. -/
theorem not_posSemidef_fromBlocks_one_zero_of_ne_zero {m n : Type*} [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B ≠ 0) :
    ¬ (Matrix.fromBlocks (1 : Matrix m m ℝ) B Bᴴ (0 : Matrix n n ℝ)).PosSemidef := by
  intro h
  have hex : ∃ i j, B i j ≠ 0 := by
    by_contra! hall
    exact hB (Matrix.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  let f : Fin 2 → m ⊕ n := ![Sum.inl i, Sum.inr j]
  have hsub : ((Matrix.fromBlocks (1 : Matrix m m ℝ) B Bᴴ
      (0 : Matrix n n ℝ)).submatrix f f).PosSemidef :=
    h.submatrix f
  have hnonneg := hsub.dotProduct_mulVec_nonneg ![B i j, -1]
  have hval : star ![B i j, -1] ⬝ᵥ
      ((Matrix.fromBlocks (1 : Matrix m m ℝ) B Bᴴ (0 : Matrix n n ℝ)).submatrix f f) *ᵥ
        ![B i j, -1] = -(B i j * B i j) := by
    simp [f, dotProduct, mulVec, Fin.sum_univ_two]
  rw [hval] at hnonneg
  nlinarith [mul_self_pos.mpr hij]

private def witnessSigmaB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 2], ![2, 5]]

private def witnessSigmaBD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![2, 0]]

private def witnessSigmaD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0]]

private lemma posSemidef_witnessSigmaD : witnessSigmaD.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hq : star x ⬝ᵥ witnessSigmaD *ᵥ x = x 0 * x 0 := by
      simp [witnessSigmaD, dotProduct, mulVec, Fin.sum_univ_two]
    rw [hq]
    exact mul_self_nonneg (x 0)

private lemma covariancePseudoInverse_witnessSigmaD :
    witnessSigmaD.covariancePseudoInverse = witnessSigmaD := by
  symm
  refine eq_covariancePseudoInverse_of_penrose posSemidef_witnessSigmaD ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSigmaD, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSigmaD, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSigmaD, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSigmaD, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Concrete `2 × 2` rank-deficient covariance witness**: there exist `A, B, D` in
`Matrix (Fin 2) (Fin 2) ℝ` and distinct `X₁ ≠ X₂` such that `D` is positive semidefinite and
singular (`D.det = 0`, `D ≠ 0`), `(fromBlocks A B Bᴴ D).PosSemidef` holds with generalized Schur
complement `1`, and `X₁, X₂` are distinct solutions of `D * X = Bᴴ` produced by the affine family
`D.covariancePseudoInverse * Bᴴ + (1 - D.covariancePseudoInverse * D) * T`. -/
theorem exists_singular_covariance_schur_fin_two :
    ∃ (A B D X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ),
      D.PosSemidef ∧ D.det = 0 ∧ D ≠ 0 ∧
        (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
        A - B * D.covariancePseudoInverse * Bᴴ = 1 ∧
        D * X₁ = Bᴴ ∧ D * X₂ = Bᴴ ∧ X₁ ≠ X₂ ∧
        (∃ T₁, X₁ = D.covariancePseudoInverse * Bᴴ +
          (1 - D.covariancePseudoInverse * D) * T₁) ∧
        (∃ T₂, X₂ = D.covariancePseudoInverse * Bᴴ +
          (1 - D.covariancePseudoInverse * D) * T₂) := by
  let X₁ := witnessSigmaD.covariancePseudoInverse * witnessSigmaBDᴴ +
    (1 - witnessSigmaD.covariancePseudoInverse * witnessSigmaD) * 0
  let X₂ := witnessSigmaD.covariancePseudoInverse * witnessSigmaBDᴴ +
    (1 - witnessSigmaD.covariancePseudoInverse * witnessSigmaD) * 1
  have hD := posSemidef_witnessSigmaD
  have hpinv := covariancePseudoInverse_witnessSigmaD
  have hcons : witnessSigmaD * witnessSigmaD.covariancePseudoInverse * witnessSigmaBDᴴ =
      witnessSigmaBDᴴ := by
    rw [hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessSigmaD, witnessSigmaBD, Matrix.mul_apply, Fin.sum_univ_two]
  have hschur : witnessSigmaB -
      witnessSigmaBD * witnessSigmaD.covariancePseudoInverse * witnessSigmaBDᴴ = 1 := by
    rw [hpinv]
    ext i j
    simp only [witnessSigmaB, witnessSigmaBD, witnessSigmaD, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, star_trivial]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hblock : (Matrix.fromBlocks witnessSigmaB witnessSigmaBD witnessSigmaBDᴴ
      witnessSigmaD).PosSemidef := by
    rw [PosSemidef.fromBlocks_iff_schur_complement₂₂]
    refine ⟨hD, ?_, ?_⟩
    · exact (hD.range_toEuclideanLin_le_iff_mul_covariancePseudoInverse_eq _).mpr hcons
    · rw [hschur]
      exact PosSemidef.one
  have hX₁ : witnessSigmaD * X₁ = witnessSigmaBDᴴ :=
    (hD.mul_eq_iff_exists_covariancePseudoInverse_add hcons).mpr ⟨0, rfl⟩
  have hX₂ : witnessSigmaD * X₂ = witnessSigmaBDᴴ :=
    (hD.mul_eq_iff_exists_covariancePseudoInverse_add hcons).mpr ⟨1, rfl⟩
  refine ⟨witnessSigmaB, witnessSigmaBD, witnessSigmaD, X₁, X₂, hD, ?_, ?_, hblock, hschur,
    hX₁, hX₂, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · simp [witnessSigmaD, det_fin_two]
  · intro h0
    have h00 := congrFun₂ h0 0 0
    simp [witnessSigmaD] at h00
  · intro hEq
    have h11 := congrFun₂ hEq 1 1
    simp only [X₁, X₂, hpinv, Matrix.mul_zero, add_zero, Matrix.mul_one] at h11
    simp [witnessSigmaD, witnessSigmaBD] at h11

/-- **Concrete `2 × 2` sharpness counterexample**: there exist `A, B, D : Matrix (Fin 2) (Fin 2) ℝ`
such that `D.PosSemidef` and `(A - B * D.covariancePseudoInverse * Bᴴ).PosSemidef` both hold, yet
`LinearMap.range Bᴴ.toEuclideanLin ≤ LinearMap.range D.toEuclideanLin` and
`(fromBlocks A B Bᴴ D).PosSemidef` both fail. -/
theorem exists_fromBlocks_schur_posSemidef_not_posSemidef_fin_two :
    ∃ A B D : Matrix (Fin 2) (Fin 2) ℝ,
      D.PosSemidef ∧
        (A - B * D.covariancePseudoInverse * Bᴴ).PosSemidef ∧
        ¬ LinearMap.range Bᴴ.toEuclideanLin ≤ LinearMap.range D.toEuclideanLin ∧
        ¬ (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
  have hBne : witnessSigmaD ≠ 0 := by
    intro h0
    have h00 := congrFun₂ h0 0 0
    simp [witnessSigmaD] at h00
  have hnotpsd := not_posSemidef_fromBlocks_one_zero_of_ne_zero (m := Fin 2) hBne
  have hschur : ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      witnessSigmaD * (0 : Matrix (Fin 2) (Fin 2) ℝ).covariancePseudoInverse *
        witnessSigmaDᴴ).PosSemidef := by
    simpa only [covariancePseudoInverse_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero] using
      (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  refine ⟨1, witnessSigmaD, 0, PosSemidef.zero, hschur, ?_, hnotpsd⟩
  intro hrange
  exact hnotpsd ((PosSemidef.fromBlocks_iff_schur_complement₂₂ 1 witnessSigmaD 0).mpr
    ⟨PosSemidef.zero, hrange, hschur⟩)

end Witnesses

end Matrix
