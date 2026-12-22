module

public import PaperLib.LinearAlgebra.Matrix.BorderedGram
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Rank-Independent Moore–Penrose Projections and Collinearity

Rank-independent orthogonal projection and collinearity calculus for arbitrary real design matrices
`H : Matrix m n ℝ` and bordered columns `c : m → ℝ`, without requiring full column rank:

1. **Moore–Penrose least-squares projections (`Matrix.pinvLsCoeffs`, `Matrix.orthColProjMatrix`,
   `Matrix.orthComplementProjMatrix`, `Matrix.colSubspace`)**:
   orthogonal projection `H * Matrix.pinv H` onto `colSubspace H` (matching
   `Submodule.starProjection` on `EuclideanSpace ℝ m`), symmetry, idempotence, and Pythagorean
   orthogonality.
2. **Rank-independent Schur complement and collinearity (`Matrix.orthSchurComplement`,
   `Matrix.orthCollinearityCoeff`)**:
   unconditional bounds `0 ≤ ζ_orth² ≤ 1`, factorization `S_orth = d * (1 - ζ_orth²)`, exact
   collapse `orthSchurComplement H (H *ᵥ x) = 0` and `orthCollinearityCoeff H (H *ᵥ x) = 1` for
   nonzero vectors in `col(H)`, strict positivity `0 < orthCollinearityCoeff H c` whenever
   `Hᵀ *ᵥ c ≠ 0`, and agreement with full-rank Gram formulas when `(colGram H).PosDef`.
3. **Rank-deficient witness**: explicit `2 × 2` singular Gram witness separating
   `orthCollinearityCoeff` from the totalized Gram-inverse formula.

## Main declarations

* `Matrix.pinvLsCoeffs`, `Matrix.orthColProjMatrix`, `Matrix.orthComplementProjMatrix`,
  `Matrix.orthSchurComplement`, `Matrix.orthCollinearityCoeff`, `Matrix.colSpaceMap`,
  `Matrix.colSubspace`, `Matrix.mem_colSubspace_iff`.
* `Matrix.isSymm_orthColProjMatrix`, `Matrix.orthColProjMatrix_mul_self`,
  `Matrix.isSymm_orthComplementProjMatrix`, `Matrix.orthComplementProjMatrix_mul_self`,
  `Matrix.starProjection_colSubspace_eq`, `Matrix.starProjection_colSubspace_orthogonal_eq`,
  `Matrix.norm_sq_starProjection_colSubspace_orthogonal`,
  `Matrix.orthCollinearityCoeff_eq_norm_sq_starProjection_div`.
* `Matrix.orthSchurComplement_nonneg`, `Matrix.orthSchurComplement_le_dotProduct`,
  `Matrix.orthSchurComplement_eq_zero_iff`, `Matrix.orthSchurComplement_mulVec_eq_zero`,
  `Matrix.orthCollinearityCoeff_nonneg`, `Matrix.orthCollinearityCoeff_le_one`,
  `Matrix.orthSchurComplement_eq_mul_one_sub_orthCollinearityCoeff`,
  `Matrix.orthCollinearityCoeff_mulVec_eq_one`, `Matrix.orthCollinearityCoeff_smul_col_eq_one`,
  `Matrix.orthCollinearityCoeff_pos_of_transpose_mulVec_ne_zero`.
* `Matrix.pinv_eq_inv_colGram_mul_transpose`, `Matrix.pinvLsCoeffs_eq_lsCoeffs`,
  `Matrix.orthColProjMatrix_eq_colProjMatrix`,
  `Matrix.orthComplementProjMatrix_eq_orthProjMatrix`,
  `Matrix.orthSchurComplement_eq_schurComplementScalar`,
  `Matrix.orthCollinearityCoeff_eq_collinearityCoeff`.
* `Matrix.exists_rankDeficient_borderedGram_witness`.

## References

* Carlos Caravaca Gallego, Pini Gurfil, Hector Rotstein, *Geometric Analysis of Doppler-Based
  Navigation with Low Earth Orbit Satellites*, arXiv:2609.11296 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

private theorem dotProduct_self_nonneg_mp {m : Type*} [Fintype m] (v : m → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private theorem dotProduct_self_eq_zero_iff_mp {m : Type*} [Fintype m] (v : m → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))]
  simp [funext_iff]

private theorem dotProduct_self_pos_iff_mp {m : Type*} [Fintype m] (v : m → ℝ) :
    0 < v ⬝ᵥ v ↔ v ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun h ↦ lt_of_le_of_ne (dotProduct_self_nonneg_mp v)
      fun h0 ↦ h ((dotProduct_self_eq_zero_iff_mp v).mp h0.symm)⟩

private theorem mulVec_dotProduct_eq_transpose_mp {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 1. Rank-independent orthogonal projections and Euclidean subspace bridge -/

section RankIndependentProjection

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Minimum-norm least-squares coefficient vector `Matrix.pinv H *ᵥ c` minimizing
`‖c - H *ᵥ x‖²` for any design matrix `H : Matrix m n ℝ` without requiring full column rank. -/
def pinvLsCoeffs (H : Matrix m n ℝ) (c : m → ℝ) : n → ℝ :=
  Matrix.pinv H *ᵥ c

/-- Definitional equation for `Matrix.pinvLsCoeffs`. -/
theorem pinvLsCoeffs_def (H : Matrix m n ℝ) (c : m → ℝ) :
    pinvLsCoeffs H c = Matrix.pinv H *ᵥ c := by rfl

@[simp, grind =]
theorem pinvLsCoeffs_apply (H : Matrix m n ℝ) (c : m → ℝ) (j : n) :
    pinvLsCoeffs H c j = (Matrix.pinv H *ᵥ c) j := by rfl

/-- Rank-independent orthogonal projection matrix `H * Matrix.pinv H` onto the column space of
`H : Matrix m n ℝ`. -/
def orthColProjMatrix (H : Matrix m n ℝ) : Matrix m m ℝ :=
  H * Matrix.pinv H

/-- Definitional equation for `Matrix.orthColProjMatrix`. -/
theorem orthColProjMatrix_def (H : Matrix m n ℝ) :
    orthColProjMatrix H = H * Matrix.pinv H := by rfl

@[simp, grind =]
theorem orthColProjMatrix_apply (H : Matrix m n ℝ) (i j : m) :
    orthColProjMatrix H i j = (H * Matrix.pinv H) i j := by rfl

/-- Rank-independent complementary orthogonal projector `1 - H * Matrix.pinv H` onto `col(H)ᗮ`.
-/
def orthComplementProjMatrix [DecidableEq m] (H : Matrix m n ℝ) : Matrix m m ℝ :=
  1 - orthColProjMatrix H

/-- Definitional equation for `Matrix.orthComplementProjMatrix`. -/
theorem orthComplementProjMatrix_def [DecidableEq m] (H : Matrix m n ℝ) :
    orthComplementProjMatrix H = 1 - orthColProjMatrix H := by rfl

/-- Rank-independent scalar Schur complement
`c ⬝ᵥ c - (Hᵀ *ᵥ c) ⬝ᵥ (Matrix.pinv H *ᵥ c) = ‖P_{col(H)ᗮ} c‖²`. -/
def orthSchurComplement (H : Matrix m n ℝ) (c : m → ℝ) : ℝ :=
  c ⬝ᵥ c - (Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c

/-- Definitional equation for `Matrix.orthSchurComplement`. -/
theorem orthSchurComplement_def (H : Matrix m n ℝ) (c : m → ℝ) :
    orthSchurComplement H c = c ⬝ᵥ c - (Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c := by rfl

/-- Rank-independent collinearity coefficient
`ζ_orth² = ((Hᵀ *ᵥ c) ⬝ᵥ (Matrix.pinv H *ᵥ c)) / (c ⬝ᵥ c) = ‖P_{col(H)} c‖² / ‖c‖²`. -/
def orthCollinearityCoeff (H : Matrix m n ℝ) (c : m → ℝ) : ℝ :=
  ((Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c) / (c ⬝ᵥ c)

/-- Definitional equation for `Matrix.orthCollinearityCoeff`. -/
theorem orthCollinearityCoeff_def (H : Matrix m n ℝ) (c : m → ℝ) :
    orthCollinearityCoeff H c = ((Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c) / (c ⬝ᵥ c) := by rfl

omit [Fintype m] in
/-- Linear map `x ↦ WithLp.toLp 2 (H *ᵥ x)` whose range in `EuclideanSpace ℝ m` is the column
space of `H : Matrix m n ℝ`. -/
def colSpaceMap (H : Matrix m n ℝ) : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun x := WithLp.toLp 2 (H *ᵥ x)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' r x := by
    ext i
    simp [Matrix.mulVec_smul]

omit [Fintype m] in
@[simp, grind =]
theorem colSpaceMap_apply (H : Matrix m n ℝ) (x : n → ℝ) :
    colSpaceMap H x = WithLp.toLp 2 (H *ᵥ x) := by rfl

omit [Fintype m] in
/-- Column space `col(H)` of `H : Matrix m n ℝ` as a submodule of `EuclideanSpace ℝ m`. -/
def colSubspace (H : Matrix m n ℝ) : Submodule ℝ (EuclideanSpace ℝ m) :=
  LinearMap.range (colSpaceMap H)

omit [Fintype m] in
/-- Membership characterization for `Matrix.colSubspace`. -/
@[simp, grind =]
theorem mem_colSubspace_iff (H : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    v ∈ colSubspace H ↔ ∃ x : n → ℝ, v = WithLp.toLp 2 (H *ᵥ x) := by
  simp only [colSubspace, LinearMap.mem_range, colSpaceMap, LinearMap.coe_mk, AddHom.coe_mk,
    eq_comm]

/-- Normal-equation orthogonality `Hᵀ *ᵥ (c - H *ᵥ pinvLsCoeffs H c) = 0` for any `H` without
requiring full column rank. -/
theorem transpose_mulVec_sub_mulVec_pinvLsCoeffs (H : Matrix m n ℝ) (c : m → ℝ) :
    Hᵀ *ᵥ (c - H *ᵥ pinvLsCoeffs H c) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, pinvLsCoeffs_def]
  have hnorm : (Hᵀ * H) *ᵥ (Matrix.pinv H *ᵥ c) = Hᵀ *ᵥ c := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv H c
  rw [hnorm, sub_self]

/-- Right absorption `orthColProjMatrix H * H = H` for any `H : Matrix m n ℝ`. -/
theorem orthColProjMatrix_mul_self_right (H : Matrix m n ℝ) :
    orthColProjMatrix H * H = H := by
  rw [orthColProjMatrix_def]
  exact Matrix.mul_pinv_mul_self H

/-- `orthColProjMatrix H` is symmetric for any `H : Matrix m n ℝ`. -/
theorem isSymm_orthColProjMatrix (H : Matrix m n ℝ) :
    (orthColProjMatrix H).IsSymm := by
  rw [IsSymm, orthColProjMatrix_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv H).eq

/-- `orthColProjMatrix H` is idempotent for any `H : Matrix m n ℝ`. -/
theorem orthColProjMatrix_mul_self (H : Matrix m n ℝ) :
    orthColProjMatrix H * orthColProjMatrix H = orthColProjMatrix H := by
  calc
    orthColProjMatrix H * orthColProjMatrix H
      = (orthColProjMatrix H * H) * Matrix.pinv H := by
          simp only [orthColProjMatrix_def, Matrix.mul_assoc]
    _ = orthColProjMatrix H := by
          rw [orthColProjMatrix_mul_self_right, orthColProjMatrix_def]

/-- Applying `orthColProjMatrix H` to `c` produces `H *ᵥ pinvLsCoeffs H c`. -/
theorem orthColProjMatrix_mulVec_eq (H : Matrix m n ℝ) (c : m → ℝ) :
    orthColProjMatrix H *ᵥ c = H *ᵥ pinvLsCoeffs H c := by
  rw [orthColProjMatrix_def, pinvLsCoeffs_def, ← mulVec_mulVec]

/-- Applying `orthColProjMatrix H` to any column-space vector `H *ᵥ x` fixes `H *ᵥ x`. -/
theorem orthColProjMatrix_mulVec_mulVec (H : Matrix m n ℝ) (x : n → ℝ) :
    orthColProjMatrix H *ᵥ (H *ᵥ x) = H *ᵥ x := by
  rw [mulVec_mulVec, orthColProjMatrix_mul_self_right]

/-- Applying `orthComplementProjMatrix H` to `c` produces the residual
`c - H *ᵥ pinvLsCoeffs H c`. -/
theorem orthComplementProjMatrix_mulVec_eq [DecidableEq m] (H : Matrix m n ℝ) (c : m → ℝ) :
    orthComplementProjMatrix H *ᵥ c = c - H *ᵥ pinvLsCoeffs H c := by
  rw [orthComplementProjMatrix_def, sub_mulVec, one_mulVec, orthColProjMatrix_mulVec_eq]

/-- `orthComplementProjMatrix H` is symmetric for any `H : Matrix m n ℝ`. -/
theorem isSymm_orthComplementProjMatrix [DecidableEq m] (H : Matrix m n ℝ) :
    (orthComplementProjMatrix H).IsSymm := by
  rw [IsSymm, orthComplementProjMatrix_def, transpose_sub, transpose_one,
    (isSymm_orthColProjMatrix H).eq]

/-- `orthComplementProjMatrix H` is idempotent for any `H : Matrix m n ℝ`. -/
theorem orthComplementProjMatrix_mul_self [DecidableEq m] (H : Matrix m n ℝ) :
    orthComplementProjMatrix H * orthComplementProjMatrix H = orthComplementProjMatrix H := by
  rw [orthComplementProjMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, orthColProjMatrix_mul_self H]
  abel

/-- Every vector `H *ᵥ x` in `col(H)` is orthogonal to the Moore–Penrose residual
`c - H *ᵥ pinvLsCoeffs H c` without requiring full column rank. -/
theorem dotProduct_mulVec_sub_mulVec_pinvLsCoeffs (H : Matrix m n ℝ) (x : n → ℝ) (c : m → ℝ) :
    (H *ᵥ x) ⬝ᵥ (c - H *ᵥ pinvLsCoeffs H c) = 0 := by
  rw [mulVec_dotProduct_eq_transpose_mp, transpose_mulVec_sub_mulVec_pinvLsCoeffs H c,
    dotProduct_zero]

/-- Pythagorean orthogonality `(H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (c - H *ᵥ pinvLsCoeffs H c) = 0`
without requiring full column rank. -/
theorem dotProduct_pinvColProj_orthProj_eq_zero (H : Matrix m n ℝ) (c : m → ℝ) :
    (H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (c - H *ᵥ pinvLsCoeffs H c) = 0 :=
  dotProduct_mulVec_sub_mulVec_pinvLsCoeffs H (pinvLsCoeffs H c) c

/-- Squared Euclidean norm of `H *ᵥ pinvLsCoeffs H c` equals `(Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c`
without requiring full column rank. -/
theorem dotProduct_pinvColProj_self (H : Matrix m n ℝ) (c : m → ℝ) :
    (H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (H *ᵥ pinvLsCoeffs H c) = (Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c := by
  have hsub : Hᵀ *ᵥ (H *ᵥ pinvLsCoeffs H c) = Hᵀ *ᵥ c := by
    have h0 := transpose_mulVec_sub_mulVec_pinvLsCoeffs H c
    rw [mulVec_sub, sub_eq_zero] at h0
    exact h0.symm
  rw [mulVec_dotProduct_eq_transpose_mp, hsub, dotProduct_comm]

/-- Rank-independent Pythagorean decomposition of `c ⬝ᵥ c` into column-space projection and
orthogonal residual. -/
theorem dotProduct_self_eq_pinvColProj_add_orthProj (H : Matrix m n ℝ) (c : m → ℝ) :
    c ⬝ᵥ c = (H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (H *ᵥ pinvLsCoeffs H c) +
      (c - H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (c - H *ᵥ pinvLsCoeffs H c) := by
  have hdecomp : c = H *ᵥ pinvLsCoeffs H c + (c - H *ᵥ pinvLsCoeffs H c) :=
    (add_sub_cancel _ _).symm
  nth_rw 1 2 [hdecomp]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_pinvColProj_orthProj_eq_zero H c,
    dotProduct_comm (c - H *ᵥ pinvLsCoeffs H c) (H *ᵥ pinvLsCoeffs H c),
    dotProduct_pinvColProj_orthProj_eq_zero H c]
  ring

/-- The rank-independent Schur complement equals
`(c - H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (c - H *ᵥ pinvLsCoeffs H c)`. -/
theorem orthSchurComplement_eq_dotProduct_residual (H : Matrix m n ℝ) (c : m → ℝ) :
    (c - H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (c - H *ᵥ pinvLsCoeffs H c) = orthSchurComplement H c := by
  have hpyth := dotProduct_self_eq_pinvColProj_add_orthProj H c
  have hcol := dotProduct_pinvColProj_self H c
  rw [orthSchurComplement_def]
  linarith

/-- The rank-independent Schur complement equals
`(orthComplementProjMatrix H *ᵥ c) ⬝ᵥ (orthComplementProjMatrix H *ᵥ c)`. -/
theorem orthSchurComplement_eq_dotProduct_orthComplementProj [DecidableEq m] (H : Matrix m n ℝ)
    (c : m → ℝ) :
    (orthComplementProjMatrix H *ᵥ c) ⬝ᵥ (orthComplementProjMatrix H *ᵥ c) =
      orthSchurComplement H c := by
  rw [orthComplementProjMatrix_mulVec_eq, orthSchurComplement_eq_dotProduct_residual]

/-- Rank-independent collinearity expressed via the squared Euclidean norm of the orthogonal
projection `orthColProjMatrix H *ᵥ c`. -/
theorem orthCollinearityCoeff_eq_dotProduct_orthColProj_div (H : Matrix m n ℝ) (c : m → ℝ) :
    orthCollinearityCoeff H c =
      ((orthColProjMatrix H *ᵥ c) ⬝ᵥ (orthColProjMatrix H *ᵥ c)) / (c ⬝ᵥ c) := by
  rw [orthCollinearityCoeff_def, orthColProjMatrix_mulVec_eq, dotProduct_pinvColProj_self]

/-- On `EuclideanSpace ℝ m`, the orthogonal projection `(colSubspace H).starProjection` onto the
column space of `H` is given by `orthColProjMatrix H *ᵥ c` for every `H : Matrix m n ℝ` regardless
of rank. -/
theorem starProjection_colSubspace_eq (H : Matrix m n ℝ) (c : m → ℝ) :
    (colSubspace H).starProjection (WithLp.toLp 2 c) =
      WithLp.toLp 2 (orthColProjMatrix H *ᵥ c) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_colSubspace_iff]
    exact ⟨pinvLsCoeffs H c, congrArg (WithLp.toLp 2) (orthColProjMatrix_mulVec_eq H c)⟩
  · obtain ⟨x, rfl⟩ := (mem_colSubspace_iff H w).mp hw
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (H *ᵥ x) ⬝ᵥ (c - orthColProjMatrix H *ᵥ c) = 0
    rw [orthColProjMatrix_mulVec_eq]
    exact dotProduct_mulVec_sub_mulVec_pinvLsCoeffs H x c

/-- On `EuclideanSpace ℝ m`, the complementary orthogonal projection
`(colSubspace H)ᗮ.starProjection` onto `col(H)ᗮ` is given by `orthComplementProjMatrix H *ᵥ c`
for every `H : Matrix m n ℝ` regardless of rank. -/
theorem starProjection_colSubspace_orthogonal_eq [DecidableEq m] (H : Matrix m n ℝ) (c : m → ℝ) :
    (colSubspace H)ᗮ.starProjection (WithLp.toLp 2 c) =
      WithLp.toLp 2 (orthComplementProjMatrix H *ᵥ c) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_colSubspace_eq]
  ext i
  simp [orthComplementProjMatrix_def, sub_mulVec, one_mulVec]

/-- Squared Euclidean norm identity `‖(colSubspace H)ᗮ.starProjection c‖² = orthSchurComplement H c`
for every `H : Matrix m n ℝ` regardless of rank. -/
theorem norm_sq_starProjection_colSubspace_orthogonal (H : Matrix m n ℝ) (c : m → ℝ) :
    ‖(colSubspace H)ᗮ.starProjection (WithLp.toLp 2 c)‖ ^ 2 = orthSchurComplement H c := by
  classical
  rw [starProjection_colSubspace_orthogonal_eq, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← orthSchurComplement_eq_dotProduct_orthComplementProj H c]
  simp [dotProduct, sq]

/-- Squared Euclidean norm quotient
`orthCollinearityCoeff H c = ‖(colSubspace H).starProjection c‖² / ‖c‖²` for every
`H : Matrix m n ℝ` regardless of rank. -/
theorem orthCollinearityCoeff_eq_norm_sq_starProjection_div (H : Matrix m n ℝ) (c : m → ℝ) :
    orthCollinearityCoeff H c =
      ‖(colSubspace H).starProjection (WithLp.toLp 2 c)‖ ^ 2 / ‖WithLp.toLp 2 c‖ ^ 2 := by
  rw [starProjection_colSubspace_eq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    orthCollinearityCoeff_eq_dotProduct_orthColProj_div]
  simp [dotProduct, sq]

/-! ### 2. Unconditional collinearity bounds, collapse, and full-rank agreement -/

/-- Unconditional nonnegativity `0 ≤ orthSchurComplement H c` for any `H : Matrix m n ℝ`. -/
theorem orthSchurComplement_nonneg (H : Matrix m n ℝ) (c : m → ℝ) :
    0 ≤ orthSchurComplement H c := by
  rw [← orthSchurComplement_eq_dotProduct_residual H c]
  exact dotProduct_self_nonneg_mp _

/-- Unconditional upper bound `orthSchurComplement H c ≤ c ⬝ᵥ c` for any `H : Matrix m n ℝ`. -/
theorem orthSchurComplement_le_dotProduct (H : Matrix m n ℝ) (c : m → ℝ) :
    orthSchurComplement H c ≤ c ⬝ᵥ c := by
  have hcol : 0 ≤ (Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c := by
    rw [← dotProduct_pinvColProj_self H c]
    exact dotProduct_self_nonneg_mp _
  rw [orthSchurComplement_def]
  linarith

/-- `orthSchurComplement H c = 0` if and only if `c = H *ᵥ pinvLsCoeffs H c`, without requiring
full column rank. -/
theorem orthSchurComplement_eq_zero_iff (H : Matrix m n ℝ) (c : m → ℝ) :
    orthSchurComplement H c = 0 ↔ c = H *ᵥ pinvLsCoeffs H c := by
  rw [← orthSchurComplement_eq_dotProduct_residual H c, dotProduct_self_eq_zero_iff_mp, sub_eq_zero]

/-- For every `x : n → ℝ`, `orthSchurComplement H (H *ᵥ x) = 0`, without requiring full column
rank. -/
theorem orthSchurComplement_mulVec_eq_zero (H : Matrix m n ℝ) (x : n → ℝ) :
    orthSchurComplement H (H *ᵥ x) = 0 := by
  have hproj : H *ᵥ pinvLsCoeffs H (H *ᵥ x) = H *ᵥ x := by
    rw [← orthColProjMatrix_mulVec_eq, orthColProjMatrix_mulVec_mulVec]
  rw [orthSchurComplement_eq_zero_iff, hproj]

/-- Appending any column `j` of `H` yields `orthSchurComplement H (fun i ↦ H i j) = 0` without
requiring full column rank. -/
theorem orthSchurComplement_col_eq_zero (H : Matrix m n ℝ) (j : n) :
    orthSchurComplement H (fun i ↦ H i j) = 0 := by
  classical
  have hcol : (fun i ↦ H i j) = H *ᵥ (Pi.single j (1 : ℝ)) := by
    ext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcol]
  exact orthSchurComplement_mulVec_eq_zero H (Pi.single j (1 : ℝ))

/-- Unconditional nonnegativity `0 ≤ orthCollinearityCoeff H c` for any `H : Matrix m n ℝ`. -/
theorem orthCollinearityCoeff_nonneg (H : Matrix m n ℝ) (c : m → ℝ) :
    0 ≤ orthCollinearityCoeff H c := by
  rw [orthCollinearityCoeff_def, ← dotProduct_pinvColProj_self H c]
  exact div_nonneg (dotProduct_self_nonneg_mp _) (dotProduct_self_nonneg_mp _)

/-- Unconditional upper bound `orthCollinearityCoeff H c ≤ 1` for any `H : Matrix m n ℝ`. -/
theorem orthCollinearityCoeff_le_one (H : Matrix m n ℝ) (c : m → ℝ) :
    orthCollinearityCoeff H c ≤ 1 := by
  rw [orthCollinearityCoeff_def, ← dotProduct_pinvColProj_self H c]
  have hle : (H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (H *ᵥ pinvLsCoeffs H c) ≤ c ⬝ᵥ c := by
    linarith [dotProduct_self_eq_pinvColProj_add_orthProj H c,
      dotProduct_self_nonneg_mp (c - H *ᵥ pinvLsCoeffs H c)]
  rcases eq_or_lt_of_le (dotProduct_self_nonneg_mp c) with h0 | hpos
  · have hcol0 : (H *ᵥ pinvLsCoeffs H c) ⬝ᵥ (H *ᵥ pinvLsCoeffs H c) = 0 :=
      le_antisymm (hle.trans_eq h0.symm) (dotProduct_self_nonneg_mp _)
    simp [h0.symm, hcol0]
  · exact (div_le_one hpos).mpr hle

/-- Unconditional Schur complement factorization
`orthSchurComplement H c = (c ⬝ᵥ c) * (1 - orthCollinearityCoeff H c)` whenever `c ⬝ᵥ c ≠ 0`. -/
theorem orthSchurComplement_eq_mul_one_sub_orthCollinearityCoeff (H : Matrix m n ℝ) {c : m → ℝ}
    (hc : c ⬝ᵥ c ≠ 0) :
    orthSchurComplement H c = (c ⬝ᵥ c) * (1 - orthCollinearityCoeff H c) := by
  rw [orthSchurComplement_def, orthCollinearityCoeff_def]
  field_simp [hc]

/-- For every nonzero vector `H *ᵥ x ≠ 0` in the column space of `H`,
`orthCollinearityCoeff H (H *ᵥ x) = 1`, without requiring `(colGram H).PosDef`. -/
theorem orthCollinearityCoeff_mulVec_eq_one (H : Matrix m n ℝ) {x : n → ℝ} (hx : H *ᵥ x ≠ 0) :
    orthCollinearityCoeff H (H *ᵥ x) = 1 := by
  have hcdot : (H *ᵥ x) ⬝ᵥ (H *ᵥ x) ≠ 0 := ((dotProduct_self_pos_iff_mp _).mpr hx).ne'
  have hS : orthSchurComplement H (H *ᵥ x) = 0 := orthSchurComplement_mulVec_eq_zero H x
  have hS_eq := orthSchurComplement_eq_mul_one_sub_orthCollinearityCoeff H hcdot
  rw [hS] at hS_eq
  rcases mul_eq_zero.mp hS_eq.symm with h1 | h2
  · exact absurd h1 hcdot
  · linarith

/-- When `c = α • (fun i ↦ H i j)` is a nonzero scalar multiple of a nonzero column `j` of `H`,
`orthCollinearityCoeff H c = 1` without requiring `(colGram H).PosDef`. -/
theorem orthCollinearityCoeff_smul_col_eq_one (H : Matrix m n ℝ) (j : n) {α : ℝ}
    (hcolne : (fun i : m ↦ H i j) ≠ 0) (hα : α ≠ 0) :
    orthCollinearityCoeff H (α • (fun i ↦ H i j)) = 1 := by
  classical
  have hcol : (fun i ↦ H i j) = H *ᵥ (Pi.single j (1 : ℝ)) := by
    ext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hc : α • (fun i ↦ H i j) = H *ᵥ (α • Pi.single j (1 : ℝ)) := by
    rw [hcol, mulVec_smul]
  have hne : H *ᵥ (α • Pi.single j (1 : ℝ)) ≠ 0 := by
    rw [← hc]
    exact smul_ne_zero hα hcolne
  rw [hc]
  exact orthCollinearityCoeff_mulVec_eq_one H hne

/-- Unconditional strict positivity `0 < orthCollinearityCoeff H c` whenever `Hᵀ *ᵥ c ≠ 0`,
without requiring `(colGram H).PosDef`. -/
theorem orthCollinearityCoeff_pos_of_transpose_mulVec_ne_zero (H : Matrix m n ℝ) {c : m → ℝ}
    (hb : Hᵀ *ᵥ c ≠ 0) :
    0 < orthCollinearityCoeff H c := by
  have hproj_ne : H *ᵥ pinvLsCoeffs H c ≠ 0 := by
    intro h0
    have hres := transpose_mulVec_sub_mulVec_pinvLsCoeffs H c
    rw [h0, sub_zero] at hres
    exact hb hres
  have hnum : 0 < (Hᵀ *ᵥ c) ⬝ᵥ pinvLsCoeffs H c := by
    rw [← dotProduct_pinvColProj_self H c]
    exact (dotProduct_self_pos_iff_mp _).mpr hproj_ne
  have hc0 : c ≠ 0 := fun h ↦ hb (by simp [h])
  have hc : 0 < c ⬝ᵥ c := (dotProduct_self_pos_iff_mp c).mpr hc0
  rw [orthCollinearityCoeff_def]
  exact div_pos hnum hc

/-- Injectivity of `H.mulVec` when `(colGram H).PosDef`. -/
theorem mulVec_injective_of_colGram_posDef {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) : Function.Injective H.mulVec := by
  intro x y hxy
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hH.dotProduct_mulVec_pos hsub
  rw [star_trivial, dotProduct_colGram_mulVec, mulVec_sub, hxy, sub_self, dotProduct_zero]
    at hpos
  exact lt_irrefl 0 hpos

/-- When `(colGram H).PosDef`, `Matrix.pinv H = (colGram H)⁻¹ * Hᵀ`. -/
theorem pinv_eq_inv_colGram_mul_transpose [DecidableEq n] {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) :
    Matrix.pinv H = (colGram H)⁻¹ * Hᵀ := by
  have hinj : Function.Injective H.mulVec := mulVec_injective_of_colGram_posDef hH
  have h := Matrix.pinv_eq_of_mulVec_injective hinj
  simpa [colGram_def, conjTranspose_eq_transpose_of_trivial] using h

/-- Agreement `pinvLsCoeffs H c = lsCoeffs H c` whenever `(colGram H).PosDef`. -/
theorem pinvLsCoeffs_eq_lsCoeffs [DecidableEq n] {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) (c : m → ℝ) :
    pinvLsCoeffs H c = lsCoeffs H c := by
  rw [pinvLsCoeffs_def, pinv_eq_inv_colGram_mul_transpose hH, lsCoeffs_def, mulVec_mulVec]

/-- Agreement `orthColProjMatrix H = colProjMatrix H` whenever `(colGram H).PosDef`. -/
theorem orthColProjMatrix_eq_colProjMatrix [DecidableEq n] {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) :
    orthColProjMatrix H = colProjMatrix H := by
  rw [orthColProjMatrix_def, pinv_eq_inv_colGram_mul_transpose hH, colProjMatrix_def,
    Matrix.mul_assoc]

/-- Agreement `orthComplementProjMatrix H = orthProjMatrix H` whenever `(colGram H).PosDef`. -/
theorem orthComplementProjMatrix_eq_orthProjMatrix [DecidableEq n] [DecidableEq m]
    {H : Matrix m n ℝ} (hH : (colGram H).PosDef) :
    orthComplementProjMatrix H = orthProjMatrix H := by
  rw [orthComplementProjMatrix_def, orthColProjMatrix_eq_colProjMatrix hH, orthProjMatrix_def]

/-- Agreement
`orthSchurComplement H c = schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c)`
whenever `(colGram H).PosDef`. -/
theorem orthSchurComplement_eq_schurComplementScalar [DecidableEq n] {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) (c : m → ℝ) :
    orthSchurComplement H c = schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  rw [orthSchurComplement_def, pinvLsCoeffs_eq_lsCoeffs hH c, schurComplementScalar_def,
    ← lsCoeffs_def]

/-- Agreement `orthCollinearityCoeff H c = collinearityCoeff H c` whenever `(colGram H).PosDef`.
-/
theorem orthCollinearityCoeff_eq_collinearityCoeff [DecidableEq n] {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) (c : m → ℝ) :
    orthCollinearityCoeff H c = collinearityCoeff H c := by
  rw [orthCollinearityCoeff_def, pinvLsCoeffs_eq_lsCoeffs hH c, collinearityCoeff_def]

end RankIndependentProjection

/-! ### 3. Rank-deficient sharpness witness -/

section RankDeficientWitness

private def sampleRankDefDesignMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 0]]

private def sampleRankDefColVec : Fin 2 → ℝ := ![2, 0]

private def sampleRankDefOrthVec : Fin 2 → ℝ := ![0, 1]

/-- Rank-deficient sharpness witness on `ℝ^(2 × 2)`: for `H = ![![1, 1], ![0, 0]]`, `colGram H`
is singular (`(colGram H).det = 0`), while `orthSchurComplement H ![2, 0] = 0`,
`orthCollinearityCoeff H ![2, 0] = 1` (even though `collinearityCoeff H ![2, 0] = 0` under
totalized matrix inversion), and `orthCollinearityCoeff H ![0, 1] = 0`. -/
theorem exists_rankDeficient_borderedGram_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (c cOrth : Fin 2 → ℝ),
      (colGram H).det = 0 ∧
      ¬ (colGram H).PosDef ∧
      orthSchurComplement H c = 0 ∧
      orthCollinearityCoeff H c = 1 ∧
      collinearityCoeff H c = 0 ∧
      orthCollinearityCoeff H cOrth = 0 := by
  have hH_eq : colGram sampleRankDefDesignMatrix = Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleRankDefDesignMatrix]
  have hdet : (colGram sampleRankDefDesignMatrix).det = 0 := by
    rw [hH_eq, Matrix.det_fin_two]
    norm_num
  have hnot_pd : ¬ (colGram sampleRankDefDesignMatrix).PosDef := fun h ↦ by
    have hpos := h.det_pos
    linarith
  have hc_col :
      sampleRankDefColVec = (2 : ℝ) • (fun i : Fin 2 ↦ sampleRankDefDesignMatrix i 0) := by
    ext i
    fin_cases i <;> simp [sampleRankDefColVec, sampleRankDefDesignMatrix]
  have hcol0_ne : (fun i : Fin 2 ↦ sampleRankDefDesignMatrix i 0) ≠ 0 := by
    intro h0
    have h00 : sampleRankDefDesignMatrix 0 0 = 0 := congrFun h0 0
    simp [sampleRankDefDesignMatrix] at h00
  have hS : orthSchurComplement sampleRankDefDesignMatrix sampleRankDefColVec = 0 := by
    have hcol_eq :
        sampleRankDefColVec = sampleRankDefDesignMatrix *ᵥ ![2, 0] := by
      ext i
      fin_cases i <;>
        simp [sampleRankDefColVec, sampleRankDefDesignMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    rw [hcol_eq]
    exact orthSchurComplement_mulVec_eq_zero sampleRankDefDesignMatrix ![2, 0]
  have hζ : orthCollinearityCoeff sampleRankDefDesignMatrix sampleRankDefColVec = 1 := by
    rw [hc_col]
    exact orthCollinearityCoeff_smul_col_eq_one sampleRankDefDesignMatrix 0 hcol0_ne two_ne_zero
  have hζ_gram : collinearityCoeff sampleRankDefDesignMatrix sampleRankDefColVec = 0 := by
    have hnot_unit : ¬ IsUnit (colGram sampleRankDefDesignMatrix) := fun hu ↦ by
      have hdet_u := (Matrix.isUnit_iff_isUnit_det _).mp hu
      rw [hdet, isUnit_zero_iff] at hdet_u
      exact one_ne_zero hdet_u.symm
    have hinv : (colGram sampleRankDefDesignMatrix)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hnot_unit]
    rw [collinearityCoeff_def, lsCoeffs_def, hinv, Matrix.zero_mulVec, dotProduct_zero, zero_div]
  have hHc_orth : sampleRankDefDesignMatrixᵀ *ᵥ sampleRankDefOrthVec = 0 := by
    ext i
    fin_cases i <;>
      simp [sampleRankDefDesignMatrix, sampleRankDefOrthVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hζ_orth : orthCollinearityCoeff sampleRankDefDesignMatrix sampleRankDefOrthVec = 0 := by
    rw [orthCollinearityCoeff_def, hHc_orth, zero_dotProduct, zero_div]
  exact ⟨sampleRankDefDesignMatrix, sampleRankDefColVec, sampleRankDefOrthVec,
    hdet, hnot_pd, hS, hζ, hζ_gram, hζ_orth⟩

end RankDeficientWitness

end Matrix
