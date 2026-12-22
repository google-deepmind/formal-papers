module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthogonal Projection Matrices, Nuclear-Norm Contraction, and Burer–Monteiro Duality

Orthogonal projection matrices `Matrix.IsOrthogonalProjMatrix` and subspace orthogonal projectors
`Submodule.orthProjMatrix` on real Euclidean space `EuclideanSpace ℝ n`, together with:
1. Algebraic, positive-semidefiniteness, diagonal, Euclidean Pythagorean, spectral operator-norm,
   and matrix-rank properties of orthogonal projection matrices and subspace projectors.
2. Frobenius Pythagorean decomposition `‖W * P‖_F^2 + ‖W * (1 - P)‖_F^2 = ‖W‖_F^2`, Frobenius
   contraction `‖W * P‖_F ≤ ‖W‖_F`, and equality rigidity `‖W * P‖_F = ‖W‖_F ↔ W * P = W`.
3. Nuclear-norm contraction `nuclearNorm (W * P) ≤ nuclearNorm W` and equality rigidity
   `nuclearNorm (W * P) = nuclearNorm W ↔ W * P = W` via polar-factor trace duality and strictly
   positive compact singular value decompositions.
4. Rank-constrained Burer–Monteiro factorization duality: upper bound
   `(L * Rᵀ).rank ≤ Fintype.card r`, emptiness below `W.rank`, and exact `IsLeast` / `sInf`
   attainment of `nuclearNorm W` over `L * Rᵀ = W` with `L : Matrix m (Fin r) ℝ` and
   `R : Matrix n (Fin r) ℝ` for every `r ≥ W.rank`.
5. Concrete `Fin 2` witnesses demonstrating strict Frobenius and nuclear-norm contraction on a
   rank-`2` matrix projected onto a one-dimensional subspace, and exact equality on a tilted
   one-dimensional row space.

## Main declarations

- **Orthogonal projection matrices & subspace projectors**:
  `Matrix.IsOrthogonalProjMatrix`, `Matrix.isOrthogonalProjMatrix_def`,
  `Matrix.isOrthogonalProjMatrix_iff`, `Matrix.IsOrthogonalProjMatrix.transpose_eq`,
  `Matrix.IsOrthogonalProjMatrix.mul_self`, `Matrix.IsOrthogonalProjMatrix.transpose_mul_self`,
  `Matrix.IsOrthogonalProjMatrix.mul_transpose_self`, `Matrix.IsOrthogonalProjMatrix.isSymm`,
  `Matrix.IsOrthogonalProjMatrix.isIdempotentElem`, `Matrix.isOrthogonalProjMatrix_zero`,
  `Matrix.isOrthogonalProjMatrix_one`, `Matrix.IsOrthogonalProjMatrix.one_sub`,
  `Matrix.isOrthogonalProjMatrix_one_sub_iff`, `Matrix.IsOrthogonalProjMatrix.mul_one_sub`,
  `Matrix.IsOrthogonalProjMatrix.one_sub_mul`, `Matrix.IsOrthogonalProjMatrix.posSemidef`,
  `Matrix.IsOrthogonalProjMatrix.diag_nonneg`, `Matrix.IsOrthogonalProjMatrix.diag_le_one`,
  `Matrix.IsOrthogonalProjMatrix.inner_toEuclideanLin_one_sub`,
  `Matrix.IsOrthogonalProjMatrix.norm_toEuclideanLin_sq_add`,
  `Matrix.IsOrthogonalProjMatrix.norm_toEuclideanLin_le`,
  `Matrix.IsOrthogonalProjMatrix.transpose_mul_diag_eq_one_sub_norm_sq`,
  `Matrix.l2_opNorm_le_one_of_isOrthogonalProjMatrix`,
  `Submodule.orthProjMatrix`, `Submodule.orthProjMatrix_def`, `Submodule.orthProjMatrix_apply`,
  `Submodule.orthProjMatrix_eq_inner`, `Submodule.toEuclideanLin_orthProjMatrix`,
  `Submodule.orthProjMatrix_mulVec`, `Submodule.isOrthogonalProjMatrix_orthProjMatrix`,
  `Submodule.orthProjMatrix_mulVec_of_mem`, `Submodule.rank_orthProjMatrix_eq_finrank`,
  `Submodule.rank_orthProjMatrix_le_finrank`, `Submodule.rank_orthProjMatrix_span_le_card`,
  `Matrix.rank_mul_orthProjMatrix_le_finrank`, `Matrix.rank_mul_orthProjMatrix_span_le_card`,
  `Matrix.mul_orthProjMatrix_mulVec_of_mem`, `Matrix.mul_orthProjMatrix_span_mulVec`,
  `Matrix.mul_orthProjMatrix_eq_self_iff_rows_mem`,
  `Matrix.transpose_mul_orthProjMatrix_span_cols`.
- **Frobenius & nuclear-norm contraction and equality rigidity**:
  `Matrix.frobenius_norm_mul_orthProj_sq_add`, `Matrix.frobenius_norm_mul_orthProj_le`,
  `Matrix.frobenius_norm_mul_orthProj_eq_iff`, `Matrix.frobenius_norm_orthProj_mul_sq_add`,
  `Matrix.frobenius_norm_orthProj_mul_le`, `Matrix.frobenius_norm_orthProj_mul_eq_iff`,
  `Matrix.nuclearNorm_mul_orthProj_le`, `Matrix.nuclearNorm_mul_orthProj_eq_iff`,
  `Matrix.nuclearNorm_orthProj_mul_le`, `Matrix.nuclearNorm_orthProj_mul_eq_iff`.
- **Rank-constrained Burer–Monteiro factorization duality**:
  `Matrix.rank_mul_transpose_le`, `Matrix.half_frobenius_sq_add_set_eq_empty_of_lt_rank`,
  `Matrix.isLeast_half_frobenius_sq_add_of_rank_le`,
  `Matrix.nuclearNorm_eq_sInf_half_frobenius_sq_add_of_rank_le`,
  `Matrix.isLeast_half_frobenius_sq_add`, `Matrix.nuclearNorm_eq_sInf_half_frobenius_sq_add`.
- **Concrete `Fin 2` witnesses**:
  `Matrix.strict_contraction_orthProj_fin_two`, `Matrix.eq_orthProj_of_rows_mem_fin_two`.

## References

* Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, Samet Oymak, *Transformers as
  Support Vector Machines*, arXiv:2308.16898 (2023) (source licensed under CC BY 4.0).
-/

open scoped Matrix InnerProductSpace

/-! ### Private Helpers -/

section Helpers

private lemma sq_norm_toLp_eq_dot {p : Type*} [Fintype p] (w : p → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma toEuclideanLin_mul_apply {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

private lemma norm_col_eq_one_of_transpose_mul_self
    {p r : Type*} [Fintype p] [DecidableEq r] {U : Matrix p r ℝ} (hU : Uᵀ * U = 1) (k : r) :
    ‖WithLp.toLp 2 (fun i : p ↦ U i k)‖ = 1 := by
  have hkk := congrFun (congrFun hU k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [sq_norm_toLp_eq_dot, one_pow]; exact hkk)

private lemma trace_transpose_mul_svd_eq_sum {p q r : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype r] [DecidableEq r]
    (G : Matrix p q ℝ) (U : Matrix p r ℝ) (V : Matrix q r ℝ) (σ : r → ℝ) :
    (Gᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace =
      ∑ k : r, σ k * ⟪WithLp.toLp 2 (fun i : p ↦ U i k),
        G.toEuclideanLin (WithLp.toLp 2 (fun j : q ↦ V j k))⟫_ℝ := by
  have hentry (k : r) : ⟪WithLp.toLp 2 (fun i : p ↦ U i k),
      G.toEuclideanLin (WithLp.toLp 2 (fun j : q ↦ V j k))⟫_ℝ = (Vᵀ * Gᵀ * U) k k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (Gᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace
      = (Gᵀ * U * Matrix.diagonal σ * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * (Gᵀ * U * Matrix.diagonal σ)).trace := Matrix.trace_mul_comm _ _
    _ = (Vᵀ * Gᵀ * U * Matrix.diagonal σ).trace := by simp only [Matrix.mul_assoc]
    _ = ∑ k : r, (Vᵀ * Gᵀ * U) k k * σ k := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [hentry k, mul_comm]

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (x : EuclideanSpace ℝ q) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm x

end Helpers

public section

/-! ### 1. Orthogonal Projection Matrices and Subspace Projectors -/

namespace Matrix

section OrthProjDef

variable {n : Type*} [Fintype n]

/-- A real square matrix `P : Matrix n n ℝ` is an **orthogonal projection matrix** if it is
symmetric (`Pᵀ = P`) and idempotent (`P * P = P`). -/
@[expose]
def IsOrthogonalProjMatrix (P : Matrix n n ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P

/-- Definitional expansion of `Matrix.IsOrthogonalProjMatrix`. -/
theorem isOrthogonalProjMatrix_def (P : Matrix n n ℝ) :
    IsOrthogonalProjMatrix P ↔ Pᵀ = P ∧ P * P = P := Iff.rfl

/-- Characterization of `Matrix.IsOrthogonalProjMatrix` as symmetry and idempotence. -/
@[simp, grind =]
theorem isOrthogonalProjMatrix_iff (P : Matrix n n ℝ) :
    IsOrthogonalProjMatrix P ↔ Pᵀ = P ∧ P * P = P := Iff.rfl

/-- Symmetry `Pᵀ = P` of an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.transpose_eq {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    Pᵀ = P := hP.1

/-- Idempotence `P * P = P` of an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.mul_self {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    P * P = P := hP.2

/-- `Pᵀ * P = P` for an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.transpose_mul_self {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : Pᵀ * P = P := by
  rw [hP.1, hP.2]

/-- `P * Pᵀ = P` for an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.mul_transpose_self {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : P * Pᵀ = P := by
  rw [hP.1, hP.2]

/-- `Matrix.IsSymm` for an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.isSymm {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    P.IsSymm := hP.1

/-- `IsIdempotentElem` for an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.isIdempotentElem {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : IsIdempotentElem P := hP.2

/-- The zero matrix is an orthogonal projection matrix. -/
theorem isOrthogonalProjMatrix_zero : IsOrthogonalProjMatrix (0 : Matrix n n ℝ) :=
  ⟨Matrix.transpose_zero, Matrix.zero_mul 0⟩

/-- The identity matrix is an orthogonal projection matrix. -/
theorem isOrthogonalProjMatrix_one [DecidableEq n] : IsOrthogonalProjMatrix (1 : Matrix n n ℝ) :=
  ⟨Matrix.transpose_one, Matrix.one_mul 1⟩

/-- If `P` is an orthogonal projection matrix, then its complement `1 - P` is also an orthogonal
projection matrix. -/
theorem IsOrthogonalProjMatrix.one_sub [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : IsOrthogonalProjMatrix (1 - P) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hP.1]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.2]
    abel

/-- `1 - P` is an orthogonal projection matrix if and only if `P` is. -/
theorem isOrthogonalProjMatrix_one_sub_iff [DecidableEq n] (P : Matrix n n ℝ) :
    IsOrthogonalProjMatrix (1 - P) ↔ IsOrthogonalProjMatrix P :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.one_sub, fun h ↦ h.one_sub⟩

/-- Orthogonality `P * (1 - P) = 0` for an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.mul_one_sub [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : P * (1 - P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]

/-- Orthogonality `(1 - P) * P = 0` for an orthogonal projection matrix. -/
theorem IsOrthogonalProjMatrix.one_sub_mul [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : (1 - P) * P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self]

/-- Every orthogonal projection matrix is positive semidefinite. -/
theorem IsOrthogonalProjMatrix.posSemidef {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : P.PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hP.1, fun x ↦ ?_⟩
  rw [star_trivial, ← hP.transpose_mul_self, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Every diagonal entry of an orthogonal projection matrix is nonnegative. -/
theorem IsOrthogonalProjMatrix.diag_nonneg {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) (i : n) : 0 ≤ P i i := by
  have hii := congrFun (congrFun hP.transpose_mul_self i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hii
  rw [← hii]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (P k i)

/-- Every diagonal entry of an orthogonal projection matrix is at most `1`. -/
theorem IsOrthogonalProjMatrix.diag_le_one {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) (i : n) : P i i ≤ 1 := by
  classical
  have h := hP.one_sub.diag_nonneg i
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
  linarith

/-- Complementary projections `P` and `1 - P` map vectors to orthogonal images in
`EuclideanSpace ℝ n`. -/
theorem IsOrthogonalProjMatrix.inner_toEuclideanLin_one_sub [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) (x y : EuclideanSpace ℝ n) :
    ⟪P.toEuclideanLin x, (1 - P).toEuclideanLin y⟫_ℝ = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hP.1, ← toEuclideanLin_mul_apply,
    hP.mul_one_sub, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- Euclidean Pythagorean decomposition `‖P x‖^2 + ‖(1 - P) x‖^2 = ‖x‖^2` for an orthogonal
projection matrix `P`. -/
theorem IsOrthogonalProjMatrix.norm_toEuclideanLin_sq_add [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) (x : EuclideanSpace ℝ n) :
    ‖P.toEuclideanLin x‖ ^ 2 + ‖(1 - P).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : P.toEuclideanLin x + (1 - P).toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
    exact LinearMap.congr_fun (Matrix.toLpLin_one 2) x
  conv_rhs => rw [← hsum]
  rw [norm_add_sq_real, hP.inner_toEuclideanLin_one_sub x x]
  ring

/-- An orthogonal projection matrix is nonexpansive on `EuclideanSpace ℝ n`: `‖P x‖ ≤ ‖x‖`. -/
theorem IsOrthogonalProjMatrix.norm_toEuclideanLin_le [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) (x : EuclideanSpace ℝ n) :
    ‖P.toEuclideanLin x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq
    (by nlinarith [hP.norm_toEuclideanLin_sq_add x, sq_nonneg ‖(1 - P).toEuclideanLin x‖])
    (norm_nonneg x)

/-- Diagonal entry formula `(Vᵀ * P * V) i i = 1 - ‖(1 - P) v_i‖^2` for any matrix `V` with
orthonormal columns (`Vᵀ * V = 1`). -/
theorem IsOrthogonalProjMatrix.transpose_mul_diag_eq_one_sub_norm_sq [DecidableEq n]
    {r : Type*} [DecidableEq r] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) (i : r) :
    (Vᵀ * P * V) i i =
      1 - ‖(1 - P).toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ V j i))‖ ^ 2 := by
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j : n ↦ V j i)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_col_eq_one_of_transpose_mul_self hV i, one_pow]
  have hPv_sq : ‖P.toEuclideanLin v‖ ^ 2 = (Vᵀ * P * V) i i := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply,
      hP.transpose_mul_self]
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  linarith [hP.norm_toEuclideanLin_sq_add v]

open scoped Matrix.Norms.L2Operator in
/-- Every orthogonal projection matrix has Euclidean (`ℓ²`) operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_isOrthogonalProjMatrix [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsOrthogonalProjMatrix P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1, hP.2] at h
  nlinarith [norm_nonneg P]

end OrthProjDef

end Matrix

namespace Submodule

section OrthProjMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **orthogonal projection matrix** associated with a subspace `S` of `EuclideanSpace ℝ n`,
defined as the matrix representation of `S.starProjection.toLinearMap` in the standard orthonormal
basis `EuclideanSpace.basisFun n ℝ`. -/
@[expose]
noncomputable def orthProjMatrix (S : Submodule ℝ (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
    (EuclideanSpace.basisFun n ℝ).toBasis S.starProjection.toLinearMap

/-- Definitional expansion of `Submodule.orthProjMatrix`. -/
theorem orthProjMatrix_def (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    S.orthProjMatrix = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun n ℝ).toBasis S.starProjection.toLinearMap := rfl

/-- Entrywise coordinate formula for `Submodule.orthProjMatrix`. -/
theorem orthProjMatrix_apply (S : Submodule ℝ (EuclideanSpace ℝ n)) (i j : n) :
    S.orthProjMatrix i j = (S.starProjection (EuclideanSpace.basisFun n ℝ j)) i := by
  simp only [orthProjMatrix_def, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]

/-- Entrywise inner-product formula for `Submodule.orthProjMatrix`. -/
theorem orthProjMatrix_eq_inner (S : Submodule ℝ (EuclideanSpace ℝ n)) (i j : n) :
    S.orthProjMatrix i j =
      ⟪EuclideanSpace.basisFun n ℝ i, S.starProjection (EuclideanSpace.basisFun n ℝ j)⟫_ℝ := by
  rw [orthProjMatrix_apply, EuclideanSpace.basisFun_inner]

/-- `S.orthProjMatrix.toEuclideanLin` coincides with `S.starProjection.toLinearMap`. -/
theorem toEuclideanLin_orthProjMatrix (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    S.orthProjMatrix.toEuclideanLin = S.starProjection.toLinearMap := by
  rw [orthProjMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

/-- Matrix-vector multiplication by `S.orthProjMatrix` computes `S.starProjection`. -/
theorem orthProjMatrix_mulVec (S : Submodule ℝ (EuclideanSpace ℝ n))
    (x : EuclideanSpace ℝ n) :
    S.orthProjMatrix *ᵥ x.ofLp = (S.starProjection x).ofLp := by
  have h := LinearMap.congr_fun S.toEuclideanLin_orthProjMatrix x
  exact congrArg WithLp.ofLp h

/-- The matrix `S.orthProjMatrix` of any subspace `S` is an orthogonal projection matrix. -/
theorem isOrthogonalProjMatrix_orthProjMatrix (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    Matrix.IsOrthogonalProjMatrix S.orthProjMatrix := by
  refine ⟨?_, ?_⟩
  · have hadj : S.starProjection.toLinearMap = S.starProjection.toLinearMap.adjoint := by
      rw [LinearMap.eq_adjoint_iff]
      intro x y
      have hsa : S.starProjection.adjoint = S.starProjection :=
        (isStarProjection_starProjection (U := S)).isSelfAdjoint
      simpa only [ContinuousLinearMap.coe_coe, hsa] using
        (ContinuousLinearMap.adjoint_inner_right S.starProjection x y).symm
    have hmat := LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun n ℝ)
      (EuclideanSpace.basisFun n ℝ) S.starProjection.toLinearMap
    rw [← hadj, Matrix.conjTranspose_eq_transpose_of_trivial] at hmat
    exact hmat.symm
  · have hid : S.starProjection.toLinearMap * S.starProjection.toLinearMap =
        S.starProjection.toLinearMap :=
      LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)
    rw [orthProjMatrix_def, ← LinearMap.toMatrix_mul, hid]

/-- `S.orthProjMatrix` fixes the coordinates of every vector `z ∈ S`. -/
theorem orthProjMatrix_mulVec_of_mem (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    ∀ z ∈ S, S.orthProjMatrix *ᵥ z.ofLp = z.ofLp := by
  intro z hz
  rw [S.orthProjMatrix_mulVec, Submodule.starProjection_eq_self_iff.mpr hz]

/-- The matrix rank of `S.orthProjMatrix` equals `Module.finrank ℝ S`. -/
theorem rank_orthProjMatrix_eq_finrank (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    S.orthProjMatrix.rank = Module.finrank ℝ S := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, S.toEuclideanLin_orthProjMatrix]
  have hr : (S.starProjection.toLinearMap).range = S := Submodule.range_starProjection S
  rw [hr]

/-- The matrix rank of `S.orthProjMatrix` is at most `Module.finrank ℝ S`. -/
theorem rank_orthProjMatrix_le_finrank (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    S.orthProjMatrix.rank ≤ Module.finrank ℝ S :=
  S.rank_orthProjMatrix_eq_finrank.le

/-- The orthogonal projection matrix onto the span of `z : ι → EuclideanSpace ℝ n` has rank at
most `Fintype.card ι`. -/
theorem rank_orthProjMatrix_span_le_card {ι : Type*} [Fintype ι]
    (z : ι → EuclideanSpace ℝ n) :
    (Submodule.span ℝ (Set.range z)).orthProjMatrix.rank ≤ Fintype.card ι := by
  classical
  refine (Submodule.rank_orthProjMatrix_le_finrank _).trans ?_
  exact (finrank_span_le_card _).trans
    (by convert Fintype.card_range_le z; rw [Set.toFinset_card])

end OrthProjMatrix

end Submodule

namespace Matrix

section OrthProjCorollaries

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Right multiplication by `S.orthProjMatrix` yields a matrix of rank at most
`Module.finrank ℝ S`. -/
theorem rank_mul_orthProjMatrix_le_finrank (W : Matrix m n ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    (W * S.orthProjMatrix).rank ≤ Module.finrank ℝ S :=
  (W.rank_mul_le_right S.orthProjMatrix).trans S.rank_orthProjMatrix_le_finrank

/-- Right multiplication by the orthogonal projector onto `span (Set.range z)` yields a matrix of
rank at most `Fintype.card ι`. -/
theorem rank_mul_orthProjMatrix_span_le_card {ι : Type*} [Fintype ι]
    (W : Matrix m n ℝ) (z : ι → EuclideanSpace ℝ n) :
    (W * (Submodule.span ℝ (Set.range z)).orthProjMatrix).rank ≤ Fintype.card ι :=
  (W.rank_mul_le_right _).trans (Submodule.rank_orthProjMatrix_span_le_card z)

/-- `W * S.orthProjMatrix` agrees with `W` on every vector `z ∈ S`. -/
theorem mul_orthProjMatrix_mulVec_of_mem (W : Matrix m n ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ n)) {z : EuclideanSpace ℝ n} (hz : z ∈ S) :
    (W * S.orthProjMatrix) *ᵥ z.ofLp = W *ᵥ z.ofLp := by
  rw [← Matrix.mulVec_mulVec, S.orthProjMatrix_mulVec_of_mem z hz]

/-- `W * (Submodule.span ℝ (Set.range z)).orthProjMatrix` agrees with `W` on every generator
`z i`. -/
theorem mul_orthProjMatrix_span_mulVec {ι : Type*}
    (W : Matrix m n ℝ) (z : ι → EuclideanSpace ℝ n) (i : ι) :
    (W * (Submodule.span ℝ (Set.range z)).orthProjMatrix) *ᵥ (z i).ofLp = W *ᵥ (z i).ofLp :=
  mul_orthProjMatrix_mulVec_of_mem W _ (Submodule.subset_span (Set.mem_range_self i))

/-- Right multiplication by `S.orthProjMatrix` fixes `W` if and only if every row of `W` lies in
`S`. -/
theorem mul_orthProjMatrix_eq_self_iff_rows_mem (W : Matrix m n ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    W * S.orthProjMatrix = W ↔ ∀ i : m, WithLp.toLp 2 (W i) ∈ S := by
  have hrow (i : m) (j : n) :
      (W * S.orthProjMatrix) i j = (S.starProjection (WithLp.toLp 2 (W i))) j := by
    have hsymm : S.orthProjMatrixᵀ = S.orthProjMatrix :=
      S.isOrthogonalProjMatrix_orthProjMatrix.1
    have hmul :
        (W * S.orthProjMatrix) i j = (S.orthProjMatrix *ᵥ (WithLp.toLp 2 (W i)).ofLp) j := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, ← Matrix.transpose_apply S.orthProjMatrix j k, hsymm]
    rw [hmul, S.orthProjMatrix_mulVec]
  constructor
  · intro hW i
    rw [← Submodule.starProjection_eq_self_iff]
    ext j
    rw [← hrow i j]
    exact congrFun (congrFun hW i) j
  · intro hrows
    ext i j
    rw [hrow i j, Submodule.starProjection_eq_self_iff.mpr (hrows i)]

/-- Right multiplication by the orthogonal projector onto the column span of `R` fixes `Rᵀ`. -/
theorem transpose_mul_orthProjMatrix_span_cols {ι : Type*} (R : Matrix n ι ℝ) :
    Rᵀ * (Submodule.span ℝ
      (Set.range fun k : ι ↦ WithLp.toLp 2 (fun j : n ↦ R j k))).orthProjMatrix = Rᵀ := by
  rw [mul_orthProjMatrix_eq_self_iff_rows_mem]
  intro k
  exact Submodule.subset_span ⟨k, rfl⟩

end OrthProjCorollaries

/-! ### 2. Frobenius & Nuclear-Norm Contraction and Equality Rigidity -/

section NormContraction

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_orthProj_sq_eq_trace
    {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : IsOrthogonalProjMatrix Q) :
    ‖W * Q‖ ^ 2 = (W * Q * Wᵀ).trace := by
  classical
  rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_eq_trace_mul_transpose,
    Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc W Q Qᵀ, hQ.mul_transpose_self]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius Pythagorean identity under orthogonal projection**:
`‖W * P‖_F^2 + ‖W * (1 - P)‖_F^2 = ‖W‖_F^2`. -/
theorem frobenius_norm_mul_orthProj_sq_add
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    ‖W * P‖ ^ 2 + ‖W * (1 - P)‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [frobenius_norm_mul_orthProj_sq_eq_trace W hP,
    frobenius_norm_mul_orthProj_sq_eq_trace W hP.one_sub, ← Matrix.trace_add,
    ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one,
    ← frobeniusBilin_eq_trace_mul_transpose, frobeniusBilin_self_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius contraction under orthogonal projection**: `‖W * P‖_F ≤ ‖W‖_F`. -/
theorem frobenius_norm_mul_orthProj_le
    {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    ‖W * P‖ ≤ ‖W‖ := by
  classical
  exact le_of_sq_le_sq
    (by nlinarith [frobenius_norm_mul_orthProj_sq_add W hP, sq_nonneg ‖W * (1 - P)‖])
    (norm_nonneg W)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius equality rigidity under orthogonal projection**: `‖W * P‖_F = ‖W‖_F ↔ W * P = W`. -/
theorem frobenius_norm_mul_orthProj_eq_iff
    {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    ‖W * P‖ = ‖W‖ ↔ W * P = W := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : ‖W * (1 - P)‖ ^ 2 = 0 := by
    have hpyth := frobenius_norm_mul_orthProj_sq_add W hP
    rw [h] at hpyth
    linarith
  have hzero : W * (1 - P) = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (W * (1 - P))])
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  exact hzero.symm

open scoped Matrix.Norms.Frobenius in
/-- Left-multiplication Frobenius Pythagorean identity:
`‖P * W‖_F^2 + ‖(1 - P) * W‖_F^2 = ‖W‖_F^2`. -/
theorem frobenius_norm_orthProj_mul_sq_add
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjMatrix P) (W : Matrix m n ℝ) :
    ‖P * W‖ ^ 2 + ‖(1 - P) * W‖ ^ 2 = ‖W‖ ^ 2 := by
  have h1 : ‖P * W‖ = ‖Wᵀ * P‖ := by
    rw [← Matrix.frobenius_norm_transpose (P * W), Matrix.transpose_mul, hP.1]
  have h2 : ‖(1 - P) * W‖ = ‖Wᵀ * (1 - P)‖ := by
    rw [← Matrix.frobenius_norm_transpose ((1 - P) * W), Matrix.transpose_mul, hP.one_sub.1]
  rw [h1, h2, ← Matrix.frobenius_norm_transpose W]
  exact frobenius_norm_mul_orthProj_sq_add Wᵀ hP

open scoped Matrix.Norms.Frobenius in
/-- Left-multiplication Frobenius contraction: `‖P * W‖_F ≤ ‖W‖_F`. -/
theorem frobenius_norm_orthProj_mul_le
    {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjMatrix P) (W : Matrix m n ℝ) :
    ‖P * W‖ ≤ ‖W‖ := by
  classical
  exact le_of_sq_le_sq
    (by nlinarith [frobenius_norm_orthProj_mul_sq_add hP W, sq_nonneg ‖(1 - P) * W‖])
    (norm_nonneg W)

open scoped Matrix.Norms.Frobenius in
/-- Left-multiplication Frobenius equality rigidity: `‖P * W‖_F = ‖W‖_F ↔ P * W = W`. -/
theorem frobenius_norm_orthProj_mul_eq_iff
    {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjMatrix P) (W : Matrix m n ℝ) :
    ‖P * W‖ = ‖W‖ ↔ P * W = W := by
  classical
  have h1 : ‖P * W‖ = ‖Wᵀ * P‖ := by
    rw [← Matrix.frobenius_norm_transpose (P * W), Matrix.transpose_mul, hP.1]
  rw [h1, ← Matrix.frobenius_norm_transpose W, frobenius_norm_mul_orthProj_eq_iff Wᵀ hP]
  refine ⟨fun h ↦ ?_, fun h ↦ by conv_rhs => rw [← h]; rw [Matrix.transpose_mul, hP.1]⟩
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul, hP.1, Matrix.transpose_transpose] using ht

/-- **Nuclear-norm contraction under orthogonal projection**: for any orthogonal projection
matrix `P`, `nuclearNorm (W * P) ≤ nuclearNorm W`. -/
theorem nuclearNorm_mul_orthProj_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    nuclearNorm (W * P) ≤ nuclearNorm W := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨G, hG_norm, hG_tr⟩ := exists_polar_factor_trace_eq (W * P)
  open scoped Matrix.Norms.L2Operator in
  have hGP_norm : ‖G * P‖ ≤ 1 := by
    calc ‖G * P‖ ≤ ‖G‖ * ‖P‖ := Matrix.l2_opNorm_mul G P
      _ ≤ 1 * ‖P‖ := mul_le_mul_of_nonneg_right hG_norm (norm_nonneg P)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_le_one_of_isOrthogonalProjMatrix hP)
          zero_le_one
      _ = 1 := one_mul 1
  have htr : ((G * P)ᵀ * W).trace = nuclearNorm (W * P) := by
    calc ((G * P)ᵀ * W).trace
        = (P * Gᵀ * W).trace := by rw [Matrix.transpose_mul, hP.1]
      _ = (W * (P * Gᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((W * P) * Gᵀ).trace := by rw [Matrix.mul_assoc]
      _ = (Gᵀ * (W * P)).trace := Matrix.trace_mul_comm _ _
      _ = nuclearNorm (W * P) := hG_tr
  calc nuclearNorm (W * P)
      = ((G * P)ᵀ * W).trace := htr.symm
    _ ≤ |((G * P)ᵀ * W).trace| := le_abs_self _
    _ ≤ ‖G * P‖ * nuclearNorm W := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (G * P) W
    _ ≤ 1 * nuclearNorm W := mul_le_mul_of_nonneg_right hGP_norm (nuclearNorm_nonneg W)
    _ = nuclearNorm W := one_mul _

/-- **Nuclear-norm equality rigidity under orthogonal projection**: for any orthogonal projection
matrix `P`, `nuclearNorm (W * P) = nuclearNorm W ↔ W * P = W`. -/
theorem nuclearNorm_mul_orthProj_eq_iff
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsOrthogonalProjMatrix P) :
    nuclearNorm (W * P) = nuclearNorm W ↔ W * P = W := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨G, hG_norm, hG_tr⟩ := exists_polar_factor_trace_eq (W * P)
  obtain ⟨U, V, σ, hU, hV, hσ, hW⟩ := exists_compactSVD_pos W
  have hGP_tr : ((G * P)ᵀ * W).trace = nuclearNorm W := by
    calc ((G * P)ᵀ * W).trace
        = (P * Gᵀ * W).trace := by rw [Matrix.transpose_mul, hP.1]
      _ = (W * (P * Gᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((W * P) * Gᵀ).trace := by rw [Matrix.mul_assoc]
      _ = (Gᵀ * (W * P)).trace := Matrix.trace_mul_comm _ _
      _ = nuclearNorm (W * P) := hG_tr
      _ = nuclearNorm W := heq
  have hsum_tr : ((G * P)ᵀ * W).trace =
      ∑ k : Fin W.rank, σ k * ⟪WithLp.toLp 2 (fun i : m ↦ U i k),
        (G * P).toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ V j k))⟫_ℝ := by
    conv_lhs => rw [hW]
    exact trace_transpose_mul_svd_eq_sum (G * P) U V σ
  have hnn : nuclearNorm W = ∑ k : Fin W.rank, σ k := by
    conv_lhs => rw [hW]
    exact nuclearNorm_of_svd hU hV (fun k ↦ (hσ k).le)
  let ucol : Fin W.rank → EuclideanSpace ℝ m := fun k ↦ WithLp.toLp 2 (fun i : m ↦ U i k)
  let vcol : Fin W.rank → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (fun j : n ↦ V j k)
  have hinner_le (k : Fin W.rank) : ⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [norm_col_eq_one_of_transpose_mul_self hU k, one_mul, toEuclideanLin_mul_apply]
    refine (norm_toEuclideanLin_le_opNorm G (P.toEuclideanLin (vcol k))).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hG_norm).trans ?_
    exact (hP.norm_toEuclideanLin_le (vcol k)).trans_eq
      (norm_col_eq_one_of_transpose_mul_self hV k)
  have hsum_zero :
      ∑ k : Fin W.rank, σ k * (1 - ⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ) = 0 := by
    have hsplit : ∑ k : Fin W.rank, σ k * (1 - ⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ) =
        (∑ k : Fin W.rank, σ k) -
          ∑ k : Fin W.rank, σ k * ⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hGP_tr, hsum_tr, hnn, hsplit]
  have hPv_eq (k : Fin W.rank) : P.toEuclideanLin (vcol k) = vcol k := by
    have hk_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hσ j).le (sub_nonneg.mpr (hinner_le j))).mp hsum_zero k (Finset.mem_univ k)
    have hinner_eq : ⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ = 1 := by
      linarith [(mul_eq_zero.mp hk_zero).resolve_left (hσ k).ne']
    have hPv_ge : 1 ≤ ‖P.toEuclideanLin (vcol k)‖ := by
      open scoped Matrix.Norms.L2Operator in
      calc (1 : ℝ) = ⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ := hinner_eq.symm
        _ ≤ |⟪ucol k, (G * P).toEuclideanLin (vcol k)⟫_ℝ| := le_abs_self _
        _ ≤ ‖ucol k‖ * ‖(G * P).toEuclideanLin (vcol k)‖ := abs_real_inner_le_norm _ _
        _ = ‖G.toEuclideanLin (P.toEuclideanLin (vcol k))‖ := by
              rw [norm_col_eq_one_of_transpose_mul_self hU k, one_mul, toEuclideanLin_mul_apply]
        _ ≤ ‖G‖ * ‖P.toEuclideanLin (vcol k)‖ := norm_toEuclideanLin_le_opNorm G _
        _ ≤ 1 * ‖P.toEuclideanLin (vcol k)‖ := mul_le_mul_of_nonneg_right hG_norm (norm_nonneg _)
        _ = ‖P.toEuclideanLin (vcol k)‖ := one_mul _
    have hPv_le : ‖P.toEuclideanLin (vcol k)‖ ≤ 1 :=
      (hP.norm_toEuclideanLin_le (vcol k)).trans_eq (norm_col_eq_one_of_transpose_mul_self hV k)
    have hPv_norm : ‖P.toEuclideanLin (vcol k)‖ = 1 := le_antisymm hPv_le hPv_ge
    have horth_sq : ‖(1 - P).toEuclideanLin (vcol k)‖ ^ 2 = 0 := by
      have hpyth := hP.norm_toEuclideanLin_sq_add (vcol k)
      rw [hPv_norm, norm_col_eq_one_of_transpose_mul_self hV k] at hpyth
      linarith
    have horth_zero : (1 - P).toEuclideanLin (vcol k) = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg ((1 - P).toEuclideanLin (vcol k))])
    rw [map_sub Matrix.toEuclideanLin 1 P, LinearMap.sub_apply,
      show (1 : Matrix n n ℝ).toEuclideanLin (vcol k) = vcol k from
        LinearMap.congr_fun (Matrix.toLpLin_one 2) (vcol k), sub_eq_zero] at horth_zero
    exact horth_zero.symm
  have hPV : P * V = V := by
    ext j k
    have hk := congrFun (congrArg WithLp.ofLp (hPv_eq k)) j
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_toLp,
      Matrix.mulVec, dotProduct, vcol, WithLp.ofLp_toLp, Matrix.mul_apply] using hk
  have hVtP : Vᵀ * P = Vᵀ := by
    have ht := congrArg Matrix.transpose hPV
    simpa only [Matrix.transpose_mul, hP.1] using ht
  calc W * P
      = U * Matrix.diagonal σ * Vᵀ * P := congrArg (· * P) hW
    _ = U * Matrix.diagonal σ * (Vᵀ * P) := Matrix.mul_assoc _ _ _
    _ = U * Matrix.diagonal σ * Vᵀ := by rw [hVtP]
    _ = W := hW.symm

/-- Left-multiplication nuclear-norm contraction: `nuclearNorm (P * W) ≤ nuclearNorm W`. -/
theorem nuclearNorm_orthProj_mul_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjMatrix P) (W : Matrix m n ℝ) :
    nuclearNorm (P * W) ≤ nuclearNorm W := by
  classical
  rw [← nuclearNorm_transpose (P * W), Matrix.transpose_mul, hP.1, ← nuclearNorm_transpose W]
  exact nuclearNorm_mul_orthProj_le Wᵀ hP

/-- Left-multiplication nuclear-norm equality rigidity:
`nuclearNorm (P * W) = nuclearNorm W ↔ P * W = W`. -/
theorem nuclearNorm_orthProj_mul_eq_iff
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjMatrix P) (W : Matrix m n ℝ) :
    nuclearNorm (P * W) = nuclearNorm W ↔ P * W = W := by
  classical
  rw [← nuclearNorm_transpose (P * W), Matrix.transpose_mul, hP.1, ← nuclearNorm_transpose W,
    nuclearNorm_mul_orthProj_eq_iff Wᵀ hP]
  refine ⟨fun h ↦ ?_, fun h ↦ by conv_rhs => rw [← h]; rw [Matrix.transpose_mul, hP.1]⟩
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul, hP.1, Matrix.transpose_transpose] using ht

end NormContraction

/-! ### 3. Rank-Constrained Burer–Monteiro Factorization Duality -/

section BurerMonteiroRank

/-- Any outer-product factorization `L * Rᵀ` with inner dimension `r` has rank at most
`Fintype.card r`. -/
theorem rank_mul_transpose_le {m n r : Type*} [Finite n] [Fintype r]
    (L : Matrix m r ℝ) (R : Matrix n r ℝ) :
    (L * Rᵀ).rank ≤ Fintype.card r :=
  (L.rank_mul_le_left Rᵀ).trans L.rank_le_card_width

open scoped Matrix.Norms.Frobenius in
/-- When `r < W.rank`, there is no rank-`r` factorization `L * Rᵀ = W`. -/
theorem half_frobenius_sq_add_set_eq_empty_of_lt_rank
    {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) {r : ℕ} (hr : r < W.rank) :
    {t : ℝ | ∃ (L : Matrix m (Fin r) ℝ) (R : Matrix n (Fin r) ℝ),
      L * Rᵀ = W ∧ t = (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2} = ∅ := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro L R hmul _
  have hle := rank_mul_transpose_le L R
  rw [hmul, Fintype.card_fin] at hle
  omega

open scoped Matrix.Norms.Frobenius in
/-- **Rank-constrained Burer–Monteiro attainment and duality**: for any `r ≥ W.rank`,
`nuclearNorm W` is the least value of `(‖L‖_F^2 + ‖R‖_F^2) / 2` over all rank-`r` factorizations
`L * Rᵀ = W` with `L : Matrix m (Fin r) ℝ` and `R : Matrix n (Fin r) ℝ`. -/
theorem isLeast_half_frobenius_sq_add_of_rank_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {r : ℕ} (hr : W.rank ≤ r) :
    IsLeast {t : ℝ | ∃ (L : Matrix m (Fin r) ℝ) (R : Matrix n (Fin r) ℝ),
      L * Rᵀ = W ∧ t = (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2} (nuclearNorm W) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, R, hmul, hnorm⟩ := exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm W hr
    exact ⟨L, R, hmul, hnorm.symm⟩
  · rintro _ ⟨L, R, hmul, rfl⟩
    exact nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hmul

open scoped Matrix.Norms.Frobenius in
/-- **Rank-constrained Burer–Monteiro variational formula**: for every `r ≥ W.rank`,
`nuclearNorm W = inf_{L * Rᵀ = W} (‖L‖_F^2 + ‖R‖_F^2) / 2` over `L : Matrix m (Fin r) ℝ` and
`R : Matrix n (Fin r) ℝ`. -/
theorem nuclearNorm_eq_sInf_half_frobenius_sq_add_of_rank_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {r : ℕ} (hr : W.rank ≤ r) :
    nuclearNorm W = sInf {t : ℝ | ∃ (L : Matrix m (Fin r) ℝ) (R : Matrix n (Fin r) ℝ),
      L * Rᵀ = W ∧ t = (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2} :=
  (isLeast_half_frobenius_sq_add_of_rank_le W hr).csInf_eq.symm

open scoped Matrix.Norms.Frobenius in
/-- **Unconstrained Burer–Monteiro attainment and duality**: `nuclearNorm W` is the least value of
`(‖L‖_F^2 + ‖R‖_F^2) / 2` over all `r : ℕ`, `L : Matrix m (Fin r) ℝ`, and
`R : Matrix n (Fin r) ℝ` satisfying `L * Rᵀ = W`. -/
theorem isLeast_half_frobenius_sq_add
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m n ℝ) :
    IsLeast {t : ℝ | ∃ (r : ℕ) (L : Matrix m (Fin r) ℝ) (R : Matrix n (Fin r) ℝ),
      L * Rᵀ = W ∧ t = (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2} (nuclearNorm W) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, R, hmul, hnorm⟩ :=
      exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm W (le_refl W.rank)
    exact ⟨W.rank, L, R, hmul, hnorm.symm⟩
  · rintro _ ⟨r, L, R, hmul, rfl⟩
    exact nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hmul

open scoped Matrix.Norms.Frobenius in
/-- **Unconstrained Burer–Monteiro variational formula**:
`nuclearNorm W = inf_{r, L * Rᵀ = W} (‖L‖_F^2 + ‖R‖_F^2) / 2`. -/
theorem nuclearNorm_eq_sInf_half_frobenius_sq_add
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m n ℝ) :
    nuclearNorm W = sInf {t : ℝ | ∃ (r : ℕ) (L : Matrix m (Fin r) ℝ) (R : Matrix n (Fin r) ℝ),
      L * Rᵀ = W ∧ t = (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2} :=
  (isLeast_half_frobenius_sq_add W).csInf_eq.symm

end BurerMonteiroRank

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- **Strict contraction witness on `Fin 2 × Fin 2`**: projecting the rank-`2` diagonal matrix
`W = Matrix.diagonal ![2, 3]` onto the one-dimensional coordinate subspace
`S = Submodule.span ℝ {EuclideanSpace.single 0 1}` yields `W.rank = 2`, `Module.finrank ℝ S = 1`,
`W * P ≠ W`, `nuclearNorm (W * P) = 2 < 5 = nuclearNorm W`, and `‖W * P‖_F < ‖W‖_F`. -/
theorem strict_contraction_orthProj_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    let P : Matrix (Fin 2) (Fin 2) ℝ := S.orthProjMatrix
    W.rank = 2 ∧ Module.finrank ℝ S = 1 ∧ IsOrthogonalProjMatrix P ∧ W * P ≠ W ∧
      nuclearNorm (W * P) = 2 ∧ nuclearNorm W = 5 ∧
      nuclearNorm (W * P) < nuclearNorm W ∧ ‖W * P‖ < ‖W‖ := by
  intro W S P
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have he0_ne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    simp at this
  have hW_rank : W.rank = 2 := by
    have hdet : W.det ≠ 0 := by simp [W, Matrix.det_diagonal, Fin.prod_univ_two]
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hS_dim : Module.finrank ℝ S = 1 := finrank_span_singleton he0_ne
  have hP_eq : P = Matrix.diagonal ![1, 0] := by
    ext i j
    dsimp only [P]
    rw [Submodule.orthProjMatrix_apply, Submodule.starProjection_unit_singleton ℝ he0_norm]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]
  have hWP : W * P = Matrix.diagonal ![2, 0] := by
    rw [hP_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply]
  have hWP_ne : W * P ≠ W := by
    intro h
    have := congrFun (congrFun h 1) 1
    rw [hWP] at this
    simp [W] at this
  have hnn_W : nuclearNorm W = 5 := by
    rw [nuclearNorm_diagonal]
    norm_num [Fin.sum_univ_two]
  have hnn_WP : nuclearNorm (W * P) = 2 := by
    rw [hWP, nuclearNorm_diagonal]
    norm_num [Fin.sum_univ_two]
  have hfrob_W : ‖W‖ ^ 2 = 13 := by
    rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply]
    norm_num [W, Fin.sum_univ_two]
  have hfrob_WP : ‖W * P‖ ^ 2 = 4 := by
    rw [hWP, ← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply]
    norm_num [Fin.sum_univ_two]
  have hfrob_lt : ‖W * P‖ < ‖W‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg W) (by linarith)
  exact ⟨hW_rank, hS_dim, S.isOrthogonalProjMatrix_orthProjMatrix, hWP_ne, hnn_WP, hnn_W,
    by linarith, hfrob_lt⟩

/-- **Row-space equality witness on `Fin 2 × Fin 2`**: for the tilted one-dimensional subspace
`S = Submodule.span ℝ {WithLp.toLp 2 ![3, 4]}` (`Module.finrank ℝ S = 1`, `P 0 1 ≠ 0`) and
`W = Matrix.vecMulVec ![3, 4] ![3, 4]`, every row of `W` lies in `S`, giving `W * P = W`,
`nuclearNorm (W * P) = nuclearNorm W = 25`, and `‖W * P‖_F = ‖W‖_F`. -/
theorem eq_orthProj_of_rows_mem_fin_two :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u}
    let P : Matrix (Fin 2) (Fin 2) ℝ := S.orthProjMatrix
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![3, 4] ![3, 4]
    W ≠ 0 ∧ Module.finrank ℝ S = 1 ∧ P 0 1 ≠ 0 ∧
      (∀ i : Fin 2, WithLp.toLp 2 (W i) ∈ S) ∧ W * P = W ∧
      nuclearNorm (W * P) = nuclearNorm W ∧ nuclearNorm W = 25 ∧ ‖W * P‖ = ‖W‖ := by
  intro u S P W
  have hu_norm : ‖u‖ = 5 := by
    refine (sq_eq_sq₀ (norm_nonneg u) (by norm_num)).mp ?_
    rw [sq_norm_toLp_eq_dot]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [hu_norm] at this
    norm_num at this
  have hW_ne : W ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [W] at this
  have hS_dim : Module.finrank ℝ S = 1 := finrank_span_singleton hu_ne
  have hP01 : P 0 1 ≠ 0 := by
    have hformula : P 0 1 =
        (⟪u, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ / (‖u‖ ^ 2 : ℝ)) * u 0 := by
      dsimp only [P]
      rw [Submodule.orthProjMatrix_apply, Submodule.starProjection_singleton ℝ]
      rfl
    have hinner : ⟪u, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ = 4 := by
      rw [EuclideanSpace.inner_basisFun_real]
      rfl
    rw [hformula, hinner, hu_norm]
    norm_num [u]
  have hrows : ∀ i : Fin 2, WithLp.toLp 2 (W i) ∈ S := by
    intro i
    have hrow_eq : WithLp.toLp 2 (W i) = (![(3 : ℝ), 4] i) • u := by
      ext j
      fin_cases i <;> fin_cases j <;> simp [W, u]
    rw [hrow_eq]
    exact S.smul_mem _ (Submodule.subset_span (Set.mem_singleton u))
  have hWP : W * P = W := (W.mul_orthProjMatrix_eq_self_iff_rows_mem S).mpr hrows
  have hnn_W : nuclearNorm W = 25 := by
    rw [nuclearNorm_vecMulVec]
    change ‖u‖ * ‖u‖ = 25
    rw [hu_norm]
    norm_num
  exact ⟨hW_ne, hS_dim, hP01, hrows, hWP, by rw [hWP], hnn_W, by rw [hWP]⟩

end Witnesses

end Matrix
