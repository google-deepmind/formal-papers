/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rank-One SDP Lifting, RLT/PLANET Relaxations, and Affine Bound Propagation

Finite-dimensional semidefinite relaxations of quadratic equality and box constraints via rank-one
Schur-complement lifting, Reformulation–Linearization Technique (RLT) and PLANET triangle cuts for
elementwise maxima, and exact interval and dual-norm $\ell_p$-ball affine bound propagation:

1. **Rank-one SDP lifting and Schur complement (`Matrix.rankOneLift`, `Matrix.diffSqMat`)**:
   block LMI `fromBlocks M (replicateCol Unit v) (replicateRow Unit v) 1`, exact Schur equivalence
   `(rankOneLift M v).PosSemidef ↔ (M - vecMulVec v v).PosSemidef`, `ProperCone.psdCone` bridge,
   trace relaxation `v ⬝ᵥ (C *ᵥ v) ≤ (C * M).trace`, squared-difference matrix `diffSqMat n`, and
   lifts for affine equations `D *ᵥ y = A *ᵥ x + B *ᵥ q`, $\ell_2$-balls, and polyhedra.
2. **RLT/McCormick box inequalities and `max` complementarity (`Matrix.rltUpperMat`,
   `Matrix.rltLowerMat`, `Matrix.rltCrossMat`, `Matrix.complTraceMat`, `Optimization.planetSlope`,
   `Optimization.planetOffset`, `Matrix.planetRltTraceMat`)**: factorizations over `Set.boxSet l u`,
   converse box recovery (with `rankOneLift` on general boxes `l ≤ u` and without it when `l < u`),
   `max` complementarity via `complTraceMat`, Ehlers' PLANET secant cut, and PLANET–RLT lifts.
3. **Interval and dual-norm $\ell_p$-ball affine bound propagation
   (`Optimization.intervalAffineLower`, `Optimization.intervalAffineUpper`,
   `Optimization.lpAffineLower`, `Optimization.lpAffineUpper`, `Optimization.vecMax`)**:
   interval bounds bridged to `Set.boxConjugate` with exact attainment, Hölder-conjugate
   $\ell_p$-ball propagation across $p, q \in [1, \infty]$ via `PiLp` with exact attainment,
   and elementwise `max` propagation.
4. **Non-vacuity and sharpness witnesses on `Fin 2`**: strict rank-one relaxation gap, RLT box
   recovery and degenerate-box / single-RLT failures, PLANET tightening vs box bounds plus
   varying-threshold counterexample, and strict `1 < √2 < 2` dual-norm propagation ordering.

## Main declarations

- `Matrix.rankOneLift`, `Matrix.rankOneLift_posSemidef_iff`, `Matrix.posSemidef_rankOneLift_self`,
  `Matrix.dotProduct_mulVec_le_trace_mul_of_posSemidef_rankOneLift`,
  `ProperCone.rankOneLift_ofIsSymm_mem_psdCone_iff`, `Matrix.diffSqMat`,
  `Matrix.posSemidef_diffSqMat`, `Matrix.dotProduct_sub_le_trace_diffSqMat_mul`,
  `Matrix.affineLift_eq_of_mulVec_eq`, `Matrix.l2BallLift_of_dotProduct_le`,
  `Matrix.dotProduct_sub_le_sq_of_l2BallLift`, `Matrix.polyhedralLift_eq_of_mulVec_add_eq`.
- `Matrix.rltUpperMat`, `Matrix.rltLowerMat`, `Matrix.rltCrossMat`,
  `Matrix.mem_boxSet_of_rltCrossMat_diag_nonneg_of_posSemidef_rankOneLift`,
  `Matrix.mem_boxSet_of_rltMat_diag_nonneg_of_lt`, `Matrix.complTraceMat`,
  `Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero`, `Optimization.planetSlope`,
  `Optimization.planetOffset`, `Optimization.max_le_planetSlope_mul_add`,
  `Matrix.planetRltTraceMat`, `Optimization.planetRlt_lifted_nonneg_of_eq_max`.
- `Optimization.intervalAffineLower`, `Optimization.intervalAffineUpper`,
  `Optimization.mulVec_mem_boxSet_intervalAffine`,
  `Optimization.exists_mem_boxSet_mulVec_apply_eq_intervalAffineUpper`,
  `Optimization.intervalAffineUpper_eq_boxConjugate`,
  `Optimization.abs_dotProduct_le_piLp_norm_mul`, `Optimization.lpAffineLower`,
  `Optimization.lpAffineUpper`, `Optimization.mulVec_mem_boxSet_lpAffine`,
  `Optimization.exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineUpper`,
  `Optimization.vecMax`, `Optimization.vecMax_mem_boxSet`.

## References

* Vinit Ranjan, Bartolomeo Stellato, *Verification of first-order methods for parametric
  quadratic optimization*, arXiv:2403.03331 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ENNReal

/-! ### 1. Rank-one SDP lifting, Schur complement, and quadratic-form lifts -/

namespace Matrix

section RankOneLift
variable {n : Type*}

/-- Block SDP lift `[[M, v], [vᵀ, 1]]` of a matrix `M : Matrix n n ℝ` and vector `v : n → ℝ`. -/
def rankOneLift (M : Matrix n n ℝ) (v : n → ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  fromBlocks M (replicateCol Unit v) (replicateRow Unit v) 1

/-- Unfolding equation for `Matrix.rankOneLift`. -/
lemma rankOneLift_def (M : Matrix n n ℝ) (v : n → ℝ) :
    rankOneLift M v = fromBlocks M (replicateCol Unit v) (replicateRow Unit v) 1 := rfl

@[simp, grind =] lemma rankOneLift_apply_inl_inl (M : Matrix n n ℝ) (v : n → ℝ) (i j : n) :
    rankOneLift M v (Sum.inl i) (Sum.inl j) = M i j := rfl

@[simp, grind =] lemma rankOneLift_apply_inl_inr (M : Matrix n n ℝ) (v : n → ℝ) (i : n)
    (u : Unit) : rankOneLift M v (Sum.inl i) (Sum.inr u) = v i := rfl

@[simp, grind =] lemma rankOneLift_apply_inr_inl (M : Matrix n n ℝ) (v : n → ℝ) (u : Unit)
    (j : n) : rankOneLift M v (Sum.inr u) (Sum.inl j) = v j := rfl

@[simp, grind =] lemma rankOneLift_apply_inr_inr (M : Matrix n n ℝ) (v : n → ℝ)
    (u₁ u₂ : Unit) : rankOneLift M v (Sum.inr u₁) (Sum.inr u₂) = 1 := rfl

/-- `Matrix.rankOneLift M v` is Hermitian if and only if `M` is Hermitian. -/
theorem isHermitian_rankOneLift_iff (M : Matrix n n ℝ) (v : n → ℝ) :
    (rankOneLift M v).IsHermitian ↔ M.IsHermitian := by
  have hstar : (replicateCol Unit v)ᴴ = replicateRow Unit v := by
    rw [conjTranspose_replicateCol]
    ext ⟨⟩ j; simp [star_trivial]
  have hstar' : (replicateRow Unit v)ᴴ = replicateCol Unit v := by
    rw [← hstar, conjTranspose_conjTranspose]
  rw [rankOneLift_def, isHermitian_fromBlocks_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hstar, hstar', isHermitian_one⟩⟩

/-- `Matrix.rankOneLift M v` is symmetric if and only if `M` is symmetric. -/
theorem isSymm_rankOneLift_iff (M : Matrix n n ℝ) (v : n → ℝ) :
    (rankOneLift M v).IsSymm ↔ M.IsSymm := by
  simpa only [isHermitian_iff_isSymm] using isHermitian_rankOneLift_iff M v

/-- **Rank-one Schur complement equivalence**: `rankOneLift M v` is positive semidefinite if and
only if `M - vecMulVec v v` is positive semidefinite. -/
theorem rankOneLift_posSemidef_iff [Finite n] (M : Matrix n n ℝ) (v : n → ℝ) :
    (rankOneLift M v).PosSemidef ↔ (M - vecMulVec v v).PosSemidef := by
  have : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have hstar : (replicateCol Unit v)ᴴ = replicateRow Unit v := by
    rw [conjTranspose_replicateCol]
    ext ⟨⟩ j; simp [star_trivial]
  have hmul : replicateCol Unit v * (1 : Matrix Unit Unit ℝ)⁻¹ * (replicateCol Unit v)ᴴ =
      vecMulVec v v := by
    rw [inv_one, Matrix.mul_one, hstar, ← vecMulVec_eq Unit v v]
  rw [rankOneLift_def, ← hstar]
  have hschur := PosDef.fromBlocks₂₂ M (replicateCol Unit v)
    (PosDef.one : (1 : Matrix Unit Unit ℝ).PosDef)
  rwa [hmul] at hschur

/-- The exact rank-one lift `rankOneLift (vecMulVec v v) v` is positive semidefinite. -/
theorem posSemidef_rankOneLift_self [Finite n] (v : n → ℝ) :
    (rankOneLift (vecMulVec v v) v).PosSemidef := by
  rw [rankOneLift_posSemidef_iff, sub_self]
  exact PosSemidef.zero

/-- If `rankOneLift M v` is positive semidefinite, then `M` itself is positive semidefinite. -/
theorem posSemidef_of_posSemidef_rankOneLift {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : (rankOneLift M v).PosSemidef) : M.PosSemidef := by
  have hsub : (rankOneLift M v).submatrix Sum.inl Sum.inl = M := by ext i j; simp
  exact hsub ▸ hM.submatrix Sum.inl

/-- If `rankOneLift M v` is positive semidefinite, then every diagonal entry `M i i` bounds
`v i ^ 2` from above. -/
theorem diag_sq_le_of_posSemidef_rankOneLift [Finite n] {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : (rankOneLift M v).PosSemidef) (i : n) : v i ^ 2 ≤ M i i := by
  have hdiag := ((rankOneLift_posSemidef_iff M v).mp hM).diag_nonneg (i := i)
  simp only [Matrix.sub_apply, vecMulVec_apply] at hdiag
  linarith [sq (v i)]

/-- Trace relaxation via rank-one lifting: for `C.PosSemidef`, `(rankOneLift M v).PosSemidef`
implies `(C * vecMulVec v v).trace ≤ (C * M).trace`. -/
theorem trace_mul_vecMulVec_le_trace_mul_of_posSemidef_rankOneLift [Fintype n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hM : (rankOneLift M v).PosSemidef)
    {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    (C * vecMulVec v v).trace ≤ (C * M).trace := by
  have htr : 0 ≤ (C * (M - vecMulVec v v)).trace :=
    hC.trace_mul_nonneg ((rankOneLift_posSemidef_iff M v).mp hM)
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at htr
  exact htr

/-- Quadratic-form relaxation via rank-one lifting: for `C.PosSemidef`,
`(rankOneLift M v).PosSemidef` implies `v ⬝ᵥ (C *ᵥ v) ≤ (C * M).trace`. -/
theorem dotProduct_mulVec_le_trace_mul_of_posSemidef_rankOneLift [Fintype n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hM : (rankOneLift M v).PosSemidef)
    {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    v ⬝ᵥ (C *ᵥ v) ≤ (C * M).trace := by
  rw [← trace_mul_vecMulVec]
  exact trace_mul_vecMulVec_le_trace_mul_of_posSemidef_rankOneLift hM hC

/-- Squared Euclidean norm relaxation via rank-one lifting: `(rankOneLift M v).PosSemidef` implies
`v ⬝ᵥ v ≤ M.trace`. -/
theorem dotProduct_self_le_trace_of_posSemidef_rankOneLift [Fintype n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hM : (rankOneLift M v).PosSemidef) :
    v ⬝ᵥ v ≤ M.trace := by
  classical
  simpa only [Matrix.one_mulVec, Matrix.one_mul] using
    dotProduct_mulVec_le_trace_mul_of_posSemidef_rankOneLift hM PosDef.one.posSemidef

end RankOneLift

end Matrix

namespace ProperCone

/-- `ProperCone.psdCone` bridge for `Matrix.rankOneLift`: lifting a symmetric matrix `M` into
`ProperCone.psdCone (n ⊕ Unit)` is equivalent to `(M.toMatrix - vecMulVec v v).PosSemidef`. -/
theorem rankOneLift_ofIsSymm_mem_psdCone_iff {n : Type*} [Fintype n]
    (M : Matrix.SymmFrobenius n) (v : n → ℝ) :
    Matrix.SymmFrobenius.ofIsSymm (Matrix.rankOneLift M.toMatrix v)
        ((Matrix.isSymm_rankOneLift_iff M.toMatrix v).mpr M.isSymm_toMatrix) ∈
      psdCone (n ⊕ Unit) ↔ (M.toMatrix - Matrix.vecMulVec v v).PosSemidef := by
  rw [mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.rankOneLift_posSemidef_iff]

/-- Lifting `Matrix.SymmFrobenius.outerSelf v` via `Matrix.rankOneLift` lies in
`ProperCone.psdCone (n ⊕ Unit)`. -/
theorem rankOneLift_outerSelf_mem_psdCone {n : Type*} [Fintype n]
    (v : EuclideanSpace ℝ n) :
    Matrix.SymmFrobenius.ofIsSymm
        (Matrix.rankOneLift (Matrix.SymmFrobenius.outerSelf v).toMatrix v.ofLp)
        ((Matrix.isSymm_rankOneLift_iff _ _).mpr
          (Matrix.SymmFrobenius.outerSelf v).isSymm_toMatrix) ∈
      psdCone (n ⊕ Unit) := by
  rw [rankOneLift_ofIsSymm_mem_psdCone_iff]
  have houter : (Matrix.SymmFrobenius.outerSelf v).toMatrix = Matrix.vecMulVec v.ofLp v.ofLp := by
    ext i j; exact Matrix.SymmFrobenius.toMatrix_outerSelf_apply v i j
  rw [houter, sub_self]
  exact Matrix.PosSemidef.zero

end ProperCone

namespace Matrix

/-! ### Squared-difference objective lift and conic quadratic lifts -/

section DiffSqAndConicLifts

/-- Block matrix `[[I, -I], [-I, I]]` on `n ⊕ n` representing `‖x - y‖_2^2`. -/
def diffSqMat (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks 1 (-1) (-1) 1

/-- Unfolding equation for `Matrix.diffSqMat`. -/
lemma diffSqMat_def (n : Type*) [DecidableEq n] :
    diffSqMat n = fromBlocks 1 (-1) (-1) 1 := rfl

@[simp, grind =] lemma diffSqMat_apply_inl_inl (n : Type*) [DecidableEq n] (i j : n) :
    diffSqMat n (Sum.inl i) (Sum.inl j) = (1 : Matrix n n ℝ) i j := rfl

@[simp, grind =] lemma diffSqMat_apply_inl_inr (n : Type*) [DecidableEq n] (i j : n) :
    diffSqMat n (Sum.inl i) (Sum.inr j) = -(1 : Matrix n n ℝ) i j := rfl

@[simp, grind =] lemma diffSqMat_apply_inr_inl (n : Type*) [DecidableEq n] (i j : n) :
    diffSqMat n (Sum.inr i) (Sum.inl j) = -(1 : Matrix n n ℝ) i j := rfl

@[simp, grind =] lemma diffSqMat_apply_inr_inr (n : Type*) [DecidableEq n] (i j : n) :
    diffSqMat n (Sum.inr i) (Sum.inr j) = (1 : Matrix n n ℝ) i j := rfl

/-- `Matrix.diffSqMat n` is symmetric. -/
theorem isSymm_diffSqMat (n : Type*) [DecidableEq n] : (diffSqMat n).IsSymm := by
  rw [diffSqMat_def, IsSymm, fromBlocks_transpose, transpose_neg, transpose_one]

/-- Quadratic form of `Matrix.diffSqMat n` on `z : n ⊕ n → ℝ` equals
`(z ∘ Sum.inl - z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inl - z ∘ Sum.inr)`. -/
theorem dotProduct_diffSqMat_mulVec {n : Type*} [Fintype n] [DecidableEq n] (z : n ⊕ n → ℝ) :
    z ⬝ᵥ (diffSqMat n *ᵥ z) = (z ∘ Sum.inl - z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inl - z ∘ Sum.inr) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr z, diffSqMat_def, fromBlocks_mulVec]
  rw [sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.neg_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_sub, sub_dotProduct]
  rw [dotProduct_comm (z ∘ Sum.inr) (z ∘ Sum.inl)]
  ring

/-- Quadratic form of `Matrix.diffSqMat n` on `Sum.elim x y` equals `(x - y) ⬝ᵥ (x - y)`. -/
@[simp] theorem dotProduct_diffSqMat_mulVec_sumElim {n : Type*} [Fintype n] [DecidableEq n]
    (x y : n → ℝ) : Sum.elim x y ⬝ᵥ (diffSqMat n *ᵥ Sum.elim x y) = (x - y) ⬝ᵥ (x - y) := by
  simpa using dotProduct_diffSqMat_mulVec (Sum.elim x y)

/-- `Matrix.diffSqMat n` is positive semidefinite. -/
theorem posSemidef_diffSqMat {n : Type*} [Finite n] [DecidableEq n] :
    (diffSqMat n).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_diffSqMat n))
    fun z ↦ ?_
  rw [star_trivial, dotProduct_diffSqMat_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Trace of `diffSqMat n` against `vecMulVec (Sum.elim x y) (Sum.elim x y)`. -/
theorem trace_diffSqMat_mul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n] (x y : n → ℝ) :
    (diffSqMat n * vecMulVec (Sum.elim x y) (Sum.elim x y)).trace = (x - y) ⬝ᵥ (x - y) := by
  rw [trace_mul_vecMulVec, dotProduct_diffSqMat_mulVec_sumElim]

/-- Euclidean `‖WithLp.toLp 2 (x - y)‖ ^ 2` form of `trace_diffSqMat_mul_vecMulVec`. -/
theorem trace_diffSqMat_mul_vecMulVec_eq_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (x y : n → ℝ) :
    (diffSqMat n * vecMulVec (Sum.elim x y) (Sum.elim x y)).trace =
      ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by
  rw [trace_diffSqMat_mul_vecMulVec, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, ← sq]
  exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm

/-- **Objective SDP relaxation**: `(rankOneLift M (Sum.elim x y)).PosSemidef` implies
`(x - y) ⬝ᵥ (x - y) ≤ (diffSqMat n * M).trace`. -/
theorem dotProduct_sub_le_trace_diffSqMat_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} {x y : n → ℝ}
    (hM : (rankOneLift M (Sum.elim x y)).PosSemidef) :
    (x - y) ⬝ᵥ (x - y) ≤ (diffSqMat n * M).trace := by
  rw [← dotProduct_diffSqMat_mulVec_sumElim]
  exact dotProduct_mulVec_le_trace_mul_of_posSemidef_rankOneLift hM posSemidef_diffSqMat

/-- Euclidean norm-squared version of `Matrix.dotProduct_sub_le_trace_diffSqMat_mul`. -/
theorem norm_sq_sub_le_trace_diffSqMat_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} {x y : n → ℝ}
    (hM : (rankOneLift M (Sum.elim x y)).PosSemidef) :
    ‖WithLp.toLp 2 (x - y)‖ ^ 2 ≤ (diffSqMat n * M).trace := by
  rw [← trace_diffSqMat_mul_vecMulVec_eq_norm_sq, trace_diffSqMat_mul_vecMulVec]
  exact dotProduct_sub_le_trace_diffSqMat_mul hM

/-- Outer-product congruence identity `P * vecMulVec u v * Qᵀ = vecMulVec (P *ᵥ u) (Q *ᵥ v)`. -/
theorem mul_vecMulVec_mul_transpose {k k' d d' : Type*} [Fintype d] [Fintype d']
    (P : Matrix k d ℝ) (Q : Matrix k' d' ℝ) (u : d → ℝ) (v : d' → ℝ) :
    P * vecMulVec u v * Qᵀ = vecMulVec (P *ᵥ u) (Q *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct]
  calc ∑ x : d', (∑ y : d, P i y * (u y * v x)) * Q j x
    _ = ∑ x : d', ∑ y : d, P i y * u y * (Q j x * v x) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : d, ∑ x : d', P i y * u y * (Q j x * v x) := Finset.sum_comm
    _ = (∑ y : d, P i y * u y) * ∑ x : d', Q j x * v x := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Affine-equation outer-product lift**: `D *ᵥ y = A *ᵥ x + B *ᵥ q` implies
`D * vecMulVec y y * Dᵀ = fromCols A B * vecMulVec (Sum.elim x q) ... * (fromCols A B)ᵀ`. -/
theorem affineLift_eq_of_mulVec_eq {k d d₁ m : Type*} [Fintype d] [Fintype d₁] [Fintype m]
    {D : Matrix k d ℝ} {A : Matrix k d₁ ℝ} {B : Matrix k m ℝ}
    {y : d → ℝ} {x : d₁ → ℝ} {q : m → ℝ} (h : D *ᵥ y = A *ᵥ x + B *ᵥ q) :
    D * vecMulVec y y * Dᵀ =
      fromCols A B * vecMulVec (Sum.elim x q) (Sum.elim x q) * (fromCols A B)ᵀ := by
  rw [mul_vecMulVec_mul_transpose, mul_vecMulVec_mul_transpose, fromCols_mulVec_sumElim, h]

/-- **Affine-step rank-one SDP lift feasibility**: if `D *ᵥ y = A *ᵥ x + B *ᵥ q`, then
`M₁ = vecMulVec y y` and `M₂ = vecMulVec (Sum.elim x q) (Sum.elim x q)` satisfy the lifted
matrix equality and both `rankOneLift` PSD constraints. -/
theorem affineLift_posSemidef_of_mulVec_eq {k d d₁ m : Type*} [Fintype d] [Fintype d₁] [Fintype m]
    {D : Matrix k d ℝ} {A : Matrix k d₁ ℝ} {B : Matrix k m ℝ}
    {y : d → ℝ} {x : d₁ → ℝ} {q : m → ℝ} (h : D *ᵥ y = A *ᵥ x + B *ᵥ q) :
    let M₁ := vecMulVec y y
    let M₂ := vecMulVec (Sum.elim x q) (Sum.elim x q)
    D * M₁ * Dᵀ = fromCols A B * M₂ * (fromCols A B)ᵀ ∧
      (rankOneLift M₁ y).PosSemidef ∧ (rankOneLift M₂ (Sum.elim x q)).PosSemidef :=
  ⟨affineLift_eq_of_mulVec_eq h, posSemidef_rankOneLift_self y,
    posSemidef_rankOneLift_self (Sum.elim x q)⟩

/-- Congruence under rank-one lifting: `(rankOneLift M v).PosSemidef` implies
`(P * M * Pᵀ - vecMulVec (P *ᵥ v) (P *ᵥ v)).PosSemidef`. -/
theorem posSemidef_mul_sub_vecMulVec_of_posSemidef_rankOneLift {k d : Type*} [Fintype d]
    [Finite k] (P : Matrix k d ℝ) {M : Matrix d d ℝ} {v : d → ℝ}
    (hM : (rankOneLift M v).PosSemidef) :
    (P * M * Pᵀ - vecMulVec (P *ᵥ v) (P *ᵥ v)).PosSemidef := by
  have hcong := ((rankOneLift_posSemidef_iff M v).mp hM).mul_mul_conjTranspose_same P
  have hrew : P * (M - vecMulVec v v) * Pᴴ = P * M * Pᵀ - vecMulVec (P *ᵥ v) (P *ᵥ v) := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      mul_vecMulVec_mul_transpose]
  rwa [hrew] at hcong

/-- Trace identity expanding `(z - c) ⬝ᵥ (z - c)` via `vecMulVec z z`. -/
theorem trace_vecMulVec_sub_two_dotProduct_add {n : Type*} [Fintype n] (z c : n → ℝ) :
    (vecMulVec z z).trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c = (z - c) ⬝ᵥ (z - c) := by
  rw [trace_vecMulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm z c]
  ring

/-- **$\ell_2$-ball rank-one lift**: `(z - c) ⬝ᵥ (z - c) ≤ r ^ 2` implies that `M = vecMulVec z z`
satisfies `M.trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c ≤ r ^ 2` and `(rankOneLift M z).PosSemidef`. -/
theorem l2BallLift_of_dotProduct_le {n : Type*} [Fintype n] {z c : n → ℝ} {r : ℝ}
    (hz : (z - c) ⬝ᵥ (z - c) ≤ r ^ 2) :
    let M := vecMulVec z z
    M.trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c ≤ r ^ 2 ∧ (rankOneLift M z).PosSemidef :=
  ⟨by rw [trace_vecMulVec_sub_two_dotProduct_add]; exact hz, posSemidef_rankOneLift_self z⟩

/-- Lower bound from rank-one lift for $\ell_2$-balls: `(rankOneLift M z).PosSemidef` implies
`(z - c) ⬝ᵥ (z - c) ≤ M.trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c`. -/
theorem dotProduct_sub_le_of_posSemidef_rankOneLift {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {z c : n → ℝ} (hM : (rankOneLift M z).PosSemidef) :
    (z - c) ⬝ᵥ (z - c) ≤ M.trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c := by
  have htr := dotProduct_self_le_trace_of_posSemidef_rankOneLift hM
  rw [← trace_vecMulVec_sub_two_dotProduct_add z c, trace_vecMulVec]
  linarith

/-- Soundness of the $\ell_2$-ball SDP relaxation. -/
theorem dotProduct_sub_le_sq_of_l2BallLift {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {z c : n → ℝ} {r : ℝ}
    (hM : (rankOneLift M z).PosSemidef) (htr : M.trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c ≤ r ^ 2) :
    (z - c) ⬝ᵥ (z - c) ≤ r ^ 2 :=
  (dotProduct_sub_le_of_posSemidef_rankOneLift hM).trans htr

/-- **Polyhedral equality lift**: `A *ᵥ z + s = b` implies
`fromCols A 1 * vecMulVec (Sum.elim z s) (Sum.elim z s) * (fromCols A 1)ᵀ = vecMulVec b b`. -/
theorem polyhedralLift_eq_of_mulVec_add_eq {m n : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {z : n → ℝ} {s b : m → ℝ} (h : A *ᵥ z + s = b) :
    fromCols A (1 : Matrix m m ℝ) * vecMulVec (Sum.elim z s) (Sum.elim z s) *
        (fromCols A (1 : Matrix m m ℝ))ᵀ = vecMulVec b b := by
  rw [mul_vecMulVec_mul_transpose, fromCols_mulVec_sumElim, Matrix.one_mulVec, h]

/-- **Polyhedral rank-one lift feasibility**: `A *ᵥ z + s = b` and `0 ≤ s` yield the exact lifted
equality and `rankOneLift` PSD constraint. -/
theorem polyhedralLift_feasible_of_mulVec_add_eq {m n : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {A : Matrix m n ℝ} {z : n → ℝ} {s b : m → ℝ}
    (h : A *ᵥ z + s = b) (hs : ∀ i, 0 ≤ s i) :
    let M := vecMulVec (Sum.elim z s) (Sum.elim z s)
    A *ᵥ z + s = b ∧ (∀ i, 0 ≤ s i) ∧
      fromCols A (1 : Matrix m m ℝ) * M * (fromCols A (1 : Matrix m m ℝ))ᵀ = vecMulVec b b ∧
      (rankOneLift M (Sum.elim z s)).PosSemidef :=
  ⟨h, hs, polyhedralLift_eq_of_mulVec_add_eq h, posSemidef_rankOneLift_self (Sum.elim z s)⟩

end DiffSqAndConicLifts

/-! ### 2. RLT/McCormick box inequalities and `max` complementarity / PLANET lifts -/

section RltBoxMatrices
variable {n : Type*}

/-- Upper–upper RLT box matrix `u uᵀ - u zᵀ - z uᵀ + M`. -/
def rltUpperMat (u z : n → ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  vecMulVec u u - vecMulVec u z - vecMulVec z u + M

/-- Unfolding equation for `Matrix.rltUpperMat`. -/
lemma rltUpperMat_def (u z : n → ℝ) (M : Matrix n n ℝ) :
    rltUpperMat u z M = vecMulVec u u - vecMulVec u z - vecMulVec z u + M := rfl

@[simp, grind =] lemma rltUpperMat_apply (u z : n → ℝ) (M : Matrix n n ℝ) (i j : n) :
    rltUpperMat u z M i j = u i * u j - u i * z j - z i * u j + M i j := rfl

/-- Lower–lower RLT box matrix `M - z lᵀ - l zᵀ + l lᵀ`. -/
def rltLowerMat (l z : n → ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  M - vecMulVec z l - vecMulVec l z + vecMulVec l l

/-- Unfolding equation for `Matrix.rltLowerMat`. -/
lemma rltLowerMat_def (l z : n → ℝ) (M : Matrix n n ℝ) :
    rltLowerMat l z M = M - vecMulVec z l - vecMulVec l z + vecMulVec l l := rfl

@[simp, grind =] lemma rltLowerMat_apply (l z : n → ℝ) (M : Matrix n n ℝ) (i j : n) :
    rltLowerMat l z M i j = M i j - z i * l j - l i * z j + l i * l j := rfl

/-- Upper–lower cross RLT box matrix `u zᵀ - u lᵀ - M + z lᵀ`. -/
def rltCrossMat (l u z : n → ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  vecMulVec u z - vecMulVec u l - M + vecMulVec z l

/-- Unfolding equation for `Matrix.rltCrossMat`. -/
lemma rltCrossMat_def (l u z : n → ℝ) (M : Matrix n n ℝ) :
    rltCrossMat l u z M = vecMulVec u z - vecMulVec u l - M + vecMulVec z l := rfl

@[simp, grind =] lemma rltCrossMat_apply (l u z : n → ℝ) (M : Matrix n n ℝ) (i j : n) :
    rltCrossMat l u z M i j = u i * z j - u i * l j - M i j + z i * l j := rfl

/-- Factorization `rltUpperMat u z (vecMulVec z z) = vecMulVec (u - z) (u - z)`. -/
theorem rltUpperMat_vecMulVec (u z : n → ℝ) :
    rltUpperMat u z (vecMulVec z z) = vecMulVec (u - z) (u - z) := by
  ext i j; simp only [rltUpperMat_apply, vecMulVec_apply, Pi.sub_apply]; ring

/-- Factorization `rltLowerMat l z (vecMulVec z z) = vecMulVec (z - l) (z - l)`. -/
theorem rltLowerMat_vecMulVec (l z : n → ℝ) :
    rltLowerMat l z (vecMulVec z z) = vecMulVec (z - l) (z - l) := by
  ext i j; simp only [rltLowerMat_apply, vecMulVec_apply, Pi.sub_apply]; ring

/-- Factorization `rltCrossMat l u z (vecMulVec z z) = vecMulVec (u - z) (z - l)`. -/
theorem rltCrossMat_vecMulVec (l u z : n → ℝ) :
    rltCrossMat l u z (vecMulVec z z) = vecMulVec (u - z) (z - l) := by
  ext i j; simp only [rltCrossMat_apply, vecMulVec_apply, Pi.sub_apply]; ring

/-- Forward RLT box validity: `z ∈ Set.boxSet l u` implies entrywise nonnegativity of all three
RLT matrices at `M = vecMulVec z z` together with `(rankOneLift M z).PosSemidef`. -/
theorem rltMat_nonneg_of_mem_boxSet [Finite n] {l u z : n → ℝ} (hz : z ∈ Set.boxSet l u) :
    let M := vecMulVec z z
    (∀ i j, 0 ≤ rltUpperMat u z M i j) ∧ (∀ i j, 0 ≤ rltLowerMat l z M i j) ∧
      (∀ i j, 0 ≤ rltCrossMat l u z M i j) ∧ (rankOneLift M z).PosSemidef := by
  rw [Set.mem_boxSet_iff] at hz
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, posSemidef_rankOneLift_self z⟩
  · rw [rltUpperMat_vecMulVec, vecMulVec_apply]
    exact mul_nonneg (sub_nonneg.mpr (hz i).2) (sub_nonneg.mpr (hz j).2)
  · rw [rltLowerMat_vecMulVec, vecMulVec_apply]
    exact mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz j).1)
  · rw [rltCrossMat_vecMulVec, vecMulVec_apply]
    exact mul_nonneg (sub_nonneg.mpr (hz i).2) (sub_nonneg.mpr (hz j).1)

/-- **Converse RLT box recovery (general box `l ≤ u`)**: `(rankOneLift M z).PosSemidef` and
nonnegative diagonal of `rltCrossMat l u z M` imply `z ∈ Set.boxSet l u`. -/
theorem mem_boxSet_of_rltCrossMat_diag_nonneg_of_posSemidef_rankOneLift [Finite n]
    {l u z : n → ℝ} {M : Matrix n n ℝ} (hlu : ∀ i, l i ≤ u i)
    (hM : (rankOneLift M z).PosSemidef) (hcross : ∀ i, 0 ≤ rltCrossMat l u z M i i) :
    z ∈ Set.boxSet l u := by
  rw [Set.mem_boxSet_iff]
  intro i
  have hsq : z i ^ 2 ≤ M i i := diag_sq_le_of_posSemidef_rankOneLift hM i
  have hci := hcross i; rw [rltCrossMat_apply] at hci
  have hprod : 0 ≤ (u i - z i) * (z i - l i) := by linarith
  have hlu_i := hlu i
  constructor <;> by_contra! hbad
  · have h1 : 0 < u i - z i := by linarith
    have h2 : z i - l i < 0 := by linarith
    linarith [mul_neg_of_pos_of_neg h1 h2]
  · have h1 : u i - z i < 0 := by linarith
    have h2 : 0 < z i - l i := by linarith
    linarith [mul_neg_of_neg_of_pos h1 h2]

/-- **Converse RLT box recovery on strictly non-degenerate boxes (`l < u`)**: nonnegative
diagonals of all three RLT matrices imply `z ∈ Set.boxSet l u` without `rankOneLift`. -/
theorem mem_boxSet_of_rltMat_diag_nonneg_of_lt {l u z : n → ℝ} {M : Matrix n n ℝ}
    (hlu : ∀ i, l i < u i) (hup : ∀ i, 0 ≤ rltUpperMat u z M i i)
    (hlo : ∀ i, 0 ≤ rltLowerMat l z M i i) (hcr : ∀ i, 0 ≤ rltCrossMat l u z M i i) :
    z ∈ Set.boxSet l u := by
  rw [Set.mem_boxSet_iff]
  intro i
  have hpos : 0 < u i - l i := sub_pos.mpr (hlu i)
  have h1 := hup i; have h2 := hlo i; have h3 := hcr i
  rw [rltUpperMat_apply] at h1; rw [rltLowerMat_apply] at h2; rw [rltCrossMat_apply] at h3
  have hl_mul : 0 ≤ (u i - l i) * (z i - l i) := by linarith
  have hu_mul : 0 ≤ (u i - l i) * (u i - z i) := by linarith
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hl_mul hpos),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hu_mul hpos)⟩

end RltBoxMatrices

section MaxComplAndPlanetMat

/-- Symmetric block complementarity matrix on `(n ⊕ n) ⊕ n` representing `(y - l) ⬝ᵥ (y - x)`. -/
noncomputable def complTraceMat (n : Type*) [DecidableEq n] :
    Matrix ((n ⊕ n) ⊕ n) ((n ⊕ n) ⊕ n) ℝ :=
  fromBlocks
    (fromBlocks 1 (-(1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1) 0)
    (fromRows (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
    (fromCols (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
    0

/-- Unfolding equation for `Matrix.complTraceMat`. -/
lemma complTraceMat_def (n : Type*) [DecidableEq n] :
    complTraceMat n =
      fromBlocks
        (fromBlocks 1 (-(1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1) 0)
        (fromRows (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
        (fromCols (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
        0 := rfl

/-- `Matrix.complTraceMat n` is symmetric. -/
theorem isSymm_complTraceMat (n : Type*) [DecidableEq n] : (complTraceMat n).IsSymm := by
  rw [complTraceMat_def, IsSymm, fromBlocks_transpose]
  congr 1
  · rw [fromBlocks_transpose, transpose_one, transpose_smul, transpose_one, transpose_zero]
  · rw [transpose_fromCols, transpose_smul, transpose_smul, transpose_one]
  · rw [transpose_fromRows, transpose_smul, transpose_smul, transpose_one]

/-- Quadratic form of `Matrix.complTraceMat n` on `Sum.elim (Sum.elim y x) l` equals
`(y - l) ⬝ᵥ (y - x)`. -/
@[simp] theorem dotProduct_complTraceMat_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (y x l : n → ℝ) :
    let z := Sum.elim (Sum.elim y x) l
    z ⬝ᵥ (complTraceMat n *ᵥ z) = (y - l) ⬝ᵥ (y - x) := by
  intro z
  have hmul : complTraceMat n *ᵥ z =
      Sum.elim (Sum.elim (y - (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • l)
        (-(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • l))
        (-(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) := by
    ext ((i | i) | i)
    · simp [z, complTraceMat_def, fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec,
        Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]; ring
    · simp [z, complTraceMat_def, fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec,
        Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    · simp [z, complTraceMat_def, fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec,
        Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [hmul]
  dsimp [z]
  simp only [sumElim_dotProduct_sumElim, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  rw [dotProduct_comm x y, dotProduct_comm l y, dotProduct_comm l x]
  ring

/-- Trace of `complTraceMat n * vecMulVec z z` for `z = Sum.elim (Sum.elim y x) l` equals
`(y - l) ⬝ᵥ (y - x)`. -/
@[simp] theorem trace_complTraceMat_mul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (y x l : n → ℝ) :
    let z := Sum.elim (Sum.elim y x) l
    (complTraceMat n * vecMulVec z z).trace = (y - l) ⬝ᵥ (y - x) := by
  intro z; rw [trace_mul_vecMulVec]; exact dotProduct_complTraceMat_mulVec y x l

/-- Trace selector matrix for the `(i, j)`-th PLANET–RLT inequality. -/
def planetRltTraceMat {n : Type*} [DecidableEq n] (E : Matrix n n ℝ) (i j : n) :
    Matrix ((n ⊕ n) ⊕ n) ((n ⊕ n) ⊕ n) ℝ :=
  single (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) 1 -
    single (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) (E i i)

/-- Unfolding equation for `Matrix.planetRltTraceMat`. -/
lemma planetRltTraceMat_def {n : Type*} [DecidableEq n] (E : Matrix n n ℝ) (i j : n) :
    planetRltTraceMat E i j =
      single (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) 1 -
        single (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) (E i i) := rfl

@[simp, grind =] lemma planetRltTraceMat_apply {n : Type*} [DecidableEq n] (E : Matrix n n ℝ)
    (i j : n) (a b : (n ⊕ n) ⊕ n) :
    planetRltTraceMat E i j a b =
      single (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) (1 : ℝ) a b -
        single (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) (E i i) a b := rfl

/-- Trace of `planetRltTraceMat E i j * M` for symmetric `M`. -/
theorem trace_planetRltTraceMat_mul_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} {M : Matrix ((n ⊕ n) ⊕ n) ((n ⊕ n) ⊕ n) ℝ} (hM : M.IsSymm) (i j : n) :
    (planetRltTraceMat E i j * M).trace =
      M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) -
        E i i * M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) := by
  rw [planetRltTraceMat_def, Matrix.sub_mul, Matrix.trace_sub, trace_single_mul, trace_single_mul,
    one_smul, smul_eq_mul]
  have h1 : M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) =
      M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) := hM.apply _ _
  have h2 : M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr i)) =
      M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) := hM.apply _ _
  rw [h1, h2]

/-- Trace of `planetRltTraceMat E i j * vecMulVec (Sum.elim (Sum.elim y x) l) ...`. -/
@[simp] theorem trace_planetRltTraceMat_mul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) (y x l : n → ℝ) (i j : n) :
    let z := Sum.elim (Sum.elim y x) l
    (planetRltTraceMat E i j * vecMulVec z z).trace = y i * x j - E i i * (x i * x j) := by
  intro z
  have hsym : (vecMulVec z z).IsSymm := by ext a b; simp [vecMulVec_apply, mul_comm]
  rw [trace_planetRltTraceMat_mul_of_isSymm hsym i j]
  simp [z, vecMulVec_apply]

end MaxComplAndPlanetMat

end Matrix

namespace Optimization

section MaxComplAndPlanet

/-- Scalar `max` complementarity: `y = max x l ↔ l ≤ y ∧ x ≤ y ∧ (y - l) * (y - x) = 0`. -/
theorem eq_max_iff_le_and_mul_eq_zero {y x l : ℝ} :
    y = max x l ↔ l ≤ y ∧ x ≤ y ∧ (y - l) * (y - x) = 0 := by
  refine ⟨fun hy ↦ ?_, fun ⟨hl, hx, hmul⟩ ↦ ?_⟩
  · subst hy
    refine ⟨le_max_right x l, le_max_left x l, ?_⟩
    rcases le_total x l with h | h <;> simp [h]
  · rcases mul_eq_zero.mp hmul with h1 | h2
    · have hy : y = l := sub_eq_zero.mp h1; rw [hy, max_eq_right (hy ▸ hx)]
    · have hy : y = x := sub_eq_zero.mp h2; rw [hy, max_eq_left (hy ▸ hl)]

/-- Vector `max` complementarity: `y = fun i ↦ max (x i) (l i)` iff `l ≤ y`, `x ≤ y`, and
`(y - l) ⬝ᵥ (y - x) = 0`. -/
theorem eq_vecMax_iff_le_and_dotProduct_eq_zero {n : Type*} [Fintype n] {y x l : n → ℝ} :
    y = (fun i ↦ max (x i) (l i)) ↔
      (∀ i, l i ≤ y i ∧ x i ≤ y i) ∧ (y - l) ⬝ᵥ (y - x) = 0 := by
  refine ⟨fun hy ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hle, hdot⟩ ↦ ?_⟩
  · exact ⟨(eq_max_iff_le_and_mul_eq_zero.mp (congrFun hy i)).1,
      (eq_max_iff_le_and_mul_eq_zero.mp (congrFun hy i)).2.1⟩
  · simp only [dotProduct, Pi.sub_apply]
    exact Finset.sum_eq_zero fun i _ ↦ (eq_max_iff_le_and_mul_eq_zero.mp (congrFun hy i)).2.2
  · have hnn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ (y i - l i) * (y i - x i) := fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hle i).1) (sub_nonneg.mpr (hle i).2)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot
    ext i
    exact eq_max_iff_le_and_mul_eq_zero.mpr ⟨(hle i).1, (hle i).2, hzero i (Finset.mem_univ i)⟩

/-- Exact rank-one lifted feasibility for `y = fun i ↦ max (x i) (l i)`. -/
theorem maxLift_feasible_of_eq_max {n : Type*} [Fintype n] [DecidableEq n] {y x l : n → ℝ}
    (hy : y = fun i ↦ max (x i) (l i)) :
    let z := Sum.elim (Sum.elim y x) l
    let M := Matrix.vecMulVec z z
    (∀ i, l i ≤ y i ∧ x i ≤ y i) ∧
      (Matrix.complTraceMat n * M).trace = 0 ∧ (Matrix.rankOneLift M z).PosSemidef := by
  obtain ⟨hle, hdot⟩ := eq_vecMax_iff_le_and_dotProduct_eq_zero.mp hy
  exact ⟨hle, by rw [Matrix.trace_complTraceMat_mul_vecMulVec, hdot],
    Matrix.posSemidef_rankOneLift_self _⟩

/-- Ehlers PLANET triangle-relaxation slope `(u_y - l_y) / (u_x - l_x)` if `l_x < u_x`, else `0`. -/
noncomputable def planetSlope (l_x u_x l_y u_y : ℝ) : ℝ :=
  if l_x < u_x then (u_y - l_y) / (u_x - l_x) else 0

/-- Unfolding equation for `Optimization.planetSlope`. -/
lemma planetSlope_def (l_x u_x l_y u_y : ℝ) :
    planetSlope l_x u_x l_y u_y = if l_x < u_x then (u_y - l_y) / (u_x - l_x) else 0 := rfl

@[simp, grind =] lemma planetSlope_of_lt {l_x u_x : ℝ} (h : l_x < u_x) (l_y u_y : ℝ) :
    planetSlope l_x u_x l_y u_y = (u_y - l_y) / (u_x - l_x) := by simp [planetSlope, h]

@[simp, grind =] lemma planetSlope_of_le {l_x u_x : ℝ} (h : u_x ≤ l_x) (l_y u_y : ℝ) :
    planetSlope l_x u_x l_y u_y = 0 := by simp [planetSlope, h.not_gt]

/-- Ehlers PLANET triangle-relaxation intercept `-(planetSlope l_x u_x l_y u_y * l_x) + l_y`. -/
noncomputable def planetOffset (l_x u_x l_y u_y : ℝ) : ℝ :=
  -(planetSlope l_x u_x l_y u_y * l_x) + l_y

/-- Unfolding equation for `Optimization.planetOffset`. -/
lemma planetOffset_def (l_x u_x l_y u_y : ℝ) :
    planetOffset l_x u_x l_y u_y = -(planetSlope l_x u_x l_y u_y * l_x) + l_y := rfl

/-- **Ehlers PLANET triangle inequality (general secant form)**: for `x ∈ [l_x, u_x]` and
endpoint upper relaxations `max l_x l ≤ l_y`, `max u_x l ≤ u_y`, `max x l` lies below the secant
`planetSlope l_x u_x l_y u_y * x + planetOffset l_x u_x l_y u_y`. -/
theorem max_le_planetSlope_mul_add {x l l_x u_x l_y u_y : ℝ}
    (hx : l_x ≤ x ∧ x ≤ u_x) (hly : max l_x l ≤ l_y) (huy : max u_x l ≤ u_y) :
    max x l ≤ planetSlope l_x u_x l_y u_y * x + planetOffset l_x u_x l_y u_y := by
  rw [planetOffset_def]
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
  · have hxe : x = l_x := le_antisymm (hx.2.trans_eq heq.symm) hx.1
    rw [planetSlope_of_le (le_of_eq heq.symm), hxe]; simpa using hly
  · rw [planetSlope_of_lt hlt]
    have hpos : 0 < u_x - l_x := sub_pos.mpr hlt
    have h1 : (u_x - l_x) * x ≤ (u_x - x) * l_y + (x - l_x) * u_y := by
      have hmid : (u_x - l_x) * x = (u_x - x) * l_x + (x - l_x) * u_x := by ring
      rw [hmid]
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((le_max_left l_x l).trans hly) (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left ((le_max_left u_x l).trans huy) (sub_nonneg.mpr hx.1))
    have h2 : (u_x - l_x) * l ≤ (u_x - x) * l_y + (x - l_x) * u_y := by
      have hmid : (u_x - l_x) * l = (u_x - x) * l + (x - l_x) * l := by ring
      rw [hmid]
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((le_max_right l_x l).trans hly) (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left ((le_max_right u_x l).trans huy) (sub_nonneg.mpr hx.1))
    have hmax : (u_x - l_x) * max x l ≤ (u_x - x) * l_y + (x - l_x) * u_y := by
      rw [mul_max_of_nonneg _ _ hpos.le]; exact max_le h1 h2
    have hrhs : (u_y - l_y) / (u_x - l_x) * x + (-((u_y - l_y) / (u_x - l_x) * l_x) + l_y) =
        ((u_x - x) * l_y + (x - l_x) * u_y) / (u_x - l_x) := by
      field_simp [hpos.ne']; ring
    rw [hrhs, le_div_iff₀ hpos, mul_comm]
    exact hmax

/-- **Constant-threshold PLANET corollary**: when `l_y = max l_x l` and `u_y = max u_x l`,
`max x l ≤ planetSlope l_x u_x l_y u_y * x + planetOffset l_x u_x l_y u_y` on `[l_x, u_x]`. -/
theorem max_le_planetSlope_mul_add_const {x l l_x u_x : ℝ} (hx : l_x ≤ x ∧ x ≤ u_x) :
    let l_y := max l_x l
    let u_y := max u_x l
    max x l ≤ planetSlope l_x u_x l_y u_y * x + planetOffset l_x u_x l_y u_y :=
  max_le_planetSlope_mul_add hx le_rfl le_rfl

/-- **Lifted PLANET–RLT inequality** at `M = vecMulVec (Sum.elim (Sum.elim y x) l) ...`. -/
theorem planetRlt_lifted_nonneg_of_eq_max {n : Type*} [Fintype n] [DecidableEq n]
    {y x l l_x u_x l_y u_y : n → ℝ} (hy : y = fun i ↦ max (x i) (l i))
    (hx : x ∈ Set.boxSet l_x u_x)
    (hly : ∀ i, max (l_x i) (l i) ≤ l_y i) (huy : ∀ i, max (u_x i) (l i) ≤ u_y i)
    (i j : n) :
    let E := Matrix.diagonal (fun k ↦ planetSlope (l_x k) (u_x k) (l_y k) (u_y k))
    let c := fun k ↦ planetOffset (l_x k) (u_x k) (l_y k) (u_y k)
    let z := Sum.elim (Sum.elim y x) l
    let M := Matrix.vecMulVec z z
    0 ≤ (u_x j * E i i) * x i + c i * u_x j - c i * x j - u_x j * y i +
      (Matrix.planetRltTraceMat E i j * M).trace := by
  intro E c z M
  rw [Set.mem_boxSet_iff] at hx
  have htri : y i ≤ E i i * x i + c i := by
    simpa [E, c, hy] using max_le_planetSlope_mul_add (hx i) (hly i) (huy i)
  have hprod : 0 ≤ (E i i * x i + c i - y i) * (u_x j - x j) :=
    mul_nonneg (sub_nonneg.mpr htri) (sub_nonneg.mpr (hx j).2)
  have htr : (Matrix.planetRltTraceMat E i j * M).trace = y i * x j - E i i * (x i * x j) :=
    Matrix.trace_planetRltTraceMat_mul_vecMulVec E y x l i j
  linarith

end MaxComplAndPlanet

/-! ### 3. Interval arithmetic, dual-norm $\ell_p$-ball, and `max` affine bound propagation -/

section AffineBoundPropagation

/-- Interval arithmetic lower bound `(1 / 2) • (A *ᵥ (u + l) - A.map abs *ᵥ (u - l))`. -/
noncomputable def intervalAffineLower {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (l u : n → ℝ) : m → ℝ :=
  (1 / 2 : ℝ) • (A *ᵥ (u + l) - A.map abs *ᵥ (u - l))

/-- Interval arithmetic upper bound `(1 / 2) • (A *ᵥ (u + l) + A.map abs *ᵥ (u - l))`. -/
noncomputable def intervalAffineUpper {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (l u : n → ℝ) : m → ℝ :=
  (1 / 2 : ℝ) • (A *ᵥ (u + l) + A.map abs *ᵥ (u - l))

/-- Unfolding equation for `Optimization.intervalAffineLower`. -/
lemma intervalAffineLower_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (l u : n → ℝ) :
    intervalAffineLower A l u = (1 / 2 : ℝ) • (A *ᵥ (u + l) - A.map abs *ᵥ (u - l)) := rfl

/-- Unfolding equation for `Optimization.intervalAffineUpper`. -/
lemma intervalAffineUpper_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (l u : n → ℝ) :
    intervalAffineUpper A l u = (1 / 2 : ℝ) • (A *ᵥ (u + l) + A.map abs *ᵥ (u - l)) := rfl

@[simp, grind =] lemma intervalAffineLower_apply {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (l u : n → ℝ) (i : m) :
    intervalAffineLower A l u i =
      (1 / 2 : ℝ) * ((A *ᵥ (u + l)) i - (A.map abs *ᵥ (u - l)) i) := rfl

@[simp, grind =] lemma intervalAffineUpper_apply {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (l u : n → ℝ) (i : m) :
    intervalAffineUpper A l u i =
      (1 / 2 : ℝ) * ((A *ᵥ (u + l)) i + (A.map abs *ᵥ (u - l)) i) := rfl

/-- **Interval arithmetic affine bound propagation**: if `x ∈ Set.boxSet l u`, then
`A *ᵥ x ∈ Set.boxSet (intervalAffineLower A l u) (intervalAffineUpper A l u)`. -/
theorem mulVec_mem_boxSet_intervalAffine {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {l u x : n → ℝ} (hx : x ∈ Set.boxSet l u) :
    A *ᵥ x ∈ Set.boxSet (intervalAffineLower A l u) (intervalAffineUpper A l u) := by
  rw [Set.mem_boxSet_iff] at hx ⊢
  intro i
  have hdev : ∀ j, |x j - (u j + l j) / 2| ≤ (u j - l j) / 2 := fun j ↦
    abs_le.mpr ⟨by linarith [(hx j).1, (hx j).2], by linarith [(hx j).1, (hx j).2]⟩
  have hmid : (A *ᵥ x) i - (1 / 2 : ℝ) * (A *ᵥ (u + l)) i =
      ∑ j : n, A i j * (x j - (u j + l j) / 2) := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have habs_sum : |(A *ᵥ x) i - (1 / 2 : ℝ) * (A *ᵥ (u + l)) i| ≤
      (1 / 2 : ℝ) * (A.map abs *ᵥ (u - l)) i := by
    rw [hmid]
    calc |∑ j : n, A i j * (x j - (u j + l j) / 2)|
      _ ≤ ∑ j : n, |A i j * (x j - (u j + l j) / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A i j| * |x j - (u j + l j) / 2| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : n, |A i j| * ((u j - l j) / 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdev j) (abs_nonneg _)
      _ = (1 / 2 : ℝ) * (A.map abs *ᵥ (u - l)) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [abs_le] at habs_sum
  rw [intervalAffineLower_apply, intervalAffineUpper_apply]
  exact ⟨by linarith [habs_sum.1], by linarith [habs_sum.2]⟩

/-- **Sharpness of `intervalAffineUpper`**: every row bound is attained by a corner of `[l, u]`. -/
theorem exists_mem_boxSet_mulVec_apply_eq_intervalAffineUpper {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {l u : n → ℝ} (hlu : ∀ j, l j ≤ u j) (i : m) :
    ∃ x ∈ Set.boxSet l u, (A *ᵥ x) i = intervalAffineUpper A l u i := by
  classical
  let x : n → ℝ := fun j ↦ if 0 ≤ A i j then u j else l j
  refine ⟨x, fun j ↦ by dsimp [x]; split_ifs; exacts [⟨hlu j, le_rfl⟩, ⟨le_rfl, hlu j⟩], ?_⟩
  simp only [intervalAffineUpper_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply,
    Matrix.map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [x]; split_ifs with hA
  · rw [abs_of_nonneg hA]; ring
  · rw [abs_of_neg (lt_of_not_ge hA)]; ring

/-- **Sharpness of `intervalAffineLower`**: every row bound is attained by a corner of `[l, u]`. -/
theorem exists_mem_boxSet_mulVec_apply_eq_intervalAffineLower {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {l u : n → ℝ} (hlu : ∀ j, l j ≤ u j) (i : m) :
    ∃ x ∈ Set.boxSet l u, (A *ᵥ x) i = intervalAffineLower A l u i := by
  classical
  let x : n → ℝ := fun j ↦ if 0 ≤ A i j then l j else u j
  refine ⟨x, fun j ↦ by dsimp [x]; split_ifs; exacts [⟨le_rfl, hlu j⟩, ⟨hlu j, le_rfl⟩], ?_⟩
  simp only [intervalAffineLower_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply,
    Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [x]; split_ifs with hA
  · rw [abs_of_nonneg hA]; ring
  · rw [abs_of_neg (lt_of_not_ge hA)]; ring

/-- Exact identity between `intervalAffineUpper A l u i` and `Set.boxConjugate l u (A i)`. -/
theorem intervalAffineUpper_eq_boxConjugate {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {l u : n → ℝ} (hlu : ∀ j, l j ≤ u j) (i : m) :
    intervalAffineUpper A l u i = Set.boxConjugate l u (A i) := by
  rw [Set.boxConjugate_def, intervalAffineUpper_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Matrix.map_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_total 0 (A i j) with hA | hA
  · rw [abs_of_nonneg hA, max_eq_right (mul_le_mul_of_nonneg_right (hlu j) hA)]; ring
  · rw [abs_of_nonpos hA, max_eq_left (mul_le_mul_of_nonpos_right (hlu j) hA)]; ring

/-- Exact identity between `intervalAffineLower A l u i` and `-Set.boxConjugate l u (-(A i))`. -/
theorem intervalAffineLower_eq_neg_boxConjugate {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {l u : n → ℝ} (hlu : ∀ j, l j ≤ u j) (i : m) :
    intervalAffineLower A l u i = -Set.boxConjugate l u (-(A i)) := by
  rw [Set.boxConjugate_def, intervalAffineLower_apply, ← Finset.sum_neg_distrib]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Matrix.map_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.neg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_total 0 (A i j) with hA | hA
  · have hAn := neg_nonpos.mpr hA
    rw [abs_of_nonneg hA, max_eq_left (mul_le_mul_of_nonpos_right (hlu j) hAn)]; ring
  · have hAp := neg_nonneg.mpr hA
    rw [abs_of_nonpos hA, max_eq_right (mul_le_mul_of_nonneg_right (hlu j) hAp)]; ring

private lemma piLp_norm_eq_sum_of_lt_top {n : Type*} [Fintype n] {p : ℝ≥0∞}
    (hp0 : 0 < p) (hpT : p ≠ ⊤) (u : n → ℝ) :
    ‖WithLp.toLp p u‖ = (∑ j : n, |u j| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0.ne' hpT)]
  simp only [Real.norm_eq_abs]

private lemma real_holderConjugate_of_ne {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp1 : p ≠ 1) (hpT : p ≠ ⊤) : p.toReal.HolderConjugate q.toReal := by
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hpT (lt_of_le_of_ne hpq.one_le hp1.symm)
  have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hpq.ne_zero)
        (ENNReal.inv_ne_top.mpr hpq.symm.ne_zero),
      hpq.inv_add_inv_eq_one, ENNReal.toReal_one]
  exact Real.holderConjugate_iff.mpr ⟨hp_real, hinv⟩

/-- **Hölder inequality for `PiLp` norms on `n → ℝ`**: for every Hölder conjugate pair
`p.HolderConjugate q` (`p, q ∈ [1, ∞]`), `|u ⬝ᵥ v| ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp q v‖`. -/
theorem abs_dotProduct_le_piLp_norm_mul {n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp q v‖ := by
  let _ : Fact (1 ≤ p) := ⟨hpq.one_le⟩
  let _ : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  have habs : |u ⬝ᵥ v| ≤ ∑ j : n, |u j| * |v j| := by
    rw [dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
  by_cases hn : IsEmpty n
  · rw [Matrix.dotProduct_of_isEmpty, abs_zero]; positivity
  have hne : Nonempty n := not_isEmpty_iff.mp hn
  rcases eq_or_ne p 1 with rfl | hp1
  · have hq : q = ⊤ := (hpq.symm.eq_top_iff_eq_one).mpr rfl
    subst hq
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_ciSup, Finset.sum_mul]
    refine habs.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hle : |v j| ≤ ⨆ k : n, |v k| := le_ciSup (Finite.bddAbove_range fun k : n ↦ |v k|) j
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hle (abs_nonneg (u j))
  rcases eq_or_ne p ⊤ with rfl | hpT
  · have hq : q = 1 := (hpq.eq_top_iff_eq_one).mp rfl
    subst hq
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_of_L1, Finset.mul_sum]
    refine habs.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hle : |u j| ≤ ⨆ k : n, |u k| := le_ciSup (Finite.bddAbove_range fun k : n ↦ |u k|) j
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hle (abs_nonneg (v j))
  · have hqT : q ≠ ⊤ := (hpq.symm.ne_top_iff_ne_one).mpr hp1
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (real_holderConjugate_of_ne hpq hp1 hpT) (fun j _ ↦ abs_nonneg (u j))
      (fun j _ ↦ abs_nonneg (v j))
    rw [piLp_norm_eq_sum_of_lt_top hpq.pos hpT, piLp_norm_eq_sum_of_lt_top hpq.symm.pos hqT]
    exact habs.trans hholder

/-- Dual-norm $\ell_p$-ball affine lower bound `(A *ᵥ c) i - r * ‖WithLp.toLp q (A i)‖`. -/
noncomputable def lpAffineLower {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ)
    (c : n → ℝ) (r : ℝ) : m → ℝ :=
  fun i ↦ (A *ᵥ c) i - r * ‖WithLp.toLp q (A i)‖

/-- Dual-norm $\ell_p$-ball affine upper bound `(A *ᵥ c) i + r * ‖WithLp.toLp q (A i)‖`. -/
noncomputable def lpAffineUpper {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ)
    (c : n → ℝ) (r : ℝ) : m → ℝ :=
  fun i ↦ (A *ᵥ c) i + r * ‖WithLp.toLp q (A i)‖

/-- Unfolding equation for `Optimization.lpAffineLower`. -/
lemma lpAffineLower_def {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ)
    (c : n → ℝ) (r : ℝ) :
    lpAffineLower q A c r = fun i ↦ (A *ᵥ c) i - r * ‖WithLp.toLp q (A i)‖ := rfl

/-- Unfolding equation for `Optimization.lpAffineUpper`. -/
lemma lpAffineUpper_def {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ)
    (c : n → ℝ) (r : ℝ) :
    lpAffineUpper q A c r = fun i ↦ (A *ᵥ c) i + r * ‖WithLp.toLp q (A i)‖ := rfl

@[simp, grind =] lemma lpAffineLower_apply {m n : Type*} [Fintype n] (q : ℝ≥0∞)
    (A : Matrix m n ℝ) (c : n → ℝ) (r : ℝ) (i : m) :
    lpAffineLower q A c r i = (A *ᵥ c) i - r * ‖WithLp.toLp q (A i)‖ := rfl

@[simp, grind =] lemma lpAffineUpper_apply {m n : Type*} [Fintype n] (q : ℝ≥0∞)
    (A : Matrix m n ℝ) (c : n → ℝ) (r : ℝ) (i : m) :
    lpAffineUpper q A c r i = (A *ᵥ c) i + r * ‖WithLp.toLp q (A i)‖ := rfl

/-- **Dual-norm $\ell_p$-ball affine bound propagation**: `p.HolderConjugate q` and
`‖WithLp.toLp p (x - c)‖ ≤ r` imply `A *ᵥ x ∈ Set.boxSet (lpAffineLower q A c r) ...`. -/
theorem mulVec_mem_boxSet_lpAffine {m n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (A : Matrix m n ℝ) {c x : n → ℝ} {r : ℝ}
    (hx : ‖WithLp.toLp p (x - c)‖ ≤ r) :
    A *ᵥ x ∈ Set.boxSet (lpAffineLower q A c r) (lpAffineUpper q A c r) := by
  let _ : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  rw [Set.mem_boxSet_iff]
  intro i
  have hsub : (A *ᵥ x) i - (A *ᵥ c) i = (x - c) ⬝ᵥ A i := by
    calc (A *ᵥ x) i - (A *ᵥ c) i = ∑ j, A i j * x j - ∑ j, A i j * c j := rfl
      _ = ∑ j, (x j - c j) * A i j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have habs : |(A *ᵥ x) i - (A *ᵥ c) i| ≤ r * ‖WithLp.toLp q (A i)‖ := by
    rw [hsub]
    exact (abs_dotProduct_le_piLp_norm_mul hpq (x - c) (A i)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [abs_le] at habs
  rw [lpAffineLower_apply, lpAffineUpper_apply]
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private lemma exists_piLp_norm_le_dotProduct_eq {n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (a : n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ d : n → ℝ, ‖WithLp.toLp p d‖ ≤ r ∧ a ⬝ᵥ d = r * ‖WithLp.toLp q a‖ := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hpq.one_le⟩
  let _ : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  by_cases ha : a = 0
  · refine ⟨0, ?_, by simp [ha]⟩
    have h0 : WithLp.toLp p (0 : n → ℝ) = 0 := rfl
    rwa [h0, norm_zero]
  have hne_idx : ∃ j₀ : n, a j₀ ≠ 0 := Function.ne_iff.mp ha
  have hne : Nonempty n := ⟨hne_idx.choose⟩
  let sgn : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
  have hsgn_abs : ∀ t, |sgn t| = 1 := fun t ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ t, t * sgn t = |t| := fun t ↦ by
    dsimp [sgn]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  rcases eq_or_ne p 1 with rfl | hp1
  · have hq : q = ⊤ := (hpq.symm.eq_top_iff_eq_one).mpr rfl
    subst hq
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : n ↦ |a j|)
    let d : n → ℝ := fun j ↦ if j = j₀ then r * sgn (a j₀) else 0
    refine ⟨d, ?_, ?_⟩
    · rw [PiLp.norm_eq_of_L1]
      simp only [Real.norm_eq_abs, d]
      have hite : ∀ j : n, |if j = j₀ then r * sgn (a j₀) else 0| =
          if j = j₀ then |r * sgn (a j₀)| else 0 := fun j ↦ by split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ j₀ (fun _ ↦ |r * sgn (a j₀)|)]
      simp [Finset.mem_univ, abs_mul, abs_of_nonneg hr, hsgn_abs]
    · have hsup : ‖WithLp.toLp ⊤ a‖ = |a j₀| := by
        rw [PiLp.norm_eq_ciSup]
        refine le_antisymm (ciSup_le fun j ↦ ?_)
          (le_ciSup_of_le (Finite.bddAbove_range _) j₀ (by simp [Real.norm_eq_abs]))
        rw [PiLp.toLp_apply, Real.norm_eq_abs, ← hj₀]
        exact Finset.le_sup' (fun k : n ↦ |a k|) (Finset.mem_univ j)
      rw [hsup, dotProduct]
      have hite : ∀ j : n, a j * d j = if j = j₀ then a j * (r * sgn (a j₀)) else 0 := fun j ↦ by
        dsimp [d]; split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ j₀ (fun j ↦ a j * (r * sgn (a j₀)))]
      simp only [Finset.mem_univ, ↓reduceIte]
      calc a j₀ * (r * sgn (a j₀)) = r * (a j₀ * sgn (a j₀)) := by ring
        _ = r * |a j₀| := by rw [hsgn_mul]
  rcases eq_or_ne p ⊤ with rfl | hpT
  · have hq : q = 1 := (hpq.eq_top_iff_eq_one).mp rfl
    subst hq
    let d : n → ℝ := fun j ↦ r * sgn (a j)
    refine ⟨d, ?_, ?_⟩
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ by simp [d, abs_of_nonneg hr, hsgn_abs]
    · rw [PiLp.norm_eq_of_L1]
      simp only [Real.norm_eq_abs, dotProduct, d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc a j * (r * sgn (a j)) = r * (a j * sgn (a j)) := by ring
        _ = r * |a j| := by rw [hsgn_mul]
  · have hqT : q ≠ ⊤ := (hpq.symm.ne_top_iff_ne_one).mpr hp1
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hpq.ne_zero hpT
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hpq.symm.ne_zero hqT
    have hreal_pq := real_holderConjugate_of_ne hpq hp1 hpT
    let s : ℝ := ‖WithLp.toLp q a‖
    have hs_pos : 0 < s := norm_pos_iff.mpr fun h0 ↦ ha (funext fun j ↦ by
      simpa using congrFun (congrArg WithLp.ofLp h0) j)
    have hs_pow : ∑ j : n, (|a j| / s) ^ q.toReal = 1 := by
      have hs_eq : s = (∑ j : n, |a j| ^ q.toReal) ^ (1 / q.toReal) :=
        piLp_norm_eq_sum_of_lt_top hpq.symm.pos hqT a
      have hsum_pos : 0 < ∑ j : n, |a j| ^ q.toReal :=
        Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          ⟨hne_idx.choose, Finset.mem_univ _,
            Real.rpow_pos_of_pos (abs_pos.mpr hne_idx.choose_spec) _⟩
      have hsq : s ^ q.toReal = ∑ j : n, |a j| ^ q.toReal := by
        rw [hs_eq, ← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      simp only [Real.div_rpow (abs_nonneg _) hs_pos.le, ← Finset.sum_div]
      rw [hsq, div_self hsum_pos.ne']
    have hexp : (q.toReal - 1) * p.toReal = q.toReal := by
      have hmul := hreal_pq.inv_add_inv_eq_one
      field_simp [hp_pos.ne', hq_pos.ne'] at hmul
      linarith
    let d : n → ℝ := fun j ↦ r * sgn (a j) * (|a j| / s) ^ (q.toReal - 1)
    refine ⟨d, ?_, ?_⟩
    · rw [piLp_norm_eq_sum_of_lt_top hpq.pos hpT]
      have hsum_d : ∑ j : n, |d j| ^ p.toReal = r ^ p.toReal := by
        calc ∑ j : n, |d j| ^ p.toReal
          _ = ∑ j : n, (r * (|a j| / s) ^ (q.toReal - 1)) ^ p.toReal :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hrp : 0 ≤ (|a j| / s) ^ (q.toReal - 1) :=
                  Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs_pos.le) _
                simp [d, abs_mul, abs_of_nonneg hr, hsgn_abs, abs_of_nonneg hrp]
          _ = ∑ j : n, r ^ p.toReal * (|a j| / s) ^ q.toReal :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Real.mul_rpow hr (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs_pos.le) _),
                  ← Real.rpow_mul (div_nonneg (abs_nonneg _) hs_pos.le), hexp]
          _ = r ^ p.toReal := by rw [← Finset.mul_sum, hs_pow, mul_one]
      rw [hsum_d, ← Real.rpow_mul hr, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    · rw [dotProduct]
      calc ∑ j : n, a j * d j
        _ = ∑ j : n, r * |a j| * (|a j| / s) ^ (q.toReal - 1) :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp [d]
              calc a j * (r * sgn (a j) * (|a j| / s) ^ (q.toReal - 1))
                _ = r * (a j * sgn (a j)) * (|a j| / s) ^ (q.toReal - 1) := by ring
                _ = r * |a j| * (|a j| / s) ^ (q.toReal - 1) := by rw [hsgn_mul]
        _ = r * s * ∑ j : n, (|a j| / s) ^ q.toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases haj : a j = 0
            · simp [haj, Real.zero_rpow hq_pos.ne']
            · have hpow : (|a j| / s) ^ (q.toReal - 1) =
                  (|a j| / s) ^ q.toReal / (|a j| / s) := by
                rw [Real.rpow_sub (div_pos (abs_pos.mpr haj) hs_pos), Real.rpow_one]
              rw [hpow]; field_simp [hs_pos.ne', abs_ne_zero.mpr haj]
        _ = r * s := by rw [hs_pow, mul_one]

/-- **Sharpness of `lpAffineUpper`**: every row bound is attained inside the $\ell_p$-ball. -/
theorem exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineUpper {m n : Type*} [Fintype n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (A : Matrix m n ℝ) (c : n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (i : m) :
    ∃ x : n → ℝ, ‖WithLp.toLp p (x - c)‖ ≤ r ∧ (A *ᵥ x) i = lpAffineUpper q A c r i := by
  obtain ⟨d, hd_norm, hd_dot⟩ := exists_piLp_norm_le_dotProduct_eq hpq (A i) hr
  refine ⟨c + d, by simpa using hd_norm, ?_⟩
  rw [lpAffineUpper_apply, Matrix.mulVec_add, Pi.add_apply,
    show (A *ᵥ d) i = A i ⬝ᵥ d from rfl, hd_dot]

/-- **Sharpness of `lpAffineLower`**: every row bound is attained inside the $\ell_p$-ball. -/
theorem exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineLower {m n : Type*} [Fintype n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (A : Matrix m n ℝ) (c : n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (i : m) :
    ∃ x : n → ℝ, ‖WithLp.toLp p (x - c)‖ ≤ r ∧ (A *ᵥ x) i = lpAffineLower q A c r i := by
  obtain ⟨d, hd_norm, hd_dot⟩ := exists_piLp_norm_le_dotProduct_eq hpq (A i) hr
  refine ⟨c - d, ?_, ?_⟩
  · have hneg : WithLp.toLp p ((c - d) - c) = -WithLp.toLp p d := by ext j; simp
    let _ : Fact (1 ≤ p) := ⟨hpq.one_le⟩
    simpa [hneg, norm_neg] using hd_norm
  · rw [lpAffineLower_apply, Matrix.mulVec_sub, Pi.sub_apply,
      show (A *ᵥ d) i = A i ⬝ᵥ d from rfl, hd_dot]

/-- Elementwise maximum `fun i ↦ max (x i) (y i)` of two vectors. -/
def vecMax {n : Type*} (x y : n → ℝ) : n → ℝ := fun i ↦ max (x i) (y i)

/-- Unfolding equation for `Optimization.vecMax`. -/
lemma vecMax_def {n : Type*} (x y : n → ℝ) : vecMax x y = fun i ↦ max (x i) (y i) := rfl

@[simp, grind =] lemma vecMax_apply {n : Type*} (x y : n → ℝ) (i : n) :
    vecMax x y i = max (x i) (y i) := rfl

/-- **Elementwise `max` bound propagation**: `x ∈ Set.boxSet l_x u_x` and `y ∈ Set.boxSet l_y u_y`
imply `vecMax x y ∈ Set.boxSet (vecMax l_x l_y) (vecMax u_x u_y)`. -/
theorem vecMax_mem_boxSet {n : Type*} {x y l_x u_x l_y u_y : n → ℝ}
    (hx : x ∈ Set.boxSet l_x u_x) (hy : y ∈ Set.boxSet l_y u_y) :
    vecMax x y ∈ Set.boxSet (vecMax l_x l_y) (vecMax u_x u_y) := by
  rw [Set.mem_boxSet_iff] at hx hy ⊢
  exact fun i ↦ ⟨max_le_max (hx i).1 (hy i).1, max_le_max (hx i).2 (hy i).2⟩

end AffineBoundPropagation

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Rank-one lift vs strict SDP relaxation witness on `Fin 2`**: `M₀ = vecMulVec z z` attains
`(diffSqMat * M₀).trace = 2`, while `M₁ = M₀ + 1` is `rankOneLift`-feasible with `M₁ ≠ M₀` and
strictly larger trace `6 > 2`. -/
theorem rankOneLift_strict_relaxation_witness_fin_two :
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    let z : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim x y
    let M₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.vecMulVec z z
    let M₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := M₀ + 1
    (Matrix.rankOneLift M₀ z).PosSemidef ∧ (Matrix.diffSqMat (Fin 2) * M₀).trace = 2 ∧
      (Matrix.rankOneLift M₁ z).PosSemidef ∧ M₁ ≠ M₀ ∧
      (x - y) ⬝ᵥ (x - y) < (Matrix.diffSqMat (Fin 2) * M₁).trace ∧
      (Matrix.diffSqMat (Fin 2) * M₁).trace = 6 := by
  intro x y z M₀ M₁
  have htr0 : (Matrix.diffSqMat (Fin 2) * M₀).trace = 2 := by
    rw [Matrix.trace_diffSqMat_mul_vecMulVec]; norm_num [x, y, dotProduct, Fin.sum_univ_two]
  have hM1 : (Matrix.rankOneLift M₁ z).PosSemidef := by
    rw [Matrix.rankOneLift_posSemidef_iff]
    have h1 : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosSemidef :=
      Matrix.PosDef.one.posSemidef
    simpa [M₁, M₀] using h1
  have hne : M₁ ≠ M₀ := fun h ↦ by
    have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0); simp [M₁] at h00
  have hdiff_tr : (Matrix.diffSqMat (Fin 2)).trace = 4 := by
    simp [Matrix.trace, Matrix.diffSqMat_def]; norm_num
  have htr1 : (Matrix.diffSqMat (Fin 2) * M₁).trace = 6 := by
    rw [show M₁ = M₀ + 1 from rfl, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr0, hdiff_tr]
    norm_num
  have hxy : (x - y) ⬝ᵥ (x - y) = 2 := by norm_num [x, y, dotProduct, Fin.sum_univ_two]
  exact ⟨Matrix.posSemidef_rankOneLift_self z, htr0, hM1, hne, by linarith, htr1⟩

/-- **RLT box recovery and sharpness witnesses on `Fin 2`**: positive interior box point,
degenerate-box `l = u = 0` failure without `rankOneLift`, and single-inequality `rltCrossMat`
failure without `rltUpperMat`/`rankOneLift`. -/
theorem rlt_box_recovery_and_sharpness_witness_fin_two :
    (let l : Fin 2 → ℝ := ![0, 0]
     let u : Fin 2 → ℝ := ![1, 2]
     let z : Fin 2 → ℝ := ![1 / 2, 1]
     let M := Matrix.vecMulVec z z
     z ∈ Set.boxSet l u ∧ (Matrix.rankOneLift M z).PosSemidef ∧
       (∀ i j, 0 ≤ Matrix.rltUpperMat u z M i j) ∧
       (∀ i j, 0 ≤ Matrix.rltLowerMat l z M i j) ∧
       (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j)) ∧
    (let l : Fin 2 → ℝ := ![0, 0]
     let u : Fin 2 → ℝ := ![0, 0]
     let z : Fin 2 → ℝ := ![1, 0]
     let M : Matrix (Fin 2) (Fin 2) ℝ := 0
     (∀ i j, 0 ≤ Matrix.rltUpperMat u z M i j) ∧
       (∀ i j, 0 ≤ Matrix.rltLowerMat l z M i j) ∧
       (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j) ∧
       ¬ (Matrix.rankOneLift M z).PosSemidef ∧ z ∉ Set.boxSet l u) ∧
    (let l : Fin 2 → ℝ := ![0, 0]
     let u : Fin 2 → ℝ := ![1, 1]
     let z : Fin 2 → ℝ := ![2, 0]
     let M : Matrix (Fin 2) (Fin 2) ℝ := 0
     (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j) ∧
       ¬ (Matrix.rankOneLift M z).PosSemidef ∧ z ∉ Set.boxSet l u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l u z M
    have hz : z ∈ Set.boxSet l u := by
      rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l, u, z]
    obtain ⟨h1, h2, h3, h4⟩ := Matrix.rltMat_nonneg_of_mem_boxSet hz
    exact ⟨hz, h4, h1, h2, h3⟩
  · intro l u z M
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun h ↦ ?_, fun hz ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltUpperMat_apply, u, z, M]
    · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltLowerMat_apply, l, z, M]
    · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltCrossMat_apply, l, u, z, M]
    · have h0 := Matrix.diag_sq_le_of_posSemidef_rankOneLift h 0; norm_num [z, M] at h0
    · rw [Set.mem_boxSet_iff] at hz; have h0 := (hz 0).2; norm_num [u, z] at h0
  · intro l u z M
    refine ⟨fun i j ↦ ?_, fun h ↦ ?_, fun hz ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltCrossMat_apply, l, u, z, M]
    · have h0 := Matrix.diag_sq_le_of_posSemidef_rankOneLift h 0; norm_num [z, M] at h0
    · rw [Set.mem_boxSet_iff] at hz; have h0 := (hz 0).2; norm_num [u, z] at h0

/-- **PLANET tightening and varying-threshold sharpness witness**: on `Fin 2`, the PLANET secant
strictly tightens `u_y` and satisfies the lifted PLANET–RLT inequality; conversely, varying
`l ∈ [0, 2]` with `u_y = max u_x u_l` violates the naive secant at `(x, l) = (0, 2)`. -/
theorem planet_tightening_and_varying_threshold_witness :
    (let l_x : Fin 2 → ℝ := ![-1, 0]
     let u_x : Fin 2 → ℝ := ![1, 2]
     let l : Fin 2 → ℝ := ![0, 1]
     let l_y : Fin 2 → ℝ := ![0, 1]
     let u_y : Fin 2 → ℝ := ![1, 2]
     let x : Fin 2 → ℝ := ![0, 3 / 2]
     let y := vecMax x l
     let E := Matrix.diagonal (fun k ↦ planetSlope (l_x k) (u_x k) (l_y k) (u_y k))
     let c := fun k ↦ planetOffset (l_x k) (u_x k) (l_y k) (u_y k)
     let z := Sum.elim (Sum.elim y x) l
     let M := Matrix.vecMulVec z z
     (∀ i, y i ≤ E i i * x i + c i ∧ E i i * x i + c i < u_y i) ∧
       (∀ i j, 0 ≤ (u_x j * E i i) * x i + c i * u_x j - c i * x j - u_x j * y i +
         (Matrix.planetRltTraceMat E i j * M).trace)) ∧
    (let l_x : ℝ := 0; let u_x : ℝ := 1; let l_l : ℝ := 0; let u_l : ℝ := 2
     let l_y := max l_x l_l; let u_y := max u_x u_l; let x : ℝ := 0; let l : ℝ := 2
     l_x ≤ x ∧ x ≤ u_x ∧ l_l ≤ l ∧ l ≤ u_l ∧
       planetSlope l_x u_x l_y u_y * x + planetOffset l_x u_x l_y u_y < max x l) := by
  refine ⟨?_, ?_⟩
  · intro l_x u_x l l_y u_y x y E c z M
    have hx : x ∈ Set.boxSet l_x u_x := by
      rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l_x, u_x, x]
    have hly : ∀ i, max (l_x i) (l i) ≤ l_y i := fun i ↦ by fin_cases i <;> norm_num [l_x, l, l_y]
    have huy : ∀ i, max (u_x i) (l i) ≤ u_y i := fun i ↦ by fin_cases i <;> norm_num [u_x, l, u_y]
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j ↦ ?_⟩
    · simpa [E, c, y, vecMax_apply] using max_le_planetSlope_mul_add (hx i) (hly i) (huy i)
    · fin_cases i <;>
        norm_num [E, c, planetOffset_def, planetSlope, l_x, u_x, l_y, u_y, x]
    · exact planetRlt_lifted_nonneg_of_eq_max (vecMax_def x l) hx hly huy i j
  · intro l_x u_x l_l u_l l_y u_y x l
    refine ⟨by norm_num [l_x, x], by norm_num [x, u_x],
      by norm_num [l_l, l], by norm_num [l, u_l], ?_⟩
    norm_num [planetOffset_def, planetSlope, l_x, u_x, l_l, u_l, l_y, u_y, x, l]

/-- **Dual-norm $\ell_p$-ball affine propagation witness on `Fin 2`**: for
`A = Matrix.of ![![(1 : ℝ), 1], ![1, -1]]`, `c = 0`, `r = 1`, row-0 upper bounds for
`p = 1, 2, ∞` satisfy `1 < √2 < 2` with attainment. -/
theorem lp_affine_propagation_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
    let c : Fin 2 → ℝ := 0
    lpAffineUpper ⊤ A c 1 0 = 1 ∧ lpAffineUpper 2 A c 1 0 = √2 ∧
      lpAffineUpper 1 A c 1 0 = 2 ∧
      lpAffineUpper ⊤ A c 1 0 < lpAffineUpper 2 A c 1 0 ∧
      lpAffineUpper 2 A c 1 0 < lpAffineUpper 1 A c 1 0 ∧
      (∃ x₁ : Fin 2 → ℝ, ‖WithLp.toLp 1 (x₁ - c)‖ ≤ 1 ∧ (A *ᵥ x₁) 0 = lpAffineUpper ⊤ A c 1 0) ∧
      (∃ x₂ : Fin 2 → ℝ, ‖WithLp.toLp 2 (x₂ - c)‖ ≤ 1 ∧ (A *ᵥ x₂) 0 = lpAffineUpper 2 A c 1 0) ∧
      (∃ xᵢ : Fin 2 → ℝ, ‖WithLp.toLp ⊤ (xᵢ - c)‖ ≤ 1 ∧ (A *ᵥ xᵢ) 0 = lpAffineUpper 1 A c 1 0) := by
  intro A c
  have h1 : lpAffineUpper ⊤ A c 1 0 = 1 := by
    rw [lpAffineUpper_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add, one_mul,
      PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> norm_num [A])
      (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num [A]))
  have h2 : lpAffineUpper 2 A c 1 0 = √2 := by
    rw [lpAffineUpper_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add, one_mul,
      PiLp.norm_eq_of_L2]
    norm_num [A, Fin.sum_univ_two]
  have hinf : lpAffineUpper 1 A c 1 0 = 2 := by
    rw [lpAffineUpper_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add, one_mul,
      PiLp.norm_eq_of_L1]
    norm_num [A, Fin.sum_univ_two]
  have hlt1 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : √2 < (2 : ℝ) := by
    calc √2 < √(2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  exact ⟨h1, h2, hinf, by linarith, by linarith,
    exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineUpper inferInstance A c zero_le_one 0,
    exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineUpper inferInstance A c zero_le_one 0,
    exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineUpper ENNReal.HolderConjugate.symm A c
      zero_le_one 0⟩

end Witnesses

end Optimization
