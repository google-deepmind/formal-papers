module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Effective Rank, PSD Spectral Trace Inequalities, and Augmented Moment Matrices

This module develops spectral trace-rank inequalities and the effective rank
$\mathrm{r}_{\mathrm{eff}}(A) = (\mathrm{tr}\, A)^2 / \mathrm{tr}(A^2)$ for real
positive-semidefinite matrices, diagonal-scaling rank invariance helpers, and the augmented moment
matrix block Schur-complement equivalence.

## Main declarations

- **Spectral trace and rank bounds for real PSD matrices**:
  `Matrix.PosSemidef.rank_eq_card_pos_eigenvalues`,
  `Matrix.PosSemidef.l2_opNorm_smul_one_sub_posSemidef`,
  `Matrix.PosSemidef.trace_mul_le_l2_opNorm_mul_trace`,
  `Matrix.PosSemidef.l2_opNorm_le_trace`,
  `Matrix.PosSemidef.l2_opNorm_sq_le_trace_sq`,
  `Matrix.PosSemidef.trace_sq_le_l2_opNorm_mul_trace`,
  `Matrix.PosSemidef.sq_trace_le_rank_mul_trace_sq`,
  `Matrix.PosSemidef.spectral_concentration_bounds`.
- **Effective rank and diagonal-scaling rank helpers**:
  `Matrix.effectiveRank`, `Matrix.effectiveRank_def`, `Matrix.effectiveRank_zero`,
  `Matrix.effectiveRank_smul`, `Matrix.effectiveRank_transpose`, `Matrix.effectiveRank_one`,
  `Matrix.PosSemidef.effectiveRank_nonneg`, `Matrix.PosSemidef.one_le_effectiveRank`,
  `Matrix.PosSemidef.effectiveRank_le_rank`,
  `Matrix.rank_diagonal_mul_of_ne_zero`, `Matrix.rank_mul_diagonal_of_ne_zero`.
- **Augmented moment matrix and block Schur equivalence**:
  `Matrix.augmentedMoment`, `Matrix.augmentedMoment_def`,
  `Matrix.augmentedMoment_inl_inl`, `Matrix.augmentedMoment_inl_inr`,
  `Matrix.augmentedMoment_inr_inl`, `Matrix.augmentedMoment_inr_inr`,
  `Matrix.isSymm_augmentedMoment_iff`, `Matrix.augmentedMoment_eq_mul_fromBlocks_mul`,
  `Matrix.augmentedMoment_quadForm`, `Matrix.posSemidef_augmentedMoment_iff`.
- **Non-vacuity and separation witnesses on `Fin 2`**:
  `Matrix.effectiveRank_one_fin_two`,
  `Matrix.exists_posSemidef_effectiveRank_strict_between_fin_two`,
  `Matrix.exists_augmentedMoment_posSemidef_and_not_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Spectral trace and rank inequalities for real PSD matrices -/

section SpectralTraceRank

variable {n : Type*} [Fintype n]

/-- For a real positive-semidefinite matrix `A`, its rank equals the number of strictly positive
eigenvalues. -/
theorem PosSemidef.rank_eq_card_pos_eigenvalues [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    A.rank = (Finset.univ.filter (fun i ↦ 0 < hA.isHermitian.eigenvalues i)).card := by
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ (hA.eigenvalues_nonneg i).lt_of_ne' h, ne_of_gt⟩

/-- For a real positive-semidefinite matrix `A`, every eigenvalue is bounded above by the Euclidean
operator norm `‖A‖`. -/
private lemma PosSemidef.eigenvalues_le_l2_opNorm [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (i : n) :
    open scoped Matrix.Norms.L2Operator in
    hA.isHermitian.eigenvalues i ≤ ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  calc hA.isHermitian.eigenvalues i
      = ‖hA.isHermitian.eigenvalues i‖ := (Real.norm_of_nonneg (hA.eigenvalues_nonneg i)).symm
    _ ≤ ‖hA.isHermitian.eigenvalues‖ := norm_le_pi_norm hA.isHermitian.eigenvalues i

/-- For a real positive-semidefinite matrix `A`, the matrix `‖A‖ • 1 - A` is positive semidefinite
(with `‖A‖` the Euclidean operator norm). -/
theorem PosSemidef.l2_opNorm_smul_one_sub_posSemidef [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    open scoped Matrix.Norms.L2Operator in
    (‖A‖ • (1 : Matrix n n ℝ) - A).PosSemidef := by
  open scoped Matrix.Norms.L2Operator in
  let U := hA.isHermitian.eigenvectorUnitary
  have hsub :
      ‖A‖ • (1 : Matrix n n ℝ) - A =
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
          (diagonal fun i ↦ ‖A‖ - hA.isHermitian.eigenvalues i) := by
    have hdiag :
        diagonal (fun i ↦ ‖A‖ - hA.isHermitian.eigenvalues i) =
          ‖A‖ • (1 : Matrix n n ℝ) - diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_sub, map_smul, map_one, ← hA.isHermitian.spectral_theorem]
  rw [hsub, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  have hD : (diagonal fun i ↦ ‖A‖ - hA.isHermitian.eigenvalues i).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i ↦ sub_nonneg.mpr (hA.eigenvalues_le_l2_opNorm i)
  exact hD.mul_mul_conjTranspose_same (U : Matrix n n ℝ)

/-- For real positive-semidefinite matrices `A` and `D`, `(A * D).trace ≤ ‖A‖ * D.trace` under the
Euclidean operator norm. -/
theorem PosSemidef.trace_mul_le_l2_opNorm_mul_trace [DecidableEq n] {A D : Matrix n n ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    open scoped Matrix.Norms.L2Operator in
    (A * D).trace ≤ ‖A‖ * D.trace := by
  open scoped Matrix.Norms.L2Operator in
  have hnonneg : 0 ≤ ((‖A‖ • (1 : Matrix n n ℝ) - A) * D).trace :=
    hA.l2_opNorm_smul_one_sub_posSemidef.trace_mul_nonneg hD
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul]
    at hnonneg
  linarith

/-- The Euclidean operator norm of a real positive-semidefinite matrix is at most its trace. -/
theorem PosSemidef.l2_opNorm_le_trace [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    open scoped Matrix.Norms.L2Operator in
    ‖A‖ ≤ A.trace := by
  open scoped Matrix.Norms.L2Operator in
  simpa using hA.l2_opNorm_pow_le_re_trace_pow 1 (by simp)

/-- The squared Euclidean operator norm of a real positive-semidefinite matrix is at most
`(A * A).trace`. -/
theorem PosSemidef.l2_opNorm_sq_le_trace_sq [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    open scoped Matrix.Norms.L2Operator in
    ‖A‖ ^ 2 ≤ (A * A).trace := by
  open scoped Matrix.Norms.L2Operator in
  simpa [sq] using hA.l2_opNorm_pow_le_re_trace_pow 2 (by simp)

/-- For a real positive-semidefinite matrix `A`, `(A * A).trace ≤ ‖A‖ * A.trace`. -/
theorem PosSemidef.trace_sq_le_l2_opNorm_mul_trace [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    open scoped Matrix.Norms.L2Operator in
    (A * A).trace ≤ ‖A‖ * A.trace :=
  hA.trace_mul_le_l2_opNorm_mul_trace hA

/-- For a real positive-semidefinite matrix `A`, `A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace`. -/
theorem PosSemidef.sq_trace_le_rank_mul_trace_sq {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  classical
  let S := Finset.univ.filter (fun i : n ↦ 0 < hA.isHermitian.eigenvalues i)
  have htr : A.trace = ∑ i ∈ S, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hle : hA.isHermitian.eigenvalues i ≤ 0 := by
      simpa [S] using hi
    exact le_antisymm hle (hA.eigenvalues_nonneg i)
  have hsq : (A * A).trace = ∑ i ∈ S, (hA.isHermitian.eigenvalues i) ^ 2 := by
    rw [← sq, hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hle : hA.isHermitian.eigenvalues i ≤ 0 := by
      simpa [S] using hi
    have h0 : hA.isHermitian.eigenvalues i = 0 := le_antisymm hle (hA.eigenvalues_nonneg i)
    simp [h0]
  rw [htr, hsq, hA.rank_eq_card_pos_eigenvalues]
  exact sq_sum_le_card_mul_sum_sq (s := S) (f := hA.isHermitian.eigenvalues)

/-- Normalized spectral concentration inequalities for a real positive-semidefinite matrix `A` with
strictly positive trace: letting `ℓ = ‖A‖ / A.trace` and `β = (A * A).trace / A.trace ^ 2`, one has
`ℓ ^ 2 ≤ β ≤ ℓ ≤ 1` and `1 ≤ (A.rank : ℝ) * β`. -/
theorem PosSemidef.spectral_concentration_bounds [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (htr : 0 < A.trace) :
    open scoped Matrix.Norms.L2Operator in
    (‖A‖ / A.trace) ^ 2 ≤ (A * A).trace / A.trace ^ 2 ∧
      (A * A).trace / A.trace ^ 2 ≤ ‖A‖ / A.trace ∧
      ‖A‖ / A.trace ≤ 1 ∧
      1 ≤ (A.rank : ℝ) * ((A * A).trace / A.trace ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  have htr2 : 0 < A.trace ^ 2 := sq_pos_of_pos htr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow]
    exact div_le_div_of_nonneg_right hA.l2_opNorm_sq_le_trace_sq htr2.le
  · calc (A * A).trace / A.trace ^ 2
        ≤ (‖A‖ * A.trace) / A.trace ^ 2 :=
          div_le_div_of_nonneg_right hA.trace_sq_le_l2_opNorm_mul_trace htr2.le
      _ = ‖A‖ / A.trace := by
          rw [sq, mul_div_mul_right _ _ htr.ne']
  · exact (div_le_one htr).mpr hA.l2_opNorm_le_trace
  · rw [← mul_div_assoc]
    exact (one_le_div htr2).mpr hA.sq_trace_le_rank_mul_trace_sq

end SpectralTraceRank

/-! ### 2. Effective rank and diagonal-scaling rank invariance -/

section EffectiveRank

variable {n : Type*} [Fintype n]

/-- The effective (stable/numerical) rank `A.trace ^ 2 / (A * A).trace` of a square real matrix
`A`. When `(A * A).trace = 0`, this evaluates to `0` by real division convention. -/
noncomputable def effectiveRank (A : Matrix n n ℝ) : ℝ :=
  A.trace ^ 2 / (A * A).trace

/-- Definitional formula for `Matrix.effectiveRank`. -/
theorem effectiveRank_def (A : Matrix n n ℝ) :
    effectiveRank A = A.trace ^ 2 / (A * A).trace :=
  rfl

/-- The effective rank of the zero matrix is `0`. -/
@[simp, grind =]
theorem effectiveRank_zero : effectiveRank (0 : Matrix n n ℝ) = 0 := by
  simp [effectiveRank]

/-- Scaling a matrix by any nonzero real scalar leaves its effective rank unchanged. -/
theorem effectiveRank_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) :
    effectiveRank (c • A) = effectiveRank A := by
  rw [effectiveRank_def, effectiveRank_def, trace_smul, smul_eq_mul, mul_pow,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Transposing a square real matrix preserves its effective rank. -/
@[simp, grind =]
theorem effectiveRank_transpose (A : Matrix n n ℝ) :
    effectiveRank Aᵀ = effectiveRank A := by
  rw [effectiveRank_def, effectiveRank_def, trace_transpose, ← transpose_mul, trace_transpose]

/-- On a nonempty finite index type `n`, the effective rank of the identity matrix equals
`Fintype.card n`. -/
theorem effectiveRank_one [DecidableEq n] [Nonempty n] :
    effectiveRank (1 : Matrix n n ℝ) = Fintype.card n := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [effectiveRank_def, Matrix.mul_one, trace_one, sq, mul_div_cancel_right₀ _ hcard]

/-- The effective rank of any real positive-semidefinite matrix is nonnegative. -/
theorem PosSemidef.effectiveRank_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    0 ≤ effectiveRank A :=
  div_nonneg (sq_nonneg _) (hA.trace_mul_nonneg hA)

/-- Every real positive-semidefinite matrix with strictly positive trace has effective rank at
least `1`. -/
theorem PosSemidef.one_le_effectiveRank {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (htr : 0 < A.trace) :
    1 ≤ effectiveRank A := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hAA_nn : 0 ≤ (A * A).trace := hA.trace_mul_nonneg hA
  have hAA_pos : 0 < (A * A).trace := by
    refine hAA_nn.lt_of_ne' fun h0 ↦ ?_
    have hsq := hA.sq_trace_le_rank_mul_trace_sq
    rw [h0, mul_zero] at hsq
    exact not_lt_of_ge hsq (sq_pos_of_pos htr)
  rw [effectiveRank_def, one_le_div hAA_pos]
  calc (A * A).trace
      ≤ ‖A‖ * A.trace := hA.trace_sq_le_l2_opNorm_mul_trace
    _ ≤ A.trace * A.trace := mul_le_mul_of_nonneg_right hA.l2_opNorm_le_trace htr.le
    _ = A.trace ^ 2 := (sq _).symm

/-- For every real positive-semidefinite matrix `A`, `effectiveRank A ≤ (A.rank : ℝ)`. -/
theorem PosSemidef.effectiveRank_le_rank {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    effectiveRank A ≤ (A.rank : ℝ) := by
  by_cases h0 : (A * A).trace = 0
  · rw [effectiveRank_def, h0, div_zero]
    exact Nat.cast_nonneg _
  · have hpos : 0 < (A * A).trace := (hA.trace_mul_nonneg hA).lt_of_ne' h0
    rw [effectiveRank_def, div_le_iff₀ hpos]
    exact hA.sq_trace_le_rank_mul_trace_sq

end EffectiveRank

section DiagonalRankHelpers

/-- Left multiplication by a diagonal matrix with all diagonal entries nonzero over an integral
domain preserves matrix rank. -/
theorem rank_diagonal_mul_of_ne_zero {R m n : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [DecidableEq m] [Finite n] {d : m → R} (hd : ∀ i, d i ≠ 0) (M : Matrix m n R) :
    (diagonal d * M).rank = M.rank := by
  refine rank_mul_eq_right_of_det_ne_zero (diagonal d) M ?_
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i

/-- Right multiplication by a diagonal matrix with all diagonal entries nonzero over an integral
domain preserves matrix rank. -/
theorem rank_mul_diagonal_of_ne_zero {R m n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] {d : n → R} (hd : ∀ j, d j ≠ 0) (M : Matrix m n R) :
    (M * diagonal d).rank = M.rank := by
  refine rank_mul_eq_left_of_det_ne_zero (diagonal d) M ?_
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hd j

end DiagonalRankHelpers

/-! ### 3. Augmented moment matrix and block Schur equivalence -/

section AugmentedMoment

/-- The augmented second-moment block matrix `[[1, xᵀ], [x, Y]]` indexed by `Unit ⊕ n`. -/
def augmentedMoment {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  fromBlocks 1 (Matrix.of fun _ j ↦ x j) (Matrix.of fun i _ ↦ x i) Y

/-- Definitional block formula for `Matrix.augmentedMoment`. -/
theorem augmentedMoment_def {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) :
    augmentedMoment x Y =
      fromBlocks 1 (Matrix.of fun _ j ↦ x j) (Matrix.of fun i _ ↦ x i) Y :=
  rfl

/-- Top-left block entry of `Matrix.augmentedMoment`. -/
@[simp, grind =]
theorem augmentedMoment_inl_inl {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) (u v : Unit) :
    augmentedMoment x Y (Sum.inl u) (Sum.inl v) = 1 := by
  simp [augmentedMoment, Subsingleton.elim u v]

/-- Top-right block entry of `Matrix.augmentedMoment`. -/
@[simp, grind =]
theorem augmentedMoment_inl_inr {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) (u : Unit) (j : n) :
    augmentedMoment x Y (Sum.inl u) (Sum.inr j) = x j :=
  rfl

/-- Bottom-left block entry of `Matrix.augmentedMoment`. -/
@[simp, grind =]
theorem augmentedMoment_inr_inl {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) (i : n) (v : Unit) :
    augmentedMoment x Y (Sum.inr i) (Sum.inl v) = x i :=
  rfl

/-- Bottom-right block entry of `Matrix.augmentedMoment`. -/
@[simp, grind =]
theorem augmentedMoment_inr_inr {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) (i j : n) :
    augmentedMoment x Y (Sum.inr i) (Sum.inr j) = Y i j :=
  rfl

/-- The augmented moment matrix `augmentedMoment x Y` is symmetric if and only if `Y` is
symmetric. -/
@[simp, grind =]
theorem isSymm_augmentedMoment_iff {n : Type*} (x : n → ℝ) (Y : Matrix n n ℝ) :
    (augmentedMoment x Y).IsSymm ↔ Y.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hij := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.transpose_apply] using hij
  · ext a b
    cases a <;> cases b
    · simp only [Matrix.transpose_apply, augmentedMoment_inl_inl]
    · simp only [Matrix.transpose_apply, augmentedMoment_inr_inl, augmentedMoment_inl_inr]
    · simp only [Matrix.transpose_apply, augmentedMoment_inl_inr, augmentedMoment_inr_inl]
    · simp only [Matrix.transpose_apply, augmentedMoment_inr_inr]
      exact congrFun (congrFun h _) _

/-- Unitriangular block congruence factorization of `augmentedMoment x Y` around the block-diagonal
matrix `fromBlocks 1 0 0 (Y - vecMulVec x x)`. -/
theorem augmentedMoment_eq_mul_fromBlocks_mul {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) (Y : Matrix n n ℝ) :
    augmentedMoment x Y =
      fromBlocks (1 : Matrix Unit Unit ℝ) 0 (replicateCol Unit x) (1 : Matrix n n ℝ) *
        fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (Y - vecMulVec x x) *
        (fromBlocks (1 : Matrix Unit Unit ℝ) 0 (replicateCol Unit x) (1 : Matrix n n ℝ))ᵀ := by
  have h := fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁
    (A := (1 : Matrix Unit Unit ℝ)) (B := replicateRow Unit x)
    (C := replicateCol Unit x) (D := Y) (G := (1 : Matrix Unit Unit ℝ))
    (by simp) (by simp)
  rw [Matrix.mul_one, Matrix.one_mul, blockLowerShear_def, blockUpperShear_def,
    genSchurComplement₁₁_def, Matrix.mul_one, ← vecMulVec_eq Unit x x] at h
  have htrans :
      (fromBlocks (1 : Matrix Unit Unit ℝ) 0 (replicateCol Unit x) (1 : Matrix n n ℝ))ᵀ =
        fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit x) 0 (1 : Matrix n n ℝ) := by
    rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_replicateCol, transpose_one]
  rw [htrans]
  exact h

/-- Completed-square quadratic-form identity for `Matrix.augmentedMoment`: evaluating the quadratic
form at `(t, v)` equals `(t + x ⬝ᵥ v) ^ 2 + v ⬝ᵥ ((Y - vecMulVec x x) *ᵥ v)`. -/
theorem augmentedMoment_quadForm {n : Type*} [Fintype n] (x : n → ℝ) (Y : Matrix n n ℝ)
    (t : ℝ) (v : n → ℝ) :
    Sum.elim (fun _ : Unit ↦ t) v ⬝ᵥ augmentedMoment x Y *ᵥ Sum.elim (fun _ : Unit ↦ t) v =
      (t + x ⬝ᵥ v) ^ 2 + v ⬝ᵥ ((Y - vecMulVec x x) *ᵥ v) := by
  have hmv :
      augmentedMoment x Y *ᵥ Sum.elim (fun _ : Unit ↦ t) v =
        Sum.elim (fun _ : Unit ↦ t + x ⬝ᵥ v) (t • x + Y *ᵥ v) := by
    ext a
    cases a with
    | inl u =>
      simp [mulVec, dotProduct, Fintype.sum_sum_type]
    | inr i =>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  have houter : v ⬝ᵥ (vecMulVec x x *ᵥ v) = (x ⬝ᵥ v) ^ 2 := by
    rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, dotProduct_comm v x, sq]
  have hunit : (fun _ : Unit ↦ t) ⬝ᵥ (fun _ : Unit ↦ t + x ⬝ᵥ v) = t * (t + x ⬝ᵥ v) := by
    simp [dotProduct]
  rw [hmv, sumElim_dotProduct_sumElim, hunit, Matrix.sub_mulVec, dotProduct_sub, houter,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm v x]
  ring

/-- **Block Schur-complement positivity equivalence** for `Matrix.augmentedMoment`:
`augmentedMoment x Y` is positive semidefinite if and only if `Y - vecMulVec x x` is positive
semidefinite. -/
theorem posSemidef_augmentedMoment_iff {n : Type*} [Finite n] (x : n → ℝ) (Y : Matrix n n ℝ) :
    (augmentedMoment x Y).PosSemidef ↔ (Y - vecMulVec x x).PosSemidef := by
  have hB : (replicateRow Unit x)ᴴ = replicateCol Unit x := by
    ext i u
    simp
  have haug :
      augmentedMoment x Y =
        fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit x) (replicateRow Unit x)ᴴ Y := by
    rw [hB]
    rfl
  let : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  rw [haug, PosDef.fromBlocks₁₁ (replicateRow Unit x) Y PosDef.one]
  rw [inv_one, Matrix.mul_one, hB, ← vecMulVec_eq Unit x x]

end AugmentedMoment

/-! ### 4. Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

/-- On `Fin 2`, the identity matrix has effective rank equal to its rank `2`. -/
theorem effectiveRank_one_fin_two :
    effectiveRank (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).rank : ℝ) = 2 := by
  refine ⟨?_, ?_⟩
  · simpa using (effectiveRank_one (n := Fin 2))
  · simp [Matrix.rank_one]

/-- On `Fin 2`, the positive-semidefinite matrix `diagonal ![2, 1]` has strictly positive trace and
strictly separates `1 < effectiveRank A < (A.rank : ℝ)` (with `effectiveRank A = 9 / 5` and
`A.rank = 2`). -/
theorem exists_posSemidef_effectiveRank_strict_between_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ 0 < A.trace ∧ 1 < effectiveRank A ∧ effectiveRank A < (A.rank : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hA : A.PosSemidef := by
    refine PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have htr : A.trace = 3 := by
    simp [A, trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hsq : (A * A).trace = 5 := by
    simp [A, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hrank : A.rank = 2 := by
    rw [Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // (![2, 1] : Fin 2 → ℝ) i ≠ 0} = 2 := by
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℝ) i ≠ 0) =
          Finset.univ := by
        ext i
        fin_cases i <;> simp
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    exact hcard
  have heff : effectiveRank A = 9 / 5 := by
    rw [effectiveRank_def, htr, hsq]
    norm_num
  refine ⟨A, hA, by linarith, ?_, ?_⟩
  · rw [heff]
    norm_num
  · rw [heff, hrank]
    norm_num

/-- Positive and negative witnesses for `Matrix.posSemidef_augmentedMoment_iff` on `Fin 2`:
for `x = ![1, 1]`, `augmentedMoment x (2 • 1)` is positive semidefinite whereas
`augmentedMoment x 1` is not. -/
theorem exists_augmentedMoment_posSemidef_and_not_fin_two :
    (augmentedMoment (![1, 1] : Fin 2 → ℝ) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef ∧
      ¬ (augmentedMoment (![1, 1] : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  let x : Fin 2 → ℝ := ![1, 1]
  refine ⟨?_, ?_⟩
  · rw [posSemidef_augmentedMoment_iff]
    have heq :
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - vecMulVec x x =
          vecMulVec (![1, -1] : Fin 2 → ℝ) (![1, -1] : Fin 2 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [x, vecMulVec_apply] <;> norm_num
    rw [heq]
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
  · rw [posSemidef_augmentedMoment_iff]
    intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg x
    have hval : star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - vecMulVec x x) *ᵥ x = -2 := by
      simp [x, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    linarith

end Witnesses

end Matrix
