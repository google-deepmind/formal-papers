module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Basis Pursuit Exact Recovery, Greedy Sensing Bounds, and Gram Perturbation

Reusable finite-dimensional matrix-norm, submatrix-Gram, orthogonal-projector, convex
$\ell_1$-recovery, and greedy sensing infrastructure:

1. **Minimum coordinate magnitude (`Matrix.vecMinAbs`) and mixed matrix-vector bounds**:
   `Matrix.vecMinAbs` (totalized to `0` on empty index types), `entryMaxNorm ≤ maxRowEuclideanNorm`,
   `entryMaxNorm ≤ maxColEuclideanNorm`, `entryMaxNorm ≤ ‖·‖_{2→2}`, mixed-norm submultiplicativity,
   matrix-vector action bounds, and submatrix norm monotonicity along injective index maps.
2. **Gram perturbation, invertibility, and range projection (`Matrix.colRangeProj`)**:
   positive definiteness, invertibility, column injectivity, inverse/matrix spectral norm bounds,
   and quadratic-form perturbation under `‖Aᵀ * A - 1‖ ≤ r < 1`, submatrix Gram identities, and
   `Matrix.colRangeProj A := A * A.pinv` with its nested-support residual identity.
3. **Basis Pursuit, preconditioning, and the Tropp–Fuchs Exact Recovery Condition**:
   `Matrix.IsBasisPursuitMinimizer`, `Matrix.IsUniqueBasisPursuitMinimizer`,
   `Matrix.IsWeightedBasisPursuitMinimizer`, `Matrix.IsUniqueWeightedBasisPursuitMinimizer`,
   weighted preconditioning equivalence, and `Matrix.tropp_fuchs_exact_recovery`.
4. **Deterministic thresholding and OMP step recovery**: sufficient criteria for thresholding and
   single-step OMP with arbitrary sensing dictionaries `Ψ` and standard `Ψ = Φ`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` and `Fin 3` witnesses for unique BP,
   weighted vs unweighted separation, and Tropp–Fuchs threshold sharpness at `1`.

## Main declarations

- `Matrix.vecMinAbs`, `Matrix.entryMaxNorm_le_maxRowEuclideanNorm`,
  `Matrix.entryMaxNorm_le_maxColEuclideanNorm`, `Matrix.entryMaxNorm_le_l2_opNorm`,
  `Matrix.maxRowEuclideanNorm_mul_le`, `Matrix.maxColEuclideanNorm_mul_le`,
  `Matrix.pi_norm_mulVec_le_maxRowEuclideanNorm_mul_vecL2Norm`,
  `Matrix.pi_norm_mulVec_le_entryMaxNorm_mul_vecL1Norm`,
  `Matrix.maxRowEuclideanNorm_submatrix_le`, `Matrix.maxColEuclideanNorm_submatrix_le`,
  `Matrix.entryMaxNorm_submatrix_le`.
- `Matrix.posDef_transpose_mul_self_of_l2_opNorm_sub_le`,
  `Matrix.isUnit_transpose_mul_self_of_l2_opNorm_sub_le`,
  `Matrix.l2_opNorm_inv_transpose_mul_self_le`,
  `Matrix.l2_opNorm_le_sqrt_one_add_of_l2_opNorm_transpose_mul_self_sub_le`,
  `Matrix.vecL2NormSq_mulVec_bounds_of_l2_opNorm_transpose_mul_self_sub_le`,
  `Matrix.submatrix_transpose_mul_self_sub_one`, `Matrix.colRangeProj`,
  `Matrix.l2_opNorm_colRangeProj_le_one`, `Matrix.colRangeProj_eq_of_mulVec_injective`,
  `Matrix.sub_colRangeProj_mulVec_submatrix_eq`.
- `Matrix.IsBasisPursuitMinimizer`, `Matrix.IsUniqueBasisPursuitMinimizer`,
  `Matrix.IsWeightedBasisPursuitMinimizer`, `Matrix.IsUniqueWeightedBasisPursuitMinimizer`,
  `Matrix.isBasisPursuitMinimizer_mul_diagonal_iff`,
  `Matrix.isUniqueBasisPursuitMinimizer_mul_diagonal_iff`,
  `Matrix.tropp_fuchs_exact_recovery`, `Matrix.tropp_fuchs_exact_recovery_sign`.
- `Matrix.thresholding_recovery_of_maxRowEuclideanNorm_lt`,
  `Matrix.thresholding_recovery_of_entryMaxNorm_lt`,
  `Matrix.omp_step_recovery_of_maxRowEuclideanNorm_lt`, `Matrix.omp_step_recovery`.
- `Matrix.exists_isUniqueBasisPursuitMinimizer_fin3`,
  `Matrix.exists_isUniqueWeightedBasisPursuitMinimizer_and_not_isBasisPursuitMinimizer_fin2`,
  `Matrix.tropp_fuchs_threshold_sharp_fin2`.

## References

* Simon Ruetz, Karin Schnass, *Submatrices with non-uniformly selected random supports and
  insights into sparse approximation*, arXiv:2012.02082 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Minimum absolute coordinate and mixed matrix-vector norm inequalities -/

section VecMinAbs

variable {ι : Type*} [Fintype ι]

/-- Minimum coordinate magnitude $\min_{i \in \iota} |v_i|$ for a finite vector `v : ι → ℝ`,
defined cleanly as `0` when `ι` is empty. -/
noncomputable def vecMinAbs (v : ι → ℝ) : ℝ :=
  if h : 0 < Fintype.card ι then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp h)) (fun i ↦ |v i|)
  else 0

/-- Definitional expansion of `Matrix.vecMinAbs`. -/
theorem vecMinAbs_def (v : ι → ℝ) :
    vecMinAbs v =
      if h : 0 < Fintype.card ι then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp h)) (fun i ↦ |v i|)
      else 0 := rfl

/-- On an empty finite index type, `Matrix.vecMinAbs` evaluates to `0`. -/
@[simp]
theorem vecMinAbs_of_isEmpty [IsEmpty ι] (v : ι → ℝ) : vecMinAbs v = 0 := by
  rw [vecMinAbs_def]; split_ifs with h
  · exact absurd (Fintype.card_pos_iff.mp h) (not_nonempty_iff.mpr ‹_›)
  · rfl

/-- Nonnegativity of `Matrix.vecMinAbs`. -/
theorem vecMinAbs_nonneg (v : ι → ℝ) : 0 ≤ vecMinAbs v := by
  rw [vecMinAbs_def]; split_ifs
  · rw [Finset.le_inf'_iff]; exact fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- `Matrix.vecMinAbs v` is at most `|v i|` for every coordinate `i`. -/
theorem vecMinAbs_le (v : ι → ℝ) (i : ι) : vecMinAbs v ≤ |v i| := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [vecMinAbs_def]; split_ifs
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower-bound characterization of `Matrix.vecMinAbs` on nonempty finite index types. -/
theorem le_vecMinAbs_iff [Nonempty ι] (v : ι → ℝ) {c : ℝ} :
    c ≤ vecMinAbs v ↔ ∀ i : ι, c ≤ |v i| := by
  rw [vecMinAbs_def]; split_ifs with h
  · rw [Finset.le_inf'_iff]; simp
  · exact absurd Fintype.card_pos h

/-- Positivity characterization of `Matrix.vecMinAbs`, guarding against empty index types. -/
theorem vecMinAbs_pos_iff (v : ι → ℝ) :
    0 < vecMinAbs v ↔ Nonempty ι ∧ ∀ i : ι, v i ≠ 0 := by
  rw [vecMinAbs_def]; split_ifs with h
  · rw [Finset.lt_inf'_iff]; simp [Fintype.card_pos_iff.mp h]
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp [not_nonempty_iff.mpr this]

/-- On nonempty finite index types, `0 < Matrix.vecMinAbs v` iff every coordinate is nonzero. -/
theorem vecMinAbs_pos_iff_of_nonempty [Nonempty ι] (v : ι → ℝ) :
    0 < vecMinAbs v ↔ ∀ i : ι, v i ≠ 0 := by
  rw [vecMinAbs_pos_iff, and_iff_right ‹_›]

/-- On nonempty finite index types, `Matrix.vecMinAbs v` is attained at some coordinate. -/
theorem exists_abs_eq_vecMinAbs [Nonempty ι] (v : ι → ℝ) : ∃ i : ι, |v i| = vecMinAbs v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : ι ↦ |v i|)
  refine ⟨i, ?_⟩
  rw [vecMinAbs_def]; split_ifs with h
  · exact hi.symm
  · exact absurd Fintype.card_pos h

@[simp]
theorem vecMinAbs_zero : vecMinAbs (0 : ι → ℝ) = 0 := by
  by_cases h : Nonempty ι
  · obtain ⟨i₀⟩ := h
    exact le_antisymm (by simpa using vecMinAbs_le (0 : ι → ℝ) i₀) (vecMinAbs_nonneg _)
  · have : IsEmpty ι := not_nonempty_iff.mp h; simp

@[simp]
theorem vecMinAbs_neg (v : ι → ℝ) : vecMinAbs (-v) = vecMinAbs v := by
  rw [vecMinAbs_def, vecMinAbs_def]; split_ifs <;> simp

@[simp]
theorem vecMinAbs_smul (c : ℝ) (v : ι → ℝ) : vecMinAbs (c • v) = |c| * vecMinAbs v := by
  by_cases h : Nonempty ι
  · refine le_antisymm ?_ ((le_vecMinAbs_iff _).mpr fun i ↦ ?_)
    · obtain ⟨i, hi⟩ := exists_abs_eq_vecMinAbs v
      calc vecMinAbs (c • v) ≤ |(c • v) i| := vecMinAbs_le _ i
        _ = |c| * vecMinAbs v := by rw [Pi.smul_apply, smul_eq_mul, abs_mul, hi]
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (vecMinAbs_le v i) (abs_nonneg c)
  · have : IsEmpty ι := not_nonempty_iff.mp h; simp

/-- Perturbation lower bound `vecMinAbs u - ‖v‖ ≤ vecMinAbs (u + v)` under the $\ell_\infty$
vector norm. -/
theorem vecMinAbs_sub_pi_norm_le_vecMinAbs_add (u v : ι → ℝ) :
    vecMinAbs u - ‖v‖ ≤ vecMinAbs (u + v) := by
  by_cases h : Nonempty ι
  · rw [le_vecMinAbs_iff]; intro i
    have h1 := vecMinAbs_le u i
    have h2 : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
    have h3 : |u i| ≤ |(u + v) i| + |v i| := by
      simpa [Pi.add_apply] using abs_add_le (u i + v i) (-v i)
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp h; simp

end VecMinAbs

section MixedMatrixVectorNorms

variable {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]

/-- Entrywise maximum norm is at most maximum Euclidean row norm. -/
theorem entryMaxNorm_le_maxRowEuclideanNorm (A : Matrix m n ℝ) :
    A.entryMaxNorm ≤ A.maxRowEuclideanNorm := by
  rw [entryMaxNorm_le_iff]
  exact ⟨A.maxRowEuclideanNorm_nonneg, fun i j ↦
    (A.abs_entry_le_rowL2Norm i j).trans (A.rowL2Norm_le_maxRowEuclideanNorm i)⟩

/-- Entrywise maximum norm is at most maximum Euclidean column norm. -/
theorem entryMaxNorm_le_maxColEuclideanNorm (A : Matrix m n ℝ) :
    A.entryMaxNorm ≤ A.maxColEuclideanNorm := by
  rw [← entryMaxNorm_transpose, ← maxRowEuclideanNorm_transpose]
  exact entryMaxNorm_le_maxRowEuclideanNorm Aᵀ

/-- Entrywise maximum norm is at most the Euclidean spectral operator norm. -/
theorem entryMaxNorm_le_l2_opNorm [DecidableEq n] (A : Matrix m n ℝ) :
    A.entryMaxNorm ≤ ‖A‖ :=
  (entryMaxNorm_le_maxColEuclideanNorm A).trans (maxColEuclideanNorm_le_l2_opNorm A)

omit [Fintype m] in
/-- Row-wise Euclidean submultiplicativity under right matrix multiplication. -/
theorem rowL2Norm_mul_le [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) (i : m) :
    (A * B).rowL2Norm i ≤ A.rowL2Norm i * ‖B‖ := by
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 ((A * B) i)
  let u : EuclideanSpace ℝ k := WithLp.toLp 2 (A i)
  rw [rowL2Norm_eq_norm_toLp, rowL2Norm_eq_norm_toLp]
  change ‖v‖ ≤ ‖u‖ * ‖B‖
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · rw [← hv0]; exact mul_nonneg (norm_nonneg u) (norm_nonneg B)
  · have hinner : ⟪v, v⟫ = ⟪u, B.toEuclideanLin v⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, mulVec,
        dotProduct, Matrix.mul_apply, v, u]
      calc ∑ j : n, (∑ l : k, A i l * B l j) * (∑ l : k, A i l * B l j)
          = ∑ j : n, ∑ l : k, (A i l * B l j) * (∑ l' : k, A i l' * B l' j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        _ = ∑ l : k, ∑ j : n, (B l j * (∑ l' : k, A i l' * B l' j)) * A i l := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ l : k, (∑ j : n, B l j * (∑ l' : k, A i l' * B l' j)) * A i l :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have hsq : ‖v‖ * ‖v‖ ≤ (‖u‖ * ‖B‖) * ‖v‖ := by
      calc ‖v‖ * ‖v‖ = ⟪v, v⟫ := (real_inner_self_eq_norm_mul_norm v).symm
        _ = ⟪u, B.toEuclideanLin v⟫ := hinner
        _ ≤ ‖u‖ * ‖B.toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖B‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec v) (norm_nonneg u)
        _ = (‖u‖ * ‖B‖) * ‖v‖ := by ring
    exact le_of_mul_le_mul_right hsq hvpos

/-- Mixed-norm right submultiplicativity:
`(A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * ‖B‖`. -/
theorem maxRowEuclideanNorm_mul_le [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * ‖B‖ := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _
    (mul_nonneg A.maxRowEuclideanNorm_nonneg (norm_nonneg B))]
  exact fun i ↦ (rowL2Norm_mul_le A B i).trans
    (mul_le_mul_of_nonneg_right (A.rowL2Norm_le_maxRowEuclideanNorm i) (norm_nonneg B))

omit [Fintype n] in
/-- Column-wise Euclidean submultiplicativity under left matrix multiplication. -/
theorem colL2Norm_mul_le [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) (j : n) :
    (A * B).colL2Norm j ≤ ‖A‖ * B.colL2Norm j := by
  let x : EuclideanSpace ℝ k := WithLp.toLp 2 (fun l : k ↦ B l j)
  have hAx : WithLp.toLp 2 (fun i : m ↦ (A * B) i j) = A.toEuclideanLin x := by
    ext i; simp [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply, x]
  rw [colL2Norm_def, rowL2Norm_eq_norm_toLp, colL2Norm_def, rowL2Norm_eq_norm_toLp]
  change ‖WithLp.toLp 2 (fun i : m ↦ (A * B) i j)‖ ≤ ‖A‖ * ‖x‖
  rw [hAx]; exact A.l2_opNorm_mulVec x

/-- Mixed-norm left submultiplicativity:
`(A * B).maxColEuclideanNorm ≤ ‖A‖ * B.maxColEuclideanNorm`. -/
theorem maxColEuclideanNorm_mul_le [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (A * B).maxColEuclideanNorm ≤ ‖A‖ * B.maxColEuclideanNorm := by
  rw [maxColEuclideanNorm_le_iff_colL2Norm _
    (mul_nonneg (norm_nonneg A) B.maxColEuclideanNorm_nonneg)]
  exact fun j ↦ (colL2Norm_mul_le A B j).trans
    (mul_le_mul_of_nonneg_left (B.colL2Norm_le_maxColEuclideanNorm j) (norm_nonneg A))

omit [Fintype m] in
/-- Coordinatewise Cauchy–Schwarz bound for matrix-vector multiplication:
`|(A *ᵥ x) i| ≤ A.rowL2Norm i * vecL2Norm x`. -/
theorem abs_mulVec_apply_le_rowL2Norm_mul_vecL2Norm (A : Matrix m n ℝ) (x : n → ℝ) (i : m) :
    |(A *ᵥ x) i| ≤ A.rowL2Norm i * vecL2Norm x := by
  have hrow : vecL2Norm (A i) = A.rowL2Norm i := by
    rw [vecL2Norm_def, vecL2NormSq_def, rowL2Norm_def]
  simpa only [mulVec, hrow] using abs_dotProduct_le_vecL2Norm_mul (A i) x

/-- Mixed $\ell_\infty$-action bound via maximum Euclidean row norm:
`‖A *ᵥ x‖ ≤ A.maxRowEuclideanNorm * vecL2Norm x`. -/
theorem pi_norm_mulVec_le_maxRowEuclideanNorm_mul_vecL2Norm (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖A *ᵥ x‖ ≤ A.maxRowEuclideanNorm * vecL2Norm x := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg A.maxRowEuclideanNorm_nonneg (vecL2Norm_nonneg x))]
  intro i; rw [Real.norm_eq_abs]
  exact (abs_mulVec_apply_le_rowL2Norm_mul_vecL2Norm A x i).trans
    (mul_le_mul_of_nonneg_right (A.rowL2Norm_le_maxRowEuclideanNorm i)
      (vecL2Norm_nonneg x))

/-- Mixed $\ell_\infty$-action bound via entrywise maximum norm and $\ell_1$ vector norm:
`‖A *ᵥ x‖ ≤ A.entryMaxNorm * vecL1Norm x`. -/
theorem pi_norm_mulVec_le_entryMaxNorm_mul_vecL1Norm (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖A *ᵥ x‖ ≤ A.entryMaxNorm * vecL1Norm x := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (entryMaxNorm_nonneg A) (vecL1Norm_nonneg x))]
  intro i; rw [Real.norm_eq_abs, mulVec, dotProduct, vecL1Norm_def, Finset.mul_sum]
  calc |∑ j : n, A i j * x j|
      ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |A i j| * |x j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ j : n, A.entryMaxNorm * |x j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (abs_entry_le_entryMaxNorm A i j) (abs_nonneg _)

/-- Euclidean $\ell_2$ operator-action bound: `vecL2Norm (A *ᵥ x) ≤ ‖A‖ * vecL2Norm x`. -/
theorem vecL2Norm_mulVec_le_l2_opNorm [DecidableEq n] (A : Matrix m n ℝ) (x : n → ℝ) :
    vecL2Norm (A *ᵥ x) ≤ ‖A‖ * vecL2Norm x := by
  rw [vecL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp]
  exact A.l2_opNorm_mulVec (WithLp.toLp 2 x)

end MixedMatrixVectorNorms

section SubmatrixEntryMaxMonotonicity

variable {m n m' n' : Type*} [Finite m] [Finite n] [Finite m'] [Finite n']

/-- Entrywise maximum norm is monotone under arbitrary submatrix indexing. -/
private theorem entryMaxNorm_submatrix_le (A : Matrix m n ℝ) (e₁ : m' → m) (e₂ : n' → n) :
    (A.submatrix e₁ e₂).entryMaxNorm ≤ A.entryMaxNorm := by
  rw [entryMaxNorm_le_iff]
  exact ⟨entryMaxNorm_nonneg A, fun i' j' ↦ abs_entry_le_entryMaxNorm A (e₁ i') (e₂ j')⟩

/-- Specialization of `entryMaxNorm_submatrix_le` to `Subtype.val : I → n`. -/
theorem entryMaxNorm_submatrix_id_val_le (A : Matrix m n ℝ) (I : Finset n) :
    (A.submatrix id (Subtype.val : I → n)).entryMaxNorm ≤ A.entryMaxNorm :=
  entryMaxNorm_submatrix_le A id Subtype.val

end SubmatrixEntryMaxMonotonicity

section SubmatrixNormMonotonicity

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

omit [Fintype m] [Fintype m'] in
/-- Row $\ell_2$ norms are monotone under injective column submatrix indexing. -/
theorem rowL2Norm_submatrix_le (A : Matrix m n ℝ) (e₁ : m' → m) {e₂ : n' → n}
    (he₂ : Function.Injective e₂) (i' : m') :
    (A.submatrix e₁ e₂).rowL2Norm i' ≤ A.rowL2Norm (e₁ i') := by
  classical
  rw [rowL2Norm_def, rowL2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  have himg : (∑ j' : n', (A.submatrix e₁ e₂) i' j' ^ 2) =
      ∑ j ∈ Finset.univ.image e₂, A (e₁ i') j ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ he₂ h)]; rfl
  rw [himg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Maximum Euclidean row norm is monotone under injective column submatrix indexing. -/
theorem maxRowEuclideanNorm_submatrix_le (A : Matrix m n ℝ) (e₁ : m' → m) {e₂ : n' → n}
    (he₂ : Function.Injective e₂) :
    (A.submatrix e₁ e₂).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ A.maxRowEuclideanNorm_nonneg]
  exact fun i' ↦ (rowL2Norm_submatrix_le A e₁ he₂ i').trans (A.rowL2Norm_le_maxRowEuclideanNorm _)

omit [Fintype n] [Fintype n'] in
/-- Column $\ell_2$ norms are monotone under injective row submatrix indexing. -/
theorem colL2Norm_submatrix_le (A : Matrix m n ℝ) {e₁ : m' → m} (he₁ : Function.Injective e₁)
    (e₂ : n' → n) (j' : n') :
    (A.submatrix e₁ e₂).colL2Norm j' ≤ A.colL2Norm (e₂ j') := by
  simpa only [colL2Norm_def, transpose_submatrix] using rowL2Norm_submatrix_le Aᵀ e₂ he₁ j'

/-- Maximum Euclidean column norm is monotone under injective row submatrix indexing. -/
theorem maxColEuclideanNorm_submatrix_le (A : Matrix m n ℝ) {e₁ : m' → m}
    (he₁ : Function.Injective e₁) (e₂ : n' → n) :
    (A.submatrix e₁ e₂).maxColEuclideanNorm ≤ A.maxColEuclideanNorm := by
  rw [← maxRowEuclideanNorm_transpose, ← maxRowEuclideanNorm_transpose, transpose_submatrix]
  exact maxRowEuclideanNorm_submatrix_le Aᵀ e₂ he₁

/-- Specialization of `maxRowEuclideanNorm_submatrix_le` to `Subtype.val : I → n`. -/
theorem maxRowEuclideanNorm_submatrix_id_val_le (A : Matrix m n ℝ) (I : Finset n) :
    (A.submatrix id (Subtype.val : I → n)).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm :=
  maxRowEuclideanNorm_submatrix_le A id Subtype.val_injective

/-- Specialization of `maxColEuclideanNorm_submatrix_le` to `Subtype.val : I → m`. -/
theorem maxColEuclideanNorm_submatrix_val_id_le (A : Matrix m n ℝ) (I : Finset m) :
    (A.submatrix (Subtype.val : I → m) id).maxColEuclideanNorm ≤ A.maxColEuclideanNorm :=
  maxColEuclideanNorm_submatrix_le A Subtype.val_injective id

end SubmatrixNormMonotonicity

/-! ### 2. Gram perturbation, invertibility, and orthogonal range projector `colRangeProj` -/

section GramPerturbation

variable {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]

private lemma l2_opNorm_one_sub_transpose_mul_self (A : Matrix d m ℝ) :
    ‖(1 : Matrix m m ℝ) - Aᵀ * A‖ = ‖Aᵀ * A - 1‖ := by
  rw [← neg_sub (Aᵀ * A) 1, norm_neg]

/-- Positive definiteness of the Gram matrix `Aᵀ * A` when `‖Aᵀ * A - 1‖ ≤ r < 1`. -/
theorem posDef_transpose_mul_self_of_l2_opNorm_sub_le (A : Matrix d m ℝ) {r : ℝ}
    (hr : r < 1) (hnorm : ‖Aᵀ * A - 1‖ ≤ r) : (Aᵀ * A).PosDef := by
  by_cases hm : Nonempty m
  · have h1pd : (1 : Matrix m m ℝ).PosDef := PosDef.one
    have hHerm : (Aᵀ * A).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
    have h1min : h1pd.isHermitian.minEigenvalue = 1 := by
      rw [h1pd.isHermitian.minEigenvalue_congr rfl isHermitian_one, IsHermitian.minEigenvalue_one]
    refine h1pd.posDef_of_l2_opNorm_sub_le hHerm hr ?_
    rwa [h1min, mul_one, l2_opNorm_one_sub_transpose_mul_self]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    rw [Subsingleton.elim (Aᵀ * A) 1]; exact PosDef.one

/-- Invertibility (`IsUnit`) of the Gram matrix `Aᵀ * A` when `‖Aᵀ * A - 1‖ ≤ r < 1`. -/
theorem isUnit_transpose_mul_self_of_l2_opNorm_sub_le (A : Matrix d m ℝ) {r : ℝ}
    (hr : r < 1) (hnorm : ‖Aᵀ * A - 1‖ ≤ r) : IsUnit (Aᵀ * A) :=
  (posDef_transpose_mul_self_of_l2_opNorm_sub_le A hr hnorm).isUnit

/-- Column injectivity (`Function.Injective A.mulVec`) when `‖Aᵀ * A - 1‖ ≤ r < 1`. -/
theorem mulVec_injective_of_l2_opNorm_transpose_mul_self_sub_le (A : Matrix d m ℝ) {r : ℝ}
    (hr : r < 1) (hnorm : ‖Aᵀ * A - 1‖ ≤ r) : Function.Injective A.mulVec := by
  have hu := isUnit_transpose_mul_self_of_l2_opNorm_sub_le A hr hnorm
  rw [← conjTranspose_eq_transpose_of_trivial A] at hu
  exact (isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mp hu

/-- Inverse Gram operator-norm bound `‖(Aᵀ * A)⁻¹‖ ≤ (1 - r)⁻¹` when `‖Aᵀ * A - 1‖ ≤ r < 1`. -/
theorem l2_opNorm_inv_transpose_mul_self_le (A : Matrix d m ℝ) {r : ℝ}
    (hr : r < 1) (hnorm : ‖Aᵀ * A - 1‖ ≤ r) : ‖(Aᵀ * A)⁻¹‖ ≤ (1 - r)⁻¹ := by
  by_cases hm : Nonempty m
  · have h1pd : (1 : Matrix m m ℝ).PosDef := PosDef.one
    have hHerm : (Aᵀ * A).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
    have h1min : h1pd.isHermitian.minEigenvalue = 1 := by
      rw [h1pd.isHermitian.minEigenvalue_congr rfl isHermitian_one, IsHermitian.minEigenvalue_one]
    have hinv := h1pd.l2_opNorm_inv_le_of_l2_opNorm_sub_le hHerm hr ?_
    · rwa [h1min, mul_one] at hinv
    · rwa [h1min, mul_one, l2_opNorm_one_sub_transpose_mul_self]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    rw [Subsingleton.elim ((Aᵀ * A)⁻¹) 0, norm_zero]
    exact inv_nonneg.mpr (sub_pos.mpr hr).le

/-- Spectral operator-norm bound `‖A‖ ≤ √(1 + r)` when `‖Aᵀ * A - 1‖ ≤ r`. -/
theorem l2_opNorm_le_sqrt_one_add_of_l2_opNorm_transpose_mul_self_sub_le (A : Matrix d m ℝ)
    {r : ℝ} (hnorm : ‖Aᵀ * A - 1‖ ≤ r) : ‖A‖ ≤ Real.sqrt (1 + r) := by
  have hsq : ‖A‖ ^ 2 ≤ 1 + r := by
    calc ‖A‖ ^ 2 = ‖A‖ * ‖A‖ := sq _
      _ = ‖Aᴴ * A‖ := (l2_opNorm_conjTranspose_mul_self A).symm
      _ = ‖Aᵀ * A‖ := by rw [conjTranspose_eq_transpose_of_trivial]
      _ = ‖1 + (Aᵀ * A - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix m m ℝ)‖ + ‖Aᵀ * A - 1‖ := norm_add_le _ _
      _ ≤ 1 + r := add_le_add l2_opNorm_one_le hnorm
  exact Real.le_sqrt_of_sq_le hsq

/-- Two-sided quadratic-form perturbation bounds
`(1 - r) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ≤ (1 + r) * vecL2NormSq v`
under `‖Aᵀ * A - 1‖ ≤ r`. -/
theorem vecL2NormSq_mulVec_bounds_of_l2_opNorm_transpose_mul_self_sub_le (A : Matrix d m ℝ)
    {r : ℝ} (hnorm : ‖Aᵀ * A - 1‖ ≤ r) (v : m → ℝ) :
    (1 - r) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
      vecL2NormSq (A *ᵥ v) ≤ (1 + r) * vecL2NormSq v := by
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 v
  let T := toEuclideanCLM (n := m) (𝕜 := ℝ) (Aᵀ * A - 1)
  have hdiff : vecL2NormSq (A *ᵥ v) - vecL2NormSq v = ⟪u, T u⟫ := by
    have hinner : ⟪u, T u⟫ = v ⬝ᵥ ((Aᵀ * A - 1) *ᵥ v) :=
      inner_toEuclideanCLM (Aᵀ * A - 1) u u
    rw [hinner, sub_mulVec, one_mulVec, dotProduct_sub, vecL2NormSq_eq_dotProduct,
      vecL2NormSq_eq_dotProduct]
    congr 1
    calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
        = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := (dotProduct_mulVec v Aᵀ (A *ᵥ v)).symm
      _ = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by rw [mulVec_mulVec]
  have hu_sq : ‖u‖ ^ 2 = vecL2NormSq v := by rw [← sq_vecL2Norm, vecL2Norm_eq_norm_toLp]
  have hT : ‖T‖ = ‖Aᵀ * A - 1‖ := l2_opNorm_toEuclideanCLM (Aᵀ * A - 1)
  have habs : |vecL2NormSq (A *ᵥ v) - vecL2NormSq v| ≤ r * vecL2NormSq v := by
    rw [hdiff]
    calc |⟪u, T u⟫|
        ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm u (T u)
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u)
      _ = ‖Aᵀ * A - 1‖ * ‖u‖ ^ 2 := by rw [hT]; ring
      _ ≤ r * vecL2NormSq v := by
          rw [hu_sq]; exact mul_le_mul_of_nonneg_right hnorm (vecL2NormSq_nonneg v)
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

end GramPerturbation

section SubmatrixGram

variable {d K : Type*} [Fintype d]

/-- Algebraic submatrix identity `(Φ.submatrix id e)ᵀ * (Φ.submatrix id e) - 1 =
(Φᵀ * Φ - 1).submatrix e e` for any injective column map `e : ι → K`. -/
theorem submatrix_transpose_mul_self_sub_one {ι : Type*} [DecidableEq K] [DecidableEq ι]
    (Φ : Matrix d K ℝ) {e : ι → K} (he : Function.Injective e) :
    (Φ.submatrix id e)ᵀ * (Φ.submatrix id e) - 1 = (Φᵀ * Φ - 1).submatrix e e := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
    Matrix.one_apply, he.eq_iff]

/-- Hollow Gram diagonal vanishes when columns have unit Euclidean norm `∑ i, Φ i k ^ 2 = 1`. -/
theorem transpose_mul_self_sub_one_diag_eq_zero [DecidableEq K] (Φ : Matrix d K ℝ)
    (hunit : ∀ k : K, ∑ i : d, Φ i k ^ 2 = 1) (k : K) :
    (Φᵀ * Φ - (1 : Matrix K K ℝ)) k k = 0 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, ← sq,
    hunit k, sub_self]

/-- Coherence bound on `‖Φ_Iᵀ * Φ_I - 1‖` for unit-norm columns with mutual coherence `≤ μ`. -/
theorem l2_opNorm_submatrix_transpose_mul_self_sub_one_le [DecidableEq K] (Φ : Matrix d K ℝ)
    (hunit : ∀ k : K, ∑ i : d, Φ i k ^ 2 = 1) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcoh : ∀ j k : K, j ≠ k → |(Φᵀ * Φ) j k| ≤ μ) (I : Finset K) :
    let Φ_I := Φ.submatrix id (Subtype.val : I → K)
    ‖Φ_Iᵀ * Φ_I - 1‖ ≤ ((I.card - 1 : ℕ) : ℝ) * μ := by
  intro Φ_I
  let H_I : Matrix I I ℝ := Φ_Iᵀ * Φ_I - 1
  have hH_symm : H_Iᵀ = H_I := by
    ext i j
    simp [H_I, Matrix.mul_apply, mul_comm, eq_comm, Matrix.one_apply]
  have hsub_eq : H_I = (Φᵀ * Φ - 1).submatrix Subtype.val Subtype.val :=
    submatrix_transpose_mul_self_sub_one Φ Subtype.val_injective
  have hrow_sum (i : I) : ∑ j : I, |H_I i j| ≤ ((I.card - 1 : ℕ) : ℝ) * μ := by
    have hdiag : H_I i i = 0 := by
      rw [hsub_eq]; exact transpose_mul_self_sub_one_diag_eq_zero Φ hunit i.val
    calc ∑ j : I, |H_I i j|
        = ∑ j ∈ Finset.univ.erase i, |H_I i j| := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |H_I i j|) (Finset.mem_univ i),
            hdiag, abs_zero, zero_add]
      _ ≤ ∑ _j ∈ Finset.univ.erase i, μ := Finset.sum_le_sum fun j hj ↦ by
          have hval : i.val ≠ j.val := fun h ↦ (Finset.ne_of_mem_erase hj).symm (Subtype.ext h)
          rw [hsub_eq]
          simpa [submatrix_apply, Matrix.one_apply_ne hval] using hcoh i.val j.val hval
      _ = ((I.card - 1 : ℕ) : ℝ) * μ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hμ) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hx_sq : ∑ j : I, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hcoord (i : I) :
      ((H_I.toEuclideanLin x).ofLp i) ^ 2 ≤
        (∑ j : I, |H_I i j|) * ∑ j : I, |H_I i j| * x.ofLp j ^ 2 := by
    have hmul : |(H_I.toEuclideanLin x).ofLp i| ≤ ∑ j : I, |H_I i j| * |x.ofLp j| := by
      simp only [toLpLin_apply, mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    have hsq1 : ((H_I.toEuclideanLin x).ofLp i) ^ 2 ≤
        (∑ j : I, Real.sqrt |H_I i j| * (Real.sqrt |H_I i j| * |x.ofLp j|)) ^ 2 := by
      rw [← sq_abs ((H_I.toEuclideanLin x).ofLp i)]
      refine pow_le_pow_left₀ (abs_nonneg _) (hmul.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) 2
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    refine hsq1.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (abs_nonneg _)
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  calc ∑ i : I, ‖(H_I.toEuclideanLin x).ofLp i‖ ^ 2
      = ∑ i : I, ((H_I.toEuclideanLin x).ofLp i) ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ ∑ i : I, (((I.card - 1 : ℕ) : ℝ) * μ) * ∑ j : I, |H_I i j| * x.ofLp j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (hcoord i).trans <|
          mul_le_mul_of_nonneg_right (hrow_sum i)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = (((I.card - 1 : ℕ) : ℝ) * μ) * ∑ j : I, (∑ i : I, |H_I j i|) * x.ofLp j ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [(congr_fun (congr_fun hH_symm j) i).symm]; rfl
    _ ≤ (((I.card - 1 : ℕ) : ℝ) * μ) * ∑ j : I, (((I.card - 1 : ℕ) : ℝ) * μ) * x.ofLp j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hrow_sum j) (sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hμ)
    _ = (((I.card - 1 : ℕ) : ℝ) * μ * ‖x‖) ^ 2 := by
        rw [← Finset.mul_sum, hx_sq]; ring

end SubmatrixGram

section ColumnRangeProjector

variable {m n K : Type*} [Fintype m] [Fintype n]

/-- Orthogonal projector `colRangeProj A := A * A.pinv` onto the column space of a finite real
matrix `A : Matrix m n ℝ`. -/
noncomputable def colRangeProj (A : Matrix m n ℝ) : Matrix m m ℝ :=
  A * A.pinv

/-- Definitional expansion of `Matrix.colRangeProj`. -/
theorem colRangeProj_def (A : Matrix m n ℝ) : colRangeProj A = A * A.pinv := rfl

@[simp]
theorem colRangeProj_zero : colRangeProj (0 : Matrix m n ℝ) = 0 := by
  simp [colRangeProj_def]

/-- The column-range projector `colRangeProj A` is Hermitian (symmetric). -/
theorem isHermitian_colRangeProj (A : Matrix m n ℝ) : (colRangeProj A).IsHermitian :=
  isHermitian_mul_pinv A

/-- The column-range projector `colRangeProj A` is symmetric (`(colRangeProj A)ᵀ = ·`). -/
theorem colRangeProj_transpose (A : Matrix m n ℝ) : (colRangeProj A)ᵀ = colRangeProj A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_colRangeProj A).eq

/-- The column-range projector `colRangeProj A` is idempotent. -/
theorem colRangeProj_mul_colRangeProj (A : Matrix m n ℝ) :
    colRangeProj A * colRangeProj A = colRangeProj A := by
  rw [colRangeProj_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Left-multiplication by `colRangeProj A` fixes `A`: `colRangeProj A * A = A`. -/
theorem colRangeProj_mul_self (A : Matrix m n ℝ) : colRangeProj A * A = A :=
  mul_pinv_mul_self A

/-- Every column-range projector is a spectral contraction: `‖colRangeProj A‖ ≤ 1`. -/
theorem l2_opNorm_colRangeProj_le_one [DecidableEq m] (A : Matrix m n ℝ) :
    ‖colRangeProj A‖ ≤ 1 := by
  have hsq : ‖colRangeProj A‖ * ‖colRangeProj A‖ = ‖colRangeProj A‖ := by
    calc ‖colRangeProj A‖ * ‖colRangeProj A‖
        = ‖(colRangeProj A)ᴴ * colRangeProj A‖ := (l2_opNorm_conjTranspose_mul_self _).symm
      _ = ‖colRangeProj A * colRangeProj A‖ := by rw [(isHermitian_colRangeProj A).eq]
      _ = ‖colRangeProj A‖ := by rw [colRangeProj_mul_colRangeProj]
  rcases mul_eq_zero.mp (show ‖colRangeProj A‖ * (‖colRangeProj A‖ - 1) = 0 by linarith) with
    h0 | h1
  · rw [h0]; exact zero_le_one
  · linarith

/-- Explicit Gram-inverse formula `colRangeProj A = A * (Aᵀ * A)⁻¹ * Aᵀ` when `A` has injective
`mulVec` (full column rank). -/
theorem colRangeProj_eq_of_mulVec_injective [DecidableEq n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) :
    colRangeProj A = A * (Aᵀ * A)⁻¹ * Aᵀ := by
  rw [colRangeProj_def, pinv_eq_of_mulVec_injective hA, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

omit [Fintype m] [Fintype n] in
/-- Decomposition of a submatrix-column combination `Φ_I *ᵥ x` over `J ⊆ I` into `J` and `I \ J`. -/
theorem submatrix_id_val_mulVec_eq_add_sdiff [DecidableEq K]
    (Φ : Matrix m K ℝ) {I J : Finset K} (hJI : J ⊆ I) (x : I → ℝ) :
    (Φ.submatrix id (Subtype.val : I → K)) *ᵥ x =
      (Φ.submatrix id (Subtype.val : J → K)) *ᵥ (fun j ↦ x ⟨j.val, hJI j.property⟩) +
        (Φ.submatrix id (Subtype.val : ↥(I \ J) → K)) *ᵥ
          (fun l ↦ x ⟨l.val, (Finset.mem_sdiff.mp l.property).1⟩) := by
  ext r
  let xExt : K → ℝ := fun k ↦ if hk : k ∈ I then x ⟨k, hk⟩ else 0
  have hI : ((Φ.submatrix id (Subtype.val : I → K)) *ᵥ x) r = ∑ k ∈ I, Φ r k * xExt k := by
    have hs : (∑ k : I, Φ r k.val * x k) = ∑ k : I, Φ r k.val * xExt k.val :=
      Finset.sum_congr rfl fun k _ ↦ by simp [xExt, k.property]
    simpa only [mulVec, dotProduct, submatrix_apply, id_eq] using
      hs.trans (Finset.sum_coe_sort I (fun k ↦ Φ r k * xExt k))
  have hJ : ((Φ.submatrix id (Subtype.val : J → K)) *ᵥ (fun j ↦ x ⟨j.val, hJI j.property⟩)) r =
      ∑ k ∈ J, Φ r k * xExt k := by
    have hs : (∑ j : J, Φ r j.val * x ⟨j.val, hJI j.property⟩) = ∑ j : J, Φ r j.val * xExt j.val :=
      Finset.sum_congr rfl fun j _ ↦ by simp [xExt, hJI j.property]
    simpa only [mulVec, dotProduct, submatrix_apply, id_eq] using
      hs.trans (Finset.sum_coe_sort J (fun k ↦ Φ r k * xExt k))
  have hL : ((Φ.submatrix id (Subtype.val : ↥(I \ J) → K)) *ᵥ
      (fun l ↦ x ⟨l.val, (Finset.mem_sdiff.mp l.property).1⟩)) r =
      ∑ k ∈ I \ J, Φ r k * xExt k := by
    have hs : (∑ l : ↥(I \ J), Φ r l.val * x ⟨l.val, (Finset.mem_sdiff.mp l.property).1⟩) =
        ∑ l : ↥(I \ J), Φ r l.val * xExt l.val :=
      Finset.sum_congr rfl fun l _ ↦ by simp [xExt, (Finset.mem_sdiff.mp l.property).1]
    simpa only [mulVec, dotProduct, submatrix_apply, id_eq] using
      hs.trans (Finset.sum_coe_sort (I \ J) (fun k ↦ Φ r k * xExt k))
  rw [Pi.add_apply, hI, hJ, hL, add_comm, Finset.sum_sdiff hJI]

omit [Fintype n] in
/-- Nested-support OMP residual identity: for `J ⊆ I`, projecting `Φ_I *ᵥ x_I` onto the
orthogonal complement of `colRangeProj Φ_J` leaves
`Φ_L *ᵥ x_L - colRangeProj Φ_J *ᵥ (Φ_L *ᵥ x_L)`. -/
theorem sub_colRangeProj_mulVec_submatrix_eq [DecidableEq K]
    (Φ : Matrix m K ℝ) {I J : Finset K} (hJI : J ⊆ I) (x : I → ℝ) :
    let Φ_I := Φ.submatrix id (Subtype.val : I → K)
    let Φ_J := Φ.submatrix id (Subtype.val : J → K)
    let Φ_L := Φ.submatrix id (Subtype.val : ↥(I \ J) → K)
    let x_L : ↥(I \ J) → ℝ := fun l ↦ x ⟨l.val, (Finset.mem_sdiff.mp l.property).1⟩
    Φ_I *ᵥ x - colRangeProj Φ_J *ᵥ (Φ_I *ᵥ x) =
      Φ_L *ᵥ x_L - colRangeProj Φ_J *ᵥ (Φ_L *ᵥ x_L) := by
  intro Φ_I Φ_J Φ_L x_L
  let x_J : J → ℝ := fun j ↦ x ⟨j.val, hJI j.property⟩
  have hprojJ : colRangeProj Φ_J *ᵥ (Φ_J *ᵥ x_J) = Φ_J *ᵥ x_J := by
    rw [mulVec_mulVec, colRangeProj_mul_self]
  rw [submatrix_id_val_mulVec_eq_add_sdiff Φ hJI x, mulVec_add, hprojJ]
  abel

omit [Fintype n] in
/-- Full-column-rank specialization of `sub_colRangeProj_mulVec_submatrix_eq` expanding
`colRangeProj Φ_J` via `(Φ_Jᵀ * Φ_J)⁻¹`. -/
theorem sub_colRangeProj_mulVec_submatrix_eq_of_mulVec_injective [DecidableEq K]
    (Φ : Matrix m K ℝ) {I J : Finset K} (hJI : J ⊆ I)
    (hJ : Function.Injective (Φ.submatrix id (Subtype.val : J → K)).mulVec) (x : I → ℝ) :
    let Φ_I := Φ.submatrix id (Subtype.val : I → K)
    let Φ_J := Φ.submatrix id (Subtype.val : J → K)
    let Φ_L := Φ.submatrix id (Subtype.val : ↥(I \ J) → K)
    let x_L : ↥(I \ J) → ℝ := fun l ↦ x ⟨l.val, (Finset.mem_sdiff.mp l.property).1⟩
    Φ_I *ᵥ x - colRangeProj Φ_J *ᵥ (Φ_I *ᵥ x) =
      Φ_L *ᵥ x_L - Φ_J *ᵥ ((Φ_Jᵀ * Φ_J)⁻¹ *ᵥ (Φ_Jᵀ *ᵥ (Φ_L *ᵥ x_L))) := by
  intro Φ_I Φ_J Φ_L x_L
  rw [sub_colRangeProj_mulVec_submatrix_eq Φ hJI x, colRangeProj_eq_of_mulVec_injective hJ]
  congr 1
  rw [← mulVec_mulVec (Φ_L *ᵥ x_L) (Φ_J * (Φ_Jᵀ * Φ_J)⁻¹) Φ_Jᵀ,
    ← mulVec_mulVec (Φ_Jᵀ *ᵥ (Φ_L *ᵥ x_L)) Φ_J (Φ_Jᵀ * Φ_J)⁻¹]

/-- Normal-equation orthogonality of the residual `y - colRangeProj A *ᵥ y` to the columns of
`A`: `Aᵀ *ᵥ (y - colRangeProj A *ᵥ y) = 0`. -/
theorem transpose_mulVec_sub_colRangeProj_eq_zero (A : Matrix m n ℝ) (y : m → ℝ) :
    Aᵀ *ᵥ (y - colRangeProj A *ᵥ y) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, colRangeProj_def, ← Matrix.mul_assoc]
  have hnorm : Aᵀ * A * A.pinv = Aᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using conjTranspose_mul_self_mul_pinv A
  rw [hnorm, sub_self]

end ColumnRangeProjector

/-! ### 3. Basis Pursuit, weighted preconditioning equivalence, and Tropp–Fuchs ERC -/

section BasisPursuitDefs

variable {d K : Type*} [Fintype K]

/-- Weighted coordinate $\ell_1$ functional $\sum_{k \in K} w_k |x_k|$ on `K → ℝ`. -/
noncomputable def vecWeightedL1Norm (w x : K → ℝ) : ℝ := ∑ k : K, w k * |x k|

/-- Definitional unfolding of `Matrix.vecWeightedL1Norm`. -/
theorem vecWeightedL1Norm_def (w x : K → ℝ) :
    vecWeightedL1Norm w x = ∑ k : K, w k * |x k| := rfl

@[simp, grind =] theorem vecWeightedL1Norm_zero (w : K → ℝ) : vecWeightedL1Norm w 0 = 0 := by
  simp [vecWeightedL1Norm_def]

@[simp, grind =] theorem vecWeightedL1Norm_neg (w x : K → ℝ) :
    vecWeightedL1Norm w (-x) = vecWeightedL1Norm w x := by simp [vecWeightedL1Norm_def]

@[simp, grind =] theorem vecWeightedL1Norm_smul (w : K → ℝ) (c : ℝ) (x : K → ℝ) :
    vecWeightedL1Norm w (c • x) = |c| * vecWeightedL1Norm w x := by
  simp only [vecWeightedL1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem vecWeightedL1Norm_one (x : K → ℝ) :
    vecWeightedL1Norm (fun _ ↦ 1) x = vecL1Norm x := by simp [vecWeightedL1Norm_def, vecL1Norm_def]

theorem vecWeightedL1Norm_nonneg {w : K → ℝ} (hw : ∀ k, 0 ≤ w k) (x : K → ℝ) :
    0 ≤ vecWeightedL1Norm w x := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (abs_nonneg _)

/-- `IsBasisPursuitMinimizer Φ y x` holds iff `x` is feasible (`Φ *ᵥ x = y`) and minimizes
`vecL1Norm` among all feasible vectors. -/
def IsBasisPursuitMinimizer (Φ : Matrix d K ℝ) (y : d → ℝ) (x : K → ℝ) : Prop :=
  Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → vecL1Norm x ≤ vecL1Norm u

theorem isBasisPursuitMinimizer_def (Φ : Matrix d K ℝ) (y : d → ℝ) (x : K → ℝ) :
    IsBasisPursuitMinimizer Φ y x =
      (Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → vecL1Norm x ≤ vecL1Norm u) := rfl

@[simp, grind =] theorem isBasisPursuitMinimizer_iff {Φ : Matrix d K ℝ} {y : d → ℝ} {x : K → ℝ} :
    IsBasisPursuitMinimizer Φ y x ↔
      Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → vecL1Norm x ≤ vecL1Norm u := Iff.rfl

/-- `IsUniqueBasisPursuitMinimizer Φ y x` holds iff `x` is feasible (`Φ *ᵥ x = y`) and strictly
minimizes `vecL1Norm` over all feasible vectors `u ≠ x`. -/
def IsUniqueBasisPursuitMinimizer (Φ : Matrix d K ℝ) (y : d → ℝ) (x : K → ℝ) : Prop :=
  Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → u ≠ x → vecL1Norm x < vecL1Norm u

theorem isUniqueBasisPursuitMinimizer_def (Φ : Matrix d K ℝ) (y : d → ℝ) (x : K → ℝ) :
    IsUniqueBasisPursuitMinimizer Φ y x =
      (Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → u ≠ x → vecL1Norm x < vecL1Norm u) := rfl

@[simp, grind =]
theorem isUniqueBasisPursuitMinimizer_iff {Φ : Matrix d K ℝ} {y : d → ℝ} {x : K → ℝ} :
    IsUniqueBasisPursuitMinimizer Φ y x ↔
      Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → u ≠ x → vecL1Norm x < vecL1Norm u := Iff.rfl

/-- Every unique Basis Pursuit minimizer is a Basis Pursuit minimizer. -/
theorem IsUniqueBasisPursuitMinimizer.isBasisPursuitMinimizer {Φ : Matrix d K ℝ} {y : d → ℝ}
    {x : K → ℝ} (h : IsUniqueBasisPursuitMinimizer Φ y x) : IsBasisPursuitMinimizer Φ y x :=
  ⟨h.1, fun u hu ↦ if hux : u = x then by rw [hux] else (h.2 u hu hux).le⟩

/-- Any Basis Pursuit minimizer coincides with the unique Basis Pursuit minimizer. -/
theorem IsUniqueBasisPursuitMinimizer.eq_of_isBasisPursuitMinimizer {Φ : Matrix d K ℝ} {y : d → ℝ}
    {x u : K → ℝ} (hx : IsUniqueBasisPursuitMinimizer Φ y x)
    (hu : IsBasisPursuitMinimizer Φ y u) : u = x := by
  by_contra hne; linarith [hx.2 u hu.1 hne, hu.2 x hx.1]

/-- `IsWeightedBasisPursuitMinimizer Φ w y x` holds iff `x` is feasible (`Φ *ᵥ x = y`) and
minimizes `vecWeightedL1Norm w` among all feasible vectors. -/
def IsWeightedBasisPursuitMinimizer (Φ : Matrix d K ℝ) (w : K → ℝ) (y : d → ℝ) (x : K → ℝ) :
    Prop :=
  Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → vecWeightedL1Norm w x ≤ vecWeightedL1Norm w u

theorem isWeightedBasisPursuitMinimizer_def (Φ : Matrix d K ℝ) (w : K → ℝ) (y : d → ℝ) (x : K → ℝ) :
    IsWeightedBasisPursuitMinimizer Φ w y x =
      (Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → vecWeightedL1Norm w x ≤ vecWeightedL1Norm w u) :=
  rfl

@[simp, grind =]
theorem isWeightedBasisPursuitMinimizer_iff {Φ : Matrix d K ℝ} {w : K → ℝ} {y : d → ℝ} {x : K → ℝ} :
    IsWeightedBasisPursuitMinimizer Φ w y x ↔
      Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → vecWeightedL1Norm w x ≤ vecWeightedL1Norm w u :=
  Iff.rfl

/-- `IsUniqueWeightedBasisPursuitMinimizer Φ w y x` holds iff `x` is feasible (`Φ *ᵥ x = y`) and
strictly minimizes `vecWeightedL1Norm w` over all feasible vectors `u ≠ x`. -/
def IsUniqueWeightedBasisPursuitMinimizer (Φ : Matrix d K ℝ) (w : K → ℝ) (y : d → ℝ) (x : K → ℝ) :
    Prop :=
  Φ *ᵥ x = y ∧ ∀ u : K → ℝ, Φ *ᵥ u = y → u ≠ x → vecWeightedL1Norm w x < vecWeightedL1Norm w u

theorem isUniqueWeightedBasisPursuitMinimizer_def (Φ : Matrix d K ℝ) (w : K → ℝ) (y : d → ℝ)
    (x : K → ℝ) :
    IsUniqueWeightedBasisPursuitMinimizer Φ w y x =
      (Φ *ᵥ x = y ∧
        ∀ u : K → ℝ, Φ *ᵥ u = y → u ≠ x → vecWeightedL1Norm w x < vecWeightedL1Norm w u) := rfl

@[simp, grind =]
theorem isUniqueWeightedBasisPursuitMinimizer_iff {Φ : Matrix d K ℝ} {w : K → ℝ} {y : d → ℝ}
    {x : K → ℝ} :
    IsUniqueWeightedBasisPursuitMinimizer Φ w y x ↔
      Φ *ᵥ x = y ∧
        ∀ u : K → ℝ, Φ *ᵥ u = y → u ≠ x → vecWeightedL1Norm w x < vecWeightedL1Norm w u := Iff.rfl

/-- Every unique weighted Basis Pursuit minimizer is a weighted Basis Pursuit minimizer. -/
theorem IsUniqueWeightedBasisPursuitMinimizer.isWeightedBasisPursuitMinimizer
    {Φ : Matrix d K ℝ} {w : K → ℝ} {y : d → ℝ} {x : K → ℝ}
    (h : IsUniqueWeightedBasisPursuitMinimizer Φ w y x) :
    IsWeightedBasisPursuitMinimizer Φ w y x :=
  ⟨h.1, fun u hu ↦ if hux : u = x then by rw [hux] else (h.2 u hu hux).le⟩

/-- Unit weights recover unweighted Basis Pursuit minimizers. -/
theorem isWeightedBasisPursuitMinimizer_one_iff (Φ : Matrix d K ℝ) (y : d → ℝ) (x : K → ℝ) :
    IsWeightedBasisPursuitMinimizer Φ (fun _ ↦ 1) y x ↔ IsBasisPursuitMinimizer Φ y x := by
  simp [vecWeightedL1Norm_one]

/-- Unit weights recover unique unweighted Basis Pursuit minimizers. -/
theorem isUniqueWeightedBasisPursuitMinimizer_one_iff (Φ : Matrix d K ℝ) (y : d → ℝ) (x : K → ℝ) :
    IsUniqueWeightedBasisPursuitMinimizer Φ (fun _ ↦ 1) y x ↔
      IsUniqueBasisPursuitMinimizer Φ y x := by
  simp [vecWeightedL1Norm_one]

end BasisPursuitDefs

section PreconditioningEquivalence

variable {d K : Type*} [Fintype d] [Fintype K] [DecidableEq d] [DecidableEq K]

private lemma mul_diagonal_mulVec_eq_iff {L : Matrix d d ℝ} (hL : IsUnit L) (Φ : Matrix d K ℝ)
    (d_vec : K → ℝ) (y : d → ℝ) (u : K → ℝ) :
    (L * Φ * diagonal d_vec) *ᵥ u = L *ᵥ y ↔ Φ *ᵥ (fun k ↦ d_vec k * u k) = y := by
  have hL_inj : Function.Injective L.mulVec := mulVec_injective_of_isUnit hL
  have hdiag : diagonal d_vec *ᵥ u = fun k ↦ d_vec k * u k := funext (mulVec_diagonal d_vec u)
  rw [← mulVec_mulVec u (L * Φ) (diagonal d_vec), ← mulVec_mulVec _ L Φ, hdiag, hL_inj.eq_iff]

omit [Fintype d] [DecidableEq d] [DecidableEq K] in
private lemma vecL1Norm_inv_mul_eq_vecWeightedL1Norm {d_vec : K → ℝ} (hd : ∀ k, 0 < d_vec k)
    (v : K → ℝ) :
    vecL1Norm (fun k ↦ (d_vec k)⁻¹ * v k) = vecWeightedL1Norm (fun k ↦ (d_vec k)⁻¹) v := by
  rw [vecL1Norm_def, vecWeightedL1Norm_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr (hd k))]

omit [Fintype d] [DecidableEq d] [DecidableEq K] in
private lemma vecWeightedL1Norm_inv_mul_diag {d_vec : K → ℝ} (hd : ∀ k, 0 < d_vec k)
    (u : K → ℝ) :
    vecWeightedL1Norm (fun k ↦ (d_vec k)⁻¹) (fun k ↦ d_vec k * u k) = vecL1Norm u := by
  have hc : (fun k ↦ (d_vec k)⁻¹ * (d_vec k * u k)) = u := funext fun k ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (hd k).ne', one_mul]
  rw [← vecL1Norm_inv_mul_eq_vecWeightedL1Norm hd, hc]

/-- **Preconditioning equivalence for Basis Pursuit minimizers**. -/
theorem isBasisPursuitMinimizer_mul_diagonal_iff {L : Matrix d d ℝ} (hL : IsUnit L)
    (Φ : Matrix d K ℝ) {d_vec : K → ℝ} (hd : ∀ k, 0 < d_vec k) (y : d → ℝ) (x : K → ℝ) :
    IsBasisPursuitMinimizer (L * Φ * diagonal d_vec) (L *ᵥ y) (fun k ↦ (d_vec k)⁻¹ * x k) ↔
      IsWeightedBasisPursuitMinimizer Φ (fun k ↦ (d_vec k)⁻¹) y x := by
  have hcancel (v : K → ℝ) : (fun k ↦ d_vec k * ((d_vec k)⁻¹ * v k)) = v := funext fun k ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ (hd k).ne', one_mul]
  rw [isBasisPursuitMinimizer_iff, isWeightedBasisPursuitMinimizer_iff,
    mul_diagonal_mulVec_eq_iff hL, hcancel, vecL1Norm_inv_mul_eq_vecWeightedL1Norm hd]
  refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have h' := h (fun k ↦ (d_vec k)⁻¹ * u k) ((mul_diagonal_mulVec_eq_iff hL ..).mpr (by
      rwa [hcancel]))
    rwa [vecL1Norm_inv_mul_eq_vecWeightedL1Norm hd] at h'
  · have h' := h (fun k ↦ d_vec k * u k) ((mul_diagonal_mulVec_eq_iff hL ..).mp hu)
    rwa [vecWeightedL1Norm_inv_mul_diag hd] at h'

/-- **Preconditioning equivalence for unique Basis Pursuit minimizers**. -/
theorem isUniqueBasisPursuitMinimizer_mul_diagonal_iff {L : Matrix d d ℝ} (hL : IsUnit L)
    (Φ : Matrix d K ℝ) {d_vec : K → ℝ} (hd : ∀ k, 0 < d_vec k) (y : d → ℝ) (x : K → ℝ) :
    IsUniqueBasisPursuitMinimizer (L * Φ * diagonal d_vec) (L *ᵥ y) (fun k ↦ (d_vec k)⁻¹ * x k) ↔
      IsUniqueWeightedBasisPursuitMinimizer Φ (fun k ↦ (d_vec k)⁻¹) y x := by
  have hcancel (v : K → ℝ) : (fun k ↦ d_vec k * ((d_vec k)⁻¹ * v k)) = v := funext fun k ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ (hd k).ne', one_mul]
  have hcancel' (u : K → ℝ) : (fun k ↦ (d_vec k)⁻¹ * (d_vec k * u k)) = u := funext fun k ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (hd k).ne', one_mul]
  rw [isUniqueBasisPursuitMinimizer_iff, isUniqueWeightedBasisPursuitMinimizer_iff,
    mul_diagonal_mulVec_eq_iff hL, hcancel, vecL1Norm_inv_mul_eq_vecWeightedL1Norm hd]
  refine and_congr_right fun _ ↦ ⟨fun h u hu hne ↦ ?_, fun h u hu hne ↦ ?_⟩
  · have hne' : (fun k ↦ (d_vec k)⁻¹ * u k) ≠ (fun k ↦ (d_vec k)⁻¹ * x k) := fun heq ↦ hne <| by
      simpa only [hcancel] using congrArg (fun f k ↦ d_vec k * f k) heq
    have h' := h (fun k ↦ (d_vec k)⁻¹ * u k) ((mul_diagonal_mulVec_eq_iff hL ..).mpr (by
      rwa [hcancel])) hne'
    rwa [vecL1Norm_inv_mul_eq_vecWeightedL1Norm hd] at h'
  · have hne' : (fun k ↦ d_vec k * u k) ≠ x := fun heq ↦ hne <| by
      simpa only [hcancel'] using congrArg (fun f k ↦ (d_vec k)⁻¹ * f k) heq
    have h' := h (fun k ↦ d_vec k * u k) ((mul_diagonal_mulVec_eq_iff hL ..).mp hu) hne'
    rwa [vecWeightedL1Norm_inv_mul_diag hd] at h'

end PreconditioningEquivalence

section TroppFuchsERC

variable {d K : Type*} [Fintype d] [Fintype K] [DecidableEq K]

private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr, neg_one_mul]
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

omit [Fintype d] [DecidableEq K] in
private lemma submatrix_id_val_mulVec_eq_of_support
    (Φ : Matrix d K ℝ) {I : Finset K} {u : K → ℝ} (hu : ∀ k ∉ I, u k = 0) :
    (Φ.submatrix id (Subtype.val : I → K)) *ᵥ (fun i : I ↦ u i.val) = Φ *ᵥ u := by
  ext r
  simp only [mulVec, dotProduct, submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort I (fun k ↦ Φ r k * u k)]
  exact Finset.sum_subset (Finset.subset_univ I) fun k _ hk ↦ by rw [hu k hk, mul_zero]

/-- **Tropp–Fuchs Exact Recovery Condition**: if `x` is supported on `I`, `Φ_Iᵀ * Φ_I` is
invertible, and there exists `s : I → ℝ` matching `Real.sign (x i.1)` on the active support of `x`
with `|s i| ≤ 1` everywhere on `I` and satisfying
`‖(Φ_Complᵀ * Φ_I * (Φ_Iᵀ * Φ_I)⁻¹) *ᵥ s‖ < 1`, then `x` is the unique Basis Pursuit minimizer
for `y = Φ *ᵥ x`. -/
theorem tropp_fuchs_exact_recovery (Φ : Matrix d K ℝ) (I : Finset K) {x : K → ℝ}
    (hx_supp : ∀ k ∉ I, x k = 0)
    (hgram : IsUnit ((Φ.submatrix id (Subtype.val : I → K))ᵀ *
      (Φ.submatrix id (Subtype.val : I → K))))
    (s : I → ℝ) (hs_abs : ∀ i : I, |s i| ≤ 1)
    (hs_sign : ∀ i : I, x i.val ≠ 0 → s i = Real.sign (x i.val))
    (hERC : ‖(((Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *
      (Φ.submatrix id (Subtype.val : I → K)) *
      ((Φ.submatrix id (Subtype.val : I → K))ᵀ *
        (Φ.submatrix id (Subtype.val : I → K)))⁻¹) *ᵥ s)‖ < 1) :
    IsUniqueBasisPursuitMinimizer Φ (Φ *ᵥ x) x := by
  let Φ_I := Φ.submatrix id (Subtype.val : I → K)
  let Φ_Compl := Φ.submatrix id (Subtype.val : ↥Iᶜ → K)
  let M := Φ_Complᵀ * Φ_I * (Φ_Iᵀ * Φ_I)⁻¹
  let v : d → ℝ := (Φ_I * (Φ_Iᵀ * Φ_I)⁻¹) *ᵥ s
  have hΦ_I_inj : Function.Injective Φ_I.mulVec := by
    have hu := hgram
    rw [← conjTranspose_eq_transpose_of_trivial Φ_I] at hu
    exact (isUnit_conjTranspose_mul_self_iff_mulVec_injective Φ_I).mp hu
  have hv_in : ∀ (k : K) (hk : k ∈ I), (Φᵀ *ᵥ v) k = s ⟨k, hk⟩ := fun k hk ↦ by
    have h2 : Φ_Iᵀ *ᵥ v = s := by
      simp only [v, mulVec_mulVec, ← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hgram), one_mulVec]
    exact h2 ▸ rfl
  have hv_out : ∀ (k : K) (hk : k ∈ Iᶜ), (Φᵀ *ᵥ v) k = (M *ᵥ s) ⟨k, hk⟩ := fun k hk ↦ by
    have h2 : Φ_Complᵀ *ᵥ v = M *ᵥ s := by simp only [v, M, mulVec_mulVec, Matrix.mul_assoc]
    exact h2 ▸ rfl
  have hx_eq : vecL1Norm x = (Φᵀ *ᵥ v) ⬝ᵥ x := by
    have hc1 : ∑ k ∈ Iᶜ, |x k| = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hx_supp k (Finset.mem_compl.mp hk), abs_zero]
    have hc2 : ∑ k ∈ Iᶜ, (Φᵀ *ᵥ v) k * x k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hx_supp k (Finset.mem_compl.mp hk), mul_zero]
    rw [vecL1Norm_def, dotProduct, ← Finset.sum_add_sum_compl I (fun k ↦ |x k|),
      ← Finset.sum_add_sum_compl I (fun k ↦ (Φᵀ *ᵥ v) k * x k), hc1, hc2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hv_in k hk]
    by_cases hxk : x k = 0
    · rw [hxk, abs_zero, mul_zero]
    · rw [hs_sign ⟨k, hk⟩ hxk, real_sign_mul_self]
  refine ⟨rfl, fun u hu hne ↦ ?_⟩
  have hex_out : ∃ k ∈ Iᶜ, u k ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hu_supp : ∀ k ∉ I, u k = 0 := fun k hk ↦ hnone k (Finset.mem_compl.mpr hk)
    have hIu : Φ_I *ᵥ (fun i : I ↦ u i.val) = Φ_I *ᵥ (fun i : I ↦ x i.val) := by
      rw [submatrix_id_val_mulVec_eq_of_support Φ hu_supp,
        submatrix_id_val_mulVec_eq_of_support Φ hx_supp, hu]
    have heq_I := hΦ_I_inj hIu
    exact hne <| funext fun k ↦ if hk : k ∈ I then congrFun heq_I ⟨k, hk⟩ else by
      rw [hu_supp k hk, hx_supp k hk]
  obtain ⟨k₀, hk₀, huk₀⟩ := hex_out
  have hdual_u : (Φᵀ *ᵥ v) ⬝ᵥ x = (Φᵀ *ᵥ v) ⬝ᵥ u := by
    calc (Φᵀ *ᵥ v) ⬝ᵥ x = x ⬝ᵥ (Φᵀ *ᵥ v) := dotProduct_comm _ _
      _ = (x ᵥ* Φᵀ) ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = (Φ *ᵥ x) ⬝ᵥ v := by rw [vecMul_transpose]
      _ = (Φ *ᵥ u) ⬝ᵥ v := by rw [hu]
      _ = (u ᵥ* Φᵀ) ⬝ᵥ v := by rw [vecMul_transpose]
      _ = u ⬝ᵥ (Φᵀ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
      _ = (Φᵀ *ᵥ v) ⬝ᵥ u := dotProduct_comm _ _
  rw [hx_eq, hdual_u, dotProduct, vecL1Norm_def,
    ← Finset.sum_add_sum_compl I (fun k ↦ (Φᵀ *ᵥ v) k * u k),
    ← Finset.sum_add_sum_compl I (fun k ↦ |u k|)]
  have hsum_I : ∑ k ∈ I, (Φᵀ *ᵥ v) k * u k ≤ ∑ k ∈ I, |u k| := Finset.sum_le_sum fun k hk ↦ by
    calc (Φᵀ *ᵥ v) k * u k ≤ |(Φᵀ *ᵥ v) k * u k| := le_abs_self _
      _ = |s ⟨k, hk⟩| * |u k| := by rw [abs_mul, hv_in k hk]
      _ ≤ 1 * |u k| := mul_le_mul_of_nonneg_right (hs_abs ⟨k, hk⟩) (abs_nonneg _)
      _ = |u k| := one_mul _
  have hsum_Ic : ∑ k ∈ Iᶜ, (Φᵀ *ᵥ v) k * u k < ∑ k ∈ Iᶜ, |u k| := by
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
    · have hη : |(M *ᵥ s) ⟨k, hk⟩| ≤ 1 :=
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ s) ⟨k, hk⟩ :
          |(M *ᵥ s) ⟨k, hk⟩| ≤ ‖M *ᵥ s‖).trans hERC.le
      calc (Φᵀ *ᵥ v) k * u k ≤ |(Φᵀ *ᵥ v) k * u k| := le_abs_self _
        _ = |(M *ᵥ s) ⟨k, hk⟩| * |u k| := by rw [abs_mul, hv_out k hk]
        _ ≤ 1 * |u k| := mul_le_mul_of_nonneg_right hη (abs_nonneg _)
        _ = |u k| := one_mul _
    · have hη0 : |(M *ᵥ s) ⟨k₀, hk₀⟩| < 1 :=
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ s) ⟨k₀, hk₀⟩ :
          |(M *ᵥ s) ⟨k₀, hk₀⟩| ≤ ‖M *ᵥ s‖).trans_lt hERC
      calc (Φᵀ *ᵥ v) k₀ * u k₀ ≤ |(Φᵀ *ᵥ v) k₀ * u k₀| := le_abs_self _
        _ = |(M *ᵥ s) ⟨k₀, hk₀⟩| * |u k₀| := by rw [abs_mul, hv_out k₀ hk₀]
        _ < 1 * |u k₀| := mul_lt_mul_of_pos_right hη0 (abs_pos.mpr huk₀)
        _ = |u k₀| := one_mul _
  exact add_lt_add_of_le_of_lt hsum_I hsum_Ic

/-- Sign-vector specialization of `Matrix.tropp_fuchs_exact_recovery` using
`s i = Real.sign (x i.1)`. -/
theorem tropp_fuchs_exact_recovery_sign (Φ : Matrix d K ℝ) (I : Finset K) {x : K → ℝ}
    (hx_supp : ∀ k ∉ I, x k = 0)
    (hgram : IsUnit ((Φ.submatrix id (Subtype.val : I → K))ᵀ *
      (Φ.submatrix id (Subtype.val : I → K))))
    (hERC : ‖(((Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *
      (Φ.submatrix id (Subtype.val : I → K)) *
      ((Φ.submatrix id (Subtype.val : I → K))ᵀ *
        (Φ.submatrix id (Subtype.val : I → K)))⁻¹) *ᵥ
        (fun i : I ↦ Real.sign (x i.val)))‖ < 1) :
    IsUniqueBasisPursuitMinimizer Φ (Φ *ᵥ x) x :=
  tropp_fuchs_exact_recovery Φ I hx_supp hgram (fun i : I ↦ Real.sign (x i.val))
    (fun i ↦ abs_real_sign_le_one (x i.val)) (fun _ _ ↦ rfl) hERC

end TroppFuchsERC

/-! ### 4. Deterministic thresholding and OMP step recovery criteria -/

section DeterministicThresholding

variable {d K : Type*} [Fintype d] [Fintype K] [DecidableEq K]

private lemma submatrix_compl_transpose_mulVec_eq (Ψ Φ : Matrix d K ℝ) (I : Finset K)
    {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0) :
    (Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ (Φ *ᵥ x) =
      ((Ψᵀ * Φ - 1).submatrix (Subtype.val : ↥Iᶜ → K) (Subtype.val : I → K)) *ᵥ
        (fun i : I ↦ x i.val) := by
  ext j
  have hj_not : j.val ∉ I := Finset.mem_compl.mp j.property
  have hsub : ((Ψ.submatrix id (Subtype.val : ↥Iᶜ →
      K))ᵀ *ᵥ (Φ *ᵥ x)) j = ((Ψᵀ * Φ) *ᵥ x) j.val := by
    rw [mulVec_mulVec]; rfl
  have hc : ∑ k ∈ Iᶜ, (Ψᵀ * Φ) j.val k * x k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hx_supp k (Finset.mem_compl.mp hk), mul_zero]
  have hs : (∑ k : I, ((Ψᵀ * Φ) j.val k.val - (if j.val = k.val then 1 else 0)) * x k) =
      ∑ k : I, (Ψᵀ * Φ) j.val k.val * x k.val :=
    Finset.sum_congr rfl fun k _ ↦ by simp [show j.val ≠ k.val from fun h ↦ hj_not (h ▸ k.property)]
  rw [hsub]
  simp only [mulVec, dotProduct, submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
  rw [← Finset.sum_add_sum_compl I (fun k ↦ (Ψᵀ * Φ) j.val k * x k), hc, add_zero, hs,
    Finset.sum_coe_sort I (fun k ↦ (Ψᵀ * Φ) j.val k * x k)]

private lemma submatrix_in_transpose_mulVec_eq (Ψ Φ : Matrix d K ℝ) (I : Finset K)
    {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0) :
    (Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x) =
      (fun i : I ↦ x i.val) +
        ((Ψᵀ * Φ - 1).submatrix (Subtype.val : I → K) (Subtype.val : I → K)) *ᵥ
          (fun i : I ↦ x i.val) := by
  ext i
  have h1 : ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x)) i = ((Ψᵀ * Φ) *ᵥ x) i.val := by
    rw [mulVec_mulVec]; rfl
  have h2 : ((Ψᵀ * Φ) *ᵥ x) i.val = x i.val + ((Ψᵀ * Φ - 1) *ᵥ x) i.val := by
    conv_lhs => rw [(add_sub_cancel 1 (Ψᵀ * Φ)).symm, add_mulVec, one_mulVec, Pi.add_apply]
  have hc : ∑ k ∈ Iᶜ, (Ψᵀ * Φ - (1 : Matrix K K ℝ)) i.val k * x k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hx_supp k (Finset.mem_compl.mp hk), mul_zero]
  rw [h1, h2, Pi.add_apply]; congr 1
  simp only [mulVec, dotProduct, submatrix_apply]
  have hs : (∑ k : I, (Ψᵀ * Φ - (1 : Matrix K K ℝ)) i.val k.val * x k) =
      ∑ k : I, (Ψᵀ * Φ - (1 : Matrix K K ℝ)) i.val k.val * x k.val := rfl
  rw [hs, Finset.sum_coe_sort I (fun k ↦ (Ψᵀ * Φ - (1 : Matrix K K ℝ)) i.val k * x k),
    ← Finset.sum_add_sum_compl I (fun k ↦ (Ψᵀ * Φ - (1 : Matrix K K ℝ)) i.val k * x k),
    hc, add_zero]

/-- **Deterministic thresholding support-separation criterion (exact vector residual form)**:
when `2 * ‖((Ψᵀ * Φ - 1).submatrix id Subtype.val) *ᵥ x_I‖ < vecMinAbs x_I`, every inactive
correlation is strictly smaller than every active correlation. -/
theorem thresholding_recovery_of_norm_mulVec_lt (Ψ Φ : Matrix d K ℝ) (I : Finset K)
    {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0)
    (hlt : 2 * ‖((Ψᵀ * Φ - 1).submatrix id (Subtype.val : I → K)) *ᵥ
      (fun i : I ↦ x i.val)‖ < vecMinAbs (fun i : I ↦ x i.val)) :
    ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ (Φ *ᵥ x)‖ <
      vecMinAbs ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x)) := by
  let x_I : I → ℝ := fun i ↦ x i.val
  let H_I := (Ψᵀ * Φ - 1).submatrix id (Subtype.val : I → K)
  have hCompl : ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ (Φ *ᵥ x)‖ ≤ ‖H_I *ᵥ x_I‖ := by
    rw [submatrix_compl_transpose_mulVec_eq Ψ Φ I hx_supp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    have hpt : (((Ψᵀ * Φ - 1).submatrix (Subtype.val : ↥Iᶜ → K) (Subtype.val : I → K)) *ᵥ
        x_I) j = (H_I *ᵥ x_I) j.val := rfl
    rw [hpt, Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (H_I *ᵥ x_I) j.val
  have hIn : vecMinAbs x_I - ‖H_I *ᵥ x_I‖ ≤
      vecMinAbs ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x)) := by
    rw [submatrix_in_transpose_mulVec_eq Ψ Φ I hx_supp]
    have hsub : ‖((Ψᵀ * Φ - 1).submatrix (Subtype.val : I → K) (Subtype.val : I → K)) *ᵥ x_I‖ ≤
        ‖H_I *ᵥ x_I‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      have hpt : (((Ψᵀ * Φ - 1).submatrix (Subtype.val : I → K) (Subtype.val : I → K)) *ᵥ
          x_I) i = (H_I *ᵥ x_I) i.val := rfl
      rw [hpt, Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (H_I *ᵥ x_I) i.val
    linarith [vecMinAbs_sub_pi_norm_le_vecMinAbs_add x_I
      (((Ψᵀ * Φ - 1).submatrix (Subtype.val : I → K) (Subtype.val : I → K)) *ᵥ x_I)]
  linarith

/-- **Deterministic thresholding recovery via maximum row Euclidean norm**:
if `2 * H_I.maxRowEuclideanNorm * vecL2Norm x_I < vecMinAbs x_I`, then thresholding separates `I`
from `Iᶜ`. -/
theorem thresholding_recovery_of_maxRowEuclideanNorm_lt (Ψ Φ : Matrix d K ℝ) (I : Finset K)
    {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0)
    (hlt : 2 * ((Ψᵀ * Φ - 1).submatrix id (Subtype.val : I → K)).maxRowEuclideanNorm *
      vecL2Norm (fun i : I ↦ x i.val) < vecMinAbs (fun i : I ↦ x i.val)) :
    ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ (Φ *ᵥ x)‖ <
      vecMinAbs ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x)) :=
  thresholding_recovery_of_norm_mulVec_lt Ψ Φ I hx_supp <|
    (mul_le_mul_of_nonneg_left
      (pi_norm_mulVec_le_maxRowEuclideanNorm_mul_vecL2Norm _ _) zero_le_two).trans_lt
      (by linarith)

/-- **Deterministic thresholding recovery via entrywise coherence (`entryMaxNorm`)**. -/
theorem thresholding_recovery_of_entryMaxNorm_lt (Ψ Φ : Matrix d K ℝ) (I : Finset K)
    {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0)
    (hlt : 2 * (Ψᵀ * Φ - 1).entryMaxNorm * vecL1Norm x < vecMinAbs (fun i : I ↦ x i.val)) :
    ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ (Φ *ᵥ x)‖ <
      vecMinAbs ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x)) := by
  let x_I : I → ℝ := fun i ↦ x i.val
  let H_I := (Ψᵀ * Φ - 1).submatrix id (Subtype.val : I → K)
  have hl1 : vecL1Norm x_I = vecL1Norm x := by
    have hc : ∑ k ∈ Iᶜ, |x k| = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hx_supp k (Finset.mem_compl.mp hk), abs_zero]
    rw [vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_sum_compl I (fun k ↦ |x k|), hc, add_zero]
    exact Finset.sum_coe_sort I (fun k ↦ |x k|)
  have hle1 : 2 * ‖H_I *ᵥ x_I‖ ≤ 2 * (H_I.entryMaxNorm * vecL1Norm x_I) :=
    mul_le_mul_of_nonneg_left (pi_norm_mulVec_le_entryMaxNorm_mul_vecL1Norm _ _) zero_le_two
  have hle2 : 2 * (H_I.entryMaxNorm * vecL1Norm x_I) ≤
      2 * (Ψᵀ * Φ - 1).entryMaxNorm * vecL1Norm x := by
    rw [hl1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (entryMaxNorm_submatrix_id_val_le _ I)
        (vecL1Norm_nonneg x)) zero_le_two
  exact thresholding_recovery_of_norm_mulVec_lt Ψ Φ I hx_supp ((hle1.trans hle2).trans_lt hlt)

/-- Standard-dictionary (`Ψ = Φ`) thresholding recovery corollary via `maxRowEuclideanNorm`. -/
theorem thresholding_recovery_std_of_maxRowEuclideanNorm_lt (Φ : Matrix d K ℝ) (I : Finset K)
    {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0)
    (hlt : 2 * ((Φᵀ * Φ - 1).submatrix id (Subtype.val : I → K)).maxRowEuclideanNorm *
      vecL2Norm (fun i : I ↦ x i.val) < vecMinAbs (fun i : I ↦ x i.val)) :
    ‖(Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ (Φ *ᵥ x)‖ <
      vecMinAbs ((Φ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ (Φ *ᵥ x)) :=
  thresholding_recovery_of_maxRowEuclideanNorm_lt Φ Φ I hx_supp hlt

/-- Coordinatewise consequence of thresholding separation: every correlation on `Iᶜ` is strictly
smaller in magnitude than every correlation on `I`. -/
theorem forall_abs_lt_of_norm_compl_lt_vecMinAbs (Ψ : Matrix d K ℝ) (I : Finset K)
    (y : d → ℝ)
    (hsep : ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ y‖ <
      vecMinAbs ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ y)) :
    ∀ i ∈ I, ∀ j ∉ I, |(Ψᵀ *ᵥ y) j| < |(Ψᵀ *ᵥ y) i| := by
  intro i hi j hj
  have hpt : ((Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ y) ⟨j, Finset.mem_compl.mpr hj⟩ =
      (Ψᵀ *ᵥ y) j := rfl
  have h1 : |(Ψᵀ *ᵥ y) j| ≤ ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ y‖ := by
    rw [← hpt, ← Real.norm_eq_abs]
    exact norm_le_pi_norm ((Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ y)
      ⟨j, Finset.mem_compl.mpr hj⟩
  exact h1.trans_lt (hsep.trans_le (vecMinAbs_le ((Ψ.submatrix id (Subtype.val : I → K))ᵀ *ᵥ y)
    ⟨i, hi⟩))

end DeterministicThresholding

section DeterministicOMP

variable {d K : Type*} [Fintype d] [DecidableEq K]

private lemma submatrix_transpose_mul_submatrix_eq_submatrix_sub_one
    (Ψ Φ : Matrix d K ℝ) {A B : Finset K} (hdisj : Disjoint A B) :
    (Ψ.submatrix id (Subtype.val : A → K))ᵀ * (Φ.submatrix id (Subtype.val : B → K)) =
      (Ψᵀ * Φ - 1).submatrix (Subtype.val : A → K) (Subtype.val : B → K) := by
  ext a b
  have hab : a.val ≠ b.val := fun h ↦ (Finset.disjoint_left.mp hdisj a.property) (h ▸ b.property)
  simp [Matrix.mul_apply, Matrix.one_apply_ne hab]

private lemma submatrix_transpose_mul_submatrix_self_sub_one
    (Ψ Φ : Matrix d K ℝ) (A : Finset K) :
    (Ψ.submatrix id (Subtype.val : A → K))ᵀ * (Φ.submatrix id (Subtype.val : A → K)) - 1 =
      (Ψᵀ * Φ - 1).submatrix (Subtype.val : A → K) (Subtype.val : A → K) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
    Matrix.one_apply, Subtype.val_injective.eq_iff]

private lemma omp_submatrix_residual_norm_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (M₁ : Matrix A B ℝ) (M₂ : Matrix A C ℝ) {H : ℝ} (hM₁ : M₁.maxRowEuclideanNorm ≤ H)
    (hM₂ : M₂.maxRowEuclideanNorm ≤ H) (x : B → ℝ) (z : C → ℝ) {r : ℝ} (hr : r < 1)
    (hz : vecL2Norm z ≤ (1 - r)⁻¹ * r * vecL2Norm x) :
    ‖M₁ *ᵥ x - M₂ *ᵥ z‖ ≤ H * (1 - r)⁻¹ * vecL2Norm x := by
  have hH : 0 ≤ H := M₁.maxRowEuclideanNorm_nonneg.trans hM₁
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  calc ‖M₁ *ᵥ x - M₂ *ᵥ z‖ ≤ ‖M₁ *ᵥ x‖ + ‖M₂ *ᵥ z‖ := norm_sub_le _ _
    _ ≤ M₁.maxRowEuclideanNorm * vecL2Norm x + M₂.maxRowEuclideanNorm * vecL2Norm z :=
        add_le_add (pi_norm_mulVec_le_maxRowEuclideanNorm_mul_vecL2Norm _ _)
          (pi_norm_mulVec_le_maxRowEuclideanNorm_mul_vecL2Norm _ _)
    _ ≤ H * vecL2Norm x + H * ((1 - r)⁻¹ * r * vecL2Norm x) :=
        add_le_add (mul_le_mul_of_nonneg_right hM₁ (vecL2Norm_nonneg _))
          (mul_le_mul hM₂ hz (vecL2Norm_nonneg _) hH)
    _ = H * (1 - r)⁻¹ * vecL2Norm x := by field_simp [h1r]; ring

/-- **Deterministic OMP step recovery criterion (general sensing matrix `Ψ`)**:
under `J ⊆ I`, `‖Φ_Iᵀ * Φ_I - 1‖ ≤ r < 1`, and
`2 * ‖H_I‖_{∞,2} * ‖x_{I\J}‖_2 < (1 - r) * ‖x_{I\J}‖_∞` (which automatically ensures
`(I \ J).Nonempty`), the OMP residual `r_J = Φ *ᵥ x - colRangeProj Φ_J *ᵥ (Φ *ᵥ x)` satisfies
`‖Ψ_{Iᶜ}ᵀ *ᵥ r_J‖ < ‖Ψ_{I \ J}ᵀ *ᵥ r_J‖`. -/
theorem omp_step_recovery_of_maxRowEuclideanNorm_lt [Fintype K] (Ψ Φ : Matrix d K ℝ)
    (I J : Finset K) (hJI : J ⊆ I) {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0) {r : ℝ} (hr : r < 1)
    (hgram_I : ‖(Φ.submatrix id (Subtype.val : I → K))ᵀ *
      (Φ.submatrix id (Subtype.val : I → K)) - 1‖ ≤ r)
    (hlt : 2 * ((Ψᵀ * Φ - 1).submatrix id (Subtype.val : I → K)).maxRowEuclideanNorm *
      vecL2Norm (fun l : ↥(I \ J) ↦ x l.val) <
        (1 - r) * ‖(fun l : ↥(I \ J) ↦ x l.val)‖) :
    let Φ_J := Φ.submatrix id (Subtype.val : J → K)
    let r_J := Φ *ᵥ x - colRangeProj Φ_J *ᵥ (Φ *ᵥ x)
    ‖(Ψ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ r_J‖ <
      ‖(Ψ.submatrix id (Subtype.val : ↥(I \ J) → K))ᵀ *ᵥ r_J‖ := by
  intro Φ_J r_J
  let Φ_I := Φ.submatrix id (Subtype.val : I → K)
  let Φ_L := Φ.submatrix id (Subtype.val : ↥(I \ J) → K)
  let Ψ_L := Ψ.submatrix id (Subtype.val : ↥(I \ J) → K)
  let Ψ_Compl := Ψ.submatrix id (Subtype.val : ↥Iᶜ → K)
  let H_I := (Ψᵀ * Φ - 1).submatrix id (Subtype.val : I → K)
  let x_L : ↥(I \ J) → ℝ := fun l ↦ x l.val
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  let embJ : J → I := fun j ↦ ⟨j.val, hJI j.property⟩
  let embL : ↥(I \ J) → I := fun l ↦ ⟨l.val, (Finset.mem_sdiff.mp l.property).1⟩
  have hembJ : Function.Injective embJ := fun a b h ↦ Subtype.ext (by simpa [embJ] using h)
  have hembL : Function.Injective embL := fun a b h ↦ Subtype.ext (by simpa [embL] using h)
  have hgram_J : ‖Φ_Jᵀ * Φ_J - 1‖ ≤ r := by
    have hJ_sub : Φ_Jᵀ * Φ_J - 1 = (Φ_Iᵀ * Φ_I - 1).submatrix embJ embJ := by
      ext a b
      simp [Φ_J, Φ_I, embJ, Matrix.mul_apply, Matrix.one_apply, Subtype.val_injective.eq_iff]
    rw [hJ_sub]; exact (l2_opNorm_submatrix_le _ hembJ hembJ).trans hgram_I
  have hJ_inj : Function.Injective Φ_J.mulVec :=
    mulVec_injective_of_l2_opNorm_transpose_mul_self_sub_le Φ_J hr hgram_J
  have hJ_inv : ‖(Φ_Jᵀ * Φ_J)⁻¹‖ ≤ (1 - r)⁻¹ :=
    l2_opNorm_inv_transpose_mul_self_le Φ_J hr hgram_J
  have hJL_norm : ‖Φ_Jᵀ * Φ_L‖ ≤ r := by
    have hJL_sub : Φ_Jᵀ * Φ_L = (Φ_Iᵀ * Φ_I - 1).submatrix embJ embL := by
      ext j l
      have hne : j.val ≠ l.val := fun h ↦ (Finset.mem_sdiff.mp l.property).2 (h ▸ j.property)
      have hne' : embJ j ≠ embL l := fun h ↦ hne (congrArg Subtype.val h)
      simp [Φ_J, Φ_L, Φ_I, embJ, embL, Matrix.mul_apply, Matrix.one_apply_ne hne']
    rw [hJL_sub]; exact (l2_opNorm_submatrix_le _ hembJ hembL).trans hgram_I
  let z : J → ℝ := (Φ_Jᵀ * Φ_J)⁻¹ *ᵥ (Φ_Jᵀ *ᵥ (Φ_L *ᵥ x_L))
  have hz_norm : vecL2Norm z ≤ (1 - r)⁻¹ * r * vecL2Norm x_L := by
    have hz_eq : z = (Φ_Jᵀ * Φ_J)⁻¹ *ᵥ ((Φ_Jᵀ * Φ_L) *ᵥ x_L) := by
      simp only [z, mulVec_mulVec, Matrix.mul_assoc]
    rw [hz_eq]
    calc vecL2Norm ((Φ_Jᵀ * Φ_J)⁻¹ *ᵥ ((Φ_Jᵀ * Φ_L) *ᵥ x_L))
        ≤ ‖(Φ_Jᵀ * Φ_J)⁻¹‖ * vecL2Norm ((Φ_Jᵀ * Φ_L) *ᵥ x_L) := vecL2Norm_mulVec_le_l2_opNorm _ _
      _ ≤ (1 - r)⁻¹ * (‖Φ_Jᵀ * Φ_L‖ * vecL2Norm x_L) :=
          mul_le_mul hJ_inv (vecL2Norm_mulVec_le_l2_opNorm _ _) (vecL2Norm_nonneg _)
            (inv_nonneg.mpr h1r_pos.le)
      _ ≤ (1 - r)⁻¹ * (r * vecL2Norm x_L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJL_norm (vecL2Norm_nonneg _))
            (inv_nonneg.mpr h1r_pos.le)
      _ = (1 - r)⁻¹ * r * vecL2Norm x_L := by ring
  have hr_J_eq : r_J = Φ_L *ᵥ x_L - Φ_J *ᵥ z := by
    simp only [r_J, ← submatrix_id_val_mulVec_eq_of_support Φ hx_supp]
    simpa only [Φ_I, Φ_J, Φ_L, x_L, z] using
      sub_colRangeProj_mulVec_submatrix_eq_of_mulVec_injective Φ hJI hJ_inj (fun i : I ↦ x i.val)
  have hdisjCI : Disjoint Iᶜ (I \ J) :=
    Finset.disjoint_left.mpr fun _ hk hk' ↦ (Finset.mem_compl.mp hk) (Finset.mem_sdiff.mp hk').1
  have hdisjCJ : Disjoint Iᶜ J :=
    Finset.disjoint_left.mpr fun _ hk hk' ↦ (Finset.mem_compl.mp hk) (hJI hk')
  have hCompl_L : (Ψ_Complᵀ * Φ_L).maxRowEuclideanNorm ≤ H_I.maxRowEuclideanNorm := by
    rw [submatrix_transpose_mul_submatrix_eq_submatrix_sub_one Ψ Φ hdisjCI]
    exact maxRowEuclideanNorm_submatrix_le H_I Subtype.val hembL
  have hCompl_J : (Ψ_Complᵀ * Φ_J).maxRowEuclideanNorm ≤ H_I.maxRowEuclideanNorm := by
    rw [submatrix_transpose_mul_submatrix_eq_submatrix_sub_one Ψ Φ hdisjCJ]
    exact maxRowEuclideanNorm_submatrix_le H_I Subtype.val hembJ
  have hL_L : (Ψ_Lᵀ * Φ_L - 1).maxRowEuclideanNorm ≤ H_I.maxRowEuclideanNorm := by
    rw [submatrix_transpose_mul_submatrix_self_sub_one Ψ Φ (I \ J)]
    exact maxRowEuclideanNorm_submatrix_le H_I Subtype.val hembL
  have hL_J : (Ψ_Lᵀ * Φ_J).maxRowEuclideanNorm ≤ H_I.maxRowEuclideanNorm := by
    rw [submatrix_transpose_mul_submatrix_eq_submatrix_sub_one Ψ Φ Finset.sdiff_disjoint]
    exact maxRowEuclideanNorm_submatrix_le H_I Subtype.val hembJ
  have hnorm_Compl : ‖Ψ_Complᵀ *ᵥ r_J‖ ≤ H_I.maxRowEuclideanNorm * (1 - r)⁻¹ * vecL2Norm x_L := by
    rw [hr_J_eq, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    exact omp_submatrix_residual_norm_le _ _ hCompl_L hCompl_J x_L z hr hz_norm
  have hnorm_L : ‖x_L‖ - H_I.maxRowEuclideanNorm * (1 - r)⁻¹ * vecL2Norm x_L ≤
      ‖Ψ_Lᵀ *ᵥ r_J‖ := by
    rw [hr_J_eq, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    have hsplit : (Ψ_Lᵀ * Φ_L) *ᵥ x_L - (Ψ_Lᵀ * Φ_J) *ᵥ z =
        x_L + ((Ψ_Lᵀ * Φ_L - 1) *ᵥ x_L - (Ψ_Lᵀ * Φ_J) *ᵥ z) := by
      rw [sub_mulVec, one_mulVec]; abel
    rw [hsplit]
    have hpert := omp_submatrix_residual_norm_le _ _ hL_L hL_J x_L z hr hz_norm
    have htri := norm_sub_norm_le x_L (-((Ψ_Lᵀ * Φ_L - 1) *ᵥ x_L - (Ψ_Lᵀ * Φ_J) *ᵥ z))
    rw [norm_neg, sub_neg_eq_add] at htri
    linarith
  have hmul : (1 - r) * (2 * (H_I.maxRowEuclideanNorm * (1 - r)⁻¹ * vecL2Norm x_L)) <
      (1 - r) * ‖x_L‖ := by
    calc (1 - r) * (2 * (H_I.maxRowEuclideanNorm * (1 - r)⁻¹ * vecL2Norm x_L))
        = 2 * H_I.maxRowEuclideanNorm * vecL2Norm x_L := by field_simp [h1r_pos.ne']
      _ < (1 - r) * ‖x_L‖ := hlt
  have hstrict : 2 * (H_I.maxRowEuclideanNorm * (1 - r)⁻¹ * vecL2Norm x_L) < ‖x_L‖ :=
    lt_of_mul_lt_mul_left hmul h1r_pos.le
  linarith

/-- **Standard deterministic OMP step recovery (`Ψ = Φ`)**: both
`‖Φ_{Iᶜ}ᵀ *ᵥ r_J‖ < ‖Φ_{I \ J}ᵀ *ᵥ r_J‖` and `Φ_Jᵀ *ᵥ r_J = 0` hold, so `(I \ J).Nonempty` and
every global maximizer of `|(Φᵀ *ᵥ r_J) k|` over `k : K` must lie in `I \ J`. -/
theorem omp_step_recovery [Fintype K] (Φ : Matrix d K ℝ) (I J : Finset K)
    (hJI : J ⊆ I) {x : K → ℝ} (hx_supp : ∀ k ∉ I, x k = 0) {r : ℝ} (hr : r < 1)
    (hgram_I : ‖(Φ.submatrix id (Subtype.val : I → K))ᵀ *
      (Φ.submatrix id (Subtype.val : I → K)) - 1‖ ≤ r)
    (hlt : 2 * ((Φᵀ * Φ - 1).submatrix id (Subtype.val : I → K)).maxRowEuclideanNorm *
      vecL2Norm (fun l : ↥(I \ J) ↦ x l.val) <
        (1 - r) * ‖(fun l : ↥(I \ J) ↦ x l.val)‖) :
    let Φ_J := Φ.submatrix id (Subtype.val : J → K)
    let r_J := Φ *ᵥ x - colRangeProj Φ_J *ᵥ (Φ *ᵥ x)
    (I \ J).Nonempty ∧
      ‖(Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ r_J‖ <
        ‖(Φ.submatrix id (Subtype.val : ↥(I \ J) → K))ᵀ *ᵥ r_J‖ ∧
      Φ_Jᵀ *ᵥ r_J = 0 ∧
      ∀ k : K, (∀ j : K, |(Φᵀ *ᵥ r_J) j| ≤ |(Φᵀ *ᵥ r_J) k|) → k ∈ I \ J := by
  intro Φ_J r_J
  have hsep := omp_step_recovery_of_maxRowEuclideanNorm_lt Φ Φ I J hJI hx_supp hr hgram_I hlt
  dsimp only at hsep
  have hJ0 : Φ_Jᵀ *ᵥ r_J = 0 := transpose_mulVec_sub_colRangeProj_eq_zero Φ_J (Φ *ᵥ x)
  have hL_ne : (I \ J).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : (Φ.submatrix id (Subtype.val : ↥(I \ J) → K))ᵀ *ᵥ r_J = 0 := by
      ext l; exact False.elim (Finset.notMem_empty l.val (hne ▸ l.property))
    rw [h0, norm_zero] at hsep
    exact absurd hsep (not_lt_of_ge (norm_nonneg _))
  refine ⟨hL_ne, hsep, hJ0, fun k hk ↦ ?_⟩
  have hlt_l : ‖(Φ.submatrix id (Subtype.val : ↥(I \ J) → K))ᵀ *ᵥ r_J‖ ≤ |(Φᵀ *ᵥ r_J) k| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun l ↦ ?_
    have hptL : ((Φ.submatrix id (Subtype.val : ↥(I \ J) → K))ᵀ *ᵥ r_J) l = (Φᵀ *ᵥ r_J) l.val := rfl
    rw [hptL, Real.norm_eq_abs]
    exact hk l.val
  by_contra hkL
  rw [Finset.mem_sdiff] at hkL
  by_cases hkI : k ∈ I
  · have hkJ : k ∈ J := by by_contra h; exact hkL ⟨hkI, h⟩
    have hk0 : (Φᵀ *ᵥ r_J) k = 0 := by
      have h1 : (Φᵀ *ᵥ r_J) k = (Φ_Jᵀ *ᵥ r_J) ⟨k, hkJ⟩ := rfl
      rw [h1, hJ0, Pi.zero_apply]
    rw [hk0, abs_zero] at hlt_l
    linarith [norm_nonneg ((Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ r_J)]
  · have hptC : ((Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ r_J)
        ⟨k, Finset.mem_compl.mpr hkI⟩ = (Φᵀ *ᵥ r_J) k := rfl
    have hkc : |(Φᵀ *ᵥ r_J) k| ≤ ‖(Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ r_J‖ := by
      rw [← hptC, ← Real.norm_eq_abs]
      exact norm_le_pi_norm ((Φ.submatrix id (Subtype.val : ↥Iᶜ → K))ᵀ *ᵥ r_J)
        ⟨k, Finset.mem_compl.mpr hkI⟩
    linarith

end DeterministicOMP

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Positive and negative witnesses for `Matrix.IsUniqueBasisPursuitMinimizer` on `Fin 2 × Fin 3`
and `Fin 1 × Fin 2`. -/
theorem exists_isUniqueBasisPursuitMinimizer_fin3 :
    (∃ (Φ : Matrix (Fin 2) (Fin 3) ℝ) (x : Fin 3 → ℝ),
      IsUniqueBasisPursuitMinimizer Φ (Φ *ᵥ x) x) ∧
    (∃ (Φ : Matrix (Fin 1) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      ¬ IsBasisPursuitMinimizer Φ (Φ *ᵥ x) x) := by
  refine ⟨?_, ?_⟩
  · let Φ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1 / 2], ![0, 1, 1 / 2]]
    let x : Fin 3 → ℝ := ![1, 0, 0]
    refine ⟨Φ, x, ?_⟩
    have hx_supp : ∀ k ∉ ({0} : Finset (Fin 3)), x k = 0 := fun k hk ↦ by
      fin_cases k <;> simp_all [x]
    have hgram_eq : (Φ.submatrix id (Subtype.val : ({0} : Finset (Fin 3)) → Fin 3))ᵀ *
        (Φ.submatrix id (Subtype.val : ({0} : Finset (Fin 3)) → Fin 3)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [Finset.mem_singleton] at hi hj; subst hi hj
      simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    have hERC : ‖(((Φ.submatrix id (Subtype.val : ↥({0} : Finset (Fin 3))ᶜ → Fin 3))ᵀ *
        (Φ.submatrix id (Subtype.val : ({0} : Finset (Fin 3)) → Fin 3)) *
        ((Φ.submatrix id (Subtype.val : ({0} : Finset (Fin 3)) → Fin 3))ᵀ *
          (Φ.submatrix id (Subtype.val : ({0} : Finset (Fin 3)) → Fin 3)))⁻¹) *ᵥ
          (fun i : ({0} : Finset (Fin 3)) ↦ Real.sign (x i.val)))‖ < 1 := by
      rw [hgram_eq, inv_one, Matrix.mul_one]
      refine ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun ⟨j, hj⟩ ↦ ?_)
        |>.trans_lt (by norm_num)
      fin_cases j
      · simp at hj
      · simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Φ, x]
      · simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Φ, x]
    exact tropp_fuchs_exact_recovery_sign Φ {0} hx_supp (hgram_eq ▸ isUnit_one) hERC
  · let Φ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let x : Fin 2 → ℝ := ![2, 0]
    let u : Fin 2 → ℝ := ![0, 1]
    refine ⟨Φ, x, fun h ↦ ?_⟩
    have hu : Φ *ᵥ u = Φ *ᵥ x := by
      ext i; fin_cases i; simp [Φ, x, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hle := h.2 u hu
    rw [vecL1Norm_def, vecL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    norm_num [x, u] at hle

/-- **Weighted vs unweighted Basis Pursuit separation witness on `Fin 2`**: for `Φ = [1, 2]`,
`y = [2]`, `x = ![2, 0]`, and positive weight `w = ![1, 3]`, `x` is the unique weighted Basis
Pursuit minimizer, yet `x` is not even an unweighted Basis Pursuit minimizer. -/
theorem exists_isUniqueWeightedBasisPursuitMinimizer_and_not_isBasisPursuitMinimizer_fin2 :
    ∃ (Φ : Matrix (Fin 1) (Fin 2) ℝ) (w : Fin 2 → ℝ) (y : Fin 1 → ℝ) (x : Fin 2 → ℝ),
      (∀ k, 0 < w k) ∧
      IsUniqueWeightedBasisPursuitMinimizer Φ w y x ∧
      ¬ IsBasisPursuitMinimizer Φ y x := by
  let Φ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let w : Fin 2 → ℝ := ![1, 3]
  let y : Fin 1 → ℝ := ![2]
  let x : Fin 2 → ℝ := ![2, 0]
  refine ⟨Φ, w, y, x, fun k ↦ by fin_cases k <;> norm_num [w], ⟨?_, fun u hu hne ↦ ?_⟩, ?_⟩
  · ext i; fin_cases i; simp [Φ, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hu0 : u 0 + 2 * u 1 = 2 := by
      simpa [Φ, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 0
    have hu1 : u 1 ≠ 0 := fun hz ↦ hne <| by ext k; fin_cases k <;> simp [x, hz] at *; linarith
    have htri : 2 ≤ |u 0| + 2 * |u 1| := by
      calc (2 : ℝ) = |u 0 + 2 * u 1| := by rw [hu0]; norm_num
        _ ≤ |u 0| + |2 * u 1| := abs_add_le _ _
        _ = |u 0| + 2 * |u 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [vecWeightedL1Norm_def, vecWeightedL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hxval : w 0 * |x 0| + w 1 * |x 1| = 2 := by norm_num [w, x]
    have huval : w 0 * |u 0| + w 1 * |u 1| = |u 0| + 3 * |u 1| := by norm_num [w]
    rw [hxval, huval]; linarith [abs_pos.mpr hu1]
  · intro hbp
    let u : Fin 2 → ℝ := ![0, 1]
    have hu : Φ *ᵥ u = y := by
      ext i; fin_cases i; simp [Φ, u, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hle := hbp.2 u hu
    rw [vecL1Norm_def, vecL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    norm_num [x, u] at hle

/-- **Sharpness of the Tropp–Fuchs `< 1` threshold on `Fin 2`**: for `Φ = [1, 1]`, `I = {0}`, and
`x = ![1, 0]`, `Φ_Iᵀ * Φ_I` is invertible and the dual-certificate norm equals `1` (failing `< 1`);
`x` is a Basis Pursuit minimizer, yet fails to be a unique Basis Pursuit minimizer. -/
theorem tropp_fuchs_threshold_sharp_fin2 :
    let Φ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let I : Finset (Fin 2) := {0}
    let x : Fin 2 → ℝ := ![1, 0]
    IsUnit ((Φ.submatrix id (Subtype.val : I → Fin 2))ᵀ *
        (Φ.submatrix id (Subtype.val : I → Fin 2))) ∧
      ‖(((Φ.submatrix id (Subtype.val : ↥Iᶜ → Fin 2))ᵀ *
        (Φ.submatrix id (Subtype.val : I → Fin 2)) *
        ((Φ.submatrix id (Subtype.val : I → Fin 2))ᵀ *
          (Φ.submatrix id (Subtype.val : I → Fin 2)))⁻¹) *ᵥ
          (fun i : I ↦ Real.sign (x i.val)))‖ = 1 ∧
      IsBasisPursuitMinimizer Φ (Φ *ᵥ x) x ∧
      ¬ IsUniqueBasisPursuitMinimizer Φ (Φ *ᵥ x) x := by
  dsimp only
  let Φ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let I : Finset (Fin 2) := {0}
  let x : Fin 2 → ℝ := ![1, 0]
  have hgram_eq : (Φ.submatrix id (Subtype.val : I → Fin 2))ᵀ *
      (Φ.submatrix id (Subtype.val : I → Fin 2)) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩; rw [Finset.mem_singleton] at hi hj; subst hi hj; simp [Φ, Matrix.mul_apply]
  have hnorm : ‖(((Φ.submatrix id (Subtype.val : ↥Iᶜ → Fin 2))ᵀ *
      (Φ.submatrix id (Subtype.val : I → Fin 2)) *
      ((Φ.submatrix id (Subtype.val : I → Fin 2))ᵀ *
        (Φ.submatrix id (Subtype.val : I → Fin 2)))⁻¹) *ᵥ
        (fun i : I ↦ Real.sign (x i.val)))‖ = 1 := by
    rw [hgram_eq, inv_one, Matrix.mul_one]
    have hval (j : ↥Iᶜ) :
        (((Φ.submatrix id (Subtype.val : ↥Iᶜ → Fin 2))ᵀ *
          (Φ.submatrix id (Subtype.val : I → Fin 2))) *ᵥ
          (fun i : I ↦ Real.sign (x i.val))) j = 1 := by
      rcases j with ⟨j, hj⟩
      have hj1 : j = 1 := by fin_cases j <;> simp_all [I]
      subst hj1
      simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
      rw [Finset.univ_unique, Finset.sum_singleton]
      have hdef : ((default : ↥I) : Fin 2) = 0 := Finset.mem_singleton.mp (default : ↥I).property
      rw [hdef]; norm_num [Φ, x]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
    · rw [hval j]; simp
    · have hc1 : (1 : Fin 2) ∈ Iᶜ := by decide
      have h1 := norm_le_pi_norm (((Φ.submatrix id (Subtype.val : ↥Iᶜ → Fin 2))ᵀ *
        (Φ.submatrix id (Subtype.val : I → Fin 2))) *ᵥ (fun i : I ↦ Real.sign (x i.val))) ⟨1, hc1⟩
      rwa [hval ⟨1, hc1⟩, Real.norm_eq_abs, abs_one] at h1
  refine ⟨hgram_eq ▸ isUnit_one, hnorm, ⟨rfl, fun u hu ↦ ?_⟩, fun huniq ↦ ?_⟩
  · have hsum : u 0 + u 1 = 1 := by
      simpa [Φ, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 0
    rw [vecL1Norm_def, vecL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    calc |x 0| + |x 1| = 1 := by norm_num [x]
      _ = |u 0 + u 1| := by rw [hsum]; norm_num
      _ ≤ |u 0| + |u 1| := abs_add_le _ _
  · let u : Fin 2 → ℝ := ![0, 1]
    have hu : Φ *ᵥ u = Φ *ᵥ x := by
      ext i; fin_cases i; simp [Φ, x, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hne : u ≠ x := fun h ↦ by have h0 := congrFun h 0; norm_num [x, u] at h0
    have hlt := huniq.2 u hu hne
    rw [vecL1Norm_def, vecL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two] at hlt
    norm_num [x, u] at hlt

end Witnesses

end Matrix
