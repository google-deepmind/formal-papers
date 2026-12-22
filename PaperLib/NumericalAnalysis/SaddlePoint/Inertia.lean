module

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Sylvester Inertia, Reduced-Hessian Regularity, and Saddle-Point Regularization

Spectral inertia theory, reduced-Hessian KKT regularity, primal-dual inertia correction, and
singular-value full-row-rank bridges for symmetric saddle-point systems:

1. **Sylvester inertia of real symmetric matrices (`Matrix.posEigCount`, `Matrix.negEigCount`,
   `Matrix.zeroEigCount`, `Matrix.matrixInertia`)**: eigenvalue sign counts, partition of matrix
   dimension and rank, invertibility and definiteness characterizations, negation symmetry,
   Courant–Fischer / Sylvester subspace dimension bounds, Sylvester's law of inertia under
   invertible congruence `Pᵀ * K * P` and `P * K * Pᵀ`, block-diagonal additivity on
   `fromBlocks A 0 0 D`, and block LDU inertia formulas for `stabilizedSaddleMatrix A B S`.
2. **Gould / Nocedal–Wright KKT nonsingularity and inertia equivalence**: nonsingularity and
   unique solvability of `stabilizedSaddleMatrix H B 0` when `B` has full row rank and `H` (not
   necessarily symmetric) is strictly positive on `ker B \ {0}`, and for symmetric `H` the exact
   equivalence between `matrixInertia hK = (Fintype.card n, Fintype.card m, 0)` and full row rank
   of `B` together with reduced-Hessian positivity on `ker B \ {0}`.
3. **Wächter–Biegler Algorithm IC primal-dual inertia regularization**: existence of nonnegative
   primal shifts `δw ≥ 0` achieving exact inertia `(Fintype.card n, Fintype.card m, 0)` and
   nonsingularity for `stabilizedSaddleMatrix (H + δw • 1) B 0` when `B.HasFullRowRank`, and for
   `stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)` (`δc > 0`) for arbitrary (possibly
   rank-deficient) constraint blocks `B`.
4. **Singular-value lower bound bridge for tall Jacobian transposes**: equivalence between uniform
   singular-value lower bounds `∀ k < Fintype.card m, σ₀ ≤ (toEuclideanLin A).singularValues k`,
   Euclidean norm expansion `∀ v, σ₀ * ‖v‖ ≤ ‖toEuclideanLin A v‖`, the smallest singular value
   `σ₀ ≤ (toEuclideanLin A).singularValues (Fintype.card m - 1)` when `0 < Fintype.card m`, and
   the resulting full-row-rank property `Aᵀ.HasFullRowRank` when `0 < σ₀`.
5. **Concrete `Fin 2` / `Fin 1` benchmark witnesses**: indefinite `H` positive on `ker B` with
   inertia `(2, 1, 0)`, rank-full `B` with `H` degenerate on `ker B` yielding a singular KKT
   matrix, Algorithm IC regularization of a rank-deficient indefinite KKT system, and a tall
   `Fin 2 × Fin 1` singular-value full-row-rank witness.

## Main declarations

- Sylvester inertia: `Matrix.posEigCount`, `Matrix.negEigCount`, `Matrix.zeroEigCount`,
  `Matrix.matrixInertia`, `Matrix.posEigCount_def`, `Matrix.negEigCount_def`,
  `Matrix.zeroEigCount_def`, `Matrix.matrixInertia_def`, `Matrix.matrixInertia_fst`,
  `Matrix.matrixInertia_snd_fst`, `Matrix.matrixInertia_snd_snd`, `Matrix.matrixInertia_eq_iff`,
  `Matrix.posEigCount_congr`, `Matrix.negEigCount_congr`, `Matrix.zeroEigCount_congr`,
  `Matrix.matrixInertia_congr`, `Matrix.posEigCount_add_negEigCount_add_zeroEigCount`,
  `Matrix.posEigCount_le_card`, `Matrix.negEigCount_le_card`, `Matrix.zeroEigCount_le_card`,
  `Matrix.posEigCount_add_negEigCount_eq_rank`, `Matrix.zeroEigCount_eq_zero_iff_isUnit`,
  `Matrix.posEigCount_eq_card_iff_posDef`, `Matrix.matrixInertia_eq_card_iff_posDef`,
  `Matrix.negEigCount_eq_zero_iff_posSemidef`, `Matrix.posEigCount_zero`,
  `Matrix.negEigCount_zero`, `Matrix.zeroEigCount_zero`, `Matrix.matrixInertia_zero`,
  `Matrix.posEigCount_one`, `Matrix.negEigCount_one`, `Matrix.zeroEigCount_one`,
  `Matrix.matrixInertia_one`, `Matrix.posEigCount_neg`, `Matrix.negEigCount_neg`,
  `Matrix.zeroEigCount_neg`, `Matrix.matrixInertia_neg`,
  `Matrix.matrixInertia_eq_zero_card_iff_neg_posDef`,
  `Matrix.matrixInertia_eq_zero_card_of_neg_posDef`.
- Subspace bounds, congruence & block LDU inertia:
  `Matrix.finrank_le_posEigCount_of_dotProduct_pos`,
  `Matrix.finrank_le_negEigCount_of_dotProduct_neg`,
  `Matrix.finrank_add_posEigCount_le_card_of_dotProduct_nonpos`,
  `Matrix.finrank_add_negEigCount_le_card_of_dotProduct_nonneg`,
  `Matrix.posEigCount_transpose_mul_mul`, `Matrix.negEigCount_transpose_mul_mul`,
  `Matrix.zeroEigCount_transpose_mul_mul`, `Matrix.matrixInertia_transpose_mul_mul`,
  `Matrix.matrixInertia_mul_mul_transpose`, `Matrix.posEigCount_fromBlocks_zero`,
  `Matrix.negEigCount_fromBlocks_zero`, `Matrix.zeroEigCount_fromBlocks_zero`,
  `Matrix.matrixInertia_fromBlocks_zero`, `Matrix.matrixInertia_stabilizedSaddleMatrix_of_isUnit`,
  `Matrix.matrixInertia_stabilizedSaddleMatrix_of_posDef_stabilizedSchur`,
  `Matrix.matrixInertia_stabilizedSaddleMatrix_of_posDef`,
  `Matrix.matrixInertia_stabilizedSaddleMatrix_of_hasFullRowRank`.
- Gould KKT nonsingularity & inertia equivalence:
  `Matrix.isUnit_stabilizedSaddleMatrix_zero_of_pos_on_ker`,
  `Matrix.existsUnique_stabilizedSaddleMatrix_zero_mulVec_of_pos_on_ker`,
  `Matrix.matrixInertia_stabilizedSaddleMatrix_zero_iff`.
- IPOPT Algorithm IC inertia regularization:
  `Matrix.exists_threshold_shift_inertia_stabilizedSaddleMatrix_zero`,
  `Matrix.exists_nonneg_shift_inertia_stabilizedSaddleMatrix_zero`,
  `Matrix.exists_threshold_shift_inertia_stabilizedSaddleMatrix_pos`,
  `Matrix.exists_nonneg_shift_inertia_stabilizedSaddleMatrix_pos`.
- Singular-value lower bound bridge:
  `Matrix.forall_lt_card_le_singularValues_iff_norm_le`,
  `Matrix.forall_lt_card_le_singularValues_iff_le_last`,
  `Matrix.hasFullRowRank_transpose_of_forall_lt_card_le_singularValues`,
  `Matrix.hasFullRowRank_transpose_of_norm_le`,
  `Matrix.hasFullRowRank_transpose_of_le_singularValues_last`.
- Witnesses:
  `Matrix.exists_indefinite_pos_on_ker_inertia_fin_two`,
  `Matrix.exists_degenerate_on_ker_not_isUnit_fin_two`,
  `Matrix.exists_ic_regularization_rank_deficient_fin_two`,
  `Matrix.exists_singularValues_bridge_fin_two_one`.

## References

* Ming Xu, Stephen Gould, Iman Shames, *Line-Search Filter Differential Dynamic Programming for
  Optimal Control with Nonlinear Equality Constraints*, arXiv:2504.08278 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Sylvester Inertia of Real Symmetric Matrices -/

section Inertia

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Number of strictly positive eigenvalues (counted with multiplicity) of a real symmetric
(`IsHermitian`) matrix `K`. -/
noncomputable def posEigCount {K : Matrix n n ℝ} (hK : K.IsHermitian) : ℕ :=
  Finset.card (Finset.univ.filter fun i : n ↦ 0 < hK.eigenvalues i)

/-- Number of strictly negative eigenvalues (counted with multiplicity) of a real symmetric
(`IsHermitian`) matrix `K`. -/
noncomputable def negEigCount {K : Matrix n n ℝ} (hK : K.IsHermitian) : ℕ :=
  Finset.card (Finset.univ.filter fun i : n ↦ hK.eigenvalues i < 0)

/-- Number of zero eigenvalues (counted with multiplicity) of a real symmetric (`IsHermitian`)
matrix `K`. -/
noncomputable def zeroEigCount {K : Matrix n n ℝ} (hK : K.IsHermitian) : ℕ :=
  Finset.card (Finset.univ.filter fun i : n ↦ hK.eigenvalues i = 0)

/-- Sylvester inertia triple `(n₊, n₋, n₀)` of a real symmetric (`IsHermitian`) matrix `K`,
recording the counts of strictly positive, strictly negative, and zero eigenvalues. -/
noncomputable def matrixInertia {K : Matrix n n ℝ} (hK : K.IsHermitian) : ℕ × ℕ × ℕ :=
  (posEigCount hK, negEigCount hK, zeroEigCount hK)

/-- Definitional unfolding of `Matrix.posEigCount`. -/
theorem posEigCount_def {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK = Finset.card (Finset.univ.filter fun i : n ↦ 0 < hK.eigenvalues i) := by rfl

/-- Definitional unfolding of `Matrix.negEigCount`. -/
theorem negEigCount_def {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    negEigCount hK = Finset.card (Finset.univ.filter fun i : n ↦ hK.eigenvalues i < 0) := by rfl

/-- Definitional unfolding of `Matrix.zeroEigCount`. -/
theorem zeroEigCount_def {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    zeroEigCount hK = Finset.card (Finset.univ.filter fun i : n ↦ hK.eigenvalues i = 0) := by rfl

/-- Definitional unfolding of `Matrix.matrixInertia`. -/
theorem matrixInertia_def {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    matrixInertia hK = (posEigCount hK, negEigCount hK, zeroEigCount hK) := by rfl

@[simp, grind =]
theorem matrixInertia_fst {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    (matrixInertia hK).1 = posEigCount hK := by rfl

@[simp, grind =]
theorem matrixInertia_snd_fst {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    (matrixInertia hK).2.1 = negEigCount hK := by rfl

@[simp, grind =]
theorem matrixInertia_snd_snd {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    (matrixInertia hK).2.2 = zeroEigCount hK := by rfl

/-- Equality criterion for `Matrix.matrixInertia` in terms of its three eigenvalue counts. -/
@[grind =]
theorem matrixInertia_eq_iff {K : Matrix n n ℝ} (hK : K.IsHermitian) {p q z : ℕ} :
    matrixInertia hK = (p, q, z) ↔
      posEigCount hK = p ∧ negEigCount hK = q ∧ zeroEigCount hK = z := by
  rw [matrixInertia_def, Prod.mk.injEq, Prod.mk.injEq]

/-- `posEigCount` depends only on the underlying matrix `K`, not on the `IsHermitian` proof. -/
theorem posEigCount_congr {K₁ K₂ : Matrix n n ℝ} (h : K₁ = K₂)
    (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    posEigCount hK₁ = posEigCount hK₂ := by
  subst h; rfl

/-- `negEigCount` depends only on the underlying matrix `K`, not on the `IsHermitian` proof. -/
theorem negEigCount_congr {K₁ K₂ : Matrix n n ℝ} (h : K₁ = K₂)
    (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    negEigCount hK₁ = negEigCount hK₂ := by
  subst h; rfl

/-- `zeroEigCount` depends only on the underlying matrix `K`, not on the `IsHermitian` proof. -/
theorem zeroEigCount_congr {K₁ K₂ : Matrix n n ℝ} (h : K₁ = K₂)
    (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    zeroEigCount hK₁ = zeroEigCount hK₂ := by
  subst h; rfl

/-- `matrixInertia` depends only on the underlying matrix `K`, not on the `IsHermitian` proof. -/
theorem matrixInertia_congr {K₁ K₂ : Matrix n n ℝ} (h : K₁ = K₂)
    (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    matrixInertia hK₁ = matrixInertia hK₂ := by
  subst h; rfl

/-- The positive, negative, and zero eigenvalue counts partition the index set `n`. -/
theorem posEigCount_add_negEigCount_add_zeroEigCount {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK + negEigCount hK + zeroEigCount hK = Fintype.card n := by
  rw [posEigCount_def, negEigCount_def, zeroEigCount_def, add_assoc]
  have hunion :
      (Finset.univ.filter fun i : n ↦ hK.eigenvalues i < 0) ∪
          (Finset.univ.filter fun i : n ↦ hK.eigenvalues i = 0) =
        Finset.univ.filter fun i : n ↦ ¬ 0 < hK.eigenvalues i := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      le_iff_lt_or_eq]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : n ↦ hK.eigenvalues i < 0)
      (Finset.univ.filter fun i : n ↦ hK.eigenvalues i = 0) :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ hlt.ne heq
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- The positive eigenvalue count is at most `Fintype.card n`. -/
theorem posEigCount_le_card {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK ≤ Fintype.card n := by
  have h := posEigCount_add_negEigCount_add_zeroEigCount hK
  omega

/-- The negative eigenvalue count is at most `Fintype.card n`. -/
theorem negEigCount_le_card {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    negEigCount hK ≤ Fintype.card n := by
  have h := posEigCount_add_negEigCount_add_zeroEigCount hK
  omega

/-- The zero eigenvalue count is at most `Fintype.card n`. -/
theorem zeroEigCount_le_card {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    zeroEigCount hK ≤ Fintype.card n := by
  have h := posEigCount_add_negEigCount_add_zeroEigCount hK
  omega

/-- The sum of the positive and negative eigenvalue counts equals the matrix rank `K.rank`. -/
theorem posEigCount_add_negEigCount_eq_rank {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK + negEigCount hK = K.rank := by
  rw [hK.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hunion :
      (Finset.univ.filter fun i : n ↦ 0 < hK.eigenvalues i) ∪
          (Finset.univ.filter fun i : n ↦ hK.eigenvalues i < 0) =
        Finset.univ.filter fun i : n ↦ hK.eigenvalues i ≠ 0 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      lt_or_lt_iff_ne, eq_comm]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : n ↦ 0 < hK.eigenvalues i)
      (Finset.univ.filter fun i : n ↦ hK.eigenvalues i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ hpos hneg ↦ (hpos.trans hneg).false
  rw [posEigCount_def, negEigCount_def, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- A real symmetric matrix has zero eigenvalue count `0` if and only if it is invertible. -/
theorem zeroEigCount_eq_zero_iff_isUnit {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    zeroEigCount hK = 0 ↔ IsUnit K := by
  rw [zeroEigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hK.det_eq_prod_eigenvalues]
  simp only [Finset.mem_univ, forall_true_left, RCLike.ofReal_real_eq_id, id_eq,
    Finset.prod_ne_zero_iff]

/-- A real symmetric matrix is positive definite if and only if all `Fintype.card n` eigenvalues
are strictly positive. -/
theorem posEigCount_eq_card_iff_posDef {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK = Fintype.card n ↔ K.PosDef := by
  rw [posEigCount_def, ← Finset.card_univ,
    Finset.card_filter_eq_iff, hK.posDef_iff_eigenvalues_pos]
  simp only [Finset.mem_univ, forall_true_left]

/-- A real symmetric matrix has inertia `(Fintype.card n, 0, 0)` if and only if it is positive
definite. -/
theorem matrixInertia_eq_card_iff_posDef {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    matrixInertia hK = (Fintype.card n, 0, 0) ↔ K.PosDef := by
  rw [matrixInertia_eq_iff, ← posEigCount_eq_card_iff_posDef hK]
  have hsum := posEigCount_add_negEigCount_add_zeroEigCount hK
  omega

/-- A real symmetric matrix is positive semidefinite if and only if its negative eigenvalue count
vanishes. -/
theorem negEigCount_eq_zero_iff_posSemidef {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    negEigCount hK = 0 ↔ K.PosSemidef := by
  rw [negEigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    hK.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp only [Finset.mem_univ, forall_true_left, not_lt, Pi.zero_apply]

@[simp, grind =]
theorem posEigCount_zero :
    posEigCount (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian) = 0 := by
  have hZ : (0 : Matrix n n ℝ).IsHermitian := isHermitian_zero
  change posEigCount hZ = 0
  rw [posEigCount_def, hZ.eigenvalues_eq_zero_iff.mpr rfl]
  simp

@[simp, grind =]
theorem negEigCount_zero :
    negEigCount (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian) = 0 := by
  have hZ : (0 : Matrix n n ℝ).IsHermitian := isHermitian_zero
  change negEigCount hZ = 0
  rw [negEigCount_def, hZ.eigenvalues_eq_zero_iff.mpr rfl]
  simp

@[simp, grind =]
theorem zeroEigCount_zero :
    zeroEigCount (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian) = Fintype.card n := by
  have h := posEigCount_add_negEigCount_add_zeroEigCount
    (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian)
  rw [posEigCount_zero, negEigCount_zero] at h
  omega

@[simp, grind =]
theorem matrixInertia_zero :
    matrixInertia (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian) =
      (0, 0, Fintype.card n) := by
  rw [matrixInertia_def, posEigCount_zero, negEigCount_zero, zeroEigCount_zero]

@[simp, grind =]
theorem matrixInertia_one :
    matrixInertia (isHermitian_one : (1 : Matrix n n ℝ).IsHermitian) =
      (Fintype.card n, 0, 0) :=
  (matrixInertia_eq_card_iff_posDef isHermitian_one).mpr PosDef.one

@[simp, grind =]
theorem posEigCount_one :
    posEigCount (isHermitian_one : (1 : Matrix n n ℝ).IsHermitian) = Fintype.card n :=
  (Prod.mk.inj (matrixInertia_one (n := n))).1

@[simp, grind =]
theorem negEigCount_one :
    negEigCount (isHermitian_one : (1 : Matrix n n ℝ).IsHermitian) = 0 :=
  (Prod.mk.inj (Prod.mk.inj (matrixInertia_one (n := n))).2).1

@[simp, grind =]
theorem zeroEigCount_one :
    zeroEigCount (isHermitian_one : (1 : Matrix n n ℝ).IsHermitian) = 0 :=
  (Prod.mk.inj (Prod.mk.inj (matrixInertia_one (n := n))).2).2

private lemma equiv_weightedSumSquares_eigenvalues {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    K.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ hK.eigenvalues) := by
  have hspec : K = (hK.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal hK.eigenvalues * (hK.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    conv_lhs => rw [hK.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  have hU : IsUnit (hK.eigenvectorUnitary : Matrix n n ℝ).det :=
    (isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hequiv :
      ((hK.eigenvectorUnitary : Matrix n n ℝ) * diagonal hK.eigenvalues *
        (hK.eigenvectorUnitary : Matrix n n ℝ)ᵀ).toQuadraticForm'.Equivalent
        (diagonal hK.eigenvalues).toQuadraticForm' :=
    ⟨isometryEquivCongr hU (diagonal hK.eigenvalues)⟩
  rwa [← hspec, toQuadraticForm'_diagonal] at hequiv

private lemma posEigCount_eq_sigPos {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK = _root_.sigPos K.toQuadraticForm' := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares (equiv_weightedSumSquares_eigenvalues hK),
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, posEigCount_def]

private lemma negEigCount_eq_sigNeg {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    negEigCount hK = _root_.sigNeg K.toQuadraticForm' := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (equiv_weightedSumSquares_eigenvalues hK),
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, negEigCount_def]

@[grind =]
theorem posEigCount_neg {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    posEigCount hK.neg = negEigCount hK := by
  rw [posEigCount_eq_sigPos, negEigCount_eq_sigNeg, toQuadraticForm'_neg, sigPos_neg]

@[grind =]
theorem negEigCount_neg {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    negEigCount hK.neg = posEigCount hK := by
  rw [negEigCount_eq_sigNeg, posEigCount_eq_sigPos, toQuadraticForm'_neg, sigNeg_neg]

@[grind =]
theorem zeroEigCount_neg {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    zeroEigCount hK.neg = zeroEigCount hK := by
  have h1 := posEigCount_add_negEigCount_add_zeroEigCount hK
  have h2 := posEigCount_add_negEigCount_add_zeroEigCount hK.neg
  rw [posEigCount_neg hK, negEigCount_neg hK] at h2
  omega

/-- Negating a real symmetric matrix swaps its positive and negative eigenvalue counts while
preserving its zero eigenvalue count. -/
@[grind =]
theorem matrixInertia_neg {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    matrixInertia hK.neg = (negEigCount hK, posEigCount hK, zeroEigCount hK) := by
  rw [matrixInertia_def, posEigCount_neg, negEigCount_neg, zeroEigCount_neg]

/-- A real symmetric matrix has inertia `(0, Fintype.card n, 0)` if and only if `-K` is positive
definite. -/
theorem matrixInertia_eq_zero_card_iff_neg_posDef {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    matrixInertia hK = (0, Fintype.card n, 0) ↔ (-K).PosDef := by
  rw [← matrixInertia_eq_card_iff_posDef hK.neg, matrixInertia_neg hK, matrixInertia_eq_iff hK,
    Prod.mk.injEq, Prod.mk.injEq]
  tauto

/-- If `-K` is positive definite, then `K` has inertia `(0, Fintype.card n, 0)`. -/
theorem matrixInertia_eq_zero_card_of_neg_posDef {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (hneg : (-K).PosDef) :
    matrixInertia hK = (0, Fintype.card n, 0) :=
  (matrixInertia_eq_zero_card_iff_neg_posDef hK).mpr hneg

/-- **Courant–Fischer / Sylvester positive subspace bound**: if `K` is strictly positive definite
on a subspace `W ≤ EuclideanSpace ℝ n`, then `finrank ℝ W ≤ posEigCount hK`. -/
theorem finrank_le_posEigCount_of_dotProduct_pos {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < x.ofLp ⬝ᵥ (K *ᵥ x.ofLp)) :
    Module.finrank ℝ W ≤ posEigCount hK := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have hpos : (K.toQuadraticForm'.restrict (W.map e.toLinearMap)).PosDef := by
    rintro ⟨_, ⟨x, hxW, rfl⟩⟩ hx0
    rw [QuadraticMap.restrict_apply, toQuadraticForm'_apply]
    refine hW x hxW fun h0 ↦ hx0 ?_
    simp only [h0, map_zero, Submodule.mk_eq_zero]
  rw [posEigCount_eq_sigPos, ← e.finrank_map_eq W]
  exact le_sigPos_of_posDef K.toQuadraticForm' hpos

/-- **Courant–Fischer / Sylvester negative subspace bound**: if `K` is strictly negative definite
on a subspace `W ≤ EuclideanSpace ℝ n`, then `finrank ℝ W ≤ negEigCount hK`. -/
theorem finrank_le_negEigCount_of_dotProduct_neg {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW : ∀ x ∈ W, x ≠ 0 → x.ofLp ⬝ᵥ (K *ᵥ x.ofLp) < 0) :
    Module.finrank ℝ W ≤ negEigCount hK := by
  rw [← posEigCount_neg hK]
  refine finrank_le_posEigCount_of_dotProduct_pos hK.neg W fun x hxW hx0 ↦ ?_
  rw [neg_mulVec, dotProduct_neg, neg_pos]
  exact hW x hxW hx0

/-- **Sylvester nonpositive subspace complementarity bound**: if `x.ofLp ⬝ᵥ (K *ᵥ x.ofLp) ≤ 0` for
every `x ∈ W`, then `finrank ℝ W + posEigCount hK ≤ Fintype.card n`. -/
theorem finrank_add_posEigCount_le_card_of_dotProduct_nonpos {K : Matrix n n ℝ}
    (hK : K.IsHermitian) (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW : ∀ x ∈ W, x.ofLp ⬝ᵥ (K *ᵥ x.ofLp) ≤ 0) :
    Module.finrank ℝ W + posEigCount hK ≤ Fintype.card n := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have hle : _root_.sigPos K.toQuadraticForm' + Module.finrank ℝ (W.map e.toLinearMap) ≤
      Module.finrank ℝ (n → ℝ) := by
    refine QuadraticForm.sigPos_add_finrank_le_of_nonpos fun y hy ↦ ?_
    obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hy
    rw [toQuadraticForm'_apply]
    exact hW x hxW
  rw [← posEigCount_eq_sigPos hK, e.finrank_map_eq W, Module.finrank_fintype_fun_eq_card] at hle
  omega

/-- **Sylvester nonnegative subspace complementarity bound**: if `0 ≤ x.ofLp ⬝ᵥ (K *ᵥ x.ofLp)` for
every `x ∈ W`, then `finrank ℝ W + negEigCount hK ≤ Fintype.card n`. -/
theorem finrank_add_negEigCount_le_card_of_dotProduct_nonneg {K : Matrix n n ℝ}
    (hK : K.IsHermitian) (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW : ∀ x ∈ W, 0 ≤ x.ofLp ⬝ᵥ (K *ᵥ x.ofLp)) :
    Module.finrank ℝ W + negEigCount hK ≤ Fintype.card n := by
  rw [← posEigCount_neg hK]
  refine finrank_add_posEigCount_le_card_of_dotProduct_nonpos hK.neg W fun x hxW ↦ ?_
  rw [neg_mulVec, dotProduct_neg, neg_nonpos]
  exact hW x hxW

end Inertia

section CongruenceHermitian

variable {n : Type*} [Fintype n]

private theorem isHermitian_transpose_mul_mul {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (P : Matrix n n ℝ) :
    (Pᵀ * K * P).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    isHermitian_mul_mul_conjTranspose Pᵀ hK

private theorem isHermitian_mul_mul_transpose {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (P : Matrix n n ℝ) :
    (P * K * Pᵀ).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_mul_mul_conjTranspose P hK

end CongruenceHermitian

section CongruenceInertia

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Positive eigenvalue count is invariant under invertible congruence `Pᵀ * K * P`. -/
theorem posEigCount_transpose_mul_mul {K P : Matrix n n ℝ} (hK : K.IsHermitian)
    (hP : IsUnit P) (hPKP : (Pᵀ * K * P).IsHermitian) :
    posEigCount hPKP = posEigCount hK := by
  have hdet : IsUnit Pᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det P).mp hP
  have heq : (Pᵀ * K * (Pᵀ)ᵀ).toQuadraticForm'.Equivalent K.toQuadraticForm' :=
    ⟨isometryEquivCongr hdet K⟩
  rw [transpose_transpose] at heq
  rw [posEigCount_eq_sigPos, posEigCount_eq_sigPos, heq.sigPos_eq]

/-- Negative eigenvalue count is invariant under invertible congruence `Pᵀ * K * P`. -/
theorem negEigCount_transpose_mul_mul {K P : Matrix n n ℝ} (hK : K.IsHermitian)
    (hP : IsUnit P) (hPKP : (Pᵀ * K * P).IsHermitian) :
    negEigCount hPKP = negEigCount hK := by
  have hdet : IsUnit Pᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det P).mp hP
  have heq : (Pᵀ * K * (Pᵀ)ᵀ).toQuadraticForm'.Equivalent K.toQuadraticForm' :=
    ⟨isometryEquivCongr hdet K⟩
  rw [transpose_transpose] at heq
  rw [negEigCount_eq_sigNeg, negEigCount_eq_sigNeg, heq.sigNeg_eq]

/-- Zero eigenvalue count is invariant under invertible congruence `Pᵀ * K * P`. -/
theorem zeroEigCount_transpose_mul_mul {K P : Matrix n n ℝ} (hK : K.IsHermitian)
    (hP : IsUnit P) (hPKP : (Pᵀ * K * P).IsHermitian) :
    zeroEigCount hPKP = zeroEigCount hK := by
  have h1 := posEigCount_add_negEigCount_add_zeroEigCount hPKP
  have h2 := posEigCount_add_negEigCount_add_zeroEigCount hK
  rw [posEigCount_transpose_mul_mul hK hP hPKP, negEigCount_transpose_mul_mul hK hP hPKP] at h1
  omega

/-- **Sylvester's law of inertia**: for any invertible real matrix `P`, congruence `Pᵀ * K * P`
preserves the full inertia triple `(n₊, n₋, n₀)`. -/
theorem matrixInertia_transpose_mul_mul {K P : Matrix n n ℝ} (hK : K.IsHermitian)
    (hP : IsUnit P) (hPKP : (Pᵀ * K * P).IsHermitian) :
    matrixInertia hPKP = matrixInertia hK := by
  rw [matrixInertia_def, matrixInertia_def,
    posEigCount_transpose_mul_mul hK hP hPKP,
    negEigCount_transpose_mul_mul hK hP hPKP,
    zeroEigCount_transpose_mul_mul hK hP hPKP]

/-- **Sylvester's law of inertia (left-factor form)**: for any invertible real matrix `P`,
congruence `P * K * Pᵀ` preserves the full inertia triple `(n₊, n₋, n₀)`. -/
theorem matrixInertia_mul_mul_transpose {K P : Matrix n n ℝ} (hK : K.IsHermitian)
    (hP : IsUnit P) (hPKP : (P * K * Pᵀ).IsHermitian) :
    matrixInertia hPKP = matrixInertia hK := by
  have hPt : IsUnit Pᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det P).mp hP
  have hPKP' : ((Pᵀ)ᵀ * K * Pᵀ).IsHermitian := by simpa only [transpose_transpose] using hPKP
  exact (matrixInertia_congr (by rw [transpose_transpose]) hPKP hPKP').trans
    (matrixInertia_transpose_mul_mul hK hPt hPKP')

end CongruenceInertia

section BlockInertia

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Positive eigenvalue count of a real symmetric `2 × 2` block-diagonal matrix is additive. -/
theorem posEigCount_fromBlocks_zero {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAD : (fromBlocks A 0 0 D).IsHermitian) :
    posEigCount hAD = posEigCount hA + posEigCount hD := by
  have heq : (fromBlocks A 0 0 D).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod D.toQuadraticForm') := ⟨isometryEquivFromBlocks A D⟩
  rw [posEigCount_eq_sigPos, posEigCount_eq_sigPos, posEigCount_eq_sigPos,
    heq.sigPos_eq, QuadraticForm.sigPos_prod]

/-- Negative eigenvalue count of a real symmetric `2 × 2` block-diagonal matrix is additive. -/
theorem negEigCount_fromBlocks_zero {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAD : (fromBlocks A 0 0 D).IsHermitian) :
    negEigCount hAD = negEigCount hA + negEigCount hD := by
  have heq : (fromBlocks A 0 0 D).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod D.toQuadraticForm') := ⟨isometryEquivFromBlocks A D⟩
  rw [negEigCount_eq_sigNeg, negEigCount_eq_sigNeg, negEigCount_eq_sigNeg,
    heq.sigNeg_eq, QuadraticForm.sigNeg_prod]

/-- Zero eigenvalue count of a real symmetric `2 × 2` block-diagonal matrix is additive. -/
theorem zeroEigCount_fromBlocks_zero {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAD : (fromBlocks A 0 0 D).IsHermitian) :
    zeroEigCount hAD = zeroEigCount hA + zeroEigCount hD := by
  have h1 := posEigCount_add_negEigCount_add_zeroEigCount hAD
  have h2 := posEigCount_add_negEigCount_add_zeroEigCount hA
  have h3 := posEigCount_add_negEigCount_add_zeroEigCount hD
  rw [Fintype.card_sum, posEigCount_fromBlocks_zero hA hD hAD,
    negEigCount_fromBlocks_zero hA hD hAD] at h1
  omega

/-- **Block-diagonal inertia additivity**: for real symmetric blocks `A` and `D`, the inertia of
`fromBlocks A 0 0 D` is the componentwise sum of the inertias of `A` and `D`. -/
theorem matrixInertia_fromBlocks_zero {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAD : (fromBlocks A 0 0 D).IsHermitian) :
    matrixInertia hAD =
      (posEigCount hA + posEigCount hD,
        negEigCount hA + negEigCount hD,
        zeroEigCount hA + zeroEigCount hD) := by
  rw [matrixInertia_def, posEigCount_fromBlocks_zero hA hD hAD,
    negEigCount_fromBlocks_zero hA hD hAD, zeroEigCount_fromBlocks_zero hA hD hAD]

/-- **Block LDU inertia formula for `stabilizedSaddleMatrix A B S`**: whenever `A` is symmetric
and invertible and `stabilizedSaddleMatrix A B S` and `stabilizedSchur A B S` are symmetric, the
inertia of `stabilizedSaddleMatrix A B S` is determined by `A` and `-stabilizedSchur A B S`. -/
theorem matrixInertia_stabilizedSaddleMatrix_of_isUnit {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {S : Matrix m m ℝ} (hA_symm : A.IsSymm) (hA_unit : IsUnit A)
    (hA : A.IsHermitian) (hSchur : (stabilizedSchur A B S).IsHermitian)
    (hK : (stabilizedSaddleMatrix A B S).IsHermitian) :
    matrixInertia hK =
      (posEigCount hA + negEigCount hSchur,
        negEigCount hA + posEigCount hSchur,
        zeroEigCount hA + zeroEigCount hSchur) := by
  let L : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 (B * A⁻¹) 1
  let D : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks A 0 0 (-stabilizedSchur A B S)
  have hL_unit : IsUnit L := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hL_tr : Lᵀ = fromBlocks 1 (A⁻¹ * Bᵀ) 0 1 := by
    simp only [L, fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul,
      transpose_nonsing_inv, hA_symm.eq]
  have hldu : stabilizedSaddleMatrix A B S = L * D * Lᵀ := by
    rw [hL_tr]
    exact stabilizedSaddleMatrix_eq_ldu B S hA_unit
  have hD_herm : D.IsHermitian :=
    hA.fromBlocks conjTranspose_zero hSchur.neg
  have hLDL_herm : (L * D * Lᵀ).IsHermitian := isHermitian_mul_mul_transpose hD_herm L
  rw [matrixInertia_congr hldu hK hLDL_herm,
    matrixInertia_mul_mul_transpose hD_herm hL_unit hLDL_herm,
    matrixInertia_fromBlocks_zero hA hSchur.neg hD_herm,
    posEigCount_neg, negEigCount_neg, zeroEigCount_neg]

/-- If `A` and `stabilizedSchur A B S` are positive definite, then
`stabilizedSaddleMatrix A B S` has exact inertia `(Fintype.card n, Fintype.card m, 0)`. -/
theorem matrixInertia_stabilizedSaddleMatrix_of_posDef_stabilizedSchur
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hSchur : (stabilizedSchur A B S).PosDef)
    (hK : (stabilizedSaddleMatrix A B S).IsHermitian) :
    matrixInertia hK = (Fintype.card n, Fintype.card m, 0) := by
  have hA_in := (matrixInertia_eq_card_iff_posDef hA.isHermitian).mpr hA
  have hS_in := (matrixInertia_eq_card_iff_posDef hSchur.isHermitian).mpr hSchur
  rw [matrixInertia_eq_iff] at hA_in hS_in
  rw [matrixInertia_stabilizedSaddleMatrix_of_isUnit
      (isHermitian_iff_isSymm.mp hA.isHermitian) hA.isUnit
      hA.isHermitian hSchur.isHermitian hK,
    hA_in.1, hA_in.2.1, hA_in.2.2, hS_in.1, hS_in.2.1, hS_in.2.2, add_zero, zero_add]

/-- If `A` is positive definite, `S` is positive semidefinite, and `ker Bᵀ ∩ ker S = {0}`, then
`stabilizedSaddleMatrix A B S` has exact inertia `(Fintype.card n, Fintype.card m, 0)`. -/
theorem matrixInertia_stabilizedSaddleMatrix_of_posDef
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hS : S.PosSemidef)
    (hker : ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → S *ᵥ q = 0 → q = 0)
    (hK : (stabilizedSaddleMatrix A B S).IsHermitian) :
    matrixInertia hK = (Fintype.card n, Fintype.card m, 0) :=
  matrixInertia_stabilizedSaddleMatrix_of_posDef_stabilizedSchur hA
    ((hA.posDef_stabilizedSchur_iff hS).mpr hker) hK

/-- If `A` is positive definite, `S` is positive semidefinite, and `B` has full row rank, then
`stabilizedSaddleMatrix A B S` has exact inertia `(Fintype.card n, Fintype.card m, 0)`. -/
theorem matrixInertia_stabilizedSaddleMatrix_of_hasFullRowRank
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hS : S.PosSemidef) (hB : B.HasFullRowRank)
    (hK : (stabilizedSaddleMatrix A B S).IsHermitian) :
    matrixInertia hK = (Fintype.card n, Fintype.card m, 0) :=
  matrixInertia_stabilizedSaddleMatrix_of_posDef_stabilizedSchur hA
    (hA.posDef_stabilizedSchur_of_hasFullRowRank hS hB) hK

end BlockInertia

/-! ### 2. Gould / Nocedal–Wright KKT Saddle-Point Nonsingularity and Inertia -/

section GouldInertia

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **KKT saddle-point nonsingularity (without symmetry of `H`)**: if `B` has full row rank and
`H` is strictly positive on nonzero vectors in `ker B`, then `stabilizedSaddleMatrix H B 0` is
invertible. -/
theorem isUnit_stabilizedSaddleMatrix_zero_of_pos_on_ker
    {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank)
    (hH_ker : ∀ ξ : n → ℝ, ξ ≠ 0 → B *ᵥ ξ = 0 → 0 < ξ ⬝ᵥ (H *ᵥ ξ)) :
    IsUnit (stabilizedSaddleMatrix H B 0) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨z, hz_ne, hz_eq⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  let u : n → ℝ := z ∘ Sum.inl
  let p : m → ℝ := z ∘ Sum.inr
  have hz_sum : Sum.elim u p = z := Sum.elim_comp_inl_inr z
  rw [← hz_sum, stabilizedSaddleMatrix_mulVec_sumElim, zero_mulVec, sub_zero] at hz_eq
  have h1 : H *ᵥ u + Bᵀ *ᵥ p = 0 := by
    ext i; exact congrFun hz_eq (Sum.inl i)
  have h2 : B *ᵥ u = 0 := by
    ext j; exact congrFun hz_eq (Sum.inr j)
  have hu0 : u = 0 := by
    by_contra hu_ne
    have hpos := hH_ker u hu_ne h2
    have hBp : u ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, h2, zero_dotProduct]
    have hdot : u ⬝ᵥ (H *ᵥ u + Bᵀ *ᵥ p) = 0 := by rw [h1, dotProduct_zero]
    rw [dotProduct_add, hBp, add_zero] at hdot
    exact hpos.ne' hdot
  have hp0 : p = 0 := by
    rw [hu0, mulVec_zero, zero_add] at h1
    exact hB.transpose_mulVec_eq_zero_iff.mp h1
  apply hz_ne
  rw [← hz_sum, hu0, hp0]
  ext (i | j) <;> rfl

/-- **Gould's theorem (Nocedal–Wright inertia equivalence)**: for symmetric `H`, the KKT matrix
`stabilizedSaddleMatrix H B 0` has exact inertia `(Fintype.card n, Fintype.card m, 0)` if and only
if `B` has full row rank and `H` is strictly positive on nonzero vectors in `ker B`. -/
theorem matrixInertia_stabilizedSaddleMatrix_zero_iff
    {H : Matrix n n ℝ} (hH : H.IsSymm) (B : Matrix m n ℝ)
    (hK : (stabilizedSaddleMatrix H B 0).IsHermitian) :
    matrixInertia hK = (Fintype.card n, Fintype.card m, 0) ↔
      B.HasFullRowRank ∧ ∀ ξ : n → ℝ, ξ ≠ 0 → B *ᵥ ξ = 0 → 0 < ξ ⬝ᵥ (H *ᵥ ξ) := by
  constructor
  · intro hInert
    obtain ⟨hpos, _, hzero⟩ := (matrixInertia_eq_iff hK).mp hInert
    have hUnit : IsUnit (stabilizedSaddleMatrix H B 0) :=
      (zeroEigCount_eq_zero_iff_isUnit hK).mp hzero
    obtain ⟨uK, huK⟩ := hUnit
    have hB : B.HasFullRowRank := by
      rw [hasFullRowRank_iff_transpose_mulVec_injective]
      intro p₁ p₂ hp
      have hsub : Bᵀ *ᵥ (p₁ - p₂) = 0 := by rw [mulVec_sub, hp, sub_self]
      have hmul : stabilizedSaddleMatrix H B 0 *ᵥ Sum.elim 0 (p₁ - p₂) = 0 := by
        rw [stabilizedSaddleMatrix_mulVec_sumElim]
        simp only [mulVec_zero, zero_mulVec, hsub, add_zero, sub_zero]
        ext (i | j) <;> rfl
      have hsol : Sum.elim (0 : n → ℝ) (p₁ - p₂) = 0 := by
        calc Sum.elim (0 : n → ℝ) (p₁ - p₂)
            = (↑uK⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ
                ((↑uK : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ Sum.elim 0 (p₁ - p₂)) := by
              rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
          _ = 0 := by rw [huK, hmul, mulVec_zero]
      apply sub_eq_zero.mp
      ext j
      exact congrFun hsol (Sum.inr j)
    refine ⟨hB, fun ξ hξ_ne hBξ ↦ ?_⟩
    by_contra! hHξ
    let φ₀ : (ℝ × (m → ℝ)) →ₗ[ℝ] (n ⊕ m → ℝ) :=
      { toFun := fun tp ↦ Sum.elim (tp.1 • ξ) tp.2
        map_add' := fun tp₁ tp₂ ↦ by
          ext (i | j) <;> simp [add_smul]
        map_smul' := fun c tp ↦ by
          ext (i | j) <;>
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, mul_assoc] }
    let φ : (ℝ × (m → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (n ⊕ m) :=
      (WithLp.linearEquiv 2 ℝ (n ⊕ m → ℝ)).symm.toLinearMap.comp φ₀
    have hφ_inj : Function.Injective φ := by
      intro tp₁ tp₂ hφeq
      have hsum : Sum.elim (tp₁.1 • ξ) tp₁.2 = Sum.elim (tp₂.1 • ξ) tp₂.2 :=
        congrArg (WithLp.ofLp (p := 2)) hφeq
      have hp_eq : tp₁.2 = tp₂.2 := by
        ext j; exact congrFun hsum (Sum.inr j)
      have ht_eq : (tp₁.1 - tp₂.1) • ξ = 0 := by
        ext i
        have hi := congrFun hsum (Sum.inl i)
        simp only [Sum.elim_inl, Pi.smul_apply, Pi.zero_apply, sub_smul] at hi ⊢
        linarith
      have ht0 : tp₁.1 = tp₂.1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp ht_eq).resolve_right hξ_ne)
      exact Prod.ext ht0 hp_eq
    let W : Submodule ℝ (EuclideanSpace ℝ (n ⊕ m)) := LinearMap.range φ
    have hW_dim : Module.finrank ℝ W = 1 + Fintype.card m := by
      rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_prod,
        Module.finrank_self, Module.finrank_fintype_fun_eq_card]
    have hW_nonpos : ∀ x ∈ W,
        x.ofLp ⬝ᵥ (stabilizedSaddleMatrix H B 0 *ᵥ x.ofLp) ≤ 0 := by
      rintro _ ⟨⟨t, p⟩, rfl⟩
      change Sum.elim (t • ξ) p ⬝ᵥ (stabilizedSaddleMatrix H B 0 *ᵥ Sum.elim (t • ξ) p) ≤ 0
      have hBp : (t • ξ) ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_smul, hBξ, smul_zero, zero_dotProduct]
      rw [stabilizedSaddleMatrix_mulVec_sumElim, zero_mulVec, sub_zero,
        mulVec_smul B, hBξ, smul_zero, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero,
        dotProduct_add, hBp, add_zero, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← sq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hHξ
    have hbound := finrank_add_posEigCount_le_card_of_dotProduct_nonpos hK W hW_nonpos
    rw [hW_dim, hpos, Fintype.card_sum] at hbound
    omega
  · rintro ⟨hB, hH_ker⟩
    have hpos_M : ∀ d : n → ℝ, d ≠ 0 → (Bᵀ)ᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (H *ᵥ d) := by
      simpa only [transpose_transpose] using hH_ker
    obtain ⟨ρ, _, hρ_pd⟩ :=
      Optimization.exists_posDef_add_smul_mul_transpose_of_pos_on_ker hH hpos_M
    have hHρ : (H + ρ • (Bᵀ * B)).PosDef := by
      simpa only [transpose_transpose] using hρ_pd ρ le_rfl
    let U : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 ((ρ / 2) • B) 1
    have hU : IsUnit U := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
    have hcong : Uᵀ * stabilizedSaddleMatrix H B 0 * U =
        stabilizedSaddleMatrix (H + ρ • (Bᵀ * B)) B 0 := by
      rw [stabilizedSaddleMatrix_def, stabilizedSaddleMatrix_def]
      simp only [U, fromBlocks_transpose, transpose_one, transpose_zero, transpose_smul,
        neg_zero, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
        Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul]
      rw [fromBlocks_inj]
      refine ⟨?_, rfl, rfl, rfl⟩
      rw [add_assoc, ← add_smul, add_halves]
    have hUtKU : (Uᵀ * stabilizedSaddleMatrix H B 0 * U).IsHermitian :=
      isHermitian_transpose_mul_mul hK U
    have hKρ : (stabilizedSaddleMatrix (H + ρ • (Bᵀ * B)) B 0).IsHermitian := by
      rwa [hcong] at hUtKU
    rw [← matrixInertia_transpose_mul_mul hK hU hUtKU,
      matrixInertia_congr hcong hUtKU hKρ]
    exact matrixInertia_stabilizedSaddleMatrix_of_hasFullRowRank hHρ PosSemidef.zero hB hKρ

end GouldInertia

/-- Unique solvability of the KKT linear system `stabilizedSaddleMatrix H B 0 *ᵥ z = Sum.elim f g`
whenever `B` has full row rank and `H` is strictly positive on `ker B \ {0}`. -/
theorem existsUnique_stabilizedSaddleMatrix_zero_mulVec_of_pos_on_ker
    {n m : Type*} [Fintype n] [Fintype m]
    {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank)
    (hH_ker : ∀ ξ : n → ℝ, ξ ≠ 0 → B *ᵥ ξ = 0 → 0 < ξ ⬝ᵥ (H *ᵥ ξ))
    (f : n → ℝ) (g : m → ℝ) :
    ∃! z : n ⊕ m → ℝ, stabilizedSaddleMatrix H B 0 *ᵥ z = Sum.elim f g := by
  classical
  obtain ⟨M, hM⟩ := isUnit_stabilizedSaddleMatrix_zero_of_pos_on_ker hB hH_ker
  refine ⟨(↑M⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ Sum.elim f g, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [← hM, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hz, ← hM, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-! ### 3. Wächter–Biegler IPOPT Algorithm IC Inertia Regularization -/

private lemma exists_nonneg_shift_posDef {n : Type*} [Finite n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    ∃ δw₀ : ℝ, 0 ≤ δw₀ ∧ ∀ δw ≥ δw₀, (H + δw • (1 : Matrix n n ℝ)).PosDef := by
  have := Fintype.ofFinite n
  let C : ℝ := ∑ i : n, ∑ j : n, |H i j|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C + 1, by linarith, fun δw hδw ↦ ?_⟩
  have hsymm : (H + δw • (1 : Matrix n n ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (hH.add (isSymm_one.smul δw))
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx_ne ↦ ?_
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hxi_sq : ∀ i : n, x i * x i ≤ x ⬝ᵥ x := fun i ↦
    Finset.single_le_sum (f := fun k ↦ x k * x k) (fun k _ ↦ mul_self_nonneg (x k))
      (Finset.mem_univ i)
  have hquad : |x ⬝ᵥ (H *ᵥ x)| ≤ C * (x ⬝ᵥ x) := by
    have hexp : x ⬝ᵥ (H *ᵥ x) = ∑ i : n, ∑ j : n, H i j * (x i * x j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    calc |∑ i : n, ∑ j : n, H i j * (x i * x j)|
        ≤ ∑ i : n, ∑ j : n, |H i j| * |x i * x j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            by rw [abs_mul])
      _ ≤ ∑ i : n, ∑ j : n, |H i j| * (x ⬝ᵥ x) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := hxi_sq i
          have h2 := hxi_sq j
          rw [abs_mul]
          have ha : |x i| * |x i| = x i * x i := abs_mul_abs_self (x i)
          have hb : |x j| * |x j| = x j * x j := abs_mul_abs_self (x j)
          nlinarith [sq_nonneg (|x i| - |x j|)]
      _ = C * (x ⬝ᵥ x) := by
          simp only [C, ← Finset.sum_mul]
  have hlow : -(C * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (H *ᵥ x) := (abs_le.mp hquad).1
  have hδw_mul : (C + 1) * (x ⬝ᵥ x) ≤ δw * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right hδw hx_pos.le
  linarith

section InertiaRegularization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **IPOPT Algorithm IC unstabilized threshold regularization**: for symmetric `H` and
full-row-rank `B`, there exists `δw₀ ≥ 0` such that for all `δw ≥ δw₀`,
`stabilizedSaddleMatrix (H + δw • 1) B 0` is invertible and has inertia
`(Fintype.card n, Fintype.card m, 0)`. -/
theorem exists_threshold_shift_inertia_stabilizedSaddleMatrix_zero
    {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.IsSymm) (hB : B.HasFullRowRank) :
    ∃ δw₀ : ℝ, 0 ≤ δw₀ ∧ ∀ δw ≥ δw₀,
      ∀ hK : (stabilizedSaddleMatrix (H + δw • 1) B 0).IsHermitian,
        matrixInertia hK = (Fintype.card n, Fintype.card m, 0) ∧
          IsUnit (stabilizedSaddleMatrix (H + δw • 1) B 0) := by
  obtain ⟨δw₀, hδw₀, hpd⟩ := exists_nonneg_shift_posDef hH
  refine ⟨δw₀, hδw₀, fun δw hδw hK ↦ ?_⟩
  have hInert := matrixInertia_stabilizedSaddleMatrix_of_hasFullRowRank
    (hpd δw hδw) PosSemidef.zero hB hK
  exact ⟨hInert, (zeroEigCount_eq_zero_iff_isUnit hK).mp ((matrixInertia_eq_iff hK).mp hInert).2.2⟩

/-- **IPOPT Algorithm IC unstabilized inertia regularization**: if `H` is symmetric and `B` has
full row rank, there exists `δw ≥ 0` such that `stabilizedSaddleMatrix (H + δw • 1) B 0` has
exact inertia `(Fintype.card n, Fintype.card m, 0)` and is invertible. -/
theorem exists_nonneg_shift_inertia_stabilizedSaddleMatrix_zero
    {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.IsSymm) (hB : B.HasFullRowRank) :
    ∃ δw : ℝ, 0 ≤ δw ∧
      ∀ hK : (stabilizedSaddleMatrix (H + δw • 1) B 0).IsHermitian,
        matrixInertia hK = (Fintype.card n, Fintype.card m, 0) ∧
          IsUnit (stabilizedSaddleMatrix (H + δw • 1) B 0) := by
  obtain ⟨δw₀, hδw₀, h⟩ := exists_threshold_shift_inertia_stabilizedSaddleMatrix_zero hH hB
  exact ⟨δw₀, hδw₀, h δw₀ le_rfl⟩

/-- **IPOPT Algorithm IC primal-dual threshold regularization**: for any symmetric `H`, any
(possibly rank-deficient) `B`, and any dual shift `δc > 0`, there exists `δw₀ ≥ 0` such that for
all `δw ≥ δw₀`, `stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)` is invertible with exact inertia
`(Fintype.card n, Fintype.card m, 0)`. -/
theorem exists_threshold_shift_inertia_stabilizedSaddleMatrix_pos
    {H : Matrix n n ℝ} (hH : H.IsSymm) (B : Matrix m n ℝ) {δc : ℝ} (hδc : 0 < δc) :
    ∃ δw₀ : ℝ, 0 ≤ δw₀ ∧ ∀ δw ≥ δw₀,
      ∀ hK : (stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)).IsHermitian,
        matrixInertia hK = (Fintype.card n, Fintype.card m, 0) ∧
          IsUnit (stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)) := by
  obtain ⟨δw₀, hδw₀, hpd⟩ := exists_nonneg_shift_posDef hH
  have hS_pd : (δc • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul hδc
  have hker : ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → (δc • (1 : Matrix m m ℝ)) *ᵥ q = 0 → q = 0 :=
    fun q _ hSq ↦ hS_pd.mulVec_injective (by simpa only [mulVec_zero] using hSq)
  refine ⟨δw₀, hδw₀, fun δw hδw hK ↦ ?_⟩
  have hInert := matrixInertia_stabilizedSaddleMatrix_of_posDef
    (hpd δw hδw) hS_pd.posSemidef hker hK
  exact ⟨hInert, (zeroEigCount_eq_zero_iff_isUnit hK).mp ((matrixInertia_eq_iff hK).mp hInert).2.2⟩

/-- **IPOPT Algorithm IC primal-dual inertia regularization**: for any symmetric `H`, any
(possibly rank-deficient) `B`, and any `δc > 0`, there exists `δw ≥ 0` such that
`stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)` has exact inertia
`(Fintype.card n, Fintype.card m, 0)` and is invertible. -/
theorem exists_nonneg_shift_inertia_stabilizedSaddleMatrix_pos
    {H : Matrix n n ℝ} (hH : H.IsSymm) (B : Matrix m n ℝ) {δc : ℝ} (hδc : 0 < δc) :
    ∃ δw : ℝ, 0 ≤ δw ∧
      ∀ hK : (stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)).IsHermitian,
        matrixInertia hK = (Fintype.card n, Fintype.card m, 0) ∧
          IsUnit (stabilizedSaddleMatrix (H + δw • 1) B (δc • 1)) := by
  obtain ⟨δw₀, hδw₀, h⟩ := exists_threshold_shift_inertia_stabilizedSaddleMatrix_pos hH B hδc
  exact ⟨δw₀, hδw₀, h δw₀ le_rfl⟩

end InertiaRegularization

/-! ### 4. Singular-Value Lower Bound Bridge for Tall Jacobian Transpose -/

section SingularValueBridge

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Singular-value lower bound vs. Euclidean norm expansion**: for `A : Matrix n m ℝ` and
`σ₀ : ℝ`, every singular value of `toEuclideanLin A` of index `< Fintype.card m` is at least `σ₀`
if and only if `σ₀ * ‖v‖ ≤ ‖toEuclideanLin A v‖` holds for every `v : EuclideanSpace ℝ m`. -/
theorem forall_lt_card_le_singularValues_iff_norm_le (A : Matrix n m ℝ) (σ₀ : ℝ) :
    (∀ k < Fintype.card m, σ₀ ≤ (toEuclideanLin A).singularValues k) ↔
      ∀ v : EuclideanSpace ℝ m, σ₀ * ‖v‖ ≤ ‖toEuclideanLin A v‖ := by
  let T := toEuclideanLin A
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  constructor
  · intro h v
    rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm_pos
    · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
      rw [Subsingleton.elim v 0, norm_zero, mul_zero, map_zero, norm_zero]
    · let k₀ : ℕ := Fintype.card m - 1
      have hk₀ : k₀ < Fintype.card m := Nat.sub_lt hm_pos Nat.one_pos
      have hspan : T.rightSingularBasis.spanIndices
          {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) | (i : ℕ) ≤ k₀} = ⊤ := by
        have huniv :
            {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) | (i : ℕ) ≤ k₀} = Set.univ := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          have hi : (i : ℕ) < Fintype.card m := hfin ▸ i.isLt
          omega
        rw [huniv, OrthonormalBasis.spanIndices_eq_span, Set.image_univ,
          ← OrthonormalBasis.coe_toBasis, T.rightSingularBasis.toBasis.span_eq]
      have hv_mem : v ∈ T.rightSingularBasis.spanIndices
          {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) | (i : ℕ) ≤ k₀} := by
        rw [hspan]; trivial
      exact (mul_le_mul_of_nonneg_right (h k₀ hk₀) (norm_nonneg v)).trans
        (T.singularValues_mul_norm_le_norm_apply hv_mem)
  · intro hv k hk
    let ik : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) := ⟨k, hfin.symm ▸ hk⟩
    have hu := hv (T.rightSingularBasis ik)
    rw [T.rightSingularBasis.norm_eq_one ik, mul_one, T.norm_apply_rightSingularBasis ik] at hu
    exact hu

/-- When `0 < Fintype.card m`, bounding all `< Fintype.card m` singular values of `A` below by
`σ₀` is equivalent to bounding the `(Fintype.card m - 1)`-th singular value below by `σ₀`. -/
theorem forall_lt_card_le_singularValues_iff_le_last (A : Matrix n m ℝ)
    (hm : 0 < Fintype.card m) (σ₀ : ℝ) :
    (∀ k < Fintype.card m, σ₀ ≤ (toEuclideanLin A).singularValues k) ↔
      σ₀ ≤ (toEuclideanLin A).singularValues (Fintype.card m - 1) := by
  refine ⟨fun h ↦ h (Fintype.card m - 1) (Nat.sub_lt hm Nat.one_pos), fun h k hk ↦ ?_⟩
  exact h.trans ((toEuclideanLin A).singularValues_antitone (Nat.le_sub_one_of_lt hk))

/-- If all `< Fintype.card m` singular values of `A : Matrix n m ℝ` are bounded below by
`σ₀ > 0`, then `Aᵀ : Matrix m n ℝ` has full row rank. -/
theorem hasFullRowRank_transpose_of_forall_lt_card_le_singularValues
    {A : Matrix n m ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (h : ∀ k < Fintype.card m, σ₀ ≤ (toEuclideanLin A).singularValues k) :
    Aᵀ.HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_injective, transpose_transpose]
  have hinj : Function.Injective (toEuclideanLin A) := by
    rw [(toEuclideanLin A).injective_iff_forall_lt_finrank_singularValues_pos,
      finrank_euclideanSpace]
    exact fun k hk ↦ hσ₀.trans_le (h k hk)
  intro x y hxy
  have heq : toEuclideanLin A (WithLp.toLp 2 x) = toEuclideanLin A (WithLp.toLp 2 y) :=
    WithLp.ofLp_injective 2 hxy
  exact congrArg (WithLp.ofLp (p := 2)) (hinj heq)

/-- If `σ₀ * ‖v‖ ≤ ‖toEuclideanLin A v‖` holds for all `v : EuclideanSpace ℝ m` with `σ₀ > 0`,
then `Aᵀ` has full row rank. -/
theorem hasFullRowRank_transpose_of_norm_le
    {A : Matrix n m ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (h : ∀ v : EuclideanSpace ℝ m, σ₀ * ‖v‖ ≤ ‖toEuclideanLin A v‖) :
    Aᵀ.HasFullRowRank :=
  hasFullRowRank_transpose_of_forall_lt_card_le_singularValues hσ₀
    ((forall_lt_card_le_singularValues_iff_norm_le A σ₀).mpr h)

/-- When `0 < Fintype.card m` and `0 < σ₀ ≤ (toEuclideanLin A).singularValues (Fintype.card m - 1)`,
`Aᵀ` has full row rank. -/
theorem hasFullRowRank_transpose_of_le_singularValues_last
    {A : Matrix n m ℝ} (hm : 0 < Fintype.card m) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (h : σ₀ ≤ (toEuclideanLin A).singularValues (Fintype.card m - 1)) :
    Aᵀ.HasFullRowRank :=
  hasFullRowRank_transpose_of_forall_lt_card_le_singularValues hσ₀
    ((forall_lt_card_le_singularValues_iff_le_last A hm σ₀).mpr h)

end SingularValueBridge

/-! ### 5. Concrete `Fin 2` / `Fin 1` Benchmark Witnesses -/

section Witnesses

/-- **Indefinite reduced-Hessian witness on `Fin 2 × Fin 1`**: `H = diag(1, -1)` is symmetric
indefinite (`¬ H.PosDef`, `¬ H.PosSemidef`), `B = [0, 1]` has full row rank, `H` is strictly
positive on `ker B \ {0}`, and `stabilizedSaddleMatrix H B 0` is invertible with exact inertia
`(2, 1, 0)`. -/
theorem exists_indefinite_pos_on_ker_inertia_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      H.IsSymm ∧ ¬ H.PosDef ∧ ¬ H.PosSemidef ∧ B.HasFullRowRank ∧
        (∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → B *ᵥ ξ = 0 → 0 < ξ ⬝ᵥ (H *ᵥ ξ)) ∧
        IsUnit (stabilizedSaddleMatrix H B 0) ∧
        ∀ hK : (stabilizedSaddleMatrix H B 0).IsHermitian, matrixInertia hK = (2, 1, 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1]]
  have hH_symm : H.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hnot_psd : ¬ H.PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg ![(0 : ℝ), 1]
    simp [H, dotProduct, mulVec, Fin.sum_univ_two] at hnn
    linarith
  have hnot_pd : ¬ H.PosDef := fun hpd ↦ hnot_psd hpd.posSemidef
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![0, y 0], ?_⟩
    ext i; fin_cases i
    simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hker : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → B *ᵥ ξ = 0 → 0 < ξ ⬝ᵥ (H *ᵥ ξ) := by
    intro ξ hξ hBξ
    have hξ1 : ξ 1 = 0 := by
      have h0 := congrFun hBξ 0
      simpa [B, mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hξ0 : ξ 0 ≠ 0 := by
      intro h0
      apply hξ
      ext i; fin_cases i <;> assumption
    have hq : ξ ⬝ᵥ (H *ᵥ ξ) = ξ 0 * ξ 0 := by
      simp [H, dotProduct, mulVec, Fin.sum_univ_two, hξ1]
    rw [hq]
    exact mul_self_pos.mpr hξ0
  refine ⟨H, B, hH_symm, hnot_pd, hnot_psd, hB, hker,
    isUnit_stabilizedSaddleMatrix_zero_of_pos_on_ker hB hker, fun hK ↦ ?_⟩
  simpa using (matrixInertia_stabilizedSaddleMatrix_zero_iff hH_symm B hK).mpr ⟨hB, hker⟩

/-- **Degenerate reduced-Hessian sharpness counterexample on `Fin 2 × Fin 1`**: `H = diag(0, 1)`
is symmetric positive semidefinite and `B = [0, 1]` has full row rank, yet `H` vanishes on
`ker B \ {0}` and `stabilizedSaddleMatrix H B 0` is singular (`¬ IsUnit`) with inertia
`≠ (2, 1, 0)`. -/
theorem exists_degenerate_on_ker_not_isUnit_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      H.IsSymm ∧ H.PosSemidef ∧ B.HasFullRowRank ∧
        (∃ ξ : Fin 2 → ℝ, ξ ≠ 0 ∧ B *ᵥ ξ = 0 ∧ ξ ⬝ᵥ (H *ᵥ ξ) = 0) ∧
        ¬ IsUnit (stabilizedSaddleMatrix H B 0) ∧
        ∀ hK : (stabilizedSaddleMatrix H B 0).IsHermitian, matrixInertia hK ≠ (2, 1, 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 1]
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1]]
  let ξ : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hH_symm : H.IsSymm := diagonal_transpose _
  have hH_psd : H.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![0, y 0], ?_⟩
    ext i; fin_cases i
    simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num [ξ] at this
  have hBξ : B *ᵥ ξ = 0 := by
    ext i; fin_cases i
    simp [B, ξ, mulVec, dotProduct, Fin.sum_univ_two]
  have hHξ : ξ ⬝ᵥ (H *ᵥ ξ) = 0 := by
    simp [H, ξ, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
  have hnotUnit : ¬ IsUnit (stabilizedSaddleMatrix H B 0) := by
    rintro ⟨u, hu⟩
    have hz : stabilizedSaddleMatrix H B 0 *ᵥ Sum.elim ξ 0 = 0 := by
      rw [stabilizedSaddleMatrix_mulVec_sumElim]
      have hHξ_vec : H *ᵥ ξ = 0 := by
        ext i; fin_cases i <;> simp [H, ξ, mulVec_diagonal]
      simp only [hHξ_vec, hBξ, mulVec_zero, add_zero, sub_zero]
      ext (i | j) <;> rfl
    have hsol : Sum.elim ξ (0 : Fin 1 → ℝ) = 0 := by
      calc Sum.elim ξ (0 : Fin 1 → ℝ)
          = (↑u⁻¹ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) *ᵥ
              ((↑u : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) *ᵥ Sum.elim ξ 0) := by
            rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
        _ = 0 := by rw [hu, hz, mulVec_zero]
    have h0 : ξ 0 = 0 := congrFun hsol (Sum.inl 0)
    norm_num [ξ] at h0
  refine ⟨H, B, hH_symm, hH_psd, hB, ⟨ξ, hξ_ne, hBξ, hHξ⟩, hnotUnit, fun hK hInert ↦ ?_⟩
  have hker := ((matrixInertia_stabilizedSaddleMatrix_zero_iff hH_symm B hK).mp hInert).2
  exact (hker ξ hξ_ne hBξ).ne' hHξ

/-- **Algorithm IC rank-deficient regularization witness on `Fin 2 × Fin 1`**: for `H = diag(1, -1)`
and `B = 0` (`¬ B.HasFullRowRank`), the unregularized KKT matrix is singular, whereas primal-dual
shifts `δw = 2`, `δc = 1` restore invertibility and exact inertia `(2, 1, 0)`. -/
theorem exists_ic_regularization_rank_deficient_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      H.IsSymm ∧ ¬ H.PosDef ∧ ¬ B.HasFullRowRank ∧
        ¬ IsUnit (stabilizedSaddleMatrix H B 0) ∧
        IsUnit (stabilizedSaddleMatrix (H + (2 : ℝ) • 1) B ((1 : ℝ) • 1)) ∧
        ∀ hK : (stabilizedSaddleMatrix (H + (2 : ℝ) • 1) B ((1 : ℝ) • 1)).IsHermitian,
          matrixInertia hK = (2, 1, 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]
  let B : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hH_symm : H.IsSymm := diagonal_transpose _
  have hnot_pd : ¬ H.PosDef := by
    intro hpd
    have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg ![(0 : ℝ), 1]
    simp [H, dotProduct, mulVec_diagonal, Fin.sum_univ_two] at hnn
    linarith
  have hnot_B : ¬ B.HasFullRowRank := by
    intro hB
    obtain ⟨x, hx⟩ := hB.surjective_mulVec ![(1 : ℝ)]
    have h0 := congrFun hx 0
    simp [B] at h0
  have hnot_unit : ¬ IsUnit (stabilizedSaddleMatrix H B 0) := by
    rintro ⟨u, hu⟩
    have hz : stabilizedSaddleMatrix H B 0 *ᵥ Sum.elim 0 ![(1 : ℝ)] = 0 := by
      rw [stabilizedSaddleMatrix_mulVec_sumElim]
      simp only [B, mulVec_zero, transpose_zero, zero_mulVec, add_zero, sub_self]
      ext (i | j) <;> rfl
    have hsol : Sum.elim (0 : Fin 2 → ℝ) ![(1 : ℝ)] = 0 := by
      calc Sum.elim (0 : Fin 2 → ℝ) ![(1 : ℝ)]
          = (↑u⁻¹ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) *ᵥ
              ((↑u : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) *ᵥ Sum.elim 0 ![(1 : ℝ)]) := by
            rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
        _ = 0 := by rw [hu, hz, mulVec_zero]
    have h0 : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 0 := congrFun hsol (Sum.inr 0)
    norm_num at h0
  have hH2_eq : H + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![(3 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H] <;> norm_num
  have hH2_pd : (H + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [hH2_eq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_pd : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := PosDef.one.smul one_pos
  have hker : ∀ q : Fin 1 → ℝ,
      Bᵀ *ᵥ q = 0 → ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ q = 0 → q = 0 :=
    fun q _ hSq ↦ hS_pd.mulVec_injective (by simpa only [mulVec_zero] using hSq)
  refine ⟨H, B, hH_symm, hnot_pd, hnot_B, hnot_unit,
    isUnit_stabilizedSaddleMatrix_of_posDef hH2_pd hS_pd.posSemidef hker, fun hK ↦ ?_⟩
  simpa using matrixInertia_stabilizedSaddleMatrix_of_posDef hH2_pd hS_pd.posSemidef hker hK

/-- **Singular-value bridge witness on `Fin 2 × Fin 1`**: for the tall matrix `A = [[2], [0]]`,
the sole singular value is `2`, `(2 : ℝ) * ‖v‖ ≤ ‖toEuclideanLin A v‖` holds for all `v`, and
`Aᵀ` has full row rank. -/
theorem exists_singularValues_bridge_fin_two_one :
    ∃ A : Matrix (Fin 2) (Fin 1) ℝ,
      (toEuclideanLin A).singularValues 0 = 2 ∧
        (∀ v : EuclideanSpace ℝ (Fin 1), 2 * ‖v‖ ≤ ‖toEuclideanLin A v‖) ∧
        Aᵀ.HasFullRowRank := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![0]]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hAe0_norm : ‖toEuclideanLin A e0‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simp [A, e0, toLpLin_apply, Fin.sum_univ_two]
  have hsv0 : (toEuclideanLin A).singularValues 0 = 2 := by
    have h1 := (toEuclideanLin A).singularValues_eq_single_of_finrank_eq_one
      (by simp [finrank_euclideanSpace]) he0_norm
    rw [h1, Finsupp.single_eq_same, hAe0_norm]
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 1), 2 * ‖v‖ ≤ ‖toEuclideanLin A v‖ := by
    refine (forall_lt_card_le_singularValues_iff_norm_le A 2).mp ?_
    refine (forall_lt_card_le_singularValues_iff_le_last A (by decide) 2).mpr ?_
    simp [hsv0]
  exact ⟨A, hsv0, hnorm, hasFullRowRank_transpose_of_norm_le two_pos hnorm⟩

end Witnesses

end Matrix
