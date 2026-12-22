module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.Normed

/-!
# Leinster's Similarity Matrix, Weightings, Positive Spaces, and Neumann-Series Magnitude

This module develops Leinster's similarity matrix $Z_q(x, y) = q^{d(x, y)}$, its off-diagonal part
$A_q = Z_q - I$, weightings $Z_q w = \mathbf{1}$, positive pseudo-metric spaces (in the sense of
Leinster and Meckes), Leinster's metric magnitude $\mathrm{Mag}(X; q)$, strict diagonal-dominance
scales, explicit two-point and four-point witnesses, and Neumann-series invertibility of $Z_q$.

## Main definitions

* `PaperLib.MagnitudeHomology.IsMatrixWeighting`, `PaperLib.MagnitudeHomology.IsMatrixCoweighting`,
  `PaperLib.MagnitudeHomology.HasMatrixMagnitude`, `PaperLib.MagnitudeHomology.matrixMagnitude`:
  general square-matrix weightings, coweightings, existence of magnitude, and matrix magnitude.
* `PaperLib.MagnitudeHomology.similarityMatrix`: Leinster's $X \times X$ real similarity matrix
  $Z_q(x, y) = q^{d(x, y)}$ of a pseudo-metric space $X$ at scale $q \in \mathbb{R}$.
* `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix`: strictly off-diagonal part $A_q = Z_q - I$.
* `PaperLib.MagnitudeHomology.IsWeightingVector`: weighting predicate $Z_q w = \mathbf{1}$ on a
  finite pseudo-metric space (factored onto `IsMatrixWeighting`).
* `PaperLib.MagnitudeHomology.IsPosDefAt`, `PaperLib.MagnitudeHomology.IsPosDef`,
  `PaperLib.MagnitudeHomology.IsPositiveMetricSpace`: scale-`t`, unit-scale, and all-scale
  Leinster--Meckes positivity.
* `PaperLib.MagnitudeHomology.metricMagnitude`: Leinster's magnitude
  $\mathrm{Mag}(X; q) = \sum_{x, y \in X} (Z_q^{-1})_{x, y}$.
* `PaperLib.MagnitudeHomology.IsStrictlyDiagDominantScale`: strict diagonal-dominance regime
  ($0 < q < 1$ and $\sum_{y \in X} A_q(x, y) < 1$ for all $x \in X$).
* `PaperLib.MagnitudeHomology.TwoPointInt`, `PaperLib.MagnitudeHomology.FirstCoordIntPair`:
  explicit nontrivial two-point unit-distance metric witness and four-point pseudo-metric witness.

## Main results

* `PaperLib.MagnitudeHomology.similarityMatrix_eq_one_add_offDiag`,
  `PaperLib.MagnitudeHomology.IsWeightingVector.sum_eq_sum`,
  `PaperLib.MagnitudeHomology.IsPositiveMetricSpace.isUnit_similarityMatrix`,
  `PaperLib.MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector`,
  `PaperLib.MagnitudeHomology.one_le_matrixMagnitude_of_posDef`,
  `PaperLib.MagnitudeHomology.matrixMagnitude_mono_of_isPosDefAt`: weighting invariance,
  invertibility on positive spaces, weighting formula, and monotonicity for magnitude.
* `PaperLib.MagnitudeHomology.exists_pos_isStrictlyDiagDominantScale`,
  `PaperLib.MagnitudeHomology.IsStrictlyDiagDominantScale.isUnit_similarityMatrix`,
  `PaperLib.MagnitudeHomology.similarityMatrix_inv_apply_eq_tsum_pow`: existence of strict
  diagonal-dominance scales and Neumann-series inversion of $Z_q$.

## References

* T. Leinster, *The magnitude of metric spaces*, Documenta Mathematica 18 (2013), 857--905,
  DOI `10.4171/dm/415`.
* M. W. Meckes, *Positive definite metric spaces*, Positivity 17 (2013), 733--757,
  DOI `10.1007/s11117-012-0202-8`.
* Earnest Akofor, *On Quasiconvexity of Precompact-Subset Spaces*, arXiv:2308.07725 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MagnitudeHomology

/-! ### Matrix weightings, coweightings, and matrix magnitude -/

section MatrixWeighting

variable {α R : Type*} [Fintype α] [Semiring R]

/-- A vector `w : α → R` is a *weighting* for `A : Matrix α α R` if `A.mulVec w = 1`. -/
@[expose] def IsMatrixWeighting (A : Matrix α α R) (w : α → R) : Prop := A.mulVec w = 1

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsMatrixWeighting`. -/
@[simp, grind =]
lemma isMatrixWeighting_iff (A : Matrix α α R) (w : α → R) :
    IsMatrixWeighting A w ↔ A.mulVec w = 1 := Iff.rfl

/-- Entrywise sum characterization of `PaperLib.MagnitudeHomology.IsMatrixWeighting`. -/
theorem isMatrixWeighting_iff_sum (A : Matrix α α R) (w : α → R) :
    IsMatrixWeighting A w ↔ ∀ i : α, ∑ j : α, A i j * w j = 1 := by
  rw [isMatrixWeighting_iff, funext_iff]; simp [Matrix.mulVec, dotProduct]

/-- A vector `v : α → R` is a *coweighting* for `A : Matrix α α R` if `A.transpose.mulVec v = 1`. -/
@[expose] def IsMatrixCoweighting (A : Matrix α α R) (v : α → R) : Prop :=
  A.transpose.mulVec v = 1

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsMatrixCoweighting`. -/
@[simp, grind =]
lemma isMatrixCoweighting_iff (A : Matrix α α R) (v : α → R) :
    IsMatrixCoweighting A v ↔ A.transpose.mulVec v = 1 := Iff.rfl

/-- Entrywise sum characterization of `PaperLib.MagnitudeHomology.IsMatrixCoweighting`. -/
theorem isMatrixCoweighting_iff_sum (A : Matrix α α R) (v : α → R) :
    IsMatrixCoweighting A v ↔ ∀ j : α, ∑ i : α, A i j * v i = 1 := by
  rw [isMatrixCoweighting_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Coweightings of `A.transpose` coincide with weightings of `A`. -/
lemma isMatrixCoweighting_transpose_iff (A : Matrix α α R) (v : α → R) :
    IsMatrixCoweighting A.transpose v ↔ IsMatrixWeighting A v := by
  rw [isMatrixCoweighting_iff, Matrix.transpose_transpose, isMatrixWeighting_iff]

/-- Weightings of `A.transpose` coincide with coweightings of `A`. -/
lemma isMatrixWeighting_transpose_iff (A : Matrix α α R) (v : α → R) :
    IsMatrixWeighting A.transpose v ↔ IsMatrixCoweighting A v := Iff.rfl

/-- On a symmetric matrix, coweightings coincide with weightings. -/
theorem isMatrixCoweighting_iff_of_isSymm {A : Matrix α α R} (hA : A.IsSymm) (v : α → R) :
    IsMatrixCoweighting A v ↔ IsMatrixWeighting A v := by
  rw [isMatrixCoweighting_iff, hA.eq, isMatrixWeighting_iff]

/-- A square matrix `A` has magnitude if it admits both a weighting and a coweighting. -/
@[expose] def HasMatrixMagnitude (A : Matrix α α R) : Prop :=
  (∃ w : α → R, IsMatrixWeighting A w) ∧ (∃ v : α → R, IsMatrixCoweighting A v)

/-- Definitional characterization of `PaperLib.MagnitudeHomology.HasMatrixMagnitude`. -/
@[grind =]
lemma hasMatrixMagnitude_iff (A : Matrix α α R) :
    HasMatrixMagnitude A ↔
      (∃ w, IsMatrixWeighting A w) ∧ (∃ v, IsMatrixCoweighting A v) := Iff.rfl

/-- Transposing a square matrix preserves `HasMatrixMagnitude`. -/
lemma hasMatrixMagnitude_transpose_iff (A : Matrix α α R) :
    HasMatrixMagnitude A.transpose ↔ HasMatrixMagnitude A := by
  rw [hasMatrixMagnitude_iff, hasMatrixMagnitude_iff, and_comm]
  simp only [isMatrixWeighting_transpose_iff, isMatrixCoweighting_transpose_iff]

/-- A symmetric matrix has magnitude if and only if it admits a weighting. -/
theorem hasMatrixMagnitude_iff_exists_isMatrixWeighting_of_isSymm {A : Matrix α α R}
    (hA : A.IsSymm) :
    HasMatrixMagnitude A ↔ ∃ w : α → R, IsMatrixWeighting A w := by
  rw [hasMatrixMagnitude_iff]
  simp only [isMatrixCoweighting_iff_of_isSymm hA, and_self]

end MatrixWeighting

section MatrixSumInvariance

variable {α R : Type*} [Fintype α] [CommSemiring R]

/-- Any weighting `w` and coweighting `v` of `A` have the same component sum. -/
theorem sum_eq_sum_of_isMatrixWeighting_of_isMatrixCoweighting {A : Matrix α α R}
    {w v : α → R} (hw : IsMatrixWeighting A w) (hv : IsMatrixCoweighting A v) :
    ∑ i : α, w i = ∑ i : α, v i := by
  rw [isMatrixWeighting_iff_sum] at hw; rw [isMatrixCoweighting_iff_sum] at hv
  calc
    ∑ j : α, w j = ∑ j : α, (∑ i : α, A i j * v i) * w j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hv j, one_mul]
    _ = ∑ i : α, (∑ j : α, A i j * w j) * v i := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : α, v i := Finset.sum_congr rfl fun i _ ↦ by rw [hw i, one_mul]

end MatrixSumInvariance

section RealMatrixMagnitude

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The magnitude of `A : Matrix α α ℝ`, equal to the component sum of a weighting when
`HasMatrixMagnitude A` holds and `0` otherwise. -/
@[expose] noncomputable def matrixMagnitude (A : Matrix α α ℝ) : ℝ := by
  classical exact if h : HasMatrixMagnitude A then ∑ i : α, h.1.choose i else 0

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.matrixMagnitude`. -/
lemma matrixMagnitude_def (A : Matrix α α ℝ) : matrixMagnitude A =
    by classical exact if h : HasMatrixMagnitude A then ∑ i : α, h.1.choose i else 0 := rfl

/-- Outside `HasMatrixMagnitude`, the totalized `matrixMagnitude` returns `0`. -/
theorem matrixMagnitude_of_not_hasMatrixMagnitude {A : Matrix α α ℝ}
    (hA : ¬ HasMatrixMagnitude A) : matrixMagnitude A = 0 := by
  classical rw [matrixMagnitude_def]; simp only [hA, ↓reduceDIte]

/-- If `A` has magnitude and `w` is a weighting of `A`, then `matrixMagnitude A = ∑ i, w i`. -/
theorem matrixMagnitude_eq_sum_of_isMatrixWeighting {A : Matrix α α ℝ} {w : α → ℝ}
    (hw : IsMatrixWeighting A w) (hA : HasMatrixMagnitude A) :
    matrixMagnitude A = ∑ i : α, w i := by
  classical rw [matrixMagnitude_def]; simp only [hA, ↓reduceDIte]
  obtain ⟨v, hv⟩ := hA.2
  exact (sum_eq_sum_of_isMatrixWeighting_of_isMatrixCoweighting hA.1.choose_spec hv).trans
    (sum_eq_sum_of_isMatrixWeighting_of_isMatrixCoweighting hw hv).symm

/-- If `A` has magnitude and `v` is a coweighting of `A`, then `matrixMagnitude A = ∑ i, v i`. -/
theorem matrixMagnitude_eq_sum_of_isMatrixCoweighting {A : Matrix α α ℝ} {v : α → ℝ}
    (hv : IsMatrixCoweighting A v) (hA : HasMatrixMagnitude A) :
    matrixMagnitude A = ∑ i : α, v i := by
  obtain ⟨w, hw⟩ := hA.1
  rw [matrixMagnitude_eq_sum_of_isMatrixWeighting hw hA,
    sum_eq_sum_of_isMatrixWeighting_of_isMatrixCoweighting hw hv]

/-- If `A` is symmetric and `w` is a weighting of `A`, then `matrixMagnitude A = ∑ i, w i`. -/
theorem matrixMagnitude_eq_sum_of_isSymm {A : Matrix α α ℝ} (hA : A.IsSymm) {w : α → ℝ}
    (hw : IsMatrixWeighting A w) : matrixMagnitude A = ∑ i : α, w i :=
  matrixMagnitude_eq_sum_of_isMatrixWeighting hw
    ((hasMatrixMagnitude_iff_exists_isMatrixWeighting_of_isSymm hA).mpr ⟨w, hw⟩)

/-- Transposing a real square matrix preserves its magnitude. -/
@[simp] theorem matrixMagnitude_transpose (A : Matrix α α ℝ) :
    matrixMagnitude A.transpose = matrixMagnitude A := by
  by_cases hA : HasMatrixMagnitude A
  · obtain ⟨w, hw⟩ := hA.1
    rw [matrixMagnitude_eq_sum_of_isMatrixCoweighting
        ((isMatrixCoweighting_transpose_iff A w).mpr hw)
        ((hasMatrixMagnitude_transpose_iff A).mpr hA),
      matrixMagnitude_eq_sum_of_isMatrixWeighting hw hA]
  · rw [matrixMagnitude_of_not_hasMatrixMagnitude hA,
      matrixMagnitude_of_not_hasMatrixMagnitude (by rwa [hasMatrixMagnitude_transpose_iff])]

private lemma isMatrixWeighting_submatrix_equiv {R : Type*} [Semiring R] (e : β ≃ α)
    {A : Matrix α α R} {w : α → R} (hw : IsMatrixWeighting A w) :
    IsMatrixWeighting (A.submatrix e e) (w ∘ e) := by
  rw [isMatrixWeighting_iff_sum]; intro i
  have hrow := (isMatrixWeighting_iff_sum _ _).mp hw (e i)
  rw [← e.sum_comp fun j ↦ A (e i) j * w j] at hrow
  simpa [Matrix.submatrix_apply] using hrow

private lemma exists_isMatrixWeighting_submatrix_equiv {R : Type*} [Semiring R] (e : β ≃ α)
    (A : Matrix α α R) :
    (∃ w : β → R, IsMatrixWeighting (A.submatrix e e) w) ↔
      ∃ w : α → R, IsMatrixWeighting A w := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w ∘ e.symm, (isMatrixWeighting_iff_sum _ _).mpr fun i ↦ ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨w ∘ e, isMatrixWeighting_submatrix_equiv e hw⟩⟩
  have hrow := (isMatrixWeighting_iff_sum _ _).mp hw (e.symm i)
  rw [← e.sum_comp fun j ↦ A i j * (w ∘ e.symm) j]
  simpa [Matrix.submatrix_apply] using hrow

/-- Reindexing a square matrix by an equivalence preserves `HasMatrixMagnitude`. -/
theorem hasMatrixMagnitude_submatrix_equiv {R : Type*} [Semiring R] (e : β ≃ α)
    (A : Matrix α α R) : HasMatrixMagnitude (A.submatrix e e) ↔ HasMatrixMagnitude A := by
  rw [hasMatrixMagnitude_iff, hasMatrixMagnitude_iff]
  refine and_congr (exists_isMatrixWeighting_submatrix_equiv e A) ?_
  simpa only [← isMatrixWeighting_transpose_iff, ← Matrix.transpose_submatrix] using
    exists_isMatrixWeighting_submatrix_equiv e A.transpose

/-- Reindexing a real square matrix by an equivalence preserves `matrixMagnitude`. -/
theorem matrixMagnitude_submatrix_equiv (e : β ≃ α) (A : Matrix α α ℝ) :
    matrixMagnitude (A.submatrix e e) = matrixMagnitude A := by
  by_cases hA : HasMatrixMagnitude A
  · obtain ⟨w, hw⟩ := hA.1
    rw [matrixMagnitude_eq_sum_of_isMatrixWeighting (isMatrixWeighting_submatrix_equiv e hw)
        ((hasMatrixMagnitude_submatrix_equiv e A).mpr hA),
      matrixMagnitude_eq_sum_of_isMatrixWeighting hw hA]
    exact e.sum_comp w
  · rw [matrixMagnitude_of_not_hasMatrixMagnitude hA,
      matrixMagnitude_of_not_hasMatrixMagnitude
        (mt (hasMatrixMagnitude_submatrix_equiv e A).mp hA)]

end RealMatrixMagnitude

section MatrixInvertibleAndPosDef

variable {α : Type*} [Fintype α]

section Decidable

variable [DecidableEq α]

/-- Every invertible real matrix admits the weighting `A⁻¹.mulVec 1`. -/
theorem isMatrixWeighting_inv_mulVec_one {A : Matrix α α ℝ} (hA : IsUnit A) :
    IsMatrixWeighting A (A⁻¹.mulVec 1) := by
  rw [isMatrixWeighting_iff, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

/-- Every invertible real matrix admits the coweighting `A⁻¹.transpose.mulVec 1`. -/
theorem isMatrixCoweighting_inv_transpose_mulVec_one {A : Matrix α α ℝ} (hA : IsUnit A) :
    IsMatrixCoweighting A (A⁻¹.transpose.mulVec 1) := by
  rw [isMatrixCoweighting_iff, Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact
      (Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

/-- Every invertible real matrix has magnitude (`HasMatrixMagnitude`). -/
theorem hasMatrixMagnitude_of_isUnit {A : Matrix α α ℝ} (hA : IsUnit A) :
    HasMatrixMagnitude A :=
  ⟨⟨A⁻¹.mulVec 1, isMatrixWeighting_inv_mulVec_one hA⟩,
    ⟨A⁻¹.transpose.mulVec 1, isMatrixCoweighting_inv_transpose_mulVec_one hA⟩⟩

/-- For an invertible real matrix `A`, `matrixMagnitude A` is the sum of all entries of `A⁻¹`. -/
theorem matrixMagnitude_eq_sum_inv_of_isUnit {A : Matrix α α ℝ} (hA : IsUnit A) :
    matrixMagnitude A = ∑ i : α, ∑ j : α, A⁻¹ i j := by
  rw [matrixMagnitude_eq_sum_of_isMatrixWeighting (isMatrixWeighting_inv_mulVec_one hA)
      (hasMatrixMagnitude_of_isUnit hA)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct]

/-- For a positive definite real matrix `A`, `matrixMagnitude A = ∑ i, ∑ j, A⁻¹ i j`. -/
theorem matrixMagnitude_eq_sum_inv_of_posDef {A : Matrix α α ℝ} (hA : A.PosDef) :
    matrixMagnitude A = ∑ i : α, ∑ j : α, A⁻¹ i j :=
  matrixMagnitude_eq_sum_inv_of_isUnit hA.isUnit

end Decidable

/-- Every positive definite real matrix has magnitude (`HasMatrixMagnitude`). -/
theorem hasMatrixMagnitude_of_posDef {A : Matrix α α ℝ} (hA : A.PosDef) :
    HasMatrixMagnitude A := by
  classical exact hasMatrixMagnitude_of_isUnit hA.isUnit

end MatrixInvertibleAndPosDef

section EmptyMatrix

/-- Every matrix indexed by an empty type is positive definite. -/
theorem posDef_of_isEmpty {α R : Type*} [IsEmpty α] [Ring R] [PartialOrder R] [StarRing R]
    (A : Matrix α α R) : A.PosDef := by
  refine ⟨?_, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  ext i _; exact isEmptyElim i

/-- Every square matrix indexed by an empty type has magnitude. -/
theorem hasMatrixMagnitude_of_isEmpty {α R : Type*} [Fintype α] [IsEmpty α] [Semiring R]
    (A : Matrix α α R) : HasMatrixMagnitude A :=
  ⟨⟨0, by rw [isMatrixWeighting_iff, funext_iff]; exact isEmptyElim⟩,
    ⟨0, by rw [isMatrixCoweighting_iff, funext_iff]; exact isEmptyElim⟩⟩

/-- The magnitude of any empty real matrix is `0`. -/
@[simp] theorem matrixMagnitude_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α]
    (A : Matrix α α ℝ) : matrixMagnitude A = 0 := by
  rw [matrixMagnitude_eq_sum_of_isMatrixWeighting
      (show IsMatrixWeighting A 0 by
        rw [isMatrixWeighting_iff, funext_iff]; exact isEmptyElim)
      (hasMatrixMagnitude_of_isEmpty A), Finset.sum_eq_zero]
  exact fun i _ ↦ isEmptyElim i

end EmptyMatrix

/-! ### Similarity matrix, off-diagonal part, weightings, positivity, and magnitude -/

/-- Leinster's similarity matrix $Z_q(x, y) := q^{d(x, y)}$ of a pseudo-metric space $X$ at scale
parameter $q \in \mathbb{R}$. -/
@[expose] noncomputable def similarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun x y ↦ q ^ dist x y

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.similarityMatrix`. -/
lemma similarityMatrix_def (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    similarityMatrix X q = Matrix.of fun x y ↦ q ^ dist x y := by rfl

/-- Entrywise evaluation of `PaperLib.MagnitudeHomology.similarityMatrix`. -/
@[simp, grind =]
lemma similarityMatrix_apply (X : Type*) [PseudoMetricSpace X] (q : ℝ) (x y : X) :
    similarityMatrix X q x y = q ^ dist x y := by rfl

/-- Every diagonal entry of Leinster's similarity matrix $Z_q$ equals $q^{d(x, x)} = 1$, so its
diagonal vector `Matrix.diag` is the constant function `1`. -/
@[simp]
theorem similarityMatrix_diag (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    (similarityMatrix X q).diag = 1 := by
  ext x; simp

/-- Leinster's similarity matrix $Z_q$ of any pseudo-metric space $X$ is symmetric because
$d(y, x) = d(x, y)$. -/
theorem isSymm_similarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    (similarityMatrix X q).IsSymm := by
  ext x y; simp [Matrix.transpose_apply, dist_comm]

/-- The transpose of `PaperLib.MagnitudeHomology.similarityMatrix X q` is itself. -/
@[simp]
lemma transpose_similarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    (similarityMatrix X q).transpose = similarityMatrix X q :=
  (isSymm_similarityMatrix X q).eq

/-- The strictly off-diagonal similarity matrix $A_q = Z_q - I$ of a pseudo-metric space $X$ at
scale $q \in \mathbb{R}$, with entries $q^{d(x, y)}$ for $x \neq y$ and $0$ on the diagonal. -/
noncomputable def offDiagSimilarityMatrix (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ if x = y then 0 else q ^ dist x y

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix`. -/
lemma offDiagSimilarityMatrix_def (X : Type*) [PseudoMetricSpace X] [DecidableEq X] (q : ℝ) :
    offDiagSimilarityMatrix X q =
      Matrix.of fun x y ↦ if x = y then 0 else q ^ dist x y := by rfl

/-- Entrywise evaluation of `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix`. -/
@[simp, grind =]
lemma offDiagSimilarityMatrix_apply (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) (x y : X) :
    offDiagSimilarityMatrix X q x y = if x = y then 0 else q ^ dist x y := by rfl

/-- Every diagonal entry of `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix X q` vanishes. -/
@[simp]
lemma offDiagSimilarityMatrix_diag (X : Type*) [PseudoMetricSpace X] [DecidableEq X] (q : ℝ) :
    (offDiagSimilarityMatrix X q).diag = 0 := by
  ext x; simp

/-- The off-diagonal similarity matrix $A_q$ of any pseudo-metric space $X$ is symmetric. -/
theorem isSymm_offDiagSimilarityMatrix (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : (offDiagSimilarityMatrix X q).IsSymm := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.transpose_apply, hxy, Ne.symm hxy, dist_comm]

/-- For any pseudo-metric space $X$ and nonnegative scale $q \ge 0$, every entry of the
off-diagonal similarity matrix $A_q$ is nonnegative. -/
lemma offDiagSimilarityMatrix_nonneg {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {q : ℝ} (hq : 0 ≤ q) (x y : X) : 0 ≤ offDiagSimilarityMatrix X q x y := by
  by_cases hxy : x = y <;> simp [hxy, Real.rpow_nonneg hq]

/-- For any pseudo-metric space $X$ with decidable equality and scale $q \in \mathbb{R}$,
Leinster's similarity matrix $Z_q$ decomposes as $Z_q = I + A_q$, where $A_q$ is the off-diagonal
similarity matrix. -/
theorem similarityMatrix_eq_one_add_offDiag (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : similarityMatrix X q = 1 + offDiagSimilarityMatrix X q := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- Equivalently, the off-diagonal similarity matrix satisfies $A_q = Z_q - I$. -/
theorem offDiagSimilarityMatrix_eq_sub_one (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : offDiagSimilarityMatrix X q = similarityMatrix X q - 1 := by
  rw [similarityMatrix_eq_one_add_offDiag, add_sub_cancel_left]

/-- A vector $w : X \to \mathbb{R}$ is a *weighting* on a finite pseudo-metric space $X$ at scale
$q \in \mathbb{R}$ if $Z_q w = \mathbf{1}$ (`IsMatrixWeighting (similarityMatrix X q) w`). -/
@[expose] def IsWeightingVector {X : Type*} [PseudoMetricSpace X] [Fintype X] (q : ℝ)
    (w : X → ℝ) : Prop :=
  IsMatrixWeighting (similarityMatrix X q) w

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsWeightingVector`. -/
@[simp, grind =]
lemma isWeightingVector_iff {X : Type*} [PseudoMetricSpace X] [Fintype X] {q : ℝ}
    {w : X → ℝ} :
    IsWeightingVector q w ↔ (similarityMatrix X q).mulVec w = 1 := Iff.rfl

/-- Entrywise characterization of weightings: $w : X \to \mathbb{R}$ is a weighting on $X$ at
scale $q$ if and only if $\sum_{y \in X} q^{d(x, y)} w(y) = 1$ for every $x \in X$. -/
theorem isWeightingVector_iff_sum {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {q : ℝ} {w : X → ℝ} :
    IsWeightingVector q w ↔ ∀ x : X, ∑ y : X, q ^ dist x y * w y = 1 := by
  rw [isWeightingVector_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct]

/-- A pseudo-metric space $M$ is *positive definite at scale* $t \in \mathbb{R}$ if for every
finite subset $F \subseteq M$, Leinster's similarity matrix $Z_{\mathrm{e}^{-t}}$ on $F$ is
positive definite (`Matrix.PosDef`). -/
@[expose] def IsPosDefAt (M : Type*) [PseudoMetricSpace M] (t : ℝ) : Prop :=
  ∀ F : Finset M, (similarityMatrix (↥F) (Real.exp (-t))).PosDef

/-- A pseudo-metric space $M$ is *positive definite* at unit scale $t = 1$. -/
@[expose] def IsPosDef (M : Type*) [PseudoMetricSpace M] : Prop :=
  IsPosDefAt M 1

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsPosDefAt`. -/
@[grind =]
lemma isPosDefAt_iff {M : Type*} [PseudoMetricSpace M] {t : ℝ} :
    IsPosDefAt M t ↔
      ∀ F : Finset M, (similarityMatrix (↥F) (Real.exp (-t))).PosDef :=
  Iff.rfl

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsPosDef`. -/
@[simp, grind =]
lemma isPosDef_iff {M : Type*} [PseudoMetricSpace M] :
    IsPosDef M ↔ IsPosDefAt M 1 :=
  Iff.rfl

/-- A pseudo-metric space $X$ is *positive* (in the sense of Leinster--Meckes) if its similarity
matrix $Z_q$ is positive definite (`Matrix.PosDef`) for every scale $q \in (0, 1)$. -/
@[expose] def IsPositiveMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → (similarityMatrix X q).PosDef

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsPositiveMetricSpace`. -/
@[grind =]
lemma isPositiveMetricSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsPositiveMetricSpace X ↔
      ∀ q : ℝ, 0 < q → q < 1 → (similarityMatrix X q).PosDef := Iff.rfl

/-- If Leinster's similarity matrix $Z_{\mathrm{e}^{-t}}$ is positive definite on all of $X$,
then $X$ satisfies `IsPosDefAt X t`. -/
theorem isPosDefAt_of_posDef {X : Type*} [PseudoMetricSpace X] {t : ℝ}
    (h : (similarityMatrix X (Real.exp (-t))).PosDef) : IsPosDefAt X t := fun F ↦ by
  have hsub : similarityMatrix (↥F) (Real.exp (-t)) =
      (similarityMatrix X (Real.exp (-t))).submatrix Subtype.val Subtype.val := rfl
  rw [hsub]
  exact h.submatrix Subtype.val_injective

/-- For any pseudo-metric space $X$, Leinster--Meckes positivity (`IsPositiveMetricSpace X`) is
equivalent to `IsPosDefAt X t` for all $t > 0$. -/
theorem isPositiveMetricSpace_iff_forall_pos_isPosDefAt {X : Type*} [PseudoMetricSpace X] :
    IsPositiveMetricSpace X ↔ ∀ t : ℝ, 0 < t → IsPosDefAt X t := by
  classical
  rw [isPositiveMetricSpace_iff]
  refine ⟨fun h t ht ↦ isPosDefAt_of_posDef
      (h (Real.exp (-t)) (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))),
    fun h q hq0 hq1 ↦ ?_⟩
  let t : ℝ := -Real.log q
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hq : Real.exp (-t) = q := by simp [t, Real.exp_log hq0]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext a b; simp [Matrix.conjTranspose_apply, dist_comm]
  let F : Finset X := x.support
  have hpd := (h t ht) F
  let y : ↥F →₀ ℝ := Finsupp.equivFunOnFinite.symm fun z : ↥F ↦ x z.val
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    ext a
    by_cases ha : a ∈ F
    · have h0 := congrArg (fun f : ↥F →₀ ℝ ↦ f ⟨a, ha⟩) hy0
      simpa [y] using h0
    · exact Finsupp.notMem_support_iff.mp ha
  have hpos := hpd.2 hy_ne
  refine hpos.trans_eq ?_
  have hF_sum : (y.sum fun i xi ↦ y.sum fun j xj ↦
      star xi * similarityMatrix (↥F) (Real.exp (-t)) i j * xj) =
      ∑ i ∈ F, ∑ j ∈ F, star (x i) * similarityMatrix X q i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner : ∀ i : ↥F,
        (y.sum fun j xj ↦ star (y i) * similarityMatrix (↥F) (Real.exp (-t)) i j * xj) =
          ∑ j ∈ F, star (x i.val) * similarityMatrix X q i.val j * x j := fun i ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      exact Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ j.property) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ by
          simp [y, hq, Subtype.dist_eq]
    simp_rw [hinner]
    exact Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ i.property) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  rw [hF_sum, Finsupp.sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  rw [Finsupp.sum]

/-- Leinster's magnitude $\mathrm{Mag}(X; q) := \sum_{x \in X} \sum_{y \in X} (Z_q^{-1})_{x, y}$
of a finite pseudo-metric space $X$ at scale $q \in \mathbb{R}$ (meaningful whenever $Z_q$ is
invertible). -/
noncomputable def metricMagnitude (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]
    (q : ℝ) : ℝ :=
  ∑ x : X, ∑ y : X, (similarityMatrix X q)⁻¹ x y

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.metricMagnitude`. -/
lemma metricMagnitude_def (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X] (q : ℝ) :
    metricMagnitude X q = ∑ x : X, ∑ y : X, (similarityMatrix X q)⁻¹ x y := by rfl

/-- When `similarityMatrix X q` is invertible, `metricMagnitude X q` agrees with
`matrixMagnitude (similarityMatrix X q)`. -/
theorem metricMagnitude_eq_matrixMagnitude_of_isUnit {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hu : IsUnit (similarityMatrix X q)) :
    metricMagnitude X q = matrixMagnitude (similarityMatrix X q) := by
  rw [metricMagnitude_def, matrixMagnitude_eq_sum_inv_of_isUnit hu]

/-- Strict diagonal-dominance regime for Leinster's similarity matrix $Z_q = I + A_q$ on a finite
pseudo-metric space $X$: $0 < q < 1$ and $\sum_{y \in X} A_q(x, y) < 1$ for every $x \in X$. -/
def IsStrictlyDiagDominantScale (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]
    (q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ ∀ x : X, ∑ y : X, offDiagSimilarityMatrix X q x y < 1

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsStrictlyDiagDominantScale`. -/
@[grind =]
lemma isStrictlyDiagDominantScale_iff {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} :
    IsStrictlyDiagDominantScale X q ↔
      0 < q ∧ q < 1 ∧ ∀ x : X, ∑ y : X, offDiagSimilarityMatrix X q x y < 1 := Iff.rfl

/-- Scale positivity $0 < q$ extracted from `IsStrictlyDiagDominantScale X q`. -/
theorem IsStrictlyDiagDominantScale.pos {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) : 0 < q := hq.1

/-- Upper bound $q < 1$ extracted from `IsStrictlyDiagDominantScale X q`. -/
theorem IsStrictlyDiagDominantScale.lt_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) : q < 1 := hq.2.1

/-- Off-diagonal row-sum bound $\sum_{y \in X} A_q(x, y) < 1$ from
`IsStrictlyDiagDominantScale X q`. -/
theorem IsStrictlyDiagDominantScale.sum_offDiag_lt_one {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x : X) :
    ∑ y : X, offDiagSimilarityMatrix X q x y < 1 := hq.2.2 x

/-! ### Weighting invariance, invertibility on positive spaces, and magnitude via weightings -/

/-- Any two weightings $w_1, w_2$ on a finite pseudo-metric space $X$ at the same scale $q$ have
equal total weight $\sum_{x \in X} w_1(x) = \sum_{x \in X} w_2(x)$, even when $Z_q$ is singular. -/
theorem IsWeightingVector.sum_eq_sum {X : Type*} [PseudoMetricSpace X] [Fintype X] {q : ℝ}
    {w₁ w₂ : X → ℝ} (hw₁ : IsWeightingVector q w₁) (hw₂ : IsWeightingVector q w₂) :
    ∑ x : X, w₁ x = ∑ x : X, w₂ x :=
  sum_eq_sum_of_isMatrixWeighting_of_isMatrixCoweighting hw₁
    ((isMatrixCoweighting_iff_of_isSymm (isSymm_similarityMatrix X q) w₂).mpr hw₂)

/-- Every positive finite pseudo-metric space $X$ has invertible similarity matrix $Z_q$ for all
scales $q \in (0, 1)$. -/
theorem IsPositiveMetricSpace.isUnit_similarityMatrix {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] (hpos : IsPositiveMetricSpace X) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : IsUnit (similarityMatrix X q) :=
  (hpos q hq0 hq1).isUnit

/-- When $Z_q$ is invertible on a finite pseudo-metric space $X$, the vector $Z_q^{-1} \mathbf{1}$
is a weighting at scale $q$. -/
theorem isWeightingVector_inv_mulVec_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hu : IsUnit (similarityMatrix X q)) :
    IsWeightingVector q ((similarityMatrix X q)⁻¹.mulVec 1) :=
  isMatrixWeighting_inv_mulVec_one hu

/-- When $Z_q$ is invertible on a finite pseudo-metric space $X$, every weighting $w$ at scale $q$
equals $Z_q^{-1} \mathbf{1}$. -/
theorem IsWeightingVector.eq_inv_mulVec_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} {w : X → ℝ} (hw : IsWeightingVector q w)
    (hu : IsUnit (similarityMatrix X q)) :
    w = (similarityMatrix X q)⁻¹.mulVec 1 := by
  have hdet : IsUnit (similarityMatrix X q).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have h := congrArg (similarityMatrix X q)⁻¹.mulVec (isWeightingVector_iff.mp hw)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h

/-- When the similarity matrix $Z_q$ of a finite pseudo-metric space $X$ is invertible and $w$ is a
weighting at scale $q$, the magnitude $\mathrm{Mag}(X; q)$ equals $\sum_{x \in X} w(x)$. -/
theorem metricMagnitude_eq_sum_of_isWeightingVector {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hu : IsUnit (similarityMatrix X q)) {w : X → ℝ}
    (hw : IsWeightingVector q w) :
    metricMagnitude X q = ∑ x : X, w x := by
  rw [metricMagnitude_eq_matrixMagnitude_of_isUnit hu,
    matrixMagnitude_eq_sum_of_isSymm (isSymm_similarityMatrix X q) hw]

/-- On any nonempty finite pseudo-metric space $X$ whose similarity matrix $Z_q$ is positive
definite, `matrixMagnitude (similarityMatrix X q) ≥ 1`. -/
theorem one_le_matrixMagnitude_of_posDef {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] {q : ℝ} (hpd : (similarityMatrix X q).PosDef) :
    1 ≤ matrixMagnitude (similarityMatrix X q) := by
  classical
  let Z : Matrix X X ℝ := similarityMatrix X q
  let w : X → ℝ := Z⁻¹.mulVec 1
  have hw : IsMatrixWeighting Z w := isMatrixWeighting_inv_mulVec_one hpd.isUnit
  rw [matrixMagnitude_eq_sum_of_isSymm (isSymm_similarityMatrix X q) hw]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let δ : X → ℝ := Pi.single x₀ 1
  have hnonneg : 0 ≤ (w - δ) ⬝ᵥ (Z.mulVec (w - δ)) := by
    simpa only [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg (w - δ)
  have hZw : Z.mulVec w = 1 := (isMatrixWeighting_iff Z w).mp hw
  have hw1 : w ⬝ᵥ (1 : X → ℝ) = ∑ x : X, w x := by simp [dotProduct]
  have hδ1 : δ ⬝ᵥ (1 : X → ℝ) = 1 := by simp [δ]
  have hwZδ : w ⬝ᵥ (Z.mulVec δ) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_similarityMatrix, hZw]
    simp [δ]
  have hδZδ : δ ⬝ᵥ (Z.mulVec δ) = 1 := by simp [δ, Z]
  have hexpand : (w - δ) ⬝ᵥ (Z.mulVec (w - δ)) = (∑ x : X, w x) - 1 := by
    rw [Matrix.mulVec_sub, hZw, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hw1, hδ1, hwZδ, hδZδ]
    ring
  linarith

/-- On any nonempty finite pseudo-metric space $X$ whose similarity matrix $Z_q$ is positive
definite, the metric magnitude satisfies $\mathrm{Mag}(X; q) \ge 1$. -/
theorem one_le_metricMagnitude_of_posDef {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] {q : ℝ} (hpd : (similarityMatrix X q).PosDef) :
    1 ≤ metricMagnitude X q := by
  rw [metricMagnitude_eq_matrixMagnitude_of_isUnit hpd.isUnit]
  exact one_le_matrixMagnitude_of_posDef hpd

/-- Inclusion-monotonicity of `matrixMagnitude` on similarity matrices for positive definite
spaces: if `M` is positive definite at scale `t` and `F₁ ⊆ F₂`, then
`matrixMagnitude (similarityMatrix (↥F₁) (Real.exp (-t)))` is at most
`matrixMagnitude (similarityMatrix (↥F₂) (Real.exp (-t)))`. -/
theorem matrixMagnitude_mono_of_isPosDefAt {M : Type*} [PseudoMetricSpace M] {t : ℝ}
    (hM : IsPosDefAt M t) {F₁ F₂ : Finset M} (hsub : F₁ ⊆ F₂) :
    matrixMagnitude (similarityMatrix (↥F₁) (Real.exp (-t))) ≤
      matrixMagnitude (similarityMatrix (↥F₂) (Real.exp (-t))) := by
  classical
  let q : ℝ := Real.exp (-t)
  let Z₂ : Matrix (↥F₂) (↥F₂) ℝ := similarityMatrix (↥F₂) q
  have hZ₂ : Z₂.PosDef := hM F₂
  let w₂ : ↥F₂ → ℝ := Z₂⁻¹.mulVec 1
  have hw₂ : IsMatrixWeighting Z₂ w₂ := isMatrixWeighting_inv_mulVec_one hZ₂.isUnit
  have hZw₂ : Z₂.mulVec w₂ = 1 := (isMatrixWeighting_iff Z₂ w₂).mp hw₂
  have hmag₂ : matrixMagnitude Z₂ = ∑ x : ↥F₂, w₂ x :=
    matrixMagnitude_eq_sum_of_isSymm (isSymm_similarityMatrix _ _) hw₂
  have hw₂_quad : w₂ ⬝ᵥ (Z₂.mulVec w₂) = matrixMagnitude Z₂ := by
    rw [hZw₂, hmag₂]; simp [dotProduct]
  rcases F₁.eq_empty_or_nonempty with rfl | hF₁
  · have hmag₁ : matrixMagnitude (similarityMatrix (↥(∅ : Finset M)) q) = 0 :=
      matrixMagnitude_of_isEmpty _
    rw [hmag₁, ← hw₂_quad]
    simpa only [star_trivial] using hZ₂.posSemidef.dotProduct_mulVec_nonneg w₂
  · let Z₁ : Matrix (↥F₁) (↥F₁) ℝ := similarityMatrix (↥F₁) q
    have hZ₁ : Z₁.PosDef := hM F₁
    let w₁ : ↥F₁ → ℝ := Z₁⁻¹.mulVec 1
    have hw₁ : IsMatrixWeighting Z₁ w₁ := isMatrixWeighting_inv_mulVec_one hZ₁.isUnit
    have hZw₁ : Z₁.mulVec w₁ = 1 := (isMatrixWeighting_iff Z₁ w₁).mp hw₁
    have hmag₁ : matrixMagnitude Z₁ = ∑ x : ↥F₁, w₁ x :=
      matrixMagnitude_eq_sum_of_isSymm (isSymm_similarityMatrix _ _) hw₁
    let v : ↥F₂ → ℝ := fun x ↦ if hx : x.val ∈ F₁ then w₁ ⟨x.val, hx⟩ else 0
    have hsum_v : ∀ g : ↥F₂ → ℝ,
        (∑ x : ↥F₂, v x * g x) = ∑ x : ↥F₁, w₁ x * g ⟨x.val, hsub x.property⟩ := by
      intro g
      let emb : ↥F₁ ↪ ↥F₂ := ⟨fun x ↦ ⟨x.val, hsub x.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥F₂ ↦ z.val) h)⟩
      have hsub_map : Finset.map emb Finset.univ ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_map]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [v]
        split_ifs with hx
        · rfl
        · exact absurd x.property hx
      · intro x _ hx
        have hnot : x.val ∉ F₁ := fun hmem ↦
          hx (Finset.mem_map.mpr ⟨⟨x.val, hmem⟩, Finset.mem_univ _, rfl⟩)
        simp [v, hnot]
    have hv_w₂ : v ⬝ᵥ (Z₂.mulVec w₂) = matrixMagnitude Z₁ := by
      rw [hZw₂, hmag₁]
      change (∑ x : ↥F₂, v x * 1) = ∑ x : ↥F₁, w₁ x
      rw [hsum_v]; simp
    have hv_v : v ⬝ᵥ (Z₂.mulVec v) = matrixMagnitude Z₁ := by
      rw [hmag₁]
      change (∑ x : ↥F₂, v x * (Z₂.mulVec v x)) = ∑ x : ↥F₁, w₁ x
      rw [hsum_v]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hrow : Z₂.mulVec v ⟨x.val, hsub x.property⟩ = 1 := by
        change (∑ y : ↥F₂, Z₂ ⟨x.val, hsub x.property⟩ y * v y) = 1
        have hcomm : (∑ y : ↥F₂, Z₂ ⟨x.val, hsub x.property⟩ y * v y) =
            ∑ y : ↥F₂, v y * Z₂ ⟨x.val, hsub x.property⟩ y :=
          Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
        rw [hcomm, hsum_v]
        have hrow₁ : (∑ y : ↥F₁, w₁ y * Z₂ ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩) =
            ∑ y : ↥F₁, Z₁ x y * w₁ y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_comm]; rfl
        rw [hrow₁]
        exact congrFun hZw₁ x
      rw [hrow, mul_one]
    have hcs := hZ₂.star_dotProduct_mulVec_mul_le v w₂
    simp only [star_trivial, hv_w₂, hv_v, hw₂_quad] at hcs
    have h1 : 1 ≤ matrixMagnitude Z₁ :=
      have : Nonempty (↥F₁) := hF₁.coe_sort
      one_le_matrixMagnitude_of_posDef hZ₁
    exact le_of_mul_le_mul_left hcs (by linarith)

/-- Inclusion-monotonicity of metric magnitude for positive definite spaces: if $M$ is positive
definite at scale $t$ and $F_1 \subseteq F_2$ are finite subsets of $M$, then
$\mathrm{Mag}(F_1; \mathrm{e}^{-t}) \le \mathrm{Mag}(F_2; \mathrm{e}^{-t})$. -/
theorem metricMagnitude_mono_of_isPosDefAt {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {t : ℝ} (hM : IsPosDefAt M t) {F₁ F₂ : Finset M} (hsub : F₁ ⊆ F₂) :
    metricMagnitude (↥F₁) (Real.exp (-t)) ≤ metricMagnitude (↥F₂) (Real.exp (-t)) := by
  rw [metricMagnitude_eq_matrixMagnitude_of_isUnit (hM F₁).isUnit,
    metricMagnitude_eq_matrixMagnitude_of_isUnit (hM F₂).isUnit]
  exact matrixMagnitude_mono_of_isPosDefAt hM hsub

/-! ### Explicit two-point and four-point witnesses -/

/-- The two-point integer metric subspace $\{0, 1\} \subset \mathbb{Z}$ of unit diameter
$d(0, 1) = 1$. -/
abbrev TwoPointInt : Type := ↥(Finset.Icc (0 : ℤ) 1)

namespace TwoPointInt

/-- `TwoPointInt` has two distinct points $0$ and $1$. -/
instance instNontrivial : Nontrivial TwoPointInt :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

end TwoPointInt

private lemma twoPointInt_cases (x : TwoPointInt) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  rw [Finset.mem_Icc] at hn
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> simp

private lemma sum_twoPointInt (f : TwoPointInt → ℝ) :
    (∑ x : TwoPointInt, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset TwoPointInt) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma dist_twoPointInt_zero_one :
    dist (⟨0, by decide⟩ : TwoPointInt) ⟨1, by decide⟩ = 1 := by
  simp [Subtype.dist_eq]

/-- Non-vacuity witness: on `TwoPointInt`, the constant vector $(1 + q)^{-1}$ is a weighting at
every scale $q \neq -1$. -/
theorem isWeightingVector_twoPointInt {q : ℝ} (hq : q ≠ -1) :
    IsWeightingVector (X := TwoPointInt) q (fun _ ↦ (1 + q)⁻¹) := by
  rw [isWeightingVector_iff_sum]
  have h1q : 1 + q ≠ 0 := by intro h; exact hq (by linarith)
  intro x
  rw [sum_twoPointInt]
  rcases twoPointInt_cases x with rfl | rfl
  · rw [dist_self, Real.rpow_zero, dist_twoPointInt_zero_one, Real.rpow_one]
    field_simp [h1q]
  · rw [dist_comm, dist_twoPointInt_zero_one, Real.rpow_one, dist_self, Real.rpow_zero]
    field_simp [h1q]; ring

/-- Non-tautology witness: on any nonempty finite pseudo-metric space $X$, the zero vector is not a
weighting at any scale $q \in \mathbb{R}$. -/
theorem not_isWeightingVector_zero (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (q : ℝ) : ¬ IsWeightingVector (X := X) q 0 := by
  rw [isWeightingVector_iff, Matrix.mulVec_zero]
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := congrFun h x
  norm_num at hx

/-- Non-vacuity witness: the two-point unit-distance subspace `TwoPointInt` is a positive metric
space. -/
theorem isPositiveMetricSpace_twoPointInt : IsPositiveMetricSpace TwoPointInt := by
  intro q hq0 hq1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, dist_comm]
  · let p0 : TwoPointInt := ⟨0, by decide⟩
    let p1 : TwoPointInt := ⟨1, by decide⟩
    have hne : v p0 ≠ 0 ∨ v p1 ≠ 0 := by
      by_contra h
      refine hv (funext fun x ↦ ?_)
      rcases twoPointInt_cases x with rfl | rfl <;> tauto
    have hsq : 0 < v p0 ^ 2 + v p1 ^ 2 := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hquad : star v ⬝ᵥ (similarityMatrix TwoPointInt q).mulVec v =
        (1 - q) * (v p0 ^ 2 + v p1 ^ 2) + q * (v p0 + v p1) ^ 2 := by
      change ∑ a : TwoPointInt, v a * (∑ b : TwoPointInt, q ^ dist a b * v b) = _
      rw [sum_twoPointInt]
      simp only [sum_twoPointInt, p0, p1, dist_self, Real.rpow_zero, dist_comm p1 p0,
        dist_twoPointInt_zero_one, Real.rpow_one]
      ring
    rw [hquad]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hsq)
      (mul_nonneg hq0.le (sq_nonneg _))

/-- Explicit magnitude of the two-point unit-distance space `TwoPointInt`: for every
$q \in \mathbb{R} \setminus \{-1, 1\}$, $\mathrm{Mag}(\{0, 1\}; q) = \frac{2}{1 + q}$. -/
theorem metricMagnitude_twoPointInt {q : ℝ} (hqneg : q ≠ -1) (hq1 : q ≠ 1) :
    metricMagnitude TwoPointInt q = 2 / (1 + q) := by
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (by linarith : q ^ 2 = 1) with rfl | rfl <;> contradiction
  have hu : IsUnit (similarityMatrix TwoPointInt q) := by
    let B : Matrix TwoPointInt TwoPointInt ℝ :=
      Matrix.of fun x y ↦ if x = y then (1 - q ^ 2)⁻¹ else -q * (1 - q ^ 2)⁻¹
    have hmul : similarityMatrix TwoPointInt q * B = 1 := by
      ext x y
      rw [Matrix.mul_apply, sum_twoPointInt]
      rcases twoPointInt_cases x with rfl | rfl <;> rcases twoPointInt_cases y with rfl | rfl <;>
        · simp only [B, similarityMatrix_apply, Matrix.of_apply, Matrix.one_apply, dist_self,
            dist_comm (⟨1, by decide⟩ : TwoPointInt) ⟨0, by decide⟩,
            dist_twoPointInt_zero_one, Real.rpow_zero, Real.rpow_one, ↓reduceIte,
            Subtype.mk.injEq, zero_ne_one, one_ne_zero]
          field_simp [h1q2]
          ring
    exact ⟨⟨similarityMatrix TwoPointInt q, B, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩
  rw [metricMagnitude_eq_sum_of_isWeightingVector hu (isWeightingVector_twoPointInt hqneg),
    sum_twoPointInt]
  ring

/-- The four-point integer grid $\{0, 1\}^2$ equipped with the first-coordinate pseudo-metric
$d((a_1, b_1), (a_2, b_2)) = |a_1 - a_2|$, in which $(0, 0)$ and $(0, 1)$ have distance $0$. -/
@[ext]
structure FirstCoordIntPair where
  /-- First grid coordinate determining the pseudo-metric distance. -/
  fst : TwoPointInt
  /-- Second grid coordinate along zero-distance fibers. -/
  snd : TwoPointInt
  deriving Fintype

namespace FirstCoordIntPair

/-- Transparent decidable equality on `FirstCoordIntPair` so `decide` reduces across modules. -/
instance instDecidableEq : DecidableEq FirstCoordIntPair
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if h₁ : a₁ = a₂ then
      if h₂ : b₁ = b₂ then isTrue (by subst h₁; subst h₂; rfl)
      else isFalse fun h ↦ h₂ (by cases h; rfl)
    else isFalse fun h ↦ h₁ (by cases h; rfl)

end FirstCoordIntPair

private def firstCoordZeroZero : FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

private def firstCoordZeroOne : FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

private lemma firstCoordZeroZero_ne_zeroOne : firstCoordZeroZero ≠ firstCoordZeroOne := by decide

namespace FirstCoordIntPair

/-- `FirstCoordIntPair` is nontrivial since $(0, 0) \neq (0, 1)$. -/
instance instNontrivial : Nontrivial FirstCoordIntPair :=
  ⟨firstCoordZeroZero, firstCoordZeroOne, firstCoordZeroZero_ne_zeroOne⟩

/-- First-coordinate pullback pseudo-metric space structure on `FirstCoordIntPair`. -/
instance instPseudoMetricSpace : PseudoMetricSpace FirstCoordIntPair :=
  PseudoMetricSpace.induced FirstCoordIntPair.fst inferInstance

end FirstCoordIntPair

/-- Non-tautology witness: `FirstCoordIntPair` is not a positive pseudo-metric space because
distinct points at distance $0$ yield a nontrivial kernel vector of $Z_{1 / 2}$. -/
theorem not_isPositiveMetricSpace_firstCoordIntPair :
    ¬ IsPositiveMetricSpace FirstCoordIntPair := by
  intro hpos
  have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (hpos (1 / 2) (by norm_num) (by norm_num))).2
  let v : FirstCoordIntPair → ℝ := fun p ↦
    if p = firstCoordZeroZero then 1 else if p = firstCoordZeroOne then -1 else 0
  have hv : v ≠ 0 := fun h ↦ by have ha := congrFun h firstCoordZeroZero; simp [v] at ha
  have hlt := hpd hv
  have hmv : (similarityMatrix FirstCoordIntPair (1 / 2)).mulVec v = 0 := by
    ext p
    have hsum : ∀ r : FirstCoordIntPair,
        r ∉ ({firstCoordZeroZero, firstCoordZeroOne} : Finset FirstCoordIntPair) →
        similarityMatrix FirstCoordIntPair (1 / 2) p r * v r = 0 := by
      intro r hr
      have hra : r ≠ firstCoordZeroZero := fun h ↦ hr (by simp [h])
      have hrb : r ≠ firstCoordZeroOne := fun h ↦ hr (by simp [h])
      simp [v, hra, hrb]
    change ∑ r : FirstCoordIntPair, similarityMatrix FirstCoordIntPair (1 / 2) p r * v r = 0
    rw [← Finset.sum_subset (Finset.subset_univ {firstCoordZeroZero, firstCoordZeroOne})
        (fun r _ hr ↦ hsum r hr),
      Finset.sum_pair firstCoordZeroZero_ne_zeroOne]
    have hd : dist p firstCoordZeroZero = dist p firstCoordZeroOne := rfl
    simp [v, firstCoordZeroZero_ne_zeroOne.symm, hd]
  rw [hmv, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-! ### Strict diagonal dominance and Neumann-series invertibility -/

/-- Non-vacuity witness: $q = 1 / 2$ satisfies strict diagonal dominance on `TwoPointInt`. -/
theorem isStrictlyDiagDominantScale_twoPointInt :
    IsStrictlyDiagDominantScale TwoPointInt (1 / 2) := by
  rw [isStrictlyDiagDominantScale_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [sum_twoPointInt]
  rcases twoPointInt_cases x with rfl | rfl <;>
    · simp only [offDiagSimilarityMatrix_apply, Subtype.mk.injEq, Subtype.dist_eq, Int.dist_eq]
      norm_num

/-- Non-tautology witness: $q = 2$ fails `IsStrictlyDiagDominantScale` on every finite
pseudo-metric space. -/
theorem not_isStrictlyDiagDominantScale_two (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] : ¬ IsStrictlyDiagDominantScale X 2 := by
  rw [isStrictlyDiagDominantScale_iff]; norm_num

/-- Sharpness witness for metric separation: on the finite pseudo-metric space `FirstCoordIntPair`,
no real scale $q \in \mathbb{R}$ satisfies `IsStrictlyDiagDominantScale`. -/
theorem not_isStrictlyDiagDominantScale_firstCoordIntPair (q : ℝ) :
    ¬ IsStrictlyDiagDominantScale FirstCoordIntPair q := by
  intro hq
  rcases isStrictlyDiagDominantScale_iff.mp hq with ⟨hq0, _, hdom⟩
  have hle : offDiagSimilarityMatrix FirstCoordIntPair q firstCoordZeroZero firstCoordZeroOne ≤
      ∑ y : FirstCoordIntPair, offDiagSimilarityMatrix FirstCoordIntPair q firstCoordZeroZero y :=
    Finset.single_le_sum
      (fun y _ ↦ offDiagSimilarityMatrix_nonneg hq0.le firstCoordZeroZero y)
      (Finset.mem_univ firstCoordZeroOne)
  have hd : dist firstCoordZeroZero firstCoordZeroOne = 0 := dist_self firstCoordZeroZero.fst
  have hab_val :
      offDiagSimilarityMatrix FirstCoordIntPair q firstCoordZeroZero firstCoordZeroOne = 1 := by
    simp [firstCoordZeroZero_ne_zeroOne, hd]
  linarith [hdom firstCoordZeroZero]

/-- Every finite metric space $X$ admits a threshold $q_0 \in (0, 1]$ such that every scale
$q \in (0, q_0)$ satisfies `IsStrictlyDiagDominantScale X q`. -/
theorem exists_pos_isStrictlyDiagDominantScale (X : Type*) [MetricSpace X] [Fintype X]
    [DecidableEq X] :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ q : ℝ, 0 < q → q < q₀ → IsStrictlyDiagDominantScale X q := by
  by_cases hsub : Subsingleton X
  · refine ⟨1, zero_lt_one, le_rfl, fun q hq0 hq1 ↦ ⟨hq0, hq1, fun x ↦ ?_⟩⟩
    have hzero : ∑ y : X, offDiagSimilarityMatrix X q x y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp [hsub.elim x y]
    linarith
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
    have hS : S.Nonempty :=
      ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀⟩⟩
    let distPair : X × X → ℝ := fun p ↦ dist p.1 p.2
    let m : ℝ := S.inf' hS distPair
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hS).mpr fun p hp ↦ dist_pos.mpr (Finset.mem_filter.mp hp).2
    have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    let b : ℝ := (2 * (Fintype.card X : ℝ))⁻¹ ^ m⁻¹
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) _
    let q₀ : ℝ := min (1 / 2) b
    refine ⟨q₀, lt_min (by norm_num) hb_pos, (min_le_left _ _).trans (by norm_num),
      fun q hq0 hq_lt ↦ ⟨hq0, hq_lt.trans_le ((min_le_left _ _).trans (by norm_num)),
        fun x ↦ ?_⟩⟩
    have hq1 : q < 1 := hq_lt.trans_le ((min_le_left _ _).trans (by norm_num))
    have hqb : q < b := hq_lt.trans_le (min_le_right _ _)
    have hqm : q ^ m < (2 * (Fintype.card X : ℝ))⁻¹ := by
      calc
        q ^ m < b ^ m := Real.rpow_lt_rpow hq0.le hqb hm_pos
        _ = (2 * (Fintype.card X : ℝ))⁻¹ := by
          dsimp [b]
          rw [← Real.rpow_mul (inv_nonneg.mpr (by positivity)), inv_mul_cancel₀ hm_pos.ne',
            Real.rpow_one]
    calc
      ∑ y : X, offDiagSimilarityMatrix X q x y ≤
          ∑ _ : X, (2 * (Fintype.card X : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hxy : x = y
          · subst hxy; simp
          · simp only [offDiagSimilarityMatrix_apply, hxy, ↓reduceIte]
            have hmem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩
            exact (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
              (Finset.inf'_le distPair hmem)).trans hqm.le
      _ = 1 / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_pos.ne']
      _ < 1 := by norm_num

/-- For any finite pseudo-metric space $X$ and nonnegative scale $q \ge 0$, every entry of every
power $A_q^k$ ($k \in \mathbb{N}$) of the off-diagonal similarity matrix is nonnegative. -/
theorem offDiagSimilarityMatrix_pow_nonneg {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : 0 ≤ q) (k : ℕ) (x y : X) :
    0 ≤ (offDiagSimilarityMatrix X q ^ k) x y := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero]
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (offDiagSimilarityMatrix_nonneg hq x z) (ih z)

section NeumannSeries

open scoped Matrix.Norms.Operator

private lemma norm_offDiagSimilarityMatrix_lt_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) :
    ‖offDiagSimilarityMatrix X q‖ < 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
    Finset.sup_lt_iff zero_lt_one]
  intro x _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
  have hsum : ∑ y : X, (‖offDiagSimilarityMatrix X q x y‖₊ : ℝ) =
      ∑ y : X, offDiagSimilarityMatrix X q x y :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [coe_nnNorm, Real.norm_of_nonneg (offDiagSimilarityMatrix_nonneg hq.pos.le x y)]
  rw [hsum]
  exact hq.sum_offDiag_lt_one x

private def matrixEntryAddMonoidHom {X : Type*} (x y : X) : Matrix X X ℝ →+ ℝ where
  toFun M := M x y
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma continuous_matrixEntryAddMonoidHom {X : Type*} [Fintype X] (x y : X) :
    @Continuous (Matrix X X ℝ) ℝ (Matrix.linftyOpTopologicalSpace X X ℝ) _
      (matrixEntryAddMonoidHom x y) :=
  Matrix.linftyOpTopologicalSpace_eq X X ℝ ▸ (continuous_apply y).comp (continuous_apply x)

/-- Under strict diagonal dominance (`IsStrictlyDiagDominantScale X q`) on a finite pseudo-metric
space $X$, the matrix-power entries $k \mapsto (A_q^k)(x, y)$ form a summable series for every
$x, y \in X$. -/
theorem summable_offDiagSimilarityMatrix_pow {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    Summable fun k : ℕ ↦ (offDiagSimilarityMatrix X q ^ k) x y :=
  (summable_geometric_of_norm_lt_one (norm_offDiagSimilarityMatrix_lt_one hq)).map
    (matrixEntryAddMonoidHom x y) (continuous_matrixEntryAddMonoidHom x y)

private lemma hasSum_neg_one_pow_mul_offDiagSimilarityMatrix_pow {X : Type*}
    [PseudoMetricSpace X] [Fintype X] [DecidableEq X] {q : ℝ}
    (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (offDiagSimilarityMatrix X q ^ k) x y)
      ((similarityMatrix X q)⁻¹ x y) := by
  have hneg : ‖-offDiagSimilarityMatrix X q‖ < 1 := by
    simpa using norm_offDiagSimilarityMatrix_lt_one hq
  have hsum := (hasSum_geom_series_inverse (-offDiagSimilarityMatrix X q) hneg).map
    (matrixEntryAddMonoidHom x y) (continuous_matrixEntryAddMonoidHom x y)
  have hsub : 1 - (-offDiagSimilarityMatrix X q) = similarityMatrix X q := by
    rw [sub_neg_eq_add, similarityMatrix_eq_one_add_offDiag]
  rw [hsub, ← Matrix.nonsing_inv_eq_ringInverse] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  change _ = ((-offDiagSimilarityMatrix X q) ^ k) x y
  rw [← neg_one_smul ℝ (offDiagSimilarityMatrix X q), smul_pow, Matrix.smul_apply, smul_eq_mul]

/-- Under strict diagonal dominance (`IsStrictlyDiagDominantScale X q`) on a finite pseudo-metric
space $X$, the alternating Neumann series $k \mapsto (-1)^k (A_q^k)(x, y)$ is summable for all
$x, y \in X$. -/
theorem summable_neg_one_pow_mul_offDiagSimilarityMatrix_pow {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * (offDiagSimilarityMatrix X q ^ k) x y :=
  (hasSum_neg_one_pow_mul_offDiagSimilarityMatrix_pow hq x y).summable

/-- Under strict diagonal dominance (`IsStrictlyDiagDominantScale X q`) on a finite pseudo-metric
space $X$, Leinster's similarity matrix $Z_q$ is invertible. -/
theorem IsStrictlyDiagDominantScale.isUnit_similarityMatrix {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) :
    IsUnit (similarityMatrix X q) := by
  rw [similarityMatrix_eq_one_add_offDiag, ← sub_neg_eq_add]
  exact isUnit_one_sub_of_norm_lt_one (by simpa using norm_offDiagSimilarityMatrix_lt_one hq)

/-- Entrywise Neumann-series formula for $Z_q^{-1}$: under `IsStrictlyDiagDominantScale X q` on a
finite pseudo-metric space $X$,
$(Z_q^{-1})(x, y) = \sum'_{k \in \mathbb{N}} (-1)^k (A_q^k)(x, y)$. -/
theorem similarityMatrix_inv_apply_eq_tsum_pow {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    (similarityMatrix X q)⁻¹ x y =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (offDiagSimilarityMatrix X q ^ k) x y :=
  (hasSum_neg_one_pow_mul_offDiagSimilarityMatrix_pow hq x y).tsum_eq.symm

end NeumannSeries

end PaperLib.MagnitudeHomology
