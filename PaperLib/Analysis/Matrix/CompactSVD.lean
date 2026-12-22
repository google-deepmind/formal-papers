module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Compact, Thin, and Full Real Singular Value Decompositions

This module develops a unified real matrix API for compact, ordered thin, and full singular value
decompositions (`Matrix.CompactSVD` and `Matrix.FullSVD`) on top of `Mathlib`, `TauCeti`'s
operator singular value theory, and `Matrix.IsOrthonormalCols` from
`PaperLib.LinearAlgebra.TensorProduct.ModeProduct`.

## Main declarations

* `Matrix.CompactSVD`, `Matrix.CompactSVD.eval`, `Matrix.CompactSVD.transpose`,
  `Matrix.CompactSVD.castRank`, `Matrix.CompactSVD.eval_eq_sum_vecMulVec`,
  `Matrix.CompactSVD.IsCompactSVD`, `Matrix.CompactSVD.IsOrderedThinSVD`: compact and ordered thin
  real SVD representations, rank-one expansion, and transpose preservation.
* `Matrix.FullSVD`, `Matrix.FullSVD.sigmaMatrix`, `Matrix.FullSVD.eval`, `Matrix.FullSVD.toThin`,
  `Matrix.FullSVD.transpose`, `Matrix.FullSVD.IsFullSVD`, `Matrix.FullSVD.toThin_eval`,
  `Matrix.FullSVD.IsFullSVD.toOrderedThinSVD`: full orthogonal real SVD, rectangular singular
  diagonal matrix, and thin extraction.
* `Matrix.exists_fullSVD`, `Matrix.exists_orderedThinSVD`, `Matrix.canonicalFullSVD`,
  `Matrix.isFullSVD_canonicalFullSVD`, `Matrix.canonicalThinSVD`,
  `Matrix.isOrderedThinSVD_canonicalThinSVD`: unconditional existence and canonical constructors.
* `Matrix.CompactSVD.IsCompactSVD.mulVec_col_V`,
  `Matrix.CompactSVD.IsCompactSVD.transpose_mulVec_col_U`,
  `Matrix.CompactSVD.IsCompactSVD.transpose_mul_self_mulVec_col_V`,
  `Matrix.CompactSVD.IsCompactSVD.mul_transpose_mulVec_col_U`,
  `Matrix.CompactSVD.IsCompactSVD.sum_sq_eq_trace_transpose_mul_self`,
  `Matrix.CompactSVD.IsCompactSVD.sum_sq_eq_sum_sq_entries`,
  `Matrix.CompactSVD.IsOrderedThinSVD.singularValues_eq`,
  `Matrix.CompactSVD.IsOrderedThinSVD.singularValues_unique`,
  `Matrix.CompactSVD.IsOrderedThinSVD.singularValues_pos_iff_lt_rank`,
  `Matrix.CompactSVD.IsOrderedThinSVD.card_pos_eq_rank`,
  `Matrix.CompactSVD.IsOrderedThinSVD.singularValues_zero_eq_l2_opNorm`: singular-vector action,
  Parseval–Frobenius identities, and exact identification with `LinearMap.singularValues`,
  `Matrix.rank`, and the Euclidean operator norm.
* `Matrix.CompactSVD.IsCompactSVD.exists_sign_col_eq_of_simple_pos`,
  `Matrix.CompactSVD.IsCompactSVD.vecMulVec_col_eq_of_simple_pos`,
  `Matrix.CompactSVD.IsOrderedThinSVD.exists_sign_col_eq_of_strictAnti`,
  `Matrix.CompactSVD.IsOrderedThinSVD.vecMulVec_col_eq_of_strictAnti`: sign-ambiguity uniqueness
  and rank-one factor invariance for simple positive singular values.
* `Matrix.l2_opNorm_le_sqrt_sum_sq_entries`,
  `Matrix.CompactSVD.IsOrderedThinSVD.abs_sub_le_l2_opNorm`,
  `Matrix.CompactSVD.IsOrderedThinSVD.abs_sub_le_frobenius`,
  `Matrix.CompactSVD.IsOrderedThinSVD.sum_sq_sub_le_sum_sq_entries`: Weyl operator-norm and
  Mirsky–Hoffman–Wielandt Frobenius singular-value perturbation bounds.
* `Matrix.exists_isFullSVD_one_fin_two`, `Matrix.exists_not_isFullSVD_zero_fin_two`,
  `Matrix.exists_isCompactSVD_one_fin_two`, `Matrix.exists_not_isCompactSVD_zero_fin_two`,
  `Matrix.exists_not_isOrderedThinSVD_zero_fin_two`,
  `Matrix.exists_distinct_isOrderedThinSVD_one_fin_two`: explicit `Fin 2` non-vacuity,
  non-tautology, and repeated-spectrum non-uniqueness witnesses.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Compact, Ordered Thin, and Full Real SVD Structures and Predicates -/

section Structures

/-- A compact real singular value factorization of an `m × n` matrix of inner rank `r`,
storing left singular vectors `U`, singular values `s`, and right singular vectors `V`. -/
@[ext]
structure CompactSVD (m n r : ℕ) where
  /-- Matrix of left singular vectors, of size `m × r`. -/
  U : Matrix (Fin m) (Fin r) ℝ
  /-- Vector of `r` singular values. -/
  s : Fin r → ℝ
  /-- Matrix of right singular vectors, of size `n × r`. -/
  V : Matrix (Fin n) (Fin r) ℝ

/-- Reconstructed `m × n` matrix `D.U * diagonal D.s * D.Vᵀ` of a compact SVD. -/
def CompactSVD.eval {m n r : ℕ} (D : CompactSVD m n r) : Matrix (Fin m) (Fin n) ℝ :=
  D.U * Matrix.diagonal D.s * D.Vᵀ

/-- Definitional expansion of `CompactSVD.eval`. -/
theorem CompactSVD.eval_def {m n r : ℕ} (D : CompactSVD m n r) :
    D.eval = D.U * Matrix.diagonal D.s * D.Vᵀ := rfl

@[simp, grind =]
theorem CompactSVD.eval_apply {m n r : ℕ} (D : CompactSVD m n r) (i : Fin m) (j : Fin n) :
    D.eval i j = ∑ k : Fin r, D.U i k * D.s k * D.V j k := by
  rw [CompactSVD.eval, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Transpose of a compact SVD, exchanging the left and right singular-vector matrices. -/
def CompactSVD.transpose {m n r : ℕ} (D : CompactSVD m n r) : CompactSVD n m r :=
  ⟨D.V, D.s, D.U⟩

/-- Definitional expansion of `CompactSVD.transpose`. -/
theorem CompactSVD.transpose_def {m n r : ℕ} (D : CompactSVD m n r) :
    D.transpose = ⟨D.V, D.s, D.U⟩ := rfl

@[simp, grind =]
theorem CompactSVD.transpose_U {m n r : ℕ} (D : CompactSVD m n r) : D.transpose.U = D.V := rfl

@[simp, grind =]
theorem CompactSVD.transpose_s {m n r : ℕ} (D : CompactSVD m n r) : D.transpose.s = D.s := rfl

@[simp, grind =]
theorem CompactSVD.transpose_V {m n r : ℕ} (D : CompactSVD m n r) : D.transpose.V = D.U := rfl

@[simp, grind =]
theorem CompactSVD.transpose_transpose {m n r : ℕ} (D : CompactSVD m n r) :
    D.transpose.transpose = D := rfl

@[simp, grind =]
theorem CompactSVD.transpose_eval {m n r : ℕ} (D : CompactSVD m n r) :
    D.transpose.eval = D.evalᵀ := by
  ext j i
  simp only [CompactSVD.eval_apply, transpose_U, transpose_s, transpose_V, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Reindex the inner rank `r` of a compact SVD along an equality `h : r = r'`. -/
def CompactSVD.castRank {m n r r' : ℕ} (h : r = r') (D : CompactSVD m n r) :
    CompactSVD m n r' :=
  ⟨D.U.submatrix id (Fin.cast h.symm), D.s ∘ Fin.cast h.symm, D.V.submatrix id (Fin.cast h.symm)⟩

/-- Definitional expansion of `CompactSVD.castRank`. -/
theorem CompactSVD.castRank_def {m n r r' : ℕ} (h : r = r') (D : CompactSVD m n r) :
    D.castRank h =
      ⟨D.U.submatrix id (Fin.cast h.symm), D.s ∘ Fin.cast h.symm,
        D.V.submatrix id (Fin.cast h.symm)⟩ := rfl

@[simp, grind =]
theorem CompactSVD.castRank_U {m n r r' : ℕ} (h : r = r') (D : CompactSVD m n r) :
    (D.castRank h).U = D.U.submatrix id (Fin.cast h.symm) := rfl

@[simp, grind =]
theorem CompactSVD.castRank_s {m n r r' : ℕ} (h : r = r') (D : CompactSVD m n r) :
    (D.castRank h).s = D.s ∘ Fin.cast h.symm := rfl

@[simp, grind =]
theorem CompactSVD.castRank_V {m n r r' : ℕ} (h : r = r') (D : CompactSVD m n r) :
    (D.castRank h).V = D.V.submatrix id (Fin.cast h.symm) := rfl

@[simp, grind =]
theorem CompactSVD.castRank_eval {m n r r' : ℕ} (h : r = r') (D : CompactSVD m n r) :
    (D.castRank h).eval = D.eval := by
  subst h
  ext i j
  simp

/-- Rank-one outer-product expansion of `CompactSVD.eval`. -/
theorem CompactSVD.eval_eq_sum_vecMulVec {m n r : ℕ} (D : CompactSVD m n r) :
    D.eval = ∑ k : Fin r, D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) := by
  ext i j
  simp only [CompactSVD.eval_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Predicate asserting that `D : CompactSVD m n r` is a compact real singular value
decomposition of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def CompactSVD.IsCompactSVD {m n r : ℕ} (D : CompactSVD m n r)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  D.U.IsOrthonormalCols ∧ D.V.IsOrthonormalCols ∧ (∀ i, 0 ≤ D.s i) ∧ A = D.eval

/-- Definitional expansion of `CompactSVD.IsCompactSVD`. -/
theorem CompactSVD.isCompactSVD_def {m n r : ℕ} (D : CompactSVD m n r)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsCompactSVD A ↔
      D.U.IsOrthonormalCols ∧ D.V.IsOrthonormalCols ∧ (∀ i, 0 ≤ D.s i) ∧ A = D.eval :=
  Iff.rfl

/-- Characterization of `CompactSVD.IsCompactSVD` via orthonormal-column Gram equations. -/
theorem CompactSVD.isCompactSVD_iff {m n r : ℕ} (D : CompactSVD m n r)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsCompactSVD A ↔
      D.Uᵀ * D.U = 1 ∧ D.Vᵀ * D.V = 1 ∧ (∀ i, 0 ≤ D.s i) ∧ A = D.eval := by
  simp only [CompactSVD.isCompactSVD_def, Matrix.isOrthonormalCols_iff]

/-- Predicate asserting that `D : CompactSVD m n (min m n)` is an ordered thin real singular value
decomposition of `A : Matrix (Fin m) (Fin n) ℝ` with nonincreasing singular values. -/
def CompactSVD.IsOrderedThinSVD {m n : ℕ} (D : CompactSVD m n (min m n))
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  D.IsCompactSVD A ∧ Antitone D.s

/-- Definitional expansion of `CompactSVD.IsOrderedThinSVD`. -/
theorem CompactSVD.isOrderedThinSVD_def {m n : ℕ} (D : CompactSVD m n (min m n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsOrderedThinSVD A ↔ D.IsCompactSVD A ∧ Antitone D.s :=
  Iff.rfl

/-- Equivalence expanding `CompactSVD.IsOrderedThinSVD` into its compact-SVD and ordering
clauses. -/
theorem CompactSVD.isOrderedThinSVD_iff {m n : ℕ} (D : CompactSVD m n (min m n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsOrderedThinSVD A ↔ D.IsCompactSVD A ∧ Antitone D.s :=
  Iff.rfl

/-- Transposing a compact SVD of `A` yields a compact SVD of `Aᵀ`. -/
theorem CompactSVD.IsCompactSVD.transpose {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    D.transpose.IsCompactSVD Aᵀ := by
  rcases h with ⟨hU, hV, hs, hA⟩
  refine ⟨hV, hU, hs, ?_⟩
  rw [CompactSVD.transpose_eval, hA]

/-- Reindexing the inner rank of a compact SVD along `r = r'` preserves `IsCompactSVD`. -/
theorem CompactSVD.IsCompactSVD.castRank {m n r r' : ℕ} (hr : r = r') {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    (D.castRank hr).IsCompactSVD A := by
  subst hr
  rcases h with ⟨hU, hV, hs, hA⟩
  have hcast : Fin.cast (Eq.refl r) = id := funext fun _ ↦ rfl
  refine ⟨?_, ?_, fun i ↦ hs i, by simpa only [CompactSVD.castRank_eval] using hA⟩
  · rwa [CompactSVD.castRank_U, hcast, Matrix.submatrix_id_id]
  · rwa [CompactSVD.castRank_V, hcast, Matrix.submatrix_id_id]

/-- Transposing an ordered thin SVD of `A` (with inner rank cast along `min_comm m n`) yields an
ordered thin SVD of `Aᵀ`. -/
theorem CompactSVD.IsOrderedThinSVD.transpose {m n : ℕ} {D : CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsOrderedThinSVD A) :
    (D.transpose.castRank (min_comm m n)).IsOrderedThinSVD Aᵀ := by
  refine ⟨h.1.transpose.castRank (min_comm m n), fun i j hij ↦ ?_⟩
  exact h.2 (show (Fin.cast (min_comm m n).symm i : Fin (min m n)) ≤
    Fin.cast (min_comm m n).symm j from hij)

/-- A full real singular value factorization of an `m × n` matrix, storing square orthogonal
candidates `U` and `V` together with the `min m n` singular values `s`. -/
@[ext]
structure FullSVD (m n : ℕ) where
  /-- Left orthogonal matrix candidate, of size `m × m`. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- Vector of `min m n` singular values. -/
  s : Fin (min m n) → ℝ
  /-- Right orthogonal matrix candidate, of size `n × n`. -/
  V : Matrix (Fin n) (Fin n) ℝ

/-- The `m × n` rectangular diagonal matrix carrying the singular values `D.s` on the main
diagonal and zeros off the diagonal. -/
def FullSVD.sigmaMatrix {m n : ℕ} (D : FullSVD m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.val =
      j.val then D.s ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0

/-- Definitional expansion of `FullSVD.sigmaMatrix`. -/
theorem FullSVD.sigmaMatrix_def {m n : ℕ} (D : FullSVD m n) :
    D.sigmaMatrix =
      Matrix.of fun i j ↦
        if h : i.val = j.val then D.s ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := rfl

@[simp, grind =]
theorem FullSVD.sigmaMatrix_apply {m n : ℕ} (D : FullSVD m n) (i : Fin m) (j : Fin n) :
    D.sigmaMatrix i j =
      if h : i.val = j.val then D.s ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := rfl

/-- Reconstructed `m × n` matrix `D.U * D.sigmaMatrix * D.Vᵀ` of a full SVD. -/
def FullSVD.eval {m n : ℕ} (D : FullSVD m n) : Matrix (Fin m) (Fin n) ℝ :=
  D.U * D.sigmaMatrix * D.Vᵀ

/-- Definitional expansion of `FullSVD.eval`. -/
theorem FullSVD.eval_def {m n : ℕ} (D : FullSVD m n) :
    D.eval = D.U * D.sigmaMatrix * D.Vᵀ := rfl

/-- Extract the leading `min m n` columns of `U` and `V` to form the corresponding thin
`CompactSVD m n (min m n)`. -/
def FullSVD.toThin {m n : ℕ} (D : FullSVD m n) : CompactSVD m n (min m n) :=
  ⟨D.U.submatrix id (Fin.castLE (min_le_left m n)), D.s,
    D.V.submatrix id (Fin.castLE (min_le_right m n))⟩

/-- Definitional expansion of `FullSVD.toThin`. -/
theorem FullSVD.toThin_def {m n : ℕ} (D : FullSVD m n) :
    D.toThin =
      ⟨D.U.submatrix id (Fin.castLE (min_le_left m n)), D.s,
        D.V.submatrix id (Fin.castLE (min_le_right m n))⟩ := rfl

@[simp, grind =]
theorem FullSVD.toThin_U {m n : ℕ} (D : FullSVD m n) :
    D.toThin.U = D.U.submatrix id (Fin.castLE (min_le_left m n)) := rfl

@[simp, grind =]
theorem FullSVD.toThin_s {m n : ℕ} (D : FullSVD m n) : D.toThin.s = D.s := rfl

@[simp, grind =]
theorem FullSVD.toThin_V {m n : ℕ} (D : FullSVD m n) :
    D.toThin.V = D.V.submatrix id (Fin.castLE (min_le_right m n)) := rfl

/-- Transpose of a full SVD, exchanging `U` and `V` and reindexing `s` via `min_comm n m`. -/
def FullSVD.transpose {m n : ℕ} (D : FullSVD m n) : FullSVD n m :=
  ⟨D.V, D.s ∘ Fin.cast (min_comm n m), D.U⟩

/-- Definitional expansion of `FullSVD.transpose`. -/
theorem FullSVD.transpose_def {m n : ℕ} (D : FullSVD m n) :
    D.transpose = ⟨D.V, D.s ∘ Fin.cast (min_comm n m), D.U⟩ := rfl

@[simp, grind =]
theorem FullSVD.transpose_U {m n : ℕ} (D : FullSVD m n) : D.transpose.U = D.V := rfl

@[simp, grind =]
theorem FullSVD.transpose_s {m n : ℕ} (D : FullSVD m n) :
    D.transpose.s = D.s ∘ Fin.cast (min_comm n m) := rfl

@[simp, grind =]
theorem FullSVD.transpose_V {m n : ℕ} (D : FullSVD m n) : D.transpose.V = D.U := rfl

@[simp, grind =]
theorem FullSVD.transpose_sigmaMatrix {m n : ℕ} (D : FullSVD m n) :
    D.transpose.sigmaMatrix = D.sigmaMatrixᵀ := by
  ext j i
  simp only [FullSVD.sigmaMatrix_apply, FullSVD.transpose_s, Matrix.transpose_apply,
    Function.comp_apply]
  by_cases h : j.val = i.val
  · rw [dite_eq_left h, dite_eq_left h.symm]
    congr 1
    exact Fin.ext h
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h)]

@[simp, grind =]
theorem FullSVD.transpose_eval {m n : ℕ} (D : FullSVD m n) : D.transpose.eval = D.evalᵀ := by
  simp only [FullSVD.eval_def, FullSVD.transpose_U, FullSVD.transpose_V,
    FullSVD.transpose_sigmaMatrix, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

@[simp, grind =]
theorem FullSVD.transpose_transpose {m n : ℕ} (D : FullSVD m n) : D.transpose.transpose = D := by
  ext i j <;> simp

/-- Predicate asserting that `D : FullSVD m n` is a full ordered orthogonal singular value
decomposition of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def FullSVD.IsFullSVD {m n : ℕ} (D : FullSVD m n) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    (∀ i, 0 ≤ D.s i) ∧ Antitone D.s ∧ A = D.eval

/-- Definitional expansion of `FullSVD.IsFullSVD`. -/
theorem FullSVD.isFullSVD_def {m n : ℕ} (D : FullSVD m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsFullSVD A ↔
      D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i, 0 ≤ D.s i) ∧ Antitone D.s ∧ A = D.eval :=
  Iff.rfl

/-- Characterization of `FullSVD.IsFullSVD` matching its defining clauses. -/
theorem FullSVD.isFullSVD_iff {m n : ℕ} (D : FullSVD m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsFullSVD A ↔
      D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i, 0 ≤ D.s i) ∧ Antitone D.s ∧ A = D.eval :=
  Iff.rfl

/-- Extracting the thin SVD from a full SVD preserves the reconstructed matrix. -/
@[simp, grind =]
theorem FullSVD.toThin_eval {m n : ℕ} (D : FullSVD m n) : D.toThin.eval = D.eval := by
  ext i j
  rw [CompactSVD.eval_apply, FullSVD.eval_def, Matrix.mul_apply]
  have hinner : ∀ b : Fin n,
      (D.U * D.sigmaMatrix) i b =
        if hb : b.val < m then
          D.U i ⟨b.val, hb⟩ * D.s ⟨b.val, Nat.lt_min.2 ⟨hb, b.isLt⟩⟩
        else 0 := by
    intro b
    rw [Matrix.mul_apply]
    split_ifs with hb
    · rw [Finset.sum_eq_single ⟨b.val, hb⟩]
      · simp [FullSVD.sigmaMatrix_apply]
      · intro a _ ha
        have hne : a.val ≠ b.val := fun h ↦ ha (Fin.ext h)
        simp [FullSVD.sigmaMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : a.val ≠ b.val := fun h ↦ hb (h ▸ a.isLt)
      simp [FullSVD.sigmaMatrix_apply, hne]
  have hterm :
      ∑ b : Fin n, (D.U * D.sigmaMatrix) i b * D.Vᵀ b j =
        ∑ b : Fin n,
          if hb : b.val < m then
            D.U i ⟨b.val, hb⟩ * D.s ⟨b.val, Nat.lt_min.2 ⟨hb, b.isLt⟩⟩ * D.V j b
          else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hinner b, Matrix.transpose_apply]
    split_ifs <;> simp
  rw [hterm]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun b : Fin n ↦ b.val < m)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun b hb ↦ ⟨b.val, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
      (fun k _ ↦ ⟨Fin.castLE (min_le_right m n) k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.isLt (min_le_left m n)⟩,
        Fin.ext rfl⟩)
      (fun b hb ↦ ?_)
    have hbm : b.val < m := (Finset.mem_filter.mp hb).2
    simp [hbm, FullSVD.toThin_U, FullSVD.toThin_s, FullSVD.toThin_V]
  · intro b _ hb
    have hbm : ¬ b.val < m := by simpa using hb
    simp [hbm]

/-- Every full SVD induces an ordered thin SVD by keeping the leading `min m n` singular vectors. -/
theorem FullSVD.IsFullSVD.toOrderedThinSVD {m n : ℕ} {D : FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsFullSVD A) :
    D.toThin.IsOrderedThinSVD A := by
  rcases h with ⟨hU, hV, hs, hanti, hA⟩
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hsub : ∀ {p q : ℕ} (hpq : q ≤ p) {Q : Matrix (Fin p) (Fin p) ℝ},
      Qᵀ * Q = 1 → (Q.submatrix id (Fin.castLE hpq)).IsOrthonormalCols := by
    intro p q hpq Q hQ
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab : (Qᵀ * Q) (Fin.castLE hpq a) (Fin.castLE hpq b) =
        (1 : Matrix (Fin p) (Fin p) ℝ) (Fin.castLE hpq a) (Fin.castLE hpq b) :=
      congrFun (congrFun hQ _) _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hpq).eq_iff] using hab
  refine ⟨⟨hsub (min_le_left m n) hUgram, hsub (min_le_right m n) hVgram, hs, ?_⟩, hanti⟩
  rwa [FullSVD.toThin_eval]

/-- Transposing a full SVD of `A` yields a full SVD of `Aᵀ`. -/
theorem FullSVD.IsFullSVD.transpose {m n : ℕ} {D : FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsFullSVD A) :
    D.transpose.IsFullSVD Aᵀ := by
  rcases h with ⟨hU, hV, hs, hanti, hA⟩
  refine ⟨hV, hU, fun i ↦ hs _, fun i j hij ↦ hanti (show Fin.cast (min_comm n m) i ≤
    Fin.cast (min_comm n m) j from hij), ?_⟩
  rw [FullSVD.transpose_eval, hA]

end Structures

/-! ### 2. Existence, Canonical Constructors, and Algebraic / Spectral Identities -/

section ExistenceAndSpectral

private lemma mem_orthogonalGroup_of_mem_unitaryGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)

/-- Every real `m × n` matrix admits a full ordered orthogonal singular value decomposition. -/
theorem exists_fullSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : FullSVD m n, D.IsFullSVD A := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f := EuclideanSpace.basisFun (Fin m) ℝ
  obtain ⟨U, V₀, hA⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let s : Fin (min m n) → ℝ := fun k ↦ (toEuclideanLin A).singularValues k
  let Umat : Matrix (Fin m) (Fin m) ℝ := U.toMatrix f.toBasis f.toBasis
  let V₁ : Matrix (Fin n) (Fin n) ℝ := V₀.toMatrix e.toBasis e.toBasis
  let D : FullSVD m n := ⟨Umat, s, V₁ᵀ⟩
  have hUmem : Umat ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    mem_orthogonalGroup_of_mem_unitaryGroup (U.toMatrix_mem_unitaryGroup f f)
  have hV₁mem : V₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_of_mem_unitaryGroup (V₀.toMatrix_mem_unitaryGroup e e)
  have hVmem : V₁ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV₁mem
  have hsigma :
      Matrix.of (fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = j then (toEuclideanLin A).singularValues j else 0) = D.sigmaMatrix := by
    ext i j
    simp only [Matrix.of_apply, FullSVD.sigmaMatrix_apply, D, s]
    split_ifs with h
    · exact congrArg (toEuclideanLin A).singularValues h.symm
    · rfl
  have hcU : (U : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      U.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hA
  rw [hsigma, hcU, hcV] at hA
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  have hAe : A = D.eval := by
    have hVtt : D.Vᵀ = V₁ := Matrix.transpose_transpose V₁
    rw [FullSVD.eval_def, hVtt]
    simpa only [e, f, D, Umat, V₁, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat
  refine ⟨D, hUmem, hVmem, fun k ↦ (toEuclideanLin A).singularValues_nonneg k,
    fun i j hij ↦ (toEuclideanLin A).singularValues_antitone hij, hAe⟩

/-- Every real `m × n` matrix admits an ordered thin singular value decomposition. -/
theorem exists_orderedThinSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : CompactSVD m n (min m n), D.IsOrderedThinSVD A := by
  obtain ⟨D, hD⟩ := exists_fullSVD A
  exact ⟨D.toThin, hD.toOrderedThinSVD⟩

/-- Canonical choice of full ordered orthogonal singular value decomposition for `A`. -/
noncomputable def canonicalFullSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : FullSVD m n :=
  (exists_fullSVD A).choose

/-- `canonicalFullSVD A` is a full ordered orthogonal singular value decomposition of `A`. -/
theorem isFullSVD_canonicalFullSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (canonicalFullSVD A).IsFullSVD A :=
  (exists_fullSVD A).choose_spec

/-- Canonical choice of ordered thin singular value decomposition for `A`, extracted from
`canonicalFullSVD A`. -/
noncomputable def canonicalThinSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    CompactSVD m n (min m n) :=
  (canonicalFullSVD A).toThin

/-- Definitional expansion of `Matrix.canonicalThinSVD`. -/
theorem canonicalThinSVD_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    canonicalThinSVD A = (canonicalFullSVD A).toThin := rfl

/-- `canonicalThinSVD A` is an ordered thin singular value decomposition of `A`. -/
theorem isOrderedThinSVD_canonicalThinSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (canonicalThinSVD A).IsOrderedThinSVD A :=
  (isFullSVD_canonicalFullSVD A).toOrderedThinSVD

/-- Orthonormality of the left singular vectors (columns of `D.U`). -/
theorem CompactSVD.IsCompactSVD.dotProduct_col_U {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (k₁ k₂ : Fin r) :
    dotProduct (fun i ↦ D.U i k₁) (fun i ↦ D.U i k₂) = if k₁ = k₂ then 1 else 0 := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp h.1
  have hentry := congrFun (congrFun hU k₁) k₂
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using hentry

/-- Orthonormality of the right singular vectors (columns of `D.V`). -/
theorem CompactSVD.IsCompactSVD.dotProduct_col_V {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (k₁ k₂ : Fin r) :
    dotProduct (fun j ↦ D.V j k₁) (fun j ↦ D.V j k₂) = if k₁ = k₂ then 1 else 0 :=
  h.transpose.dotProduct_col_U k₁ k₂

/-- Right singular vector action: `A *ᵥ vₖ = sₖ • uₖ`. -/
theorem CompactSVD.IsCompactSVD.mulVec_col_V {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (k : Fin r) :
    A *ᵥ (fun j ↦ D.V j k) = D.s k • (fun i ↦ D.U i k) := by
  have hV : D.Vᵀ *ᵥ (fun j ↦ D.V j k) = Pi.single k 1 := by
    ext l
    have hdot := h.dotProduct_col_V l k
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, eq_comm]
      using hdot
  have hdiag : Matrix.diagonal D.s *ᵥ Pi.single k (1 : ℝ) = D.s k • Pi.single k 1 := by
    ext l
    rw [Matrix.mulVec_diagonal]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Pi.single_eq_of_ne hlk]
  rw [h.2.2.2, CompactSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV,
    hdiag, Matrix.mulVec_smul, Matrix.mulVec_single]
  ext i
  simp

/-- Left singular vector transpose action: `Aᵀ *ᵥ uₖ = sₖ • vₖ`. -/
theorem CompactSVD.IsCompactSVD.transpose_mulVec_col_U {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (k : Fin r) :
    Aᵀ *ᵥ (fun i ↦ D.U i k) = D.s k • (fun j ↦ D.V j k) :=
  h.transpose.mulVec_col_V k

/-- Right Gram eigenvector relation: `(Aᵀ * A) *ᵥ vₖ = sₖ² • vₖ`. -/
theorem CompactSVD.IsCompactSVD.transpose_mul_self_mulVec_col_V {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (k : Fin r) :
    (Aᵀ * A) *ᵥ (fun j ↦ D.V j k) = (D.s k ^ 2) • (fun j ↦ D.V j k) := by
  rw [← Matrix.mulVec_mulVec, h.mulVec_col_V, Matrix.mulVec_smul, h.transpose_mulVec_col_U,
    smul_smul, sq]

/-- Left Gram eigenvector relation: `(A * Aᵀ) *ᵥ uₖ = sₖ² • uₖ`. -/
theorem CompactSVD.IsCompactSVD.mul_transpose_mulVec_col_U {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (k : Fin r) :
    (A * Aᵀ) *ᵥ (fun i ↦ D.U i k) = (D.s k ^ 2) • (fun i ↦ D.U i k) := by
  simpa only [Matrix.transpose_transpose, CompactSVD.transpose_V, CompactSVD.transpose_s] using
    h.transpose.transpose_mul_self_mulVec_col_V k

/-- Rank-one decomposition `A = ∑ k, sₖ • (uₖ ⊗ vₖ)` of a matrix from its compact SVD. -/
theorem CompactSVD.IsCompactSVD.eq_sum_smul_vecMulVec {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    A = ∑ k : Fin r, D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) :=
  h.2.2.2.trans D.eval_eq_sum_vecMulVec

/-- Right Gram matrix factorization `Aᵀ * A = D.V * diagonal (D.s ^ 2) * D.Vᵀ`. -/
private lemma CompactSVD.IsCompactSVD.transpose_mul_self_eq {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    Aᵀ * A = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp h.1
  rw [h.2.2.2, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext k
          exact (sq (D.s k)).symm

/-- Parseval trace identity: the sum of squared singular values equals `(Aᵀ * A).trace`. -/
theorem CompactSVD.IsCompactSVD.sum_sq_eq_trace_transpose_mul_self {m n r : ℕ}
    {D : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    ∑ k : Fin r, D.s k ^ 2 = (Aᵀ * A).trace := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp h.2.1
  rw [h.transpose_mul_self_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- Parseval Frobenius identity: the sum of squared singular values equals the sum of squared
entries of `A`. -/
theorem CompactSVD.IsCompactSVD.sum_sq_eq_sum_sq_entries {m n r : ℕ}
    {D : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    ∑ k : Fin r, D.s k ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [h.sum_sq_eq_trace_transpose_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Helper identifying the singular values of an ordered thin SVD when `n ≤ m`. -/
private lemma CompactSVD.IsOrderedThinSVD.singularValues_eq_of_le {m n : ℕ} (hnm : n ≤ m)
    {D : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsOrderedThinSVD A)
    (i : Fin (min m n)) :
    D.s i = (toEuclideanLin A).singularValues i := by
  let _ : Nonempty (Fin (min m n)) := ⟨i⟩
  let v : Fin (min m n) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 (fun j ↦ D.V j k)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    have hdot := h.1.dotProduct_col_V k₁ k₂
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
      using hdot
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin (min m n)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin, min_eq_right hnm]
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard.symm
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b : OrthonormalBasis (Fin (min m n)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  have hb_apply : ∀ k, b k = v k := fun k ↦ by simp [b, hb0]
  have heig : ∀ k : Fin (min m n),
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (b k) =
        ((D.s k ^ 2 : ℝ) : ℝ) • b k := by
    intro k
    rw [hb_apply, LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j
    have hgram := congrFun (h.1.transpose_mul_self_mulVec_col_V k) j
    simpa only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, WithLp.ofLp_toLp] using hgram
  have hanti_sq : Antitone (fun k : Fin (min m n) ↦ D.s k ^ 2) :=
    fun a b hab ↦ pow_le_pow_left₀ (h.1.2.2.1 b) (h.2 hab) 2
  have hsq : (toEuclideanLin A).singularValues i ^ 2 = D.s i ^ 2 :=
    (toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti_sq heig i
  exact ((sq_eq_sq₀ (h.1.2.2.1 i) ((toEuclideanLin A).singularValues_nonneg i)).mp hsq.symm)

/-- The singular values of any ordered thin SVD of `A` coincide with `TauCeti`'s operator singular
values `(toEuclideanLin A).singularValues`. -/
theorem CompactSVD.IsOrderedThinSVD.singularValues_eq {m n : ℕ} {D : CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsOrderedThinSVD A) (i : Fin (min m n)) :
    D.s i = (toEuclideanLin A).singularValues i := by
  rcases le_total n m with hnm | hmn
  · exact h.singularValues_eq_of_le hnm i
  · have ht := h.transpose.singularValues_eq_of_le hmn (Fin.cast (min_comm m n) i)
    have hadj : (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.singularValues_adjoint]
    have hcast : Fin.cast (min_comm m n).symm (Fin.cast (min_comm m n) i) = i := Fin.ext rfl
    simpa only [CompactSVD.castRank_s, CompactSVD.transpose_s, Function.comp_apply, hcast,
      Fin.val_cast, hadj] using ht

/-- The singular values of any full SVD of `A` coincide with `(toEuclideanLin A).singularValues`. -/
theorem FullSVD.IsFullSVD.singularValues_eq {m n : ℕ} {D : FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsFullSVD A) (i : Fin (min m n)) :
    D.s i = (toEuclideanLin A).singularValues i :=
  h.toOrderedThinSVD.singularValues_eq i

/-- Uniqueness of the ordered singular-value vector across all ordered thin SVDs of `A`. -/
theorem CompactSVD.IsOrderedThinSVD.singularValues_unique {m n : ℕ}
    {D₁ D₂ : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsOrderedThinSVD A) (h₂ : D₂.IsOrderedThinSVD A) :
    D₁.s = D₂.s := by
  funext i
  rw [h₁.singularValues_eq i, h₂.singularValues_eq i]

/-- Positivity of the `i`-th singular value in an ordered thin SVD characterizes `i < A.rank`. -/
theorem CompactSVD.IsOrderedThinSVD.singularValues_pos_iff_lt_rank {m n : ℕ}
    {D : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsOrderedThinSVD A) (i : Fin (min m n)) :
    0 < D.s i ↔ (i : ℕ) < A.rank := by
  rw [h.singularValues_eq i, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin]

/-- The number of strictly positive singular values in an ordered thin SVD equals `A.rank`. -/
theorem CompactSVD.IsOrderedThinSVD.card_pos_eq_rank {m n : ℕ}
    {D : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsOrderedThinSVD A) :
    (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.s i).card = A.rank := by
  have hfilt : (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.s i) =
      Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < A.rank := by
    ext i
    simp [h.singularValues_pos_iff_lt_rank i]
  rw [hfilt, Fin.card_filter_val_lt]
  have hr_le : A.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  exact min_eq_right hr_le

/-- The leading singular value `D.s 0` of an ordered thin SVD equals the Euclidean operator norm
`‖A.toEuclideanLin.toContinuousLinearMap‖` whenever `0 < min m n`. -/
theorem CompactSVD.IsOrderedThinSVD.singularValues_zero_eq_l2_opNorm {m n : ℕ}
    {D : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsOrderedThinSVD A) (h0 : 0 < min m n) :
    D.s ⟨0, h0⟩ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [h.singularValues_eq ⟨0, h0⟩, Fin.val_mk,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

end ExistenceAndSpectral

/-! ### 3. Simple-Spectrum Sign-Ambiguity Uniqueness and Rank-One Invariance -/

section SimpleSpectrumUniqueness

/-- **Simple-spectrum uniqueness (up to simultaneous sign flip)**: if two compact SVDs of `A` share
the same singular-value vector `s`, and `s k > 0` is a simple singular value (`s j ≠ s k` for all
`j ≠ k`), then the `k`-th left and right singular vectors agree up to a sign `ε ∈ {1, -1}`. -/
theorem CompactSVD.IsCompactSVD.exists_sign_col_eq_of_simple_pos {m n r : ℕ}
    {D₁ D₂ : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsCompactSVD A) (h₂ : D₂.IsCompactSVD A) (k : Fin r) (hpos : 0 < D₁.s k)
    (hs : D₁.s = D₂.s) (hsimple : ∀ j ≠ k, D₁.s j ≠ D₁.s k) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ D₂.U i k) = ε • (fun i ↦ D₁.U i k) ∧
      (fun j ↦ D₂.V j k) = ε • (fun j ↦ D₁.V j k) := by
  let v₂ : Fin n → ℝ := fun j ↦ D₂.V j k
  let w : Fin r → ℝ := D₁.Vᵀ *ᵥ v₂
  have hgram : (D₁.s k ^ 2) • v₂ = D₁.V *ᵥ (fun j ↦ D₁.s j ^ 2 * w j) := by
    have h2 : (Aᵀ * A) *ᵥ v₂ = (D₁.s k ^ 2) • v₂ := by
      simpa only [← hs] using h₂.transpose_mul_self_mulVec_col_V k
    have hdiag : Matrix.diagonal (fun j ↦ D₁.s j ^ 2) *ᵥ w = fun j ↦ D₁.s j ^ 2 * w j := by
      ext j
      exact Matrix.mulVec_diagonal _ _ j
    rw [← h2, h₁.transpose_mul_self_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg (D₁.V *ᵥ ·) hdiag
  have hw_eq : ∀ j : Fin r, D₁.s k ^ 2 * w j = D₁.s j ^ 2 * w j := by
    intro j
    have hV : D₁.Vᵀ * D₁.V = 1 := Matrix.isOrthonormalCols_iff.mp h₁.2.1
    have hmul := congrArg (D₁.Vᵀ *ᵥ ·) hgram
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] at hmul
    simpa only [Pi.smul_apply, smul_eq_mul, w] using congrFun hmul j
  have hw_zero : ∀ j ≠ k, w j = 0 := by
    intro j hj
    have hsq_ne : D₁.s k ^ 2 ≠ D₁.s j ^ 2 := fun hsq ↦
      hsimple j hj ((sq_eq_sq₀ (h₁.2.2.1 j) (h₁.2.2.1 k)).mp hsq.symm)
    have hdiff : (D₁.s k ^ 2 - D₁.s j ^ 2) * w j = 0 := by linarith [hw_eq j]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsq_ne)
  have hv₂_eq : v₂ = w k • (fun l ↦ D₁.V l k) := by
    have hsk2 : D₁.s k ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    ext l
    have hl := congrFun hgram l
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hl ⊢
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hw_zero j hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hl
    apply mul_left_cancel₀ hsk2
    linarith
  have hε_sq : w k ^ 2 = 1 := by
    have hnorm₂ : dotProduct v₂ v₂ = 1 := by simpa only [↓reduceIte] using h₂.dotProduct_col_V k k
    have hnorm₁ : dotProduct (fun l ↦ D₁.V l k) (fun l ↦ D₁.V l k) = 1 := by
      simpa only [↓reduceIte] using h₁.dotProduct_col_V k k
    rw [hv₂_eq, dotProduct_smul, smul_dotProduct, hnorm₁, smul_eq_mul, smul_eq_mul, mul_one,
      ← sq] at hnorm₂
    exact hnorm₂
  have hu₂_eq : (fun i ↦ D₂.U i k) = w k • (fun i ↦ D₁.U i k) := by
    have hAv : D₁.s k • (fun i ↦ D₂.U i k) = D₁.s k • (w k • (fun i ↦ D₁.U i k)) := by
      calc
        D₁.s k • (fun i ↦ D₂.U i k) = D₂.s k • (fun i ↦ D₂.U i k) := by rw [hs]
        _ = A *ᵥ v₂ := (h₂.mulVec_col_V k).symm
        _ = A *ᵥ (w k • (fun l ↦ D₁.V l k)) := by rw [hv₂_eq]
        _ = w k • (A *ᵥ (fun l ↦ D₁.V l k)) := Matrix.mulVec_smul A (w k) _
        _ = w k • (D₁.s k • (fun i ↦ D₁.U i k)) := by rw [h₁.mulVec_col_V k]
        _ = D₁.s k • (w k • (fun i ↦ D₁.U i k)) := smul_comm (w k) (D₁.s k) _
    exact smul_right_injective (Fin m → ℝ) hpos.ne' hAv
  exact ⟨w k, sq_eq_one_iff.mp hε_sq, hu₂_eq, hv₂_eq⟩

/-- The rank-one outer product `uₖ ⊗ vₖ` of a simple positive singular value is uniquely determined
across all compact SVDs of `A` sharing the same singular-value vector. -/
theorem CompactSVD.IsCompactSVD.vecMulVec_col_eq_of_simple_pos {m n r : ℕ}
    {D₁ D₂ : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsCompactSVD A) (h₂ : D₂.IsCompactSVD A) (k : Fin r) (hpos : 0 < D₁.s k)
    (hs : D₁.s = D₂.s) (hsimple : ∀ j ≠ k, D₁.s j ≠ D₁.s k) :
    Matrix.vecMulVec (fun i ↦ D₂.U i k) (fun j ↦ D₂.V j k) =
      Matrix.vecMulVec (fun i ↦ D₁.U i k) (fun j ↦ D₁.V j k) := by
  obtain ⟨ε, hε, hU, hV⟩ := h₁.exists_sign_col_eq_of_simple_pos h₂ k hpos hs hsimple
  ext i j
  simp only [Matrix.vecMulVec_apply, hU, hV, Pi.smul_apply, smul_eq_mul]
  rcases hε with rfl | rfl <;> ring

/-- For ordered thin SVDs with strictly decreasing singular values, every positive singular value's
left and right singular vectors are unique up to a simultaneous sign flip. -/
theorem CompactSVD.IsOrderedThinSVD.exists_sign_col_eq_of_strictAnti {m n : ℕ}
    {D₁ D₂ : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsOrderedThinSVD A) (h₂ : D₂.IsOrderedThinSVD A) (hstrict : StrictAnti D₁.s)
    (k : Fin (min m n)) (hpos : 0 < D₁.s k) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ D₂.U i k) = ε • (fun i ↦ D₁.U i k) ∧
      (fun j ↦ D₂.V j k) = ε • (fun j ↦ D₁.V j k) :=
  h₁.1.exists_sign_col_eq_of_simple_pos h₂.1 k hpos (h₁.singularValues_unique h₂)
    fun _ ↦ hstrict.injective.ne

/-- For ordered thin SVDs with strictly decreasing singular values, every positive singular value's
rank-one component `uₖ ⊗ vₖ` is invariant across all ordered thin SVDs of `A`. -/
theorem CompactSVD.IsOrderedThinSVD.vecMulVec_col_eq_of_strictAnti {m n : ℕ}
    {D₁ D₂ : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsOrderedThinSVD A) (h₂ : D₂.IsOrderedThinSVD A) (hstrict : StrictAnti D₁.s)
    (k : Fin (min m n)) (hpos : 0 < D₁.s k) :
    Matrix.vecMulVec (fun i ↦ D₂.U i k) (fun j ↦ D₂.V j k) =
      Matrix.vecMulVec (fun i ↦ D₁.U i k) (fun j ↦ D₁.V j k) :=
  h₁.1.vecMulVec_col_eq_of_simple_pos h₂.1 k hpos (h₁.singularValues_unique h₂)
    fun _ ↦ hstrict.injective.ne

end SimpleSpectrumUniqueness

/-! ### 4. Weyl Operator-Norm and Mirsky–Hoffman–Wielandt Perturbation Bounds -/

section PerturbationBounds

/-- The Euclidean operator norm of a real `m × n` matrix is bounded above by its Frobenius norm
`√(∑ i, ∑ j, A i j ^ 2)`. -/
theorem l2_opNorm_le_sqrt_sum_sq_entries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  by_cases h0 : 0 < min m n
  · let D := canonicalThinSVD A
    have hD : D.IsOrderedThinSVD A := isOrderedThinSVD_canonicalThinSVD A
    rw [← hD.singularValues_zero_eq_l2_opNorm h0, ← hD.1.sum_sq_eq_sum_sq_entries]
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (D.s k))
        (Finset.mem_univ (⟨0, h0⟩ : Fin (min m n))))
  · have hmn : m = 0 ∨ n = 0 := by omega
    have hzero : A.toEuclideanLin.toContinuousLinearMap = 0 := by
      ext x i
      rcases hmn with rfl | rfl
      · exact Fin.elim0 i
      · simp [Matrix.mulVec, dotProduct]
    rw [hzero, norm_zero]
    exact Real.sqrt_nonneg _

/-- **Weyl's perturbation inequality for singular values (operator norm)**: the `i`-th singular
value is `1`-Lipschitz with respect to the Euclidean operator norm. -/
theorem CompactSVD.IsOrderedThinSVD.abs_sub_le_l2_opNorm {m n : ℕ}
    {D₁ D₂ : CompactSVD m n (min m n)} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsOrderedThinSVD A) (h₂ : D₂.IsOrderedThinSVD B) (i : Fin (min m n)) :
    |D₁.s i - D₂.s i| ≤ ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [h₁.singularValues_eq i, h₂.singularValues_eq i]
  simpa only [map_sub] using
    LinearMap.abs_singularValues_sub_singularValues_le A.toEuclideanLin B.toEuclideanLin i

/-- **Weyl's perturbation inequality for singular values (Frobenius norm)**: each singular value
perturbation is bounded by the entrywise Frobenius distance between `A` and `B`. -/
theorem CompactSVD.IsOrderedThinSVD.abs_sub_le_frobenius {m n : ℕ}
    {D₁ D₂ : CompactSVD m n (min m n)} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsOrderedThinSVD A) (h₂ : D₂.IsOrderedThinSVD B) (i : Fin (min m n)) :
    |D₁.s i - D₂.s i| ≤ Real.sqrt (∑ r, ∑ c, (A r c - B r c) ^ 2) :=
  (h₁.abs_sub_le_l2_opNorm h₂ i).trans
    (by simpa only [Matrix.sub_apply] using l2_opNorm_le_sqrt_sum_sq_entries (A - B))

open scoped Matrix.Norms.Frobenius in
/-- **Mirsky–Hoffman–Wielandt Frobenius perturbation bound**: the sum of squared differences of
ordered singular values is bounded above by the squared Frobenius distance between `A` and `B`. -/
theorem CompactSVD.IsOrderedThinSVD.sum_sq_sub_le_sum_sq_entries {m n : ℕ}
    {D₁ D₂ : CompactSVD m n (min m n)} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : D₁.IsOrderedThinSVD A) (h₂ : D₂.IsOrderedThinSVD B) :
    ∑ i : Fin (min m n), (D₁.s i - D₂.s i) ^ 2 ≤ ∑ r, ∑ c, (A r c - B r c) ^ 2 := by
  have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B
    (k := min (Fintype.card (Fin n)) (Fintype.card (Fin m)))
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  have hsum :
      ∑ i : Fin (min m n), (D₁.s i - D₂.s i) ^ 2 =
        ∑ i : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))),
          ((toEuclideanLin A).singularValues i - (toEuclideanLin B).singularValues i) ^ 2 := by
    refine Fintype.sum_equiv (finCongr hcard.symm) _ _ fun i ↦ ?_
    simp [h₁.singularValues_eq i, h₂.singularValues_eq i]
  have hFrob : ‖A - B‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, (A r c - B r c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp [sq]
  rw [hsum, ← hFrob]
  exact hhw

end PerturbationBounds

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

/-- Positive non-vacuity witness: the `2 × 2` identity matrix admits an explicit full SVD. -/
theorem exists_isFullSVD_one_fin_two :
    ∃ D : FullSVD 2 2, D.IsFullSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨⟨1, fun _ ↦ 1, 1⟩, OneMemClass.one_mem _, OneMemClass.one_mem _,
    fun _ ↦ zero_le_one, antitone_const, ?_⟩
  rw [FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FullSVD.sigmaMatrix_apply]

/-- Negative non-tautology witness: the all-zero `FullSVD 2 2` is not a valid full SVD of the
`2 × 2` zero matrix because `0` does not lie in the orthogonal group. -/
theorem exists_not_isFullSVD_zero_fin_two :
    ∃ D : FullSVD 2 2, ¬ D.IsFullSVD (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨⟨0, fun _ ↦ 0, 0⟩, fun h ↦ ?_⟩
  have h1 : (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp h.1
  have h01 : ((0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    congrFun (congrFun h1 0) 0
  simp at h01

/-- Positive non-vacuity witness: the `2 × 2` identity matrix admits an explicit compact SVD. -/
theorem exists_isCompactSVD_one_fin_two :
    ∃ D : CompactSVD 2 2 2, D.IsCompactSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨⟨1, fun _ ↦ 1, 1⟩, Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
    fun _ ↦ zero_le_one, by simp [CompactSVD.eval_def]⟩

/-- Negative non-tautology witness: the all-zero `CompactSVD 2 2 2` is not a valid compact SVD of
the `2 × 2` zero matrix because its factor matrices fail column orthonormality. -/
theorem exists_not_isCompactSVD_zero_fin_two :
    ∃ D : CompactSVD 2 2 2, ¬ D.IsCompactSVD (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨⟨0, fun _ ↦ 0, 0⟩, fun h ↦ Matrix.not_isOrthonormalCols_zero h.1⟩

/-- Negative non-tautology witness: the all-zero `CompactSVD 2 2 (min 2 2)` is not a valid ordered
thin SVD of the `2 × 2` zero matrix. -/
theorem exists_not_isOrderedThinSVD_zero_fin_two :
    ∃ D : CompactSVD 2 2 (min 2 2), ¬ D.IsOrderedThinSVD (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let _ : Nonempty (Fin (min 2 2)) := ⟨⟨0, by decide⟩⟩
  exact ⟨⟨0, fun _ ↦ 0, 0⟩, fun h ↦ Matrix.not_isOrthonormalCols_zero h.1.1⟩

/-- Sharpness witness for simple-spectrum uniqueness: on `1 : Matrix (Fin 2) (Fin 2) ℝ` (which has
repeated singular values `1 = 1`), the identity SVD and the `Matrix.givensFinTwo` SVD are distinct
ordered thin SVDs whose leading left singular vectors are not scalar multiples of one another. -/
theorem exists_distinct_isOrderedThinSVD_one_fin_two :
    ∃ D₁ D₂ : CompactSVD 2 2 (min 2 2),
      D₁.IsOrderedThinSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      D₂.IsOrderedThinSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      D₁ ≠ D₂ ∧
      ∀ ε : ℝ,
        (fun i ↦ D₂.U i ⟨0, by decide⟩) ≠ ε • (fun i ↦ D₁.U i ⟨0, by decide⟩) := by
  let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let G₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := Matrix.givensFinTwo
  let D₁ : CompactSVD 2 2 (min 2 2) := ⟨I₂, fun _ ↦ 1, I₂⟩
  let D₂ : CompactSVD 2 2 (min 2 2) := ⟨G₂, fun _ ↦ 1, G₂⟩
  have hG : Matrix.givensFinTwo.IsOrthonormalCols := Matrix.isOrthonormalCols_givensFinTwo
  have hGmul : Matrix.givensFinTwo * Matrix.givensFinTwoᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hG))
  have h₁ : D₁.IsOrderedThinSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun _ ↦ zero_le_one, ?_⟩,
      antitone_const⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
    simp
  have h₂ : D₂.IsOrderedThinSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨⟨hG, hG, fun _ ↦ zero_le_one, ?_⟩, antitone_const⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.givensFinTwo * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * Matrix.givensFinTwoᵀ
    simpa only [Matrix.diagonal_one, Matrix.mul_one] using hGmul.symm
  have hne : D₁ ≠ D₂ := by
    intro h
    have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = Matrix.givensFinTwo 0 1 :=
      congrFun (congrFun (congrArg CompactSVD.U h) (0 : Fin 2)) ⟨1, by decide⟩
    exact Matrix.givensFinTwo_offDiag_ne_zero (by simpa using hU.symm)
  have hnot_smul :
      ∀ ε : ℝ, (fun i ↦ D₂.U i ⟨0, by decide⟩) ≠ ε • (fun i ↦ D₁.U i ⟨0, by decide⟩) := by
    intro ε hε
    have h10 : Matrix.givensFinTwo 1 0 = ε * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :=
      congrFun hε 1
    simp only [Matrix.givensFinTwo_def, Matrix.of_apply] at h10
    norm_num at h10
  exact ⟨D₁, D₂, h₁, h₂, hne, hnot_smul⟩

end Witnesses

end Matrix
