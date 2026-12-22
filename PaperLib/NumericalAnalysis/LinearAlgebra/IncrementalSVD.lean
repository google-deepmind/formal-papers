module

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# Right-Multiplied, Incremental Block-Column, and Re-Orthogonalized Compact SVDs

Deterministic block and subspace update operations for real compact singular value decompositions
(`Matrix.CompactSVD`) inside `namespace Matrix`, building on
`PaperLib.Analysis.Matrix.CompactSVD` and `PaperLib.LinearAlgebra.TensorProduct.Rank`.

## Main declarations

* Right-multiplied SVD & zero-column compression: `CompactSVD.rightCore`, `CompactSVD.rightMul`,
  `CompactSVD.rightMul_eval`, `CompactSVD.IsCompactSVD.rightMul`,
  `CompactSVD.IsCompactSVD.rightCore_transpose_mul_self`,
  `mul_submatrix_mul_transpose_eq_of_zero_cols`,
  `trace_transpose_mul_self_submatrix_eq_of_zero_cols`.
* Incremental block-column SVD & head truncation: `colAppend`, `diagAppend`,
  `IsOrthonormalCols.diagAppend`, `IsOrthonormalCols.colAppend`, `orthComplCols`,
  `transpose_mul_orthComplCols_eq_zero`, `exists_orthComplCols_factor`,
  `CompactSVD.incrementalCore`, `CompactSVD.incrementalAssemble`,
  `CompactSVD.IsCompactSVD.incrementalAssemble`, `CompactSVD.IsCompactSVD.exists_incrementalSVD`,
  `CompactSVD.truncateHead`, `CompactSVD.isCompactSVD_truncateHead`,
  `CompactSVD.sum_sq_eval_sub_truncateHead_eval`.
* Subspace QR–SVD re-orthogonalization: `WithinOrthonormalDiagTol`,
  `IsOrthonormalCols.withinOrthonormalDiagTol`, `CompactSVD.reorthogonalize`,
  `CompactSVD.isCompactSVD_reorthogonalize`,
  `CompactSVD.withinOrthonormalDiagTol_reorthogonalize_U`, `mul_transpose_mul_eq_of_mul_eq_mul`,
  `left_factor_eq_and_proj_eq_of_mul_eq_mul`, `proj_and_compressed_eq_of_left_qr`.
* Witnesses: `exists_withinOrthonormalDiagTol_not_isOrthonormalCols_fin_two`,
  `exists_not_withinOrthonormalDiagTol_fin_two`, `exists_isCompactSVD_rightMul_fin_two`,
  `exists_not_isCompactSVD_rightMul_fin_two`, `exists_isCompactSVD_incrementalAssemble_fin_two`,
  `exists_not_isCompactSVD_incrementalAssemble_fin_two`.

## References

* Sebastiaan P. C. van Schie, Boris Kramer, John T. Hwang, *Weighted Proper Orthogonal
  Decomposition for High-Dimensional Optimization*, arXiv:2508.09084 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Right-Multiplied / Column-Scaled Compact SVD -/

section RightMulSVD

/-- The `r × p` right-multiplied core `diagonal D.s * D.Vᵀ * W` of `D` against `W`. -/
def CompactSVD.rightCore {m n r p : ℕ} (D : CompactSVD m n r)
    (W : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin r) (Fin p) ℝ :=
  Matrix.diagonal D.s * D.Vᵀ * W

/-- Definitional expansion of `Matrix.CompactSVD.rightCore`. -/
theorem CompactSVD.rightCore_def {m n r p : ℕ} (D : CompactSVD m n r)
    (W : Matrix (Fin n) (Fin p) ℝ) : D.rightCore W = Matrix.diagonal D.s * D.Vᵀ * W := rfl

@[simp, grind =] theorem CompactSVD.rightCore_apply {m n r p : ℕ} (D : CompactSVD m n r)
    (W : Matrix (Fin n) (Fin p) ℝ) (i : Fin r) (j : Fin p) :
    D.rightCore W i j = D.s i * ∑ k : Fin n, D.V k i * W k j := by
  rw [CompactSVD.rightCore_def, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]; rfl

@[simp, grind =] theorem CompactSVD.rightCore_submatrix_cols {m n r p p' : ℕ}
    (D : CompactSVD m n r) (W : Matrix (Fin n) (Fin p) ℝ) (e : Fin p' → Fin p) :
    D.rightCore (W.submatrix id e) = (D.rightCore W).submatrix id e := by
  ext i j; simp [CompactSVD.rightCore_apply]

/-- Assemble a compact SVD candidate of `D.eval * W` from `D` and a core SVD `D_C`. -/
def CompactSVD.rightMul {m n r p q : ℕ} (D : CompactSVD m n r)
    (D_C : CompactSVD r p q) : CompactSVD m p q :=
  ⟨D.U * D_C.U, D_C.s, D_C.V⟩

/-- Definitional expansion of `Matrix.CompactSVD.rightMul`. -/
theorem CompactSVD.rightMul_def {m n r p q : ℕ} (D : CompactSVD m n r) (D_C : CompactSVD r p q) :
    D.rightMul D_C = ⟨D.U * D_C.U, D_C.s, D_C.V⟩ := rfl

@[simp, grind =] theorem CompactSVD.rightMul_U {m n r p q : ℕ} (D : CompactSVD m n r)
    (D_C : CompactSVD r p q) : (D.rightMul D_C).U = D.U * D_C.U := rfl

@[simp, grind =] theorem CompactSVD.rightMul_s {m n r p q : ℕ} (D : CompactSVD m n r)
    (D_C : CompactSVD r p q) : (D.rightMul D_C).s = D_C.s := rfl

@[simp, grind =] theorem CompactSVD.rightMul_V {m n r p q : ℕ} (D : CompactSVD m n r)
    (D_C : CompactSVD r p q) : (D.rightMul D_C).V = D_C.V := rfl

/-- Right-multiplying `D.eval` by `W` factors through `D.U * D.rightCore W`. -/
theorem CompactSVD.eval_mul_eq_mul_rightCore {m n r p : ℕ} (D : CompactSVD m n r)
    (W : Matrix (Fin n) (Fin p) ℝ) : D.eval * W = D.U * D.rightCore W := by
  simp only [CompactSVD.eval_def, CompactSVD.rightCore_def, Matrix.mul_assoc]

/-- Whenever `D_C.eval = D.rightCore W`, evaluating `D.rightMul D_C` reconstructs `D.eval * W`. -/
theorem CompactSVD.rightMul_eval {m n r p q : ℕ} (D : CompactSVD m n r)
    (D_C : CompactSVD r p q) {W : Matrix (Fin n) (Fin p) ℝ} (hC : D_C.eval = D.rightCore W) :
    (D.rightMul D_C).eval = D.eval * W := by
  have hmul : (D.rightMul D_C).eval = D.U * D_C.eval := by
    simp only [CompactSVD.eval_def, CompactSVD.rightMul_U, CompactSVD.rightMul_s,
      CompactSVD.rightMul_V, Matrix.mul_assoc]
  rw [hmul, hC, D.eval_mul_eq_mul_rightCore]

/-- **Right-multiplied compact SVD update**: combining a compact SVD `D` of `X` with a compact SVD
`D_C` of `D.rightCore W` produces a compact SVD `D.rightMul D_C` of `X * W`. -/
theorem CompactSVD.IsCompactSVD.rightMul {m n r p q : ℕ} {D : CompactSVD m n r}
    {D_C : CompactSVD r p q} {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin p) ℝ}
    (hD : D.IsCompactSVD X) (hC : D_C.IsCompactSVD (D.rightCore W)) :
    (D.rightMul D_C).IsCompactSVD (X * W) := by
  rcases (CompactSVD.isCompactSVD_def D X).mp hD with ⟨hDU, -, -, hX⟩
  rcases (CompactSVD.isCompactSVD_def D_C (D.rightCore W)).mp hC with ⟨hCU, hCV, hCs, hCeval⟩
  rw [CompactSVD.isCompactSVD_def]
  exact ⟨hDU.mul hCU, hCV, hCs, by rw [hX, D.rightMul_eval D_C hCeval.symm]⟩

@[simp, grind =] theorem CompactSVD.antitone_rightMul_s_iff {m n r p q : ℕ}
    (D : CompactSVD m n r) (D_C : CompactSVD r p q) :
    Antitone (D.rightMul D_C).s ↔ Antitone D_C.s := Iff.rfl

/-- `CompactSVD.rightMul` preserves nonincreasing ordering of singular values. -/
theorem CompactSVD.antitone_rightMul_s {m n r p q : ℕ} (D : CompactSVD m n r)
    {D_C : CompactSVD r p q} (hanti : Antitone D_C.s) : Antitone (D.rightMul D_C).s := hanti

/-- **Exact Gram invariance**: `(D.rightCore W)ᵀ * D.rightCore W = (X * W)ᵀ * (X * W)`. -/
theorem CompactSVD.IsCompactSVD.rightCore_transpose_mul_self {m n r p : ℕ}
    {D : CompactSVD m n r} {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X)
    (W : Matrix (Fin n) (Fin p) ℝ) : (D.rightCore W)ᵀ * D.rightCore W = (X * W)ᵀ * (X * W) := by
  rcases (CompactSVD.isCompactSVD_def D X).mp hD with ⟨hDU, -, -, hX⟩
  rw [hX, D.eval_mul_eq_mul_rightCore W, hDU.transpose_mul_self_mul]

/-- Dropping columns outside an embedding `ι` that vanish identically preserves `W * Wᵀ`. -/
theorem submatrix_mul_transpose_eq_of_zero_cols {n p p' : ℕ}
    (W : Matrix (Fin n) (Fin p) ℝ) (ι : Fin p' ↪ Fin p)
    (hzero : ∀ j : Fin p, j ∉ Set.range ι → ∀ i : Fin n, W i j = 0) :
    W.submatrix id ι * (W.submatrix id ι)ᵀ = W * Wᵀ := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
  refine (Finset.sum_map Finset.univ ι fun j ↦ W i₁ j * W i₂ j).symm.trans ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hj_range : j ∉ Set.range ι := fun ⟨k, hk⟩ ↦
    hj (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
  rw [hzero j hj_range i₁, zero_mul]

/-- **Zero-column compression left-Gram invariance**: restricting `W` to `ι` covering all nonzero
columns preserves `(X * W) * (X * W)ᵀ`. -/
theorem mul_submatrix_mul_transpose_eq_of_zero_cols {m n p p' : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin p) ℝ) (ι : Fin p' ↪ Fin p)
    (hzero : ∀ j : Fin p, j ∉ Set.range ι → ∀ i : Fin n, W i j = 0) :
    (X * W.submatrix id ι) * (X * W.submatrix id ι)ᵀ = (X * W) * (X * W)ᵀ := by
  calc
    (X * W.submatrix id ι) * (X * W.submatrix id ι)ᵀ
        = X * (W.submatrix id ι * (W.submatrix id ι)ᵀ) * Xᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = X * (W * Wᵀ) * Xᵀ := by rw [submatrix_mul_transpose_eq_of_zero_cols W ι hzero]
    _ = (X * W) * (X * W)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Zero-column compression Frobenius-trace invariance**: restricting `W` to `ι` covering all
nonzero columns preserves `((X * W)ᵀ * (X * W)).trace`. -/
theorem trace_transpose_mul_self_submatrix_eq_of_zero_cols {m n p p' : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin p) ℝ) (ι : Fin p' ↪ Fin p)
    (hzero : ∀ j : Fin p, j ∉ Set.range ι → ∀ i : Fin n, W i j = 0) :
    ((X * W.submatrix id ι)ᵀ * (X * W.submatrix id ι)).trace = ((X * W)ᵀ * (X * W)).trace := by
  rw [Matrix.trace_mul_comm, mul_submatrix_mul_transpose_eq_of_zero_cols X W ι hzero,
    Matrix.trace_mul_comm]

end RightMulSVD

/-! ### 2. Brand / Iwen–Ong Incremental Block-Column Compact SVD and Head Truncation -/

section IncrementalSVD

/-- Horizontal block-column concatenation `[X, Y]` indexed along `finSumFinEquiv`. -/
def colAppend {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℝ)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) : Matrix (Fin m) (Fin (n₁ + n₂)) ℝ :=
  (Matrix.fromCols X Y).submatrix id finSumFinEquiv.symm

/-- Definitional expansion of `Matrix.colAppend`. -/
theorem colAppend_def {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℝ)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) :
    colAppend X Y = (Matrix.fromCols X Y).submatrix id finSumFinEquiv.symm := rfl

@[simp, grind =] theorem colAppend_apply_castAdd {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℝ)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (j : Fin n₁) :
    colAppend X Y i (Fin.castAdd n₂ j) = X i j := by simp [colAppend_def]

@[simp, grind =] theorem colAppend_apply_natAdd {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℝ)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (j : Fin n₂) :
    colAppend X Y i (Fin.natAdd n₁ j) = Y i j := by simp [colAppend_def]

@[simp, grind =] theorem colAppend_apply_finSumFinEquiv {m n₁ n₂ : ℕ}
    (X : Matrix (Fin m) (Fin n₁) ℝ) (Y : Matrix (Fin m) (Fin n₂) ℝ)
    (i : Fin m) (s : Fin n₁ ⊕ Fin n₂) :
    colAppend X Y i (finSumFinEquiv s) = Sum.elim (X i) (Y i) s := by
  rcases s with j | j <;> simp

@[grind =] theorem colAppend_apply_finSumFinEquiv_inl {m n₁ n₂ : ℕ}
    (X : Matrix (Fin m) (Fin n₁) ℝ) (Y : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (j : Fin n₁) :
    colAppend X Y i (finSumFinEquiv (Sum.inl j)) = X i j := by simp

@[grind =] theorem colAppend_apply_finSumFinEquiv_inr {m n₁ n₂ : ℕ}
    (X : Matrix (Fin m) (Fin n₁) ℝ) (Y : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (j : Fin n₂) :
    colAppend X Y i (finSumFinEquiv (Sum.inr j)) = Y i j := by simp

/-- Outer-Gram additivity: `colAppend X Y * (colAppend X Y)ᵀ = X * Xᵀ + Y * Yᵀ`. -/
theorem colAppend_mul_transpose {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℝ)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) : colAppend X Y * (colAppend X Y)ᵀ = X * Xᵀ + Y * Yᵀ := by
  rw [colAppend_def, Matrix.transpose_submatrix, Matrix.transpose_fromCols,
    Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.submatrix_id_id]

/-- Block-diagonal concatenation `[[A, 0], [0, B]]` indexed along `finSumFinEquiv`. -/
def diagAppend {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional expansion of `Matrix.diagAppend`. -/
theorem diagAppend_def {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : diagAppend A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

@[simp, grind =] theorem diagAppend_apply_castAdd_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₁) (j : Fin n₁) :
    diagAppend A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by simp [diagAppend_def]

@[simp, grind =] theorem diagAppend_apply_castAdd_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₁) (j : Fin n₂) :
    diagAppend A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by simp [diagAppend_def]

@[simp, grind =] theorem diagAppend_apply_natAdd_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₂) (j : Fin n₁) :
    diagAppend A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by simp [diagAppend_def]

@[simp, grind =] theorem diagAppend_apply_natAdd_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₂) (j : Fin n₂) :
    diagAppend A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by simp [diagAppend_def]

@[simp, grind =] theorem diagAppend_apply_finSumFinEquiv {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (r : Fin m₁ ⊕ Fin m₂) (c : Fin n₁ ⊕ Fin n₂) :
    diagAppend A B (finSumFinEquiv r) (finSumFinEquiv c) = Matrix.fromBlocks A 0 0 B r c := by
  rcases r with i | i <;> rcases c with j | j <;> simp

/-- Transposing `diagAppend A B` transposes each diagonal block. -/
@[simp, grind =] theorem diagAppend_transpose {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    (diagAppend A B)ᵀ = diagAppend Aᵀ Bᵀ := by
  rw [diagAppend_def, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_zero, ← diagAppend_def]

/-- Block-diagonal multiplication rule for `Matrix.diagAppend`. -/
theorem diagAppend_mul {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) ℝ) (B₁ : Matrix (Fin m₂) (Fin n₂) ℝ)
    (A₂ : Matrix (Fin n₁) (Fin p₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin p₂) ℝ) :
    diagAppend A₁ B₁ * diagAppend A₂ B₂ = diagAppend (A₁ * A₂) (B₁ * B₂) := by
  rw [diagAppend_def, diagAppend_def, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp [diagAppend_def]

@[simp, grind =] theorem diagAppend_one {n₁ n₂ : ℕ} :
    diagAppend (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (1 : Matrix (Fin n₂) (Fin n₂) ℝ) = 1 := by
  rw [diagAppend_def, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Right-multiplying `colAppend X Y` by `diagAppend A B` scales the two blocks independently. -/
theorem colAppend_mul_diagAppend {m n₁ n₂ p₁ p₂ : ℕ}
    (X : Matrix (Fin m) (Fin n₁) ℝ) (Y : Matrix (Fin m) (Fin n₂) ℝ)
    (A : Matrix (Fin n₁) (Fin p₁) ℝ) (B : Matrix (Fin n₂) (Fin p₂) ℝ) :
    colAppend X Y * diagAppend A B = colAppend (X * A) (Y * B) := by
  rw [colAppend_def, diagAppend_def, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromBlocks]
  simp [colAppend_def]

/-- `Matrix.diagAppend` preserves `Matrix.IsOrthonormalCols`. -/
theorem IsOrthonormalCols.diagAppend {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ}
    (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) :
    (Matrix.diagAppend A B).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, diagAppend_transpose, diagAppend_mul,
    Matrix.isOrthonormalCols_iff.mp hA, Matrix.isOrthonormalCols_iff.mp hB, diagAppend_one]

/-- Concatenating two mutually orthogonal orthonormal-column matrices yields orthonormal columns. -/
theorem IsOrthonormalCols.colAppend {m r₁ q : ℕ}
    {U₁ : Matrix (Fin m) (Fin r₁) ℝ} {Q : Matrix (Fin m) (Fin q) ℝ}
    (hU₁ : U₁.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols) (horth : U₁ᵀ * Q = 0) :
    (Matrix.colAppend U₁ Q).IsOrthonormalCols := by
  have horthT : Qᵀ * U₁ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose horth
  rw [Matrix.isOrthonormalCols_iff, colAppend_def, Matrix.transpose_submatrix,
    Matrix.transpose_fromCols, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.fromRows_mul_fromCols, Matrix.isOrthonormalCols_iff.mp hU₁,
    Matrix.isOrthonormalCols_iff.mp hQ, horth, horthT, Matrix.fromBlocks_one,
    Matrix.submatrix_one_equiv]

/-- Orthogonal-complement column residual `U₂ - U₁ * (U₁ᵀ * U₂)` away from `U₁`. -/
def orthComplCols {m r₁ r₂ : ℕ} (U₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin m) (Fin r₂) ℝ) : Matrix (Fin m) (Fin r₂) ℝ :=
  U₂ - U₁ * (U₁ᵀ * U₂)

/-- Definitional expansion of `Matrix.orthComplCols`. -/
theorem orthComplCols_def {m r₁ r₂ : ℕ} (U₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin m) (Fin r₂) ℝ) : orthComplCols U₁ U₂ = U₂ - U₁ * (U₁ᵀ * U₂) := rfl

@[simp, grind =] theorem orthComplCols_apply {m r₁ r₂ : ℕ} (U₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j : Fin r₂) :
    orthComplCols U₁ U₂ i j = U₂ i j - (U₁ * (U₁ᵀ * U₂)) i j := rfl

/-- When `U₁` has orthonormal columns, `orthComplCols U₁ U₂` is orthogonal to `U₁`. -/
theorem transpose_mul_orthComplCols_eq_zero {m r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin m) (Fin r₁) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    (U₂ : Matrix (Fin m) (Fin r₂) ℝ) : U₁ᵀ * orthComplCols U₁ U₂ = 0 := by
  rw [orthComplCols_def, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.isOrthonormalCols_iff.mp hU₁, Matrix.one_mul, sub_self]

private lemma eq_zero_of_mul_eq_zero_of_rank_eq_height {p q n : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {R : Matrix (Fin q) (Fin n) ℝ}
    (hmul : A * R = 0) (hrank : R.rank = q) : A = 0 := by
  have htop : LinearMap.range R.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fin_fun]
  ext i k
  have hk_mem : (Pi.single k (1 : ℝ) : Fin q → ℝ) ∈ LinearMap.range R.mulVecLin := by
    rw [htop]; exact Submodule.mem_top
  rcases hk_mem with ⟨x, hx⟩
  have hcol : A *ᵥ Pi.single k (1 : ℝ) = 0 := by
    calc
      A *ᵥ Pi.single k (1 : ℝ) = A *ᵥ (R *ᵥ x) := by rw [← hx, Matrix.mulVecLin_apply]
      _ = (A * R) *ᵥ x := Matrix.mulVec_mulVec x A R
      _ = 0 := by simp [hmul]
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply]
    using congrFun hcol i

/-- **Unconditional orthogonal-complement column-space factorization**: for any `U₁` with
orthonormal columns and any `U₂`, `orthComplCols U₁ U₂` factors as `Q * R` with `q ≤ r₂`,
`Q.IsOrthonormalCols`, and `U₁ᵀ * Q = 0` (without requiring `r₁ + r₂ ≤ m`). -/
theorem exists_orthComplCols_factor {m r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin m) (Fin r₁) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    (U₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    ∃ (q : ℕ) (Q : Matrix (Fin m) (Fin q) ℝ) (R : Matrix (Fin q) (Fin r₂) ℝ),
      q ≤ r₂ ∧ Q.IsOrthonormalCols ∧ U₁ᵀ * Q = 0 ∧ orthComplCols U₁ U₂ = Q * R := by
  let P : Matrix (Fin m) (Fin r₂) ℝ := orthComplCols U₁ U₂
  obtain ⟨Q, R, hQ, hP⟩ := Matrix.exists_real_colSpace_factor P
  have hq_le : P.rank ≤ r₂ := by simpa only [Fintype.card_fin] using P.rank_le_card_width
  have hR_rank : R.rank = P.rank := le_antisymm
    (by simpa only [Fintype.card_fin] using R.rank_le_card_height)
    ((congrArg Matrix.rank hP).trans_le (Matrix.rank_mul_le_right Q R))
  have hUQ_R : (U₁ᵀ * Q) * R = 0 := by
    rw [Matrix.mul_assoc, ← hP]; exact transpose_mul_orthComplCols_eq_zero hU₁ U₂
  exact ⟨P.rank, Q, R, hq_le, hQ, eq_zero_of_mul_eq_zero_of_rank_eq_height hUQ_R hR_rank, hP⟩

/-- The `(r₁ + q) × (r₁ + r₂)` Brand / Iwen–Ong incremental SVD core matrix
`[[diagonal D₁.s, D₁.Uᵀ * D₂.U * diagonal D₂.s], [0, R * diagonal D₂.s]]` via `finSumFinEquiv`. -/
def CompactSVD.incrementalCore {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (R : Matrix (Fin q) (Fin r₂) ℝ) : Matrix (Fin (r₁ + q)) (Fin (r₁ + r₂)) ℝ :=
  (Matrix.fromBlocks (Matrix.diagonal D₁.s) (D₁.Uᵀ * D₂.U * Matrix.diagonal D₂.s)
    0 (R * Matrix.diagonal D₂.s)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional expansion of `Matrix.CompactSVD.incrementalCore`. -/
theorem CompactSVD.incrementalCore_def {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (R : Matrix (Fin q) (Fin r₂) ℝ) :
    D₁.incrementalCore D₂ R =
      (Matrix.fromBlocks (Matrix.diagonal D₁.s) (D₁.Uᵀ * D₂.U * Matrix.diagonal D₂.s)
        0 (R * Matrix.diagonal D₂.s)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

@[simp, grind =] theorem CompactSVD.incrementalCore_apply_castAdd_castAdd {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (R : Matrix (Fin q) (Fin r₂) ℝ)
    (i j : Fin r₁) : D₁.incrementalCore D₂ R (Fin.castAdd q i) (Fin.castAdd r₂ j) =
      Matrix.diagonal D₁.s i j := by simp [CompactSVD.incrementalCore_def]

@[simp, grind =] theorem CompactSVD.incrementalCore_apply_castAdd_natAdd {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (R : Matrix (Fin q) (Fin r₂) ℝ)
    (i : Fin r₁) (j : Fin r₂) : D₁.incrementalCore D₂ R (Fin.castAdd q i) (Fin.natAdd r₁ j) =
      (D₁.Uᵀ * D₂.U * Matrix.diagonal D₂.s) i j := by simp [CompactSVD.incrementalCore_def]

@[simp, grind =] theorem CompactSVD.incrementalCore_apply_natAdd_castAdd {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (R : Matrix (Fin q) (Fin r₂) ℝ)
    (i : Fin q) (j : Fin r₁) : D₁.incrementalCore D₂ R (Fin.natAdd r₁ i) (Fin.castAdd r₂ j) = 0 :=
  by simp [CompactSVD.incrementalCore_def]

@[simp, grind =] theorem CompactSVD.incrementalCore_apply_natAdd_natAdd {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (R : Matrix (Fin q) (Fin r₂) ℝ)
    (i : Fin q) (j : Fin r₂) : D₁.incrementalCore D₂ R (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) =
      (R * Matrix.diagonal D₂.s) i j := by simp [CompactSVD.incrementalCore_def]

@[simp, grind =] theorem CompactSVD.incrementalCore_apply_finSumFinEquiv {m n₁ n₂ r₁ r₂ q : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (R : Matrix (Fin q) (Fin r₂) ℝ)
    (r : Fin r₁ ⊕ Fin q) (c : Fin r₁ ⊕ Fin r₂) :
    D₁.incrementalCore D₂ R (finSumFinEquiv r) (finSumFinEquiv c) =
      Matrix.fromBlocks (Matrix.diagonal D₁.s) (D₁.Uᵀ * D₂.U * Matrix.diagonal D₂.s)
        0 (R * Matrix.diagonal D₂.s) r c := by
  rcases r with i | i <;> rcases c with j | j <;> simp

/-- Assemble an incremental compact SVD candidate for `colAppend X Y`. -/
def CompactSVD.incrementalAssemble {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (Q : Matrix (Fin m) (Fin q) ℝ)
    (D_G : CompactSVD (r₁ + q) (r₁ + r₂) r) : CompactSVD m (n₁ + n₂) r :=
  ⟨colAppend D₁.U Q * D_G.U, D_G.s, diagAppend D₁.V D₂.V * D_G.V⟩

/-- Definitional expansion of `Matrix.CompactSVD.incrementalAssemble`. -/
theorem CompactSVD.incrementalAssemble_def {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_G : CompactSVD (r₁ + q) (r₁ + r₂) r) :
    D₁.incrementalAssemble D₂ Q D_G =
      ⟨colAppend D₁.U Q * D_G.U, D_G.s, diagAppend D₁.V D₂.V * D_G.V⟩ := rfl

@[simp, grind =] theorem CompactSVD.incrementalAssemble_U {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_G : CompactSVD (r₁ + q) (r₁ + r₂) r) :
    (D₁.incrementalAssemble D₂ Q D_G).U = colAppend D₁.U Q * D_G.U := rfl

@[simp, grind =] theorem CompactSVD.incrementalAssemble_s {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_G : CompactSVD (r₁ + q) (r₁ + r₂) r) :
    (D₁.incrementalAssemble D₂ Q D_G).s = D_G.s := rfl

@[simp, grind =] theorem CompactSVD.incrementalAssemble_V {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_G : CompactSVD (r₁ + q) (r₁ + r₂) r) :
    (D₁.incrementalAssemble D₂ Q D_G).V = diagAppend D₁.V D₂.V * D_G.V := rfl

/-- Algebraic reconstruction identity for `CompactSVD.incrementalAssemble`. -/
theorem CompactSVD.incrementalAssemble_eval {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    {Q : Matrix (Fin m) (Fin q) ℝ} {R : Matrix (Fin q) (Fin r₂) ℝ}
    {D_G : CompactSVD (r₁ + q) (r₁ + r₂) r}
    (hQR : orthComplCols D₁.U D₂.U = Q * R) (hG : D_G.eval = D₁.incrementalCore D₂ R) :
    (D₁.incrementalAssemble D₂ Q D_G).eval = colAppend D₁.eval D₂.eval := by
  have hU₂ : D₁.U * (D₁.Uᵀ * D₂.U) + Q * R = D₂.U := by
    rw [← hQR, orthComplCols_def, add_sub_cancel]
  have hleft : colAppend D₁.U Q * D₁.incrementalCore D₂ R =
      colAppend (D₁.U * Matrix.diagonal D₁.s) (D₂.U * Matrix.diagonal D₂.s) := by
    rw [colAppend_def, CompactSVD.incrementalCore_def, Matrix.submatrix_mul_equiv,
      Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc D₁.U _ _,
      ← Matrix.mul_assoc Q R _, ← Matrix.add_mul, hU₂, ← colAppend_def]
  have hassoc : (D₁.incrementalAssemble D₂ Q D_G).eval =
      colAppend D₁.U Q * D_G.eval * (diagAppend D₁.V D₂.V)ᵀ := by
    simp only [CompactSVD.eval_def, CompactSVD.incrementalAssemble_U,
      CompactSVD.incrementalAssemble_s, CompactSVD.incrementalAssemble_V,
      Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc, hG, diagAppend_transpose, hleft, colAppend_mul_diagAppend,
    CompactSVD.eval_def, CompactSVD.eval_def]

/-- **Brand / Iwen–Ong incremental block-column compact SVD**: assembling `D₁`, `D₂`, an
orthogonal-complement factor `orthComplCols D₁.U D₂.U = Q * R` (`Qᵀ * Q = 1`, `D₁.Uᵀ * Q = 0`),
and a compact SVD `D_G` of `D₁.incrementalCore D₂ R` yields a compact SVD of `colAppend X Y`. -/
theorem CompactSVD.IsCompactSVD.incrementalAssemble {m n₁ n₂ r₁ r₂ q r : ℕ}
    {D₁ : CompactSVD m n₁ r₁} {D₂ : CompactSVD m n₂ r₂}
    {X : Matrix (Fin m) (Fin n₁) ℝ} {Y : Matrix (Fin m) (Fin n₂) ℝ}
    {Q : Matrix (Fin m) (Fin q) ℝ} {R : Matrix (Fin q) (Fin r₂) ℝ}
    {D_G : CompactSVD (r₁ + q) (r₁ + r₂) r}
    (hD₁ : D₁.IsCompactSVD X) (hD₂ : D₂.IsCompactSVD Y)
    (hQ : Q.IsOrthonormalCols) (horth : D₁.Uᵀ * Q = 0)
    (hQR : orthComplCols D₁.U D₂.U = Q * R)
    (hG : D_G.IsCompactSVD (D₁.incrementalCore D₂ R)) :
    (D₁.incrementalAssemble D₂ Q D_G).IsCompactSVD (colAppend X Y) := by
  rcases (CompactSVD.isCompactSVD_def D₁ X).mp hD₁ with ⟨hU₁, hV₁, -, hX⟩
  rcases (CompactSVD.isCompactSVD_def D₂ Y).mp hD₂ with ⟨-, hV₂, -, hY⟩
  rcases (CompactSVD.isCompactSVD_def D_G (D₁.incrementalCore D₂ R)).mp hG with
    ⟨hUG, hVG, hsG, hGeval⟩
  rw [CompactSVD.isCompactSVD_def]
  exact ⟨(hU₁.colAppend hQ horth).mul hUG, (hV₁.diagAppend hV₂).mul hVG, hsG,
    by rw [hX, hY, D₁.incrementalAssemble_eval D₂ hQR hGeval.symm]⟩

@[simp, grind =] theorem CompactSVD.antitone_incrementalAssemble_s_iff {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂)
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_G : CompactSVD (r₁ + q) (r₁ + r₂) r) :
    Antitone (D₁.incrementalAssemble D₂ Q D_G).s ↔ Antitone D_G.s := Iff.rfl

/-- `CompactSVD.incrementalAssemble` preserves nonincreasing ordering of singular values. -/
theorem CompactSVD.antitone_incrementalAssemble_s {m n₁ n₂ r₁ r₂ q r : ℕ}
    (D₁ : CompactSVD m n₁ r₁) (D₂ : CompactSVD m n₂ r₂) (Q : Matrix (Fin m) (Fin q) ℝ)
    {D_G : CompactSVD (r₁ + q) (r₁ + r₂) r} (hanti : Antitone D_G.s) :
    Antitone (D₁.incrementalAssemble D₂ Q D_G).s := hanti

/-- **Unconditional existence of the ordered incremental compact SVD** of `colAppend X Y` from
compact SVDs `D₁` of `X` and `D₂` of `Y`. -/
theorem CompactSVD.IsCompactSVD.exists_incrementalSVD {m n₁ n₂ r₁ r₂ : ℕ}
    {D₁ : CompactSVD m n₁ r₁} {D₂ : CompactSVD m n₂ r₂}
    {X : Matrix (Fin m) (Fin n₁) ℝ} {Y : Matrix (Fin m) (Fin n₂) ℝ}
    (hD₁ : D₁.IsCompactSVD X) (hD₂ : D₂.IsCompactSVD Y) :
    ∃ (q : ℕ) (Q : Matrix (Fin m) (Fin q) ℝ) (R : Matrix (Fin q) (Fin r₂) ℝ)
      (D_G : CompactSVD (r₁ + q) (r₁ + r₂) (min (r₁ + q) (r₁ + r₂))),
      q ≤ r₂ ∧ Q.IsOrthonormalCols ∧ D₁.Uᵀ * Q = 0 ∧
      orthComplCols D₁.U D₂.U = Q * R ∧
      D_G.IsOrderedThinSVD (D₁.incrementalCore D₂ R) ∧
      (D₁.incrementalAssemble D₂ Q D_G).IsCompactSVD (colAppend X Y) ∧
      Antitone (D₁.incrementalAssemble D₂ Q D_G).s := by
  rcases (CompactSVD.isCompactSVD_def D₁ X).mp hD₁ with ⟨hU₁, -, -, -⟩
  obtain ⟨q, Q, R, hq, hQ, horth, hQR⟩ := exists_orthComplCols_factor hU₁ D₂.U
  let D_G := Matrix.canonicalThinSVD (D₁.incrementalCore D₂ R)
  have hDG : D_G.IsOrderedThinSVD (D₁.incrementalCore D₂ R) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD (D₁.incrementalCore D₂ R)
  rcases (CompactSVD.isOrderedThinSVD_def D_G (D₁.incrementalCore D₂ R)).mp hDG with
    ⟨hDG_svd, hanti⟩
  exact ⟨q, Q, R, D_G, hq, hQ, horth, hQR, hDG,
    hD₁.incrementalAssemble hD₂ hQ horth hQR hDG_svd, hanti⟩

/-- Truncate `D : CompactSVD m n r` to its leading `k` singular modes (`hk : k ≤ r`). -/
def CompactSVD.truncateHead {m n r : ℕ} (D : CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    CompactSVD m n k :=
  ⟨D.U.submatrix id (Fin.castLE hk), D.s ∘ Fin.castLE hk, D.V.submatrix id (Fin.castLE hk)⟩

/-- Definitional expansion of `Matrix.CompactSVD.truncateHead`. -/
theorem CompactSVD.truncateHead_def {m n r : ℕ} (D : CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    D.truncateHead k hk = ⟨D.U.submatrix id (Fin.castLE hk), D.s ∘ Fin.castLE hk,
      D.V.submatrix id (Fin.castLE hk)⟩ := rfl

@[simp, grind =] theorem CompactSVD.truncateHead_U {m n r : ℕ} (D : CompactSVD m n r)
    (k : ℕ) (hk : k ≤ r) : (D.truncateHead k hk).U = D.U.submatrix id (Fin.castLE hk) := rfl

@[simp, grind =] theorem CompactSVD.truncateHead_s {m n r : ℕ} (D : CompactSVD m n r)
    (k : ℕ) (hk : k ≤ r) : (D.truncateHead k hk).s = D.s ∘ Fin.castLE hk := rfl

@[simp, grind =] theorem CompactSVD.truncateHead_V {m n r : ℕ} (D : CompactSVD m n r)
    (k : ℕ) (hk : k ≤ r) : (D.truncateHead k hk).V = D.V.submatrix id (Fin.castLE hk) := rfl

/-- `CompactSVD.truncateHead` preserves nonincreasing singular values. -/
theorem CompactSVD.antitone_truncateHead_s {m n r : ℕ} {D : CompactSVD m n r}
    (hanti : Antitone D.s) (k : ℕ) (hk : k ≤ r) :
    Antitone (D.truncateHead k hk).s := fun _ _ hij ↦ hanti hij

/-- Selecting columns along any injective map preserves `Matrix.IsOrthonormalCols`. -/
theorem IsOrthonormalCols.submatrix_cols {m n p R : Type*} [Fintype m] [DecidableEq n]
    [DecidableEq p] [Semiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols)
    {e : p → n} (he : Function.Injective e) : (Q.submatrix id e).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hsub : (Q.submatrix id e)ᵀ * Q.submatrix id e = (Qᵀ * Q).submatrix e e := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, Matrix.isOrthonormalCols_iff.mp hQ, Matrix.submatrix_one e he]

/-- When `D` has orthonormal `U`, `V` columns and nonnegative `.s`, `D.truncateHead k hk` is a
compact SVD of `(D.truncateHead k hk).eval`. -/
theorem CompactSVD.isCompactSVD_truncateHead {m n r : ℕ} (D : CompactSVD m n r)
    (hU : D.U.IsOrthonormalCols) (hV : D.V.IsOrthonormalCols) (hs : ∀ i, 0 ≤ D.s i)
    (k : ℕ) (hk : k ≤ r) : (D.truncateHead k hk).IsCompactSVD (D.truncateHead k hk).eval :=
  (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨hU.submatrix_cols (Fin.castLE_injective hk), hV.submatrix_cols (Fin.castLE_injective hk),
      fun i ↦ hs (Fin.castLE hk i), rfl⟩

/-- Truncating any compact SVD `D` of `A` yields a compact SVD of `(D.truncateHead k hk).eval`. -/
theorem CompactSVD.IsCompactSVD.truncateHead {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k : ℕ) (hk : k ≤ r) :
    (D.truncateHead k hk).IsCompactSVD (D.truncateHead k hk).eval := by
  rcases (CompactSVD.isCompactSVD_def D A).mp hD with ⟨hU, hV, hs, -⟩
  exact D.isCompactSVD_truncateHead hU hV hs k hk

private lemma sum_sq_eval_of_isOrthonormalCols {m n r : ℕ} (D : CompactSVD m n r)
    (hU : D.U.IsOrthonormalCols) (hV : D.V.IsOrthonormalCols) :
    ∑ i : Fin m, ∑ j : Fin n, D.eval i j ^ 2 = ∑ l : Fin r, D.s l ^ 2 := by
  let D_abs : CompactSVD m n r := ⟨D.U, fun l ↦ |D.s l|,
    Matrix.of fun j l ↦ (if 0 ≤ D.s l then (1 : ℝ) else -1) * D.V j l⟩
  have hV_abs : D_abs.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hV) a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, D_abs,
      Matrix.of_apply] at hab ⊢
    by_cases hab_eq : a = b
    · subst hab_eq
      have hsign : ∀ j : Fin n,
          (if 0 ≤ D.s a then (1 : ℝ) else -1) * D.V j a *
              ((if 0 ≤ D.s a then (1 : ℝ) else -1) * D.V j a) =
            D.V j a * D.V j a := fun j ↦ by split_ifs <;> ring
      simpa only [↓reduceIte, hsign] using hab
    · have h0 : ∑ j : Fin n, D.V j a * D.V j b = 0 := by simpa [hab_eq] using hab
      have hpull : ∑ j : Fin n, ((if 0 ≤ D.s a then (1 : ℝ) else -1) * D.V j a) *
            ((if 0 ≤ D.s b then (1 : ℝ) else -1) * D.V j b) =
          (if 0 ≤ D.s a then (1 : ℝ) else -1) * (if 0 ≤ D.s b then (1 : ℝ) else -1) *
            ∑ j : Fin n, D.V j a * D.V j b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpull, h0]; simp [hab_eq]
  have hD_abs_eval : D_abs.eval = D.eval := by
    ext i j; simp only [CompactSVD.eval_apply, D_abs, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : 0 ≤ D.s l
    · simp [hl, abs_of_nonneg hl]
    · simp [hl, abs_of_neg (lt_of_not_ge hl)]
  have hD_abs : D_abs.IsCompactSVD D.eval :=
    (CompactSVD.isCompactSVD_def _ _).mpr
      ⟨hU, hV_abs, fun l ↦ abs_nonneg (D.s l), hD_abs_eval.symm⟩
  simpa only [D_abs, sq_abs] using hD_abs.sum_sq_eq_sum_sq_entries.symm

/-- **Exact squared Frobenius truncation residual formula**: for `D : CompactSVD m n r` with
orthonormal `U` and `V` columns and `k ≤ r`, the squared Frobenius error of `D.truncateHead k hk`
equals `∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ k ≤ l.val), D.s l ^ 2`. -/
theorem CompactSVD.sum_sq_eval_sub_truncateHead_eval {m n r : ℕ} (D : CompactSVD m n r)
    (hU : D.U.IsOrthonormalCols) (hV : D.V.IsOrthonormalCols) (k : ℕ) (hk : k ≤ r) :
    ∑ i : Fin m, ∑ j : Fin n, (D.eval i j - (D.truncateHead k hk).eval i j) ^ 2 =
      ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ k ≤ l.val), D.s l ^ 2 := by
  let D_tail : CompactSVD m n r := ⟨D.U, fun l ↦ if k ≤ l.val then D.s l else 0, D.V⟩
  have hdiff : ∀ (i : Fin m) (j : Fin n),
      D.eval i j - (D.truncateHead k hk).eval i j = D_tail.eval i j := by
    intro i j; rw [CompactSVD.eval_apply, CompactSVD.eval_apply, CompactSVD.eval_apply]
    let emb : Fin k ↪ Fin r := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
    have hhead : ∑ t : Fin k, (D.truncateHead k hk).U i t * (D.truncateHead k hk).s t *
          (D.truncateHead k hk).V j t =
        ∑ l : Fin r, if l.val < k then D.U i l * D.s l * D.V j l else 0 := by
      refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans ((Finset.sum_map Finset.univ emb
          fun l ↦ if l.val < k then D.U i l * D.s l * D.V j l else 0).symm.trans ?_)
      · simp [emb, t.isLt]
      · refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
        have hnot_lt : ¬ l.val < k := fun hlt ↦
          hl (Finset.mem_map.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot_lt]
    rw [hhead, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [D_tail]
    by_cases hkl : k ≤ l.val
    · simp [hkl, not_lt.mpr hkl]
    · simp [hkl, lt_of_not_ge hkl]
  have hsq := sum_sq_eval_of_isOrthonormalCols D_tail hU hV
  simp_rw [hdiff]; rw [hsq, Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [D_tail]; split_ifs <;> simp

/-- Squared Frobenius truncation residual formula for a compact SVD `D` of `A`. -/
theorem CompactSVD.IsCompactSVD.sum_sq_sub_truncateHead_eval {m n r : ℕ}
    {D : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A)
    (k : ℕ) (hk : k ≤ r) :
    ∑ i : Fin m, ∑ j : Fin n, (A i j - (D.truncateHead k hk).eval i j) ^ 2 =
      ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ k ≤ l.val), D.s l ^ 2 := by
  rcases (CompactSVD.isCompactSVD_def D A).mp hD with ⟨hU, hV, -, rfl⟩
  exact D.sum_sq_eval_sub_truncateHead_eval hU hV k hk

end IncrementalSVD

/-! ### 3. Subspace QR–SVD Re-Orthogonalization -/

section Reorthogonalize

/-- Diagonal Gram tolerance predicate: `1 - ε ≤ (Uᵀ * U) j j ≤ 1 + ε` for every column `j`. -/
def WithinOrthonormalDiagTol (ε : ℝ) {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  ∀ j : Fin r, 1 - ε ≤ (Uᵀ * U) j j ∧ (Uᵀ * U) j j ≤ 1 + ε

/-- Definitional expansion of `Matrix.WithinOrthonormalDiagTol`. -/
theorem withinOrthonormalDiagTol_def (ε : ℝ) {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    WithinOrthonormalDiagTol ε U ↔
      ∀ j : Fin r, 1 - ε ≤ (Uᵀ * U) j j ∧ (Uᵀ * U) j j ≤ 1 + ε := Iff.rfl

@[simp, grind =] theorem withinOrthonormalDiagTol_iff {ε : ℝ} {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} : WithinOrthonormalDiagTol ε U ↔
      ∀ j : Fin r, 1 - ε ≤ (Uᵀ * U) j j ∧ (Uᵀ * U) j j ≤ 1 + ε := Iff.rfl

/-- Monotonicity of `Matrix.WithinOrthonormalDiagTol` in `ε`. -/
theorem WithinOrthonormalDiagTol.mono {ε₁ ε₂ : ℝ} {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (h : WithinOrthonormalDiagTol ε₁ U) (hle : ε₁ ≤ ε₂) : WithinOrthonormalDiagTol ε₂ U :=
  fun j ↦ ⟨by linarith [(h j).1], by linarith [(h j).2]⟩

/-- Every matrix with orthonormal columns satisfies `WithinOrthonormalDiagTol ε` for `0 ≤ ε`. -/
theorem IsOrthonormalCols.withinOrthonormalDiagTol {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) {ε : ℝ} (hε : 0 ≤ ε) : WithinOrthonormalDiagTol ε U := by
  rw [withinOrthonormalDiagTol_iff, Matrix.isOrthonormalCols_iff.mp hU]
  intro j; simp only [Matrix.one_apply_eq]; exact ⟨by linarith, by linarith⟩

/-- Subspace QR–SVD re-orthogonalization lifting `D_hat` of `Qᵀ * Z` via `Q`. -/
def CompactSVD.reorthogonalize {m n q r : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (D_hat : CompactSVD q n r) : CompactSVD m n r :=
  ⟨Q * D_hat.U, D_hat.s, D_hat.V⟩

/-- Definitional expansion of `Matrix.CompactSVD.reorthogonalize`. -/
theorem CompactSVD.reorthogonalize_def {m n q r : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (D_hat : CompactSVD q n r) :
    CompactSVD.reorthogonalize Q D_hat = ⟨Q * D_hat.U, D_hat.s, D_hat.V⟩ := rfl

@[simp, grind =] theorem CompactSVD.reorthogonalize_U {m n q r : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (D_hat : CompactSVD q n r) : (CompactSVD.reorthogonalize Q D_hat).U = Q * D_hat.U := rfl

@[simp, grind =] theorem CompactSVD.reorthogonalize_s {m n q r : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (D_hat : CompactSVD q n r) : (CompactSVD.reorthogonalize Q D_hat).s = D_hat.s := rfl

@[simp, grind =] theorem CompactSVD.reorthogonalize_V {m n q r : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (D_hat : CompactSVD q n r) : (CompactSVD.reorthogonalize Q D_hat).V = D_hat.V := rfl

@[simp, grind =] theorem CompactSVD.reorthogonalize_eval {m n q r : ℕ}
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_hat : CompactSVD q n r) :
    (CompactSVD.reorthogonalize Q D_hat).eval = Q * D_hat.eval := by
  simp only [CompactSVD.eval_def, CompactSVD.reorthogonalize_U, CompactSVD.reorthogonalize_s,
    CompactSVD.reorthogonalize_V, Matrix.mul_assoc]

@[simp, grind =] theorem CompactSVD.antitone_reorthogonalize_s_iff {m n q r : ℕ}
    (Q : Matrix (Fin m) (Fin q) ℝ) (D_hat : CompactSVD q n r) :
    Antitone (CompactSVD.reorthogonalize Q D_hat).s ↔ Antitone D_hat.s := Iff.rfl

/-- **Exact subspace QR–SVD re-orthogonalization**: if `Q` has orthonormal columns,
`Q * Qᵀ * Z = Z`, and `D_hat` is a compact SVD of `Qᵀ * Z`, then
`CompactSVD.reorthogonalize Q D_hat` is a compact SVD of `Z`. -/
theorem CompactSVD.isCompactSVD_reorthogonalize {m n q r : ℕ}
    {Q : Matrix (Fin m) (Fin q) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    {D_hat : CompactSVD q n r} (hQ : Q.IsOrthonormalCols)
    (hproj : Q * Qᵀ * Z = Z) (hD_hat : D_hat.IsCompactSVD (Qᵀ * Z)) :
    (CompactSVD.reorthogonalize Q D_hat).IsCompactSVD Z := by
  rcases (CompactSVD.isCompactSVD_def D_hat (Qᵀ * Z)).mp hD_hat with ⟨hU, hV, hs, hQZ⟩
  rw [CompactSVD.isCompactSVD_def]
  exact ⟨hQ.mul hU, hV, hs,
    by rw [CompactSVD.reorthogonalize_eval, ← hQZ, ← Matrix.mul_assoc, hproj]⟩

/-- Whenever `Q` has orthonormal columns and `D_hat` is a compact SVD of `B`,
`(CompactSVD.reorthogonalize Q D_hat).U` satisfies `WithinOrthonormalDiagTol ε` for all `0 ≤ ε`. -/
theorem CompactSVD.withinOrthonormalDiagTol_reorthogonalize_U {m n q r : ℕ}
    {Q : Matrix (Fin m) (Fin q) ℝ} {B : Matrix (Fin q) (Fin n) ℝ}
    {D_hat : CompactSVD q n r} (hQ : Q.IsOrthonormalCols) (hD_hat : D_hat.IsCompactSVD B) :
    ∀ ⦃ε : ℝ⦄, 0 ≤ ε → WithinOrthonormalDiagTol ε (CompactSVD.reorthogonalize Q D_hat).U := by
  rcases (CompactSVD.isCompactSVD_def D_hat B).mp hD_hat with ⟨hU, -, -, -⟩
  exact fun _ hε ↦ (hQ.mul hU).withinOrthonormalDiagTol hε

/-- Combined compact SVD exactness and diagonal-tolerance guarantee for
`CompactSVD.reorthogonalize`. -/
theorem CompactSVD.reorthogonalize_isCompactSVD_and_withinOrthonormalDiagTol {m n q r : ℕ}
    {Q : Matrix (Fin m) (Fin q) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    {D_hat : CompactSVD q n r} (hQ : Q.IsOrthonormalCols)
    (hproj : Q * Qᵀ * Z = Z) (hD_hat : D_hat.IsCompactSVD (Qᵀ * Z)) :
    (CompactSVD.reorthogonalize Q D_hat).IsCompactSVD Z ∧
      ∀ ⦃ε : ℝ⦄, 0 ≤ ε → WithinOrthonormalDiagTol ε (CompactSVD.reorthogonalize Q D_hat).U :=
  ⟨CompactSVD.isCompactSVD_reorthogonalize hQ hproj hD_hat,
    CompactSVD.withinOrthonormalDiagTol_reorthogonalize_U hQ hD_hat⟩

private lemma mul_diagonal_eq_of_mul_eq_mul {m n q r : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin m) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin r) ℝ} (hZ : Z = U * Matrix.diagonal s * Vᵀ)
    (hV : V.IsOrthonormalCols) (hQR : Z * V = Q * R) : U * Matrix.diagonal s = Q * R := by
  calc
    U * Matrix.diagonal s = U * Matrix.diagonal s * (Vᵀ * V) := by
        rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]
    _ = Z * V := by rw [hZ, Matrix.mul_assoc (U * Matrix.diagonal s) Vᵀ V]
    _ = Q * R := hQR

/-- **QR range bridge via `Z * V = Q * R`**: if `Z = U * diagonal s * Vᵀ` with
`V.IsOrthonormalCols`, `Q.IsOrthonormalCols`, and `Z * V = Q * R`, then `Q * Qᵀ * Z = Z`
unconditionally (for any left factor `U` and singular vector `s`). -/
theorem mul_transpose_mul_eq_of_mul_eq_mul {m n q r : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin m) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin r) ℝ} (hZ : Z = U * Matrix.diagonal s * Vᵀ)
    (hV : V.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols) (hQR : Z * V = Q * R) :
    Q * Qᵀ * Z = Z := by
  have hZ_QR : Z = Q * (R * Vᵀ) := by
    rw [hZ, mul_diagonal_eq_of_mul_eq_mul hZ hV hQR, Matrix.mul_assoc]
  calc
    Q * Qᵀ * Z = Q * (Qᵀ * Q) * (R * Vᵀ) := by rw [hZ_QR]; simp only [Matrix.mul_assoc]
    _ = Q * (R * Vᵀ) := by rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
    _ = Z := hZ_QR.symm

/-- **QR range bridge for the drifted left factor `U`**: if `Z = U * diagonal s * Vᵀ` with
`V.IsOrthonormalCols`, `∀ i, s i ≠ 0`, `Q.IsOrthonormalCols`, and `Z * V = Q * R`, then
`U = Q * (R * diagonal s⁻¹)` and `Q * Qᵀ * U = U`. -/
theorem left_factor_eq_and_proj_eq_of_mul_eq_mul {m n q r : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin m) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin r) ℝ} (hZ : Z = U * Matrix.diagonal s * Vᵀ)
    (hV : V.IsOrthonormalCols) (hs : ∀ i, s i ≠ 0) (hQ : Q.IsOrthonormalCols)
    (hQR : Z * V = Q * R) :
    U = Q * (R * Matrix.diagonal fun i ↦ (s i)⁻¹) ∧ Q * Qᵀ * U = U := by
  have hUs := mul_diagonal_eq_of_mul_eq_mul hZ hV hQR
  have hdiag_inv : Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact mul_inv_cancel₀ (hs i)
  have hU_eq : U = Q * (R * Matrix.diagonal fun i ↦ (s i)⁻¹) := by
    calc
      U = U * (Matrix.diagonal s * Matrix.diagonal fun i ↦ (s i)⁻¹) := by
          rw [hdiag_inv, Matrix.mul_one]
      _ = (U * Matrix.diagonal s) * Matrix.diagonal (fun i ↦ (s i)⁻¹) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = Q * (R * Matrix.diagonal fun i ↦ (s i)⁻¹) := by rw [hUs, Matrix.mul_assoc]
  refine ⟨hU_eq, ?_⟩
  calc
    Q * Qᵀ * U = Q * (Qᵀ * Q) * (R * Matrix.diagonal fun i ↦ (s i)⁻¹) := by
        rw [hU_eq]; simp only [Matrix.mul_assoc]
    _ = U := by rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one, ← hU_eq]

/-- **Direct left-factor QR bridge**: if `Z = U * diagonal s * Vᵀ`, `Q.IsOrthonormalCols`, and
`U = Q * R`, then `Q * Qᵀ * Z = Z` and `Qᵀ * Z = R * diagonal s * Vᵀ`. -/
theorem proj_and_compressed_eq_of_left_qr {m n q r : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin m) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin r) ℝ} (hZ : Z = U * Matrix.diagonal s * Vᵀ)
    (hQ : Q.IsOrthonormalCols) (hQR : U = Q * R) :
    Q * Qᵀ * Z = Z ∧ Qᵀ * Z = R * Matrix.diagonal s * Vᵀ := by
  have hQZ : Qᵀ * Z = R * Matrix.diagonal s * Vᵀ := by
    calc
      Qᵀ * Z = (Qᵀ * Q) * (R * Matrix.diagonal s * Vᵀ) := by
          rw [hZ, hQR]; simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal s * Vᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul]
  refine ⟨?_, hQZ⟩
  calc
    Q * Qᵀ * Z = Q * (Qᵀ * Z) := Matrix.mul_assoc Q Qᵀ Z
    _ = (Q * R) * Matrix.diagonal s * Vᵀ := by rw [hQZ]; simp only [Matrix.mul_assoc]
    _ = Z := by rw [← hQR, ← hZ]

end Reorthogonalize

/-! ### 4. Domain-Authentic `Fin 2` / `Fin 4` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity and strict separation witness for `WithinOrthonormalDiagTol` on
`Matrix (Fin 2) (Fin 2) ℝ`: `[[1, 1/4], [1/4, 1]]` satisfies `WithinOrthonormalDiagTol (1 / 4)`
while failing exact `IsOrthonormalCols` and failing `WithinOrthonormalDiagTol (1 / 32)`. -/
theorem exists_withinOrthonormalDiagTol_not_isOrthonormalCols_fin_two :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
      WithinOrthonormalDiagTol (1 / 4) U ∧ ¬ U.IsOrthonormalCols ∧
      ¬ WithinOrthonormalDiagTol (1 / 32) U := by
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (1 : ℝ) else (1 : ℝ) / 4
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [withinOrthonormalDiagTol_iff]; intro j
    fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  · rw [Matrix.isOrthonormalCols_iff]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h00
  · rw [withinOrthonormalDiagTol_iff]; intro h
    have h0 := (h 0).2
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h0; norm_num at h0

/-- Negative non-tautology witness: `0 : Matrix (Fin 2) (Fin 2) ℝ` fails
`WithinOrthonormalDiagTol (1 / 2)`. -/
theorem exists_not_withinOrthonormalDiagTol_fin_two :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ, ¬ WithinOrthonormalDiagTol (1 / 2) U := by
  refine ⟨0, ?_⟩; rw [withinOrthonormalDiagTol_iff]; intro h
  have h0 := (h 0).1; simp at h0; norm_num at h0

/-- Positive active witness for `CompactSVD.rightMul` on `Matrix (Fin 2) (Fin 2) ℝ` with strictly
decreasing singular values `6 > 5` and nontrivial left singular vectors (`givensFinTwo`). -/
theorem exists_isCompactSVD_rightMul_fin_two :
    ∃ (D D_C : CompactSVD 2 2 2) (X W : Matrix (Fin 2) (Fin 2) ℝ),
      D.IsCompactSVD X ∧ D_C.IsCompactSVD (D.rightCore W) ∧
      (D.rightMul D_C).IsCompactSVD (X * W) ∧
      StrictAnti (D.rightMul D_C).s ∧ (D.rightMul D_C).U 0 1 ≠ 0 := by
  let D : CompactSVD 2 2 2 := ⟨Matrix.givensFinTwo, ![2, 1], 1⟩
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 5]
  let D_C : CompactSVD 2 2 2 := ⟨1, ![6, 5], 1⟩
  have hD : D.IsCompactSVD D.eval := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨Matrix.isOrthonormalCols_givensFinTwo, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> simp [D], rfl⟩
  have hcore : D.rightCore W = D_C.eval := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, W, D_C]; norm_num
  have hC : D_C.IsCompactSVD (D.rightCore W) := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> simp [D_C], hcore⟩
  have hstrict : StrictAnti (D.rightMul D_C).s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [D_C] at hij ⊢; norm_num
  have hU_ne : (D.rightMul D_C).U 0 1 ≠ 0 := by
    simpa [D, D_C] using Matrix.givensFinTwo_offDiag_ne_zero
  exact ⟨D, D_C, D.eval, W, hD, hC, hD.rightMul hC, hstrict, hU_ne⟩

/-- Negative sharpness witness for `CompactSVD.rightMul` on `Fin 2`: mismatching
`D_C.eval ≠ D.rightCore W` refutes `(D.rightMul D_C).IsCompactSVD (X * W)`. -/
theorem exists_not_isCompactSVD_rightMul_fin_two :
    ∃ (D D_C : CompactSVD 2 2 2) (X W : Matrix (Fin 2) (Fin 2) ℝ),
      D.IsCompactSVD X ∧ D_C.IsCompactSVD D_C.eval ∧
      ¬ (D.rightMul D_C).IsCompactSVD (X * W) := by
  let D : CompactSVD 2 2 2 := ⟨1, ![1, 1], 1⟩
  let D_C : CompactSVD 2 2 2 := ⟨1, ![2, 2], 1⟩
  have hD : D.IsCompactSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> simp [D],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [D]⟩
  have hC : D_C.IsCompactSVD D_C.eval := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> simp [D_C], rfl⟩
  refine ⟨D, D_C, 1, 1, hD, hC, fun hbad ↦ ?_⟩
  rcases (CompactSVD.isCompactSVD_def (D.rightMul D_C) (1 * 1)).mp hbad with ⟨-, -, -, heval⟩
  have h00 := congrFun (congrFun heval 0) 0
  simp [CompactSVD.eval_apply, Fin.sum_univ_two, D, D_C] at h00

/-- Positive active witness for `CompactSVD.incrementalAssemble` on `Fin 4` and `Fin 2` with
simultaneously nonzero `D₁.Uᵀ * D₂.U ≠ 0` and nonzero `orthComplCols D₁.U D₂.U ≠ 0`. -/
theorem exists_isCompactSVD_incrementalAssemble_fin_two :
    ∃ (D₁ D₂ : CompactSVD 4 2 2) (X Y : Matrix (Fin 4) (Fin 2) ℝ)
      (Q : Matrix (Fin 4) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (D_G : CompactSVD 4 4 4),
      D₁.IsCompactSVD X ∧ D₂.IsCompactSVD Y ∧ Q.IsOrthonormalCols ∧
      D₁.Uᵀ * Q = 0 ∧ D₁.Uᵀ * D₂.U ≠ 0 ∧ orthComplCols D₁.U D₂.U ≠ 0 ∧
      orthComplCols D₁.U D₂.U = Q * R ∧
      (D₁.incrementalAssemble D₂ Q D_G).IsCompactSVD (colAppend X Y) := by
  let U₁ : Matrix (Fin 4) (Fin 2) ℝ :=
    (colAppend (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ
  let Q : Matrix (Fin 4) (Fin 2) ℝ :=
    (colAppend (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ
  let U₂ : Matrix (Fin 4) (Fin 2) ℝ := (3 / 5 : ℝ) • U₁ + (4 / 5 : ℝ) • Q
  let R : Matrix (Fin 2) (Fin 2) ℝ := (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hU₁ : U₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    change colAppend (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) *
      (colAppend (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = 1
    rw [colAppend_mul_transpose]; simp
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    change colAppend (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (colAppend (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = 1
    rw [colAppend_mul_transpose]; simp
  have horth : U₁ᵀ * Q = 0 := by
    change colAppend (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) *
      (colAppend (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = 0
    rw [colAppend_def, colAppend_def, Matrix.transpose_submatrix, Matrix.transpose_fromCols,
      Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows]
    simp
  have horthT : Qᵀ * U₁ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose horth
  have hU₂ : U₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simp only [U₂, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.isOrthonormalCols_iff.mp hU₁,
      Matrix.isOrthonormalCols_iff.mp hQ, horth, horthT, smul_zero, add_zero, zero_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let D₁ : CompactSVD 4 2 2 := ⟨U₁, ![2, 1], 1⟩
  let D₂ : CompactSVD 4 2 2 := ⟨U₂, ![5, 5], Matrix.givensFinTwo⟩
  have hD₁ : D₁.IsCompactSVD D₁.eval := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨hU₁, Matrix.isOrthonormalCols_one, fun i ↦ by fin_cases i <;> simp [D₁], rfl⟩
  have hD₂ : D₂.IsCompactSVD D₂.eval := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨hU₂, Matrix.isOrthonormalCols_givensFinTwo,
      fun i ↦ by fin_cases i <;> simp [D₂], rfl⟩
  have hproj_prod : U₁ᵀ * U₂ = (3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [U₂, Matrix.mul_add, Matrix.mul_smul, Matrix.isOrthonormalCols_iff.mp hU₁,
      horth, smul_zero, add_zero]
  have hproj_ne : D₁.Uᵀ * D₂.U ≠ 0 := by
    change U₁ᵀ * U₂ ≠ 0; rw [hproj_prod]; intro h0
    have h00 := congrFun (congrFun h0 0) 0; simp at h00
  have hQR : orthComplCols D₁.U D₂.U = Q * R := by
    change U₂ - U₁ * (U₁ᵀ * U₂) = Q * R
    rw [hproj_prod, Matrix.mul_smul, Matrix.mul_one]; simp [U₂, R]
  have hcompl_ne : orthComplCols D₁.U D₂.U ≠ 0 := by
    rw [hQR]; intro h0
    have hQ0 : R = 0 := by
      simpa only [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul,
        Matrix.mul_zero] using congrArg (Qᵀ * ·) h0
    have h00 := congrFun (congrFun hQ0 0) 0; simp [R] at h00
  let D_G : CompactSVD 4 4 4 := Matrix.canonicalThinSVD (D₁.incrementalCore D₂ R)
  rcases (CompactSVD.isOrderedThinSVD_def D_G (D₁.incrementalCore D₂ R)).mp
      (Matrix.isOrderedThinSVD_canonicalThinSVD (D₁.incrementalCore D₂ R)) with ⟨hDG, -⟩
  exact ⟨D₁, D₂, D₁.eval, D₂.eval, Q, R, D_G, hD₁, hD₂, hQ, horth, hproj_ne, hcompl_ne, hQR,
    hD₁.incrementalAssemble hD₂ hQ horth hQR hDG⟩

/-- Hypothesis-sharpness counterexample for `CompactSVD.IsCompactSVD.incrementalAssemble` on
`Fin 2` / `Fin 4`: omitting cross-orthogonality `D₁.Uᵀ * Q = 0` while keeping all five remaining
hypotheses refutes `(D₁.incrementalAssemble D₂ Q D_G).IsCompactSVD (colAppend X Y)`. -/
theorem exists_not_isCompactSVD_incrementalAssemble_fin_two :
    ∃ (D₁ D₂ : CompactSVD 2 2 2) (X Y : Matrix (Fin 2) (Fin 2) ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (D_G : CompactSVD 4 4 4),
      D₁.IsCompactSVD X ∧ D₂.IsCompactSVD Y ∧ Q.IsOrthonormalCols ∧
      orthComplCols D₁.U D₂.U = Q * R ∧ D_G.IsCompactSVD (D₁.incrementalCore D₂ R) ∧
      ¬ (D₁.incrementalAssemble D₂ Q D_G).IsCompactSVD (colAppend X Y) := by
  let D₁ : CompactSVD 2 2 2 := ⟨1, 0, 1⟩
  let D₂ : CompactSVD 2 2 2 := ⟨1, 0, 1⟩
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 0
  let D_G : CompactSVD 4 4 4 := ⟨1, 0, 1⟩
  have hD₁ : D₁.IsCompactSVD 0 := (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun _ ↦ le_rfl,
      by simp [CompactSVD.eval_def, D₁]⟩
  have hQR : orthComplCols D₁.U D₂.U = Q * R := by simp [orthComplCols_def, D₁, D₂, Q, R]
  have hcore_zero : D₁.incrementalCore D₂ R = 0 := by
    ext i j; simp [CompactSVD.incrementalCore_def, D₁, D₂, R]
  have hDG : D_G.IsCompactSVD (D₁.incrementalCore D₂ R) := by
    rw [CompactSVD.isCompactSVD_def, hcore_zero]
    exact ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun _ ↦ le_rfl,
      by simp [CompactSVD.eval_def, D_G]⟩
  refine ⟨D₁, D₂, 0, 0, Q, R, D_G, hD₁, hD₁, Matrix.isOrthonormalCols_one, hQR, hDG, fun hbad ↦ ?_⟩
  rcases (CompactSVD.isCompactSVD_def _ _).mp hbad with ⟨hU_bad, -, -, -⟩
  have hle : 4 ≤ 2 := hU_bad.le_of_fin
  omega

end Witnesses

end Matrix
