module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Block Golub–Kahan Bidiagonalization and Local Orthogonality Bounds

Algebraic and Frobenius–spectral theory for block-partitioned matrices, conformal block upper
bidiagonal matrices, local loss of orthogonality, and $k$-step block Golub–Kahan bidiagonalization:

1. **Mixed spectral–Frobenius trace bounds and orthogonal projection identity**: Frobenius trace
   Cauchy–Schwarz, bilinear bound `‖(Xᴴ * E * Y).trace‖ ≤ ‖E‖_{2→2} * ‖X‖_F * ‖Y‖_F`, right
   unitary-column Frobenius invariance and contraction, and the orthogonal-projection Frobenius
   error identity `‖A - Q * (Qᴴ * A)‖_F^2 = ‖A‖_F^2 - ‖Qᴴ * A‖_F^2`.
2. **Block-partitioned and block upper bidiagonal matrices**: horizontal block concatenation
   `Matrix.blockCols`, block extraction (`Matrix.blockEntry`, `Matrix.blockCol`,
   `Matrix.firstBlockCols`), conformal block upper bidiagonal predicate and constructor
   (`Matrix.IsBlockUpperBidiag`, `Matrix.blockUpperBidiag`), and block-column Frobenius sums.
3. **Local loss of orthogonality (`Matrix.localOrthLoss`)**: exact distortion bound
   `|‖U_{(k)} B‖_F^2 - ‖B‖_F^2| ≤ 2 * ε_k * ‖B‖_F^2` for any conformal block upper bidiagonal
   matrix `B`, together with `(1 ± 2 * ε_k)` bounds and prefix monotonicity.
4. **$k$-step block Golub–Kahan bidiagonalization (`Matrix.IsBlockGolubKahan`)**: projection
   identity `U_{(k)} B V_{(k+1)}ᵀ = U_{(k)} U_{(k)}ᵀ A`, exact Frobenius error identity
   `‖A - U_{(k)} B V_{(k+1)}ᵀ‖_F^2 = ‖A‖_F^2 - ‖B‖_F^2`, prefix restriction, block Krylov
   subspaces, and `Fin 2` / `Fin 3` witnesses (including ghost loss of global orthogonality with
   zero local loss).

## Main declarations

- `Matrix.abs_trace_mul_le_frobenius`,
  `Matrix.norm_trace_conjTranspose_mul_mul_le`, `Matrix.abs_trace_transpose_mul_mul_le`,
  `Matrix.IsUnitaryCols.frobenius_norm_mul_conjTranspose_right`,
  `Matrix.IsUnitaryCols.opNorm_toEuclideanCLM_le_one`,
  `Matrix.IsUnitaryCols.frobenius_norm_mul_right_le`,
  `Matrix.IsUnitaryCols.frobenius_norm_sq_sub_mul_conjTranspose_mul`,
  `Matrix.IsOrthonormalCols.frobenius_norm_sq_sub_mul_transpose_mul`.
- `Matrix.blockCols`, `Matrix.blockEntry`, `Matrix.blockCol`, `Matrix.firstBlockCols`,
  `Matrix.IsBlockUpperBidiag`, `Matrix.blockUpperBidiag`,
  `Matrix.frobenius_norm_sq_eq_sum_blockCol`, `Matrix.frobenius_norm_sq_blockCols`,
  `Matrix.range_mulVecLin_blockCols`.
- `Matrix.localOrthLoss`, `Matrix.IsBlockUpperBidiag.abs_frobenius_norm_sq_blockCols_mul_sub_le`,
  `Matrix.IsBlockUpperBidiag.exists_frobenius_norm_sq_blockCols_mul_eq`.
- `Matrix.IsBlockGolubKahan`, `Matrix.IsBlockGolubKahan.mul_mul_transpose_eq`,
  `Matrix.IsBlockGolubKahan.frobenius_norm_sq_sub_eq`, `Matrix.IsBlockGolubKahan.prefix`,
  `Matrix.IsBlockGolubKahan.range_pow_mul_le`, `Matrix.IsBlockGolubKahan.range_eq_krylov`,
  `Matrix.exists_localOrthLoss_zero_ghost_fin_three`,
  `Matrix.exists_isBlockGolubKahan_and_not_fin_two`.

## References

* Eric Hallman, *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank Matrix
  Approximation*, arXiv:2101.01247 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix NNReal

namespace Matrix

/-! ### 1. Mixed spectral–Frobenius trace bounds and orthogonal projection identity -/

section FrobeniusTraceAndProjection

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Real specialization of `Matrix.norm_trace_mul_le_frobenius_norm_mul`:
`|(A * B).trace| ≤ ‖A‖_F * ‖B‖_F`. -/
theorem abs_trace_mul_le_frobenius (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  simpa only [Real.norm_eq_abs] using norm_trace_mul_le_frobenius_norm_mul A B

/-- **Bilinear spectral–Frobenius trace bound**:
`‖(Xᴴ * E * Y).trace‖ ≤ ‖E‖_{2 → 2} * ‖X‖_F * ‖Y‖_F`. -/
theorem norm_trace_conjTranspose_mul_mul_le [DecidableEq q] (X : Matrix m p 𝕜) (E : Matrix m q 𝕜)
    (Y : Matrix q p 𝕜) :
    ‖(Xᴴ * E * Y).trace‖ ≤ ‖E.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ * ‖Y‖ := by
  have htr : (Xᴴ * E * Y).trace = ⟪X, E * Y⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_assoc]
  rw [htr]
  calc
    ‖⟪X, E * Y⟫_𝕜‖ ≤ ‖X‖ * ‖E * Y‖ := norm_inner_le_norm X (E * Y)
    _ ≤ ‖X‖ * (‖E.toEuclideanLin.toContinuousLinearMap‖ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_opNorm_mul E Y) (norm_nonneg X)
    _ = ‖E.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ * ‖Y‖ := by ring

/-- Real bilinear spectral–Frobenius trace bound:
`|(Xᵀ * E * Y).trace| ≤ ‖E‖_{2 → 2} * ‖X‖_F * ‖Y‖_F`. -/
theorem abs_trace_transpose_mul_mul_le [DecidableEq q] (X : Matrix m p ℝ) (E : Matrix m q ℝ)
    (Y : Matrix q p ℝ) :
    |(Xᵀ * E * Y).trace| ≤ ‖E.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ * ‖Y‖ := by
  simpa only [Real.norm_eq_abs, conjTranspose_eq_transpose_of_trivial] using
    norm_trace_conjTranspose_mul_mul_le X E Y

/-- **Right unitary-column Frobenius invariance**: if `V.IsUnitaryCols` (`Vᴴ * V = 1`), then
`‖M * Vᴴ‖_F = ‖M‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_mul_conjTranspose_right [DecidableEq n]
    {V : Matrix p n 𝕜} (hV : V.IsUnitaryCols) (M : Matrix m n 𝕜) :
    ‖M * Vᴴ‖ = ‖M‖ := by
  rw [← frobenius_norm_conjTranspose (M * Vᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    hV.frobenius_norm_mul_left, frobenius_norm_conjTranspose]

/-- Any unitary-column matrix `Q` (`Qᴴ * Q = 1`) has Euclidean operator norm at most `1`. -/
theorem IsUnitaryCols.opNorm_toEuclideanCLM_le_one [DecidableEq n] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryCols) :
    ‖Q.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖Q.toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [one_mul, hQ.norm_toEuclideanLin]

/-- **Right unitary-column Frobenius contraction**: if `V.IsUnitaryCols`, then
`‖M * V‖_F ≤ ‖M‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_mul_right_le [DecidableEq n] {V : Matrix q n 𝕜}
    (hV : V.IsUnitaryCols) (M : Matrix m q 𝕜) :
    ‖M * V‖ ≤ ‖M‖ :=
  (frobenius_norm_mul_le_mul_opNorm M V).trans <| by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hV.opNorm_toEuclideanCLM_le_one
      (norm_nonneg M)

/-- Real right orthonormal-column Frobenius contraction: if `V.IsOrthonormalCols`, then
`‖M * V‖_F ≤ ‖M‖_F`. -/
theorem IsOrthonormalCols.frobenius_norm_mul_right_le [DecidableEq n] {V : Matrix q n ℝ}
    (hV : V.IsOrthonormalCols) (M : Matrix m q ℝ) :
    ‖M * V‖ ≤ ‖M‖ := by
  have hVu : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    exact isOrthonormalCols_iff.mp hV
  exact hVu.frobenius_norm_mul_right_le M

/-- **Orthogonal-projection Frobenius error identity**: if `Q.IsUnitaryCols` (`Qᴴ * Q = 1`), then
`‖A - Q * (Qᴴ * A)‖_F^2 = ‖A‖_F^2 - ‖Qᴴ * A‖_F^2`. -/
theorem IsUnitaryCols.frobenius_norm_sq_sub_mul_conjTranspose_mul [DecidableEq p]
    {Q : Matrix m p 𝕜} (hQ : Q.IsUnitaryCols) (A : Matrix m n 𝕜) :
    ‖A - Q * (Qᴴ * A)‖ ^ 2 = ‖A‖ ^ 2 - ‖Qᴴ * A‖ ^ 2 := by
  classical
  have hcol (j : n) :
      ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 =
        ‖WithLp.toLp 2 (fun k : p ↦ (Qᴴ * A) k j)‖ ^ 2 +
          ‖WithLp.toLp 2 (fun i : m ↦ (A - Q * (Qᴴ * A)) i j)‖ ^ 2 := by
    let v : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i : m ↦ A i j)
    have hsplit := hQ.norm_sq_eq_add_norm_sq_sub_proj v
    have h1 : Qᴴ.toEuclideanLin v = WithLp.toLp 2 (fun k : p ↦ (Qᴴ * A) k j) :=
      WithLp.ofLp_injective 2 (funext fun k ↦ by
        simp [v, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply])
    have h2 : v - Q.toEuclideanLin (WithLp.toLp 2 (fun k : p ↦ (Qᴴ * A) k j)) =
        WithLp.toLp 2 (fun i : m ↦ (A - Q * (Qᴴ * A)) i j) :=
      WithLp.ofLp_injective 2 (funext fun i ↦ by
        simp [v, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply])
    rw [h1] at hsplit
    rwa [h2] at hsplit
  have hsum : ‖A‖ ^ 2 = ‖Qᴴ * A‖ ^ 2 + ‖A - Q * (Qᴴ * A)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_col_sq A,
      frobenius_norm_sq_eq_sum_norm_col_sq (Qᴴ * A),
      frobenius_norm_sq_eq_sum_norm_col_sq (A - Q * (Qᴴ * A)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hcol j
  linarith

/-- Real specialization of the orthogonal-projection Frobenius identity: if `Q.IsOrthonormalCols`,
then `‖A - Q * (Qᵀ * A)‖_F^2 = ‖A‖_F^2 - ‖Qᵀ * A‖_F^2`. -/
theorem IsOrthonormalCols.frobenius_norm_sq_sub_mul_transpose_mul [DecidableEq p]
    {Q : Matrix m p ℝ} (hQ : Q.IsOrthonormalCols) (A : Matrix m n ℝ) :
    ‖A - Q * (Qᵀ * A)‖ ^ 2 = ‖A‖ ^ 2 - ‖Qᵀ * A‖ ^ 2 := by
  have hQu : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    exact isOrthonormalCols_iff.mp hQ
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hQu.frobenius_norm_sq_sub_mul_conjTranspose_mul A

end FrobeniusTraceAndProjection

/-! ### 2. Block-partitioned and block upper bidiagonal matrices -/

section BlockPartitions

/-- Horizontal concatenation of row-compatible column blocks
`U i : Matrix (Fin m) (Fin (r i)) R`. -/
def blockCols {m k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) R) :
    Matrix (Fin m) (Σ i : Fin k, Fin (r i)) R :=
  Matrix.of fun row col ↦ U col.1 row col.2

theorem blockCols_def {m k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) R) :
    blockCols U = Matrix.of fun row col ↦ U col.1 row col.2 := rfl

@[simp, grind =]
theorem blockCols_apply {m k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) R) (row : Fin m)
    (col : Σ i : Fin k, Fin (r i)) :
    blockCols U row col = U col.1 row col.2 := rfl

/-- Extraction of the `(i, j)`-block of a block-partitioned matrix. -/
def blockEntry {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ} {R : Type*}
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R)
    (i : Fin k) (j : Fin p) : Matrix (Fin (r i)) (Fin (c j)) R :=
  Matrix.of fun a b ↦ B ⟨i, a⟩ ⟨j, b⟩

theorem blockEntry_def {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ} {R : Type*}
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R)
    (i : Fin k) (j : Fin p) :
    blockEntry B i j = Matrix.of fun a b ↦ B ⟨i, a⟩ ⟨j, b⟩ := rfl

@[simp, grind =]
theorem blockEntry_apply {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ} {R : Type*}
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R)
    (i : Fin k) (j : Fin p) (a : Fin (r i)) (b : Fin (c j)) :
    blockEntry B i j a b = B ⟨i, a⟩ ⟨j, b⟩ := rfl

/-- Extraction of the `j`-th block column of a matrix with block-partitioned columns. -/
def blockCol {α : Type*} {p : ℕ} {c : Fin p → ℕ} {R : Type*}
    (M : Matrix α (Σ j : Fin p, Fin (c j)) R) (j : Fin p) : Matrix α (Fin (c j)) R :=
  Matrix.of fun row b ↦ M row ⟨j, b⟩

theorem blockCol_def {α : Type*} {p : ℕ} {c : Fin p → ℕ} {R : Type*}
    (M : Matrix α (Σ j : Fin p, Fin (c j)) R) (j : Fin p) :
    blockCol M j = Matrix.of fun row b ↦ M row ⟨j, b⟩ := rfl

@[simp, grind =]
theorem blockCol_apply {α : Type*} {p : ℕ} {c : Fin p → ℕ} {R : Type*}
    (M : Matrix α (Σ j : Fin p, Fin (c j)) R) (j : Fin p) (row : α) (b : Fin (c j)) :
    blockCol M j row b = M row ⟨j, b⟩ := rfl

@[simp, grind =]
theorem blockCol_blockCols {m k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) R) (i : Fin k) :
    blockCol (blockCols U) i = U i := by
  ext row a; rfl

/-- Leading `j` block columns of a block-column-partitioned matrix (`j ≤ p`). -/
def firstBlockCols {α : Type*} {p j : ℕ} (hjp : j ≤ p) {c : Fin p → ℕ} {R : Type*}
    (M : Matrix α (Σ i : Fin p, Fin (c i)) R) :
    Matrix α (Σ i : Fin j, Fin (c (Fin.castLE hjp i))) R :=
  Matrix.of fun row col ↦ M row ⟨Fin.castLE hjp col.1, col.2⟩

theorem firstBlockCols_def {α : Type*} {p j : ℕ} (hjp : j ≤ p) {c : Fin p → ℕ} {R : Type*}
    (M : Matrix α (Σ i : Fin p, Fin (c i)) R) :
    firstBlockCols hjp M = Matrix.of fun row col ↦ M row ⟨Fin.castLE hjp col.1, col.2⟩ := rfl

@[simp, grind =]
theorem firstBlockCols_apply {α : Type*} {p j : ℕ} (hjp : j ≤ p) {c : Fin p → ℕ} {R : Type*}
    (M : Matrix α (Σ i : Fin p, Fin (c i)) R) (row : α)
    (col : Σ i : Fin j, Fin (c (Fin.castLE hjp i))) :
    firstBlockCols hjp M row col = M row ⟨Fin.castLE hjp col.1, col.2⟩ := rfl

/-- Left matrix multiplication commutes with `Matrix.firstBlockCols`. -/
theorem mul_firstBlockCols {α β : Type*} [Fintype β] {p j : ℕ} (hjp : j ≤ p) {c : Fin p → ℕ}
    {R : Type*} [NonUnitalNonAssocSemiring R] (A : Matrix α β R)
    (M : Matrix β (Σ i : Fin p, Fin (c i)) R) :
    A * firstBlockCols hjp M = firstBlockCols hjp (A * M) := by
  ext row col; simp [Matrix.mul_apply]

/-- `blockCol (A * M) j = A * blockCol M j`. -/
theorem blockCol_mul {α β : Type*} [Fintype β] {p : ℕ} {c : Fin p → ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (A : Matrix α β R)
    (M : Matrix β (Σ j : Fin p, Fin (c j)) R) (j : Fin p) :
    blockCol (A * M) j = A * blockCol M j := by
  ext row b; simp [Matrix.mul_apply]

/-- Predicate asserting that a block-partitioned matrix `B` is *block upper bidiagonal*:
every block `(i, j)` with `j ≠ i` and `j ≠ i + 1` vanishes. -/
def IsBlockUpperBidiag {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ} {R : Type*} [Zero R]
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R) : Prop :=
  ∀ (i : Fin k) (j : Fin p), (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 →
    blockEntry B i j = 0

theorem isBlockUpperBidiag_def {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ} {R : Type*} [Zero R]
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R) :
    IsBlockUpperBidiag B ↔
      ∀ (i : Fin k) (j : Fin p), (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 →
        blockEntry B i j = 0 := Iff.rfl

@[simp, grind =]
theorem isBlockUpperBidiag_iff {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ} {R : Type*} [Zero R]
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R} :
    IsBlockUpperBidiag B ↔
      ∀ (i : Fin k) (j : Fin p), (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 →
        ∀ a b, B ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp only [isBlockUpperBidiag_def]
  exact forall₃_congr fun _ _ _ ↦ Matrix.ext_iff.symm

/-- Restricting block columns via `firstBlockCols` preserves `Matrix.IsBlockUpperBidiag`. -/
theorem IsBlockUpperBidiag.firstBlockCols {k p j : ℕ} (hjp : j ≤ p) {r : Fin k → ℕ}
    {c : Fin p → ℕ} {R : Type*} [Zero R]
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ q : Fin p, Fin (c q)) R}
    (hB : IsBlockUpperBidiag B) :
    IsBlockUpperBidiag (firstBlockCols hjp B) := by
  intro i q hq; ext a b
  exact congrFun (congrFun (hB i (Fin.castLE hjp q) hq) a) b

/-- Explicit `k × (k + 1)` conformal block upper bidiagonal matrix with diagonal blocks `R_blk`
and superdiagonal blocks `L_blk`. -/
def blockUpperBidiag {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ} {R : Type*} [Zero R]
    (R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) R)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) R) :
    Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) R :=
  Matrix.of fun row col ↦
    if h1 : col.1 = row.1.castSucc then R_blk row.1 row.2 (Fin.cast (congrArg c h1) col.2)
    else if h2 : col.1 = row.1.succ then L_blk row.1 row.2 (Fin.cast (congrArg c h2) col.2)
    else 0

theorem blockUpperBidiag_def {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ} {R : Type*} [Zero R]
    (R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) R)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) R) :
    blockUpperBidiag R_blk L_blk = Matrix.of fun row col ↦
      if h1 : col.1 = row.1.castSucc then R_blk row.1 row.2 (Fin.cast (congrArg c h1) col.2)
      else if h2 : col.1 = row.1.succ then L_blk row.1 row.2 (Fin.cast (congrArg c h2) col.2)
      else 0 := rfl

@[simp, grind =]
theorem blockEntry_blockUpperBidiag_castSucc {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {R : Type*} [Zero R] (R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) R)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) R) (i : Fin k) :
    blockEntry (blockUpperBidiag R_blk L_blk) i i.castSucc = R_blk i := by
  ext a b; simp [blockUpperBidiag]

@[simp, grind =]
theorem blockEntry_blockUpperBidiag_succ {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {R : Type*} [Zero R] (R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) R)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) R) (i : Fin k) :
    blockEntry (blockUpperBidiag R_blk L_blk) i i.succ = L_blk i := by
  ext a b
  have hne : i.succ ≠ i.castSucc := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv
  simp [blockUpperBidiag, hne]

/-- Every `Matrix.blockUpperBidiag R_blk L_blk` is block upper bidiagonal. -/
theorem isBlockUpperBidiag_blockUpperBidiag {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {R : Type*} [Zero R] (R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) R)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) R) :
    IsBlockUpperBidiag (blockUpperBidiag R_blk L_blk) := by
  intro i j hij; ext a b
  have h1 : j ≠ i.castSucc := fun h ↦ hij.1 (by simp [h])
  have h2 : j ≠ i.succ := fun h ↦ hij.2 (by simp [h])
  simp [blockUpperBidiag, h1, h2]

section FrobeniusBlocks

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of a block-column-partitioned matrix as the sum of block-column norms. -/
theorem frobenius_norm_sq_eq_sum_blockCol {α 𝕜 : Type*} [RCLike 𝕜] [Fintype α]
    {p : ℕ} {c : Fin p → ℕ} (M : Matrix α (Σ j : Fin p, Fin (c j)) 𝕜) :
    ‖M‖ ^ 2 = ∑ j : Fin p, ‖blockCol M j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq, Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_norm_sq, Finset.sum_comm]; rfl

/-- Squared Frobenius norm of `blockCols U` as `∑ i, ‖U i‖_F^2`. -/
theorem frobenius_norm_sq_blockCols {m k : ℕ} {r : Fin k → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) 𝕜) :
    ‖blockCols U‖ ^ 2 = ∑ i : Fin k, ‖U i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_blockCol]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [blockCol_blockCols]

/-- Squared Frobenius norm of a block-partitioned matrix as `∑ j, ∑ i, ‖blockEntry B i j‖_F^2`. -/
theorem frobenius_norm_sq_eq_sum_blockEntry {k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ}
    {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) 𝕜) :
    ‖B‖ ^ 2 = ∑ j : Fin p, ∑ i : Fin k, ‖blockEntry B i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq, Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_norm_sq]; rfl

/-- Squared Frobenius norm of `blockUpperBidiag R_blk L_blk` equals the sum of squared Frobenius
norms of its `R_blk` and `L_blk` blocks. -/
theorem frobenius_norm_sq_blockUpperBidiag {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {𝕜 : Type*} [RCLike 𝕜]
    (R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) 𝕜)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) 𝕜) :
    ‖blockUpperBidiag R_blk L_blk‖ ^ 2 =
      (∑ i : Fin k, ‖R_blk i‖ ^ 2) + (∑ i : Fin k, ‖L_blk i‖ ^ 2) := by
  let B := blockUpperBidiag R_blk L_blk
  have hB : IsBlockUpperBidiag B := isBlockUpperBidiag_blockUpperBidiag R_blk L_blk
  rw [frobenius_norm_sq_eq_sum_blockEntry, Finset.sum_comm]
  have hrow (i : Fin k) :
      (∑ j : Fin (k + 1), ‖blockEntry B i j‖ ^ 2) = ‖R_blk i‖ ^ 2 + ‖L_blk i‖ ^ 2 := by
    have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
        j ∉ ({i.castSucc, i.succ} : Finset (Fin (k + 1))) → ‖blockEntry B i j‖ ^ 2 = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 := hB i j ⟨fun hv ↦ hj.1 (Fin.ext hv), fun hv ↦ hj.2 (Fin.ext hv)⟩
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ}) hsub,
      Finset.sum_pair (Fin.castSucc_lt_succ (i := i)).ne]
    simp [B]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hrow i

end FrobeniusBlocks

/-- Block-column multiplication formula for `blockCols U * B` when `B` is block upper bidiagonal. -/
theorem IsBlockUpperBidiag.blockCol_blockCols_mul {m k p : ℕ} {r : Fin k → ℕ} {c : Fin p → ℕ}
    {R : Type*} [CommSemiring R] (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) R)
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) R}
    (hB : IsBlockUpperBidiag B) (j : Fin p) :
    blockCol (blockCols U * B) j =
      if (j : ℕ) = 0 then
        if hk : 0 < k then U ⟨0, hk⟩ * blockEntry B ⟨0, hk⟩ j else 0
      else if hlt : (j : ℕ) < k then
        U ⟨(j : ℕ) - 1, by omega⟩ * blockEntry B ⟨(j : ℕ) - 1, by omega⟩ j +
          U ⟨(j : ℕ), hlt⟩ * blockEntry B ⟨(j : ℕ), hlt⟩ j
      else if heq : (j : ℕ) = k ∧ 0 < k then
        U ⟨k - 1, Nat.sub_one_lt_of_lt heq.2⟩ *
          blockEntry B ⟨k - 1, Nat.sub_one_lt_of_lt heq.2⟩ j
      else 0 := by
  have hsum_all (row : Fin m) (b : Fin (c j)) :
      (blockCols U * B) row ⟨j, b⟩ = ∑ i : Fin k, (U i * blockEntry B i j) row b := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_apply]; rfl
  ext row b
  rw [blockCol_apply, hsum_all]
  split_ifs with h0 hk hlt heq
  · have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ≠ ⟨0, hk⟩ →
        (U i * blockEntry B i j) row b = 0 := fun i _ hi ↦ by
      have hiv : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [hB i j ⟨by omega, by omega⟩, Matrix.mul_zero, Matrix.zero_apply]
    exact Finset.sum_eq_single (⟨0, hk⟩ : Fin k) hsingle (fun h ↦ absurd (Finset.mem_univ _) h)
  · obtain rfl : k = 0 := by omega
    simp
  · let i₁ : Fin k := ⟨(j : ℕ) - 1, by omega⟩
    let i₂ : Fin k := ⟨(j : ℕ), hlt⟩
    have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
    have hsub : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        i ∉ ({i₁, i₂} : Finset (Fin k)) → (U i * blockEntry B i j) row b = 0 := by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hv1 : (i : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hi.1 (Fin.ext h)
      have hv2 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi.2 (Fin.ext h)
      rw [hB i j ⟨by omega, by omega⟩, Matrix.mul_zero, Matrix.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub, Finset.sum_pair hne]
    rfl
  · let i₁ : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt heq.2⟩
    have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ≠ i₁ →
        (U i * blockEntry B i j) row b = 0 := fun i _ hi ↦ by
      have hiv : (i : ℕ) ≠ k - 1 := fun h ↦ hi (Fin.ext h)
      rw [hB i j ⟨by omega, by omega⟩, Matrix.mul_zero, Matrix.zero_apply]
    exact Finset.sum_eq_single i₁ hsingle (fun h ↦ absurd (Finset.mem_univ _) h)
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hB i j ⟨by omega, by omega⟩, Matrix.mul_zero, Matrix.zero_apply]

end BlockPartitions

/-! ### 3. Local loss of orthogonality and block-bidiagonal Frobenius distortion -/

section LocalOrthLoss

/-- The *local loss of orthogonality* `ε_k(U)` of a block-column family
`U = [U_0, ..., U_{k-1}]`: the maximum over `i` of `‖U_iᵀ U_i - I‖_{2→2}` and adjacent blocks
`‖U_iᵀ U_{i+1}‖_{2→2}` (`0` when `k = 0`). -/
noncomputable def localOrthLoss {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) : ℝ :=
  max
    ((Finset.univ.sup fun i : Fin k ↦
        ‖((U i)ᵀ * U i - 1).toEuclideanLin.toContinuousLinearMap‖₊ : ℝ≥0) : ℝ)
    ((Finset.univ.sup fun i : Fin (k - 1) ↦
        ‖((U ⟨i.val, by omega⟩)ᵀ * U ⟨i.val + 1, by omega⟩).toEuclideanLin.toContinuousLinearMap‖₊ :
        ℝ≥0) : ℝ)

theorem localOrthLoss_def {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) :
    localOrthLoss U =
      max
        ((Finset.univ.sup fun i : Fin k ↦
            ‖((U i)ᵀ * U i - 1).toEuclideanLin.toContinuousLinearMap‖₊ : ℝ≥0) : ℝ)
        ((Finset.univ.sup fun i : Fin (k - 1) ↦
            ‖((U ⟨i.val, by omega⟩)ᵀ *
                U ⟨i.val + 1, by omega⟩).toEuclideanLin.toContinuousLinearMap‖₊ :
            ℝ≥0) : ℝ) := rfl

/-- `Matrix.localOrthLoss U` is unconditionally nonnegative. -/
theorem localOrthLoss_nonneg {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) : 0 ≤ localOrthLoss U :=
  le_max_of_le_left (NNReal.coe_nonneg _)

/-- Self-orthogonality error bound for each individual block:
`‖(U i)ᵀ * U i - 1‖_{2 → 2} ≤ localOrthLoss U`. -/
theorem opNorm_transpose_mul_self_sub_one_le_localOrthLoss {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) (i : Fin k) :
    ‖((U i)ᵀ * U i - 1).toEuclideanLin.toContinuousLinearMap‖ ≤ localOrthLoss U := by
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast Finset.le_sup (f := fun i : Fin k ↦
    ‖((U i)ᵀ * U i - 1).toEuclideanLin.toContinuousLinearMap‖₊) (Finset.mem_univ i)

/-- Adjacent-block orthogonality error bound:
`‖(U ⟨i, _⟩)ᵀ * U ⟨i + 1, _⟩‖_{2 → 2} ≤ localOrthLoss U`. -/
theorem opNorm_transpose_mul_succ_le_localOrthLoss {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) (i : Fin (k - 1)) :
    ‖((U ⟨i.val, by omega⟩)ᵀ * U ⟨i.val + 1, by omega⟩).toEuclideanLin.toContinuousLinearMap‖ ≤
      localOrthLoss U := by
  refine le_trans ?_ (le_max_right _ _)
  exact_mod_cast Finset.le_sup (f := fun i : Fin (k - 1) ↦
    ‖((U ⟨i.val, by omega⟩)ᵀ * U ⟨i.val + 1, by omega⟩).toEuclideanLin.toContinuousLinearMap‖₊)
    (Finset.mem_univ i)

/-- Adjacent-block orthogonality error bound in reversed transpose order:
`‖(U ⟨i + 1, _⟩)ᵀ * U ⟨i, _⟩‖_{2 → 2} ≤ localOrthLoss U`. -/
theorem opNorm_transpose_succ_mul_le_localOrthLoss {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) (i : Fin (k - 1)) :
    ‖((U ⟨i.val + 1, by omega⟩)ᵀ * U ⟨i.val, by omega⟩).toEuclideanLin.toContinuousLinearMap‖ ≤
      localOrthLoss U := by
  let A := (U ⟨i.val, by omega⟩)ᵀ * U ⟨i.val + 1, by omega⟩
  have htr : (U ⟨i.val + 1, by omega⟩)ᵀ * U ⟨i.val, by omega⟩ = Aᴴ := by
    simp [A, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  have heq : ‖Aᴴ.toEuclideanLin.toContinuousLinearMap‖ =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
    open scoped Matrix.Norms.L2Operator in exact l2_opNorm_conjTranspose A
  rw [htr, heq]
  exact opNorm_transpose_mul_succ_le_localOrthLoss U i

/-- Monotonicity of `localOrthLoss` under restriction to any prefix `j ≤ k`. -/
theorem localOrthLoss_prefix {m j k : ℕ} (hjk : j ≤ k) {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) :
    localOrthLoss (fun i : Fin j ↦ U (Fin.castLE hjk i)) ≤ localOrthLoss U := by
  let c : ℝ≥0 := ⟨localOrthLoss U, localOrthLoss_nonneg U⟩
  change _ ≤ (c : ℝ)
  refine max_le (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_))
    (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_))
  · change ‖((U (Fin.castLE hjk i))ᵀ * U (Fin.castLE hjk i) -
        1).toEuclideanLin.toContinuousLinearMap‖₊ ≤ c
    rw [← NNReal.coe_le_coe]
    exact opNorm_transpose_mul_self_sub_one_le_localOrthLoss U (Fin.castLE hjk i)
  · change ‖((U ⟨i.val, by omega⟩)ᵀ *
        U ⟨i.val + 1, by omega⟩).toEuclideanLin.toContinuousLinearMap‖₊ ≤ c
    rw [← NNReal.coe_le_coe]
    exact opNorm_transpose_mul_succ_le_localOrthLoss U ⟨i.val, by omega⟩

/-- If `blockCols U` has orthonormal columns, then `localOrthLoss U = 0`. -/
theorem localOrthLoss_eq_zero_of_isOrthonormalCols {m k : ℕ} {r : Fin k → ℕ}
    {U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ}
    (hU : (blockCols U).IsOrthonormalCols) : localOrthLoss U = 0 := by
  have hgram : (blockCols U)ᵀ * blockCols U = 1 := isOrthonormalCols_iff.mp hU
  have hself (i : Fin k) : (U i)ᵀ * U i - 1 = 0 := by
    rw [sub_eq_zero]; ext a b
    have h := congrFun (congrFun hgram ⟨i, a⟩) ⟨i, b⟩
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hadj (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) : (U i₁)ᵀ * U i₂ = 0 := by
    ext a b
    have h := congrFun (congrFun hgram ⟨i₁, a⟩) ⟨i₂, b⟩
    rw [Matrix.one_apply_ne (fun heq ↦ hne (congrArg Sigma.fst heq))] at h
    simpa [Matrix.mul_apply] using h
  refine le_antisymm ?_ (localOrthLoss_nonneg U)
  change max _ _ ≤ ((0 : ℝ≥0) : ℝ)
  refine max_le (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_))
    (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_))
  · rw [hself i, map_zero, map_zero, nnNorm_zero]
  · rw [hadj _ _ (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))),
      map_zero, map_zero, nnNorm_zero]

open scoped Matrix.Norms.Frobenius in
private lemma abs_frobenius_norm_sq_mul_sub_le {m a b : ℕ} (U : Matrix (Fin m) (Fin a) ℝ)
    (X : Matrix (Fin a) (Fin b) ℝ) :
    |‖U * X‖ ^ 2 - ‖X‖ ^ 2| ≤
      ‖(Uᵀ * U - 1).toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ ^ 2 := by
  have h1 : ‖U * X‖ ^ 2 = (Xᵀ * (Uᵀ * U) * X).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ‖X‖ ^ 2 = (Xᵀ * (1 : Matrix (Fin a) (Fin a) ℝ) * X).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
  have hdiff : ‖U * X‖ ^ 2 - ‖X‖ ^ 2 = (Xᵀ * (Uᵀ * U - 1) * X).trace := by
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [hdiff]
  exact (abs_trace_transpose_mul_mul_le X (Uᵀ * U - 1) X).trans_eq (by ring)

open scoped Matrix.Norms.Frobenius in
private lemma abs_frobenius_norm_sq_add_mul_sub_le {m a₁ a₂ b : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (U₁ : Matrix (Fin m) (Fin a₁) ℝ) (U₂ : Matrix (Fin m) (Fin a₂) ℝ)
    (L : Matrix (Fin a₁) (Fin b) ℝ) (R : Matrix (Fin a₂) (Fin b) ℝ)
    (h1 : ‖(U₁ᵀ * U₁ - 1).toEuclideanLin.toContinuousLinearMap‖ ≤ ε)
    (h2 : ‖(U₂ᵀ * U₂ - 1).toEuclideanLin.toContinuousLinearMap‖ ≤ ε)
    (h12 : ‖(U₂ᵀ * U₁).toEuclideanLin.toContinuousLinearMap‖ ≤ ε) :
    |‖U₁ * L + U₂ * R‖ ^ 2 - (‖L‖ ^ 2 + ‖R‖ ^ 2)| ≤ 2 * ε * (‖L‖ ^ 2 + ‖R‖ ^ 2) := by
  have hexp : ‖U₁ * L + U₂ * R‖ ^ 2 =
      ‖U₁ * L‖ ^ 2 + ‖U₂ * R‖ ^ 2 + 2 * (Rᵀ * (U₂ᵀ * U₁) * L).trace := by
    have hid : ⟪U₂ * R, U₁ * L⟫_ℝ = (Rᵀ * (U₂ᵀ * U₁) * L).trace := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [norm_add_sq_real, real_inner_comm, hid]; ring
  have hb1 := (abs_frobenius_norm_sq_mul_sub_le U₁ L).trans
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  have hb2 := (abs_frobenius_norm_sq_mul_sub_le U₂ R).trans
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have hcross : |(Rᵀ * (U₂ᵀ * U₁) * L).trace| ≤ ε * ‖R‖ * ‖L‖ := by
    refine (abs_trace_transpose_mul_mul_le R (U₂ᵀ * U₁) L).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h12 (norm_nonneg R)) (norm_nonneg L)
  have ham : 2 * (ε * ‖R‖ * ‖L‖) ≤ ε * (‖R‖ ^ 2 + ‖L‖ ^ 2) := by
    have hsq : 0 ≤ ε * (‖R‖ - ‖L‖) ^ 2 := mul_nonneg hε (sq_nonneg _)
    nlinarith
  rw [hexp, show (‖U₁ * L‖ ^ 2 + ‖U₂ * R‖ ^ 2 + 2 * (Rᵀ * (U₂ᵀ * U₁) * L).trace) -
      (‖L‖ ^ 2 + ‖R‖ ^ 2) =
      (‖U₁ * L‖ ^ 2 - ‖L‖ ^ 2) + (‖U₂ * R‖ ^ 2 - ‖R‖ ^ 2) +
        2 * (Rᵀ * (U₂ᵀ * U₁) * L).trace by ring]
  have htri :
      |(‖U₁ * L‖ ^ 2 - ‖L‖ ^ 2) + (‖U₂ * R‖ ^ 2 - ‖R‖ ^ 2) +
          2 * (Rᵀ * (U₂ᵀ * U₁) * L).trace| ≤
        |‖U₁ * L‖ ^ 2 - ‖L‖ ^ 2| + |‖U₂ * R‖ ^ 2 - ‖R‖ ^ 2| +
          2 * |(Rᵀ * (U₂ᵀ * U₁) * L).trace| := by
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_of_pos zero_lt_two]
  linarith

private lemma opNorm_transpose_mul_le_localOrthLoss_of_eq_succ {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) {i₁ i₂ : Fin k}
    (hlt : i₁.val + 1 < k) (h12 : i₂ = ⟨i₁.val + 1, hlt⟩) :
    ‖((U i₂)ᵀ * U i₁).toEuclideanLin.toContinuousLinearMap‖ ≤ localOrthLoss U := by
  subst h12
  exact opNorm_transpose_succ_mul_le_localOrthLoss U ⟨i₁.val, by omega⟩

open scoped Matrix.Norms.Frobenius in
/-- **Block-bidiagonal Frobenius distortion under local loss of orthogonality**: for any
block-column family `U` and any conformal block upper bidiagonal matrix `B`,
`|‖U_{(k)} B‖_F^2 - ‖B‖_F^2| ≤ 2 * ε_k(U) * ‖B‖_F^2`. -/
theorem IsBlockUpperBidiag.abs_frobenius_norm_sq_blockCols_mul_sub_le {m k p : ℕ}
    {r : Fin k → ℕ} {c : Fin p → ℕ} (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ)
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) ℝ}
    (hB : IsBlockUpperBidiag B) :
    |‖blockCols U * B‖ ^ 2 - ‖B‖ ^ 2| ≤ 2 * localOrthLoss U * ‖B‖ ^ 2 := by
  let ε := localOrthLoss U
  have hε0 : 0 ≤ ε := localOrthLoss_nonneg U
  rw [frobenius_norm_sq_eq_sum_blockCol (blockCols U * B),
    frobenius_norm_sq_eq_sum_blockEntry B, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hB.blockCol_blockCols_mul U j]
  have hsum_col (j : Fin p) (s : Finset (Fin k))
      (hs : ∀ i : Fin k, i ∉ s → blockEntry B i j = 0) :
      (∑ i : Fin k, ‖blockEntry B i j‖ ^ 2) = ∑ i ∈ s, ‖blockEntry B i j‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by
      rw [hs i his, norm_zero, zero_pow two_ne_zero]).symm
  split_ifs with h0 hk hlt heq
  · rw [hsum_col j {⟨0, hk⟩} fun i hi ↦
        hB i j ⟨fun hv ↦ hi (Finset.mem_singleton.mpr (Fin.ext (hv.symm.trans h0))), by omega⟩,
      Finset.sum_singleton]
    have hbd := abs_frobenius_norm_sq_mul_sub_le (U ⟨0, hk⟩) (blockEntry B ⟨0, hk⟩ j)
    have hle := mul_le_mul_of_nonneg_right
      (opNorm_transpose_mul_self_sub_one_le_localOrthLoss U ⟨0, hk⟩)
      (sq_nonneg ‖blockEntry B ⟨0, hk⟩ j‖)
    nlinarith [sq_nonneg ‖blockEntry B ⟨0, hk⟩ j‖]
  · obtain rfl : k = 0 := by omega
    simp
  · let i₁ : Fin k := ⟨(j : ℕ) - 1, by omega⟩
    let i₂ : Fin k := ⟨(j : ℕ), hlt⟩
    have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
    rw [hsum_col j {i₁, i₂} fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hB i j ⟨fun hv ↦ hi.2 (Fin.ext (by dsimp [i₂]; omega)),
        fun hv ↦ hi.1 (Fin.ext (by dsimp [i₁]; omega))⟩,
      Finset.sum_pair hne]
    exact abs_frobenius_norm_sq_add_mul_sub_le hε0 (U i₁) (U i₂) (blockEntry B i₁ j)
      (blockEntry B i₂ j) (opNorm_transpose_mul_self_sub_one_le_localOrthLoss U i₁)
      (opNorm_transpose_mul_self_sub_one_le_localOrthLoss U i₂)
      (opNorm_transpose_mul_le_localOrthLoss_of_eq_succ U (by dsimp [i₁]; omega)
        (Fin.ext (by dsimp [i₁, i₂]; omega)))
  · let i₁ : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt heq.2⟩
    rw [hsum_col j {i₁} fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi
      exact hB i j ⟨by omega, fun hv ↦ hi (Fin.ext (by dsimp [i₁]; omega))⟩,
      Finset.sum_singleton]
    have hbd := abs_frobenius_norm_sq_mul_sub_le (U i₁) (blockEntry B i₁ j)
    have hle := mul_le_mul_of_nonneg_right
      (opNorm_transpose_mul_self_sub_one_le_localOrthLoss U i₁)
      (sq_nonneg ‖blockEntry B i₁ j‖)
    nlinarith [sq_nonneg ‖blockEntry B i₁ j‖]
  · rw [hsum_col j ∅ fun i _ ↦ hB i j ⟨by omega, by omega⟩, Finset.sum_empty, norm_zero,
      zero_pow two_ne_zero, sub_self, abs_zero, mul_zero]

open scoped Matrix.Norms.Frobenius in
/-- Existential multiplier form of `IsBlockUpperBidiag.abs_frobenius_norm_sq_blockCols_mul_sub_le`:
`∃ θ, |θ| ≤ 2 * ε_k(U) ∧ ‖U_{(k)} B‖_F^2 = (1 + θ) * ‖B‖_F^2`. -/
theorem IsBlockUpperBidiag.exists_frobenius_norm_sq_blockCols_mul_eq {m k p : ℕ}
    {r : Fin k → ℕ} {c : Fin p → ℕ} (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ)
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) ℝ}
    (hB : IsBlockUpperBidiag B) :
    ∃ θ : ℝ, |θ| ≤ 2 * localOrthLoss U ∧ ‖blockCols U * B‖ ^ 2 = (1 + θ) * ‖B‖ ^ 2 := by
  by_cases h0 : ‖B‖ = 0
  · refine ⟨0, by rw [abs_zero]; exact mul_nonneg zero_le_two (localOrthLoss_nonneg U), ?_⟩
    have hBz : B = 0 := norm_eq_zero.mp h0
    simp [hBz]
  · have hpos : 0 < ‖B‖ ^ 2 := sq_pos_of_ne_zero h0
    refine ⟨(‖blockCols U * B‖ ^ 2 - ‖B‖ ^ 2) / ‖B‖ ^ 2, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hB.abs_frobenius_norm_sq_blockCols_mul_sub_le U
    · field_simp [hpos.ne']; ring

open scoped Matrix.Norms.Frobenius in
/-- Lower Frobenius distortion bound: `(1 - 2 * ε_k(U)) * ‖B‖_F^2 ≤ ‖U_{(k)} B‖_F^2`. -/
theorem IsBlockUpperBidiag.one_sub_two_mul_le_frobenius_norm_sq {m k p : ℕ}
    {r : Fin k → ℕ} {c : Fin p → ℕ} (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ)
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) ℝ}
    (hB : IsBlockUpperBidiag B) :
    (1 - 2 * localOrthLoss U) * ‖B‖ ^ 2 ≤ ‖blockCols U * B‖ ^ 2 := by
  have h := (abs_le.mp (hB.abs_frobenius_norm_sq_blockCols_mul_sub_le U)).1
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Upper Frobenius distortion bound: `‖U_{(k)} B‖_F^2 ≤ (1 + 2 * ε_k(U)) * ‖B‖_F^2`. -/
theorem IsBlockUpperBidiag.frobenius_norm_sq_le_one_add_two_mul {m k p : ℕ}
    {r : Fin k → ℕ} {c : Fin p → ℕ} (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ)
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin p, Fin (c j)) ℝ}
    (hB : IsBlockUpperBidiag B) :
    ‖blockCols U * B‖ ^ 2 ≤ (1 + 2 * localOrthLoss U) * ‖B‖ ^ 2 := by
  have h := (abs_le.mp (hB.abs_frobenius_norm_sq_blockCols_mul_sub_le U)).2
  linarith

end LocalOrthLoss

/-! ### 4. $k$-step block Golub–Kahan bidiagonalization -/

section BlockGolubKahan

/-- A *$k$-step block Golub–Kahan bidiagonalization* of `A : Matrix (Fin m) (Fin n) ℝ` starting
from `V₁`: orthonormal left and right block bases `U`, `V` (`V 0 = V₁`), conformal block upper
bidiagonal matrix `B`, and coupled recurrences `A V_{(k)} = U_{(k)} B_{[:, 0:k-1]}` and
`Aᵀ U_{(k)} = V_{(k+1)} Bᵀ`. -/
def IsBlockGolubKahan {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ)
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ)
    (V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ)
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ) : Prop :=
  V ⟨0, Nat.succ_pos k⟩ = V₁ ∧
  (blockCols U).IsOrthonormalCols ∧
  (blockCols V).IsOrthonormalCols ∧
  IsBlockUpperBidiag B ∧
  A * firstBlockCols (Nat.le_succ k) (blockCols V) =
    blockCols U * firstBlockCols (Nat.le_succ k) B ∧
  Aᵀ * blockCols U = blockCols V * Bᵀ

theorem isBlockGolubKahan_def {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ)
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ)
    (V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ)
    (B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ) :
    IsBlockGolubKahan A V₁ U V B ↔
      V ⟨0, Nat.succ_pos k⟩ = V₁ ∧ (blockCols U).IsOrthonormalCols ∧
      (blockCols V).IsOrthonormalCols ∧ IsBlockUpperBidiag B ∧
      A * firstBlockCols (Nat.le_succ k) (blockCols V) =
        blockCols U * firstBlockCols (Nat.le_succ k) B ∧
      Aᵀ * blockCols U = blockCols V * Bᵀ := Iff.rfl

@[simp, grind =]
theorem isBlockGolubKahan_iff {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
    {U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ} :
    IsBlockGolubKahan A V₁ U V B ↔
      V ⟨0, Nat.succ_pos k⟩ = V₁ ∧ (blockCols U).IsOrthonormalCols ∧
      (blockCols V).IsOrthonormalCols ∧ IsBlockUpperBidiag B ∧
      A * firstBlockCols (Nat.le_succ k) (blockCols V) =
        blockCols U * firstBlockCols (Nat.le_succ k) B ∧
      Aᵀ * blockCols U = blockCols V * Bᵀ := Iff.rfl

namespace IsBlockGolubKahan

variable {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
  {A : Matrix (Fin m) (Fin n) ℝ}
  {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
  {U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ}
  {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
  {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ}

/-- Exact-arithmetic projection identity: `U_{(k)} B V_{(k+1)}ᵀ = U_{(k)} (U_{(k)}ᵀ A)`. -/
theorem mul_mul_transpose_eq (h : IsBlockGolubKahan A V₁ U V B) :
    blockCols U * B * (blockCols V)ᵀ = blockCols U * ((blockCols U)ᵀ * A) := by
  have hAtU : (blockCols U)ᵀ * A = B * (blockCols V)ᵀ := by
    have ht := congrArg Matrix.transpose h.2.2.2.2.2
    simpa only [transpose_mul, transpose_transpose] using ht
  rw [Matrix.mul_assoc, hAtU]

open scoped Matrix.Norms.Frobenius in
/-- **Exact-arithmetic block Golub–Kahan Frobenius error formula**:
`‖A - U_{(k)} B V_{(k+1)}ᵀ‖_F^2 = ‖A‖_F^2 - ‖B‖_F^2`. -/
theorem frobenius_norm_sq_sub_eq (h : IsBlockGolubKahan A V₁ U V B) :
    ‖A - blockCols U * B * (blockCols V)ᵀ‖ ^ 2 = ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
  have hproj := h.2.1.frobenius_norm_sq_sub_mul_transpose_mul A
  have hAtU : (blockCols U)ᵀ * A = B * (blockCols V)ᵀ := by
    have ht := congrArg Matrix.transpose h.2.2.2.2.2
    simpa only [transpose_mul, transpose_transpose] using ht
  rw [h.mul_mul_transpose_eq, hproj, hAtU, h.2.2.1.frobenius_norm_mul_transpose_right B]

/-- Prefix restriction of a $k$-step block Golub–Kahan bidiagonalization to any `j ≤ k`. -/
theorem «prefix» {j : ℕ} (h : IsBlockGolubKahan A V₁ U V B) (hjk : j ≤ k) :
    let rj := fun i : Fin j ↦ r (Fin.castLE hjk i)
    let cj := fun i : Fin (j + 1) ↦ c (Fin.castLE (Nat.succ_le_succ hjk) i)
    let Uj : ∀ i : Fin j, Matrix (Fin m) (Fin (rj i)) ℝ := fun i ↦ U (Fin.castLE hjk i)
    let Vj : ∀ i : Fin (j + 1), Matrix (Fin n) (Fin (cj i)) ℝ :=
      fun i ↦ V (Fin.castLE (Nat.succ_le_succ hjk) i)
    let Bj : Matrix (Σ i : Fin j, Fin (rj i)) (Σ q : Fin (j + 1), Fin (cj q)) ℝ :=
      Matrix.of fun row col ↦ B ⟨Fin.castLE hjk row.1, row.2⟩
        ⟨Fin.castLE (Nat.succ_le_succ hjk) col.1, col.2⟩
    IsBlockGolubKahan (k := j) (r := rj) (c := cj) A V₁ Uj Vj Bj := by
  intro rj cj Uj Vj Bj
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOrthonormalCols_iff]; ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    have horth := congrFun (congrFun (isOrthonormalCols_iff.mp h.2.1)
      ⟨Fin.castLE hjk i₁, a₁⟩) ⟨Fin.castLE hjk i₂, a₂⟩
    dsimp only [Uj]
    simp only [Matrix.mul_apply, transpose_apply, blockCols_apply] at horth ⊢
    by_cases h12 : i₁ = i₂
    · subst h12
      have heq1 : (⟨Fin.castLE hjk i₁, a₁⟩ : Σ i : Fin k, Fin (r i)) = ⟨Fin.castLE hjk i₁, a₂⟩ ↔
          a₁ = a₂ := by simp
      have heq2 : (⟨i₁, a₁⟩ : Σ i : Fin j, Fin (rj i)) = ⟨i₁, a₂⟩ ↔ a₁ = a₂ := by simp
      simpa only [Matrix.one_apply, heq1, heq2] using horth
    · have hne1 : (⟨Fin.castLE hjk i₁, a₁⟩ : Σ i : Fin k, Fin (r i)) ≠
          ⟨Fin.castLE hjk i₂, a₂⟩ :=
        fun e ↦ h12 (Fin.ext (congrArg (fun p ↦ (p.1 : ℕ)) e))
      have hne2 : (⟨i₁, a₁⟩ : Σ i : Fin j, Fin (rj i)) ≠ ⟨i₂, a₂⟩ :=
        fun e ↦ h12 (congrArg Sigma.fst e)
      rw [Matrix.one_apply_ne hne1] at horth
      rw [Matrix.one_apply_ne hne2]
      exact horth
  · rw [isOrthonormalCols_iff]; ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    have horth := congrFun (congrFun (isOrthonormalCols_iff.mp h.2.2.1)
      ⟨Fin.castLE (Nat.succ_le_succ hjk) i₁, a₁⟩) ⟨Fin.castLE (Nat.succ_le_succ hjk) i₂, a₂⟩
    dsimp only [Vj]
    simp only [Matrix.mul_apply, transpose_apply, blockCols_apply] at horth ⊢
    by_cases h12 : i₁ = i₂
    · subst h12
      have heq1 : (⟨Fin.castLE (Nat.succ_le_succ hjk) i₁, a₁⟩ : Σ i : Fin (k + 1), Fin (c i)) =
          ⟨Fin.castLE (Nat.succ_le_succ hjk) i₁, a₂⟩ ↔ a₁ = a₂ := by simp
      have heq2 : (⟨i₁, a₁⟩ : Σ i : Fin (j + 1), Fin (cj i)) = ⟨i₁, a₂⟩ ↔ a₁ = a₂ := by simp
      simpa only [Matrix.one_apply, heq1, heq2] using horth
    · have hne1 : (⟨Fin.castLE (Nat.succ_le_succ hjk) i₁, a₁⟩ : Σ i : Fin (k + 1), Fin (c i)) ≠
          ⟨Fin.castLE (Nat.succ_le_succ hjk) i₂, a₂⟩ :=
        fun e ↦ h12 (Fin.ext (congrArg (fun p ↦ (p.1 : ℕ)) e))
      have hne2 : (⟨i₁, a₁⟩ : Σ i : Fin (j + 1), Fin (cj i)) ≠ ⟨i₂, a₂⟩ :=
        fun e ↦ h12 (congrArg Sigma.fst e)
      rw [Matrix.one_apply_ne hne1] at horth
      rw [Matrix.one_apply_ne hne2]
      exact horth
  · intro i q hq; ext a b
    exact congrFun (congrFun (h.2.2.2.1 (Fin.castLE hjk i)
      (Fin.castLE (Nat.succ_le_succ hjk) q) hq) a) b
  · ext row ⟨q, b⟩
    have hcol := congrFun (congrFun h.2.2.2.2.1 row) ⟨Fin.castLE hjk q, b⟩
    simp only [Matrix.mul_apply, firstBlockCols_apply, blockCols_apply, Uj, Vj, Bj,
      of_apply] at hcol ⊢
    change ∑ j_1, A row j_1 * V (Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q)) j_1 b = _
    rw [hcol]
    simp_rw [Fintype.sum_sigma]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (∀ x : Fin j, Fin.castLE hjk x ≠ i) →
        ∑ a : Fin (r i), U i row a *
            B ⟨i, a⟩ ⟨Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q), b⟩ = 0 := by
      intro i _ hi
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : (q : ℕ) ≠ (i : ℕ) ∧ (q : ℕ) ≠ (i : ℕ) + 1 := by
        constructor <;> intro heq
        · exact hi q (Fin.ext (by dsimp; omega))
        · exact hi ⟨(q : ℕ) - 1, by omega⟩ (Fin.ext (by dsimp; omega))
      have hB0 := congrFun (congrFun (h.2.2.2.1 i
        (Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q)) hne) a) b
      simp only [blockEntry_apply, Matrix.zero_apply] at hB0
      rw [hB0, mul_zero]
    have hLHS : (∑ i : Fin k, ∑ a : Fin (r i), U i row a *
          B ⟨i, a⟩ ⟨Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q), b⟩) =
        ∑ i ∈ Finset.univ.image (Fin.castLE hjk), ∑ a : Fin (r i), U i row a *
          B ⟨i, a⟩ ⟨Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q), b⟩ :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        hzero i (Finset.mem_univ i)
          fun x hx ↦ hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)).symm
    have hRHS : (∑ x : Fin j, ∑ a : Fin (rj x), U (Fin.castLE hjk x) row a *
          B ⟨Fin.castLE hjk x, a⟩ ⟨Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q), b⟩) =
        ∑ i ∈ Finset.univ.image (Fin.castLE hjk), ∑ a : Fin (r i), U i row a *
          B ⟨i, a⟩ ⟨Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q), b⟩ :=
      (Finset.sum_image (f := fun i : Fin k ↦ ∑ a : Fin (r i), U i row a *
          B ⟨i, a⟩ ⟨Fin.castLE (Nat.le_succ k) (Fin.castLE hjk q), b⟩)
        (g := Fin.castLE hjk) (fun _ _ _ _ heq ↦ Fin.castLE_inj.mp heq)).symm
    exact hLHS.trans hRHS.symm
  · ext row ⟨q, b⟩
    have hcol := congrFun (congrFun h.2.2.2.2.2 row) ⟨Fin.castLE hjk q, b⟩
    simp only [Matrix.mul_apply, transpose_apply, blockCols_apply, Uj, Vj, Bj, of_apply] at hcol ⊢
    rw [hcol]
    simp_rw [Fintype.sum_sigma]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        (∀ x : Fin (j + 1), Fin.castLE (Nat.succ_le_succ hjk) x ≠ i) →
        ∑ a : Fin (c i), V i row a * B ⟨Fin.castLE hjk q, b⟩ ⟨i, a⟩ = 0 := by
      intro i _ hi
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : (i : ℕ) ≠ (q : ℕ) ∧ (i : ℕ) ≠ (q : ℕ) + 1 := by
        constructor <;> intro heq
        · exact hi q.castSucc (Fin.ext (by dsimp; omega))
        · exact hi q.succ (Fin.ext (by dsimp; omega))
      have hB0 := congrFun (congrFun (h.2.2.2.1 (Fin.castLE hjk q) i hne) b) a
      simp only [blockEntry_apply, Matrix.zero_apply] at hB0
      rw [hB0, mul_zero]
    have hLHS : (∑ i : Fin (k + 1),
          ∑ a : Fin (c i), V i row a * B ⟨Fin.castLE hjk q, b⟩ ⟨i, a⟩) =
        ∑ i ∈ Finset.univ.image (Fin.castLE (Nat.succ_le_succ hjk)),
          ∑ a : Fin (c i), V i row a * B ⟨Fin.castLE hjk q, b⟩ ⟨i, a⟩ :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        hzero i (Finset.mem_univ i)
          fun x hx ↦ hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)).symm
    have hRHS : (∑ x : Fin (j + 1), ∑ a : Fin (cj x),
          V (Fin.castLE (Nat.succ_le_succ hjk) x) row a *
            B ⟨Fin.castLE hjk q, b⟩ ⟨Fin.castLE (Nat.succ_le_succ hjk) x, a⟩) =
        ∑ i ∈ Finset.univ.image (Fin.castLE (Nat.succ_le_succ hjk)),
          ∑ a : Fin (c i), V i row a * B ⟨Fin.castLE hjk q, b⟩ ⟨i, a⟩ :=
      (Finset.sum_image (f := fun i : Fin (k + 1) ↦
          ∑ a : Fin (c i), V i row a * B ⟨Fin.castLE hjk q, b⟩ ⟨i, a⟩)
        (g := Fin.castLE (Nat.succ_le_succ hjk))
        (fun _ _ _ _ heq ↦ Fin.castLE_inj.mp heq)).symm
    exact hLHS.trans hRHS.symm

end IsBlockGolubKahan

end BlockGolubKahan

/-! ### 5. Block Krylov subspaces -/

section BlockKrylov

/-- The block right Krylov subspace `span { col ((Aᵀ * A)^s * V₁) | s ≤ t }`. -/
def blockRightKrylovSubmodule {m n b₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin b₀) ℝ) (t : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ s ≤ t, LinearMap.range (((Aᵀ * A) ^ s * V₁).mulVecLin)

theorem blockRightKrylovSubmodule_def {m n b₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin b₀) ℝ) (t : ℕ) :
    blockRightKrylovSubmodule A V₁ t =
      ⨆ s ≤ t, LinearMap.range (((Aᵀ * A) ^ s * V₁).mulVecLin) := rfl

/-- The block left Krylov subspace `span { col (A * (Aᵀ * A)^s * V₁) | s ≤ t }`. -/
def blockLeftKrylovSubmodule {m n b₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin b₀) ℝ) (t : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  ⨆ s ≤ t, LinearMap.range ((A * (Aᵀ * A) ^ s * V₁).mulVecLin)

theorem blockLeftKrylovSubmodule_def {m n b₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin b₀) ℝ) (t : ℕ) :
    blockLeftKrylovSubmodule A V₁ t =
      ⨆ s ≤ t, LinearMap.range ((A * (Aᵀ * A) ^ s * V₁).mulVecLin) := rfl

private lemma range_mulVecLin_mul_le {α β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    LinearMap.range (M * N).mulVecLin ≤ LinearMap.range M.mulVecLin := by
  rintro _ ⟨x, rfl⟩; exact ⟨N *ᵥ x, by simp [Matrix.mulVec_mulVec]⟩

private lemma range_mulVecLin_mul_eq_of_isUnit {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) {N : Matrix β β ℝ} (hN : IsUnit N) :
    LinearMap.range (M * N).mulVecLin = LinearMap.range M.mulVecLin := by
  refine le_antisymm (range_mulVecLin_mul_le M N) ?_
  rintro _ ⟨x, rfl⟩
  have hdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN
  exact ⟨N⁻¹ *ᵥ x, by simp [mulVec_mulVec, mul_nonsing_inv N hdet]⟩

/-- The column space of `blockCols U` equals the supremum of the column spaces of its blocks. -/
theorem range_mulVecLin_blockCols {m k : ℕ} {r : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ) :
    LinearMap.range (blockCols U).mulVecLin = ⨆ i : Fin k, LinearMap.range (U i).mulVecLin := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    have hsum : (blockCols U) *ᵥ x = ∑ i : Fin k, (U i) *ᵥ (fun a ↦ x ⟨i, a⟩) := by
      ext row; simp [mulVec, dotProduct, Fintype.sum_sigma]
    rw [coe_mulVecLin, hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨fun a ↦ x ⟨i, a⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    let x : (Σ j : Fin k, Fin (r j)) → ℝ :=
      fun ⟨j, a⟩ ↦ if h : j = i then y (Fin.cast (congrArg r h) a) else 0
    refine ⟨x, ?_⟩
    ext row; simp only [mulVecLin_apply, mulVec, dotProduct, blockCols_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun a _ ↦ by simp [x, hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [x]

private lemma blockEntry_step_relations {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
    {U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ}
    (h : IsBlockGolubKahan A V₁ U V B) :
    (∀ i : Fin k, A * V i.castSucc =
      (if (i : ℕ) = 0 then 0
        else U ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩ *
          blockEntry B ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩ i.castSucc) +
        U i * blockEntry B i i.castSucc) ∧
    (∀ i : Fin k, Aᵀ * U i =
      V i.castSucc * (blockEntry B i i.castSucc)ᵀ + V i.succ * (blockEntry B i i.succ)ᵀ) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hcol := congrArg (fun M ↦ blockCol M i) h.2.2.2.2.1
    rw [mul_firstBlockCols (Nat.le_succ k) A (blockCols V)] at hcol
    have hLhs : blockCol (firstBlockCols (Nat.le_succ k) (A * blockCols V)) i =
        A * V i.castSucc := by ext row b; rfl
    have hRhs :=
      (IsBlockUpperBidiag.firstBlockCols (Nat.le_succ k) h.2.2.2.1).blockCol_blockCols_mul U i
    rw [hLhs, hRhs] at hcol
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hlt_i : (i : ℕ) < k := i.isLt
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, hk, ↓reduceIte, ↓reduceDIte, zero_add] at hcol ⊢
      have hi0 : (⟨0, hk⟩ : Fin k) = i := Fin.ext h0.symm
      subst hi0
      ext row b; exact congrFun (congrFun hcol row) b
    · simp only [h0, hlt_i, ↓reduceIte, ↓reduceDIte] at hcol ⊢
      ext row b; exact congrFun (congrFun hcol row) b
  · have hcol := congrArg (fun M ↦ blockCol M i) h.2.2.2.2.2
    rw [blockCol_mul, blockCol_blockCols] at hcol
    rw [hcol]
    ext row b
    rw [blockCol_apply, Matrix.mul_apply, Fintype.sum_sigma, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp_rw [blockCols_apply]
    have hsub : ∀ q ∈ (Finset.univ : Finset (Fin (k + 1))),
        q ∉ ({i.castSucc, i.succ} : Finset (Fin (k + 1))) →
        (∑ a : Fin (c q), V q row a * Bᵀ ⟨q, a⟩ ⟨i, b⟩) = 0 := by
      intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hB0 := congrFun (congrFun (h.2.2.2.1 i q
        ⟨fun hv ↦ hq.1 (Fin.ext hv), fun hv ↦ hq.2 (Fin.ext hv)⟩) b) a
      simp only [blockEntry_apply, Matrix.zero_apply] at hB0
      simp [hB0]
    rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ}) hsub,
      Finset.sum_pair (Fin.castSucc_lt_succ (i := i)).ne]
    rfl

/-- **Forward Krylov containment**: in any $k$-step block Golub–Kahan bidiagonalization,
`(Aᵀ * A)^t * V₁` maps into `span(V₀, ..., V_t)` for `t ≤ k`, and
`A * (Aᵀ * A)^t * V₁` maps into `span(U₀, ..., U_t)` for `t < k`. -/
theorem IsBlockGolubKahan.range_pow_mul_le {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
    {U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {B : Matrix (Σ i : Fin k, Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ}
    (h : IsBlockGolubKahan A V₁ U V B) :
    (∀ t (ht : t ≤ k), LinearMap.range (((Aᵀ * A) ^ t * V₁).mulVecLin) ≤
      ⨆ j : Fin (t + 1),
        LinearMap.range (V (Fin.castLE (Nat.succ_le_succ ht) j)).mulVecLin) ∧
    (∀ t (ht : t < k), LinearMap.range ((A * (Aᵀ * A) ^ t * V₁).mulVecLin) ≤
      ⨆ i : Fin (t + 1), LinearMap.range (U (Fin.castLE ht i)).mulVecLin) := by
  obtain ⟨hAV, hAtU⟩ := blockEntry_step_relations h
  have hrec : ∀ t : ℕ,
      (∀ ht : t ≤ k, LinearMap.range (((Aᵀ * A) ^ t * V₁).mulVecLin) ≤
        ⨆ j : Fin (t + 1),
          LinearMap.range (V (Fin.castLE (Nat.succ_le_succ ht) j)).mulVecLin) ∧
      (∀ ht : t < k, LinearMap.range ((A * (Aᵀ * A) ^ t * V₁).mulVecLin) ≤
        ⨆ i : Fin (t + 1), LinearMap.range (U (Fin.castLE ht i)).mulVecLin) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · rw [pow_zero, Matrix.one_mul, ← h.1]
        exact le_iSup
          (fun j : Fin 1 ↦ LinearMap.range (V (Fin.castLE (Nat.succ_le_succ ht) j)).mulVecLin) 0
      · rw [pow_zero, Matrix.mul_one, ← h.1]
        have hA0 := hAV ⟨0, ht⟩
        simp only [↓reduceIte, zero_add] at hA0
        have hsub : LinearMap.range (A * V (⟨0, ht⟩ : Fin k).castSucc).mulVecLin ≤
            LinearMap.range (U ⟨0, ht⟩).mulVecLin := by
          rw [hA0]; exact range_mulVecLin_mul_le _ _
        exact hsub.trans
          (le_iSup (fun i : Fin 1 ↦ LinearMap.range (U (Fin.castLE ht i)).mulVecLin) 0)
    | succ t ih =>
      have hleft : ∀ ht : t + 1 ≤ k,
          LinearMap.range (((Aᵀ * A) ^ (t + 1) * V₁).mulVecLin) ≤
            ⨆ j : Fin (t + 2),
              LinearMap.range (V (Fin.castLE (Nat.succ_le_succ ht) j)).mulVecLin := fun ht ↦ by
        have hlt : t < k := by omega
        have ihU := ih.2 hlt
        rintro _ ⟨x, rfl⟩
        have hmul : ((Aᵀ * A) ^ (t + 1) * V₁) *ᵥ x =
            Aᵀ *ᵥ ((A * (Aᵀ * A) ^ t * V₁) *ᵥ x) := by
          simp only [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
        rw [coe_mulVecLin, hmul]
        have hmem : (A * (Aᵀ * A) ^ t * V₁) *ᵥ x ∈
            ⨆ i : Fin (t + 1), LinearMap.range (U (Fin.castLE hlt i)).mulVecLin :=
          ihU ⟨x, rfl⟩
        have hmap : Aᵀ.mulVecLin ((A * (Aᵀ * A) ^ t * V₁) *ᵥ x) ∈
            Submodule.map Aᵀ.mulVecLin
              (⨆ i : Fin (t + 1), LinearMap.range (U (Fin.castLE hlt i)).mulVecLin) :=
          Submodule.mem_map_of_mem hmem
        have hle : Submodule.map Aᵀ.mulVecLin
            (⨆ i : Fin (t + 1), LinearMap.range (U (Fin.castLE hlt i)).mulVecLin) ≤
            ⨆ j : Fin (t + 2),
              LinearMap.range (V (Fin.castLE (Nat.succ_le_succ ht) j)).mulVecLin := by
          rw [Submodule.map_iSup]; refine iSup_le fun i ↦ ?_
          rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
          simp only [coe_mulVecLin, mulVec_mulVec]
          rw [hAtU (Fin.castLE hlt i), add_mulVec]
          refine Submodule.add_mem _ ?_ ?_
          · have h1 := range_mulVecLin_mul_le (V (Fin.castLE hlt i).castSucc)
                (blockEntry B (Fin.castLE hlt i) (Fin.castLE hlt i).castSucc)ᵀ ⟨y, rfl⟩
            exact Submodule.mem_iSup_of_mem i.castSucc h1
          · have h2 := range_mulVecLin_mul_le (V (Fin.castLE hlt i).succ)
                (blockEntry B (Fin.castLE hlt i) (Fin.castLE hlt i).succ)ᵀ ⟨y, rfl⟩
            exact Submodule.mem_iSup_of_mem i.succ h2
        exact hle hmap
      refine ⟨hleft, fun ht ↦ ?_⟩
      have ihV := hleft (by omega)
      rintro _ ⟨x, rfl⟩
      have hmul : (A * (Aᵀ * A) ^ (t + 1) * V₁) *ᵥ x =
          A *ᵥ (((Aᵀ * A) ^ (t + 1) * V₁) *ᵥ x) := by
        rw [Matrix.mul_assoc A, ← mulVec_mulVec]
      rw [coe_mulVecLin, hmul]
      have hmem : ((Aᵀ * A) ^ (t + 1) * V₁) *ᵥ x ∈
          ⨆ j : Fin (t + 2),
            LinearMap.range
              (V (Fin.castLE (Nat.succ_le_succ (by omega : t + 1 ≤ k)) j)).mulVecLin :=
        ihV ⟨x, rfl⟩
      have hmap : A.mulVecLin (((Aᵀ * A) ^ (t + 1) * V₁) *ᵥ x) ∈
          Submodule.map A.mulVecLin
            (⨆ j : Fin (t + 2),
              LinearMap.range
                (V (Fin.castLE (Nat.succ_le_succ (by omega : t + 1 ≤ k)) j)).mulVecLin) :=
        Submodule.mem_map_of_mem hmem
      have hle : Submodule.map A.mulVecLin
          (⨆ j : Fin (t + 2),
            LinearMap.range
              (V (Fin.castLE (Nat.succ_le_succ (by omega : t + 1 ≤ k)) j)).mulVecLin) ≤
          ⨆ i : Fin (t + 2), LinearMap.range (U (Fin.castLE ht i)).mulVecLin := by
        rw [Submodule.map_iSup]; refine iSup_le fun j ↦ ?_
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        simp only [coe_mulVecLin, mulVec_mulVec]
        let jf : Fin k := Fin.castLE (by omega) j
        have hAj := hAV jf
        have hcast : jf.castSucc =
            Fin.castLE (Nat.succ_le_succ (by omega : t + 1 ≤ k)) j := Fin.ext rfl
        rw [hcast] at hAj
        rw [hAj, add_mulVec]
        refine Submodule.add_mem _ ?_ ?_
        · split_ifs with hj0
          · simp
          · have h1 := range_mulVecLin_mul_le (U ⟨(jf : ℕ) - 1, Nat.sub_lt_of_lt jf.isLt⟩)
                (blockEntry B ⟨(jf : ℕ) - 1, Nat.sub_lt_of_lt jf.isLt⟩ (Fin.castLE _ j)) ⟨y, rfl⟩
            have heq_idx : (⟨(jf : ℕ) - 1, Nat.sub_lt_of_lt jf.isLt⟩ : Fin k) =
                Fin.castLE ht ⟨(j : ℕ) - 1, by omega⟩ := Fin.ext (by simp [jf])
            rw [heq_idx] at h1
            exact Submodule.mem_iSup_of_mem ⟨(j : ℕ) - 1, by omega⟩ h1
        · have h2 : LinearMap.range (U (Fin.castLE ht j) *
              blockEntry B (Fin.castLE ht j)
                (Fin.castLE (Nat.succ_le_succ (by omega : t + 1 ≤ k)) j)).mulVecLin ≤
              LinearMap.range (U (Fin.castLE ht j)).mulVecLin :=
            range_mulVecLin_mul_le _ _
          exact Submodule.mem_iSup_of_mem j (h2 ⟨y, rfl⟩)
      exact hle hmap
  exact ⟨fun t ht ↦ (hrec t).1 ht, fun t ht ↦ (hrec t).2 ht⟩

/-- **Exact Krylov span equality under full-rank blocks**: when `r i = b`, `c j = b`, and every
diagonal block `B_{[i, i]}` and superdiagonal block `B_{[i, i+1]}` is invertible, the column
space of `U_{(k)}` (`k > 0`) equals `blockLeftKrylovSubmodule A V₁ (k - 1)` and the column
space of `V_{(k+1)}` equals `blockRightKrylovSubmodule A V₁ k`. -/
theorem IsBlockGolubKahan.range_eq_krylov {m n k b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {V₁ : Matrix (Fin n) (Fin b) ℝ}
    {U : ∀ _ : Fin k, Matrix (Fin m) (Fin b) ℝ}
    {V : ∀ _ : Fin (k + 1), Matrix (Fin n) (Fin b) ℝ}
    {B : Matrix (Σ _ : Fin k, Fin b) (Σ _ : Fin (k + 1), Fin b) ℝ}
    (h : IsBlockGolubKahan A V₁ U V B)
    (hR : ∀ i : Fin k, IsUnit (blockEntry B i i.castSucc))
    (hL : ∀ i : Fin k, IsUnit (blockEntry B i i.succ)) :
    LinearMap.range (blockCols V).mulVecLin = blockRightKrylovSubmodule A V₁ k ∧
      (0 < k →
        LinearMap.range (blockCols U).mulVecLin = blockLeftKrylovSubmodule A V₁ (k - 1)) := by
  classical
  obtain ⟨hAV, hAtU⟩ := blockEntry_step_relations h
  have hfwd := h.range_pow_mul_le
  have hrev : ∀ t : ℕ,
      (∀ ht : t ≤ k, LinearMap.range (V ⟨t, Nat.lt_succ_of_le ht⟩).mulVecLin ≤
        blockRightKrylovSubmodule A V₁ t) ∧
      (∀ ht : t < k, LinearMap.range (U ⟨t, ht⟩).mulVecLin ≤
        blockLeftKrylovSubmodule A V₁ t) := by
    intro t
    induction t with
    | zero =>
      have hV0 : ∀ ht : 0 ≤ k, LinearMap.range (V ⟨0, Nat.lt_succ_of_le ht⟩).mulVecLin ≤
          blockRightKrylovSubmodule A V₁ 0 := fun ht ↦ by
        have hVeq : V ⟨0, Nat.lt_succ_of_le ht⟩ = (Aᵀ * A) ^ 0 * V₁ := by
          rw [pow_zero, Matrix.one_mul, ← h.1]
        rw [hVeq, blockRightKrylovSubmodule]
        exact le_iSup₂ (f := fun s (_ : s ≤ 0) ↦ LinearMap.range (((Aᵀ * A) ^ s * V₁).mulVecLin))
          0 le_rfl
      refine ⟨hV0, fun ht ↦ ?_⟩
      have hA0 := hAV ⟨0, ht⟩
      simp only [↓reduceIte, zero_add] at hA0
      have hAV0 : A * (Aᵀ * A) ^ 0 * V₁ =
          U ⟨0, ht⟩ * blockEntry B ⟨0, ht⟩ (⟨0, ht⟩ : Fin k).castSucc := by
        rw [pow_zero, Matrix.mul_one, ← h.1]; exact hA0
      rw [← range_mulVecLin_mul_eq_of_isUnit (U ⟨0, ht⟩) (hR ⟨0, ht⟩), ← hAV0,
        blockLeftKrylovSubmodule]
      exact le_iSup₂ (f := fun s (_ : s ≤ 0) ↦ LinearMap.range ((A * (Aᵀ * A) ^ s * V₁).mulVecLin))
        0 le_rfl
    | succ t ih =>
      have hVsucc : ∀ ht : t + 1 ≤ k,
          LinearMap.range (V ⟨t + 1, Nat.lt_succ_of_le ht⟩).mulVecLin ≤
            blockRightKrylovSubmodule A V₁ (t + 1) := fun ht ↦ by
        have hlt : t < k := by omega
        have ihV := ih.1 (by omega)
        have ihU := ih.2 hlt
        let tf : Fin k := ⟨t, hlt⟩
        have hAt := hAtU tf
        have hLdet : IsUnit (blockEntry B tf tf.succ)ᵀ.det := by
          rw [det_transpose, ← isUnit_iff_isUnit_det]; exact hL tf
        have hLtUnit : IsUnit (blockEntry B tf tf.succ)ᵀ :=
          (isUnit_iff_isUnit_det _).mpr hLdet
        rw [show (⟨t + 1, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = tf.succ from rfl,
          ← range_mulVecLin_mul_eq_of_isUnit (V tf.succ) hLtUnit]
        rintro _ ⟨x, rfl⟩
        have heq : (V tf.succ * (blockEntry B tf tf.succ)ᵀ) *ᵥ x =
            Aᵀ *ᵥ (U tf *ᵥ x) - (V tf.castSucc * (blockEntry B tf tf.castSucc)ᵀ) *ᵥ x := by
          have := congrArg (· *ᵥ x) hAt
          rw [add_mulVec, ← mulVec_mulVec (M := Aᵀ) (N := U tf) x] at this
          exact eq_sub_of_add_eq' this.symm
        rw [coe_mulVecLin, heq]
        refine Submodule.sub_mem _ ?_ ?_
        · have hUx : U tf *ᵥ x ∈ blockLeftKrylovSubmodule A V₁ t := ihU ⟨x, rfl⟩
          have hmap : Aᵀ.mulVecLin (U tf *ᵥ x) ∈
              Submodule.map Aᵀ.mulVecLin (blockLeftKrylovSubmodule A V₁ t) :=
            Submodule.mem_map_of_mem hUx
          have hle : Submodule.map Aᵀ.mulVecLin (blockLeftKrylovSubmodule A V₁ t) ≤
              blockRightKrylovSubmodule A V₁ (t + 1) := by
            rw [blockLeftKrylovSubmodule, Submodule.map_iSup]; refine iSup_le fun s ↦ ?_
            rw [Submodule.map_iSup]; refine iSup_le fun hs ↦ ?_
            rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
            simp only [coe_mulVecLin, mulVec_mulVec]
            rw [show Aᵀ * (A * (Aᵀ * A) ^ s * V₁) =
              (Aᵀ * A) ^ (s + 1) * V₁ by rw [pow_succ']; simp [Matrix.mul_assoc]]
            exact Submodule.mem_iSup_of_mem (s + 1)
              (Submodule.mem_iSup_of_mem (by omega) ⟨y, rfl⟩)
          exact hle hmap
        · have hVx := range_mulVecLin_mul_le (V tf.castSucc)
              (blockEntry B tf tf.castSucc)ᵀ ⟨x, rfl⟩
          have hmono : blockRightKrylovSubmodule A V₁ t ≤
              blockRightKrylovSubmodule A V₁ (t + 1) :=
            iSup₂_mono' fun s hs ↦ ⟨s, by omega, le_rfl⟩
          exact hmono (ihV hVx)
      refine ⟨hVsucc, fun ht ↦ ?_⟩
      have hVs := hVsucc (by omega)
      have ihU := ih.2 (by omega)
      let tf : Fin k := ⟨t + 1, ht⟩
      have hAt := hAV tf
      have hAt' : A * V tf.castSucc =
          U ⟨t, by omega⟩ * blockEntry B ⟨t, by omega⟩ tf.castSucc +
            U tf * blockEntry B tf tf.castSucc := by
        simpa only [tf, Fin.val_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel] using hAt
      rw [← range_mulVecLin_mul_eq_of_isUnit (U tf) (hR tf)]
      rintro _ ⟨x, rfl⟩
      have heq : (U tf * blockEntry B tf tf.castSucc) *ᵥ x =
          A *ᵥ (V tf.castSucc *ᵥ x) -
            (U ⟨t, by omega⟩ * blockEntry B ⟨t, by omega⟩ tf.castSucc) *ᵥ x := by
        have := congrArg (· *ᵥ x) hAt'
        rw [add_mulVec, ← mulVec_mulVec (M := A) (N := V tf.castSucc) x] at this
        exact eq_sub_of_add_eq' this.symm
      rw [coe_mulVecLin, heq]
      refine Submodule.sub_mem _ ?_ ?_
      · have hVx : V tf.castSucc *ᵥ x ∈ blockRightKrylovSubmodule A V₁ (t + 1) := hVs ⟨x, rfl⟩
        have hmap : A.mulVecLin (V tf.castSucc *ᵥ x) ∈
            Submodule.map A.mulVecLin (blockRightKrylovSubmodule A V₁ (t + 1)) :=
          Submodule.mem_map_of_mem hVx
        have hle : Submodule.map A.mulVecLin (blockRightKrylovSubmodule A V₁ (t + 1)) ≤
            blockLeftKrylovSubmodule A V₁ (t + 1) := by
          rw [blockRightKrylovSubmodule, Submodule.map_iSup]; refine iSup_le fun s ↦ ?_
          rw [Submodule.map_iSup]; refine iSup_le fun hs ↦ ?_
          rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
          simp only [coe_mulVecLin, mulVec_mulVec]
          rw [show A * ((Aᵀ * A) ^ s * V₁) =
            A * (Aᵀ * A) ^ s * V₁ by simp [Matrix.mul_assoc]]
          exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨y, rfl⟩)
        exact hle hmap
      · have hUx := range_mulVecLin_mul_le (U ⟨t, by omega⟩)
            (blockEntry B ⟨t, by omega⟩ tf.castSucc) ⟨x, rfl⟩
        have hmono : blockLeftKrylovSubmodule A V₁ t ≤
            blockLeftKrylovSubmodule A V₁ (t + 1) :=
          iSup₂_mono' fun s hs ↦ ⟨s, by omega, le_rfl⟩
        exact hmono (ihU hUx)
  refine ⟨le_antisymm ?_ ?_, fun hk ↦ le_antisymm ?_ ?_⟩
  · rw [range_mulVecLin_blockCols]
    refine iSup_le fun j ↦ (hrev j.val).1 (Nat.lt_succ_iff.mp j.isLt) |>.trans ?_
    exact iSup₂_mono' fun s hs ↦ ⟨s, hs.trans (Nat.lt_succ_iff.mp j.isLt), le_rfl⟩
  · rw [range_mulVecLin_blockCols, blockRightKrylovSubmodule]
    refine iSup_le fun s ↦ iSup_le fun hs ↦ (hfwd.1 s hs).trans ?_
    exact iSup_le fun j ↦ le_iSup (fun i : Fin (k + 1) ↦ LinearMap.range (V i).mulVecLin) _
  · rw [range_mulVecLin_blockCols]
    refine iSup_le fun i ↦ (hrev i.val).2 i.isLt |>.trans ?_
    exact iSup₂_mono' fun s hs ↦ ⟨s, hs.trans (Nat.le_sub_one_of_lt i.isLt), le_rfl⟩
  · rw [range_mulVecLin_blockCols, blockLeftKrylovSubmodule]
    refine iSup_le fun s ↦ iSup_le fun hs ↦ (hfwd.2 s (by omega)).trans ?_
    exact iSup_le fun i ↦ le_iSup (fun q : Fin k ↦ LinearMap.range (U q).mulVecLin) _

end BlockKrylov

/-! ### 6. Low-dimensional non-vacuity and ghost-orthogonality witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Ghost orthogonality witness on `Fin 3`: taking `U₀ = e₀`, `U₁ = e₁`, and `U₂ = e₀` yields
zero local loss of orthogonality (`localOrthLoss U = 0`) even though `U₀ᵀ * U₂ = 1 ≠ 0` and
`(blockCols U)ᵀ * blockCols U ≠ 1`. -/
theorem exists_localOrthLoss_zero_ghost_fin_three :
    ∃ (U : ∀ _ : Fin 3, Matrix (Fin 3) (Fin 1) ℝ),
      localOrthLoss U = 0 ∧ ¬ (blockCols U).IsOrthonormalCols := by
  let U : ∀ _ : Fin 3, Matrix (Fin 3) (Fin 1) ℝ := fun i ↦
    Matrix.of fun row _ ↦ if (i : ℕ) = 1 then (if row = 1 then 1 else 0)
      else (if row = 0 then 1 else 0)
  have hself (i : Fin 3) : (U i)ᵀ * U i - 1 = 0 := by
    rw [sub_eq_zero]; ext a b; fin_cases a; fin_cases b; fin_cases i <;>
      simp [U, Matrix.mul_apply]
  have hadj (i : Fin 2) : (U ⟨i.val, by omega⟩)ᵀ * U ⟨i.val + 1, by omega⟩ = 0 := by
    ext a b; fin_cases a; fin_cases b; fin_cases i <;>
      simp [U, Matrix.mul_apply]
  refine ⟨U, ?_, fun h ↦ ?_⟩
  · simp [localOrthLoss_def, hself, hadj]
  · have h02 := congrFun (congrFun (isOrthonormalCols_iff.mp h) ⟨0, 0⟩) ⟨2, 0⟩
    simp [U, Matrix.mul_apply] at h02

/-- Nontrivial `2 × 2` positive and negative witnesses for `Matrix.IsBlockGolubKahan`. -/
theorem exists_isBlockGolubKahan_and_not_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 3]]
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 1 else 0
    (∃ (U : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ) (V : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (B : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ),
      IsBlockGolubKahan A V₁ U V B ∧ ‖A - blockCols U * B * (blockCols V)ᵀ‖ ^ 2 = 9 ∧
        ‖A‖ ^ 2 - ‖B‖ ^ 2 = 9) ∧
    (∃ (U : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ) (V : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (B : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ),
      ¬ IsBlockGolubKahan A V₁ U V B) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 3]]
  let e0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 1 else 0
  let e1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 1 then 1 else 0
  let U : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ e0
  let V : ∀ j : Fin 2, Matrix (Fin 2) (Fin 1) ℝ := fun j ↦ if j = 0 then e0 else e1
  let Rblk : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Lblk : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let B : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    blockUpperBidiag (fun _ ↦ Rblk) (fun _ ↦ Lblk)
  have hGK : IsBlockGolubKahan A e0 U V B := by
    refine ⟨rfl, ?_, ?_, isBlockUpperBidiag_blockUpperBidiag _ _, ?_, ?_⟩
    · rw [isOrthonormalCols_iff]; ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i; fin_cases j; fin_cases a; fin_cases b
      simp [U, e0, Matrix.mul_apply]
    · rw [isOrthonormalCols_iff]; ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [V, e0, e1, Matrix.mul_apply]
    · ext row ⟨q, b⟩; fin_cases row <;> fin_cases q <;> fin_cases b <;>
        simp [A, U, V, B, Rblk, Lblk, e0, e1, Matrix.mul_apply, Fintype.sum_sigma,
          blockUpperBidiag]
    · ext row ⟨q, b⟩; fin_cases row <;> fin_cases q <;> fin_cases b <;>
        simp [A, U, V, B, Rblk, Lblk, e0, e1, Matrix.mul_apply, Fintype.sum_sigma,
          blockUpperBidiag]
  have hB2 : ‖B‖ ^ 2 = 5 := by
    rw [frobenius_norm_sq_blockUpperBidiag]
    simp [Rblk, Lblk]; norm_num
  have hA2 : ‖A‖ ^ 2 = 14 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]; norm_num
  refine ⟨⟨U, V, B, hGK, ?_, by linarith⟩, ⟨fun _ ↦ 0, V, B, fun h ↦ ?_⟩⟩
  · rw [hGK.frobenius_norm_sq_sub_eq, hA2, hB2]; norm_num
  · have h0 := congrFun (congrFun (isOrthonormalCols_iff.mp h.2.1) ⟨0, 0⟩) ⟨0, 0⟩
    simp [Matrix.mul_apply] at h0

end Witnesses

end Matrix
