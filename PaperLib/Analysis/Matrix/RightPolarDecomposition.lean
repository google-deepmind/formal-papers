module

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.DetHyperbolaProjection
import PaperLib.Analysis.Matrix.MetricProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Matrix.PosDef

/-!
# Right Polar Decomposition of Real Matrices

This module develops the right polar decomposition $M = W H$ for rectangular real matrices
$M \in \mathbb{R}^{m \times n}$, where $W \in \mathbb{R}^{m \times n}$ has orthonormal columns
($W^{\mathsf{T}} W = I_n$) and $H \in \mathbb{R}^{n \times n}$ is symmetric positive semidefinite,
proven under standard Lean axioms.

## Main declarations

* **Predicate and canonical symmetric factor**: `Matrix.IsRightPolarDecomp`,
  `Matrix.polarSymmFactor`, `Matrix.posSemidef_polarSymmFactor`,
  `Matrix.isSymm_polarSymmFactor`, `Matrix.polarSymmFactor_mul_self`,
  `Matrix.posDef_polarSymmFactor_iff_rank_eq_card`,
  `Matrix.isUnit_polarSymmFactor_of_rank_eq_card`,
  `Matrix.l2CondNumber_polarSymmFactor`,
  `Matrix.l2CondNumber_transpose_mul_self_eq_polarSymmFactor_sq`.
* **Uniqueness, thin-SVD correspondence, and existence**:
  `Matrix.IsRightPolarDecomp.eq_polarSymmFactor`,
  `Matrix.IsRightPolarDecomp.transpose_mul_eq`, `Matrix.isRightPolarDecomp_of_thin_svd`,
  `Matrix.polarSymmFactor_eq_of_thin_svd`, `Matrix.orthogonal_conj_diagonal_mul_self`,
  `Matrix.polarSymmFactor_mulVec_col_of_thin_svd`,
  `Matrix.exists_orthogonal_thin_svd_of_card_le`,
  `Matrix.exists_isRightPolarDecomp_of_card_le`.
* **Full-column-rank uniqueness and Stiefel / operator polar factors**:
  `Matrix.IsRightPolarDecomp.eq_mul_polarSymmFactor_inv`,
  `Matrix.isRightPolarDecomp_polarFactor_polarSymmFactor`,
  `Matrix.polarFactor_eq_stiefelPolarFactor`,
  `Matrix.stiefelPolarFactor_eq_mul_polarSymmFactor_inv`,
  `Matrix.isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor`,
  `Matrix.existsUnique_isRightPolarDecomp_of_rank_eq_card`.
* **Smoothness and Fréchet calculus**: `Matrix.contDiffAt_polarSymmFactor`,
  `Matrix.differentiableAt_polarSymmFactor`, `Matrix.fderiv_polarSymmFactor_eq_lyapunovSolve`,
  `Matrix.isSymm_fderiv_polarSymmFactor`, `Matrix.lyapunov_fderiv_polarSymmFactor`,
  `Matrix.contDiffAt_stiefelPolarFactor`, `Matrix.differentiableAt_stiefelPolarFactor`,
  `Matrix.fderiv_stiefelPolarFactor_mul_add_mul_fderiv_polarSymmFactor`,
  `Matrix.fderiv_stiefelPolarFactor_apply`.
* **Non-degenerate witness**: `Matrix.rightPolarDecomposition_witness_fin3_fin2`.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder RealInnerProductSpace

namespace Matrix

open PaperLib.Matrix (polarFactor polarFactor_mul_sqrt_transpose_mul_self)

/-! ### 1. Right polar decomposition predicate and canonical symmetric factor -/

/-- Right polar decomposition predicate `M = W * H` for `M, W : Matrix m n ℝ` and
`H : Matrix n n ℝ`: `W` has orthonormal columns (`Wᵀ * W = 1`), `H` is symmetric positive
semidefinite, and `M = W * H`. -/
@[expose] def IsRightPolarDecomp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M W : Matrix m n ℝ) (H : Matrix n n ℝ) : Prop :=
  W.IsOrthonormalCols ∧ H.PosSemidef ∧ M = W * H

/-- Definitional expansion of `IsRightPolarDecomp`. -/
theorem isRightPolarDecomp_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M W : Matrix m n ℝ) (H : Matrix n n ℝ) :
    IsRightPolarDecomp M W H ↔ W.IsOrthonormalCols ∧ H.PosSemidef ∧ M = W * H := Iff.rfl

/-- Characterization of `IsRightPolarDecomp`. -/
@[simp, grind =] theorem isRightPolarDecomp_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M W : Matrix m n ℝ} {H : Matrix n n ℝ} :
    IsRightPolarDecomp M W H ↔ W.IsOrthonormalCols ∧ H.PosSemidef ∧ M = W * H := Iff.rfl

/-- Extracts `W.IsOrthonormalCols` from `IsRightPolarDecomp M W H`. -/
theorem IsRightPolarDecomp.isOrthonormalCols {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H : Matrix n n ℝ} (h : IsRightPolarDecomp M W H) :
    W.IsOrthonormalCols := h.1

/-- Extracts `H.PosSemidef` from `IsRightPolarDecomp M W H`. -/
theorem IsRightPolarDecomp.posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H : Matrix n n ℝ} (h : IsRightPolarDecomp M W H) :
    H.PosSemidef := h.2.1

/-- Extracts `H.IsSymm` from `IsRightPolarDecomp M W H`. -/
theorem IsRightPolarDecomp.isSymm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H : Matrix n n ℝ} (h : IsRightPolarDecomp M W H) : H.IsSymm := by
  rw [IsSymm]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.posSemidef.isHermitian

/-- Extracts `M = W * H` from `IsRightPolarDecomp M W H`. -/
theorem IsRightPolarDecomp.eq_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H : Matrix n n ℝ} (h : IsRightPolarDecomp M W H) : M = W * H := h.2.2

/-- The canonical symmetric positive-semidefinite right polar factor
`polarSymmFactor M = (Mᵀ * M)^{1/2}` defined via the continuous functional calculus square root. -/
@[expose] noncomputable def polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : Matrix n n ℝ :=
  CFC.sqrt (Mᵀ * M)

/-- Definitional expansion of `polarSymmFactor`. -/
theorem polarSymmFactor_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : polarSymmFactor M = CFC.sqrt (Mᵀ * M) := rfl

/-- `polarSymmFactor M` is always positive semidefinite. -/
theorem posSemidef_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : (polarSymmFactor M).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))

/-- `polarSymmFactor M` is always symmetric. -/
@[simp] theorem isSymm_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : (polarSymmFactor M).IsSymm := by
  rw [IsSymm]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_polarSymmFactor M).isHermitian

/-- Squaring `polarSymmFactor M` recovers the Gram matrix `Mᵀ * M`. -/
@[simp] theorem polarSymmFactor_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : polarSymmFactor M * polarSymmFactor M = Mᵀ * M := by
  have hgram : 0 ≤ Mᵀ * M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self M).nonneg
  exact CFC.sqrt_mul_sqrt_self (Mᵀ * M) hgram

/-- `polarSymmFactor M` is positive definite if and only if `M` has full column rank
`M.rank = Fintype.card n`. -/
theorem posDef_polarSymmFactor_iff_rank_eq_card {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    (polarSymmFactor M).PosDef ↔ M.rank = Fintype.card n := by
  rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card, conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun hpd ↦ ?_, fun hunit ↦ ?_⟩
  · rw [← polarSymmFactor_mul_self M]; exact hpd.isUnit.mul hpd.isUnit
  · rw [← polarSymmFactor_mul_self M] at hunit
    exact isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.iff_of_unital.mpr
      ⟨(posSemidef_polarSymmFactor M).nonneg, isUnit_of_mul_isUnit_left hunit⟩)

/-- Whenever `M` has full column rank `M.rank = Fintype.card n`, `polarSymmFactor M` is a unit. -/
theorem isUnit_polarSymmFactor_of_rank_eq_card {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    IsUnit (polarSymmFactor M) :=
  ((posDef_polarSymmFactor_iff_rank_eq_card M).mpr hrank).isUnit

/-- For any square real matrix `M`, the Euclidean spectral condition number of `polarSymmFactor M`
equals `M.l2CondNumber`. -/
@[simp] theorem l2CondNumber_polarSymmFactor {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (polarSymmFactor M).l2CondNumber = M.l2CondNumber := by
  have hsq : (polarSymmFactor M).l2CondNumber ^ 2 = M.l2CondNumber ^ 2 := by
    calc (polarSymmFactor M).l2CondNumber ^ 2
        = ((polarSymmFactor M)ᵀ * polarSymmFactor M).l2CondNumber :=
          (l2CondNumber_transpose_mul_self (polarSymmFactor M)).symm
      _ = (Mᵀ * M).l2CondNumber := by
          rw [(isSymm_polarSymmFactor M).eq, polarSymmFactor_mul_self]
      _ = M.l2CondNumber ^ 2 := l2CondNumber_transpose_mul_self M
  exact (sq_eq_sq₀ (polarSymmFactor M).l2CondNumber_nonneg M.l2CondNumber_nonneg).mp hsq

/-- Forming the Gram matrix `Mᵀ * M` squares the spectral condition number of
`polarSymmFactor M`. -/
theorem l2CondNumber_transpose_mul_self_eq_polarSymmFactor_sq {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n ℝ) :
    (Mᵀ * M).l2CondNumber = (polarSymmFactor M).l2CondNumber ^ 2 := by
  rw [l2CondNumber_polarSymmFactor, l2CondNumber_transpose_mul_self]

/-! ### 2. Uniqueness of the symmetric factor, thin SVD, and existence -/

/-- In any right polar decomposition `IsRightPolarDecomp M W H`, the symmetric factor `H` is
uniquely equal to `polarSymmFactor M` (even when `M` is rank-deficient). -/
theorem IsRightPolarDecomp.eq_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M W : Matrix m n ℝ} {H : Matrix n n ℝ} (h : IsRightPolarDecomp M W H) :
    H = polarSymmFactor M := by
  have hHH : H * H = Mᵀ * M := by
    calc H * H = Hᵀ * H := by rw [h.isSymm.eq]
      _ = (W * H)ᵀ * (W * H) := (h.isOrthonormalCols.transpose_mul_self_mul H).symm
      _ = Mᵀ * M := by rw [← h.eq_mul]
  rw [polarSymmFactor_def]
  exact (CFC.sqrt_unique hHH h.posSemidef.nonneg).symm

/-- In any right polar decomposition `IsRightPolarDecomp M W H`, left multiplication by `Wᵀ`
recovers `H`: `Wᵀ * M = H`. -/
theorem IsRightPolarDecomp.transpose_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M W : Matrix m n ℝ} {H : Matrix n n ℝ} (h : IsRightPolarDecomp M W H) :
    Wᵀ * M = H :=
  h.isOrthonormalCols.transpose_mul_of_eq_mul h.eq_mul

/-- Constructing a right polar decomposition from a thin SVD `M = U * diagonal σ * Vᵀ` with
`U.IsOrthonormalCols`, `V ∈ orthogonalGroup n ℝ`, and `∀ i, 0 ≤ σ i`: setting `W = U * Vᵀ` and
`H = V * diagonal σ * Vᵀ` yields `IsRightPolarDecomp M (U * Vᵀ) (V * diagonal σ * Vᵀ)`. -/
theorem isRightPolarDecomp_of_thin_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = U * diagonal σ * Vᵀ) :
    IsRightPolarDecomp M (U * Vᵀ) (V * diagonal σ * Vᵀ) := by
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hV
  refine ⟨?_, (posSemidef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr hσ, ?_⟩
  · rw [isOrthonormalCols_iff, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul, hVVt]
  · calc M = U * (Vᵀ * V) * diagonal σ * Vᵀ := by rw [hVtV, Matrix.mul_one, hM]
      _ = (U * Vᵀ) * (V * diagonal σ * Vᵀ) := by simp only [Matrix.mul_assoc]

/-- Under a thin SVD `M = U * diagonal σ * Vᵀ` with nonnegative `σ`, the canonical symmetric polar
factor equals `V * diagonal σ * Vᵀ`. -/
theorem polarSymmFactor_eq_of_thin_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = U * diagonal σ * Vᵀ) :
    polarSymmFactor M = V * diagonal σ * Vᵀ :=
  (isRightPolarDecomp_of_thin_svd hU hV hσ hM).eq_polarSymmFactor.symm

/-- Right-singular-vector eigendecomposition identity: for `V ∈ orthogonalGroup n ℝ`,
`(V * diagonal σ * Vᵀ) * V = V * diagonal σ`. -/
theorem orthogonal_conj_diagonal_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (σ : n → ℝ) :
    (V * diagonal σ * Vᵀ) * V = V * diagonal σ := by
  rw [Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hV, Matrix.mul_one]

/-- Columnwise eigenvector equation `(polarSymmFactor M) *ᵥ V.col i = σ i • V.col i` for the right
singular vectors of a thin SVD `M = U * diagonal σ * Vᵀ`. -/
theorem polarSymmFactor_mulVec_col_of_thin_svd {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = U * diagonal σ * Vᵀ) (i : n) :
    polarSymmFactor M *ᵥ V.col i = σ i • V.col i := by
  rw [polarSymmFactor_eq_of_thin_svd hU hV hσ hM]
  ext j
  change ∑ k, (V * diagonal σ * Vᵀ) j k * V k i = σ i * V j i
  rw [← Matrix.mul_apply, congr_fun (congr_fun (orthogonal_conj_diagonal_mul_self hV σ) j) i,
    Matrix.mul_diagonal, mul_comm]

/-- Every rectangular real matrix `M : Matrix m n ℝ` with `Fintype.card n ≤ Fintype.card m` admits
an orthogonal thin SVD `M = U * diagonal σ * Vᵀ` with `U.IsOrthonormalCols`,
`V ∈ orthogonalGroup n ℝ`, and `∀ i, 0 ≤ σ i`. -/
theorem exists_orthogonal_thin_svd_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    ∃ (U : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ),
      U.IsOrthonormalCols ∧ V ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 ≤ σ i) ∧
        M = U * diagonal σ * Vᵀ := by
  obtain ⟨U₀, V₀, hU₀, _, hVVt₀, hM₀, _⟩ := exists_thinSVD_of_card_le hcard M
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let U : Matrix m n ℝ := U₀.submatrix id e
  let V : Matrix n n ℝ := V₀.submatrix id e
  let σ : n → ℝ := fun i ↦ M.toEuclideanLin.singularValues (e i)
  refine ⟨U, V, σ, ?_, ?_, fun i ↦ M.toEuclideanLin.singularValues_nonneg (e i), ?_⟩
  · rw [isOrthonormalCols_iff]; ext i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hU₀) (e i)) (e j)
  · rw [mem_orthogonalGroup_iff]; ext i j
    have hsum : ∑ k : n, V₀ i (e k) * V₀ j (e k) = ∑ l, V₀ i l * V₀ j l :=
      e.sum_comp (fun l ↦ V₀ i l * V₀ j l)
    simpa [V, Matrix.mul_apply, hsum] using congr_fun (congr_fun hVVt₀ i) j
  · ext i j
    have hEntry := congr_fun (congr_fun hM₀ i) j
    rw [Matrix.mul_apply] at hEntry ⊢
    simp only [Matrix.mul_diagonal, transpose_apply, submatrix_apply, id_eq, U, V, σ] at hEntry ⊢
    rw [hEntry]
    exact (e.sum_comp (fun l ↦ U₀ i l * M.toEuclideanLin.singularValues l * V₀ j l)).symm

/-- Unconditional existence of a right polar decomposition `M = W * H` for every real matrix
`M : Matrix m n ℝ` with `Fintype.card n ≤ Fintype.card m`. -/
theorem exists_isRightPolarDecomp_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    ∃ (W : Matrix m n ℝ) (H : Matrix n n ℝ), IsRightPolarDecomp M W H := by
  obtain ⟨U, V, σ, hU, hV, hσ, hM⟩ := exists_orthogonal_thin_svd_of_card_le hcard M
  exact ⟨U * Vᵀ, V * diagonal σ * Vᵀ, isRightPolarDecomp_of_thin_svd hU hV hσ hM⟩

/-! ### 3. Full-column-rank uniqueness and Stiefel / operator polar factors -/

/-- When `M` has full column rank `M.rank = Fintype.card n`, any orthonormal-column right polar
factor `W` in `IsRightPolarDecomp M W H` equals `M * (polarSymmFactor M)⁻¹`. -/
theorem IsRightPolarDecomp.eq_mul_polarSymmFactor_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M W : Matrix m n ℝ} {H : Matrix n n ℝ}
    (h : IsRightPolarDecomp M W H) (hrank : M.rank = Fintype.card n) :
    W = M * (polarSymmFactor M)⁻¹ := by
  have hH : H = polarSymmFactor M := h.eq_polarSymmFactor
  have hdet : IsUnit (polarSymmFactor M).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_polarSymmFactor_of_rank_eq_card hrank)
  calc W = W * (polarSymmFactor M * (polarSymmFactor M)⁻¹) := by
          rw [(polarSymmFactor M).mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (W * H) * (polarSymmFactor M)⁻¹ := by rw [← hH, Matrix.mul_assoc]
    _ = M * (polarSymmFactor M)⁻¹ := by rw [← h.eq_mul]

/-- When `M` has full column rank `M.rank = Fintype.card n`, the canonical Stiefel polar factor
`stiefelPolarFactor M` equals `M * (polarSymmFactor M)⁻¹`. -/
theorem stiefelPolarFactor_eq_mul_polarSymmFactor_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    stiefelPolarFactor M = M * (polarSymmFactor M)⁻¹ := by
  obtain ⟨U, V, σ, hU, hV, hσ, hM⟩ :=
    exists_orthogonal_thin_svd_of_card_le (hrank ▸ M.rank_le_card_height) M
  have hV_orth : V.IsOrthonormalCols :=
    isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' n ℝ).mp hV)
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hproj := mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV_orth hVVt hσ hM
  rw [metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank, ← stiefelPolarFactor_def M,
    Set.mem_singleton_iff] at hproj
  rw [← hproj]
  exact (isRightPolarDecomp_of_thin_svd hU hV hσ hM).eq_mul_polarSymmFactor_inv hrank

/-- When `M` has full column rank `M.rank = Fintype.card n`, `(stiefelPolarFactor M,
polarSymmFactor M)` forms a right polar decomposition of `M`. -/
theorem isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    IsRightPolarDecomp M (stiefelPolarFactor M) (polarSymmFactor M) := by
  obtain ⟨W, H, hWH⟩ := exists_isRightPolarDecomp_of_card_le (hrank ▸ M.rank_le_card_height) M
  have hW : W = stiefelPolarFactor M :=
    (hWH.eq_mul_polarSymmFactor_inv hrank).trans
      (stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank).symm
  rwa [← hW, ← hWH.eq_polarSymmFactor]

/-- When `M` has full column rank `M.rank = Fintype.card n`, the operator polar factor
`polarFactor M` coincides with `stiefelPolarFactor M`. -/
theorem polarFactor_eq_stiefelPolarFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    polarFactor M = stiefelPolarFactor M := by
  have hsp := isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor hrank
  have hdet : IsUnit (polarSymmFactor M).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_polarSymmFactor_of_rank_eq_card hrank)
  have hpf : polarFactor M * polarSymmFactor M = M := polarFactor_mul_sqrt_transpose_mul_self M
  calc polarFactor M
      = polarFactor M * (polarSymmFactor M * (polarSymmFactor M)⁻¹) := by
          rw [(polarSymmFactor M).mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (polarFactor M * polarSymmFactor M) * (polarSymmFactor M)⁻¹ := by rw [Matrix.mul_assoc]
    _ = M * (polarSymmFactor M)⁻¹ := by rw [hpf]
    _ = stiefelPolarFactor M := (stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank).symm

/-- When `M` has full column rank `M.rank = Fintype.card n`, `(polarFactor M, polarSymmFactor M)`
forms a right polar decomposition of `M`. -/
theorem isRightPolarDecomp_polarFactor_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    IsRightPolarDecomp M (polarFactor M) (polarSymmFactor M) := by
  rw [polarFactor_eq_stiefelPolarFactor hrank]
  exact isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor hrank

/-- Full-column-rank uniqueness of the right polar decomposition: when `M.rank = Fintype.card n`,
`(stiefelPolarFactor M, polarSymmFactor M)` is the unique pair `(W, H)` satisfying
`IsRightPolarDecomp M W H`. -/
theorem existsUnique_isRightPolarDecomp_of_rank_eq_card {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    ∃! WH : Matrix m n ℝ × Matrix n n ℝ, IsRightPolarDecomp M WH.1 WH.2 := by
  refine ⟨(stiefelPolarFactor M, polarSymmFactor M),
    isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor hrank, ?_⟩
  rintro ⟨W, H⟩ hWH
  exact Prod.ext
    ((hWH.eq_mul_polarSymmFactor_inv hrank).trans
      (stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank).symm)
    hWH.eq_polarSymmFactor

/-! ### 4. Smoothness and Fréchet derivatives of the canonical polar factors -/

private noncomputable def rectMulBilinCLM (p q r : Type*) [Fintype p] [Fintype q] [Fintype r] :
    Matrix p q ℝ →L[ℝ] Matrix q r ℝ →L[ℝ] Matrix p r ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        ⟨⟨fun B ↦ A * B, fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂⟩, fun c B ↦ Matrix.mul_smul A c B⟩
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun B ↦ Matrix.smul_mul c A B }

private noncomputable def rectTransposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨transpose, transpose_add⟩, transpose_smul⟩

private noncomputable def polarSymmPartCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨symmPart A, isSymm_symmPart A⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext i j; simp [symmPart_apply]; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext i j; simp [symmPart_apply]; ring }

private noncomputable def rectMulLeftCLM {p q : Type*} (r : Type*) [Fintype q]
    [Fintype r] (A : Matrix p q ℝ) : Matrix q r ℝ →L[ℝ] Matrix p r ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun Y ↦ A * Y, fun X Y ↦ Matrix.mul_add A X Y⟩, fun c X ↦ Matrix.mul_smul A c X⟩

private noncomputable def rectMulRightCLM (p : Type*) {q r : Type*} [Fintype p] [Fintype q]
    (B : Matrix q r ℝ) : Matrix p q ℝ →L[ℝ] Matrix p r ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun X ↦ X * B, fun X Y ↦ Matrix.add_mul X Y B⟩, fun c X ↦ Matrix.smul_mul c X B⟩

private theorem contDiff_rect_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix p q ℝ} {B : E → Matrix q r ℝ}
    (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) : ContDiff ℝ ⊤ (fun x ↦ A x * B x) :=
  (rectMulBilinCLM p q r).isBoundedBilinearMap.contDiff.comp (hA.prodMk hB)

private theorem contDiffAt_rect_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix p q ℝ} {B : E → Matrix q r ℝ} {x₀ : E}
    (hA : ContDiffAt ℝ ⊤ A x₀) (hB : ContDiffAt ℝ ⊤ B x₀) :
    ContDiffAt ℝ ⊤ (fun x ↦ A x * B x) x₀ :=
  (rectMulBilinCLM p q r).isBoundedBilinearMap.contDiff.contDiffAt.comp x₀ (hA.prodMk hB)

private theorem hasFDerivAt_rect_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix p q ℝ} {B : E → Matrix q r ℝ}
    {A' : E →L[ℝ] Matrix p q ℝ} {B' : E →L[ℝ] Matrix q r ℝ} {x₀ : E}
    (hA : HasFDerivAt A A' x₀) (hB : HasFDerivAt B B' x₀) :
    HasFDerivAt (fun x ↦ A x * B x)
      ((rectMulLeftCLM r (A x₀)).comp B' + (rectMulRightCLM p (B x₀)).comp A') x₀ := by
  have hcomp :=
    ((rectMulBilinCLM p q r).isBoundedBilinearMap.hasFDerivAt (A x₀, B x₀)).comp x₀
      (hA.prodMk hB)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  change A x₀ * B' dx + A' dx * B x₀ = A x₀ * B' dx + A' dx * B x₀
  rfl

private theorem abs_dotProduct_mulVec_le_frobenius_norm {n : Type*} [Fintype n]
    (E : Matrix n n ℝ) (x : n → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * (x ⬝ᵥ x) := by
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hxx_sq : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
  have hnorm_sq : ‖E‖ ^ 2 = ∑ i, ∑ j, (E i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (E i j)).symm
  have hEx_le : (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ ‖E‖ ^ 2 * (x ⬝ᵥ x) := by
    rw [hnorm_sq, hxx_sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [dotProduct, mulVec, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) x
  have hcs : (x ⬝ᵥ (E *ᵥ x)) ^ 2 ≤ (‖E‖ * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (E *ᵥ x)) ^ 2
        ≤ (∑ i, (x i) ^ 2) * (∑ i, ((E *ᵥ x) i) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (E *ᵥ x)
      _ = (x ⬝ᵥ x) * ((E *ᵥ x) ⬝ᵥ (E *ᵥ x)) := by
          rw [← hxx_sq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq ((E *ᵥ x) i)
      _ ≤ (x ⬝ᵥ x) * (‖E‖ ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hEx_le hxx_nonneg
      _ = (‖E‖ * (x ⬝ᵥ x)) ^ 2 := by ring
  exact (sq_le_sq.mp hcs).trans_eq (abs_of_nonneg (mul_nonneg (norm_nonneg E) hxx_nonneg))

private theorem posDef_of_frobenius_norm_sub_lt {n : Type*} [Fintype n] [DecidableEq n]
    {H Q S : Matrix n n ℝ} {σ : n → ℝ} {δ : ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hH : H = Q * diagonal σ * Qᵀ)
    (hδ : ∀ i, δ ≤ σ i) (hS_symm : S.IsSymm) (hdist : ‖S - H‖ < δ) : S.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hS_symm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hxx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let y : n → ℝ := Qᵀ *ᵥ x
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (x ᵥ* Q) ⬝ᵥ y := by rw [← mulVec_transpose]
      _ = x ⬝ᵥ (Q *ᵥ y) := (dotProduct_mulVec x Q y).symm
      _ = x ⬝ᵥ ((Q * Qᵀ) *ᵥ x) := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [(mem_orthogonalGroup_iff n ℝ).mp hQ, one_mulVec]
  have hHx : x ⬝ᵥ (H *ᵥ x) = ∑ i, σ i * (y i) ^ 2 := by
    have hH_mul : H *ᵥ x = Q *ᵥ (diagonal σ *ᵥ y) := by
      rw [hH, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hH_mul, dotProduct_mulVec, ← mulVec_transpose]
    change y ⬝ᵥ (diagonal σ *ᵥ y) = _
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hH_lb : δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
    rw [hHx, ← hyy]
    calc δ * (y ⬝ᵥ y) = ∑ i, δ * (y i) ^ 2 := by
            change δ * ∑ i, y i * y i = _; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, σ i * (y i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg (y i))
  have hdiff_ub := (neg_abs_le (x ⬝ᵥ ((S - H) *ᵥ x))).trans'
    (neg_le_neg (abs_dotProduct_mulVec_le_frobenius_norm (S - H) x))
  have hsplit : x ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (H *ᵥ x) + x ⬝ᵥ ((S - H) *ᵥ x) := by
    rw [← dotProduct_add, ← add_mulVec, add_sub_cancel]
  have hgap : 0 < (δ - ‖S - H‖) * (x ⬝ᵥ x) := mul_pos (sub_pos.mpr hdist) hxx_pos
  nlinarith

private theorem eventually_posDef_of_posDef {n : Type*} [Finite n]
    {H₀ : Matrix n n ℝ} (hH₀ : H₀.PosDef) :
    ∀ᶠ S : selfAdjoint.submodule ℝ (Matrix n n ℝ) in
      𝓝 ⟨H₀, isHermitian_iff_isSymm.mp hH₀.isHermitian⟩, S.val.PosDef := by
  have := Fintype.ofFinite n
  classical
  let s₀ : selfAdjoint.submodule ℝ (Matrix n n ℝ) :=
    ⟨H₀, isHermitian_iff_isSymm.mp hH₀.isHermitian⟩
  by_cases hne : Nonempty n
  · obtain ⟨Q, σ, hσ, hEVD⟩ := hH₀.exists_orthogonal_mul_diagonal_mul_transpose
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty σ
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
    have hδ_le : ∀ i, δ ≤ σ i := fun i ↦ Finset.inf'_le σ (Finset.mem_univ i)
    filter_upwards [Metric.ball_mem_nhds s₀ hδ_pos] with S hS
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hS
    exact posDef_of_frobenius_norm_sub_lt Q.property hEVD hδ_le S.property hS
  · rw [not_nonempty_iff] at hne
    exact Eventually.of_forall fun S ↦ posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_isSymm.mpr S.property, fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩

private noncomputable def symmLyapunovLinearEquiv {n : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    selfAdjoint.submodule ℝ (Matrix n n ℝ) ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℝ) where
  toFun Y := ⟨H * Y.val + Y.val * H, by
    have hHs : H.IsSymm := isHermitian_iff_isSymm.mp hH.isHermitian
    have hYs : Y.val.IsSymm := Y.property
    change (H * Y.val + Y.val * H).IsSymm
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, hHs.eq, hYs.eq, add_comm]⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_add]
  invFun Z := ⟨H.lyapunovSolve Z.val, hH.isSymm_lyapunovSolve_of_isSymm Z.property⟩
  left_inv Y := Subtype.ext (hH.lyapunovSolve_eq_of_eq rfl)
  right_inv Z := Subtype.ext (hH.mul_lyapunovSolve_add Z.val)

private theorem contDiffAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ : Matrix n n ℝ} (hu : IsUnit A₀) :
    ContDiffAt ℝ ⊤ (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) A₀ := by
  obtain ⟨u, rfl⟩ := hu
  have hring : ContDiffAt ℝ ⊤ (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ) (u : Matrix n n ℝ) :=
    contDiffAt_ringInverse ℝ u
  have heq : (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) = Ring.inverse :=
    funext fun A ↦ Matrix.nonsing_inv_eq_ringInverse A
  rwa [heq]

private theorem contDiffAt_and_fderiv_polarSymmFactor_aux
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    ContDiffAt ℝ ⊤ polarSymmFactor M₀ ∧
      ∀ dM : Matrix m n ℝ,
        fderiv ℝ polarSymmFactor M₀ dM =
          (polarSymmFactor M₀).lyapunovSolve (dMᵀ * M₀ + M₀ᵀ * dM) := by
  let Symm := selfAdjoint.submodule ℝ (Matrix n n ℝ)
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let H₀ : Matrix n n ℝ := polarSymmFactor M₀
  have hH₀_symm : H₀.IsSymm := isSymm_polarSymmFactor M₀
  have hH₀_pd : H₀.PosDef := (posDef_polarSymmFactor_iff_rank_eq_card M₀).mpr hrank
  let s₀ : Symm := ⟨H₀, hH₀_symm⟩
  let sqMap : Symm → Symm := fun S ↦ polarSymmPartCLM n (S.val * S.val)
  have hsq_coe (S : Symm) : (sqMap S).val = S.val * S.val :=
    symmPart_eq_self_of_isSymm (by
        have hSs : S.val.IsSymm := S.property; rw [IsSymm, transpose_mul, hSs.eq])
  have hsq_smooth : ContDiff ℝ ⊤ sqMap :=
    (polarSymmPartCLM n).contDiff.comp (contDiff_rect_mul Symm.subtypeL.contDiff
      Symm.subtypeL.contDiff)
  let f' : Symm ≃L[ℝ] Symm := (symmLyapunovLinearEquiv hH₀_pd).toContinuousLinearEquiv
  have hsq_deriv : HasFDerivAt sqMap (f' : Symm →L[ℝ] Symm) s₀ := by
    have hm := hasFDerivAt_rect_mul (x₀ := s₀) Symm.subtypeL.hasFDerivAt Symm.subtypeL.hasFDerivAt
    refine ((polarSymmPartCLM n).hasFDerivAt.comp s₀ hm).congr_fderiv
      (ContinuousLinearMap.ext fun Y ↦ Subtype.ext ?_)
    have hYs : Y.val.IsSymm := Y.property
    change symmPart (H₀ * Y.val + Y.val * H₀) = H₀ * Y.val + Y.val * H₀
    exact symmPart_eq_self_of_isSymm (by
      rw [IsSymm, transpose_add, transpose_mul, transpose_mul, hH₀_symm.eq, hYs.eq, add_comm])
  let Ψ : Symm → Symm := hsq_smooth.contDiffAt.localInverse hsq_deriv htop
  have hΨ_at : Ψ (sqMap s₀) = s₀ := hsq_smooth.contDiffAt.localInverse_apply_image hsq_deriv htop
  have hΨ_smooth : ContDiffAt ℝ ⊤ Ψ (sqMap s₀) :=
    hsq_smooth.contDiffAt.to_localInverse hsq_deriv htop
  have hΨ_deriv : HasFDerivAt Ψ (f'.symm : Symm →L[ℝ] Symm) (sqMap s₀) :=
    (hsq_smooth.contDiffAt.hasStrictFDerivAt hsq_deriv htop).to_localInverse.hasFDerivAt
  have hΨ_right : ∀ᶠ G in 𝓝 (sqMap s₀), sqMap (Ψ G) = G :=
    (hsq_smooth.contDiffAt.hasStrictFDerivAt hsq_deriv htop).eventually_right_inverse
  let gramSymm : Matrix m n ℝ → Symm := fun M ↦ polarSymmPartCLM n (Mᵀ * M)
  have hgram_coe (M : Matrix m n ℝ) : (gramSymm M).val = Mᵀ * M :=
    symmPart_eq_self_of_isSymm (by rw [IsSymm, transpose_mul, transpose_transpose])
  have hgram_at : gramSymm M₀ = sqMap s₀ :=
    Subtype.ext (by rw [hgram_coe, hsq_coe]; exact (polarSymmFactor_mul_self M₀).symm)
  have hgram_smooth : ContDiff ℝ ⊤ gramSymm :=
    (polarSymmPartCLM n).contDiff.comp
      (contDiff_rect_mul (rectTransposeCLM m n).contDiff contDiff_id)
  let gramDeriv : Matrix m n ℝ →L[ℝ] Symm :=
    (polarSymmPartCLM n).comp
      ((rectMulLeftCLM n M₀ᵀ).comp (ContinuousLinearMap.id ℝ (Matrix m n ℝ)) +
        (rectMulRightCLM n M₀).comp (rectTransposeCLM m n))
  have hgram_deriv : HasFDerivAt gramSymm gramDeriv M₀ :=
    (polarSymmPartCLM n).hasFDerivAt.comp M₀
      (hasFDerivAt_rect_mul (rectTransposeCLM m n).hasFDerivAt (hasFDerivAt_id M₀))
  have hΨ_posDef : ∀ᶠ G in 𝓝 (sqMap s₀), (Ψ G).val.PosDef := by
    have hmem : ∀ᶠ S : Symm in 𝓝 (Ψ (sqMap s₀)), S.val.PosDef := by
      rw [hΨ_at]; exact eventually_posDef_of_posDef hH₀_pd
    exact hΨ_smooth.continuousAt.eventually hmem
  have hev_eq : (fun M ↦ (Ψ (gramSymm M)).val) =ᶠ[𝓝 M₀] polarSymmFactor := by
    have hc : ContinuousAt gramSymm M₀ := hgram_smooth.continuous.continuousAt
    rw [← hgram_at] at hΨ_right hΨ_posDef
    filter_upwards [(hc.eventually hΨ_right).and (hc.eventually hΨ_posDef)] with M ⟨hsqM, hpdM⟩
    have hmulM : (Ψ (gramSymm M)).val * (Ψ (gramSymm M)).val = Mᵀ * M := by
      have hv := congrArg Subtype.val hsqM; rwa [hsq_coe, hgram_coe] at hv
    rw [polarSymmFactor_def]
    exact (CFC.sqrt_unique hmulM hpdM.posSemidef.nonneg).symm
  have hcomp_smooth : ContDiffAt ℝ ⊤ (fun M ↦ (Ψ (gramSymm M)).val) M₀ :=
    Symm.subtypeL.contDiff.contDiffAt.comp M₀
      ((hgram_at ▸ hΨ_smooth).comp M₀ hgram_smooth.contDiffAt)
  have hΨg_deriv : HasFDerivAt (fun M ↦ Ψ (gramSymm M))
      ((f'.symm : Symm →L[ℝ] Symm).comp gramDeriv) M₀ :=
    (hgram_at ▸ hΨ_deriv).comp M₀ hgram_deriv
  have hcomp_deriv : HasFDerivAt polarSymmFactor
      (Symm.subtypeL.comp ((f'.symm : Symm →L[ℝ] Symm).comp gramDeriv)) M₀ :=
    (Symm.subtypeL.hasFDerivAt.comp M₀ hΨg_deriv).congr_of_eventuallyEq hev_eq.symm
  refine ⟨hcomp_smooth.congr_of_eventuallyEq hev_eq.symm, fun dM ↦ ?_⟩
  rw [hcomp_deriv.fderiv]
  have hsymm_dG : (M₀ᵀ * dM + dMᵀ * M₀).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  change (polarSymmFactor M₀).lyapunovSolve (symmPart (M₀ᵀ * dM + dMᵀ * M₀)) =
    (polarSymmFactor M₀).lyapunovSolve (dMᵀ * M₀ + M₀ᵀ * dM)
  rw [symmPart_eq_self_of_isSymm hsymm_dG, add_comm (M₀ᵀ * dM) (dMᵀ * M₀)]

/-- At any full-column-rank matrix `M₀ : Matrix m n ℝ` (`M₀.rank = Fintype.card n`), the canonical
symmetric polar factor `polarSymmFactor` is $C^\infty$-smooth (`ContDiffAt ℝ ⊤`). -/
theorem contDiffAt_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    ContDiffAt ℝ ⊤ polarSymmFactor M₀ :=
  (contDiffAt_and_fderiv_polarSymmFactor_aux hrank).1

/-- Fréchet differentiability of `polarSymmFactor` at any full-column-rank matrix `M₀`. -/
theorem differentiableAt_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    DifferentiableAt ℝ polarSymmFactor M₀ :=
  (contDiffAt_polarSymmFactor hrank).differentiableAt (by simp)

/-- At any full-column-rank matrix `M₀`, the Fréchet derivative of `polarSymmFactor` in direction
`dM` solves the continuous Lyapunov equation:
`fderiv ℝ polarSymmFactor M₀ dM = (polarSymmFactor M₀).lyapunovSolve (dMᵀ * M₀ + M₀ᵀ * dM)`. -/
theorem fderiv_polarSymmFactor_eq_lyapunovSolve {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) (dM : Matrix m n ℝ) :
    fderiv ℝ polarSymmFactor M₀ dM =
      (polarSymmFactor M₀).lyapunovSolve (dMᵀ * M₀ + M₀ᵀ * dM) :=
  (contDiffAt_and_fderiv_polarSymmFactor_aux hrank).2 dM

/-- At any full-column-rank matrix `M₀`, the Fréchet derivative `fderiv ℝ polarSymmFactor M₀ dM` is
symmetric in every perturbation direction `dM`. -/
theorem isSymm_fderiv_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) (dM : Matrix m n ℝ) :
    (fderiv ℝ polarSymmFactor M₀ dM).IsSymm := by
  rw [fderiv_polarSymmFactor_eq_lyapunovSolve hrank]
  refine ((posDef_polarSymmFactor_iff_rank_eq_card M₀).mpr hrank).isSymm_lyapunovSolve_of_isSymm ?_
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, add_comm]

/-- At any full-column-rank matrix `M₀`, `dH = fderiv ℝ polarSymmFactor M₀ dM` satisfies the
symmetric Lyapunov differential equation `H₀ * dH + dH * H₀ = dMᵀ * M₀ + M₀ᵀ * dM` for
`H₀ = polarSymmFactor M₀`. -/
theorem lyapunov_fderiv_polarSymmFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) (dM : Matrix m n ℝ) :
    polarSymmFactor M₀ * fderiv ℝ polarSymmFactor M₀ dM +
      fderiv ℝ polarSymmFactor M₀ dM * polarSymmFactor M₀ = dMᵀ * M₀ + M₀ᵀ * dM := by
  rw [fderiv_polarSymmFactor_eq_lyapunovSolve hrank]
  exact ((posDef_polarSymmFactor_iff_rank_eq_card M₀).mpr hrank).mul_lyapunovSolve_add _

private theorem eventually_rank_eq_card_of_rank_eq_card {m n : Type*} [Finite m] [Fintype n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    ∀ᶠ M in 𝓝 M₀, M.rank = Fintype.card n := by
  have := Fintype.ofFinite m
  classical
  have hH₀_pd : (polarSymmFactor M₀).PosDef :=
    (posDef_polarSymmFactor_iff_rank_eq_card M₀).mpr hrank
  have hcont : ContinuousAt (fun M : Matrix m n ℝ ↦ polarSymmPartCLM n (polarSymmFactor M)) M₀ :=
    (polarSymmPartCLM n).continuous.continuousAt.comp
      (differentiableAt_polarSymmFactor hrank).continuousAt
  have hat : polarSymmPartCLM n (polarSymmFactor M₀) =
      ⟨polarSymmFactor M₀, isHermitian_iff_isSymm.mp hH₀_pd.isHermitian⟩ :=
    Subtype.ext (symmPart_eq_self_of_isSymm (isSymm_polarSymmFactor M₀))
  have hmem : ∀ᶠ S : selfAdjoint.submodule ℝ (Matrix n n ℝ) in
      𝓝 (polarSymmPartCLM n (polarSymmFactor M₀)), S.val.PosDef := by
    rw [hat]; exact eventually_posDef_of_posDef hH₀_pd
  filter_upwards [hcont.eventually hmem] with M hM
  have hcoe : (polarSymmPartCLM n (polarSymmFactor M)).val = polarSymmFactor M :=
    symmPart_eq_self_of_isSymm (isSymm_polarSymmFactor M)
  rw [hcoe] at hM
  exact (posDef_polarSymmFactor_iff_rank_eq_card M).mp hM

/-- At any full-column-rank matrix `M₀ : Matrix m n ℝ` (`M₀.rank = Fintype.card n`), the canonical
Stiefel polar factor `Matrix.stiefelPolarFactor` is $C^\infty$-smooth (`ContDiffAt ℝ ⊤`). -/
theorem contDiffAt_stiefelPolarFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    ContDiffAt ℝ ⊤ stiefelPolarFactor M₀ := by
  have hinv : ContDiffAt ℝ ⊤ (fun M : Matrix m n ℝ ↦ (polarSymmFactor M)⁻¹) M₀ :=
    (contDiffAt_matrix_inv (isUnit_polarSymmFactor_of_rank_eq_card hrank)).comp M₀
      (contDiffAt_polarSymmFactor hrank)
  refine (contDiffAt_rect_mul contDiffAt_id hinv).congr_of_eventuallyEq ?_
  filter_upwards [eventually_rank_eq_card_of_rank_eq_card hrank] with M hM
  exact stiefelPolarFactor_eq_mul_polarSymmFactor_inv hM

/-- Fréchet differentiability of `Matrix.stiefelPolarFactor` at any full-column-rank matrix `M₀`. -/
theorem differentiableAt_stiefelPolarFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    DifferentiableAt ℝ stiefelPolarFactor M₀ :=
  (contDiffAt_stiefelPolarFactor hrank).differentiableAt (by simp)

/-- Product-rule differential identity `dW * H₀ + W₀ * dH = dM` for the Fréchet derivatives of
`(stiefelPolarFactor, polarSymmFactor)` at a full-column-rank matrix `M₀`. -/
theorem fderiv_stiefelPolarFactor_mul_add_mul_fderiv_polarSymmFactor
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) (dM : Matrix m n ℝ) :
    fderiv ℝ stiefelPolarFactor M₀ dM * polarSymmFactor M₀ +
      stiefelPolarFactor M₀ * fderiv ℝ polarSymmFactor M₀ dM = dM := by
  have hev : (fun M : Matrix m n ℝ ↦ stiefelPolarFactor M * polarSymmFactor M) =ᶠ[𝓝 M₀] id := by
    filter_upwards [eventually_rank_eq_card_of_rank_eq_card hrank] with M hM
    exact (isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor hM).eq_mul.symm
  have huniq := (hasFDerivAt_rect_mul (differentiableAt_stiefelPolarFactor hrank).hasFDerivAt
    (differentiableAt_polarSymmFactor hrank).hasFDerivAt).unique
    ((hasFDerivAt_id M₀).congr_of_eventuallyEq hev)
  have happ := DFunLike.congr_fun huniq dM
  change stiefelPolarFactor M₀ * fderiv ℝ polarSymmFactor M₀ dM +
    fderiv ℝ stiefelPolarFactor M₀ dM * polarSymmFactor M₀ = dM at happ
  rwa [add_comm] at happ

/-- Explicit Fréchet derivative formula `dW = (dM - W₀ * dH) * H₀⁻¹` for
`Matrix.stiefelPolarFactor` at any full-column-rank matrix `M₀`. -/
theorem fderiv_stiefelPolarFactor_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) (dM : Matrix m n ℝ) :
    fderiv ℝ stiefelPolarFactor M₀ dM =
      (dM - stiefelPolarFactor M₀ * fderiv ℝ polarSymmFactor M₀ dM) * (polarSymmFactor M₀)⁻¹ := by
  have hdet : IsUnit (polarSymmFactor M₀).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_polarSymmFactor_of_rank_eq_card hrank)
  have hsub := eq_sub_of_add_eq
    (fderiv_stiefelPolarFactor_mul_add_mul_fderiv_polarSymmFactor hrank dM)
  calc fderiv ℝ stiefelPolarFactor M₀ dM
      = fderiv ℝ stiefelPolarFactor M₀ dM * (polarSymmFactor M₀ * (polarSymmFactor M₀)⁻¹) := by
          rw [(polarSymmFactor M₀).mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (fderiv ℝ stiefelPolarFactor M₀ dM * polarSymmFactor M₀) * (polarSymmFactor M₀)⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = (dM - stiefelPolarFactor M₀ * fderiv ℝ polarSymmFactor M₀ dM) *
          (polarSymmFactor M₀)⁻¹ := by rw [hsub]

/-! ### 5. Non-degenerate `3 × 2` full-column-rank witness -/

/-- Non-degenerate `3 × 2` full-column-rank witness (`M : Matrix (Fin 3) (Fin 2) ℝ`) with
non-diagonal symmetric polar factor `H = [[34, 12], [12, 41]]`, Givens eigenbasis `V`, and distinct
singular values `![50, 25]`. -/
theorem rightPolarDecomposition_witness_fin3_fin2 :
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let σ : Fin 2 → ℝ := ![50, 25]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
    let M : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![102 / 5, 36 / 5], ![136 / 5, 48 / 5], ![12, 41]]
    M.rank = 2 ∧
      H 0 1 ≠ 0 ∧
      IsRightPolarDecomp M W H ∧
      polarSymmFactor M = H ∧
      stiefelPolarFactor M = W ∧
      polarFactor M = W ∧
      H = V * diagonal σ * Vᵀ := by
  dsimp only
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
  let σ : Fin 2 → ℝ := ![50, 25]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
  let M : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![102 / 5, 36 / 5], ![136 / 5, 48 / 5], ![12, 41]]
  have hW : W.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_evd : H = V * diagonal σ * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [H, V, σ] <;> norm_num
  have hH_psd : H.PosSemidef := by
    rw [hH_evd]
    refine (posSemidef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr ?_
    intro i; fin_cases i <;> simp [σ]
  have hH_pd : H.PosDef := by
    rw [hH_evd]
    refine (posDef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr ?_
    intro i; fin_cases i <;> simp [σ]
  have hM_eq : M = W * H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, W, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hpol : IsRightPolarDecomp M W H := ⟨hW, hH_psd, hM_eq⟩
  have hH_symm : polarSymmFactor M = H := hpol.eq_polarSymmFactor.symm
  have hrank : M.rank = 2 := by
    have hc := (posDef_polarSymmFactor_iff_rank_eq_card M).mp (hH_symm.symm ▸ hH_pd)
    simpa using hc
  have hrank_card : M.rank = Fintype.card (Fin 2) := by simpa using hrank
  have hW_stiefel : stiefelPolarFactor M = W := by
    rw [stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank_card,
      (hpol.eq_mul_polarSymmFactor_inv hrank_card).symm]
  have hW_polar : polarFactor M = W :=
    (polarFactor_eq_stiefelPolarFactor hrank_card).trans hW_stiefel
  have hH01 : H 0 1 ≠ 0 := by simp [H]
  exact ⟨hrank, hH01, hpol, hH_symm, hW_stiefel, hW_polar, hH_evd⟩

end Matrix
