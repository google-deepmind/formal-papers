module

public import PaperLib.Analysis.Matrix.KyFan
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Ky Fan Minimum Trace Principle, Trailing Eigenvector Frames, and PSD Rank Criteria

Complementary Ky Fan spectral theory for real symmetric (`Matrix.IsHermitian`) and
positive-semidefinite (`Matrix.PosSemidef`) matrices over `Matrix.IsOrthonormalCols`, extending
`PaperLib.Analysis.Matrix.KyFan`:

1. **Leading and trailing eigenvector frames (`Matrix.stiefelTopEigenvectors`,
   `Matrix.stiefelBottomEigenvectors`)**:
   explicit `n × c` matrices with orthonormal columns (`Matrix.IsOrthonormalCols`) formed from
   the leading and trailing orthonormal eigenvectors of a real symmetric matrix.
2. **Ky Fan minimum trace principle**:
   for nondecreasing eigenvalues $\nu_j(L) = \lambda_{n - 1 - j}(L)$ (`Matrix.smallestEigenvalue`),
   reversal-negation identity $\lambda_j(-L) = -\nu_j(L)$
   (`Matrix.eigenvalues₀_neg_eq_neg_smallestEigenvalue`), lower bound
   $\sum_{j < c} \nu_j(L) \le \mathrm{tr}(Q^{\top} L Q)$
   (`Matrix.sum_smallestEigenvalue_le_trace_transpose_mul`), and attainment by
   `Matrix.stiefelBottomEigenvectors` (`Matrix.trace_transpose_mul_stiefelBottomEigenvectors`).
3. **Positive-semidefinite zero-eigenvalue sum and rank characterizations**:
   for positive-semidefinite $L \in M_{n \times n}(\mathbb{R})$ and $c \le n$,
   * $\sum_{j < c} \nu_j(L) = 0 \iff \mathrm{rank}(L) \le n - c$
     (`Matrix.sum_smallestEigenvalue_eq_zero_iff_rank_le`),
   * $\mathrm{rank}(L) = n - c \iff \sum_{j < c} \nu_j(L) = 0 \wedge n - c \le \mathrm{rank}(L)$
     (`Matrix.rank_eq_sub_iff_sum_smallestEigenvalue_eq_zero`),
   * $(\exists Q,\; Q.\mathrm{IsOrthonormalCols} \wedge \mathrm{tr}(Q^{\top} L Q) = 0) \iff
     \mathrm{rank}(L) \le n - c$
     (`Matrix.exists_isOrthonormalCols_trace_transpose_mul_eq_zero_iff_rank_le`).

## Main declarations

- `Matrix.trace_transpose_mul_eq_sum_inner`,
  `Matrix.trace_transpose_mul_le_sum_eigenvalues₀_of_le`,
  `Matrix.stiefelTopEigenvectors`, `Matrix.stiefelTopEigenvectors_apply`,
  `Matrix.isOrthonormalCols_stiefelTopEigenvectors`,
  `Matrix.trace_transpose_mul_stiefelTopEigenvectors`.
- `Matrix.smallestEigenvalue`, `Matrix.smallestEigenvalue_def`, `Matrix.smallestEigenvalue_mono`,
  `Matrix.eigenvalues₀_neg_eq_neg_smallestEigenvalue`,
  `Matrix.smallestEigenvalue_eq_neg_eigenvalues₀_neg`,
  `Matrix.sum_smallestEigenvalue_le_trace_transpose_mul`,
  `Matrix.stiefelBottomEigenvectors`, `Matrix.stiefelBottomEigenvectors_apply`,
  `Matrix.isOrthonormalCols_stiefelBottomEigenvectors`,
  `Matrix.trace_transpose_mul_stiefelBottomEigenvectors`.
- `Matrix.PosSemidef.smallestEigenvalue_nonneg`,
  `Matrix.sum_smallestEigenvalue_eq_zero_iff_rank_le`,
  `Matrix.rank_eq_sub_iff_sum_smallestEigenvalue_eq_zero`,
  `Matrix.exists_isOrthonormalCols_trace_transpose_mul_eq_zero_iff_rank_le`.
- `Matrix.eigenvalues₀_diagonal_antitone`.

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *A low-rank non-convex norm method for
  multiview graph clustering*, arXiv:2312.11157 (2023) (source licensed under CC BY 4.0).
-/

open scoped ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Ky Fan Trace Extremum Principles -/

section KyFan

/-- Trace-Rayleigh identity: for `H : Matrix (Fin n) (Fin n) ℝ` and
`F : Matrix (Fin n) (Fin c) ℝ`, `(Fᵀ * H * F).trace` equals the sum of the Rayleigh forms
`⟪F_{:, j}, H F_{:, j}⟫_ℝ` over the columns of `F`. -/
public theorem trace_transpose_mul_eq_sum_inner {n c : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (F : Matrix (Fin n) (Fin c) ℝ) :
    (Fᵀ * H * F).trace =
      ∑ j : Fin c,
        ⟪WithLp.toLp 2 (fun i ↦ F i j), H.toEuclideanLin (WithLp.toLp 2 (fun i ↦ F i j))⟫_ℝ := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toLpLin_apply, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Ky Fan maximum trace principle (truncated-sum form)**: when `c ≤ n` and
`F.IsOrthonormalCols`, `(Fᵀ * H * F).trace ≤ ∑ j : Fin c, hH.eigenvalues₀ ...`. -/
public theorem trace_transpose_mul_le_sum_eigenvalues₀_of_le {n c : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    {F : Matrix (Fin n) (Fin c) ℝ} (hF : F.IsOrthonormalCols) (hc : c ≤ n) :
    (Fᵀ * H * F).trace ≤
      ∑ j : Fin c,
        hH.eigenvalues₀
          ((⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm) := by
  have hc' : c ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hc
  have hF' : F ∈ stiefelMatrixSet (Fin n) (Fin c) := mem_stiefelMatrixSet_iff.mpr hF
  refine (hH.trace_transpose_mul_le_sum_eigenvalues₀ hc' hF').trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1

/-- The `n × c` matrix whose columns are the leading `c` orthonormal eigenvectors of a real
symmetric matrix `H`, corresponding to the decreasing eigenvalues `hH.eigenvalues₀ 0, …,
hH.eigenvalues₀ (c - 1)`. -/
@[expose]
public noncomputable def stiefelTopEigenvectors {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (c : ℕ) (hc : c ≤ n) : Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i j ↦
    (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace
      ((⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm) i

/-- Entrywise evaluation of `Matrix.stiefelTopEigenvectors`. -/
@[simp, grind =]
public theorem stiefelTopEigenvectors_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (c : ℕ) (hc : c ≤ n) (i : Fin n) (j : Fin c) :
    stiefelTopEigenvectors H hH c hc i j =
      (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace
        ((⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm) i :=
  rfl

/-- The matrix `Matrix.stiefelTopEigenvectors H hH c hc` has orthonormal columns. -/
public theorem isOrthonormalCols_stiefelTopEigenvectors {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (c : ℕ) (hc : c ≤ n) :
    (stiefelTopEigenvectors H hH c hc).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  let b := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace
  have hinj : Function.Injective (fun j : Fin c ↦
      ((⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm)) :=
    fun a b hab ↦ Fin.ext (by simpa using Fin.ext_iff.mp hab)
  have horth := (orthonormal_iff_ite.mp (b.orthonormal.comp _ hinj))
  ext j₁ j₂
  have hij := horth j₁ j₂
  rw [PiLp.inner_apply] at hij
  simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm, b] using hij

/-- **Ky Fan maximum trace principle (attainment)**: `Matrix.stiefelTopEigenvectors H hH c hc`
attains equality in Ky Fan's upper bound. -/
public theorem trace_transpose_mul_stiefelTopEigenvectors {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (c : ℕ) (hc : c ≤ n) :
    ((stiefelTopEigenvectors H hH c hc)ᵀ * H * stiefelTopEigenvectors H hH c hc).trace =
      ∑ j : Fin c,
        hH.eigenvalues₀
          ((⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm) := by
  rw [trace_transpose_mul_eq_sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let idx : Fin (Fintype.card (Fin n)) :=
    (⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm
  let v := hT.eigenvectorBasis finrank_euclideanSpace idx
  have hcol : WithLp.toLp 2 (fun i ↦ stiefelTopEigenvectors H hH c hc i j) = v := by
    ext i; rfl
  rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace idx, real_inner_smul_right,
    real_inner_self_eq_norm_sq, (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx,
    one_pow, mul_one]
  rfl

/-- The `j`-th smallest eigenvalue `ν_j(L) = λ_{n - 1 - j}(L)` of a real symmetric matrix
`L : Matrix (Fin n) (Fin n) ℝ`, arranged in nondecreasing order
`ν₀(L) ≤ ν₁(L) ≤ ⋯ ≤ ν_{n-1}(L)`. -/
@[expose]
public noncomputable def smallestEigenvalue {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHermitian) (j : Fin n) : ℝ :=
  hL.eigenvalues₀ ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm)

/-- Definitional equality for `Matrix.smallestEigenvalue`. -/
public theorem smallestEigenvalue_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHermitian) (j : Fin n) :
    smallestEigenvalue L hL j =
      hL.eigenvalues₀ ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm) :=
  rfl

/-- The eigenvalues `Matrix.smallestEigenvalue L hL` are nondecreasing. -/
public theorem smallestEigenvalue_mono {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHermitian) :
    Monotone (smallestEigenvalue L hL) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  exact hL.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by simp; omega))

/-- Negating a real symmetric matrix reverses and negates its ordered spectrum:
`(hL.neg).eigenvalues₀ (j.cast _) = -smallestEigenvalue L hL j`. -/
public theorem eigenvalues₀_neg_eq_neg_smallestEigenvalue {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsHermitian) (j : Fin n) :
    (hL.neg).eigenvalues₀ (j.cast (Fintype.card_fin n).symm) = -smallestEigenvalue L hL j := by
  rw [hL.eigenvalues₀_neg, smallestEigenvalue_def]
  congr 2
  ext
  simp [Fin.val_rev]
  omega

/-- Equivalence between `Matrix.smallestEigenvalue` and the negated top eigenvalues of `-L`. -/
public theorem smallestEigenvalue_eq_neg_eigenvalues₀_neg {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsHermitian) (j : Fin n) :
    smallestEigenvalue L hL j = -(hL.neg).eigenvalues₀ (j.cast (Fintype.card_fin n).symm) := by
  rw [eigenvalues₀_neg_eq_neg_smallestEigenvalue, neg_neg]

/-- **Ky Fan minimum trace principle (lower bound)**: for a real symmetric matrix
`L : Matrix (Fin n) (Fin n) ℝ`, a matrix `Q : Matrix (Fin n) (Fin c) ℝ` with orthonormal columns,
and `hc : c ≤ n`,
`∑ j : Fin c, smallestEigenvalue L hL ⟨j.1, lt_of_lt_of_le j.2 hc⟩ ≤ (Qᵀ * L * Q).trace`. -/
public theorem sum_smallestEigenvalue_le_trace_transpose_mul {n c : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    {Q : Matrix (Fin n) (Fin c) ℝ} (hQ : Q.IsOrthonormalCols) (hc : c ≤ n) :
    ∑ j : Fin c, smallestEigenvalue L hL ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ ≤
        (Qᵀ * L * Q).trace := by
  have hmax := trace_transpose_mul_le_sum_eigenvalues₀_of_le hL.neg hQ hc
  have hlhs : (Qᵀ * (-L) * Q).trace = -(Qᵀ * L * Q).trace := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  have hrhs :
      (∑ j : Fin c, (hL.neg).eigenvalues₀
        ((⟨j.val, lt_of_lt_of_le j.isLt hc⟩ : Fin n).cast (Fintype.card_fin n).symm)) =
      -∑ j : Fin c, smallestEigenvalue L hL ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ := by
    simp_rw [eigenvalues₀_neg_eq_neg_smallestEigenvalue L hL, Finset.sum_neg_distrib]
  linarith

/-- The `n × c` matrix whose columns are the trailing `c` orthonormal eigenvectors of a real
symmetric matrix `L`, corresponding to `smallestEigenvalue L hL 0, …,
smallestEigenvalue L hL (c - 1)`. -/
@[expose]
public noncomputable def stiefelBottomEigenvectors {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHermitian) (c : ℕ) (hc : c ≤ n) : Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i j ↦
    (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvectorBasis finrank_euclideanSpace
      ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm) i

/-- Entrywise evaluation of `Matrix.stiefelBottomEigenvectors`. -/
@[simp, grind =]
public theorem stiefelBottomEigenvectors_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHermitian) (c : ℕ) (hc : c ≤ n) (i : Fin n) (j : Fin c) :
    stiefelBottomEigenvectors L hL c hc i j =
      (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvectorBasis finrank_euclideanSpace
        ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm) i :=
  rfl

/-- The matrix `Matrix.stiefelBottomEigenvectors L hL c hc` has orthonormal columns. -/
public theorem isOrthonormalCols_stiefelBottomEigenvectors {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHermitian) (c : ℕ) (hc : c ≤ n) :
    (stiefelBottomEigenvectors L hL c hc).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  let b := (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvectorBasis finrank_euclideanSpace
  have hinj : Function.Injective (fun j : Fin c ↦
      ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm)) :=
    fun a b hab ↦ Fin.ext (by have h := Fin.ext_iff.mp hab; simp at h; omega)
  have horth := (orthonormal_iff_ite.mp (b.orthonormal.comp _ hinj))
  ext j₁ j₂
  have hij := horth j₁ j₂
  rw [PiLp.inner_apply] at hij
  simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm, b] using hij

/-- **Ky Fan minimum trace principle (attainment)**: `Matrix.stiefelBottomEigenvectors L hL c hc`
attains equality in Ky Fan's lower bound. -/
public theorem trace_transpose_mul_stiefelBottomEigenvectors {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsHermitian) (c : ℕ) (hc : c ≤ n) :
    ((stiefelBottomEigenvectors L hL c hc)ᵀ * L * stiefelBottomEigenvectors L hL c hc).trace =
      ∑ j : Fin c, smallestEigenvalue L hL ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ := by
  rw [trace_transpose_mul_eq_sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let hT := isSymmetric_toEuclideanLin_iff.mpr hL
  let idx : Fin (Fintype.card (Fin n)) :=
    (⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm
  let v := hT.eigenvectorBasis finrank_euclideanSpace idx
  have hcol : WithLp.toLp 2 (fun i ↦ stiefelBottomEigenvectors L hL c hc i j) = v := by
    ext i; rfl
  rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace idx, real_inner_smul_right,
    real_inner_self_eq_norm_sq, (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx,
    one_pow, mul_one]
  rfl

end KyFan

/-! ### 2. Positive-Semidefinite Zero-Eigenvalue Sum and Rank Criteria -/

section PosSemidefRank

/-- Every entry of `Matrix.smallestEigenvalue` of a positive-semidefinite matrix is nonnegative. -/
public theorem PosSemidef.smallestEigenvalue_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (j : Fin n) :
    0 ≤ smallestEigenvalue L hL.isHermitian j :=
  hL.eigenvalues₀_nonneg ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm)

/-- For a positive-semidefinite matrix `L : Matrix (Fin n) (Fin n) ℝ` and `c ≤ n`, the sum of the
`c` smallest eigenvalues of `L` vanishes if and only if `L.rank ≤ n - c`. -/
public theorem sum_smallestEigenvalue_eq_zero_iff_rank_le {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) {c : ℕ} (hc : c ≤ n) :
    (∑ j : Fin c, smallestEigenvalue L hL.isHermitian ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ = 0) ↔
      L.rank ≤ n - c := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hL.smallestEigenvalue_nonneg _),
    hL.rank_le_iff_eigenvalues₀_eq_zero (n - c)]
  refine ⟨fun h i hi ↦ ?_, fun h j _ ↦ ?_⟩
  · have hin : i.val < n := i.isLt.trans_eq (Fintype.card_fin n)
    have hjlt : n - 1 - i.val < c := by omega
    have hj := h ⟨n - 1 - i.val, hjlt⟩ (Finset.mem_univ _)
    have hidx : ((⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n).cast (Fintype.card_fin n).symm) =
        i :=
      Fin.ext (by simp; omega)
    simpa [smallestEigenvalue_def, hidx] using hj
  · exact h ((⟨n - 1 - j.val, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm) (by simp; omega)

/-- For a positive-semidefinite matrix `L : Matrix (Fin n) (Fin n) ℝ` and `c ≤ n`, `L.rank = n - c`
if and only if the sum of its `c` smallest eigenvalues vanishes and `n - c ≤ L.rank`. -/
public theorem rank_eq_sub_iff_sum_smallestEigenvalue_eq_zero {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) {c : ℕ} (hc : c ≤ n) :
    L.rank = n - c ↔
      (∑ j : Fin c, smallestEigenvalue L hL.isHermitian ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ = 0 ∧
        n - c ≤ L.rank) := by
  rw [sum_smallestEigenvalue_eq_zero_iff_rank_le hL hc]
  exact le_antisymm_iff

/-- For a positive-semidefinite matrix `L : Matrix (Fin n) (Fin n) ℝ` and `c ≤ n`, there exists an
`n × c` matrix `Q` with orthonormal columns (`Q.IsOrthonormalCols`) and `(Qᵀ * L * Q).trace = 0`
if and only if `L.rank ≤ n - c`. -/
public theorem exists_isOrthonormalCols_trace_transpose_mul_eq_zero_iff_rank_le {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) {c : ℕ} (hc : c ≤ n) :
    (∃ Q : Matrix (Fin n) (Fin c) ℝ, Q.IsOrthonormalCols ∧ (Qᵀ * L * Q).trace = 0) ↔
      L.rank ≤ n - c := by
  rw [← sum_smallestEigenvalue_eq_zero_iff_rank_le hL hc]
  refine ⟨fun ⟨Q, hQ, htr⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hle :
        ∑ j : Fin c, smallestEigenvalue L hL.isHermitian ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ ≤ 0 :=
      (sum_smallestEigenvalue_le_trace_transpose_mul hL.isHermitian hQ hc).trans_eq htr
    have hge :
        0 ≤ ∑ j : Fin c, smallestEigenvalue L hL.isHermitian ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ :=
      Finset.sum_nonneg fun j _ ↦ hL.smallestEigenvalue_nonneg _
    exact le_antisymm hle hge
  · exact ⟨stiefelBottomEigenvectors L hL.isHermitian c hc,
      isOrthonormalCols_stiefelBottomEigenvectors L hL.isHermitian c hc,
      (trace_transpose_mul_stiefelBottomEigenvectors L hL.isHermitian c hc).trans hsum⟩

end PosSemidefRank

/-! ### 3. Concrete `Fin 3` Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private lemma eigenvalues₀_diagonal_antitone {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    (i : Fin r) :
    (isHermitian_diagonal d).eigenvalues₀ (i.cast (Fintype.card_fin r).symm) = d i := by
  let D : Matrix (Fin r) (Fin r) ℝ := diagonal d
  have hD : D.IsHermitian := isHermitian_diagonal d
  let w := (EuclideanSpace.basisFun (Fin r) ℝ).reindex (finCongr (Fintype.card_fin r)).symm
  let μ : Fin (Fintype.card (Fin r)) → ℝ := fun a ↦ d (Fin.cast (Fintype.card_fin r) a)
  have hμ : Antitone μ := fun a b hab ↦ hd (Fin.le_def.mpr hab)
  have hw : ∀ a, D.toEuclideanLin (w a) = μ a • w a := fun a ↦ by
    have hs : w a = EuclideanSpace.single (Fin.cast (Fintype.card_fin r) a) (1 : ℝ) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]
    ext b
    simp [D, toLpLin_apply, μ]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace w.toBasis hμ hw
  change (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues finrank_euclideanSpace
    (i.cast (Fintype.card_fin r).symm) = d i
  rw [heq]
  simp [μ]

/-- Concrete `Fin 3` Ky Fan min-max attainment and strict-inequality witness:
for `H = diagonal ![5, 2, -1]` (eigenvalues `5 ≥ 2 ≥ -1`), the rotated `3 × 2` frame
`F_max = ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5], ![0, 0]]` attains the maximum `2`-trace `7`,
`Q_min = ![![0, 0], ![0, 1], ![1, 0]]` attains the minimum `2`-trace `1`, and
`F_mid = ![![1, 0], ![0, 0], ![0, 1]]` satisfies `1 < (F_midᵀ * H * F_mid).trace = 4 < 7`. -/
theorem kyFan_finThree_minmax_witness :
    let H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, -1]
    let F_max : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![(3 / 5 : ℝ), -4 / 5], ![4 / 5, 3 / 5], ![0, 0]]
    let Q_min : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![(0 : ℝ), 0], ![0, 1], ![1, 0]]
    let F_mid : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![(1 : ℝ), 0], ![0, 0], ![0, 1]]
    ∃ hH : H.IsHermitian,
      F_max.IsOrthonormalCols ∧ Q_min.IsOrthonormalCols ∧ F_mid.IsOrthonormalCols ∧
      (F_maxᵀ * H * F_max).trace = 7 ∧
      (∑ j : Fin 2, hH.eigenvalues₀ ((⟨j.val, by omega⟩ : Fin 3).cast (Fintype.card_fin 3).symm)) =
        7 ∧
      (Q_minᵀ * H * Q_min).trace = 1 ∧
      (∑ j : Fin 2, smallestEigenvalue H hH ⟨j.val, by omega⟩) = 1 ∧
      (F_midᵀ * H * F_mid).trace = 4 ∧
      (Q_minᵀ * H * Q_min).trace < (F_midᵀ * H * F_mid).trace ∧
      (F_midᵀ * H * F_mid).trace < (F_maxᵀ * H * F_max).trace := by
  intro H F_max Q_min F_mid
  have hd : Antitone ![(5 : ℝ), 2, -1] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  have hH : H.IsHermitian := isHermitian_diagonal _
  have hF_max : F_max.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [F_max, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQ_min : Q_min.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Q_min, Matrix.mul_apply, Fin.sum_univ_three]
  have hF_mid : F_mid.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [F_mid, Matrix.mul_apply, Fin.sum_univ_three]
  have htr_max : (F_maxᵀ * H * F_max).trace = 7 := by
    simp [H, F_max, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have htop_sum :
      (∑ j : Fin 2, hH.eigenvalues₀ ((⟨j.val, by omega⟩ : Fin 3).cast (Fintype.card_fin 3).symm)) =
        7 := by
    rw [Fin.sum_univ_two]
    have h0 := eigenvalues₀_diagonal_antitone hd (0 : Fin 3)
    have h1 := eigenvalues₀_diagonal_antitone hd (1 : Fin 3)
    change hH.eigenvalues₀ ((0 : Fin 3).cast (Fintype.card_fin 3).symm) +
      hH.eigenvalues₀ ((1 : Fin 3).cast (Fintype.card_fin 3).symm) = 7
    rw [h0, h1]
    norm_num
  have htr_min : (Q_minᵀ * H * Q_min).trace = 1 := by
    simp [H, Q_min, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hbot_sum : (∑ j : Fin 2, smallestEigenvalue H hH ⟨j.val, by omega⟩) = 1 := by
    rw [Fin.sum_univ_two]
    simp only [smallestEigenvalue_def]
    have h2 := eigenvalues₀_diagonal_antitone hd (2 : Fin 3)
    have h1 := eigenvalues₀_diagonal_antitone hd (1 : Fin 3)
    change hH.eigenvalues₀ ((2 : Fin 3).cast (Fintype.card_fin 3).symm) +
      hH.eigenvalues₀ ((1 : Fin 3).cast (Fintype.card_fin 3).symm) = 1
    rw [h2, h1]
    norm_num
  have htr_mid : (F_midᵀ * H * F_mid).trace = 4 := by
    simp [H, F_mid, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  exact ⟨hH, hF_max, hQ_min, hF_mid, htr_max, htop_sum, htr_min, hbot_sum, htr_mid,
    by linarith, by linarith⟩

/-- Concrete `Fin 3` sharpness witness for the PSD zero-eigenvalue rank criterion:
for the rank-`1` positive-semidefinite matrix `L = diagonal ![4, 0, 0]` (`n = 3`), with `c = 1`
one has `smallestEigenvalue L hL.isHermitian 0 = 0` (so the `c = 1` smallest-eigenvalue sum vanishes
and `L.rank ≤ 3 - 1`), yet `L.rank = 1 ≠ 3 - 1`. -/
theorem psd_rank_one_smallestEigenvalue_zero_witness :
    let L : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(4 : ℝ), 0, 0]
    ∃ hL : L.PosSemidef,
      L.rank = 1 ∧
      smallestEigenvalue L hL.isHermitian 0 = 0 ∧
      L.rank ≤ 3 - 1 ∧
      L.rank ≠ 3 - 1 := by
  intro L
  have hd_nonneg : ∀ i : Fin 3, 0 ≤ (![(4 : ℝ), 0, 0] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp
  have hL : L.PosSemidef := PosSemidef.diagonal hd_nonneg
  have hrank : L.rank = 1 := by
    rw [Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 3 // (![(4 : ℝ), 0, 0] : Fin 3 → ℝ) i ≠ 0} =
        (Finset.univ.filter fun i : Fin 3 ↦ (![(4 : ℝ), 0, 0] : Fin 3 → ℝ) i ≠ 0).card :=
      Fintype.card_subtype _
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (![(4 : ℝ), 0, 0] : Fin 3 → ℝ) i ≠ 0) =
        {0} := by
      ext i
      fin_cases i <;> simp
    rw [hcard, hfilt, Finset.card_singleton]
  have hd_anti : Antitone ![(4 : ℝ), 0, 0] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have h0 : smallestEigenvalue L hL.isHermitian 0 = 0 := by
    rw [smallestEigenvalue_def]
    have hev := eigenvalues₀_diagonal_antitone hd_anti (2 : Fin 3)
    have heq : hL.isHermitian = isHermitian_diagonal _ := rfl
    change hL.isHermitian.eigenvalues₀ ((2 : Fin 3).cast (Fintype.card_fin 3).symm) = 0
    rw [heq, hev]
    simp
  exact ⟨hL, hrank, h0, by omega, by omega⟩

end Witnesses

end Matrix
