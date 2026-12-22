module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Contraction–PSD Trace Bound and Stiefel Positive Semidefinite Trace Lower Bounds

Trace inequalities for positive semidefinite matrices under contractions and on the real Stiefel
manifold `Matrix.stiefelMatrixSet`:

1. **Contraction–PSD trace bound** (`Matrix.trace_mul_le_trace_of_opNorm_le_one_of_posSemidef`):
   for a real matrix `M` with `L²` operator norm `‖M‖ ≤ 1` and symmetric positive semidefinite `S`,
   `tr(M * S) ≤ tr(S)`.
2. **Stiefel quadratic trace minimum-eigenvalue lower bound**
   (`Matrix.trace_transpose_mul_posSemidef_ge_mul_eigenvalues₀`): for symmetric positive
   semidefinite `A : Matrix ι ι ℝ`, `0 < k`, and `U ∈ Matrix.stiefelMatrixSet ι (Fin k)`,
   `k * λ_{card ι - 1}(A) ≤ tr(Uᵀ * A * U)`.
3. **Strict positivity of Stiefel quadratic trace under rank condition**
   (`Matrix.trace_transpose_mul_posSemidef_pos_of_rank_gt`): if `A : Matrix ι ι ℝ` is symmetric
   positive semidefinite with `Fintype.card ι - k < A.rank` and `0 < k`, then `tr(Uᵀ * A * U) > 0`
   for every `U ∈ Matrix.stiefelMatrixSet ι (Fin k)`.

## Main declarations

- `Matrix.trace_mul_le_trace_of_opNorm_le_one_of_posSemidef`
- `Matrix.trace_transpose_mul_posSemidef_ge_mul_eigenvalues₀`
- `Matrix.trace_transpose_mul_posSemidef_pos_of_rank_gt`

- R. Bhatia, *Matrix Analysis*, Springer, 1997, Corollary III.1.2 & Theorem III.2.1; companion
  outline.

## References

* Li Wang, Lei-Hong Zhang, Ren-Cang Li, *An NEPv Approach for Feature Selection via Orthogonal
  OCCA with the (2,1)-norm Regularization*, arXiv:2502.18633 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- For any real matrix `M` with `L²` operator norm `‖M‖ ≤ 1` and any symmetric positive
semidefinite real matrix `S`, the trace of `M * S` satisfies `(M * S).trace ≤ S.trace`. -/
theorem trace_mul_le_trace_of_opNorm_le_one_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M S : Matrix ι ι ℝ} (hM : ‖M‖ ≤ 1) (hS : S.PosSemidef) :
    (M * S).trace ≤ S.trace := by
  calc (M * S).trace
      = (S * M).trace := trace_mul_comm M S
    _ ≤ |(S * M).trace| := le_abs_self _
    _ ≤ S.nuclearNorm := abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hM
    _ = S.trace := nuclearNorm_of_posSemidef hS

/-- For a symmetric positive semidefinite matrix `A : Matrix ι ι ℝ`, `0 < k`, and
`U ∈ Matrix.stiefelMatrixSet ι (Fin k)`, the compressed trace `(Uᵀ * A * U).trace` is bounded
below by `k * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, _⟩`. -/
theorem trace_transpose_mul_posSemidef_ge_mul_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (hk : 0 < k) :
    (k : ℝ) * hA.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, by
          have hUU : Uᴴ * U = 1 := by
            simpa [conjTranspose_eq_transpose_of_trivial] using
              isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
          have hkn : k ≤ Fintype.card ι := by
            simpa using (TauCeti.interlaces_iff.mp
              (hA.isHermitian.interlaces_eigenvalues₀_conjTranspose_mul_mul hUU)).1
          omega⟩ ≤
      (Uᵀ * A * U).trace := by
  have hUU : Uᴴ * U = 1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
  obtain ⟨hkn', _, hlow⟩ := TauCeti.interlaces_iff.mp
    (hA.isHermitian.interlaces_eigenvalues₀_conjTranspose_mul_mul hUU)
  have hkn : k ≤ Fintype.card ι := by simpa using hkn'
  have hUAU_herm : (Uᴴ * A * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hA.isHermitian
  have htr : (Uᵀ * A * U).trace = ∑ j : Fin (Fintype.card (Fin k)), hUAU_herm.eigenvalues₀ j := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hUAU_herm.sum_eigenvalues₀_eq_re_trace.symm
  rw [htr]
  calc (k : ℝ) * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩
      = ∑ _j : Fin (Fintype.card (Fin k)),
          hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ j : Fin (Fintype.card (Fin k)), hUAU_herm.eigenvalues₀ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj := hlow j ⟨(j : ℕ) + (Fintype.card ι - Fintype.card (Fin k)), by
          have := j.isLt; simp only [Fintype.card_fin] at this ⊢; omega⟩ rfl
        have hmono : hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ ≤
            hA.isHermitian.eigenvalues₀
              ⟨(j : ℕ) + (Fintype.card ι - Fintype.card (Fin k)), by
                have := j.isLt; simp only [Fintype.card_fin] at this ⊢; omega⟩ :=
          hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by
            have := j.isLt; simp only [Fintype.card_fin] at this ⊢; omega))
        exact hmono.trans hj

/-- If `A : Matrix ι ι ℝ` is symmetric positive semidefinite with `Fintype.card ι - k < A.rank`
and `0 < k`, then `tr(Uᵀ * A * U) > 0` for every `U ∈ Matrix.stiefelMatrixSet ι (Fin k)`. -/
theorem trace_transpose_mul_posSemidef_pos_of_rank_gt
    {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (hk : 0 < k) (hrank : Fintype.card ι - k < A.rank) :
    0 < (Uᵀ * A * U).trace := by
  classical
  have hUU : Uᴴ * U = 1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
  obtain ⟨hkn', _, hlow⟩ := TauCeti.interlaces_iff.mp
    (hA.isHermitian.interlaces_eigenvalues₀_conjTranspose_mul_mul hUU)
  have hkn : k ≤ Fintype.card ι := by simpa using hkn'
  have hlam_pos : 0 < hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - k, by omega⟩ :=
    (hA.eigenvalues₀_pos_iff ⟨Fintype.card ι - k, by omega⟩).mpr hrank
  have hUAU_psd : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have hUAU_herm : (Uᴴ * A * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hA.isHermitian
  have htr : (Uᵀ * A * U).trace = ∑ j : Fin (Fintype.card (Fin k)), hUAU_herm.eigenvalues₀ j := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hUAU_herm.sum_eigenvalues₀_eq_re_trace.symm
  rw [htr]
  refine Finset.sum_pos' (fun j _ ↦ hUAU_psd.eigenvalues₀_nonneg j)
    ⟨⟨0, by simp [hk]⟩, Finset.mem_univ _, ?_⟩
  have hj := hlow ⟨0, by simp [hk]⟩ ⟨Fintype.card ι - k, by omega⟩ (by simp)
  exact hlam_pos.trans_le hj

end Matrix
