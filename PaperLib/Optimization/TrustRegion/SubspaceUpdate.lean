module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal-Column Subspace Updates and Regularized Projected Curvature

Layer 3 formalization of orthonormal-column basis matrices (`Sᵀ * S = 1`), max-correlation column
selection with deterministic least-index tie-breaking, exact single-column orthogonal residual
replacement, span containment and in-subspace sign-flip invariance, full-dimension specialization,
and regularized projected curvature matrices `B = (F * S)ᵀ * (F * S) + α • 1` with exact
incremental one-column / one-row updates.

## Main declarations

- **Orthonormal-column basis matrices**: `Optimization.HasOrthonormalCols` (`_def`, `_iff`,
  `_iff_col_dotProduct`, `_col_dotProduct`, `_col_dotProduct_self`, `_col_dotProduct_ne`, `_one`),
  `Optimization.HasOrthonormalCols.transpose_mulVec_mulVec`,
  `Optimization.HasOrthonormalCols.dotProduct_mulVec`,
  `Optimization.HasOrthonormalCols.norm_toLp_mulVec`,
  `Optimization.HasOrthonormalCols.mulVec_injective`,
  `Optimization.HasOrthonormalCols.mul_transpose_eq_one`,
  `Optimization.HasOrthonormalCols.range_mulVecLin_eq_top`.
- **Max-correlation selection & orthogonal column replacement**: `Optimization.maxAbsCorrIdx`
  (`_def`, `_spec`, `_le_of_eq`, `_coeff_ne_zero`), `Optimization.colResidual` (`_def`,
  `_eq_sub_updateCol_zero_mulVec`, `_dotProduct_col_eq_zero`, `_smul`, `_mulVec`,
  `_eq_zero_iff_mem_range_updateCol_zero`), `Optimization.replaceOrthonormalCol` (`_def`,
  `_of_eq_zero`, `_of_ne_zero`, `_col_ne`, `_col_self_of_ne_zero`,
  `hasOrthonormalCols_updateCol`, `hasOrthonormalCols_replaceOrthonormalCol`,
  `mem_range_replaceOrthonormalCol`, `replaceOrthonormalCol_mulVec`,
  `range_replaceOrthonormalCol_mulVec_eq`, `replaceOrthonormalCol_square`,
  `range_replaceOrthonormalCol_square_eq_top`).
- **Regularized projected curvature & incremental update**: `Optimization.ambientCurvature`
  (`_def`, `_isHermitian`, `_dotProduct_mulVec`, `_posDef`), `Optimization.reducedCurvature`
  (`_def`, `_empty`, `_isHermitian`, `_dotProduct_mulVec`, `_coercive`, `_posDef`,
  `_eq_conj_ambientCurvature`), `Optimization.reducedCurvature_updateCol_col`,
  `Optimization.reducedCurvature_updateCol_row`, `Optimization.reducedCurvature_updateCol_eq`,
  `Optimization.reducedCurvature_updateCol_of_ne`.
- **Concrete `[Nontrivial]` witnesses**: `Optimization.hasOrthonormalCols_fin3_fin2_witness`,
  `Optimization.not_hasOrthonormalCols_fin3_fin2_witness`,
  `Optimization.replaceOrthonormalCol_strict_span_change_witness`,
  `Optimization.replaceOrthonormalCol_sign_flip_invariance_witness`,
  `Optimization.reducedCurvature_updateCol_fin2_witness`.

## References

* Morteza Kimiaei, Roya Khalili-Amirabadi, Mohsen Jalaeian-Farimani, *A particle swarm
  optimization with a reduced-subspace trust-region safeguard for contact-rich controller
  tuning*, arXiv:2610.20032 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open Matrix

/-! ### Orthonormal-Column Basis Matrices -/

section OrthonormalCols

variable {n m : Type*}

/-- A real `n × m` matrix `S` has orthonormal columns when `Sᵀ * S = 1`. -/
def HasOrthonormalCols [Fintype n] [DecidableEq m] (S : Matrix n m ℝ) : Prop :=
  Sᵀ * S = 1

/-- Definitional unfolding of `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_def [Fintype n] [DecidableEq m] (S : Matrix n m ℝ) :
    HasOrthonormalCols S ↔ Sᵀ * S = 1 := Iff.rfl

@[simp, grind =]
theorem hasOrthonormalCols_iff [Fintype n] [DecidableEq m] (S : Matrix n m ℝ) :
    HasOrthonormalCols S ↔ Sᵀ * S = 1 := Iff.rfl

/-- Columnwise dot-product characterization of `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_iff_col_dotProduct [Fintype n] [DecidableEq m] (S : Matrix n m ℝ) :
    HasOrthonormalCols S ↔
      ∀ i j : m, dotProduct (fun r ↦ S r i) (fun r ↦ S r j) = if i = j then 1 else 0 := by
  rw [hasOrthonormalCols_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hij := congrFun (congrFun h i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using hij
  · ext i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using h i j

/-- For an orthonormal-column matrix, the dot product of columns `i` and `j` is `δᵢⱼ`. -/
theorem HasOrthonormalCols.col_dotProduct [Fintype n] [DecidableEq m] {S : Matrix n m ℝ}
    (hS : HasOrthonormalCols S) (i j : m) :
    dotProduct (fun r ↦ S r i) (fun r ↦ S r j) = if i = j then 1 else 0 :=
  (hasOrthonormalCols_iff_col_dotProduct S).mp hS i j

/-- Each column of an orthonormal-column matrix has unit squared Euclidean norm. -/
theorem HasOrthonormalCols.col_dotProduct_self [Fintype n] [DecidableEq m] {S : Matrix n m ℝ}
    (hS : HasOrthonormalCols S) (i : m) :
    dotProduct (fun r ↦ S r i) (fun r ↦ S r i) = 1 := by
  simpa using hS.col_dotProduct i i

/-- Distinct columns of an orthonormal-column matrix are orthogonal. -/
theorem HasOrthonormalCols.col_dotProduct_ne [Fintype n] [DecidableEq m] {S : Matrix n m ℝ}
    (hS : HasOrthonormalCols S) {i j : m} (hij : i ≠ j) :
    dotProduct (fun r ↦ S r i) (fun r ↦ S r j) = 0 := by
  simpa [hij] using hS.col_dotProduct i j

/-- The identity matrix has orthonormal columns. -/
theorem hasOrthonormalCols_one [Fintype n] [DecidableEq n] :
    HasOrthonormalCols (1 : Matrix n n ℝ) := by
  rw [hasOrthonormalCols_iff, Matrix.transpose_one, one_mul]

/-- Left-multiplying `S *ᵥ z` by `Sᵀ` recovers `z` when `S` has orthonormal columns. -/
theorem HasOrthonormalCols.transpose_mulVec_mulVec [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (z : m → ℝ) :
    Sᵀ.mulVec (S.mulVec z) = z := by
  rw [Matrix.mulVec_mulVec, (hasOrthonormalCols_iff S).mp hS, Matrix.one_mulVec]

/-- Orthonormal-column matrices preserve Euclidean dot products under `mulVec`. -/
theorem HasOrthonormalCols.dotProduct_mulVec [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (z w : m → ℝ) :
    dotProduct (S.mulVec z) (S.mulVec w) = dotProduct z w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.transpose_mulVec_mulVec]

private lemma norm_toLp_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖v i‖ ^ 2 = v i * v i
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma norm_toLp_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (dotProduct v v) := by
  rw [← norm_toLp_sq_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hnorm : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv (WithLp.toLp_injective 2 (by simpa using h0))
  rw [← norm_toLp_sq_eq_dotProduct]
  exact sq_pos_of_pos hnorm

/-- Orthonormal-column matrices are Euclidean `ℓ²`-isometries under `mulVec`. -/
theorem HasOrthonormalCols.norm_toLp_mulVec [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (z : m → ℝ) :
    ‖WithLp.toLp 2 (S.mulVec z)‖ = ‖WithLp.toLp 2 z‖ := by
  rw [norm_toLp_eq_sqrt_dotProduct, norm_toLp_eq_sqrt_dotProduct, hS.dotProduct_mulVec]

/-- Orthonormal-column matrices induce injective linear maps `mulVec`. -/
theorem HasOrthonormalCols.mulVec_injective [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) :
    Function.Injective S.mulVec := fun z₁ z₂ h ↦ by
  simpa only [hS.transpose_mulVec_mulVec] using congrArg Sᵀ.mulVec h

/-- Every square orthonormal-column matrix is orthogonal (`S * Sᵀ = 1`). -/
theorem HasOrthonormalCols.mul_transpose_eq_one [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : HasOrthonormalCols S) :
    S * Sᵀ = 1 :=
  mul_eq_one_comm.mpr ((hasOrthonormalCols_iff S).mp hS)

/-- Every square orthonormal-column matrix has full column span `⊤`. -/
theorem HasOrthonormalCols.range_mulVecLin_eq_top [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : HasOrthonormalCols S) :
    LinearMap.range S.mulVecLin = ⊤ := by
  ext d
  simp only [Submodule.mem_top, iff_true, LinearMap.mem_range, Matrix.mulVecLin_apply]
  exact ⟨Sᵀ.mulVec d, by rw [Matrix.mulVec_mulVec, hS.mul_transpose_eq_one, Matrix.one_mulVec]⟩

end OrthonormalCols

/-! ### Max-Correlation Column Selection and Single-Column Orthogonal Replacement -/

section SubspaceReplacement

variable {n m : Type*}

/-- The nonempty set of column indices attaining the maximum absolute correlation with `d`. -/
theorem maxAbsCorrSet_nonempty [Fintype n] [Fintype m] [Nonempty m]
    (S : Matrix n m ℝ) (d : n → ℝ) :
    (Finset.univ.filter fun i : m ↦
      |dotProduct (fun r ↦ S r i) d| =
        Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ |dotProduct (fun r ↦ S r k) d|)).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : m ↦ |dotProduct (fun r ↦ S r k) d|)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩

/-- The least index `j : m` maximizing the absolute column correlation `|(S · j) ⬝ᵥ d|`. -/
noncomputable def maxAbsCorrIdx [Fintype n] [Fintype m] [Nonempty m] [LinearOrder m]
    (S : Matrix n m ℝ) (d : n → ℝ) : m :=
  (Finset.univ.filter fun i : m ↦
    |dotProduct (fun r ↦ S r i) d| =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |dotProduct (fun r ↦ S r k) d|)).min'
    (maxAbsCorrSet_nonempty S d)

/-- Definitional unfolding of `maxAbsCorrIdx`. -/
theorem maxAbsCorrIdx_def [Fintype n] [Fintype m] [Nonempty m] [LinearOrder m]
    (S : Matrix n m ℝ) (d : n → ℝ) :
    maxAbsCorrIdx S d =
      (Finset.univ.filter fun i : m ↦
        |dotProduct (fun r ↦ S r i) d| =
          Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |dotProduct (fun r ↦ S r k) d|)).min'
        (maxAbsCorrSet_nonempty S d) := rfl

/-- `maxAbsCorrIdx S d` attains the maximum absolute column correlation against `d`. -/
theorem maxAbsCorrIdx_spec [Fintype n] [Fintype m] [Nonempty m] [LinearOrder m]
    (S : Matrix n m ℝ) (d : n → ℝ) (i : m) :
    |dotProduct (fun r ↦ S r i) d| ≤ |dotProduct (fun r ↦ S r (maxAbsCorrIdx S d)) d| := by
  have heq : |dotProduct (fun r ↦ S r (maxAbsCorrIdx S d)) d| =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |dotProduct (fun r ↦ S r k) d|) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (maxAbsCorrSet_nonempty S d))).2
  rw [heq]
  exact Finset.le_sup' (fun k ↦ |dotProduct (fun r ↦ S r k) d|) (Finset.mem_univ i)

/-- Deterministic least-index tie-breaking: any index achieving the same correlation as
`maxAbsCorrIdx S d` is at least `maxAbsCorrIdx S d`. -/
theorem maxAbsCorrIdx_le_of_eq [Fintype n] [Fintype m] [Nonempty m] [LinearOrder m]
    (S : Matrix n m ℝ) (d : n → ℝ) {i : m}
    (hi : |dotProduct (fun r ↦ S r i) d| = |dotProduct (fun r ↦ S r (maxAbsCorrIdx S d)) d|) :
    maxAbsCorrIdx S d ≤ i := by
  have hsup := (Finset.mem_filter.mp (Finset.min'_mem _ (maxAbsCorrSet_nonempty S d))).2
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.trans hsup⟩)

/-- For a nonzero in-subspace displacement `d = S *ᵥ z` with orthonormal columns `S`, the coordinate
selected by `maxAbsCorrIdx S d` is nonzero. -/
theorem maxAbsCorrIdx_coeff_ne_zero [Fintype n] [Fintype m] [Nonempty m] [LinearOrder m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) {z : m → ℝ} {d : n → ℝ}
    (hd : d = S.mulVec z) (hd0 : d ≠ 0) :
    z (maxAbsCorrIdx S d) ≠ 0 := by
  have hcorr : ∀ i : m, dotProduct (fun r ↦ S r i) d = z i := fun i ↦ by
    simpa only [hd, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using
      congrFun (hS.transpose_mulVec_mulVec z) i
  intro hz0
  apply hd0
  rw [hd]
  have hz_all : z = 0 := funext fun i ↦ by
    have hle := maxAbsCorrIdx_spec S d i
    rw [hcorr i, hcorr (maxAbsCorrIdx S d), hz0, abs_zero] at hle
    exact abs_nonpos_iff.mp hle
  rw [hz_all, Matrix.mulVec_zero]

/-- Orthogonal residual of `u` after removing projections onto all columns of `S` other than `j`. -/
def colResidual [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) : n → ℝ :=
  u - ∑ i ∈ Finset.univ.erase j, dotProduct (fun r ↦ S r i) u • (fun r ↦ S r i)

/-- Definitional unfolding of `colResidual`. -/
theorem colResidual_def [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) :
    colResidual S j u =
      u - ∑ i ∈ Finset.univ.erase j, dotProduct (fun r ↦ S r i) u • (fun r ↦ S r i) := rfl

/-- Exact matrix-projector formula `colResidual S j u = u - S_{-j} (S_{-j}ᵀ u)` with
`S_{-j} = Matrix.updateCol S j 0`. -/
theorem colResidual_eq_sub_updateCol_zero_mulVec [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) :
    colResidual S j u =
      u - (Matrix.updateCol S j 0).mulVec ((Matrix.updateCol S j 0)ᵀ.mulVec u) := by
  ext r
  simp only [colResidual_def, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Matrix.updateCol_self, Pi.zero_apply, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp only [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi), mul_comm]

/-- `colResidual S j` is homogeneous in the input vector `u`. -/
theorem colResidual_smul [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (c : ℝ) (u : n → ℝ) :
    colResidual S j (c • u) = c • colResidual S j u := by
  simp only [colResidual_eq_sub_updateCol_zero_mulVec, Matrix.mulVec_smul, smul_sub]

/-- When `S` has orthonormal columns, `colResidual S j u` is orthogonal to every column `i ≠ j`. -/
theorem colResidual_dotProduct_col_eq_zero [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) {i j : m} (hij : i ≠ j) (u : n → ℝ) :
    dotProduct (fun r ↦ S r i) (colResidual S j u) = 0 := by
  rw [colResidual_def, dotProduct_sub, dotProduct_sum]
  have hsum :
      ∑ k ∈ Finset.univ.erase j,
          dotProduct (fun r ↦ S r i) (dotProduct (fun r ↦ S r k) u • (fun r ↦ S r k)) =
        dotProduct (fun r ↦ S r i) u := by
    rw [Finset.sum_eq_single i]
    · rw [dotProduct_smul, smul_eq_mul, hS.col_dotProduct_self i, mul_one]
    · intro k _ hki
      rw [dotProduct_smul, smul_eq_mul, hS.col_dotProduct_ne (Ne.symm hki), mul_zero]
    · exact fun hi_not ↦ absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi_not
  rw [hsum, sub_self]

/-- Exact residual of an in-subspace vector `S *ᵥ z`: `colResidual S j (S *ᵥ z) = z j • S · j`. -/
theorem colResidual_mulVec [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (j : m) (z : m → ℝ) :
    colResidual S j (S.mulVec z) = z j • (fun r ↦ S r j) := by
  have hcorr : ∀ i : m, dotProduct (fun r ↦ S r i) (S.mulVec z) = z i := fun i ↦ by
    simpa only [Matrix.mulVec, Matrix.transpose_apply, dotProduct] using
      congrFun (hS.transpose_mulVec_mulVec z) i
  ext r
  simp only [colResidual_def, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcorr]
  have hmv : S.mulVec z r = ∑ i : m, z i * S r i := by
    simp only [Matrix.mulVec, dotProduct, mul_comm]
  rw [hmv, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_right]

/-- `colResidual S j u = 0` iff `u` lies in the span of the remaining columns
`Matrix.updateCol S j 0`. -/
theorem colResidual_eq_zero_iff_mem_range_updateCol_zero [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (j : m) (u : n → ℝ) :
    colResidual S j u = 0 ↔ u ∈ LinearMap.range (Matrix.updateCol S j 0).mulVecLin := by
  refine ⟨fun h0 ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · rw [colResidual_eq_sub_updateCol_zero_mulVec, sub_eq_zero] at h0
    exact ⟨(Matrix.updateCol S j 0)ᵀ.mulVec u, h0.symm⟩
  · subst hw
    let w' : m → ℝ := fun i ↦ if i = j then 0 else w i
    have hmv : (Matrix.updateCol S j 0).mulVecLin w = S.mulVec w' := by
      ext r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.updateCol_apply,
        Pi.zero_apply, w']
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [hij]
    rw [hmv, colResidual_mulVec hS j w']
    simp [w']

/-- Single-column orthogonal replacement: replaces column `j` of `S` with the normalized orthogonal
residual of `u` against the remaining columns, leaving `S` unchanged when the residual vanishes. -/
noncomputable def replaceOrthonormalCol [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) : Matrix n m ℝ :=
  if colResidual S j u = 0 then S
  else Matrix.updateCol S j ((‖WithLp.toLp 2 (colResidual S j u)‖)⁻¹ • colResidual S j u)

/-- Definitional unfolding of `replaceOrthonormalCol`. -/
theorem replaceOrthonormalCol_def [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) :
    replaceOrthonormalCol S j u =
      if colResidual S j u = 0 then S
      else Matrix.updateCol S j ((‖WithLp.toLp 2 (colResidual S j u)‖)⁻¹ • colResidual S j u) :=
  rfl

@[simp, grind =]
theorem replaceOrthonormalCol_of_eq_zero [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) (h0 : colResidual S j u = 0) :
    replaceOrthonormalCol S j u = S := by
  rw [replaceOrthonormalCol_def, ite_eq_left h0]

theorem replaceOrthonormalCol_of_ne_zero [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) (hne : colResidual S j u ≠ 0) :
    replaceOrthonormalCol S j u =
      Matrix.updateCol S j ((‖WithLp.toLp 2 (colResidual S j u)‖)⁻¹ • colResidual S j u) := by
  rw [replaceOrthonormalCol_def, ite_eq_right hne]

@[simp, grind =]
theorem replaceOrthonormalCol_col_ne [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) {j i : m} (u : n → ℝ) (hij : i ≠ j) (r : n) :
    replaceOrthonormalCol S j u r i = S r i := by
  by_cases h0 : colResidual S j u = 0
  · rw [replaceOrthonormalCol_of_eq_zero S j u h0]
  · rw [replaceOrthonormalCol_of_ne_zero S j u h0, Matrix.updateCol_ne hij]

@[simp, grind =]
theorem replaceOrthonormalCol_col_self_of_ne_zero [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) (u : n → ℝ) (hne : colResidual S j u ≠ 0) (r : n) :
    replaceOrthonormalCol S j u r j =
      (‖WithLp.toLp 2 (colResidual S j u)‖)⁻¹ * colResidual S j u r := by
  rw [replaceOrthonormalCol_of_ne_zero S j u hne, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]

/-- Replacing column `j` with an arbitrary unit vector orthogonal to all remaining columns
preserves `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_updateCol [Fintype n] [DecidableEq m] {S : Matrix n m ℝ}
    (hS : HasOrthonormalCols S) (j : m) {v : n → ℝ}
    (hv_norm : dotProduct v v = 1)
    (hv_orth : ∀ i : m, i ≠ j → dotProduct (fun r ↦ S r i) v = 0) :
    HasOrthonormalCols (Matrix.updateCol S j v) := by
  rw [hasOrthonormalCols_iff_col_dotProduct]
  intro i k
  by_cases hij : i = j <;> by_cases hkj : k = j
  · subst hij; subst hkj; simpa [Matrix.updateCol_self] using hv_norm
  · subst hij
    have hdot : dotProduct v (fun r ↦ S r k) = 0 := by rw [dotProduct_comm]; exact hv_orth k hkj
    simpa [Matrix.updateCol_self, Matrix.updateCol_ne hkj, Ne.symm hkj] using hdot
  · subst hkj; simpa [Matrix.updateCol_self, Matrix.updateCol_ne hij, hij] using hv_orth i hij
  · simpa [Matrix.updateCol_ne hij, Matrix.updateCol_ne hkj] using hS.col_dotProduct i k

/-- Single-column orthogonal replacement preserves column orthonormality unconditionally. -/
theorem hasOrthonormalCols_replaceOrthonormalCol [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (j : m) (u : n → ℝ) :
    HasOrthonormalCols (replaceOrthonormalCol S j u) := by
  by_cases h0 : colResidual S j u = 0
  · rwa [replaceOrthonormalCol_of_eq_zero S j u h0]
  · rw [replaceOrthonormalCol_of_ne_zero S j u h0]
    set res := colResidual S j u
    have hnorm_ne : ‖WithLp.toLp 2 res‖ ≠ 0 := by
      rw [norm_toLp_eq_sqrt_dotProduct]
      exact (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero h0)).ne'
    refine hasOrthonormalCols_updateCol hS j ?_ fun i hij ↦ ?_
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← norm_toLp_sq_eq_dotProduct]
      field_simp [hnorm_ne]
    · rw [dotProduct_smul, smul_eq_mul, colResidual_dotProduct_col_eq_zero hS hij u, mul_zero]

/-- Whenever `colResidual S j u ≠ 0`, the updated basis span contains `u` (without even needing
column orthonormality of `S`). -/
theorem mem_range_replaceOrthonormalCol [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) {u : n → ℝ} (hne : colResidual S j u ≠ 0) :
    u ∈ LinearMap.range (replaceOrthonormalCol S j u).mulVecLin := by
  set res := colResidual S j u
  have hnorm_ne : ‖WithLp.toLp 2 res‖ ≠ 0 := by
    rw [norm_toLp_eq_sqrt_dotProduct]
    exact (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hne)).ne'
  refine ⟨fun i ↦ if i = j then ‖WithLp.toLp 2 res‖ else dotProduct (fun r ↦ S r i) u, ?_⟩
  ext r
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj_term : replaceOrthonormalCol S j u r j * ‖WithLp.toLp 2 res‖ = res r := by
    rw [replaceOrthonormalCol_col_self_of_ne_zero S j u hne, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hnorm_ne, one_mul]
  have herase_term :
      ∑ i ∈ Finset.univ.erase j, replaceOrthonormalCol S j u r i *
          (if i = j then ‖WithLp.toLp 2 res‖ else dotProduct (fun r' ↦ S r' i) u) =
        ∑ i ∈ Finset.univ.erase j, dotProduct (fun r' ↦ S r' i) u * S r i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp only [ite_eq_right hij, replaceOrthonormalCol_col_ne S u hij, mul_comm]
  rw [ite_eq_left rfl, hj_term, herase_term]
  have hres_r :
      res r = u r - ∑ i ∈ Finset.univ.erase j, dotProduct (fun r' ↦ S r' i) u * S r i := by
    simp [res, colResidual_def, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hres_r, sub_add_cancel]

/-- Exact in-subspace sign-flip formula: for `d = S *ᵥ z` with `z j ≠ 0` and any `c > 0`,
`replaceOrthonormalCol S j (c • d)` replaces column `j` by `Real.sign (z j) • (S · j)`. -/
theorem replaceOrthonormalCol_mulVec [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (j : m) {z : m → ℝ} (hzj : z j ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    replaceOrthonormalCol S j (c • S.mulVec z) =
      Matrix.updateCol S j (Real.sign (z j) • (fun r ↦ S r j)) := by
  have hres : colResidual S j (c • S.mulVec z) = (c * z j) • (fun r ↦ S r j) := by
    rw [colResidual_smul, colResidual_mulVec hS j z, smul_smul]
  have hcol_norm : ‖WithLp.toLp 2 (fun r ↦ S r j)‖ = 1 := by
    rw [norm_toLp_eq_sqrt_dotProduct, hS.col_dotProduct_self j, Real.sqrt_one]
  have hres_ne : colResidual S j (c • S.mulVec z) ≠ 0 := by
    intro h0
    have hdot : dotProduct (fun r ↦ S r j) (colResidual S j (c • S.mulVec z)) = 0 := by
      rw [h0, dotProduct_zero]
    rw [hres, dotProduct_smul, smul_eq_mul, hS.col_dotProduct_self j, mul_one] at hdot
    exact mul_ne_zero hc.ne' hzj hdot
  rw [replaceOrthonormalCol_of_ne_zero S j _ hres_ne, hres]
  have hnorm_res : ‖WithLp.toLp 2 ((c * z j) • (fun r ↦ S r j))‖ = |c * z j| := by
    rw [show WithLp.toLp 2 ((c * z j) • (fun r ↦ S r j)) =
          (c * z j) • WithLp.toLp 2 (fun r ↦ S r j) from rfl,
      norm_smul, Real.norm_eq_abs, hcol_norm, mul_one]
  rw [hnorm_res, smul_smul]
  congr 1
  rw [abs_mul, abs_of_pos hc]
  obtain hneg | hpos := lt_or_gt_of_ne hzj
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]; field_simp [hc.ne', hzj]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos]; field_simp [hc.ne', hzj]

/-- Scaling column `j` by any nonzero scalar preserves the column span of a matrix. -/
private lemma range_updateCol_smul_eq [Fintype m] [DecidableEq m]
    (S : Matrix n m ℝ) (j : m) {a : ℝ} (ha : a ≠ 0) :
    LinearMap.range (Matrix.updateCol S j (a • (fun r ↦ S r j))).mulVecLin =
      LinearMap.range S.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · subst hw
    refine ⟨fun i ↦ if i = j then a * w j else w i,
      funext fun r ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, ↓reduceIte]; ring
    · simp only [Matrix.updateCol_ne hij, ite_eq_right hij]
  · subst hw
    refine ⟨fun i ↦ if i = j then a⁻¹ * w j else w i,
      funext fun r ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      rw [mul_assoc, ← mul_assoc (S r i), mul_comm (S r i) a⁻¹, mul_assoc, ← mul_assoc a a⁻¹,
        mul_inv_cancel₀ ha, one_mul]
    · simp only [Matrix.updateCol_ne hij, ite_eq_right hij]

/-- Span invariance under in-subspace (trust-region) displacements: replacing column `j` using
`c • (S *ᵥ z)` (`c > 0`, `z j ≠ 0`) leaves the column span of `S` unchanged. -/
theorem range_replaceOrthonormalCol_mulVec_eq [Fintype n] [Fintype m] [DecidableEq m]
    {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (j : m) {z : m → ℝ} (hzj : z j ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    LinearMap.range (replaceOrthonormalCol S j (c • S.mulVec z)).mulVecLin =
      LinearMap.range S.mulVecLin := by
  rw [replaceOrthonormalCol_mulVec hS j hzj hc]
  exact range_updateCol_smul_eq S j (mt Real.sign_eq_zero_iff.mp hzj)

/-- Full-dimension (`m = n`) specialization: for any square orthonormal-column matrix `S` and any
`d` with `(Sᵀ *ᵥ d) j ≠ 0`, `replaceOrthonormalCol S j d` reduces to a column sign flip. -/
theorem replaceOrthonormalCol_square [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : HasOrthonormalCols S) (j : m) {d : m → ℝ}
    (hdj : (Sᵀ.mulVec d) j ≠ 0) :
    replaceOrthonormalCol S j d =
      Matrix.updateCol S j (Real.sign ((Sᵀ.mulVec d) j) • (fun r ↦ S r j)) := by
  have hd_eq : (1 : ℝ) • S.mulVec (Sᵀ.mulVec d) = d := by
    rw [one_smul, Matrix.mulVec_mulVec, hS.mul_transpose_eq_one, Matrix.one_mulVec]
  simpa only [hd_eq] using replaceOrthonormalCol_mulVec hS j hdj zero_lt_one

/-- Full-dimension span invariance: the column span remains `⊤` after `replaceOrthonormalCol`. -/
theorem range_replaceOrthonormalCol_square_eq_top [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : HasOrthonormalCols S) (j : m) (d : m → ℝ) :
    LinearMap.range (replaceOrthonormalCol S j d).mulVecLin = ⊤ :=
  (hasOrthonormalCols_replaceOrthonormalCol hS j d).range_mulVecLin_eq_top

end SubspaceReplacement

/-! ### Regularized Projected Curvature and Incremental One-Column Update -/

section ProjectedCurvature

variable {p n m : Type*}

/-- Regularized ambient curvature operator `Fᵀ * F + α • 1`. -/
def ambientCurvature [Fintype p] [DecidableEq n] (F : Matrix p n ℝ) (α : ℝ) : Matrix n n ℝ :=
  Fᵀ * F + α • (1 : Matrix n n ℝ)

/-- Definitional unfolding of `ambientCurvature`. -/
theorem ambientCurvature_def [Fintype p] [DecidableEq n] (F : Matrix p n ℝ) (α : ℝ) :
    ambientCurvature F α = Fᵀ * F + α • (1 : Matrix n n ℝ) := rfl

/-- Regularized reduced curvature matrix `(F * S)ᵀ * (F * S) + α • 1`. -/
def reducedCurvature [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (α : ℝ) : Matrix m m ℝ :=
  (F * S)ᵀ * (F * S) + α • (1 : Matrix m m ℝ)

/-- Definitional unfolding of `reducedCurvature`. -/
theorem reducedCurvature_def [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (α : ℝ) :
    reducedCurvature F S α = (F * S)ᵀ * (F * S) + α • (1 : Matrix m m ℝ) := rfl

/-- When the factor row index `p` is empty, `reducedCurvature F S α` collapses to `α • 1`. -/
@[simp, grind =]
theorem reducedCurvature_empty [Fintype p] [IsEmpty p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (α : ℝ) :
    reducedCurvature F S α = α • (1 : Matrix m m ℝ) := by
  have hzero : (F * S)ᵀ * (F * S) = 0 := by ext i j; simp [Matrix.mul_apply]
  rw [reducedCurvature_def, hzero, zero_add]

/-- The ambient curvature matrix `Fᵀ * F + α • 1` is Hermitian (real symmetric). -/
theorem ambientCurvature_isHermitian [Fintype p] [DecidableEq n]
    (F : Matrix p n ℝ) (α : ℝ) :
    (ambientCurvature F α).IsHermitian := by
  rw [ambientCurvature_def, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Exact quadratic-form expansion of `ambientCurvature F α`. -/
theorem ambientCurvature_dotProduct_mulVec [Fintype p] [Fintype n] [DecidableEq n]
    (F : Matrix p n ℝ) (α : ℝ) (x : n → ℝ) :
    dotProduct x ((ambientCurvature F α).mulVec x) =
      dotProduct (F.mulVec x) (F.mulVec x) + α * dotProduct x x := by
  rw [ambientCurvature_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- For every `α > 0`, `ambientCurvature F α` is positive definite. -/
theorem ambientCurvature_posDef [Fintype p] [Finite n] [DecidableEq n]
    (F : Matrix p n ℝ) {α : ℝ} (hα : 0 < α) :
    (ambientCurvature F α).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ambientCurvature_isHermitian F α) fun x hx ↦ ?_
  simp only [star_trivial, ambientCurvature_dotProduct_mulVec]
  exact add_pos_of_nonneg_of_pos (dotProduct_self_nonneg (F.mulVec x))
    (mul_pos hα (dotProduct_self_pos_of_ne_zero hx))

/-- The reduced curvature matrix `(F * S)ᵀ * (F * S) + α • 1` is Hermitian (real symmetric). -/
theorem reducedCurvature_isHermitian [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (α : ℝ) :
    (reducedCurvature F S α).IsHermitian :=
  ambientCurvature_isHermitian (F * S) α

/-- Exact quadratic-form identity for `reducedCurvature F S α`. -/
theorem reducedCurvature_dotProduct_mulVec [Fintype p] [Fintype n] [Fintype m] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (α : ℝ) (z : m → ℝ) :
    dotProduct z ((reducedCurvature F S α).mulVec z) =
      dotProduct ((F * S).mulVec z) ((F * S).mulVec z) + α * dotProduct z z :=
  ambientCurvature_dotProduct_mulVec (F * S) α z

/-- Coercivity lower bound: `α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (reducedCurvature F S α *ᵥ z)`. -/
theorem reducedCurvature_coercive [Fintype p] [Fintype n] [Fintype m] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (α : ℝ) (z : m → ℝ) :
    α * dotProduct z z ≤ dotProduct z ((reducedCurvature F S α).mulVec z) := by
  rw [reducedCurvature_dotProduct_mulVec]
  linarith [dotProduct_self_nonneg ((F * S).mulVec z)]

/-- For every `α > 0`, `reducedCurvature F S α` is positive definite. -/
theorem reducedCurvature_posDef [Fintype p] [Fintype n] [Finite m] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) {α : ℝ} (hα : 0 < α) :
    (reducedCurvature F S α).PosDef :=
  ambientCurvature_posDef (F * S) hα

/-- Exact projection identity: whenever `S` has orthonormal columns,
`reducedCurvature F S α = Sᵀ * ambientCurvature F α * S`. -/
theorem reducedCurvature_eq_conj_ambientCurvature [Fintype p] [Fintype n] [DecidableEq n]
    [DecidableEq m] (F : Matrix p n ℝ) {S : Matrix n m ℝ} (hS : HasOrthonormalCols S) (α : ℝ) :
    reducedCurvature F S α = Sᵀ * ambientCurvature F α * S := by
  rw [reducedCurvature_def, ambientCurvature_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (hasOrthonormalCols_iff S).mp hS,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Updated column `j` of `reducedCurvature F (Matrix.updateCol S j sNew) α` in terms of
`T⁺ = Matrix.updateCol (F * S) j (F *ᵥ sNew)`. -/
theorem reducedCurvature_updateCol_col [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (j : m) (sNew : n → ℝ) (α : ℝ) (i : m) :
    reducedCurvature F (Matrix.updateCol S j sNew) α i j =
      dotProduct (fun r ↦ Matrix.updateCol (F * S) j (F.mulVec sNew) r i)
        (fun r ↦ Matrix.updateCol (F * S) j (F.mulVec sNew) r j) + (if i = j then α else 0) := by
  rw [reducedCurvature_def, Matrix.mul_updateCol]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, dotProduct, mul_ite, mul_one, mul_zero]

/-- Symmetry of the updated row and column `j` of `reducedCurvature`. -/
theorem reducedCurvature_updateCol_row [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (j : m) (sNew : n → ℝ) (α : ℝ) (i : m) :
    reducedCurvature F (Matrix.updateCol S j sNew) α j i =
      reducedCurvature F (Matrix.updateCol S j sNew) α i j := by
  have hsym := Matrix.isHermitian_iff_isSymm.mp
    (reducedCurvature_isHermitian F (Matrix.updateCol S j sNew) α)
  exact congrFun (congrFun hsym i) j

/-- Combined exact incremental update formulas for row and column `j` of `reducedCurvature`. -/
theorem reducedCurvature_updateCol_eq [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) (j : m) (sNew : n → ℝ) (α : ℝ) (i : m) :
    reducedCurvature F (Matrix.updateCol S j sNew) α i j =
        dotProduct (fun r ↦ Matrix.updateCol (F * S) j (F.mulVec sNew) r i)
          (fun r ↦ Matrix.updateCol (F * S) j (F.mulVec sNew) r j) + (if i = j then α else 0) ∧
      reducedCurvature F (Matrix.updateCol S j sNew) α j i =
        reducedCurvature F (Matrix.updateCol S j sNew) α i j :=
  ⟨reducedCurvature_updateCol_col F S j sNew α i,
    reducedCurvature_updateCol_row F S j sNew α i⟩

/-- Principal submatrix invariance: all entries `(i, l)` with `i ≠ j` and `l ≠ j` of
`reducedCurvature` are unchanged when column `j` of `S` is replaced. -/
theorem reducedCurvature_updateCol_of_ne [Fintype p] [Fintype n] [DecidableEq m]
    (F : Matrix p n ℝ) (S : Matrix n m ℝ) {j i l : m} (hij : i ≠ j) (hlj : l ≠ j)
    (sNew : n → ℝ) (α : ℝ) :
    reducedCurvature F (Matrix.updateCol S j sNew) α i l = reducedCurvature F S α i l := by
  rw [reducedCurvature_def, reducedCurvature_def, Matrix.mul_updateCol]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.updateCol_ne hij, Matrix.updateCol_ne hlj]

end ProjectedCurvature

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: the first two standard basis vectors in `ℝ³` form an
orthonormal-column `3 × 2` matrix. -/
theorem hasOrthonormalCols_fin3_fin2_witness :
    ∃ S : Matrix (Fin 3) (Fin 2) ℝ, HasOrthonormalCols S := by
  refine ⟨Matrix.of fun r i ↦ if r.val = i.val then 1 else 0, ?_⟩
  rw [hasOrthonormalCols_iff_col_dotProduct]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_three]

/-- Negative non-tautology witness: a `3 × 2` matrix with two identical unit columns fails
`HasOrthonormalCols`. -/
theorem not_hasOrthonormalCols_fin3_fin2_witness :
    ∃ S : Matrix (Fin 3) (Fin 2) ℝ, ¬ HasOrthonormalCols S := by
  refine ⟨Matrix.of fun r _ ↦ if r = 0 then 1 else 0, fun h ↦ ?_⟩
  have h01 := h.col_dotProduct_ne (show (0 : Fin 2) ≠ 1 by decide)
  simp [dotProduct] at h01

/-- Strict span-change witness on `Fin 3 × Fin 2`: replacing column `0` of `[e₁, e₂]` with the
out-of-subspace direction `d = (0, 0, 1)` preserves orthonormality, places `d` in the new span,
and strictly changes the column span. -/
theorem replaceOrthonormalCol_strict_span_change_witness :
    let S : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r i ↦ if r.val = i.val then 1 else 0
    let d : Fin 3 → ℝ := fun r ↦ if r = 2 then 1 else 0
    HasOrthonormalCols S ∧
      d ∉ LinearMap.range S.mulVecLin ∧
      HasOrthonormalCols (replaceOrthonormalCol S 0 d) ∧
      d ∈ LinearMap.range (replaceOrthonormalCol S 0 d).mulVecLin ∧
      LinearMap.range (replaceOrthonormalCol S 0 d).mulVecLin ≠ LinearMap.range S.mulVecLin := by
  intro S d
  have hS : HasOrthonormalCols S := by
    rw [hasOrthonormalCols_iff_col_dotProduct]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [S, dotProduct, Fin.sum_univ_three]
  have hd_not : d ∉ LinearMap.range S.mulVecLin := by
    rintro ⟨z, hz⟩
    have h2 := congrFun hz 2
    simp [S, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
  have hres_ne : colResidual S 0 d ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    simp [S, d, colResidual_def, dotProduct, Fin.sum_univ_two] at h2
  have hmem : d ∈ LinearMap.range (replaceOrthonormalCol S 0 d).mulVecLin :=
    mem_range_replaceOrthonormalCol S 0 hres_ne
  refine ⟨hS, hd_not, hasOrthonormalCols_replaceOrthonormalCol hS 0 d, hmem, fun heq ↦ ?_⟩
  exact hd_not (heq ▸ hmem)

/-- In-subspace sign-flip witness on `Fin 3 × Fin 2`: for `d = (0, -2, 0) = S *ᵥ (0, -2)`,
`maxAbsCorrIdx S d = 1`, `replaceOrthonormalCol S 1 d` flips column `1` to `-e₂`, and preserves
the column span identically. -/
theorem replaceOrthonormalCol_sign_flip_invariance_witness :
    let S : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r i ↦ if r.val = i.val then 1 else 0
    let z : Fin 2 → ℝ := fun i ↦ if i = 1 then -2 else 0
    let d : Fin 3 → ℝ := S.mulVec z
    maxAbsCorrIdx S d = 1 ∧
      replaceOrthonormalCol S (maxAbsCorrIdx S d) d =
        Matrix.updateCol S 1 ((-1 : ℝ) • (fun r ↦ S r 1)) ∧
      LinearMap.range (replaceOrthonormalCol S (maxAbsCorrIdx S d) d).mulVecLin =
        LinearMap.range S.mulVecLin := by
  intro S z d
  have hS : HasOrthonormalCols S := by
    rw [hasOrthonormalCols_iff_col_dotProduct]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [S, dotProduct, Fin.sum_univ_three]
  have hcorr0 : dotProduct (fun r ↦ S r 0) d = 0 := by
    have := congrFun (hS.transpose_mulVec_mulVec z) 0
    simpa [d, z, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using this
  have hcorr1 : dotProduct (fun r ↦ S r 1) d = -2 := by
    have := congrFun (hS.transpose_mulVec_mulVec z) 1
    simpa [d, z, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using this
  have hidx : maxAbsCorrIdx S d = 1 := by
    have hle := maxAbsCorrIdx_spec S d 1
    by_contra hne
    have h0 : maxAbsCorrIdx S d = 0 := by
      have hlt := (maxAbsCorrIdx S d).isLt
      have hv : (maxAbsCorrIdx S d).val ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
      exact Fin.ext (by omega)
    rw [h0, hcorr0, hcorr1] at hle
    norm_num at hle
  have hz1 : z 1 ≠ 0 := by norm_num [z]
  have hd_smul : d = (1 : ℝ) • S.mulVec z := by simp [d]
  refine ⟨hidx, ?_, ?_⟩
  · rw [hidx, hd_smul, replaceOrthonormalCol_mulVec hS 1 hz1 zero_lt_one]
    have hsign : Real.sign (z 1) = -1 := Real.sign_of_neg (by norm_num [z])
    rw [hsign]
  · rw [hidx, hd_smul]
    exact range_replaceOrthonormalCol_mulVec_eq hS 1 hz1 zero_lt_one

/-- Concrete `Fin 2` incremental curvature update witness: verifies `PosDef`, exact off-index
invariance `(B⁺) 1 1 = B 1 1`, and exact updated column/row entries after replacing column `0`. -/
theorem reducedCurvature_updateCol_fin2_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (i.val + 1 : ℝ) else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let sNew : Fin 2 → ℝ := fun r ↦ if r = 0 then 0 else 1
    (reducedCurvature F S 1).PosDef ∧
      (reducedCurvature F (Matrix.updateCol S 0 sNew) 1).PosDef ∧
      reducedCurvature F (Matrix.updateCol S 0 sNew) 1 1 1 = reducedCurvature F S 1 1 1 ∧
      reducedCurvature F (Matrix.updateCol S 0 sNew) 1 0 0 = 5 ∧
      reducedCurvature F (Matrix.updateCol S 0 sNew) 1 1 0 = 4 ∧
      reducedCurvature F (Matrix.updateCol S 0 sNew) 1 0 1 = 4 := by
  intro F S sNew
  refine ⟨reducedCurvature_posDef F S zero_lt_one,
    reducedCurvature_posDef F (Matrix.updateCol S 0 sNew) zero_lt_one,
    reducedCurvature_updateCol_of_ne F S (by decide) (by decide) sNew 1, ?_, ?_, ?_⟩
  · rw [reducedCurvature_updateCol_col]
    simp [F, S, sNew, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  · rw [reducedCurvature_updateCol_col]
    simp [F, S, sNew, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  · rw [reducedCurvature_updateCol_row, reducedCurvature_updateCol_col]
    simp [F, S, sNew, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num

end Witnesses

end Optimization
