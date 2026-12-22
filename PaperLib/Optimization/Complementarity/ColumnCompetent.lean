module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.Optimization.Complementarity.QMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Column Competent Matrices, Structured Tensors, and Tensor Complementarity

This module develops the theory of column competent matrices (`Matrix.IsColumnCompetent`),
Xu's (1999) local `w`-uniqueness and finiteness characterization for linear complementarity
problems, structured tensor classes for tensor complementarity problems
(`CubicTensor.IsTCPSolution`, `CubicTensor.IsColumnCompetent`, `CubicTensor.IsColumnAdequate`,
`CubicTensor.IsNondegenerate`, `CubicTensor.IsRTensor`, `CubicTensor.IsR0Tensor`,
`CubicTensor.IsRowDiagonal`), Shao–You's (2016) row-diagonal factorization, and invariance,
inheritance, and local `ω`-uniqueness theorems for column competent tensors.

## Main declarations

- **Column competent matrices and Xu's theorem**:
  `Matrix.IsColumnCompetent`, `Complementarity.IsWSolution`, `Complementarity.wSolutionSet`,
  `Complementarity.IsLocallyWUnique`, `Matrix.IsColumnCompetent.submatrix`,
  `Matrix.isColumnCompetent_fromBlocks_zero_left`,
  `Matrix.IsColumnCompetent.finite_wSolutionSet`,
  `Complementarity.isLocallyWUnique_of_finite_wSolutionSet`,
  `Matrix.isColumnCompetent_of_forall_isLocallyWUnique`,
  `Matrix.isColumnCompetent_tfae`.
- **Tensor complementarity problems and structured tensor classes**:
  `CubicTensor.IsTCPSolution`, `CubicTensor.tcpFeasibleSet`, `CubicTensor.tcpSolutionSet`,
  `CubicTensor.IsOmegaSolution`, `CubicTensor.omegaSolutionSet`,
  `CubicTensor.IsLocallyOmegaUnique`, `CubicTensor.IsColumnCompetent`,
  `CubicTensor.IsColumnAdequate`, `CubicTensor.IsNondegenerate`, `CubicTensor.IsRTensor`,
  `CubicTensor.IsR0Tensor`, `CubicTensor.majorizationMatrix`, `CubicTensor.IsRowDiagonal`,
  `CubicTensor.leftMatrixMul`, `CubicTensor.rightMatrixMul`,
  `CubicTensor.isRowDiagonal_iff_eq_leftMatrixMul_identity`.
- **Structural and local `ω`-uniqueness properties of column competent tensors**:
  `CubicTensor.IsColumnCompetent.principalSubtensor`,
  `CubicTensor.IsColumnCompetent.isPrincipalSubtensor`,
  `CubicTensor.isColumnCompetent_leftMatrixMul_rightMatrixMul_diagonal_iff`,
  `CubicTensor.IsColumnCompetent.diagonal_conj`, `CubicTensor.isColumnCompetent_perm_iff`,
  `CubicTensor.IsColumnAdequate.isColumnCompetent`,
  `CubicTensor.IsColumnCompetent.isColumnAdequate_of_isPosSemidef`,
  `CubicTensor.isColumnCompetent_iff_kerHadamardContract_eq_kerVecContract`,
  `CubicTensor.IsNondegenerate.isR0Tensor`, `CubicTensor.IsNondegenerate.isColumnCompetent`,
  `CubicTensor.IsRowDiagonal.isColumnCompetent_iff_majorizationMatrix`,
  `CubicTensor.IsRowDiagonal.isColumnCompetent_of_majorizationMatrix`,
  `CubicTensor.IsRowDiagonal.even_tfae_omegaSolution`,
  `CubicTensor.IsRowDiagonal.isLocallyOmegaUnique_of_isColumnCompetent`.

## References

* A. Dutta, R. Deb, A. K. Das, *Column competent tensors and tensor complementarity problem*,
  arXiv:2204.03449 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

/-! ### Section 1: Column competent matrices and Xu's theorem -/

namespace Complementarity

section WSolutionDefs

variable {ι : Type*} [Fintype ι]

/-- A vector `w : ι → ℝ` is a **`w`-solution** of `LCP(M, q)` if `w = M *ᵥ z + q` for some
solution `z` of `LCP(M, q)`. -/
def IsWSolution (M : Matrix ι ι ℝ) (q w : ι → ℝ) : Prop :=
  ∃ z : ι → ℝ, IsLCPSolution M q z ∧ w = M *ᵥ z + q

theorem isWSolution_def (M : Matrix ι ι ℝ) (q w : ι → ℝ) :
    IsWSolution M q w ↔ ∃ z : ι → ℝ, IsLCPSolution M q z ∧ w = M *ᵥ z + q :=
  Iff.rfl

@[simp, grind =]
theorem isWSolution_iff {M : Matrix ι ι ℝ} {q w : ι → ℝ} :
    IsWSolution M q w ↔ ∃ z : ι → ℝ, IsLCPSolution M q z ∧ w = M *ᵥ z + q :=
  Iff.rfl

/-- The set of all `w`-solutions of `LCP(M, q)`. -/
def wSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  { w | IsWSolution M q w }

theorem wSolutionSet_def (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    wSolutionSet M q = { w | IsWSolution M q w } :=
  rfl

@[simp, grind =]
theorem mem_wSolutionSet_iff {M : Matrix ι ι ℝ} {q w : ι → ℝ} :
    w ∈ wSolutionSet M q ↔ IsWSolution M q w :=
  Iff.rfl

/-- A `w`-solution `w` of `LCP(M, q)` is **locally `w`-unique** if there is a neighborhood of `w`
within which `w` is the unique `w`-solution of `LCP(M, q)`. -/
def IsLocallyWUnique (M : Matrix ι ι ℝ) (q w : ι → ℝ) : Prop :=
  IsWSolution M q w ∧ ∃ U ∈ nhds w, ∀ w' ∈ U, IsWSolution M q w' → w' = w

theorem isLocallyWUnique_def (M : Matrix ι ι ℝ) (q w : ι → ℝ) :
    IsLocallyWUnique M q w ↔
      IsWSolution M q w ∧ ∃ U ∈ nhds w, ∀ w' ∈ U, IsWSolution M q w' → w' = w :=
  Iff.rfl

@[simp, grind =]
theorem isLocallyWUnique_iff {M : Matrix ι ι ℝ} {q w : ι → ℝ} :
    IsLocallyWUnique M q w ↔
      IsWSolution M q w ∧ ∃ U ∈ nhds w, ∀ w' ∈ U, IsWSolution M q w' → w' = w :=
  Iff.rfl

/-- Metric-ball characterization of local `w`-uniqueness. -/
theorem isLocallyWUnique_iff_exists_ball {M : Matrix ι ι ℝ} {q w : ι → ℝ} :
    IsLocallyWUnique M q w ↔
      IsWSolution M q w ∧ ∃ r : ℝ, 0 < r ∧ ∀ w' ∈ Metric.ball w r, IsWSolution M q w' → w' = w := by
  simp only [isLocallyWUnique_iff, Metric.mem_nhds_iff]
  exact ⟨fun ⟨hw, U, ⟨r, hr, hU⟩, huniq⟩ ↦ ⟨hw, r, hr, fun w' hw' ↦ huniq w' (hU hw')⟩,
    fun ⟨hw, r, hr, huniq⟩ ↦ ⟨hw, Metric.ball w r, ⟨r, hr, Set.Subset.rfl⟩, huniq⟩⟩

/-- Every point of a `T1Space` admits a neighborhood meeting a given finite set at most at that
point. -/
theorem exists_nhds_inter_eq_singleton_of_finite {E : Type*} [TopologicalSpace E] [T1Space E]
    {S : Set E} (hS : S.Finite) (x : E) :
    ∃ U ∈ nhds x, ∀ y ∈ U, y ∈ S → y = x := by
  classical
  let T : Finset E := hS.toFinset.erase x
  refine ⟨⋂ y ∈ T, ({y} : Set E)ᶜ, ?_, fun y hyU hyS ↦ ?_⟩
  · refine IsOpen.mem_nhds (isOpen_biInter_finset fun _ _ ↦ isOpen_compl_singleton) ?_
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro y hy hxy
    exact (Finset.mem_erase.mp hy).1 hxy.symm
  · by_contra hyx
    have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hyx, hS.mem_toFinset.mpr hyS⟩
    have hnot : y ∈ ({y} : Set E)ᶜ := Set.mem_iInter₂.mp hyU y hyT
    exact hnot rfl

/-- If `LCP(M, q)` has finitely many `w`-solutions, every `w`-solution is locally `w`-unique. -/
theorem isLocallyWUnique_of_finite_wSolutionSet
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hfin : (wSolutionSet M q).Finite)
    {w : ι → ℝ} (hw : IsWSolution M q w) : IsLocallyWUnique M q w :=
  ⟨hw, exists_nhds_inter_eq_singleton_of_finite hfin w⟩

end WSolutionDefs

end Complementarity

namespace Matrix

section ColumnCompetentMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real square matrix `M : Matrix ι ι ℝ` is **column competent** if
`z i * (M *ᵥ z) i = 0` for all `i` implies `M *ᵥ z = 0`. -/
def IsColumnCompetent (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i = 0) → M *ᵥ z = 0

theorem isColumnCompetent_def (M : Matrix ι ι ℝ) :
    M.IsColumnCompetent ↔ ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i = 0) → M *ᵥ z = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isColumnCompetent_iff {M : Matrix ι ι ℝ} :
    M.IsColumnCompetent ↔ ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i = 0) → M *ᵥ z = 0 :=
  Iff.rfl

/-- Principal submatrices of a column competent matrix along an injective map are column
competent. -/
theorem IsColumnCompetent.submatrix {M : Matrix ι ι ℝ}
    (hM : M.IsColumnCompetent) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).IsColumnCompetent := by
  classical
  intro z hz
  let y : ι → ℝ := fun i ↦ ∑ k : κ, if e k = i then z k else 0
  have hy_apply : ∀ k : κ, y (e k) = z k := fun k ↦ by
    dsimp only [y]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [he.ne hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hy_out : ∀ i : ι, i ∉ Set.range e → y i = 0 := fun i hi ↦
    Finset.sum_eq_zero fun k _ ↦ by simp [show e k ≠ i from fun h ↦ hi ⟨k, h⟩]
  have hmul : ∀ k : κ, (M *ᵥ y) (e k) = ((M.submatrix e e) *ᵥ z) k := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ Set.range e)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Set.range e), M (e k) i * y i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hy_out i (Finset.mem_filter.mp hi).2, mul_zero]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun k' _ ↦ e k')
      (fun k' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k', rfl⟩⟩)
      (fun _ _ _ _ h ↦ he h)
      (fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2.choose, Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.choose_spec⟩)
      fun k' _ ↦ by rw [hy_apply]).symm
  have hy_comp : ∀ i : ι, y i * (M *ᵥ y) i = 0 := fun i ↦ by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      rw [hy_apply, hmul]
      exact hz k
    · rw [hy_out i hi, zero_mul]
  have hMy : M *ᵥ y = 0 := hM y hy_comp
  ext k
  rw [← hmul k, hMy, Pi.zero_apply, Pi.zero_apply]

/-- Block upper-triangular matrix `fromBlocks M B 0 0` is column competent if and only if `M` is
column competent and `B = 0`. -/
theorem isColumnCompetent_fromBlocks_zero_left
    (M : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    (Matrix.fromBlocks M B (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ)).IsColumnCompetent ↔
      M.IsColumnCompetent ∧ B = 0 := by
  classical
  let N := Matrix.fromBlocks M B (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ)
  have hmul_inl : ∀ (v : ι ⊕ κ → ℝ) (i : ι),
      (N *ᵥ v) (Sum.inl i) = (M *ᵥ (fun a ↦ v (Sum.inl a))) i +
        (B *ᵥ (fun b ↦ v (Sum.inr b))) i := fun v i ↦ by
    simp [N, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hmul_inr : ∀ (v : ι ⊕ κ → ℝ) (j : κ), (N *ᵥ v) (Sum.inr j) = 0 := fun v j ↦ by
    simp [N, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  constructor
  · intro hN
    have hB : B = 0 := by
      ext i₀ j₀
      let v : ι ⊕ κ → ℝ := Sum.elim 0 (Pi.single j₀ 1)
      have hv : ∀ x, v x * (N *ᵥ v) x = 0 := fun x ↦ by
        rcases x with i | j
        · simp [v]
        · rw [hmul_inr, mul_zero]
      have hNv := hN v hv
      have hi₀ := congrFun hNv (Sum.inl i₀)
      rw [hmul_inl] at hi₀
      have h0 : (M *ᵥ (fun a : ι ↦ v (Sum.inl a))) i₀ = 0 := by
        simp [v, Matrix.mulVec]
      have hB0 : (B *ᵥ (fun b : κ ↦ v (Sum.inr b))) i₀ = B i₀ j₀ := by
        simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h0, zero_add, hB0, Pi.zero_apply] at hi₀
      exact hi₀
    refine ⟨fun z hz ↦ ?_, hB⟩
    let v : ι ⊕ κ → ℝ := Sum.elim z 0
    have hv : ∀ x, v x * (N *ᵥ v) x = 0 := fun x ↦ by
      rcases x with i | j
      · have hvi : v (Sum.inl i) = z i := rfl
        have hNi : (N *ᵥ v) (Sum.inl i) = (M *ᵥ z) i := by
          rw [hmul_inl, hB]; simp [v, Matrix.mulVec]
        rw [hvi, hNi]; exact hz i
      · rw [hmul_inr, mul_zero]
    have hNv := hN v hv
    ext i
    have hi := congrFun hNv (Sum.inl i)
    rw [hmul_inl, hB] at hi
    simpa [v, Matrix.mulVec] using hi
  · rintro ⟨hM, rfl⟩ v hv
    have hz : ∀ i, v (Sum.inl i) * (M *ᵥ (fun a ↦ v (Sum.inl a))) i = 0 := fun i ↦ by
      have hi := hv (Sum.inl i)
      rw [hmul_inl] at hi
      simpa [Matrix.mulVec] using hi
    have hMz := hM (fun a ↦ v (Sum.inl a)) hz
    ext x
    rcases x with i | j
    · rw [hmul_inl]
      simpa [Matrix.mulVec] using congrFun hMz i
    · rw [hmul_inr, Pi.zero_apply]

/-- **Xu's Theorem (forward direction)**: if `M` is column competent, then for every `q`,
`LCP(M, q)` has finitely many `w`-solutions. -/
theorem IsColumnCompetent.finite_wSolutionSet {M : Matrix ι ι ℝ}
    (hM : M.IsColumnCompetent) (q : ι → ℝ) :
    (Complementarity.wSolutionSet M q).Finite := by
  classical
  let supp : (ι → ℝ) → Finset ι := fun z ↦ Finset.univ.filter fun i ↦ z i = 0
  let phi : Finset ι → ι → ℝ := fun S ↦
    if h : ∃ z : ι → ℝ, Complementarity.IsLCPSolution M q z ∧ supp z = S then
      M *ᵥ h.choose + q
    else 0
  refine (Set.finite_range phi).subset fun w ⟨z, hz, hw⟩ ↦ ⟨supp z, ?_⟩
  have hex : ∃ z' : ι → ℝ, Complementarity.IsLCPSolution M q z' ∧ supp z' = supp z :=
    ⟨z, hz, rfl⟩
  simp only [phi, hex, ↓reduceDIte]
  obtain ⟨hz₁, hsupp⟩ := hex.choose_spec
  set z₁ := hex.choose
  have hd_comp : ∀ i : ι, (z₁ i - z i) * (M *ᵥ (z₁ - z)) i = 0 := fun i ↦ by
    by_cases hi : z₁ i = 0
    · have hi1 : i ∈ supp z₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hsupp] at hi1
      have hi2 : z i = 0 := (Finset.mem_filter.mp hi1).2
      rw [hi, hi2, sub_zero, zero_mul]
    · have hi1 : i ∉ supp z₁ := fun h ↦ hi (Finset.mem_filter.mp h).2
      have hi2 : i ∉ supp z := by rwa [← hsupp]
      have hzne : z i ≠ 0 := fun h ↦ hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hw1 : (M *ᵥ z₁ + q) i = 0 := (mul_eq_zero.mp (hz₁.mul_eq_zero i)).resolve_left hi
      have hw2 : (M *ᵥ z + q) i = 0 := (mul_eq_zero.mp (hz.mul_eq_zero i)).resolve_left hzne
      have hMd : (M *ᵥ (z₁ - z)) i = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        linarith [show (M *ᵥ z₁ + q) i = (M *ᵥ z₁) i + q i from rfl,
          show (M *ᵥ z + q) i = (M *ᵥ z) i + q i from rfl]
      rw [hMd, mul_zero]
  have hMd0 : M *ᵥ (z₁ - z) = 0 := hM (z₁ - z) hd_comp
  have hMz : M *ᵥ z₁ = M *ᵥ z := by
    ext i
    have hi0 := congrFun hMd0 i
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi0
    exact hi0
  rw [hMz, ← hw]

/-- **Xu's Theorem (converse direction)**: if for every `q : ι → ℝ`, every `w`-solution of
`LCP(M, q)` is locally `w`-unique, then `M` is column competent. -/
theorem isColumnCompetent_of_forall_isLocallyWUnique
    {M : Matrix ι ι ℝ}
    (hloc : ∀ (q w : ι → ℝ), Complementarity.IsWSolution M q w →
      Complementarity.IsLocallyWUnique M q w) :
    M.IsColumnCompetent := by
  classical
  intro z hz
  by_contra hMz
  let zPos : ι → ℝ := fun i ↦ max (z i) 0
  let zNeg : ι → ℝ := fun i ↦ max (-z i) 0
  let r : ι → ℝ := fun i ↦ if z i = 0 then |(M *ᵥ z) i| else 0
  let q : ι → ℝ := - (M *ᵥ zNeg) + r
  let zPath : ℝ → ι → ℝ := fun t i ↦ (1 - t) * zNeg i + t * zPos i
  have hzPath_eq : ∀ t : ℝ, zPath t = zNeg + t • z := fun t ↦ by
    ext i
    simp only [zPath, zPos, zNeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (z i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
      ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]
      ring
  have hsol : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Complementarity.IsWSolution M q (t • (M *ᵥ z) + r) := by
    intro t ht0 ht1
    refine ⟨zPath t, ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (le_max_right _ 0))
        (mul_nonneg ht0 (le_max_right _ 0))
    · have hw : (M *ᵥ zPath t + q) i = t * (M *ᵥ z) i + r i := by
        rw [hzPath_eq t, Matrix.mulVec_add, Matrix.mulVec_smul]
        simp [q, add_comm, add_left_comm]
      dsimp only
      rw [hw]
      by_cases hzi : z i = 0
      · simp only [r, hzi, ↓reduceIte]
        have hneg : -(t * (M *ᵥ z) i) ≤ |(M *ᵥ z) i| := by
          calc -(t * (M *ᵥ z) i) ≤ |t * (M *ᵥ z) i| := neg_le_abs _
            _ = t * |(M *ᵥ z) i| := by rw [abs_mul, abs_of_nonneg ht0]
            _ ≤ 1 * |(M *ᵥ z) i| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
            _ = |(M *ᵥ z) i| := one_mul _
        linarith
      · have hMzi : (M *ᵥ z) i = 0 := (mul_eq_zero.mp (hz i)).resolve_left hzi
        simp [r, hzi, hMzi]
    · have hw : (M *ᵥ zPath t + q) i = t * (M *ᵥ z) i + r i := by
        rw [hzPath_eq t, Matrix.mulVec_add, Matrix.mulVec_smul]
        simp [q, add_comm, add_left_comm]
      dsimp only
      rw [hw]
      by_cases hzi : z i = 0
      · have hzpi : zPath t i = 0 := by simp [zPath, zPos, zNeg, hzi]
        rw [hzpi, zero_mul]
      · have hMzi : (M *ᵥ z) i = 0 := (mul_eq_zero.mp (hz i)).resolve_left hzi
        simp [r, hzi, hMzi]
    · rw [hzPath_eq t, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext i
      simp [q, add_comm, add_left_comm]
  have h0 : Complementarity.IsWSolution M q r := by
    simpa using hsol 0 le_rfl zero_le_one
  rcases hloc q r h0 with ⟨_, U, hU, huniq⟩
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • (M *ᵥ z) + r)
      Filter.atTop (nhds r) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hinv.smul_const (M *ᵥ z)).add_const r
  obtain ⟨k, hk⟩ := (htend.eventually hU).exists
  have hk0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have heq := huniq _ hk (hsol _ hk0 hk1)
  have hsmul : ((1 : ℝ) / ((k : ℝ) + 1)) • (M *ᵥ z) = 0 :=
    add_right_cancel (heq.trans (zero_add r).symm)
  have hkne : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
  exact hMz ((smul_eq_zero.mp hsmul).resolve_left hkne)

/-- **Xu's Theorem (1999)**: for `M : Matrix ι ι ℝ`, column competence of `M`, finiteness of
`w`-solutions of `LCP(M, q)` for all `q`, and local `w`-uniqueness of all `w`-solutions for all `q`
are equivalent. -/
theorem isColumnCompetent_tfae (M : Matrix ι ι ℝ) :
    List.TFAE [
      M.IsColumnCompetent,
      ∀ q : ι → ℝ, (Complementarity.wSolutionSet M q).Finite,
      ∀ (q w : ι → ℝ), Complementarity.IsWSolution M q w →
        Complementarity.IsLocallyWUnique M q w
    ] := by
  tfae_have 1 → 2 := fun hM q ↦ hM.finite_wSolutionSet q
  tfae_have 2 → 3 := fun hfin q w hw ↦
    Complementarity.isLocallyWUnique_of_finite_wSolutionSet (hfin q) hw
  tfae_have 3 → 1 := fun hloc ↦ isColumnCompetent_of_forall_isLocallyWUnique hloc
  tfae_finish

end ColumnCompetentMatrix

end Matrix

/-! ### Section 2: Tensor complementarity problems and structured tensor classes -/

namespace CubicTensor

section TCPAndClasses

variable {m n : ℕ}

/-- A vector `x : Fin n → ℝ` is a solution of the **tensor complementarity problem** `TCP(q, A)`
if `0 ≤ x`, `0 ≤ A.vecContract x + q`, and `x i * (A.vecContract x i + q i) = 0` for all `i`. -/
def IsTCPSolution (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) : Prop :=
  Complementarity.IsNCPSolution (fun v ↦ A.vecContract v + q) x

theorem isTCPSolution_def (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) :
    A.IsTCPSolution q x ↔ Complementarity.IsNCPSolution (fun v ↦ A.vecContract v + q) x :=
  Iff.rfl

@[simp, grind =]
theorem isTCPSolution_iff {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    A.IsTCPSolution q x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ A.vecContract x i + q i) ∧
        ∀ i, x i * (A.vecContract x i + q i) = 0 :=
  Iff.rfl

/-- Dot-product characterization of `TCP(q, A)` solutions. -/
theorem isTCPSolution_iff_dotProduct_eq_zero {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    A.IsTCPSolution q x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ A.vecContract x i + q i) ∧
        x ⬝ᵥ (A.vecContract x + q) = 0 :=
  Complementarity.isNCPSolution_iff_dotProduct_eq_zero

/-- The feasible set `FEA(q, A)` of `TCP(q, A)`. -/
def tcpFeasibleSet (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ A.vecContract x i + q i) }

theorem tcpFeasibleSet_def (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    A.tcpFeasibleSet q = { x | (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ A.vecContract x i + q i) } :=
  rfl

@[simp, grind =]
theorem mem_tcpFeasibleSet_iff {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    x ∈ A.tcpFeasibleSet q ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ A.vecContract x i + q i) :=
  Iff.rfl

/-- The solution set `SOL(q, A)` of `TCP(q, A)`. -/
def tcpSolutionSet (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | A.IsTCPSolution q x }

theorem tcpSolutionSet_def (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    A.tcpSolutionSet q = { x | A.IsTCPSolution q x } :=
  rfl

@[simp, grind =]
theorem mem_tcpSolutionSet_iff {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    x ∈ A.tcpSolutionSet q ↔ A.IsTCPSolution q x :=
  Iff.rfl

/-- A vector `ω : Fin n → ℝ` is an **`ω`-solution** of `TCP(q, A)` if `ω = A.vecContract x + q`
for some `x ∈ SOL(q, A)`. -/
def IsOmegaSolution (A : CubicTensor m n ℝ) (q ω : Fin n → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, A.IsTCPSolution q x ∧ ω = A.vecContract x + q

theorem isOmegaSolution_def (A : CubicTensor m n ℝ) (q ω : Fin n → ℝ) :
    A.IsOmegaSolution q ω ↔ ∃ x : Fin n → ℝ, A.IsTCPSolution q x ∧ ω = A.vecContract x + q :=
  Iff.rfl

@[simp, grind =]
theorem isOmegaSolution_iff {A : CubicTensor m n ℝ} {q ω : Fin n → ℝ} :
    A.IsOmegaSolution q ω ↔ ∃ x : Fin n → ℝ, A.IsTCPSolution q x ∧ ω = A.vecContract x + q :=
  Iff.rfl

/-- The set of all `ω`-solutions of `TCP(q, A)`. -/
def omegaSolutionSet (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { ω | A.IsOmegaSolution q ω }

theorem omegaSolutionSet_def (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    A.omegaSolutionSet q = { ω | A.IsOmegaSolution q ω } :=
  rfl

@[simp, grind =]
theorem mem_omegaSolutionSet_iff {A : CubicTensor m n ℝ} {q ω : Fin n → ℝ} :
    ω ∈ A.omegaSolutionSet q ↔ A.IsOmegaSolution q ω :=
  Iff.rfl

/-- An `ω`-solution `ω` of `TCP(q, A)` is **locally `ω`-unique** if there is a neighborhood of
`ω` within which `ω` is the unique `ω`-solution of `TCP(q, A)`. -/
def IsLocallyOmegaUnique (A : CubicTensor m n ℝ) (q ω : Fin n → ℝ) : Prop :=
  A.IsOmegaSolution q ω ∧ ∃ U ∈ nhds ω, ∀ ω' ∈ U, A.IsOmegaSolution q ω' → ω' = ω

theorem isLocallyOmegaUnique_def (A : CubicTensor m n ℝ) (q ω : Fin n → ℝ) :
    A.IsLocallyOmegaUnique q ω ↔
      A.IsOmegaSolution q ω ∧ ∃ U ∈ nhds ω, ∀ ω' ∈ U, A.IsOmegaSolution q ω' → ω' = ω :=
  Iff.rfl

@[simp, grind =]
theorem isLocallyOmegaUnique_iff {A : CubicTensor m n ℝ} {q ω : Fin n → ℝ} :
    A.IsLocallyOmegaUnique q ω ↔
      A.IsOmegaSolution q ω ∧ ∃ U ∈ nhds ω, ∀ ω' ∈ U, A.IsOmegaSolution q ω' → ω' = ω :=
  Iff.rfl

/-- Metric-ball characterization of local `ω`-uniqueness. -/
theorem isLocallyOmegaUnique_iff_exists_ball {A : CubicTensor m n ℝ} {q ω : Fin n → ℝ} :
    A.IsLocallyOmegaUnique q ω ↔
      A.IsOmegaSolution q ω ∧
        ∃ r : ℝ, 0 < r ∧ ∀ ω' ∈ Metric.ball ω r, A.IsOmegaSolution q ω' → ω' = ω := by
  simp only [isLocallyOmegaUnique_iff, Metric.mem_nhds_iff]
  exact ⟨fun ⟨hω, U, ⟨r, hr, hU⟩, huniq⟩ ↦ ⟨hω, r, hr, fun ω' hω' ↦ huniq ω' (hU hω')⟩,
    fun ⟨hω, r, hr, huniq⟩ ↦ ⟨hω, Metric.ball ω r, ⟨r, hr, Set.Subset.rfl⟩, huniq⟩⟩

/-- If `TCP(q, A)` has finitely many `ω`-solutions, every `ω`-solution is locally `ω`-unique. -/
theorem isLocallyOmegaUnique_of_finite_omegaSolutionSet {A : CubicTensor m n ℝ} {q : Fin n → ℝ}
    (hfin : (A.omegaSolutionSet q).Finite) {ω : Fin n → ℝ} (hω : A.IsOmegaSolution q ω) :
    A.IsLocallyOmegaUnique q ω :=
  ⟨hω, Complementarity.exists_nhds_inter_eq_singleton_of_finite hfin ω⟩

/-- A real cubic tensor `A : CubicTensor m n ℝ` is **column competent** if
`x i * A.vecContract x i = 0` for all `i` implies `A.vecContract x = 0`. -/
def IsColumnCompetent (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) → A.vecContract x = 0

theorem isColumnCompetent_def (A : CubicTensor m n ℝ) :
    A.IsColumnCompetent ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) → A.vecContract x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isColumnCompetent_iff {A : CubicTensor m n ℝ} :
    A.IsColumnCompetent ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) → A.vecContract x = 0 :=
  Iff.rfl

/-- A real cubic tensor `A : CubicTensor m n ℝ` is **column adequate** if
`x i * A.vecContract x i ≤ 0` for all `i` implies `A.vecContract x = 0`. -/
def IsColumnAdequate (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → A.vecContract x = 0

theorem isColumnAdequate_def (A : CubicTensor m n ℝ) :
    A.IsColumnAdequate ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → A.vecContract x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isColumnAdequate_iff {A : CubicTensor m n ℝ} :
    A.IsColumnAdequate ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → A.vecContract x = 0 :=
  Iff.rfl

/-- A real cubic tensor `A : CubicTensor m n ℝ` is **nondegenerate** if
`x i * A.vecContract x i = 0` for all `i` implies `x = 0`. -/
def IsNondegenerate (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) → x = 0

theorem isNondegenerate_def (A : CubicTensor m n ℝ) :
    A.IsNondegenerate ↔ ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) → x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isNondegenerate_iff {A : CubicTensor m n ℝ} :
    A.IsNondegenerate ↔ ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) → x = 0 :=
  Iff.rfl

/-- A real cubic tensor `A` is an **`R`-tensor** if there is no `(x, t) ∈ (ℝ₊ⁿ \ {0}) × ℝ₊`
with `(A x^{m-1})_i + t = 0` for `x_i > 0` and `(A x^{m-1})_i + t ≥ 0` for `x_i = 0`. -/
def IsRTensor (A : CubicTensor m n ℝ) : Prop :=
  ¬ ∃ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
    (∀ i, 0 < x i → A.vecContract x i + t = 0) ∧
    (∀ i, x i = 0 → 0 ≤ A.vecContract x i + t)

theorem isRTensor_def (A : CubicTensor m n ℝ) :
    A.IsRTensor ↔ ¬ ∃ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
      (∀ i, 0 < x i → A.vecContract x i + t = 0) ∧
      (∀ i, x i = 0 → 0 ≤ A.vecContract x i + t) :=
  Iff.rfl

@[simp, grind =]
theorem isRTensor_iff {A : CubicTensor m n ℝ} :
    A.IsRTensor ↔ ¬ ∃ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
      (∀ i, 0 < x i → A.vecContract x i + t = 0) ∧
      (∀ i, x i = 0 → 0 ≤ A.vecContract x i + t) :=
  Iff.rfl

/-- A real cubic tensor `A` is an **`R₀`-tensor** if there is no `x ∈ ℝ₊ⁿ \ {0}` with
`(A x^{m-1})_i = 0` for `x_i > 0` and `(A x^{m-1})_i ≥ 0` for `x_i = 0`. -/
def IsR0Tensor (A : CubicTensor m n ℝ) : Prop :=
  ¬ ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧
    (∀ i, 0 < x i → A.vecContract x i = 0) ∧
    (∀ i, x i = 0 → 0 ≤ A.vecContract x i)

theorem isR0Tensor_def (A : CubicTensor m n ℝ) :
    A.IsR0Tensor ↔ ¬ ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧
      (∀ i, 0 < x i → A.vecContract x i = 0) ∧
      (∀ i, x i = 0 → 0 ≤ A.vecContract x i) :=
  Iff.rfl

@[simp, grind =]
theorem isR0Tensor_iff {A : CubicTensor m n ℝ} :
    A.IsR0Tensor ↔ ¬ ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧
      (∀ i, 0 < x i → A.vecContract x i = 0) ∧
      (∀ i, x i = 0 → 0 ≤ A.vecContract x i) :=
  Iff.rfl

/-- `IsR0Tensor` is equivalent to `0` being the unique solution of `TCP(0, A)`. -/
theorem isR0Tensor_iff_forall_isTCPSolution_zero {A : CubicTensor m n ℝ} :
    A.IsR0Tensor ↔ ∀ x : Fin n → ℝ, A.IsTCPSolution 0 x → x = 0 := by
  rw [isR0Tensor_iff]
  constructor
  · intro hR0 x ⟨hx0, hAx0, hmul⟩
    by_contra hxne
    refine hR0 ⟨x, hx0, hxne, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h0 := (mul_eq_zero.mp (hmul i)).resolve_left hi.ne'
      simpa using h0
    · simpa using hAx0 i
  · rintro huniq ⟨x, hx0, hxne, hpos, hzero⟩
    apply hxne (huniq x ⟨hx0, fun i ↦ ?_, fun i ↦ ?_⟩)
    · simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      rcases lt_or_eq_of_le (hx0 i) with hi | hi
      · rw [hpos i hi]
      · exact hzero i hi.symm
    · simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      rcases lt_or_eq_of_le (hx0 i) with hi | hi
      · rw [hpos i hi, mul_zero]
      · rw [← hi, zero_mul]

/-- Pearson's **majorization matrix** `M(A)` of `A : CubicTensor m n ℝ`, with `(i, j)` entry
`A (i, j, …, j)`. -/
def majorizationMatrix (A : CubicTensor m n ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Hypermatrix.majorizationMatrix A

theorem majorizationMatrix_def (A : CubicTensor m n ℝ) :
    A.majorizationMatrix = Hypermatrix.majorizationMatrix A :=
  rfl

@[simp, grind =]
theorem majorizationMatrix_apply (A : CubicTensor m n ℝ) (i j : Fin n) :
    A.majorizationMatrix i j = Hypermatrix.majorizationMatrix A i j :=
  rfl

/-- Explicit entry formula for `majorizationMatrix`. -/
theorem majorizationMatrix_apply_ite (A : CubicTensor m n ℝ) (i j : Fin n) :
    A.majorizationMatrix i j = A (fun k : Fin m ↦ if (k : ℕ) = 0 then i else j) := by
  rw [majorizationMatrix_apply, Hypermatrix.majorizationMatrix_apply]
  congr 1

/-- A cubic tensor `A` is **row diagonal** (row subtensor diagonal) if `A idx = 0` whenever two
tail coordinates `(j : ℕ) ≠ 0`, `(k : ℕ) ≠ 0` of `idx` differ. -/
def IsRowDiagonal (A : CubicTensor m n ℝ) : Prop :=
  Hypermatrix.IsMajorizationSupported A

theorem isRowDiagonal_def (A : CubicTensor m n ℝ) :
    A.IsRowDiagonal ↔ Hypermatrix.IsMajorizationSupported A :=
  Iff.rfl

@[simp, grind =]
theorem isRowDiagonal_iff {A : CubicTensor m n ℝ} :
    A.IsRowDiagonal ↔
      ∀ idx : Fin m → Fin n, (∃ j k : Fin m, (j : ℕ) ≠ 0 ∧ (k : ℕ) ≠ 0 ∧ idx j ≠ idx k) →
        A idx = 0 :=
  Iff.rfl

/-- Left matrix-tensor product `P · A` contracting mode `0` of `A` against rows of `P`. -/
def leftMatrixMul (P : Matrix (Fin n) (Fin n) ℝ) (A : CubicTensor m n ℝ) :
    CubicTensor m n ℝ :=
  fun idx ↦ if h : 0 < m then ∑ j : Fin n, P (idx ⟨0, h⟩) j * A (Function.update idx ⟨0, h⟩ j)
    else A idx

theorem leftMatrixMul_def (P : Matrix (Fin n) (Fin n) ℝ) (A : CubicTensor m n ℝ) :
    leftMatrixMul P A = fun idx ↦
      if h : 0 < m then ∑ j : Fin n, P (idx ⟨0, h⟩) j * A (Function.update idx ⟨0, h⟩ j)
      else A idx :=
  rfl

@[simp, grind =]
theorem leftMatrixMul_apply_of_pos (hm : 0 < m) (P : Matrix (Fin n) (Fin n) ℝ)
    (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    leftMatrixMul P A idx =
      ∑ j : Fin n, P (idx ⟨0, hm⟩) j * A (Function.update idx ⟨0, hm⟩ j) := by
  simp only [leftMatrixMul, hm, ↓reduceDIte]

/-- Right matrix-tensor product `A · Q` contracting all tail modes `k ≠ 0` of `A` against
columns of `Q`. -/
def rightMatrixMul (A : CubicTensor m n ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    CubicTensor m n ℝ :=
  fun idx ↦ if h : 0 < m then
    ∑ jdx : Fin m → Fin n, if jdx ⟨0, h⟩ = idx ⟨0, h⟩ then
      A jdx * ∏ k ∈ Finset.univ.erase ⟨0, h⟩, Q (jdx k) (idx k) else 0
    else A idx

theorem rightMatrixMul_def (A : CubicTensor m n ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    rightMatrixMul A Q = fun idx ↦ if h : 0 < m then
      ∑ jdx : Fin m → Fin n, if jdx ⟨0, h⟩ = idx ⟨0, h⟩ then
        A jdx * ∏ k ∈ Finset.univ.erase ⟨0, h⟩, Q (jdx k) (idx k) else 0
      else A idx :=
  rfl

@[simp, grind =]
theorem rightMatrixMul_apply_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (idx : Fin m → Fin n) :
    rightMatrixMul A Q idx =
      ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
        A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k) else 0 := by
  simp only [rightMatrixMul, hm, ↓reduceDIte]

end TCPAndClasses

/-! ### Section 3: Algebraic identities and Shao–You row-diagonal characterization -/

section AlgebraicIdentities

variable {m n : ℕ}

private def swapCoordEquiv {m n : ℕ} (k₀ : Fin m) (i j : Fin n) :
    (Fin m → Fin n) ≃ (Fin m → Fin n) where
  toFun idx := Function.update idx k₀ (Equiv.swap i j (idx k₀))
  invFun idx := Function.update idx k₀ (Equiv.swap i j (idx k₀))
  left_inv idx := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  right_inv idx := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [Function.update_of_ne hk]

private lemma sum_update_ite_eq {m n : ℕ} (k₀ : Fin m) (i j : Fin n) (f : (Fin m → Fin n) → ℝ) :
    (∑ idx : Fin m → Fin n, if idx k₀ = i then f (Function.update idx k₀ j) else 0) =
      ∑ idx : Fin m → Fin n, if idx k₀ = j then f idx else 0 := by
  rw [← Equiv.sum_comp (swapCoordEquiv k₀ i j)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hk0 : swapCoordEquiv k₀ i j idx k₀ = Equiv.swap i j (idx k₀) := by simp [swapCoordEquiv]
  have hiff : (Equiv.swap i j (idx k₀) = i) ↔ (idx k₀ = j) := by
    conv_lhs => rhs; rw [← Equiv.swap_apply_right i j]
    exact (Equiv.swap i j).injective.eq_iff
  simp only [hk0, hiff]
  by_cases hj : idx k₀ = j
  · have hupd : Function.update (swapCoordEquiv k₀ i j idx) k₀ j = idx := by
      ext k
      by_cases hk : k = k₀
      · subst hk; simp [hj]
      · simp [swapCoordEquiv, Function.update_of_ne hk]
    simp [hj, hupd]
  · simp [hj]

private lemma sum_prod_erase_eq {m n : ℕ} (k₀ : Fin m) (i : Fin n) (g : Fin m → Fin n → ℝ) :
    (∑ idx : Fin m → Fin n, if idx k₀ = i then ∏ k ∈ Finset.univ.erase k₀, g k (idx k) else 0) =
      ∏ k ∈ Finset.univ.erase k₀, ∑ l : Fin n, g k l := by
  classical
  let h : Fin m → Fin n → ℝ := fun k l ↦ if k = k₀ then (if l = i then 1 else 0) else g k l
  have hlhs : ∏ k : Fin m, ∑ l : Fin n, h k l = ∏ k ∈ Finset.univ.erase k₀, ∑ l : Fin n, g k l := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀ : ∑ l : Fin n, h k₀ l = 1 := by simp [h]
    rw [hk₀, one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.ne_of_mem_erase hk]
  rw [← hlhs, show (∏ k : Fin m, ∑ l : Fin n, h k l) = ∑ idx : Fin m → Fin n, ∏ k, h k (idx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum h]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs with hc
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀ : h k₀ (idx k₀) = 1 := by simp [h, hc]
    rw [hk₀, one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.ne_of_mem_erase hk]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀ : h k₀ (idx k₀) = 0 := by simp [h, hc]
    rw [hk₀, zero_mul]

/-- `CubicTensor.vecContract` agrees with `Hypermatrix.contract`. -/
theorem vecContract_eq_contract (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.vecContract x = Hypermatrix.contract A x := by
  funext i
  by_cases hm : 0 < m
  · rw [vecContract_apply_of_pos hm, Hypermatrix.contract_apply_of_pos hm]
  · obtain rfl : m = 0 := by omega
    rfl

/-- Entrywise expansion of `leftMatrixMul P (rightMatrixMul A Q)` when `0 < m`. -/
theorem leftMatrixMul_rightMatrixMul_apply_of_pos (hm : 0 < m)
    (P : Matrix (Fin n) (Fin n) ℝ) (A : CubicTensor m n ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (idx : Fin m → Fin n) :
    leftMatrixMul P (rightMatrixMul A Q) idx =
      ∑ jdx : Fin m → Fin n, P (idx ⟨0, hm⟩) (jdx ⟨0, hm⟩) * A jdx *
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k) := by
  simp only [leftMatrixMul_apply_of_pos hm, rightMatrixMul_apply_of_pos hm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  simp_rw [Function.update_self, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (jdx ⟨0, hm⟩)]
  simp only [Finset.mem_univ, ↓reduceIte, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- Associativity of left and right matrix-tensor multiplication `P · (A · Q) = (P · A) · Q`. -/
theorem leftMatrixMul_rightMatrixMul (P : Matrix (Fin n) (Fin n) ℝ) (A : CubicTensor m n ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    leftMatrixMul P (rightMatrixMul A Q) = rightMatrixMul (leftMatrixMul P A) Q := by
  funext idx
  by_cases hm : 0 < m
  · rw [leftMatrixMul_rightMatrixMul_apply_of_pos hm, rightMatrixMul_apply_of_pos hm]
    simp_rw [leftMatrixMul_apply_of_pos hm]
    have hsplit : (∑ jdx : Fin m → Fin n,
        P (idx ⟨0, hm⟩) (jdx ⟨0, hm⟩) * A jdx *
          ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)) =
        ∑ j₀ : Fin n, ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = j₀ then
          P (idx ⟨0, hm⟩) j₀ * A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
        else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun jdx _ ↦ by simp
    rw [hsplit]
    have hrhs : (∑ jdx : Fin m → Fin n,
        if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
          (∑ j₀ : Fin n, P (jdx ⟨0, hm⟩) j₀ * A (Function.update jdx ⟨0, hm⟩ j₀)) *
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
        else 0) =
        ∑ j₀ : Fin n, ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
          P (idx ⟨0, hm⟩) j₀ * A (Function.update jdx ⟨0, hm⟩ j₀) *
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (Function.update jdx ⟨0, hm⟩ j₀ k) (idx k)
        else 0 := by
      have hite : ∀ jdx : Fin m → Fin n,
          (if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
            (∑ j₀ : Fin n, P (jdx ⟨0, hm⟩) j₀ * A (Function.update jdx ⟨0, hm⟩ j₀)) *
              ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
          else 0) =
          ∑ j₀ : Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
            P (idx ⟨0, hm⟩) j₀ * A (Function.update jdx ⟨0, hm⟩ j₀) *
              ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (Function.update jdx ⟨0, hm⟩ j₀ k) (idx k)
          else 0 := fun jdx ↦ by
        split_ifs with h0
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [h0]
          congr 1
          exact Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        · simp
      simp_rw [hite]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun j₀ _ ↦ (sum_update_ite_eq ⟨0, hm⟩ (idx ⟨0, hm⟩) j₀
      (fun jdx ↦ P (idx ⟨0, hm⟩) j₀ * A jdx *
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k))).symm
  · obtain rfl : m = 0 := by omega
    rfl

/-- Vector contraction of `leftMatrixMul P A` equals `P *ᵥ A.vecContract x`. -/
theorem vecContract_leftMatrixMul (P : Matrix (Fin n) (Fin n) ℝ) (A : CubicTensor m n ℝ)
    (x : Fin n → ℝ) :
    (leftMatrixMul P A).vecContract x = P *ᵥ A.vecContract x := by
  funext i
  by_cases hm : 0 < m
  · rw [vecContract_apply_of_pos hm, Matrix.mulVec, dotProduct]
    simp_rw [leftMatrixMul_apply_of_pos hm, vecContract_apply_of_pos hm]
    have hite : ∀ idx : Fin m → Fin n,
        (if idx ⟨0, hm⟩ = i then
          (∑ j : Fin n, P (idx ⟨0, hm⟩) j * A (Function.update idx ⟨0, hm⟩ j)) *
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
        else 0) =
        ∑ j : Fin n, if idx ⟨0, hm⟩ = i then
          P i j * (A (Function.update idx ⟨0, hm⟩ j) *
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (Function.update idx ⟨0, hm⟩ j k))
        else 0 := fun idx ↦ by
      split_ifs with h0
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [h0, mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      · simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_update_ite_eq ⟨0, hm⟩ i j
      (fun idx ↦ P i j * (A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)))]
    have hpull : (∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = j then P i j * (A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k))
        else 0) =
        P i j * ∑ idx : Fin m → Fin n,
          if idx ⟨0, hm⟩ = j then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ by
        split_ifs
        · rfl
        · rw [mul_zero]
    exact hpull
  · obtain rfl : m = 0 := by omega
    simp [Matrix.mulVec, dotProduct]

/-- Vector contraction of `rightMatrixMul A Q` equals `A.vecContract (Q *ᵥ x)`. -/
theorem vecContract_rightMatrixMul (A : CubicTensor m n ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (rightMatrixMul A Q).vecContract x = A.vecContract (Q *ᵥ x) := by
  funext i
  by_cases hm : 0 < m
  · rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm]
    simp_rw [rightMatrixMul_apply_of_pos hm]
    have hite : ∀ idx jdx : Fin m → Fin n,
        (if idx ⟨0, hm⟩ = i then
          (if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
            A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
          else 0) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
        else 0) =
        if jdx ⟨0, hm⟩ = i then
          A jdx * (if idx ⟨0, hm⟩ = i then
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (Q (jdx k) (idx k) * x (idx k)) else 0)
        else 0 := fun idx jdx ↦ by
      by_cases hi : idx ⟨0, hm⟩ = i <;> by_cases hj : jdx ⟨0, hm⟩ = i
      · simp [hi, hj, mul_assoc, Finset.prod_mul_distrib]
      · simp [hi, hj]
      · simp [hi]
      · simp [hi, hj]
    have hsplit : (∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = i then
          (∑ jdx : Fin m → Fin n,
            if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
              A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
            else 0) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
        else 0) =
        ∑ idx : Fin m → Fin n, ∑ jdx : Fin m → Fin n,
          (if idx ⟨0, hm⟩ = i then
            (if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
              A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
            else 0) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
          else 0) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs
      · exact Finset.sum_mul _ _ _
      · simp
    rw [hsplit]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    split_ifs with hj
    · have hpull : (∑ idx : Fin m → Fin n,
          A jdx * if idx ⟨0, hm⟩ = i then
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k) * x (idx k) else 0) =
          A jdx * ∑ idx : Fin m → Fin n,
            if idx ⟨0, hm⟩ = i then
              ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k) * x (idx k) else 0 :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull]
      congr 1
      exact sum_prod_erase_eq ⟨0, hm⟩ i (fun k l ↦ Q (jdx k) l * x l)
    · simp
  · obtain rfl : m = 0 := by omega
    rfl

/-- **Shao–You's Row-Diagonal Characterization (2016)**: for `2 ≤ m`, `A` is row diagonal if and
only if `A = leftMatrixMul A.majorizationMatrix (identity m n)`. -/
theorem isRowDiagonal_iff_eq_leftMatrixMul_identity (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    A.IsRowDiagonal ↔ A = leftMatrixMul A.majorizationMatrix (identity m n) := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  have hm1 : 1 < m := hm
  have hformula : ∀ idx : Fin m → Fin n,
      leftMatrixMul A.majorizationMatrix (identity m n) idx =
        if (∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) then
          A.majorizationMatrix (idx ⟨0, hm0⟩) (idx ⟨1, hm1⟩)
        else 0 := fun idx ↦ by
    rw [leftMatrixMul_apply_of_pos hm0]
    split_ifs with hall
    · rw [Finset.sum_eq_single (idx ⟨1, hm1⟩)]
      · have hid : (identity m n : CubicTensor m n ℝ)
            (Function.update idx ⟨0, hm0⟩ (idx ⟨1, hm1⟩)) = 1 := by
          rw [identity_apply]
          simp only [hm0, ↓reduceDIte, ite_eq_left_iff]
          refine fun hnot ↦ absurd (fun k ↦ ?_) hnot
          by_cases hk0 : k = ⟨0, hm0⟩
          · subst hk0; simp
          · rw [Function.update_of_ne hk0, Function.update_self]
            exact hall k ⟨1, hm1⟩ (fun h ↦ hk0 (Fin.ext h)) Nat.one_ne_zero
        rw [hid, mul_one]
      · intro j _ hjne
        have hid : (identity m n : CubicTensor m n ℝ) (Function.update idx ⟨0, hm0⟩ j) = 0 := by
          apply identity_apply_of_ne (j := ⟨0, hm0⟩) (k := ⟨1, hm1⟩)
          have h10 : (⟨1, hm1⟩ : Fin m) ≠ ⟨0, hm0⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
          rw [Function.update_self, Function.update_of_ne h10]
          exact hjne
        rw [hid, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      push Not at hall
      obtain ⟨k₁, k₂, hk1, hk2, hne⟩ := hall
      have hk1' : k₁ ≠ ⟨0, hm0⟩ := fun h ↦ hk1 (by simp [h])
      have hk2' : k₂ ≠ ⟨0, hm0⟩ := fun h ↦ hk2 (by simp [h])
      have hid : (identity m n : CubicTensor m n ℝ) (Function.update idx ⟨0, hm0⟩ j) = 0 := by
        apply identity_apply_of_ne (j := k₁) (k := k₂)
        rw [Function.update_of_ne hk1', Function.update_of_ne hk2']
        exact hne
      rw [hid, mul_zero]
  constructor
  · intro hrow
    ext idx
    rw [hformula]
    split_ifs with hall
    · rw [majorizationMatrix_apply_ite]
      congr 1
      funext k
      by_cases hk0 : (k : ℕ) = 0
      · have hk0' : k = ⟨0, hm0⟩ := Fin.ext hk0
        subst hk0'; simp
      · simp only [hk0, ↓reduceIte]
        exact hall k ⟨1, hm1⟩ hk0 Nat.one_ne_zero
    · push Not at hall
      exact hrow idx hall
  · intro heq idx ⟨j, k, hj, hk, hne⟩
    rw [heq, hformula]
    have hnot : ¬ ∀ j' k' : Fin m, (j' : ℕ) ≠ 0 → (k' : ℕ) ≠ 0 → idx j' = idx k' :=
      fun hall ↦ hne (hall j k hj hk)
    simp [hnot]

/-- Contraction formula for row-diagonal tensors when `2 ≤ m`. -/
theorem IsRowDiagonal.vecContract_eq (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hrow : A.IsRowDiagonal) (x : Fin n → ℝ) :
    A.vecContract x = A.majorizationMatrix *ᵥ (fun j ↦ x j ^ (m - 1)) := by
  funext i
  rw [vecContract_eq_contract, Hypermatrix.contract_eq_of_isMajorizationSupported hm hrow]
  simp [Matrix.mulVec, dotProduct, majorizationMatrix_apply]

end AlgebraicIdentities

/-! ### Section 4: Structural and local `ω`-uniqueness properties of column competent tensors -/

section StructuralProperties

variable {m n r : ℕ}

/-- **Inheritance under principal subtensors**: any principal subtensor of a column competent
tensor along an injective map `e : Fin r → Fin n` is column competent. -/
theorem IsColumnCompetent.principalSubtensor {A : CubicTensor m n ℝ}
    (hA : A.IsColumnCompetent) {e : Fin r → Fin n} (he : Function.Injective e) :
    (A.principalSubtensor e).IsColumnCompetent := by
  classical
  intro x hx
  let y : Fin n → ℝ := fun i ↦ ∑ k : Fin r, if e k = i then x k else 0
  have hy_apply : ∀ k : Fin r, y (e k) = x k := fun k ↦ by
    dsimp only [y]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [he.ne hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hy_out : ∀ i : Fin n, i ∉ Set.range e → y i = 0 := fun i hi ↦
    Finset.sum_eq_zero fun k _ ↦ by simp [show e k ≠ i from fun h ↦ hi ⟨k, h⟩]
  have hvec : ∀ k : Fin r, A.vecContract y (e k) = (A.principalSubtensor e).vecContract x k := by
    intro k
    by_cases hm : 0 < m
    · rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm]
      let T : Finset (Fin m → Fin n) :=
        Finset.univ.filter fun idx : Fin m → Fin n ↦ ∀ l : Fin m, idx l ∈ Set.range e
      have hsub : ∑ idx : Fin m → Fin n,
          (if idx ⟨0, hm⟩ = e k then A idx * ∏ l ∈ Finset.univ.erase ⟨0, hm⟩, y (idx l)
            else 0) =
          ∑ idx ∈ T, if idx ⟨0, hm⟩ = e k then
            A idx * ∏ l ∈ Finset.univ.erase ⟨0, hm⟩, y (idx l) else 0 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hni ↦ ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hni
        obtain ⟨l, hl⟩ := hni
        split_ifs with h0
        · have hlne : l ≠ ⟨0, hm⟩ := fun h ↦ hl ⟨k, by simpa [h] using h0.symm⟩
          have hprod0 : ∏ s ∈ Finset.univ.erase ⟨0, hm⟩, y (idx s) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlne, Finset.mem_univ l⟩)
              (hy_out (idx l) hl)
          rw [hprod0, mul_zero]
        · rfl
      rw [hsub]
      refine (Finset.sum_bij (fun (jdx : Fin m → Fin r) _ ↦ e ∘ jdx)
        (fun jdx _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ ⟨jdx l, rfl⟩⟩)
        (fun _ _ _ _ h ↦ funext fun l ↦ he (congrFun h l))
        (fun idx hidx ↦ ⟨fun l ↦ ((Finset.mem_filter.mp hidx).2 l).choose, Finset.mem_univ _,
          funext fun l ↦ ((Finset.mem_filter.mp hidx).2 l).choose_spec⟩)
        fun jdx _ ↦ ?_).symm
      simp only [Function.comp_apply, he.eq_iff, hy_apply, principalSubtensor_apply]
    · obtain rfl : m = 0 := by omega
      rfl
  have hy_comp : ∀ i : Fin n, y i * A.vecContract y i = 0 := fun i ↦ by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      rw [hy_apply, hvec]
      exact hx k
    · rw [hy_out i hi, zero_mul]
  have hAy : A.vecContract y = 0 := hA y hy_comp
  funext k
  rw [← hvec k, hAy, Pi.zero_apply, Pi.zero_apply]

/-- Principal subtensor inheritance in `IsPrincipalSubtensor` form. -/
theorem IsColumnCompetent.isPrincipalSubtensor {A : CubicTensor m n ℝ}
    (hA : A.IsColumnCompetent) {C : CubicTensor m r ℝ} (hC : C.IsPrincipalSubtensor A) :
    C.IsColumnCompetent := by
  obtain ⟨e, rfl⟩ := hC
  exact hA.principalSubtensor e.injective

/-- **Diagonal scaling equivalence**: if `P = diagonal p` and `Q = diagonal q` have nonzero
diagonal entries (`p i ≠ 0`, `q i ≠ 0`), then `A` is column competent if and only if
`leftMatrixMul P (rightMatrixMul A Q)` is column competent. -/
theorem isColumnCompetent_leftMatrixMul_rightMatrixMul_diagonal_iff
    {A : CubicTensor m n ℝ} {p q : Fin n → ℝ} (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    (leftMatrixMul (Matrix.diagonal p) (rightMatrixMul A (Matrix.diagonal q))).IsColumnCompetent ↔
      A.IsColumnCompetent := by
  have hBvec : ∀ x : Fin n → ℝ,
      (leftMatrixMul (Matrix.diagonal p) (rightMatrixMul A (Matrix.diagonal q))).vecContract x =
        fun i ↦ p i * A.vecContract (fun j ↦ q j * x j) i :=
    fun x ↦ by
      rw [vecContract_leftMatrixMul, vecContract_rightMatrixMul]
      ext i
      simp [Matrix.mulVec_diagonal]
  constructor
  · intro hB x hx
    let z : Fin n → ℝ := fun i ↦ (q i)⁻¹ * x i
    have hqz : (fun j ↦ q j * z j) = x := funext fun j ↦ mul_inv_cancel_left₀ (hq j) (x j)
    have hz_comp : ∀ i, z i *
        (leftMatrixMul (Matrix.diagonal p) (rightMatrixMul A (Matrix.diagonal q))).vecContract z i =
        0 := fun i ↦ by
      rw [hBvec, hqz]
      have hmul : z i * (p i * A.vecContract x i) = (p i / q i) * (x i * A.vecContract x i) := by
        simp only [z]
        ring
      rw [hmul, hx i, mul_zero]
    have hBz :
        (leftMatrixMul (Matrix.diagonal p) (rightMatrixMul A (Matrix.diagonal q))).vecContract z =
          0 :=
      hB z hz_comp
    ext i
    have hi := congrFun hBz i
    rw [hBvec, hqz, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hp i)
  · intro hA x hx
    have hy_comp : ∀ i, (q i * x i) * A.vecContract (fun j ↦ q j * x j) i = 0 := fun i ↦ by
      have hi := hx i
      rw [hBvec] at hi
      have hmul : (q i * x i) * A.vecContract (fun j ↦ q j * x j) i =
          (q i / p i) * (x i * (p i * A.vecContract (fun j ↦ q j * x j) i)) := by
        field_simp [hp i, hq i]
      rw [hmul, hi, mul_zero]
    have hAy : A.vecContract (fun j ↦ q j * x j) = 0 := hA (fun j ↦ q j * x j) hy_comp
    ext i
    rw [hBvec, hAy]
    simp

/-- **General diagonal conjugation invariance**: for any diagonal matrix `D = Matrix.diagonal d`,
if `A` is column competent, then `leftMatrixMul D (rightMatrixMul A D)` is column competent. -/
theorem IsColumnCompetent.diagonal_conj {A : CubicTensor m n ℝ} (hA : A.IsColumnCompetent)
    (d : Fin n → ℝ) :
    (leftMatrixMul (Matrix.diagonal d)
      (rightMatrixMul A (Matrix.diagonal d))).IsColumnCompetent := by
  intro x hx
  have hvec : ∀ v : Fin n → ℝ,
      (leftMatrixMul (Matrix.diagonal d) (rightMatrixMul A (Matrix.diagonal d))).vecContract v =
        fun i ↦ d i * A.vecContract (fun j ↦ d j * v j) i := fun v ↦ by
    rw [vecContract_leftMatrixMul, vecContract_rightMatrixMul]
    ext i
    simp [Matrix.mulVec_diagonal]
  have hy_comp : ∀ i, (d i * x i) * A.vecContract (fun j ↦ d j * x j) i = 0 := fun i ↦ by
    have hi := hx i
    rw [hvec] at hi
    simpa [mul_assoc, mul_left_comm, mul_comm] using hi
  have hAy : A.vecContract (fun j ↦ d j * x j) = 0 := hA (fun j ↦ d j * x j) hy_comp
  ext i
  rw [hvec, hAy]
  simp

/-- **Permutation similarity invariance**: for a permutation matrix `P = σ.permMatrix ℝ`, `A` is
column competent if and only if `leftMatrixMul Pᵀ (rightMatrixMul A P)` is column competent. -/
theorem isColumnCompetent_perm_iff (A : CubicTensor m n ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (leftMatrixMul (σ.permMatrix ℝ)ᵀ (rightMatrixMul A (σ.permMatrix ℝ))).IsColumnCompetent ↔
      A.IsColumnCompetent := by
  have hBvec : ∀ x : Fin n → ℝ,
      (leftMatrixMul (σ.permMatrix ℝ)ᵀ (rightMatrixMul A (σ.permMatrix ℝ))).vecContract x =
        fun i ↦ A.vecContract (x ∘ σ) (σ.symm i) := fun x ↦ by
    have hperm : σ.permMatrix ℝ *ᵥ x = x ∘ σ := by
      ext j
      rw [Matrix.permMatrix_mulVec]
    rw [vecContract_leftMatrixMul, vecContract_rightMatrixMul, Matrix.transpose_permMatrix, hperm]
    ext i
    rw [Matrix.permMatrix_mulVec]
    rfl
  constructor
  · intro hB y hy
    let x : Fin n → ℝ := y ∘ σ.symm
    have hxσ : x ∘ σ = y := funext fun i ↦ by simp [x]
    have hx_comp : ∀ i, x i *
        (leftMatrixMul (σ.permMatrix ℝ)ᵀ (rightMatrixMul A (σ.permMatrix ℝ))).vecContract x i =
        0 := fun i ↦ by
      rw [hBvec, hxσ]
      exact hy (σ.symm i)
    have hBx := hB x hx_comp
    ext i
    have hsi := congrFun hBx (σ i)
    simpa only [hBvec, hxσ, σ.symm_apply_apply, Pi.zero_apply] using hsi
  · intro hA x hx
    have hy_comp : ∀ j, (x ∘ σ) j * A.vecContract (x ∘ σ) j = 0 := fun j ↦ by
      have hj := hx (σ j)
      rw [hBvec] at hj
      dsimp only at hj
      rw [σ.symm_apply_apply] at hj
      exact hj
    have hAy : A.vecContract (x ∘ σ) = 0 := hA (x ∘ σ) hy_comp
    ext i
    rw [hBvec, hAy]
    rfl

/-- Every column adequate tensor is column competent. -/
theorem IsColumnAdequate.isColumnCompetent {A : CubicTensor m n ℝ} (hA : A.IsColumnAdequate) :
    A.IsColumnCompetent :=
  fun x hx ↦ hA x fun i ↦ (hx i).le

/-- Every positive semidefinite column competent tensor is column adequate. -/
theorem IsColumnCompetent.isColumnAdequate_of_isPosSemidef (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hcomp : A.IsColumnCompetent) (hpsd : A.IsPosSemidef) :
    A.IsColumnAdequate := by
  intro x hx
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i * A.vecContract x i := by
    change 0 ≤ x ⬝ᵥ A.vecContract x
    rw [dotProduct_vecContract hm]
    exact hpsd x
  have hsum_zero : ∑ i : Fin n, x i * A.vecContract x i = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ ↦ hx i) hsum_nonneg
  have hmul_zero : ∀ i : Fin n, x i * A.vecContract x i = 0 := fun i ↦ by
    have hsum_neg : ∑ j : Fin n, -(x j * A.vecContract x j) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    exact neg_eq_zero.mp (((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ neg_nonneg.mpr (hx j)).mp hsum_neg) i (Finset.mem_univ i))
  exact hcomp x hmul_zero

/-- The Hadamard contraction map `ψ_A(x) = x * A x^{m-1}`. -/
def hadamardContract (A : CubicTensor m n ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i * A.vecContract x i

theorem hadamardContract_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.hadamardContract x = fun i ↦ x i * A.vecContract x i :=
  rfl

@[simp, grind =]
theorem hadamardContract_apply (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    A.hadamardContract x i = x i * A.vecContract x i :=
  rfl

/-- The kernel `ker A = { x | A x^{m-1} = 0 }`. -/
def kerVecContract (A : CubicTensor m n ℝ) : Set (Fin n → ℝ) :=
  { x | A.vecContract x = 0 }

theorem kerVecContract_def (A : CubicTensor m n ℝ) :
    A.kerVecContract = { x | A.vecContract x = 0 } :=
  rfl

@[simp, grind =]
theorem mem_kerVecContract_iff {A : CubicTensor m n ℝ} {x : Fin n → ℝ} :
    x ∈ A.kerVecContract ↔ A.vecContract x = 0 :=
  Iff.rfl

/-- The Hadamard kernel `ker ψ_A = { x | x * A x^{m-1} = 0 }`. -/
def kerHadamardContract (A : CubicTensor m n ℝ) : Set (Fin n → ℝ) :=
  { x | A.hadamardContract x = 0 }

theorem kerHadamardContract_def (A : CubicTensor m n ℝ) :
    A.kerHadamardContract = { x | A.hadamardContract x = 0 } :=
  rfl

@[simp, grind =]
theorem mem_kerHadamardContract_iff {A : CubicTensor m n ℝ} {x : Fin n → ℝ} :
    x ∈ A.kerHadamardContract ↔ A.hadamardContract x = 0 :=
  Iff.rfl

/-- **Kernel characterization of column competence**: `A` is column competent if and only if
`ker ψ_A = ker A`. -/
theorem isColumnCompetent_iff_kerHadamardContract_eq_kerVecContract (A : CubicTensor m n ℝ) :
    A.IsColumnCompetent ↔ A.kerHadamardContract = A.kerVecContract := by
  simp only [isColumnCompetent_iff, Set.ext_iff, mem_kerHadamardContract_iff,
    mem_kerVecContract_iff, funext_iff, hadamardContract_apply, Pi.zero_apply]
  exact ⟨fun h x ↦ ⟨h x, fun hx i ↦ by rw [hx i, mul_zero]⟩, fun h x hx ↦ (h x).mp hx⟩

/-- Every nondegenerate tensor is an `R₀`-tensor. -/
theorem IsNondegenerate.isR0Tensor {A : CubicTensor m n ℝ} (hA : A.IsNondegenerate) :
    A.IsR0Tensor := by
  rw [isR0Tensor_iff]
  rintro ⟨x, hx0, hxne, hpos, _⟩
  apply hxne
  refine hA x fun i ↦ ?_
  rcases lt_or_eq_of_le (hx0 i) with hi | hi
  · rw [hpos i hi, mul_zero]
  · rw [← hi, zero_mul]

/-- Every nondegenerate tensor of order `2 ≤ m` is column competent. -/
theorem IsNondegenerate.isColumnCompetent (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNondegenerate) : A.IsColumnCompetent := by
  intro x hx
  have hx0 : x = 0 := hA x hx
  subst hx0
  funext i
  rw [vecContract_apply_of_pos (Nat.zero_lt_two.trans_le hm)]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs
  · let k₀ : Fin m := ⟨0, Nat.zero_lt_two.trans_le hm⟩
    let k₁ : Fin m := ⟨1, hm⟩
    have hne : k₁ ≠ k₀ := Fin.ne_of_val_ne Nat.one_ne_zero
    have hprod : ∏ k ∈ Finset.univ.erase k₀, (0 : Fin n → ℝ) (idx k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩) rfl
    rw [hprod, mul_zero]
  · rfl

private noncomputable def oddRoot (d : ℕ) (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ ((1 : ℝ) / (d : ℝ)) else -((-r) ^ ((1 : ℝ) / (d : ℝ)))

private lemma oddRoot_pow {d : ℕ} (hd : Odd d) (r : ℝ) : (oddRoot d r) ^ d = r := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  by_cases hr : 0 ≤ r
  · simp only [oddRoot, hr, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, one_div_mul_cancel hd0, Real.rpow_one]
  · simp only [oddRoot, hr, ↓reduceIte]
    have hrneg : 0 ≤ -r := by linarith
    rw [neg_pow, hd.neg_one_pow, neg_one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hrneg,
      one_div_mul_cancel hd0, Real.rpow_one, neg_neg]

private lemma oddRoot_nonneg_iff {d : ℕ} (hd : Odd d) (r : ℝ) : 0 ≤ oddRoot d r ↔ 0 ≤ r :=
  ⟨fun h ↦ oddRoot_pow hd r ▸ pow_nonneg h d, fun hr ↦ by
    simp only [oddRoot, hr, ↓reduceIte]; exact Real.rpow_nonneg hr _⟩

/-- **Row-diagonal column competence (sufficient condition)**: if `2 ≤ m`, `A` is row diagonal,
and `M(A)` is column competent, then `A` is column competent. -/
theorem IsRowDiagonal.isColumnCompetent_of_majorizationMatrix (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal)
    (hM : A.majorizationMatrix.IsColumnCompetent) :
    A.IsColumnCompetent := by
  intro x hx
  have hm1 : m - 1 ≠ 0 := by omega
  let y : Fin n → ℝ := fun j ↦ x j ^ (m - 1)
  have hvec : A.vecContract x = A.majorizationMatrix *ᵥ y := hrow.vecContract_eq hm x
  have hy_comp : ∀ i, y i * (A.majorizationMatrix *ᵥ y) i = 0 := fun i ↦ by
    rw [← hvec]
    rcases eq_or_ne (x i) 0 with hxi | hxi
    · simp [y, hxi, hm1]
    · rw [(mul_eq_zero.mp (hx i)).resolve_left hxi, mul_zero]
  rw [hvec]
  exact hM y hy_comp

/-- **Row-diagonal column competence (even order equivalence)**: for even order `2 ≤ m` and
row-diagonal `A`, `A` is column competent if and only if `M(A)` is column competent. -/
theorem IsRowDiagonal.isColumnCompetent_iff_majorizationMatrix (hm : 2 ≤ m) (he : Even m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) :
    A.IsColumnCompetent ↔ A.majorizationMatrix.IsColumnCompetent := by
  refine ⟨fun hA z hz ↦ ?_, hrow.isColumnCompetent_of_majorizationMatrix hm⟩
  have hodd : Odd (m - 1) := by obtain ⟨k, rfl⟩ := he; exact ⟨k - 1, by omega⟩
  let x : Fin n → ℝ := fun i ↦ oddRoot (m - 1) (z i)
  have hxz : (fun j ↦ x j ^ (m - 1)) = z := funext fun j ↦ oddRoot_pow hodd (z j)
  have hvec : A.vecContract x = A.majorizationMatrix *ᵥ z := by rw [hrow.vecContract_eq hm x, hxz]
  have hx_comp : ∀ i, x i * A.vecContract x i = 0 := fun i ↦ by
    rw [hvec]
    rcases eq_or_ne (z i) 0 with hzi | hzi
    · have hxi : x i = 0 := eq_zero_of_pow_eq_zero ((oddRoot_pow hodd (z i)).trans hzi)
      rw [hxi, zero_mul]
    · rw [(mul_eq_zero.mp (hz i)).resolve_left hzi, mul_zero]
  rw [← hvec]
  exact hA x hx_comp

/-- For even-order row-diagonal `A` (`2 ≤ m`), the `ω`-solution set of `TCP(q, A)` equals the
`w`-solution set of `LCP(M(A), q)`. -/
theorem IsRowDiagonal.omegaSolutionSet_eq_wSolutionSet (hm : 2 ≤ m) (he : Even m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) (q : Fin n → ℝ) :
    A.omegaSolutionSet q = Complementarity.wSolutionSet A.majorizationMatrix q := by
  have hodd : Odd (m - 1) := by obtain ⟨k, rfl⟩ := he; exact ⟨k - 1, by omega⟩
  have hm1 : m - 1 ≠ 0 := by omega
  ext ω
  simp only [mem_omegaSolutionSet_iff, isOmegaSolution_iff, Complementarity.mem_wSolutionSet_iff,
    Complementarity.isWSolution_iff, isTCPSolution_iff, Complementarity.isLCPSolution_iff]
  constructor
  · rintro ⟨x, ⟨hx0, hAx0, hmul⟩, rfl⟩
    refine ⟨fun j ↦ x j ^ (m - 1), ⟨fun i ↦ pow_nonneg (hx0 i) _, ?_, fun i ↦ ?_⟩, ?_⟩
    · rw [← hrow.vecContract_eq hm x]; exact hAx0
    · rw [← hrow.vecContract_eq hm x]
      rcases (hx0 i).eq_or_lt with hi | hi
      · simp [← hi, hm1]
      · have h0 := (mul_eq_zero.mp (hmul i)).resolve_left hi.ne'
        simpa [Pi.add_apply] using congrArg ((fun j ↦ x j ^ (m - 1)) i * ·) h0
    · rw [hrow.vecContract_eq hm x]
  · rintro ⟨z, ⟨hz0, hMz0, hmul⟩, rfl⟩
    let x : Fin n → ℝ := fun i ↦ oddRoot (m - 1) (z i)
    have hxz : (fun j ↦ x j ^ (m - 1)) = z := funext fun j ↦ oddRoot_pow hodd (z j)
    refine ⟨x, ⟨fun i ↦ (oddRoot_nonneg_iff hodd (z i)).mpr (hz0 i), ?_, fun i ↦ ?_⟩, ?_⟩
    · rw [hrow.vecContract_eq hm x, hxz]; exact hMz0
    · rw [hrow.vecContract_eq hm x, hxz]
      rcases (hz0 i).eq_or_lt with hi | hi
      · have hxi : x i = 0 := eq_zero_of_pow_eq_zero ((oddRoot_pow hodd (z i)).trans hi.symm)
        rw [hxi, zero_mul]
      · have h0 := (mul_eq_zero.mp (hmul i)).resolve_left hi.ne'
        simpa [Pi.add_apply] using congrArg (x i * ·) h0
    · rw [hrow.vecContract_eq hm x, hxz]

/-- **Row-diagonal equivalence for finiteness of `ω`-solutions**: for even-order row-diagonal
`A` (`2 ≤ m`), `M(A)` is column competent, `A` is column competent, and `TCP(q, A)` has finitely
many `ω`-solutions for every `q` are equivalent. -/
theorem IsRowDiagonal.even_tfae_omegaSolution (hm : 2 ≤ m) (he : Even m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) :
    List.TFAE [
      A.majorizationMatrix.IsColumnCompetent,
      A.IsColumnCompetent,
      ∀ q : Fin n → ℝ, (A.omegaSolutionSet q).Finite
    ] := by
  have h12 : A.majorizationMatrix.IsColumnCompetent ↔ A.IsColumnCompetent :=
    (hrow.isColumnCompetent_iff_majorizationMatrix hm he).symm
  have h13 : A.majorizationMatrix.IsColumnCompetent ↔
      ∀ q : Fin n → ℝ, (A.omegaSolutionSet q).Finite :=
    ((Matrix.isColumnCompetent_tfae A.majorizationMatrix).out 1 2).trans
      (forall_congr' fun q ↦ by rw [hrow.omegaSolutionSet_eq_wSolutionSet hm he q])
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- **Local `ω`-uniqueness for even-order row-diagonal column competent tensors**: every
`ω`-solution of `TCP(q, A)` is locally `ω`-unique. -/
theorem IsRowDiagonal.isLocallyOmegaUnique_of_isColumnCompetent (hm : 2 ≤ m) (he : Even m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) (hcomp : A.IsColumnCompetent)
    (q ω : Fin n → ℝ) (hω : A.IsOmegaSolution q ω) :
    A.IsLocallyOmegaUnique q ω := by
  have h23 : A.IsColumnCompetent ↔ ∀ q' : Fin n → ℝ, (A.omegaSolutionSet q').Finite :=
    (hrow.even_tfae_omegaSolution hm he).out 2 3
  exact isLocallyOmegaUnique_of_finite_omegaSolutionSet (h23.mp hcomp q) hω

end StructuralProperties

end CubicTensor
