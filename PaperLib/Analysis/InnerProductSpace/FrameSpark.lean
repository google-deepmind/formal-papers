module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.Approximation.SparseRecovery.Basic
public import PaperLib.LinearAlgebra.Matrix.Spark
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Examples
public import TauCeti.Analysis.InnerProductSpace.Frame.Function
public import TauCeti.Analysis.InnerProductSpace.Frame.Map
public import TauCeti.Analysis.InnerProductSpace.Frame.Multiplicity
public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
public import TauCeti.Analysis.InnerProductSpace.Frame.Restriction

/-!
# Finite Frame Spark and the Discrete Donoho--Elad Theorems

Finite-frame normalization, frame spark, and the discrete Donoho--Elad uncertainty and sparse
recovery theorems in inner product spaces over any `[RCLike 𝕜]`, bridging
`FiniteFrame.IsFrame` (`PaperLib.Analysis.InnerProductSpace.FiniteFrame`),
`TauCeti.synthesisMap` (`TauCeti.Analysis.InnerProductSpace.Frame`),
`PaperLib.NormedSpace.l0Encard` (`PaperLib.Analysis.Approximation.SparseRecovery.Basic`), and
`Matrix.spark` (`PaperLib.LinearAlgebra.Matrix.Spark`):

* Normalized finite frames (`FiniteFrame.IsNormalized`), pointwise unit normalization
  (`FiniteFrame.normalizeFrame`), preservation of frame bounds under normalization
  (`FiniteFrame.isFrame_normalizeFrame`), the span characterization of finite frames without
  redundant completeness/algebra binders
  (`FiniteFrame.isFrame_iff_span_range_eq_top_of_finiteDimensional`), and surjectivity of the
  synthesis operator (`FiniteFrame.IsFrame.surjective_synthesisMap`).
* Extended-natural frame spark `FiniteFrame.frameSpark` (`⨅` over linearly dependent finite
  subfamilies in `ℕ∞`), with kernel characterization
  (`FiniteFrame.frameSpark_eq_iInf_ker_synthesisMap`) and orthonormal-basis matrix spark bridge
  (`FiniteFrame.frameSpark_eq_matrix_spark`).
* Unique discrete `ℓ⁰`-minimization solutions (`FiniteFrame.IsUniqueFrameL0Solution`) and the
  discrete Donoho--Elad Spark Uncertainty Principle (`FiniteFrame.frameSpark_le_l0Encard_add`) and
  Spark Sparsity Theorem (`FiniteFrame.exists_atmost_one_l0Encard_le_iff_lt_frameSpark`,
  `FiniteFrame.isUniqueFrameL0Solution_of_two_mul_l0Encard_lt`,
  `FiniteFrame.isUniqueFrameL0Solution_of_l0Encard_lt_half`), including both directions of the
  `2 * k < frameSpark` threshold.
* Concrete example and sharpness on `EuclideanSpace ℝ (Fin 2)`: the 3-element normalized frame
  `FiniteFrame.stdDiagFrameFinTwo` (`{e₀, e₁, (e₀ + e₁)/√2}`) with `frameSpark = 3`, uniquely
  recovering `1`-sparse vectors while failing uniqueness at `2`-sparse vectors.

## Main declarations

* `FiniteFrame.IsNormalized`, `FiniteFrame.isNormalized_def`, `FiniteFrame.isNormalized_iff`,
  `FiniteFrame.normalizeFrame`, `FiniteFrame.normalizeFrame_def`,
  `FiniteFrame.normalizeFrame_apply`, `FiniteFrame.isNormalized_normalizeFrame`,
  `FiniteFrame.isFrame_normalizeFrame`
* `FiniteFrame.isFrame_iff_span_range_eq_top_of_finiteDimensional`,
  `FiniteFrame.IsFrame.surjective_synthesisMap`
* `FiniteFrame.frameSpark`, `FiniteFrame.frameSpark_def`, `FiniteFrame.le_frameSpark_iff`,
  `FiniteFrame.frameSpark_le_card_of_not_linearIndependent`,
  `FiniteFrame.linearIndependent_of_card_lt_frameSpark`,
  `FiniteFrame.IsNormalized.two_le_frameSpark`, `FiniteFrame.frameSpark_eq_top_iff`,
  `FiniteFrame.frameSpark_eq_iInf_ker_synthesisMap`, `FiniteFrame.frameSpark_eq_matrix_spark`
* `FiniteFrame.IsUniqueFrameL0Solution`, `FiniteFrame.isUniqueFrameL0Solution_def`,
  `FiniteFrame.isUniqueFrameL0Solution_iff`, `FiniteFrame.IsUniqueFrameL0Solution.apply_eq`,
  `FiniteFrame.IsUniqueFrameL0Solution.lt_of_ne`, `FiniteFrame.isUniqueFrameL0Solution_zero`,
  `FiniteFrame.IsUniqueFrameL0Solution.smul`
* `FiniteFrame.frameSpark_le_l0Encard_add`,
  `FiniteFrame.exists_atmost_one_l0Encard_le_iff_lt_frameSpark`,
  `FiniteFrame.isUniqueFrameL0Solution_of_two_mul_l0Encard_lt`,
  `FiniteFrame.isUniqueFrameL0Solution_of_l0Encard_lt_half`
* `FiniteFrame.stdDiagFrameFinTwo`, `FiniteFrame.isNormalized_stdDiagFrameFinTwo`,
  `FiniteFrame.isFrame_stdDiagFrameFinTwo`, `FiniteFrame.frameSpark_stdDiagFrameFinTwo`,
  `FiniteFrame.isUniqueFrameL0Solution_stdDiagFrameFinTwo_one`,
  `FiniteFrame.not_isUniqueFrameL0Solution_stdDiagFrameFinTwo_two`

## References

* K. Mahesh Krishna, *Continuous Donoho-Elad Spark Uncertainty Principle*, arXiv:2509.00001
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace
open PaperLib.NormedSpace

namespace FiniteFrame

/-! ### Normalized Frames, Normalization, and Synthesis Surjectivity -/

section Normalization

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A family `τ : ι → E` is normalized if `‖τ j‖ = 1` for every index `j`. -/
@[expose]
def IsNormalized (τ : ι → E) : Prop := ∀ j : ι, ‖τ j‖ = 1

/-- Definitional equation for `FiniteFrame.IsNormalized`. -/
theorem isNormalized_def (τ : ι → E) : IsNormalized τ = (∀ j : ι, ‖τ j‖ = 1) := rfl

/-- Characterization of `FiniteFrame.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {τ : ι → E} : IsNormalized τ ↔ ∀ j : ι, ‖τ j‖ = 1 := Iff.rfl

variable (𝕜) in
/-- Elementwise unit normalization `((‖τ j‖ : ℝ) : 𝕜)⁻¹ • τ j` over `𝕜`. -/
@[expose]
def normalizeFrame (τ : ι → E) (j : ι) : E :=
  ((‖τ j‖ : ℝ) : 𝕜)⁻¹ • τ j

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.normalizeFrame`. -/
theorem normalizeFrame_def (τ : ι → E) :
    normalizeFrame 𝕜 τ = fun j ↦ ((‖τ j‖ : ℝ) : 𝕜)⁻¹ • τ j := rfl

/-- Pointwise evaluation formula for `FiniteFrame.normalizeFrame`. -/
@[simp, grind =]
theorem normalizeFrame_apply (τ : ι → E) (j : ι) :
    normalizeFrame 𝕜 τ j = ((‖τ j‖ : ℝ) : 𝕜)⁻¹ • τ j := rfl

/-- If every vector `τ j` is nonzero, then `normalizeFrame 𝕜 τ` is normalized. -/
theorem isNormalized_normalizeFrame {τ : ι → E} (hnz : ∀ j : ι, τ j ≠ 0) :
    IsNormalized (normalizeFrame 𝕜 τ) := fun j ↦ by
  have hpos : 0 < ‖τ j‖ := norm_pos_iff.mpr (hnz j)
  rw [normalizeFrame_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Scaling each element of a finite frame of nonzero vectors by `‖τ j‖⁻¹` preserves the
finite-frame property. -/
theorem isFrame_normalizeFrame [Fintype ι] {τ : ι → E} (hτ : IsFrame 𝕜 τ)
    (hnz : ∀ j : ι, τ j ≠ 0) : IsFrame 𝕜 (normalizeFrame 𝕜 τ) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · obtain ⟨A, B, hAB⟩ := hτ
    refine ⟨A, B, hAB.pos_lower, hAB.lower_le_upper, fun x ↦ ?_⟩
    simpa [Fintype.sum_empty] using hAB.2.2 x
  · obtain ⟨A, B, hA, hAB_le, hbd⟩ := hτ
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let m : ℝ := Finset.univ.inf' hne fun j : ι ↦ ‖τ j‖ ^ 2
    let M : ℝ := Finset.univ.sup' hne fun j : ι ↦ ‖τ j‖ ^ 2
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hne).mpr fun j _ ↦
        sq_pos_of_pos (norm_pos_iff.mpr (hnz j))
    have hm_le : ∀ j : ι, m ≤ ‖τ j‖ ^ 2 := fun j ↦
      Finset.inf'_le (fun j : ι ↦ ‖τ j‖ ^ 2) (Finset.mem_univ j)
    have hle_M : ∀ j : ι, ‖τ j‖ ^ 2 ≤ M := fun j ↦
      Finset.le_sup' (fun j : ι ↦ ‖τ j‖ ^ 2) (Finset.mem_univ j)
    have hm_le_M : m ≤ M := (hm_le i₀).trans (hle_M i₀)
    have hM_pos : 0 < M := hm_pos.trans_le hm_le_M
    refine ⟨A / M, B / m, div_pos hA hM_pos,
      div_le_div₀ (hA.le.trans hAB_le) hAB_le hm_pos hm_le_M, fun x ↦ ?_⟩
    have hterm : ∀ j : ι,
        ‖⟪normalizeFrame 𝕜 τ j, x⟫_𝕜‖ ^ 2 = (‖τ j‖ ^ 2)⁻¹ * ‖⟪τ j, x⟫_𝕜‖ ^ 2 := fun j ↦ by
      rw [normalizeFrame_apply, inner_smul_left, map_inv₀, RCLike.conj_ofReal, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), mul_pow, inv_pow]
    simp_rw [hterm]
    refine ⟨?_, ?_⟩
    · calc (A / M) * ‖x‖ ^ 2 = M⁻¹ * (A * ‖x‖ ^ 2) := by ring
        _ ≤ M⁻¹ * ∑ j : ι, ‖⟪τ j, x⟫_𝕜‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hbd x).1 (inv_nonneg.mpr hM_pos.le)
        _ = ∑ j : ι, M⁻¹ * ‖⟪τ j, x⟫_𝕜‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j : ι, (‖τ j‖ ^ 2)⁻¹ * ‖⟪τ j, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr (hnz j))) (hle_M j)
    · calc ∑ j : ι, (‖τ j‖ ^ 2)⁻¹ * ‖⟪τ j, x⟫_𝕜‖ ^ 2
            ≤ ∑ j : ι, m⁻¹ * ‖⟪τ j, x⟫_𝕜‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact inv_anti₀ hm_pos (hm_le j)
        _ = m⁻¹ * ∑ j : ι, ‖⟪τ j, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ m⁻¹ * (B * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hbd x).2 (inv_nonneg.mpr hm_pos.le)
        _ = (B / m) * ‖x‖ ^ 2 := by ring

/-- In finite dimension over `𝕜` (`[RCLike 𝕜]`), a finite family `τ : ι → E` is a frame if and
only if its range spans `E`, without requiring external `[CompleteSpace E]` or `[Algebra ℝ _]`
binders. -/
theorem isFrame_iff_span_range_eq_top_of_finiteDimensional [Fintype ι] [FiniteDimensional 𝕜 E]
    (τ : ι → E) :
    IsFrame 𝕜 τ ↔ Submodule.span 𝕜 (Set.range τ) = ⊤ := by
  let _ : Module ℝ E := RestrictScalars.module ℝ 𝕜 E
  let _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have _ : ContinuousConstSMul ℝ E := IsScalarTower.continuousConstSMul ℝ 𝕜 E
  let _ : Algebra ℝ (E →L[𝕜] E) := inferInstance
  let _ : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) := inferInstance
  have _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact isFrame_iff_span_range_eq_top

/-- In finite dimension, the synthesis map `TauCeti.synthesisMap 𝕜 τ` of any finite frame `τ` is
surjective. -/
theorem IsFrame.surjective_synthesisMap [Fintype ι] [FiniteDimensional 𝕜 E] {τ : ι → E}
    (hτ : IsFrame 𝕜 τ) :
    Function.Surjective (TauCeti.synthesisMap 𝕜 τ) := by
  rw [← LinearMap.range_eq_top, TauCeti.range_synthesisMap,
    ← isFrame_iff_span_range_eq_top_of_finiteDimensional]
  exact hτ

end Normalization

/-! ### Frame Spark and Bridges -/

section FrameSparkDef

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
/-- The spark of a family `τ : ι → E` in `ℕ∞`: the minimum cardinality of a linearly dependent
finite subfamily `M : Finset ι` (`⊤` when `τ` is linearly independent). -/
@[expose]
def frameSpark (τ : ι → E) : ℕ∞ :=
  ⨅ (M : Finset ι) (_ : ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.val)), (M.card : ℕ∞)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.frameSpark`. -/
theorem frameSpark_def (τ : ι → E) :
    frameSpark 𝕜 τ =
      ⨅ (M : Finset ι) (_ : ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.val)), (M.card : ℕ∞) := rfl

/-- Lower bound characterization of `FiniteFrame.frameSpark`. -/
theorem le_frameSpark_iff {τ : ι → E} {k : ℕ∞} :
    k ≤ frameSpark 𝕜 τ ↔
      ∀ M : Finset ι, ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.val) → k ≤ (M.card : ℕ∞) := by
  simp [frameSpark_def]

/-- Every linearly dependent finite subfamily `M` gives an upper bound `frameSpark 𝕜 τ ≤ M.card`.
-/
theorem frameSpark_le_card_of_not_linearIndependent {τ : ι → E} {M : Finset ι}
    (hM : ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.val)) :
    frameSpark 𝕜 τ ≤ (M.card : ℕ∞) :=
  le_frameSpark_iff.mp le_rfl M hM

/-- Every finite subfamily strictly smaller than `frameSpark 𝕜 τ` is linearly independent. -/
theorem linearIndependent_of_card_lt_frameSpark {τ : ι → E} {M : Finset ι}
    (hM : (M.card : ℕ∞) < frameSpark 𝕜 τ) :
    LinearIndependent 𝕜 (fun j : M ↦ τ j.val) := by
  by_contra hdep
  exact not_le_of_gt hM (frameSpark_le_card_of_not_linearIndependent hdep)

/-- `frameSpark 𝕜 τ = ⊤` if and only if `τ` is linearly independent. -/
theorem frameSpark_eq_top_iff {τ : ι → E} :
    frameSpark 𝕜 τ = ⊤ ↔ LinearIndependent 𝕜 τ := by
  rw [← top_le_iff, le_frameSpark_iff, linearIndependent_iff_linearIndepOn_finset]
  refine ⟨fun h M ↦ ?_, fun h M hdep ↦ ?_⟩
  · by_contra hdep
    exact ENat.natCast_ne_top M.card (top_le_iff.mp (h M hdep))
  · exact absurd (h M) hdep

/-- The spark of a normalized family is at least `2`. -/
theorem IsNormalized.two_le_frameSpark {τ : ι → E} (hτ : IsNormalized τ) :
    2 ≤ frameSpark 𝕜 τ := by
  rw [le_frameSpark_iff]
  intro M hM
  by_contra hlt
  have hcard : M.card < 2 := by exact_mod_cast lt_of_not_ge hlt
  rcases Nat.lt_succ_iff.mp hcard |> le_iff_lt_or_eq.mp with h0 | h1
  · have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hM0
    exact hM linearIndependent_empty_type
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    apply hM
    refine Fintype.linearIndependent_iff.mpr fun g hg ⟨x, hx⟩ ↦ ?_
    obtain rfl : x = j := Finset.mem_singleton.mp hx
    rw [Finset.sum_eq_single ⟨x, hx⟩
      (fun y _ hy ↦ absurd (Subtype.ext (Finset.mem_singleton.mp y.property)) hy)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hg
    have hne : τ x ≠ 0 := fun h0 ↦ by
      have hn := hτ x
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    exact (smul_eq_zero.mp hg).resolve_right hne

end FrameSparkDef

section FrameSparkFintype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Kernel-sparsity characterization of `frameSpark`:
`frameSpark 𝕜 τ = ⨅ (d ≠ 0) (synthesisMap 𝕜 τ d = 0), l0Encard d`. -/
theorem frameSpark_eq_iInf_ker_synthesisMap (τ : ι → E) :
    frameSpark 𝕜 τ =
      ⨅ (d : EuclideanSpace 𝕜 ι) (_ : d ≠ 0) (_ : TauCeti.synthesisMap 𝕜 τ d = 0),
        l0Encard (d : ι → 𝕜) := by
  classical
  refine le_antisymm ?_ ?_
  · simp only [le_iInf_iff]
    intro d hd_ne hker
    let M : Finset ι := Finset.univ.filter fun j ↦ d j ≠ 0
    have hM_dep : ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.val) := fun hli ↦ by
      have hsum : ∑ j : M, d j.val • τ j.val = 0 := by
        rw [Finset.sum_coe_sort M (fun j ↦ d j • τ j),
          Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ by
            have h0 : d j = 0 := by simpa [M] using hj
            simp [h0],
          ← TauCeti.synthesisMap_apply, hker]
      have hcoef := Fintype.linearIndependent_iff.mp hli (fun j : M ↦ d j.val) hsum
      exact hd_ne (PiLp.ext fun j ↦
        if hj : j ∈ M then hcoef ⟨j, hj⟩ else by simpa [M] using hj)
    have hle := frameSpark_le_card_of_not_linearIndependent hM_dep
    have hcard : (M.card : ℕ∞) = l0Encard (d : ι → 𝕜) := by
      rw [l0Encard_def, show Function.support (d : ι → 𝕜) = (M : Set ι) by
        ext j; simp [M, Function.mem_support], Set.encard_coe_eq_coe_finsetCard]
    exact hcard ▸ hle
  · rw [le_frameSpark_iff]
    intro M hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, j₀, hj₀⟩ := hdep
    let d : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun j ↦ if hj : j ∈ M then c ⟨j, hj⟩ else 0
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v j₀.val) h0
      simp only [d, PiLp.zero_apply] at hval
      split_ifs at hval with hj
      · exact hj₀ hval
      · exact hj j₀.property
    have hker : TauCeti.synthesisMap 𝕜 τ d = 0 := by
      rw [TauCeti.synthesisMap_apply, ← Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ by
          simp [d, hj], ← Finset.sum_coe_sort M fun j ↦ d j • τ j]
      have heq : ∑ j : M, d j.val • τ j.val = ∑ j : M, c j • τ j.val :=
        Finset.sum_congr rfl fun j _ ↦ by simp [d, j.property]
      rw [heq, hsum]
    have hle_d : ⨅ (d : EuclideanSpace 𝕜 ι) (_ : d ≠ 0) (_ : TauCeti.synthesisMap 𝕜 τ d = 0),
        l0Encard (d : ι → 𝕜) ≤ l0Encard (d : ι → 𝕜) :=
      iInf₂_le_of_le d hd_ne (iInf_le _ hker)
    have hsupp : Function.support (d : ι → 𝕜) ⊆ (M : Set ι) := fun j hj ↦ by
      by_contra hjM
      rw [Finset.mem_coe] at hjM
      exact hj (by simp [d, hjM])
    exact hle_d.trans
      ((l0Encard_le_of_support_subset hsupp).trans_eq (Set.encard_coe_eq_coe_finsetCard M))

/-- With respect to any finite orthonormal basis `b` of `E`, the frame spark `frameSpark 𝕜 τ`
equals the matrix spark `Matrix.spark` of the synthesis matrix
`Matrix.of fun r j ↦ b.repr (τ j) r`. -/
theorem frameSpark_eq_matrix_spark {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) (τ : ι → E) :
    frameSpark 𝕜 τ = Matrix.spark (Matrix.of fun (r : κ) (j : ι) ↦ b.repr (τ j) r) := by
  classical
  let A : Matrix κ ι 𝕜 := Matrix.of fun (r : κ) (j : ι) ↦ b.repr (τ j) r
  have hlin (M : Finset ι) :
      LinearIndependent 𝕜 (fun j : M ↦ τ j.val) ↔
        LinearIndependent 𝕜 (fun j : M ↦ A.col j.val) := by
    let equiv : E ≃ₗ[𝕜] (κ → 𝕜) := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 𝕜 (κ → 𝕜))
    have hcol : (fun j : M ↦ A.col j.val) = (equiv : E →ₗ[𝕜] κ → 𝕜) ∘ fun j : M ↦ τ j.val := by
      ext j r
      rfl
    rw [hcol, LinearMap.linearIndependent_iff (equiv : E →ₗ[𝕜] κ → 𝕜) equiv.ker]
  refine le_antisymm ?_ ?_
  · rw [Matrix.le_spark_iff]
    intro x hx hAx
    let M : Finset ι := Finset.univ.filter fun j ↦ x j ≠ 0
    have hM_dep : ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.val) := by
      rw [hlin M]
      intro hli
      have hsum : ∑ j : M, x j.val • A.col j.val = 0 := by
        ext r
        have hr := congr_fun hAx r
        rw [Matrix.mulVec, dotProduct] at hr
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_coe_sort M fun j ↦ x j * A r j,
          Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ by
            have h0 : x j = 0 := by simpa [M] using hj
            simp [h0]]
        have hsum_eq : ∑ j : ι, x j * A r j = ∑ j : ι, A r j * x j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hsum_eq]
        exact hr
      have hcoef := Fintype.linearIndependent_iff.mp hli (fun j : M ↦ x j.val) hsum
      exact hx (funext fun j ↦ if hj : j ∈ M then hcoef ⟨j, hj⟩ else by simpa [M] using hj)
    have hle := frameSpark_le_card_of_not_linearIndependent hM_dep
    have hcard : M.card = (Function.support x).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext j
      simp [M, Function.mem_support]
    rwa [hcard] at hle
  · rw [le_frameSpark_iff]
    intro M hdep
    rw [hlin M, Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, j₀, hj₀⟩ := hdep
    let x : ι → 𝕜 := fun j ↦ if hj : j ∈ M then c ⟨j, hj⟩ else 0
    have hx : x ≠ 0 := fun h0 ↦ by
      have hv := congr_fun h0 j₀.val
      simp only [x, Pi.zero_apply] at hv
      split_ifs at hv with hj
      · exact hj₀ hv
      · exact hj j₀.property
    have hAx : A.mulVec x = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ by
          simp [x, hj], ← Finset.sum_coe_sort M fun j ↦ A r j * x j]
      have hr := congr_fun hsum r
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        Pi.zero_apply] at hr
      rw [Pi.zero_apply, ← hr]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [x, j.property, mul_comm]
    have hle := Matrix.spark_le_of_mulVec_eq_zero hx hAx
    have hcard : ((Function.support x).ncard : ℕ∞) ≤ (M.card : ℕ∞) := by
      exact_mod_cast (Set.ncard_le_ncard (fun j hj ↦ by
        by_contra hjM
        rw [Finset.mem_coe] at hjM
        exact hj (by simp [x, hjM])) (Set.toFinite (M : Set ι))).trans_eq
        (Set.ncard_coe_finset M)
    exact hle.trans hcard

/-! ### Discrete `ℓ⁰`-Minimization and Donoho--Elad Theorems -/

variable (𝕜) in
/-- Discrete `ℓ⁰`-minimization uniqueness predicate for synthesis by `τ : ι → E`:
`c` is the unique `ℓ⁰`-solution to `synthesisMap 𝕜 τ d = h` if `synthesisMap 𝕜 τ c = h` and every
distinct `d` with `synthesisMap 𝕜 τ d = h` has `l0Encard c < l0Encard d`. -/
@[expose]
def IsUniqueFrameL0Solution (τ : ι → E) (h : E) (c : EuclideanSpace 𝕜 ι) : Prop :=
  TauCeti.synthesisMap 𝕜 τ c = h ∧
    ∀ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c →
      l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsUniqueFrameL0Solution`. -/
theorem isUniqueFrameL0Solution_def (τ : ι → E) (h : E) (c : EuclideanSpace 𝕜 ι) :
    IsUniqueFrameL0Solution 𝕜 τ h c =
      (TauCeti.synthesisMap 𝕜 τ c = h ∧
        ∀ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c →
          l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜)) := rfl

/-- Characterization of `FiniteFrame.IsUniqueFrameL0Solution`. -/
@[simp, grind =]
theorem isUniqueFrameL0Solution_iff {τ : ι → E} {h : E} {c : EuclideanSpace 𝕜 ι} :
    IsUniqueFrameL0Solution 𝕜 τ h c ↔
      TauCeti.synthesisMap 𝕜 τ c = h ∧
        ∀ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c →
          l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜) := Iff.rfl

/-- A unique discrete `ℓ⁰`-solution satisfies `TauCeti.synthesisMap 𝕜 τ c = h`. -/
theorem IsUniqueFrameL0Solution.apply_eq {τ : ι → E} {h : E} {c : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueFrameL0Solution 𝕜 τ h c) : TauCeti.synthesisMap 𝕜 τ c = h := hc.1

/-- Any distinct feasible `d` has strictly larger `l0Encard` than a unique discrete
`ℓ⁰`-solution `c`. -/
theorem IsUniqueFrameL0Solution.lt_of_ne {τ : ι → E} {h : E} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueFrameL0Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h) (hne : d ≠ c) :
    l0Encard (c : ι → 𝕜) < l0Encard (d : ι → 𝕜) :=
  hc.2 d hd hne

/-- `0` is always the unique discrete `ℓ⁰`-solution for `h = 0`. -/
theorem isUniqueFrameL0Solution_zero (τ : ι → E) :
    IsUniqueFrameL0Solution 𝕜 τ 0 (0 : EuclideanSpace 𝕜 ι) := by
  refine ⟨map_zero _, fun d _ hne ↦ ?_⟩
  have hd0 : (d : ι → 𝕜) ≠ 0 := fun h0 ↦ hne (PiLp.ext fun j ↦ congr_fun h0 j)
  simpa using l0Encard_pos_iff.mpr hd0

/-- Nonzero scalar multiplication preserves unique discrete `ℓ⁰`-solutions. -/
theorem IsUniqueFrameL0Solution.smul {τ : ι → E} {h : E} {c : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueFrameL0Solution 𝕜 τ h c) {r : 𝕜} (hr : r ≠ 0) :
    IsUniqueFrameL0Solution 𝕜 τ (r • h) (r • c) := by
  refine ⟨by rw [map_smul, hc.1], fun d hd hne ↦ ?_⟩
  have hinv : TauCeti.synthesisMap 𝕜 τ (r⁻¹ • d) = h := by rw [map_smul, hd, inv_smul_smul₀ hr]
  have hne' : r⁻¹ • d ≠ c := fun heq ↦ hne (by rw [← heq, smul_inv_smul₀ hr])
  have hlt := hc.lt_of_ne hinv hne'
  have hsmul_c : ((r • c : EuclideanSpace 𝕜 ι) : ι → 𝕜) = r • (c : ι → 𝕜) := rfl
  have hsmul_d : ((r⁻¹ • d : EuclideanSpace 𝕜 ι) : ι → 𝕜) = r⁻¹ • (d : ι → 𝕜) := rfl
  rw [hsmul_d, l0Encard_smul_of_ne_zero (inv_ne_zero hr)] at hlt
  rwa [hsmul_c, l0Encard_smul_of_ne_zero hr]

/-- **Donoho--Elad Spark Uncertainty Principle**: if distinct `a, b : EuclideanSpace 𝕜 ι` have
`TauCeti.synthesisMap 𝕜 τ a = TauCeti.synthesisMap 𝕜 τ b`, then
`frameSpark 𝕜 τ ≤ l0Encard a + l0Encard b`. -/
theorem frameSpark_le_l0Encard_add (τ : ι → E) {a b : EuclideanSpace 𝕜 ι}
    (hne : a ≠ b) (hab : TauCeti.synthesisMap 𝕜 τ a = TauCeti.synthesisMap 𝕜 τ b) :
    frameSpark 𝕜 τ ≤ l0Encard (a : ι → 𝕜) + l0Encard (b : ι → 𝕜) := by
  rw [frameSpark_eq_iInf_ker_synthesisMap]
  have hdiff_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_ker : TauCeti.synthesisMap 𝕜 τ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hle : ⨅ (d : EuclideanSpace 𝕜 ι) (_ : d ≠ 0) (_ : TauCeti.synthesisMap 𝕜 τ d = 0),
      l0Encard (d : ι → 𝕜) ≤ l0Encard ((a - b : EuclideanSpace 𝕜 ι) : ι → 𝕜) :=
    iInf₂_le_of_le (a - b) hdiff_ne (iInf_le _ hdiff_ker)
  have hsub : ((a - b : EuclideanSpace 𝕜 ι) : ι → 𝕜) = (a : ι → 𝕜) - (b : ι → 𝕜) := rfl
  have hadd := l0Encard_add_le (a : ι → 𝕜) (-b : ι → 𝕜)
  rw [← sub_eq_add_neg, l0Encard_neg neg_zero] at hadd
  exact hle.trans (hsub ▸ hadd)

/-- **Donoho--Elad Spark Sparsity Theorem (part i)**: for `k : ℕ`, there is at most one `c`
satisfying `TauCeti.synthesisMap 𝕜 τ c = h` and `l0Encard c ≤ k` for every `h : E` if and only if
`2 * k < frameSpark 𝕜 τ`. -/
theorem exists_atmost_one_l0Encard_le_iff_lt_frameSpark (τ : ι → E) (k : ℕ) :
    (∀ h : E, ∀ c d : EuclideanSpace 𝕜 ι,
      TauCeti.synthesisMap 𝕜 τ c = h → l0Encard (c : ι → 𝕜) ≤ k →
      TauCeti.synthesisMap 𝕜 τ d = h → l0Encard (d : ι → 𝕜) ≤ k → c = d) ↔
      ((2 * k : ℕ) : ℕ∞) < frameSpark 𝕜 τ := by
  classical
  constructor
  · intro huniq
    by_contra hle
    have hnot : frameSpark 𝕜 τ ≤ ((2 * k : ℕ) : ℕ∞) := not_lt.mp hle
    have hex : ∃ d : EuclideanSpace 𝕜 ι, d ≠ 0 ∧ TauCeti.synthesisMap 𝕜 τ d = 0 ∧
        l0Encard (d : ι → 𝕜) ≤ ((2 * k : ℕ) : ℕ∞) := by
      rw [frameSpark_eq_iInf_ker_synthesisMap] at hnot
      by_contra hnone
      push Not at hnone
      have hge : ((2 * k + 1 : ℕ) : ℕ∞) ≤
          ⨅ (d : EuclideanSpace 𝕜 ι) (_ : d ≠ 0) (_ : TauCeti.synthesisMap 𝕜 τ d = 0),
            l0Encard (d : ι → 𝕜) := by
        simp only [le_iInf_iff]
        intro d hd hker
        have hgt := hnone d hd hker
        exact Order.add_one_le_of_lt hgt
      have hbad : ((2 * k + 1 : ℕ) : ℕ∞) ≤ ((2 * k : ℕ) : ℕ∞) := hge.trans hnot
      exact absurd (by exact_mod_cast hbad : 2 * k + 1 ≤ 2 * k) (by omega)
    obtain ⟨d, hd_ne, hd_ker, hd_card⟩ := hex
    let S : Finset ι := Finset.univ.filter fun j ↦ d j ≠ 0
    have hScard : S.card ≤ 2 * k := by
      have hsupp : (Function.support (d : ι → 𝕜)) = (S : Set ι) := by
        ext j; simp [S, Function.mem_support]
      rw [l0Encard_def, hsupp, Set.encard_coe_eq_coe_finsetCard] at hd_card
      exact_mod_cast hd_card
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := min k S.card)
      (min_le_right k S.card)
    let B : Finset ι := S \ A
    have hBcard : B.card ≤ k := by
      rw [Finset.card_sdiff_of_subset hAS, hAcard]
      omega
    let a : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun j ↦ if j ∈ A then d j else 0
    let b : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun j ↦ if j ∈ B then -d j else 0
    have ha_supp : l0Encard (a : ι → 𝕜) ≤ k := by
      have hsub : Function.support (a : ι → 𝕜) ⊆ (A : Set ι) := fun j hj ↦ by
        by_contra hjA
        rw [Finset.mem_coe] at hjA
        exact hj (by simp [a, hjA])
      exact (l0Encard_le_of_support_subset hsub).trans
        ((Set.encard_coe_eq_coe_finsetCard A).le.trans
          (by exact_mod_cast hAcard.trans_le (min_le_left _ _)))
    have hb_supp : l0Encard (b : ι → 𝕜) ≤ k := by
      have hsub : Function.support (b : ι → 𝕜) ⊆ (B : Set ι) := fun j hj ↦ by
        by_contra hjB
        rw [Finset.mem_coe] at hjB
        exact hj (by simp [b, hjB])
      exact (l0Encard_le_of_support_subset hsub).trans
        ((Set.encard_coe_eq_coe_finsetCard B).le.trans (by exact_mod_cast hBcard))
    have hab_eq : TauCeti.synthesisMap 𝕜 τ a = TauCeti.synthesisMap 𝕜 τ b := by
      have hdiff : a - b = d := PiLp.ext fun j ↦ by
        simp only [PiLp.sub_apply, a, b, B, Finset.mem_sdiff]
        by_cases hjS : j ∈ S
        · by_cases hjA : j ∈ A
          · simp [hjA]
          · simp [hjA, hjS]
        · have hd0 : d j = 0 := by simpa [S] using hjS
          have hjA : j ∉ A := fun h ↦ hjS (hAS h)
          simp [hjA, hjS, hd0]
      rw [← sub_eq_zero, ← map_sub, hdiff, hd_ker]
    have hab_eq_val := huniq (TauCeti.synthesisMap 𝕜 τ a) a b rfl ha_supp hab_eq.symm hb_supp
    have hdiff0 : a - b = 0 := sub_eq_zero.mpr hab_eq_val
    have hd_zero : d = 0 := by
      refine PiLp.ext fun j ↦ ?_
      have hj := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v j) hdiff0
      simp only [PiLp.sub_apply, PiLp.zero_apply, a, b, B, Finset.mem_sdiff] at hj
      by_cases hjS : j ∈ S
      · by_cases hjA : j ∈ A
        · simpa [hjA] using hj
        · simpa [hjA, hjS] using hj
      · simpa [S] using hjS
    exact hd_ne hd_zero
  · intro hlt h c d hc hc_le hd hd_le
    by_contra hne
    have h1 := frameSpark_le_l0Encard_add τ hne (hc.trans hd.symm)
    have h2 : l0Encard (c : ι → 𝕜) + l0Encard (d : ι → 𝕜) ≤ ((2 * k : ℕ) : ℕ∞) := by
      have hle' : l0Encard (c : ι → 𝕜) + l0Encard (d : ι → 𝕜) ≤ (k : ℕ∞) + (k : ℕ∞) :=
        add_le_add hc_le hd_le
      simpa [Nat.cast_mul, Nat.cast_ofNat, two_mul] using hle'
    exact not_lt_of_ge (h1.trans h2) hlt

/-- **Donoho--Elad Spark Sparsity Theorem (part ii, `ℕ∞` form)**: if
`TauCeti.synthesisMap 𝕜 τ c = h` and `2 * l0Encard c < frameSpark 𝕜 τ` in `ℕ∞`, then `c` is the
unique discrete `ℓ⁰`-solution for `h`. -/
theorem isUniqueFrameL0Solution_of_two_mul_l0Encard_lt (τ : ι → E) {h : E}
    {c : EuclideanSpace 𝕜 ι} (hc_eq : TauCeti.synthesisMap 𝕜 τ c = h)
    (hc_lt : 2 * l0Encard (c : ι → 𝕜) < frameSpark 𝕜 τ) :
    IsUniqueFrameL0Solution 𝕜 τ h c := by
  refine ⟨hc_eq, fun d hd hne ↦ ?_⟩
  have hS := frameSpark_le_l0Encard_add τ hne (hd.trans hc_eq.symm)
  have hne_top : l0Encard (c : ι → 𝕜) ≠ ⊤ := by
    intro htop
    rw [htop] at hc_lt
    simp at hc_lt
  have hlt : l0Encard (c : ι → 𝕜) + l0Encard (c : ι → 𝕜) <
      l0Encard (d : ι → 𝕜) + l0Encard (c : ι → 𝕜) := by
    rw [← two_mul]
    exact hc_lt.trans_le hS
  exact (ENat.add_lt_add_iff_right hne_top).mp hlt

/-- **Donoho--Elad Spark Sparsity Theorem (part ii, `ℝ≥0∞` half-spark form)**: if
`TauCeti.synthesisMap 𝕜 τ c = h` and `l0Encard c < (frameSpark 𝕜 τ : ℝ≥0∞) / 2`, then `c` is the
unique discrete `ℓ⁰`-solution for `h`. -/
theorem isUniqueFrameL0Solution_of_l0Encard_lt_half (τ : ι → E) {h : E}
    {c : EuclideanSpace 𝕜 ι} (hc_eq : TauCeti.synthesisMap 𝕜 τ c = h)
    (hc_lt : ((l0Encard (c : ι → 𝕜) : ℕ∞) : ℝ≥0∞) < (frameSpark 𝕜 τ : ℝ≥0∞) / 2) :
    IsUniqueFrameL0Solution 𝕜 τ h c := by
  refine isUniqueFrameL0Solution_of_two_mul_l0Encard_lt τ hc_eq ?_
  have h2c : 2 * ((l0Encard (c : ι → 𝕜) : ℕ∞) : ℝ≥0∞) < (frameSpark 𝕜 τ : ℝ≥0∞) := by
    calc (2 : ℝ≥0∞) * ((l0Encard (c : ι → 𝕜) : ℕ∞) : ℝ≥0∞)
        < 2 * ((frameSpark 𝕜 τ : ℝ≥0∞) / 2) :=
          ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hc_lt
      _ = (frameSpark 𝕜 τ : ℝ≥0∞) := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  exact_mod_cast h2c

end FrameSparkFintype

/-! ### Non-Degenerate Normalized Frame Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Three-vector normalized frame `(e₀, e₁, (e₀ + e₁)/√2)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def stdDiagFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]

/-- Definitional equation for `FiniteFrame.stdDiagFrameFinTwo`. -/
theorem stdDiagFrameFinTwo_def :
    stdDiagFrameFinTwo = fun i : Fin 3 ↦ match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 1]
      | 2 => WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
  funext i; fin_cases i <;> rfl

/-- Evaluation of `stdDiagFrameFinTwo` at index `0`. -/
@[simp, grind =]
theorem stdDiagFrameFinTwo_zero : stdDiagFrameFinTwo 0 = WithLp.toLp 2 ![1, 0] := rfl

/-- Evaluation of `stdDiagFrameFinTwo` at index `1`. -/
@[simp, grind =]
theorem stdDiagFrameFinTwo_one : stdDiagFrameFinTwo 1 = WithLp.toLp 2 ![0, 1] := rfl

/-- Evaluation of `stdDiagFrameFinTwo` at index `2`. -/
@[simp, grind =]
theorem stdDiagFrameFinTwo_two :
    stdDiagFrameFinTwo 2 = WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2] := rfl

/-- `stdDiagFrameFinTwo` is a normalized family. -/
theorem isNormalized_stdDiagFrameFinTwo : IsNormalized stdDiagFrameFinTwo := fun j ↦ by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  fin_cases j
  · simp [stdDiagFrameFinTwo_zero]
  · simp [stdDiagFrameFinTwo_one]
  · change ‖stdDiagFrameFinTwo 2 0‖ ^ 2 + ‖stdDiagFrameFinTwo 2 1‖ ^ 2 = 1
    simp only [stdDiagFrameFinTwo_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    norm_num

/-- `stdDiagFrameFinTwo` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_stdDiagFrameFinTwo : IsFrame ℝ stdDiagFrameFinTwo := by
  refine ⟨1, 2, by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    stdDiagFrameFinTwo_zero, stdDiagFrameFinTwo_one, stdDiagFrameFinTwo_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hsq2 : (x 0 * (Real.sqrt 2 / 2) + x 1 * (Real.sqrt 2 / 2)) ^ 2 =
      (x 0 + x 1) ^ 2 / 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hs]
    ring
  rw [hsq2]
  constructor <;> nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `stdDiagFrameFinTwo` has exact frame spark `3`. -/
theorem frameSpark_stdDiagFrameFinTwo : frameSpark ℝ stdDiagFrameFinTwo = 3 := by
  refine le_antisymm ?_ ?_
  · have hdep : ¬ LinearIndependent ℝ (fun j : (Finset.univ : Finset (Fin 3)) ↦
        stdDiagFrameFinTwo j.val) := fun hli ↦ by
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Finset.card_univ, Fintype.card_fin,
        finrank_euclideanSpace_fin] at hle
      omega
    have hle := frameSpark_le_card_of_not_linearIndependent hdep
    simpa using hle
  · rw [le_frameSpark_iff]
    intro M hdep
    by_contra hlt
    have hcard : M.card ≤ 2 := by
      have : M.card < 3 := by exact_mod_cast lt_of_not_ge hlt
      omega
    have hli : LinearIndependent ℝ (fun j : M ↦ stdDiagFrameFinTwo j.val) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨i, hiM⟩
      let d : Fin 3 → ℝ := fun j ↦ if hj : j ∈ M then c ⟨j, hj⟩ else 0
      have hsum : ∑ j : Fin 3, d j • stdDiagFrameFinTwo j = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ by simp [d, hj],
          ← Finset.sum_coe_sort M fun j ↦ d j • stdDiagFrameFinTwo j]
        convert hc using 2
        simp [d]
      have h0 : d 0 + (Real.sqrt 2 / 2) * d 2 = 0 := by
        have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
        rw [Fin.sum_univ_three] at hv
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          stdDiagFrameFinTwo_zero, stdDiagFrameFinTwo_one, stdDiagFrameFinTwo_two,
          Matrix.cons_val_zero] at hv
        linarith
      have h1 : d 1 + (Real.sqrt 2 / 2) * d 2 = 0 := by
        have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
        rw [Fin.sum_univ_three] at hv
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          stdDiagFrameFinTwo_zero, stdDiagFrameFinTwo_one, stdDiagFrameFinTwo_two,
          Matrix.cons_val_one, Matrix.cons_val_zero] at hv
        linarith
      have hs0 : Real.sqrt 2 / 2 ≠ 0 := by positivity
      have hd_eq (j : Fin 3) (hj : j ∉ M) : d j = 0 := by simp [d, hj]
      have hd_mem : d i = 0 := by
        by_cases h0M : (0 : Fin 3) ∈ M <;> by_cases h1M : (1 : Fin 3) ∈ M <;>
          by_cases h2M : (2 : Fin 3) ∈ M
        · have : M = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
            fin_cases x <;> assumption
          rw [this, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        · have hd2 : d 2 = 0 := hd_eq 2 h2M
          rw [hd2, mul_zero, add_zero] at h0 h1
          fin_cases i <;> first | exact h0 | exact h1 | exact hd2
        · have hd1 : d 1 = 0 := hd_eq 1 h1M
          rw [hd1, zero_add, mul_eq_zero, or_iff_right hs0] at h1
          rw [h1, mul_zero, add_zero] at h0
          fin_cases i <;> first | exact h0 | exact hd1 | exact h1
        · have hd1 : d 1 = 0 := hd_eq 1 h1M
          have hd2 : d 2 = 0 := hd_eq 2 h2M
          rw [hd2, mul_zero, add_zero] at h0
          fin_cases i <;> first | exact h0 | exact hd1 | exact hd2
        · have hd0 : d 0 = 0 := hd_eq 0 h0M
          rw [hd0, zero_add, mul_eq_zero, or_iff_right hs0] at h0
          rw [h0, mul_zero, add_zero] at h1
          fin_cases i <;> first | exact hd0 | exact h1 | exact h0
        · have hd0 : d 0 = 0 := hd_eq 0 h0M
          have hd2 : d 2 = 0 := hd_eq 2 h2M
          rw [hd2, mul_zero, add_zero] at h1
          fin_cases i <;> first | exact hd0 | exact h1 | exact hd2
        · have hd0 : d 0 = 0 := hd_eq 0 h0M
          have hd1 : d 1 = 0 := hd_eq 1 h1M
          rw [hd0, zero_add, mul_eq_zero, or_iff_right hs0] at h0
          fin_cases i <;> first | exact hd0 | exact hd1 | exact h0
        · have hd0 : d 0 = 0 := hd_eq 0 h0M
          have hd1 : d 1 = 0 := hd_eq 1 h1M
          have hd2 : d 2 = 0 := hd_eq 2 h2M
          fin_cases i <;> first | exact hd0 | exact hd1 | exact hd2
      simpa [d, hiM] using hd_mem
    exact hdep hli

/-- Positive non-vacuity witness: on `stdDiagFrameFinTwo` (`frameSpark = 3`), the `1`-sparse
coefficient vector `(1, 0, 0)` has `2 * l0Encard = 2 < 3`, so it is the unique `ℓ⁰`-solution
for `e₀`. -/
theorem isUniqueFrameL0Solution_stdDiagFrameFinTwo_one :
    let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    IsUniqueFrameL0Solution ℝ stdDiagFrameFinTwo
      (TauCeti.synthesisMap ℝ stdDiagFrameFinTwo c₀) c₀ := by
  intro c₀
  refine isUniqueFrameL0Solution_of_two_mul_l0Encard_lt stdDiagFrameFinTwo rfl ?_
  have hcard : l0Encard (c₀ : Fin 3 → ℝ) = 1 := by
    have hsupp : Function.support (c₀ : Fin 3 → ℝ) = {(0 : Fin 3)} := by
      ext j
      fin_cases j <;> simp [c₀]
    rw [l0Encard_def, hsupp, Set.encard_singleton]
  rw [hcard, frameSpark_stdDiagFrameFinTwo]
  norm_num

/-- Sharpness witness: on `stdDiagFrameFinTwo` (`frameSpark = 3`), the `2`-sparse coefficient
vector `(0, -1, √2)` synthesizes `e₀ = (1, 0)` just like the `1`-sparse vector `(1, 0, 0)`, so
`(0, -1, √2)` is not the unique `ℓ⁰`-solution. -/
theorem not_isUniqueFrameL0Solution_stdDiagFrameFinTwo_two :
    let c₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, Real.sqrt 2]
    ¬ IsUniqueFrameL0Solution ℝ stdDiagFrameFinTwo
      (TauCeti.synthesisMap ℝ stdDiagFrameFinTwo c₁) c₁ := by
  intro c₁ huniq
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hs0 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have heq : TauCeti.synthesisMap ℝ stdDiagFrameFinTwo c₀ =
      TauCeti.synthesisMap ℝ stdDiagFrameFinTwo c₁ := by
    ext r
    simp only [TauCeti.synthesisMap_apply, Fin.sum_univ_three, c₀, c₁]
    fin_cases r
    · simp [hs0]
    · simp [hs0]
  have hne : c₀ ≠ c₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [c₀, c₁] at h0
  have hlt := huniq.lt_of_ne heq hne
  have hc0 : l0Encard (c₀ : Fin 3 → ℝ) = 1 := by
    have hsupp : Function.support (c₀ : Fin 3 → ℝ) = {(0 : Fin 3)} := by
      ext j
      fin_cases j <;> simp [c₀]
    rw [l0Encard_def, hsupp, Set.encard_singleton]
  have hc1 : l0Encard (c₁ : Fin 3 → ℝ) = 2 := by
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hsupp : Function.support (c₁ : Fin 3 → ℝ) = {(1 : Fin 3), 2} := by
      ext j
      fin_cases j <;> simp [c₁, hsq]
    rw [l0Encard_def, hsupp, Set.encard_pair (by decide)]
  rw [hc0, hc1] at hlt
  exact absurd (by exact_mod_cast hlt : (2 : ℕ) < 1) (by decide)

end Witnesses

end FiniteFrame
