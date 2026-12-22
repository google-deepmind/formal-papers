module

public import PaperLib.Analysis.SequenceSpace.BKSpace

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Grunblum's Basis Criterion and Coordinate BK/AK-Spaces of Schauder Bases

This module proves Grunblum's intrinsic partial-sum characterization of classical Schauder bases
and constructs both the direct coordinate BK/AK-space embedding on `X` and the genuine
sequence-subspace carrier `PaperLib.SchauderBasis.CoordSeqSpace B` associated with any
`SchauderBasis 𝕜 X`.

## Main definitions

* `PaperLib.SchauderBasis.ofGrunblum`: construction of a `SchauderBasis 𝕜 X` from Grunblum's
  partial-sum norm estimate and dense linear span.
* `PaperLib.SchauderBasis.coordToSeqLM`: linear coordinate map `X →ₗ[𝕜] (ℕ → 𝕜)` associated with
  a Schauder basis.
* `PaperLib.SchauderBasis.CoordSeqSpace`, `PaperLib.SchauderBasis.CoordSeqSpace.toVec`: genuine
  coordinate sequence space `M_B = range (coordToSeqLM B) ⊆ (ℕ → 𝕜)` with transported norm.
* `PaperLib.SchauderBasis.coordSeqLinearIsometryEquiv`: canonical linear isometry
  `X ≃ₗᵢ[𝕜] CoordSeqSpace B`.
* `PaperLib.SchauderBasis.coordSeqToSeqLM`, `PaperLib.SchauderBasis.coordSeqSchauderBasis`:
  forgetful sequence inclusion `CoordSeqSpace B →ₗ[𝕜] (ℕ → 𝕜)` and transported Schauder basis.

## Main results

* **Grunblum's characterization of `SchauderBasis`**:
  `PaperLib.SchauderBasis.linearIndependent_of_grunblum`, `PaperLib.SchauderBasis.ne_zero`,
  `PaperLib.SchauderBasis.exists_partialSum_norm_le`,
  `PaperLib.SchauderBasis.topologicalClosure_span_range`, `PaperLib.SchauderBasis.coe_ofGrunblum`,
  `PaperLib.SchauderBasis.norm_proj_ofGrunblum_le`,
  `PaperLib.SchauderBasis.exists_eq_iff_grunblum`.
* **Canonical coordinate BK- and AK-spaces**:
  `PaperLib.SchauderBasis.coordToSeqLM_injective`,
  `PaperLib.SchauderBasis.isBKSpace_coordToSeqLM`,
  `PaperLib.SchauderBasis.isAKSpace_coordToSeqLM`,
  `PaperLib.SchauderBasis.coordSeqToSeqLM_injective`,
  `PaperLib.SchauderBasis.tendsto_norm_sum_coordSeqSpace`,
  `PaperLib.SchauderBasis.isBKSpace_coordSeqToSeqLM`,
  `PaperLib.SchauderBasis.isAKSpace_coordSeqToSeqLM`.
* **Hypothesis-sharpness witnesses on `C₀(ℕ, ℝ)`**:
  `PaperLib.SchauderBasis.not_exists_schauderBasis_c0_insert_zero`,
  `PaperLib.SchauderBasis.not_exists_schauderBasis_c0_shift`.

## References

* M. M. Grinblyum, *Certain theorems on the basis in a space of type (B)*, Dokl. Akad. Nauk SSSR
  31 (1941), 428–432.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I: Sequence Spaces*, Springer, 1977,
  Proposition 1.a.3, `doi:10.1007/978-3-642-66557-8`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  `doi:10.1007/978-1-4612-0603-3`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016,
  `doi:10.1007/978-3-319-31557-7`.
* K. Mahesh Krishna, *Improving Casazza-Kalton-Christensen-van Eijndhoven Perturbation with
  Applications*, arXiv:2109.02127 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ZeroAtInfty

namespace PaperLib.SchauderBasis

open _root_.SchauderBasis

/-! ### Section 1: Grunblum's characterization of Schauder bases -/

section GrunblumForward

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma finsSum_eq_linearCombination {τ : ℕ → X} (l : ℕ →₀ 𝕜) {m : ℕ}
    (hm : l.support.sup id + 1 ≤ m) :
    ∑ k ∈ Finset.range m, l k • τ k = Finsupp.linearCombination 𝕜 τ l := by
  have hsub : l.support ⊆ Finset.range m := fun k hk ↦
    Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le hm)
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_subset hsub (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])]

private lemma grunblum_finsupp_partialSum_le {τ : ℕ → X} {b : ℝ}
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (n : ℕ) (l : ℕ →₀ 𝕜) :
    ‖∑ k ∈ Finset.range n, l k • τ k‖ ≤ b * ‖Finsupp.linearCombination 𝕜 τ l‖ := by
  let m : ℕ := max (l.support.sup id + 1) (n + 1)
  have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  have heq := finsSum_eq_linearCombination (τ := τ) l
    (le_max_left (l.support.sup id + 1) (n + 1) : l.support.sup id + 1 ≤ m)
  rw [← heq]
  exact hbound (fun k ↦ l k) hnm

/-- Any sequence of nonzero vectors satisfying Grunblum's partial-sum norm inequality is
`𝕜`-linearly independent. -/
theorem linearIndependent_of_grunblum {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖) :
    LinearIndependent 𝕜 τ := by
  refine linearIndependent_iff.mpr fun l hl ↦ Finsupp.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hprev : ∑ k ∈ Finset.range n, l k • τ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [ih k (Finset.mem_range.mp hk)]
    have hsucc : ∑ k ∈ Finset.range (n + 1), l k • τ k = l n • τ n := by
      rw [Finset.sum_range_succ, hprev, zero_add]
    have hle := grunblum_finsupp_partialSum_le hbound (n + 1) l
    rw [hsucc, hl, norm_zero, mul_zero] at hle
    exact (smul_eq_zero.mp (norm_le_zero_iff.mp hle)).resolve_right (hnez n)

/-- Every basis vector of a `SchauderBasis` is nonzero. -/
theorem ne_zero (B : SchauderBasis 𝕜 X) (n : ℕ) : B n ≠ 0 :=
  B.linearIndependent.ne_zero n

/-- The closed linear span of the basis vectors of a `SchauderBasis` is the whole space. -/
theorem topologicalClosure_span_range (B : SchauderBasis 𝕜 X) :
    (Submodule.span 𝕜 (Set.range B)).topologicalClosure = ⊤ := by
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.top_coe]
  exact B.dense_span.closure_eq

/-- In a Banach space, every `SchauderBasis` satisfies Grunblum's uniform partial-sum norm bound
for a strictly positive constant `b`. -/
theorem exists_partialSum_norm_le [CompleteSpace X] (B : SchauderBasis 𝕜 X) :
    ∃ b : ℝ, 0 < b ∧ ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • B k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • B k‖ := by
  refine ⟨(B.nnNormProjBound : ℝ) + 1, by positivity, fun a {n m} hnm ↦ ?_⟩
  let y : X := ∑ j ∈ Finset.range m, a j • B j
  have hproj : B.proj n y = ∑ k ∈ Finset.range n, a k • B k := by
    rw [_root_.SchauderBasis.proj_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ∈ Finset.range m := Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans hnm)
    rw [B.coord_sum a hkm]
  rw [← hproj]
  calc ‖B.proj n y‖
      ≤ ‖B.proj n‖ * ‖y‖ := (B.proj n).le_opNorm y
    _ ≤ (B.nnNormProjBound : ℝ) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (B.norm_proj_le_nnNormProjBound n) (norm_nonneg y)
    _ ≤ ((B.nnNormProjBound : ℝ) + 1) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)

private lemma span_repr_linearCombination_coe {τ : ℕ → X} (hli : LinearIndependent 𝕜 τ)
    (y : Submodule.span 𝕜 (Set.range τ)) :
    Finsupp.linearCombination 𝕜 τ ((Module.Basis.span hli).repr y) = (y : X) := by
  have hy := congrArg Subtype.val ((Module.Basis.span hli).linearCombination_repr y)
  rw [Finsupp.linearCombination_apply] at hy ⊢
  rw [← hy, Finsupp.sum, Finsupp.sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [SetLike.val_smul, Module.Basis.span_apply]

private noncomputable def grunblumSpanCoord {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (k : ℕ) : StrongDual 𝕜 (Submodule.span 𝕜 (Set.range τ)) := by
  let hli := linearIndependent_of_grunblum hnez hbound
  let B₀ := Module.Basis.span hli
  refine (B₀.coord k).mkContinuous (2 * b / ‖τ k‖) fun y ↦ ?_
  have hτk : 0 < ‖τ k‖ := norm_pos_iff.mpr (hnez k)
  rw [Module.Basis.coord_apply, div_mul_eq_mul_div, le_div_iff₀ hτk, ← norm_smul]
  let l : ℕ →₀ 𝕜 := B₀.repr y
  have hl : Finsupp.linearCombination 𝕜 τ l = (y : X) := span_repr_linearCombination_coe hli y
  have hdiff : l k • τ k =
      (∑ j ∈ Finset.range (k + 1), l j • τ j) - ∑ j ∈ Finset.range k, l j • τ j := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  calc ‖l k • τ k‖
      = ‖(∑ j ∈ Finset.range (k + 1), l j • τ j) - ∑ j ∈ Finset.range k, l j • τ j‖ := by
        rw [hdiff]
    _ ≤ ‖∑ j ∈ Finset.range (k + 1), l j • τ j‖ + ‖∑ j ∈ Finset.range k, l j • τ j‖ :=
        norm_sub_le _ _
    _ ≤ b * ‖Finsupp.linearCombination 𝕜 τ l‖ + b * ‖Finsupp.linearCombination 𝕜 τ l‖ :=
        add_le_add (grunblum_finsupp_partialSum_le hbound (k + 1) l)
          (grunblum_finsupp_partialSum_le hbound k l)
    _ = 2 * b * ‖y‖ := by
        rw [hl, Submodule.norm_coe]
        ring

private lemma denseRange_span_subtypeL {τ : ℕ → X}
    (hspan : (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤) :
    DenseRange (Submodule.span 𝕜 (Set.range τ)).subtypeL := by
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype]
  intro x
  have hx : x ∈ (⊤ : Submodule 𝕜 X) := Submodule.mem_top
  rw [← hspan] at hx
  exact hx

end GrunblumForward

section GrunblumConverse

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def grunblumCoord {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (k : ℕ) : StrongDual 𝕜 X :=
  (grunblumSpanCoord hnez hbound k).extend (Submodule.span 𝕜 (Set.range τ)).subtypeL

private lemma grunblumCoord_coe_span {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (hspan : (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤)
    (k : ℕ) (y : Submodule.span 𝕜 (Set.range τ)) :
    grunblumCoord hnez hbound k (y : X) =
      (Module.Basis.span (linearIndependent_of_grunblum hnez hbound)).repr y k := by
  have hext := (grunblumSpanCoord hnez hbound k).extend_eq
    (denseRange_span_subtypeL hspan) isUniformEmbedding_subtypeVal.isUniformInducing y
  simpa [grunblumCoord, grunblumSpanCoord] using hext

private lemma norm_sum_grunblumCoord_le {τ : ℕ → X} {b : ℝ}
    (hnez : ∀ n, τ n ≠ 0)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (hspan : (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤)
    (n : ℕ) (x : X) :
    ‖∑ k ∈ Finset.range n, grunblumCoord hnez hbound k x • τ k‖ ≤ b * ‖x‖ := by
  let Q : X →L[𝕜] X := ∑ k ∈ Finset.range n, (grunblumCoord hnez hbound k).smulRight (τ k)
  have hQ_apply (z : X) : Q z = ∑ k ∈ Finset.range n, grunblumCoord hnez hbound k z • τ k := by
    simp [Q, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [← hQ_apply]
  refine (denseRange_span_subtypeL hspan).induction ?_
    (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro _ ⟨y, rfl⟩
  change ‖Q (y : X)‖ ≤ b * ‖(y : X)‖
  rw [hQ_apply]
  let hli := linearIndependent_of_grunblum hnez hbound
  let l : ℕ →₀ 𝕜 := (Module.Basis.span hli).repr y
  have hsum : (∑ k ∈ Finset.range n, grunblumCoord hnez hbound k (y : X) • τ k) =
      ∑ k ∈ Finset.range n, l k • τ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [grunblumCoord_coe_span hnez hbound hspan k y]
  rw [hsum, ← span_repr_linearCombination_coe hli y]
  exact grunblum_finsupp_partialSum_le hbound n l

/-- **Grunblum's basis construction**: a sequence `τ : ℕ → X` of nonzero vectors with dense linear
span satisfying Grunblum's uniform partial-sum norm estimate over a complete nontrivially normed
field `𝕜` forms a `SchauderBasis 𝕜 X`. -/
noncomputable def ofGrunblum {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0) (hb : 0 < b)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (hspan : (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤) :
    SchauderBasis 𝕜 X where
  basis := τ
  coord := grunblumCoord hnez hbound
  ortho i j := by
    let hli := linearIndependent_of_grunblum hnez hbound
    let y : Submodule.span 𝕜 (Set.range τ) := Module.Basis.span hli j
    have hy : (y : X) = τ j := congrArg Subtype.val (Module.Basis.span_apply hli j)
    rw [← hy, grunblumCoord_coe_span hnez hbound hspan i y]
    simp only [y, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    let Q : ℕ → X →L[𝕜] X := fun n ↦
      ∑ k ∈ Finset.range n, (grunblumCoord hnez hbound k).smulRight (τ k)
    have hQ_apply (n : ℕ) (z : X) :
        Q n z = ∑ k ∈ Finset.range n, grunblumCoord hnez hbound k z • τ k := by
      simp [Q, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hb1 : 0 < b + 1 := by linarith
    obtain ⟨z, ⟨y, rfl⟩, hyl⟩ := Metric.mem_closure_iff.mp
      (denseRange_span_subtypeL hspan x) (ε / (b + 1)) (div_pos hε hb1)
    let hli := linearIndependent_of_grunblum hnez hbound
    let l : ℕ →₀ 𝕜 := (Module.Basis.span hli).repr y
    refine ⟨l.support.sup id + 1, fun n hn ↦ ?_⟩
    change dist (∑ k ∈ Finset.range n, grunblumCoord hnez hbound k x • τ k) x < ε
    rw [← hQ_apply, dist_eq_norm]
    have hQy : Q n (y : X) = (y : X) := by
      rw [hQ_apply]
      have hsum : (∑ k ∈ Finset.range n, grunblumCoord hnez hbound k (y : X) • τ k) =
          ∑ k ∈ Finset.range n, l k • τ k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [grunblumCoord_coe_span hnez hbound hspan k y]
      rw [hsum, finsSum_eq_linearCombination l hn, span_repr_linearCombination_coe hli y]
    have hsplit : Q n x - x = Q n (x - (y : X)) - (x - (y : X)) := by
      rw [map_sub, hQy]
      abel
    rw [hsplit]
    change dist x (y : X) < ε / (b + 1) at hyl
    rw [dist_eq_norm] at hyl
    calc ‖Q n (x - (y : X)) - (x - (y : X))‖
        ≤ ‖Q n (x - (y : X))‖ + ‖x - (y : X)‖ := norm_sub_le _ _
      _ ≤ b * ‖x - (y : X)‖ + ‖x - (y : X)‖ := by
          rw [hQ_apply]
          exact add_le_add (norm_sum_grunblumCoord_le hnez hbound hspan n _) le_rfl
      _ = (b + 1) * ‖x - (y : X)‖ := by ring
      _ < (b + 1) * (ε / (b + 1)) := mul_lt_mul_of_pos_left hyl hb1
      _ = ε := mul_div_cancel₀ ε hb1.ne'

/-- The underlying sequence of `PaperLib.SchauderBasis.ofGrunblum` is `τ`. -/
@[simp, grind =]
theorem coe_ofGrunblum {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0) (hb : 0 < b)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (hspan : (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤) :
    ⇑(ofGrunblum hnez hb hbound hspan) = τ :=
  (rfl)

/-- Each initial projection of `PaperLib.SchauderBasis.ofGrunblum` has operator norm at most
`b`. -/
theorem norm_proj_ofGrunblum_le {τ : ℕ → X} {b : ℝ} (hnez : ∀ n, τ n ≠ 0) (hb : 0 < b)
    (hbound : ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖)
    (hspan : (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤) (n : ℕ) :
    ‖(ofGrunblum hnez hb hbound hspan).proj n‖ ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ hb.le fun x ↦ by
    rw [_root_.SchauderBasis.proj_apply]
    exact norm_sum_grunblumCoord_le hnez hbound hspan n x

/-- **Grunblum's characterization of Schauder bases**: in a Banach space `X` over a complete
nontrivially normed field `𝕜`, a sequence `τ : ℕ → X` is the underlying vector sequence of a
`SchauderBasis 𝕜 X` if and only if every `τ n` is nonzero, the partial sums satisfy Grunblum's
uniform norm inequality for some `b > 0`, and the linear span of `τ` is dense in `X`. -/
theorem exists_eq_iff_grunblum [CompleteSpace X] {τ : ℕ → X} :
    (∃ B : SchauderBasis 𝕜 X, ⇑B = τ) ↔
      (∀ n, τ n ≠ 0) ∧
        (∃ b : ℝ, 0 < b ∧
          ∀ (a : ℕ → 𝕜) {n m : ℕ}, n < m →
            ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ b * ‖∑ k ∈ Finset.range m, a k • τ k‖) ∧
        (Submodule.span 𝕜 (Set.range τ)).topologicalClosure = ⊤ := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨ne_zero B, exists_partialSum_norm_le B, topologicalClosure_span_range B⟩
  · rintro ⟨hnez, ⟨b, hb, hbound⟩, hspan⟩
    exact ⟨ofGrunblum hnez hb hbound hspan, rfl⟩

end GrunblumConverse

/-! ### Section 2: Canonical coordinate BK- and AK-spaces of a Schauder basis -/

section CoordBKSpace

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The linear coordinate map `x ↦ (B.coord n x)_{n ∈ ℕ}` associated with a `SchauderBasis`. -/
def coordToSeqLM (B : SchauderBasis 𝕜 X) : X →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x n := B.coord n x
  map_add' x y := by ext n; exact (B.coord n).map_add x y
  map_smul' c x := by ext n; exact (B.coord n).map_smul c x

lemma coordToSeqLM_def (B : SchauderBasis 𝕜 X) :
    coordToSeqLM B =
      { toFun := fun x n ↦ B.coord n x
        map_add' := fun x y ↦ funext fun n ↦ (B.coord n).map_add x y
        map_smul' := fun c x ↦ funext fun n ↦ (B.coord n).map_smul c x } :=
  (rfl)

@[simp, grind =]
lemma coordToSeqLM_apply (B : SchauderBasis 𝕜 X) (x : X) (n : ℕ) :
    coordToSeqLM B x n = B.coord n x :=
  (rfl)

/-- `coordToSeqLM` maps the `k`-th basis vector `B k` to the `k`-th standard unit sequence. -/
@[simp, grind =]
theorem coordToSeqLM_basis (B : SchauderBasis 𝕜 X) (k : ℕ) :
    coordToSeqLM B (B k) = SequenceSpace.unitSeq k := by
  ext n
  simp [coordToSeqLM_apply, B.ortho, SequenceSpace.unitSeq_apply, Pi.single_apply]

/-- The coordinate map `coordToSeqLM B` of any `SchauderBasis` is injective. -/
theorem coordToSeqLM_injective (B : SchauderBasis 𝕜 X) :
    Function.Injective (coordToSeqLM B) := by
  intro x y hxy
  have hproj : ∀ n, B.proj n x = B.proj n y := fun n ↦ by
    simp only [_root_.SchauderBasis.proj_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hk := congrFun hxy k
      simp only [coordToSeqLM_apply] at hk
      rw [hk]
  exact tendsto_nhds_unique (B.tendsto_proj x) ((B.tendsto_proj y).congr fun n ↦ (hproj n).symm)

/-- `(X, coordToSeqLM B)` is a BK-space for any `SchauderBasis 𝕜 X`. -/
theorem isBKSpace_coordToSeqLM (B : SchauderBasis 𝕜 X) :
    SequenceSpace.IsBKSpace (coordToSeqLM B) where
  injective := coordToSeqLM_injective B
  continuous_coord k := (B.coord k).continuous

/-- `(X, coordToSeqLM B)` has the AK-property for any `SchauderBasis 𝕜 X`. -/
theorem isAKSpace_coordToSeqLM (B : SchauderBasis 𝕜 X) :
    SequenceSpace.IsAKSpace (coordToSeqLM B) :=
  SequenceSpace.isAKSpace_of_schauderBasis (isBKSpace_coordToSeqLM B) B (coordToSeqLM_basis B)

/-- The genuine coordinate sequence space `M_B = range (coordToSeqLM B) ⊆ (ℕ → 𝕜)` associated
with a `SchauderBasis 𝕜 X`, carrying the norm transported along `coordToSeqLM B : X ≃ M_B`. -/
@[ext]
structure CoordSeqSpace (B : SchauderBasis 𝕜 X) where
  /-- The underlying scalar sequence in `ℕ → 𝕜`. -/
  toSeq : ℕ → 𝕜
  /-- Witness that `toSeq` is the coordinate sequence of some vector in `X`. -/
  mem_range : toSeq ∈ Set.range (coordToSeqLM B)

/-- Coercion from `CoordSeqSpace B` to the underlying scalar sequence `ℕ → 𝕜`. -/
instance (B : SchauderBasis 𝕜 X) : CoeFun (CoordSeqSpace B) (fun _ ↦ ℕ → 𝕜) where
  coe c := c.toSeq

attribute [coe] CoordSeqSpace.toSeq

namespace CoordSeqSpace

variable {B : SchauderBasis 𝕜 X}

/-- The unique vector in `X` whose coordinate sequence is `c`. -/
noncomputable def toVec (c : CoordSeqSpace B) : X :=
  c.mem_range.choose

@[simp]
lemma coordToSeqLM_toVec (c : CoordSeqSpace B) :
    coordToSeqLM B c.toVec = c.toSeq :=
  c.mem_range.choose_spec

@[simp]
lemma coord_toVec (c : CoordSeqSpace B) (n : ℕ) :
    B.coord n c.toVec = c n :=
  congrFun c.coordToSeqLM_toVec n

lemma toVec_injective : Function.Injective (toVec (B := B)) := by
  intro c d hcd
  exact CoordSeqSpace.ext <| by rw [← c.coordToSeqLM_toVec, ← d.coordToSeqLM_toVec, hcd]

@[simp]
lemma toVec_mk (x : X) (hx : coordToSeqLM B x ∈ Set.range (coordToSeqLM B)) :
    (⟨coordToSeqLM B x, hx⟩ : CoordSeqSpace B).toVec = x :=
  coordToSeqLM_injective B (coordToSeqLM_toVec _)

/-- Zero sequence in `CoordSeqSpace B`. -/
instance : Zero (CoordSeqSpace B) := ⟨⟨0, ⟨0, (coordToSeqLM B).map_zero⟩⟩⟩

/-- Pointwise addition on `CoordSeqSpace B`. -/
instance : Add (CoordSeqSpace B) :=
  ⟨fun c d ↦ ⟨c.toSeq + d.toSeq, ⟨c.toVec + d.toVec, by simp [map_add]⟩⟩⟩

/-- Pointwise negation on `CoordSeqSpace B`. -/
instance : Neg (CoordSeqSpace B) :=
  ⟨fun c ↦ ⟨-c.toSeq, ⟨-c.toVec, by simp [map_neg]⟩⟩⟩

/-- Pointwise subtraction on `CoordSeqSpace B`. -/
instance : Sub (CoordSeqSpace B) :=
  ⟨fun c d ↦ ⟨c.toSeq - d.toSeq, ⟨c.toVec - d.toVec, by simp [map_sub]⟩⟩⟩

/-- Natural-number scalar multiplication on `CoordSeqSpace B`. -/
instance : SMul ℕ (CoordSeqSpace B) :=
  ⟨fun n c ↦ ⟨n • c.toSeq, ⟨n • c.toVec, by simp [map_nsmul]⟩⟩⟩

/-- Integer scalar multiplication on `CoordSeqSpace B`. -/
instance : SMul ℤ (CoordSeqSpace B) :=
  ⟨fun n c ↦ ⟨n • c.toSeq, ⟨n • c.toVec, by simp [map_zsmul]⟩⟩⟩

/-- Scalar multiplication by `𝕜` on `CoordSeqSpace B`. -/
instance : SMul 𝕜 (CoordSeqSpace B) :=
  ⟨fun r c ↦ ⟨r • c.toSeq, ⟨r • c.toVec, by simp [map_smul]⟩⟩⟩

@[simp] theorem coe_zero : ((0 : CoordSeqSpace B) : ℕ → 𝕜) = 0 := (rfl)

@[simp] theorem coe_add (c d : CoordSeqSpace B) :
    ((c + d : CoordSeqSpace B) : ℕ → 𝕜) = (c : ℕ → 𝕜) + (d : ℕ → 𝕜) := (rfl)

@[simp] theorem coe_neg (c : CoordSeqSpace B) :
    ((-c : CoordSeqSpace B) : ℕ → 𝕜) = -(c : ℕ → 𝕜) := (rfl)

@[simp] theorem coe_sub (c d : CoordSeqSpace B) :
    ((c - d : CoordSeqSpace B) : ℕ → 𝕜) = (c : ℕ → 𝕜) - (d : ℕ → 𝕜) := (rfl)

@[simp] theorem coe_nsmul (n : ℕ) (c : CoordSeqSpace B) :
    ((n • c : CoordSeqSpace B) : ℕ → 𝕜) = n • (c : ℕ → 𝕜) := (rfl)

@[simp] theorem coe_zsmul (n : ℤ) (c : CoordSeqSpace B) :
    ((n • c : CoordSeqSpace B) : ℕ → 𝕜) = n • (c : ℕ → 𝕜) := (rfl)

@[simp] theorem coe_smul (r : 𝕜) (c : CoordSeqSpace B) :
    ((r • c : CoordSeqSpace B) : ℕ → 𝕜) = r • (c : ℕ → 𝕜) := (rfl)

/-- `AddCommGroup` structure on `CoordSeqSpace B` induced by its sequence inclusion. -/
instance instAddCommGroup : AddCommGroup (CoordSeqSpace B) :=
  Function.Injective.addCommGroup CoordSeqSpace.toSeq (fun _ _ h ↦ CoordSeqSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module 𝕜` structure on `CoordSeqSpace B` induced by its sequence inclusion. -/
instance instModule : Module 𝕜 (CoordSeqSpace B) :=
  Function.Injective.module 𝕜
    { toFun := CoordSeqSpace.toSeq, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CoordSeqSpace.ext h) (fun _ _ ↦ rfl)

@[simp]
lemma toVec_zero : (0 : CoordSeqSpace B).toVec = 0 :=
  coordToSeqLM_injective B (by simp)

@[simp]
lemma toVec_add (c d : CoordSeqSpace B) : (c + d).toVec = c.toVec + d.toVec :=
  coordToSeqLM_injective B (by simp [map_add])

@[simp]
lemma toVec_neg (c : CoordSeqSpace B) : (-c).toVec = -c.toVec :=
  coordToSeqLM_injective B (by simp [map_neg])

@[simp]
lemma toVec_sub (c d : CoordSeqSpace B) : (c - d).toVec = c.toVec - d.toVec :=
  coordToSeqLM_injective B (by simp [map_sub])

@[simp]
lemma toVec_smul (r : 𝕜) (c : CoordSeqSpace B) : (r • c).toVec = r • c.toVec :=
  coordToSeqLM_injective B (by simp [map_smul])

/-- `MetricSpace` structure on `CoordSeqSpace B` transported from `X` along `toVec`. -/
noncomputable instance instMetricSpace : MetricSpace (CoordSeqSpace B) :=
  MetricSpace.induced CoordSeqSpace.toVec toVec_injective inferInstance

/-- `toVec : CoordSeqSpace B → X` is an isometry. -/
theorem isometry_toVec : Isometry (CoordSeqSpace.toVec : CoordSeqSpace B → X) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `Norm` on `CoordSeqSpace B` transported from `X`: `‖c‖ = ‖c.toVec‖`. -/
noncomputable instance instNorm : Norm (CoordSeqSpace B) :=
  ⟨fun c ↦ ‖c.toVec‖⟩

theorem norm_def (c : CoordSeqSpace B) : ‖c‖ = ‖c.toVec‖ :=
  (rfl)

/-- `NormedAddCommGroup` on `CoordSeqSpace B` extending `instMetricSpace` with zero diamond. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CoordSeqSpace B) where
  dist_eq c d := by
    rw [norm_def, toVec_add, toVec_neg]
    exact dist_eq_norm_neg_add c.toVec d.toVec

/-- `NormedSpace 𝕜` on `CoordSeqSpace B` transported from `X`. -/
instance instNormedSpace : NormedSpace 𝕜 (CoordSeqSpace B) where
  norm_smul_le r c := by
    rw [norm_def, norm_def, toVec_smul]
    exact norm_smul_le r c.toVec

/-- `CoordSeqSpace B` is a Banach space whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (CoordSeqSpace B) := by
  let e : CoordSeqSpace B ≃ᵢ X :=
    { toFun := CoordSeqSpace.toVec
      invFun := fun x ↦ ⟨coordToSeqLM B x, Set.mem_range_self x⟩
      left_inv := fun c ↦ toVec_injective (by simp)
      right_inv := fun x ↦ toVec_mk x (Set.mem_range_self x)
      isometry_toFun := isometry_toVec }
  exact e.completeSpace_iff.2 inferInstance

end CoordSeqSpace

/-- Canonical surjective linear isometry `X ≃ₗᵢ[𝕜] CoordSeqSpace B` sending `x` to its coordinate
sequence `(B.coord n x)_n`. -/
noncomputable def coordSeqLinearIsometryEquiv (B : SchauderBasis 𝕜 X) :
    X ≃ₗᵢ[𝕜] CoordSeqSpace B where
  toFun x := ⟨coordToSeqLM B x, Set.mem_range_self x⟩
  invFun := CoordSeqSpace.toVec
  left_inv x := CoordSeqSpace.toVec_mk x (Set.mem_range_self x)
  right_inv c := CoordSeqSpace.ext c.coordToSeqLM_toVec
  map_add' x y := CoordSeqSpace.ext ((coordToSeqLM B).map_add x y)
  map_smul' r x := CoordSeqSpace.ext ((coordToSeqLM B).map_smul r x)
  norm_map' x := by
    rw [CoordSeqSpace.norm_def]
    dsimp
    rw [CoordSeqSpace.toVec_mk]

@[simp, grind =]
theorem coe_coordSeqLinearIsometryEquiv_apply (B : SchauderBasis 𝕜 X) (x : X) :
    ((coordSeqLinearIsometryEquiv B x : CoordSeqSpace B) : ℕ → 𝕜) = coordToSeqLM B x :=
  (rfl)

@[simp, grind =]
theorem coordSeqLinearIsometryEquiv_symm_apply (B : SchauderBasis 𝕜 X) (c : CoordSeqSpace B) :
    (coordSeqLinearIsometryEquiv B).symm c = c.toVec :=
  (rfl)

/-- The forgetful linear sequence inclusion `CoordSeqSpace B →ₗ[𝕜] (ℕ → 𝕜)`. -/
def coordSeqToSeqLM (B : SchauderBasis 𝕜 X) : CoordSeqSpace B →ₗ[𝕜] (ℕ → 𝕜) where
  toFun c := c.toSeq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coordSeqToSeqLM_def (B : SchauderBasis 𝕜 X) :
    coordSeqToSeqLM B =
      { toFun := CoordSeqSpace.toSeq, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :=
  (rfl)

@[simp, grind =]
lemma coordSeqToSeqLM_apply (B : SchauderBasis 𝕜 X) (c : CoordSeqSpace B) :
    coordSeqToSeqLM B c = (c : ℕ → 𝕜) :=
  (rfl)

/-- Applying `coordSeqToSeqLM B` after `coordSeqLinearIsometryEquiv B` recovers
`coordToSeqLM B`. -/
@[grind =]
theorem coordSeqToSeqLM_coordSeqLinearIsometryEquiv (B : SchauderBasis 𝕜 X) (x : X) :
    coordSeqToSeqLM B (coordSeqLinearIsometryEquiv B x) = coordToSeqLM B x :=
  (rfl)

/-- `coordSeqToSeqLM B` is injective. -/
theorem coordSeqToSeqLM_injective (B : SchauderBasis 𝕜 X) :
    Function.Injective (coordSeqToSeqLM B) :=
  fun _ _ h ↦ CoordSeqSpace.ext h

/-- The sequence range of `CoordSeqSpace B` coincides with `Set.range (coordToSeqLM B)`. -/
@[simp]
theorem range_coordSeqToSeqLM (B : SchauderBasis 𝕜 X) :
    Set.range (coordSeqToSeqLM B) = Set.range (coordToSeqLM B) := by
  ext s
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.mem_range, fun hs ↦ ⟨⟨s, hs⟩, rfl⟩⟩

/-- The norm of `c : CoordSeqSpace B` equals `lim_{n → ∞} ‖∑ k ∈ Finset.range n, c k • B k‖`. -/
theorem tendsto_norm_sum_coordSeqSpace (B : SchauderBasis 𝕜 X) (c : CoordSeqSpace B) :
    Tendsto (fun n ↦ ‖∑ k ∈ Finset.range n, c k • B k‖) atTop (𝓝 ‖c‖) := by
  rw [CoordSeqSpace.norm_def]
  have hproj : (fun n ↦ ‖∑ k ∈ Finset.range n, c k • B k‖) =
      fun n ↦ ‖B.proj n c.toVec‖ := by
    ext n
    refine congrArg norm ?_
    rw [_root_.SchauderBasis.proj_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [CoordSeqSpace.coord_toVec]
  rw [hproj]
  exact (B.tendsto_proj c.toVec).norm

/-- The canonical `SchauderBasis` of `CoordSeqSpace B` consisting of the unit coordinate
vectors. -/
noncomputable def coordSeqSchauderBasis (B : SchauderBasis 𝕜 X) :
    SchauderBasis 𝕜 (CoordSeqSpace B) :=
  B.map (coordSeqLinearIsometryEquiv B).toContinuousLinearEquiv

@[simp, grind =]
theorem coordSeqSchauderBasis_apply (B : SchauderBasis 𝕜 X) (k : ℕ) :
    coordSeqSchauderBasis B k = coordSeqLinearIsometryEquiv B (B k) :=
  B.map_apply (coordSeqLinearIsometryEquiv B).toContinuousLinearEquiv k

/-- The `k`-th basis vector of `coordSeqSchauderBasis B` maps to `SequenceSpace.unitSeq k`. -/
@[grind =]
theorem coordSeqToSeqLM_coordSeqSchauderBasis (B : SchauderBasis 𝕜 X) (k : ℕ) :
    coordSeqToSeqLM B (coordSeqSchauderBasis B k) = SequenceSpace.unitSeq k := by
  rw [coordSeqSchauderBasis_apply, coordSeqToSeqLM_coordSeqLinearIsometryEquiv,
    coordToSeqLM_basis]

@[simp, grind =]
theorem coordSeqSchauderBasis_coord_apply (B : SchauderBasis 𝕜 X) (k : ℕ) (c : CoordSeqSpace B) :
    (coordSeqSchauderBasis B).coord k c = c k := by
  rw [coordSeqSchauderBasis, B.map_coord_apply]
  change B.coord k ((coordSeqLinearIsometryEquiv B).symm c) = c k
  rw [coordSeqLinearIsometryEquiv_symm_apply, CoordSeqSpace.coord_toVec]

/-- `(CoordSeqSpace B, coordSeqToSeqLM B)` is a BK-space. -/
theorem isBKSpace_coordSeqToSeqLM (B : SchauderBasis 𝕜 X) :
    SequenceSpace.IsBKSpace (coordSeqToSeqLM B) where
  injective := coordSeqToSeqLM_injective B
  continuous_coord k := by
    have hfn : (fun c : CoordSeqSpace B ↦ coordSeqToSeqLM B c k) =
        fun c ↦ B.coord k c.toVec :=
      funext fun c ↦ (CoordSeqSpace.coord_toVec c k).symm
    rw [hfn]
    exact (B.coord k).continuous.comp CoordSeqSpace.isometry_toVec.continuous

/-- `(CoordSeqSpace B, coordSeqToSeqLM B)` has the AK-property. -/
theorem isAKSpace_coordSeqToSeqLM (B : SchauderBasis 𝕜 X) :
    SequenceSpace.IsAKSpace (coordSeqToSeqLM B) :=
  SequenceSpace.isAKSpace_of_schauderBasis (isBKSpace_coordSeqToSeqLM B)
    (coordSeqSchauderBasis B) (coordSeqToSeqLM_coordSeqSchauderBasis B)

end CoordBKSpace

/-! ### Section 3: Hypothesis-sharpness witnesses on `C₀(ℕ, ℝ)` -/

section SharpnessWitnesses

/-- Sharpness of `τ n ≠ 0` in Grunblum's theorem: prepending `0` to the canonical unit basis of
`C₀(ℕ, ℝ)` satisfies Grunblum's partial-sum bound with `b = 1` and has dense span, yet admits no
`SchauderBasis` with that sequence. -/
theorem not_exists_schauderBasis_c0_insert_zero :
    let τ : ℕ → C₀(ℕ, ℝ) := fun n ↦ Nat.casesOn n 0 (SequenceSpace.c0SchauderBasis ℝ)
    (∀ (a : ℕ → ℝ) {n m : ℕ}, n < m →
      ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ 1 * ‖∑ k ∈ Finset.range m, a k • τ k‖) ∧
      (Submodule.span ℝ (Set.range τ)).topologicalClosure = ⊤ ∧
      ¬ ∃ B : SchauderBasis ℝ C₀(ℕ, ℝ), ⇑B = τ := by
  intro τ
  refine ⟨fun a {n m} hnm ↦ ?_, ?_, ?_⟩
  · rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun j ↦ ?_
    have heval (r : ℕ) : (∑ k ∈ Finset.range r, a k • τ k) j =
        if j + 1 < r then a (j + 1) else 0 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, _root_.add_apply, ih]
        cases r with
        | zero => simp [τ]
        | succ r =>
          simp only [τ, SequenceSpace.c0SchauderBasis_apply, _root_.smul_apply,
            ZeroAtInftyContinuousMap.single_apply, smul_eq_mul]
          by_cases hj : j = r
          · subst hj; simp
          · have hlt : (j + 1 < r + 1 + 1) ↔ (j + 1 < r + 1) := by omega
            simp [hj, hlt]
    rw [heval n]
    split_ifs with h1
    · have h2 : j + 1 < m := h1.trans hnm
      have hnorm := ZeroAtInftyContinuousMap.norm_coe_le_norm (∑ k ∈ Finset.range m, a k • τ k) j
      rwa [heval m, ite_eq_left h2] at hnorm
    · simp
  · have hrange : Set.range (SequenceSpace.c0SchauderBasis ℝ) ⊆ Set.range τ := by
      rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, rfl⟩
    exact top_unique <|
      topologicalClosure_span_range (SequenceSpace.c0SchauderBasis ℝ) ▸
        Submodule.topologicalClosure_mono (Submodule.span_mono hrange)
  · rintro ⟨B, hB⟩
    exact ne_zero B 0 (by simpa [τ] using congrFun hB 0)

/-- Sharpness of dense linear span in Grunblum's theorem: shifting the canonical unit basis of
`C₀(ℕ, ℝ)` by `1` keeps all vectors nonzero and satisfies Grunblum's partial-sum bound with
`b = 1`, yet admits no `SchauderBasis` of `C₀(ℕ, ℝ)` because the `0`-th coordinate vanishes on its
closed span. -/
theorem not_exists_schauderBasis_c0_shift :
    let τ : ℕ → C₀(ℕ, ℝ) := fun n ↦ SequenceSpace.c0SchauderBasis ℝ (n + 1)
    (∀ n, τ n ≠ 0) ∧
      (∀ (a : ℕ → ℝ) {n m : ℕ}, n < m →
        ‖∑ k ∈ Finset.range n, a k • τ k‖ ≤ 1 * ‖∑ k ∈ Finset.range m, a k • τ k‖) ∧
      ¬ ∃ B : SchauderBasis ℝ C₀(ℕ, ℝ), ⇑B = τ := by
  intro τ
  refine ⟨fun n ↦ ne_zero (SequenceSpace.c0SchauderBasis ℝ) (n + 1), fun a {n m} hnm ↦ ?_, ?_⟩
  · rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun j ↦ ?_
    have heval (r : ℕ) : (∑ k ∈ Finset.range r, a k • τ k) j =
        if 1 ≤ j ∧ j - 1 < r then a (j - 1) else 0 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, _root_.add_apply, ih]
        simp only [τ, SequenceSpace.c0SchauderBasis_apply, _root_.smul_apply,
          ZeroAtInftyContinuousMap.single_apply, smul_eq_mul]
        by_cases hj : j = r + 1
        · subst hj; simp
        · have h1 : ¬ (1 ≤ j ∧ j - 1 < r) → ¬ (1 ≤ j ∧ j - 1 < r + 1) := by omega
          by_cases hc : 1 ≤ j ∧ j - 1 < r
          · have hc' : 1 ≤ j ∧ j - 1 < r + 1 := ⟨hc.1, Nat.lt_succ_of_lt hc.2⟩
            rw [ite_eq_left hc, ite_eq_left hc', ite_eq_right hj, mul_zero, add_zero]
          · rw [ite_eq_right hc, ite_eq_right (h1 hc), ite_eq_right hj, mul_zero, add_zero]
    rw [heval n]
    split_ifs with h1
    · have h2 : 1 ≤ j ∧ j - 1 < m := ⟨h1.1, h1.2.trans hnm⟩
      have hnorm := ZeroAtInftyContinuousMap.norm_coe_le_norm (∑ k ∈ Finset.range m, a k • τ k) j
      rwa [heval m, ite_eq_left h2] at hnorm
    · simp
  · rintro ⟨B, hB⟩
    have htop := topologicalClosure_span_range B
    rw [hB] at htop
    let ev0 : StrongDual ℝ C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.evalCLM ℝ 0
    have hker :
        (Submodule.span ℝ (Set.range τ)).topologicalClosure ≤ LinearMap.ker ev0.toLinearMap :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun n ↦ by
          change ZeroAtInftyContinuousMap.evalCLM ℝ 0 (SequenceSpace.c0SchauderBasis ℝ (n + 1)) = 0
          simp [SequenceSpace.c0SchauderBasis_apply])
        ev0.isClosed_ker
    rw [htop] at hker
    have h1 : ev0 (SequenceSpace.c0SchauderBasis ℝ 0) = 0 := hker Submodule.mem_top
    simp [ev0, SequenceSpace.c0SchauderBasis_apply] at h1

end SharpnessWitnesses

end PaperLib.SchauderBasis
