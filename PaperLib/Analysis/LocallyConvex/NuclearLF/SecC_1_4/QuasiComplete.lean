/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.BoundedPrecompact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Quasi-Completeness, Sequential Completeness, and Weak-Topology Examples

This module develops the intrinsic completion characterization of pre-compact sets, introduces
sequential completeness (`SeqCompleteSpace`) and its hierarchy with completeness,
quasi-completeness (`QuasiCompleteSpace`), and convenient spaces (`ConvenientSpace`), proves the
compactness of closed absolutely convex hulls of pre-compact sets over $\mathbb{R}$ or $\mathbb{C}$
together with permanence properties of quasi-completeness, and establishes the canonical weak and
weak-$*$ completeness and incompleteness examples on Hilbert spaces, Banach duals, and dense proper
subspaces.

## Main declarations

- `isPrecompact_iff_compactSpace_completion`, `isPrecompact_tfae`: intrinsic completion
  compactness characterization of pre-compactness and four-way equivalence with relative compactness
  in the completion and total boundedness.
- `SeqCompleteSpace`, `seqCompleteSpace_iff`, `CompleteSpace.toSeqCompleteSpace`,
  `QuasiCompleteSpace.toSeqCompleteSpace`, `SeqCompleteSpace.toConvenientSpace`,
  `QuasiCompleteSpace.convenientSpace`, `SeqCompleteSpace.completeSpace_of_firstCountable`:
  sequential completeness and the completeness hierarchy.
- `quasiCompleteSpace_iff`, `quasiCompleteSpace_iff_forall_cauchy_bounded`,
  `completeSpace_tfae_of_firstCountable`, `completeSpace_tfae_of_normedSpace`,
  `quasiCompleteSpace_rclike_iff`: Cauchy-filter and scalar-field characterizations of
  quasi-completeness, and collapse of the completeness hierarchy on first-countable and normed
  spaces.
- `TotallyBounded.balancedHull`, `QuasiCompleteSpace.isCompact_closedAbsConvexHull_of_isPrecompact`:
  total boundedness of balanced hulls over proper nontrivially normed fields and compactness of
  closed absolutely convex hulls of pre-compact sets in quasi-complete locally convex spaces.
- `QuasiCompleteSpace.of_montelSpace`,
  `QuasiCompleteSpace.of_isUniformEmbedding_of_isClosed_range`,
  `QuasiCompleteSpace.of_isClosed_submodule`, `QuasiCompleteSpace.of_continuousLinearEquiv`,
  `QuasiCompleteSpace.pi_of_continuousConstSMul`,
  `QuasiCompleteSpace.prod_of_continuousConstSMul`: permanence properties of quasi-completeness.
- `WeakBilin.isUniformEmbedding_coeFn`: canonical right uniformity of `WeakBilin B` induced from the
  product uniformity of pointwise evaluation.
- `WeakSpace.hasBasis_nhds_zero_inner`, `WeakSpace.homeomorphWeakDual`,
  `WeakSpace.montelSpace_hilbert`, `WeakSpace.quasiCompleteSpace_hilbert`,
  `WeakSpace.seqCompleteSpace_hilbert`,
  `WeakSpace.not_completeSpace_of_not_finiteDimensional_hilbert`,
  `weakSpace_lp_two_quasiComplete_not_complete`: weak topology $\sigma(H, H')$ on Hilbert spaces
  and unconditional $\ell^2$ witness that quasi-complete spaces need not be complete.
- `WeakDual.montelSpace_of_completeSpace`, `WeakDual.quasiCompleteSpace_of_completeSpace`,
  `WeakDual.seqCompleteSpace_of_completeSpace`,
  `WeakDual.not_completeSpace_of_not_finiteDimensional`,
  `weakDual_lp_two_quasiComplete_not_complete`, `exists_dense_not_quasiComplete_submodule`,
  `not_quasiCompleteSpace_finiteSupportL2`: weak-$*$ duals of Banach spaces and dense incomplete
  subspaces failing quasi-completeness.

## Source correspondence

- Classical topological vector space theory (Schaefer, *Topological Vector Spaces*, Ch. I, §5 &
  Ch. IV; Bourbaki, *Topological Vector Spaces*, Ch. I & III; Trèves, *Topological Vector Spaces,
  Distributions and Kernels*, Ch. 6 & Ch. 34):
  - Intrinsic completion compactness characterization of pre-compact subsets:
    `isPrecompact_iff_compactSpace_completion`, `isPrecompact_tfae`.
  - Sequential completeness, quasi-completeness, bounded Cauchy-filter criterion, collapse for
    first-countable and normed spaces, compactness of closed absolutely convex hulls of pre-compact
    sets, and permanence under closed subspaces, products, and uniform embeddings:
    `SeqCompleteSpace`, `seqCompleteSpace_iff`, `CompleteSpace.toSeqCompleteSpace`,
    `QuasiCompleteSpace.toSeqCompleteSpace`, `SeqCompleteSpace.toConvenientSpace`,
    `QuasiCompleteSpace.convenientSpace`, `SeqCompleteSpace.completeSpace_of_firstCountable`,
    `quasiCompleteSpace_iff`, `quasiCompleteSpace_iff_forall_cauchy_bounded`,
    `completeSpace_tfae_of_firstCountable`, `completeSpace_tfae_of_normedSpace`,
    `quasiCompleteSpace_rclike_iff`, `TotallyBounded.balancedHull`,
    `QuasiCompleteSpace.isCompact_closedAbsConvexHull_of_isPrecompact`,
    `QuasiCompleteSpace.of_montelSpace`,
    `QuasiCompleteSpace.of_isUniformEmbedding_of_isClosed_range`,
    `QuasiCompleteSpace.of_isClosed_submodule`, `QuasiCompleteSpace.of_continuousLinearEquiv`,
    `QuasiCompleteSpace.pi_of_continuousConstSMul`,
    `QuasiCompleteSpace.prod_of_continuousConstSMul`.
  - Weak topology on Hilbert spaces, weak-$*$ duals of Banach spaces, and dense incomplete
    subspaces as canonical quasi-complete vs complete and non-quasi-complete examples:
    `WeakBilin.isUniformEmbedding_coeFn`, `WeakSpace.hasBasis_nhds_zero_inner`,
    `WeakSpace.homeomorphWeakDual`, `WeakSpace.montelSpace_hilbert`,
    `WeakSpace.quasiCompleteSpace_hilbert`, `WeakSpace.seqCompleteSpace_hilbert`,
    `WeakSpace.not_completeSpace_of_not_finiteDimensional_hilbert`,
    `weakSpace_lp_two_quasiComplete_not_complete`, `WeakDual.montelSpace_of_completeSpace`,
    `WeakDual.quasiCompleteSpace_of_completeSpace`, `WeakDual.seqCompleteSpace_of_completeSpace`,
    `WeakDual.not_completeSpace_of_not_finiteDimensional`,
    `weakDual_lp_two_quasiComplete_not_complete`, `exists_dense_not_quasiComplete_submodule`,
    `not_quasiCompleteSpace_finiteSupportL2`.
-/

@[expose] public section

open Bornology Filter Set Topology UniformSpace
open scoped ComplexOrder Pointwise Uniformity

/-! ### 1. Intrinsic completion characterization of pre-compact sets -/

section PrecompactCompletion

/-- A subset $s$ of a uniform space $X$ is pre-compact if and only if the uniform completion of the
subtype $s$ (with the induced uniformity) is compact. -/
theorem isPrecompact_iff_compactSpace_completion {X : Type*} [UniformSpace X] {s : Set X} :
    IsPrecompact s ↔ CompactSpace (UniformSpace.Completion s) := by
  rw [isPrecompact_iff_totallyBounded, ← isCompact_univ_iff,
    isCompact_iff_totallyBounded_isComplete, and_iff_left isComplete_univ,
    ← UniformSpace.Completion.denseRange_coe.closure_eq]
  have hcl :
      TotallyBounded (closure (range ((↑) : s → UniformSpace.Completion s))) ↔
        TotallyBounded (range ((↑) : s → UniformSpace.Completion s)) :=
    ⟨fun h ↦ h.subset subset_closure, TotallyBounded.closure⟩
  rw [hcl, ← image_univ,
    totallyBounded_image_iff (UniformSpace.Completion.isUniformInducing_coe s),
    ← totallyBounded_image_iff
      (isUniformEmbedding_subtypeVal (p := (· ∈ s))).isUniformInducing,
    image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- Equivalent characterizations of pre-compactness for a subset $s$ of a uniform space $X$:
1. $s$ is pre-compact;
2. the canonical image of $s$ in `UniformSpace.Completion X` is relatively compact;
3. $s$ is totally bounded;
4. the uniform completion `UniformSpace.Completion s` of the subtype $s$ is compact. -/
theorem isPrecompact_tfae {X : Type*} [UniformSpace X] (s : Set X) :
    List.TFAE
      [ IsPrecompact s,
        IsRelativelyCompact (((↑) : X → UniformSpace.Completion X) '' s),
        TotallyBounded s,
        CompactSpace (UniformSpace.Completion s) ] := by
  tfae_have 1 ↔ 2 := isPrecompact_iff_isRelativelyCompact_image
  tfae_have 1 ↔ 3 := isPrecompact_iff_totallyBounded
  tfae_have 1 ↔ 4 := isPrecompact_iff_compactSpace_completion
  tfae_finish

end PrecompactCompletion

/-! ### 2. Sequential completeness and quasi-completeness -/

section SeqComplete

/-- A uniform space $X$ is **sequentially complete** (`SeqCompleteSpace X`) if every Cauchy
sequence in $X$ converges to a limit in $X$. -/
class SeqCompleteSpace (X : Type*) [UniformSpace X] : Prop where
  /-- Every Cauchy sequence in $X$ converges in $X$. -/
  cauchySeq_tendsto : ∀ u : ℕ → X, CauchySeq u → ∃ x : X, Tendsto u atTop (𝓝 x)

/-- Characterization of `SeqCompleteSpace X` in terms of convergence of Cauchy sequences. -/
theorem seqCompleteSpace_iff {X : Type*} [UniformSpace X] :
    SeqCompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x : X, Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.cauchySeq_tendsto, fun h ↦ ⟨h⟩⟩

/-- Every complete uniform space is sequentially complete. -/
instance (priority := 100) CompleteSpace.toSeqCompleteSpace {X : Type*} [UniformSpace X]
    [CompleteSpace X] : SeqCompleteSpace X where
  cauchySeq_tendsto _ hu := cauchySeq_tendsto_of_complete hu

/-- Every quasi-complete uniform topological vector space over a normed field $\mathbb{K}$ is
sequentially complete. -/
theorem QuasiCompleteSpace.toSeqCompleteSpace {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [QuasiCompleteSpace 𝕜 E] : SeqCompleteSpace E where
  cauchySeq_tendsto u hu := by
    have hcomp : IsComplete (closure (range u)) :=
      QuasiCompleteSpace.quasiComplete (hu.totallyBounded_range.closure.isVonNBounded 𝕜)
        isClosed_closure
    have hle : map u atTop ≤ 𝓟 (closure (range u)) :=
      le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦
        subset_closure (mem_range_self n)))
    obtain ⟨x, -, hx⟩ := hcomp (map u atTop) hu hle
    exact ⟨x, hx⟩

/-- Every sequentially complete real uniform topological vector space is a convenient space. -/
theorem SeqCompleteSpace.toConvenientSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [SeqCompleteSpace E] :
    ConvenientSpace E :=
  ConvenientSpace.of_seqComplete SeqCompleteSpace.cauchySeq_tendsto

/-- Every quasi-complete real uniform topological vector space is a convenient space. -/
theorem QuasiCompleteSpace.convenientSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [QuasiCompleteSpace ℝ E] :
    ConvenientSpace E := by
  have : SeqCompleteSpace E := QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := ℝ)
  exact SeqCompleteSpace.toConvenientSpace

/-- Every sequentially complete first-countable uniform additive group is complete. -/
theorem SeqCompleteSpace.completeSpace_of_firstCountable {E : Type*} [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [FirstCountableTopology E] [SeqCompleteSpace E] :
    CompleteSpace E := by
  have : (𝓤 E).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero E]
    infer_instance
  exact UniformSpace.complete_of_cauchySeq_tendsto SeqCompleteSpace.cauchySeq_tendsto

end SeqComplete

section QuasiCompleteCharacterizations

/-- Characterization of `QuasiCompleteSpace 𝕜 E`: every closed von Neumann bounded subset of $E$ is
complete. -/
theorem quasiCompleteSpace_iff {𝕜 E : Type*} [SeminormedRing 𝕜] [Zero E] [SMul 𝕜 E]
    [UniformSpace E] :
    QuasiCompleteSpace 𝕜 E ↔ ∀ s : Set E, IsVonNBounded 𝕜 s → IsClosed s → IsComplete s :=
  ⟨fun h _ hs hcl ↦ h.quasiComplete hs hcl, fun h ↦ ⟨fun _ hs hcl ↦ h _ hs hcl⟩⟩

/-- In a regular topological vector space over a normed field $\mathbb{K}$ (no $T_1$ hypothesis
required), the closure of a von Neumann bounded set is von Neumann bounded. -/
private theorem isVonNBounded_closure_of_regularSpace {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [RegularSpace E]
    [ContinuousConstSMul 𝕜 E] {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (closure s) := by
  if h : ∃ x : 𝕜, 1 < ‖x‖ then
    let _ : NontriviallyNormedField 𝕜 := ⟨h⟩
    intro V hV
    obtain ⟨W, hW_nhds, hW_cl, hWV⟩ := exists_mem_nhds_isClosed_subset hV
    filter_upwards [hs hW_nhds, eventually_ne_cobounded (0 : 𝕜)] with b hb hb0
    have hcl_bW : IsClosed (b • W) := (Homeomorph.smulOfNeZero b hb0).isClosed_image.mpr hW_cl
    exact (closure_minimal hb hcl_bW).trans (smul_set_mono hWV)
  else
    have : BoundedSpace 𝕜 := ⟨Metric.isBounded_iff.2 ⟨1, by simp_all [dist_eq_norm]⟩⟩
    exact Bornology.IsVonNBounded.of_boundedSpace

/-- A uniform topological vector space $E$ over a normed field $\mathbb{K}$ is quasi-complete if
and only if every Cauchy filter on $E$ containing a von Neumann bounded set converges in $E$. -/
theorem quasiCompleteSpace_iff_forall_cauchy_bounded {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [ContinuousConstSMul 𝕜 E] :
    QuasiCompleteSpace 𝕜 E ↔
      ∀ 𝓕 : Filter E, Cauchy 𝓕 → (∃ B : Set E, IsVonNBounded 𝕜 B ∧ B ∈ 𝓕) → ∃ x : E, 𝓕 ≤ 𝓝 x := by
  constructor
  · intro h 𝓕 h𝓕 ⟨B, hB_bdd, hB_mem⟩
    have hcomp : IsComplete (closure B) :=
      h.quasiComplete (isVonNBounded_closure_of_regularSpace hB_bdd) isClosed_closure
    have hle : 𝓕 ≤ 𝓟 (closure B) := le_principal_iff.mpr (mem_of_superset hB_mem subset_closure)
    obtain ⟨x, -, hx⟩ := hcomp 𝓕 h𝓕 hle
    exact ⟨x, hx⟩
  · intro h
    refine ⟨fun s hs_bdd hs_cl 𝓕 h𝓕 h𝓕s ↦ ?_⟩
    obtain ⟨x, hx⟩ := h 𝓕 h𝓕 ⟨s, hs_bdd, le_principal_iff.mp h𝓕s⟩
    have : 𝓕.NeBot := h𝓕.1
    have hcl : x ∈ closure s :=
      mem_closure_iff_clusterPt.mpr (neBot_of_le (le_inf hx h𝓕s))
    exact ⟨x, hs_cl.closure_eq ▸ hcl, hx⟩

/-- In a first-countable uniform topological vector space over a normed field $\mathbb{K}$,
completeness, quasi-completeness, and sequential completeness are all equivalent. -/
theorem completeSpace_tfae_of_firstCountable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [FirstCountableTopology E] :
    List.TFAE [CompleteSpace E, QuasiCompleteSpace 𝕜 E, SeqCompleteSpace E] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := 𝕜)
  tfae_have 3 → 1 := fun _ ↦ SeqCompleteSpace.completeSpace_of_firstCountable
  tfae_finish

/-- In any real normed space $E$, completeness, quasi-completeness, sequential completeness, and
convenience are all equivalent. -/
theorem completeSpace_tfae_of_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List.TFAE [CompleteSpace E, QuasiCompleteSpace ℝ E, SeqCompleteSpace E, ConvenientSpace E] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := ℝ)
  tfae_have 3 → 4 := fun _ ↦ SeqCompleteSpace.toConvenientSpace
  tfae_have 4 → 1 := convenientSpace_iff_completeSpace.mp
  tfae_finish

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, quasi-completeness over $\mathbb{K}$ is
equivalent to quasi-completeness over $\mathbb{R}$. -/
theorem quasiCompleteSpace_rclike_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [ContinuousSMul 𝕜 E] :
    QuasiCompleteSpace 𝕜 E ↔ QuasiCompleteSpace ℝ E := by
  simp_rw [quasiCompleteSpace_iff]
  exact ⟨fun h s hs hcl ↦ h s (hs.extend_scalars 𝕜) hcl,
    fun h s hs hcl ↦ h s (hs.restrict_scalars ℝ) hcl⟩

/-- Over a proper nontrivially normed field $\mathbb{K}$ (in particular $\mathbb{R}$ or
$\mathbb{C}$), the balanced hull of a totally bounded subset of a uniform topological vector space
is totally bounded. -/
theorem TotallyBounded.balancedHull {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    {s : Set E} (hs : TotallyBounded s) : TotallyBounded (_root_.balancedHull 𝕜 s) := by
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero] at hs ⊢
  intro U hU
  obtain ⟨W, hW_nhds, hW_add⟩ := exists_nhds_zero_half hU
  obtain ⟨V, ⟨hV_nhds, hV_bal⟩, hVW⟩ := (nhds_basis_balanced 𝕜 E).mem_iff.mp hW_nhds
  obtain ⟨t, ht_fin, hts⟩ := hs V hV_nhds
  let K : Set 𝕜 := Metric.closedBall (0 : 𝕜) 1
  have hA_cpt : IsCompact ((fun p : 𝕜 × E ↦ p.1 • p.2) '' (K ×ˢ t)) :=
    ((isCompact_closedBall (0 : 𝕜) 1).prod ht_fin.isCompact).image continuous_smul
  obtain ⟨F, hF_fin, hFA⟩ :=
    totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp hA_cpt.totallyBounded V hV_nhds
  refine ⟨F, hF_fin, fun x hx ↦ ?_⟩
  obtain ⟨c, hc, y, hy, rfl⟩ := mem_balancedHull_iff.mp hx
  obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp (hts hy)
  obtain ⟨v, hv, rfl⟩ := mem_vadd_set.mp hyw
  have hcw_mem : c • w ∈ (fun p : 𝕜 × E ↦ p.1 • p.2) '' (K ×ˢ t) :=
    ⟨(c, w), ⟨mem_closedBall_zero_iff.mpr hc, hw⟩, rfl⟩
  obtain ⟨z, hz, hcw_z⟩ := mem_iUnion₂.mp (hFA hcw_mem)
  obtain ⟨v', hv', hzv'⟩ := mem_vadd_set.mp hcw_z
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  have hcv : c • v ∈ V := hV_bal c hc (smul_mem_smul_set hv)
  refine mem_vadd_set.mpr ⟨v' + c • v, hW_add _ (hVW hv') _ (hVW hcv), ?_⟩
  simp only [vadd_eq_add] at hzv' ⊢
  rw [smul_add, ← hzv', add_assoc]

/-- In a quasi-complete locally convex uniform topological vector space over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$, the closed absolutely convex hull of every pre-compact set is
compact. -/
theorem QuasiCompleteSpace.isCompact_closedAbsConvexHull_of_isPrecompact {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [QuasiCompleteSpace 𝕜 E]
    {s : Set E} (hs : IsPrecompact s) : IsCompact (closedAbsConvexHull 𝕜 s) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hbal : TotallyBounded (balancedHull 𝕜 s) :=
    (isPrecompact_iff_totallyBounded.mp hs).balancedHull
  have hconv_eq : convexHull 𝕜 (balancedHull 𝕜 s) = convexHull ℝ (balancedHull 𝕜 s) :=
    subset_antisymm
      (convexHull_min (subset_convexHull ℝ _)
        (convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ _)))
      (convexHull_min (subset_convexHull 𝕜 _)
        (convex_RCLike_iff_convex_real.mp (convex_convexHull 𝕜 _)))
  have habs : TotallyBounded (absConvexHull 𝕜 s) := by
    rw [absConvexHull_eq_convexHull_balancedHull, hconv_eq]
    exact hbal.convexHull
  rw [closedAbsConvexHull_eq_closure_absConvexHull]
  exact isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := 𝕜) habs

end QuasiCompleteCharacterizations

section QuasiCompletePermanence

/-- Every Montel uniform space is quasi-complete. -/
theorem QuasiCompleteSpace.of_montelSpace {𝕜 E : Type*} [SeminormedRing 𝕜] [Zero E] [SMul 𝕜 E]
    [UniformSpace E] [MontelSpace 𝕜 E] : QuasiCompleteSpace 𝕜 E where
  quasiComplete _ hs hcl :=
    (MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 hcl hs).isComplete

/-- Quasi-completeness transfers backward along a linear uniform embedding with closed range. -/
theorem QuasiCompleteSpace.of_isUniformEmbedding_of_isClosed_range {𝕜 E F : Type*}
    [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [QuasiCompleteSpace 𝕜 F]
    (f : E →ₗ[𝕜] F) (hf : IsUniformEmbedding f) (hclosed : IsClosed (range f)) :
    QuasiCompleteSpace 𝕜 E where
  quasiComplete s hs_bdd hs_cl := by
    have hbdd_img : IsVonNBounded 𝕜 (f '' s) := by
      intro V hV
      have hpre : f ⁻¹' V ∈ 𝓝 (0 : E) :=
        hf.isEmbedding.continuous.continuousAt.preimage_mem_nhds (by simpa [map_zero] using hV)
      refine Filter.Eventually.mono (hs_bdd hpre) fun c hc ↦ ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hc hx
      exact ⟨f z, hz, (map_smul f c z).symm⟩
    have hcl_emb : IsClosedEmbedding f := ⟨hf.isEmbedding, hclosed⟩
    have hcl_img : IsClosed (f '' s) := hcl_emb.isClosedMap s hs_cl
    have hcomp_img : IsComplete (f '' s) :=
      QuasiCompleteSpace.quasiComplete hbdd_img hcl_img
    exact hf.isComplete_iff.mp hcomp_img

/-- Every closed linear subspace of a quasi-complete uniform topological vector space is
quasi-complete. -/
theorem QuasiCompleteSpace.of_isClosed_submodule {𝕜 E : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [QuasiCompleteSpace 𝕜 E] {S : Submodule 𝕜 E}
    (hS : IsClosed (S : Set E)) : QuasiCompleteSpace 𝕜 S :=
  QuasiCompleteSpace.of_isUniformEmbedding_of_isClosed_range S.subtype
    isUniformEmbedding_subtypeVal (by simpa using hS)

/-- Quasi-completeness transfers along a continuous linear equivalence between uniform additive
groups. -/
theorem QuasiCompleteSpace.of_continuousLinearEquiv {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [QuasiCompleteSpace 𝕜 F]
    (e : E ≃L[𝕜] F) : QuasiCompleteSpace 𝕜 E := by
  have hu : UniformContinuous e :=
    uniformContinuous_of_continuousAt_zero e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
  have hus : UniformContinuous e.symm :=
    uniformContinuous_of_continuousAt_zero e.symm.toLinearMap.toAddMonoidHom
      e.symm.continuous.continuousAt
  let eu : E ≃ᵤ F :=
    { e.toEquiv with
      uniformContinuous_toFun := hu
      uniformContinuous_invFun := hus }
  exact QuasiCompleteSpace.of_isUniformEmbedding_of_isClosed_range e.toLinearMap
    eu.isUniformEmbedding (by simp [e.surjective.range_eq])

/-- An arbitrary product of quasi-complete uniform topological vector spaces over a normed field
$\mathbb{K}$ is quasi-complete. -/
theorem QuasiCompleteSpace.pi_of_continuousConstSMul {ι 𝕜 : Type*} {E : ι → Type*}
    [NormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, UniformSpace (E i)]
    [∀ i, ContinuousConstSMul 𝕜 (E i)] [∀ i, QuasiCompleteSpace 𝕜 (E i)] :
    QuasiCompleteSpace 𝕜 (∀ i, E i) where
  quasiComplete s hs_bdd hs_cl 𝓕 h𝓕 h𝓕s := by
    have hcoord : ∀ i : ι, ∃ x : E i, map (Function.eval i) 𝓕 ≤ 𝓝 x := fun i ↦ by
      have hbdd_i : IsVonNBounded 𝕜 (closure (Function.eval i '' s)) :=
        isVonNBounded_closure_of_regularSpace
          (hs_bdd.image (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i))
      have hcomp_i : IsComplete (closure (Function.eval i '' s)) :=
        QuasiCompleteSpace.quasiComplete hbdd_i isClosed_closure
      have h𝓕_i : Cauchy (map (Function.eval i) 𝓕) := h𝓕.map (Pi.uniformContinuous_proj E i)
      have hsub_i : map (Function.eval i) 𝓕 ≤ 𝓟 (Function.eval i '' s) := by
        rw [← map_principal]
        exact map_mono h𝓕s
      have hle_i : map (Function.eval i) 𝓕 ≤ 𝓟 (closure (Function.eval i '' s)) :=
        hsub_i.trans (principal_mono.mpr subset_closure)
      obtain ⟨x, -, hx⟩ := hcomp_i _ h𝓕_i hle_i
      exact ⟨x, hx⟩
    choose x hx using hcoord
    have h𝓕x : 𝓕 ≤ 𝓝 x := tendsto_pi_nhds.mpr hx
    have : 𝓕.NeBot := h𝓕.1
    have hmem : x ∈ closure s := mem_closure_iff_clusterPt.mpr (neBot_of_le (le_inf h𝓕x h𝓕s))
    exact ⟨x, hs_cl.closure_eq ▸ hmem, h𝓕x⟩

/-- The product of two quasi-complete uniform topological vector spaces over a normed field
$\mathbb{K}$ is quasi-complete. -/
theorem QuasiCompleteSpace.prod_of_continuousConstSMul {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [ContinuousConstSMul 𝕜 E]
    [QuasiCompleteSpace 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [ContinuousConstSMul 𝕜 F] [QuasiCompleteSpace 𝕜 F] :
    QuasiCompleteSpace 𝕜 (E × F) where
  quasiComplete s hs_bdd hs_cl 𝓕 h𝓕 h𝓕s := by
    have hcomp_fst : IsComplete (closure (Prod.fst '' s)) :=
      QuasiCompleteSpace.quasiComplete
        (isVonNBounded_closure_of_regularSpace (hs_bdd.image (ContinuousLinearMap.fst 𝕜 E F)))
        isClosed_closure
    have hcomp_snd : IsComplete (closure (Prod.snd '' s)) :=
      QuasiCompleteSpace.quasiComplete
        (isVonNBounded_closure_of_regularSpace (hs_bdd.image (ContinuousLinearMap.snd 𝕜 E F)))
        isClosed_closure
    have hsub_fst : map Prod.fst 𝓕 ≤ 𝓟 (Prod.fst '' s) := by
      rw [← map_principal]
      exact map_mono h𝓕s
    have hsub_snd : map Prod.snd 𝓕 ≤ 𝓟 (Prod.snd '' s) := by
      rw [← map_principal]
      exact map_mono h𝓕s
    have hle_fst : map Prod.fst 𝓕 ≤ 𝓟 (closure (Prod.fst '' s)) :=
      hsub_fst.trans (principal_mono.mpr subset_closure)
    have hle_snd : map Prod.snd 𝓕 ≤ 𝓟 (closure (Prod.snd '' s)) :=
      hsub_snd.trans (principal_mono.mpr subset_closure)
    obtain ⟨x, -, hx⟩ := hcomp_fst _ (h𝓕.map uniformContinuous_fst) hle_fst
    obtain ⟨y, -, hy⟩ := hcomp_snd _ (h𝓕.map uniformContinuous_snd) hle_snd
    have h𝓕xy : 𝓕 ≤ 𝓝 (x, y) := by
      rw [nhds_prod_eq]
      exact le_prod.mpr ⟨hx, hy⟩
    have : 𝓕.NeBot := h𝓕.1
    have hmem : (x, y) ∈ closure s :=
      mem_closure_iff_clusterPt.mpr (neBot_of_le (le_inf h𝓕xy h𝓕s))
    exact ⟨(x, y), hs_cl.closure_eq ▸ hmem, h𝓕xy⟩

end QuasiCompletePermanence

/-! ### 3. Canonical uniformity of `WeakBilin` and weak / weak-* completeness examples -/

section WeakBilinUniformity

/-- When $B \colon E \to_{\mathbb{K}} F \to_{\mathbb{K}} \mathbb{K}$ is left-separating
(`Function.Injective B`), the evaluation map $x \mapsto (y \mapsto B(x, y))$ from `WeakBilin B`
(equipped with its canonical right uniformity `IsTopologicalAddGroup.rightUniformSpace`) into the
product space $F \to \mathbb{K}$ is a uniform embedding. -/
theorem WeakBilin.isUniformEmbedding_coeFn {𝕜 E F : Type*} [CommRing 𝕜] [UniformSpace 𝕜]
    [IsUniformAddGroup 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} (hB : Function.Injective B) :
    @IsUniformEmbedding (WeakBilin B) (F → 𝕜)
      (IsTopologicalAddGroup.rightUniformSpace (WeakBilin B)) inferInstance
      (fun x y ↦ B x y) := by
  let _ : UniformSpace (WeakBilin B) := IsTopologicalAddGroup.rightUniformSpace (WeakBilin B)
  refine ⟨⟨?_⟩, LinearMap.coe_injective.comp hB⟩
  rw [uniformity_eq_comap_nhds_zero' (WeakBilin B), uniformity_eq_comap_nhds_zero (F → 𝕜),
    Filter.comap_comap]
  have hcomp :
      ((fun p : (F → 𝕜) × (F → 𝕜) ↦ p.2 - p.1) ∘
          fun p : WeakBilin B × WeakBilin B ↦ (fun y ↦ B p.1 y, fun y ↦ B p.2 y)) =
        (fun (x : WeakBilin B) y ↦ B x y) ∘
          (fun p : WeakBilin B × WeakBilin B ↦ p.2 + -p.1) := by
    ext ⟨x, y⟩ z
    let y' : E := y
    let x' : E := x
    change B y' z - B x' z = B (y' + -x') z
    simp [sub_eq_add_neg]
  rw [hcomp, ← Filter.comap_comap]
  have hnhds : comap (fun (x : WeakBilin B) y ↦ B x y) (𝓝 (0 : F → 𝕜)) = 𝓝 (0 : WeakBilin B) := by
    have h0 : (fun (x : WeakBilin B) y ↦ B x y) 0 = 0 := by
      ext y
      change B (0 : E) y = 0
      simp
    rw [← h0]
    exact (nhds_induced (fun (x : WeakBilin B) y ↦ B x y) 0).symm
  rw [hnhds]

end WeakBilinUniformity

section DiscontinuousFunctional

/-- Every infinite-dimensional normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
admits a discontinuous $\mathbb{K}$-linear functional. -/
private theorem exists_discontinuous_linearMap_of_not_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h_inf : ¬ FiniteDimensional 𝕜 E) :
    ∃ φ : E →ₗ[𝕜] 𝕜, ¬ Continuous φ := by
  classical
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have hInf : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 E) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact h_inf (Module.Finite.of_basis b)
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex 𝕜 E := Infinite.natEmbedding _
  let c : Module.Basis.ofVectorSpaceIndex 𝕜 E → 𝕜 := fun i ↦
    if h : ∃ n : ℕ, e n = i then (h.choose : 𝕜) * (‖b i‖ : 𝕜) else 0
  let φ : E →ₗ[𝕜] 𝕜 := b.constr 𝕜 c
  refine ⟨φ, fun hcont ↦ ?_⟩
  let f : StrongDual 𝕜 E := ⟨φ, hcont⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖f‖
  have hφN : φ (b (e N)) = (N : 𝕜) * (‖b (e N)‖ : 𝕜) := by
    have hex : ∃ n : ℕ, e n = e N := ⟨N, rfl⟩
    have hch : hex.choose = N := e.injective hex.choose_spec
    have hcN : c (e N) = (N : 𝕜) * (‖b (e N)‖ : 𝕜) := by
      dsimp only [c]
      rw [dite_eq_left hex, hch]
    simpa [φ] using hcN
  have hnorm_pos : 0 < ‖b (e N)‖ := norm_pos_iff.mpr (b.ne_zero (e N))
  have hle : (N : ℝ) * ‖b (e N)‖ ≤ ‖f‖ * ‖b (e N)‖ := by
    calc (N : ℝ) * ‖b (e N)‖
        = ‖(N : 𝕜) * (‖b (e N)‖ : 𝕜)‖ := by
          rw [norm_mul, RCLike.norm_natCast, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ = ‖f (b (e N))‖ := by rw [← hφN]; rfl
      _ ≤ ‖f‖ * ‖b (e N)‖ := f.le_opNorm (b (e N))
  have hN_le : (N : ℝ) ≤ ‖f‖ := le_of_mul_le_mul_right hle hnorm_pos
  linarith

end DiscontinuousFunctional

section WeakDualExamples

/-- For any Banach space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the weak-$*$ dual
`WeakDual 𝕜 E` has the Heine–Borel property (`MontelSpace 𝕜 (WeakDual 𝕜 E)`). -/
theorem WeakDual.montelSpace_of_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    MontelSpace 𝕜 (WeakDual 𝕜 E) where
  heine_borel _ hcl hbdd :=
    WeakDual.isCompact_of_bounded_of_closed (WeakDual.isBounded_iff_isVonNBounded.mpr hbdd) hcl

/-- For any Banach space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the weak-$*$ dual
`WeakDual 𝕜 E` (with its canonical right uniformity) is quasi-complete. -/
theorem WeakDual.quasiCompleteSpace_of_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    @QuasiCompleteSpace 𝕜 (WeakDual 𝕜 E) _
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) _ _ := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  have : MontelSpace 𝕜 (WeakDual 𝕜 E) := WeakDual.montelSpace_of_completeSpace
  exact QuasiCompleteSpace.of_montelSpace

/-- For any Banach space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the weak-$*$ dual
`WeakDual 𝕜 E` (with its canonical right uniformity) is sequentially complete. -/
theorem WeakDual.seqCompleteSpace_of_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    @SeqCompleteSpace (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  have : IsUniformAddGroup (WeakDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
  have : QuasiCompleteSpace 𝕜 (WeakDual 𝕜 E) := WeakDual.quasiCompleteSpace_of_completeSpace
  exact QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := 𝕜)

/-- For any infinite-dimensional normed space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
the weak-$*$ dual `WeakDual 𝕜 E` (with its canonical right uniformity) is not complete. -/
theorem WeakDual.not_completeSpace_of_not_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h_inf : ¬ FiniteDimensional 𝕜 E) :
    ¬ @CompleteSpace (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) := by
  intro hcomp
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  obtain ⟨φ, hφ_nc⟩ := exists_discontinuous_linearMap_of_not_finiteDimensional h_inf
  have hmem_cl : (φ : E → 𝕜) ∈ closure (range fun (f : WeakDual 𝕜 E) x ↦ f x) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F, t, ht, hsub⟩ := hU
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (F : Set E)
    have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 F.finite_toSet
    let g : StrongDual 𝕜 S := ⟨φ.domRestrict S, (φ.domRestrict S).continuous_of_finiteDimensional⟩
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq S g
    refine ⟨fun x ↦ f x, hsub fun x hx ↦ ?_, ⟨StrongDual.toWeakDual f, rfl⟩⟩
    have hxS : x ∈ S := Submodule.subset_span (Finset.mem_coe.mpr hx)
    have hfx : f x = φ x := hf ⟨x, hxS⟩
    rw [hfx]
    exact mem_of_mem_nhds (ht x)
  have himb : IsUniformEmbedding (fun (f : WeakDual 𝕜 E) x ↦ f x) :=
    WeakBilin.isUniformEmbedding_coeFn (B := topDualPairing 𝕜 E) ContinuousLinearMap.coe_injective
  have hcomp_range : IsComplete (range fun (f : WeakDual 𝕜 E) x ↦ f x) :=
    himb.isUniformInducing.isComplete_range
  have hmem : (φ : E → 𝕜) ∈ range fun (f : WeakDual 𝕜 E) x ↦ f x :=
    hcomp_range.isClosed.closure_eq ▸ hmem_cl
  obtain ⟨f, hf⟩ := hmem
  have hcont : Continuous φ := by
    rw [← hf]
    exact (WeakDual.toStrongDual f).continuous
  exact hφ_nc hcont

/-- Concrete unconditional witness on the weak-$*$ dual of $\ell^2(\mathbb{N}, \mathbb{K})$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: `WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)` is nontrivial,
Hausdorff, locally convex, Montel, quasi-complete, and sequentially complete, yet not complete. -/
theorem weakDual_lp_two_quasiComplete_not_complete (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      T2Space (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      LocallyConvexSpace ℝ (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      MontelSpace 𝕜 (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      @QuasiCompleteSpace 𝕜 (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) _
        (IsTopologicalAddGroup.rightUniformSpace _) _ _ ∧
      @SeqCompleteSpace (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
        (IsTopologicalAddGroup.rightUniformSpace _) ∧
      ¬ @CompleteSpace (WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
        (IsTopologicalAddGroup.rightUniformSpace _) := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 2
  have hnt : Nontrivial (WeakDual 𝕜 L) := by
    let e0 : L := lp.single 2 0 (1 : 𝕜)
    let f0 : WeakDual 𝕜 L := StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 L e0)
    refine ⟨0, f0, fun h ↦ ?_⟩
    have hval := DFunLike.congr_fun h.symm e0
    have hinner : inner 𝕜 e0 e0 = (1 : 𝕜) := by
      rw [lp.inner_single_left]
      simp [e0]
    change inner 𝕜 e0 e0 = 0 at hval
    rw [hinner] at hval
    exact one_ne_zero hval
  exact ⟨hnt, inferInstance, WeakBilin.locallyConvexSpace (B := topDualPairing 𝕜 L),
    WeakDual.montelSpace_of_completeSpace, WeakDual.quasiCompleteSpace_of_completeSpace,
    WeakDual.seqCompleteSpace_of_completeSpace,
    WeakDual.not_completeSpace_of_not_finiteDimensional (not_finiteDimensional_lp_two 𝕜)⟩

end WeakDualExamples

section WeakSpaceHilbertExamples

/-- In any Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the sets
$\{y \in H \mid \forall x \in F, |\langle x, y \rangle| < \varepsilon\}$ (for finite subsets
$F \subseteq H$ and $\varepsilon > 0$) form a neighborhood basis of $0$ in `WeakSpace 𝕜 H`. -/
theorem WeakSpace.hasBasis_nhds_zero_inner (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (𝓝 (0 : WeakSpace 𝕜 H)).HasBasis (fun p : Finset H × ℝ ↦ 0 < p.2)
      (fun p ↦ toWeakSpace 𝕜 H '' {y : H | ∀ x ∈ p.1, ‖inner 𝕜 x y‖ < p.2}) := by
  let q : SeminormFamily 𝕜 (WeakSpace 𝕜 H) (StrongDual 𝕜 H) :=
    LinearMap.toSeminormFamily (WeakSpace.pairing 𝕜 H)
  have hws : WithSeminorms q := LinearMap.IsWeak.withSeminorms (WeakSpace.pairing 𝕜 H)
  let e := InnerProductSpace.toDual 𝕜 H
  refine hws.hasBasis.to_hasBasis ?_ ?_
  · intro U hU
    obtain ⟨s, r, hr, rfl⟩ := q.basisSets_iff.mp hU
    refine ⟨⟨s.map e.symm.toEquiv.toEmbedding, r⟩, hr, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change toWeakSpace 𝕜 H y ∈ (s.sup q).ball 0 r
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun ℓ hℓ ↦ ?_
    have hyl := hy (e.symm ℓ) (Finset.mem_map.mpr ⟨ℓ, hℓ, rfl⟩)
    change ‖ℓ y‖ < r
    simpa [e, InnerProductSpace.toDual_symm_apply] using hyl
  · rintro ⟨F, r⟩ hr
    refine ⟨((F.map e.toEquiv.toEmbedding).sup q).ball 0 r, q.basisSets_mem _ hr, ?_⟩
    intro z hz
    change z ∈ ((F.map e.toEquiv.toEmbedding).sup q).ball 0 r at hz
    rw [Seminorm.mem_ball_zero] at hz
    refine ⟨(toWeakSpace 𝕜 H).symm z, ?_, (toWeakSpace 𝕜 H).apply_symm_apply z⟩
    intro x hx
    have hzx : q (e x) z < r :=
      lt_of_le_of_lt (Seminorm.le_finset_sup_apply (Finset.mem_map.mpr ⟨x, hx, rfl⟩)) hz
    change ‖InnerProductSpace.toDual 𝕜 H x ((toWeakSpace 𝕜 H).symm z)‖ < r at hzx
    rwa [InnerProductSpace.toDual_apply_apply] at hzx

/-- In any Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the Fréchet–Riesz
isomorphism `InnerProductSpace.toDual 𝕜 H` induces a canonical homeomorphism
`WeakSpace 𝕜 H ≃ₜ WeakDual 𝕜 H`. -/
noncomputable def WeakSpace.homeomorphWeakDual (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    WeakSpace 𝕜 H ≃ₜ WeakDual 𝕜 H where
  toFun x := StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H ((toWeakSpace 𝕜 H).symm x))
  invFun f := toWeakSpace 𝕜 H ((InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual f))
  left_inv x := by simp
  right_inv f := by simp
  continuous_toFun := by
    refine WeakDual.continuous_of_continuous_eval fun y ↦ ?_
    have heq :
        (fun x : WeakSpace 𝕜 H ↦
            (StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H ((toWeakSpace 𝕜 H).symm x))) y) =
          fun x : WeakSpace 𝕜 H ↦
            star (WeakSpace.pairing 𝕜 H x (InnerProductSpace.toDual 𝕜 H y)) := by
      ext x
      change inner 𝕜 ((toWeakSpace 𝕜 H).symm x) y =
        starRingEnd 𝕜 (inner 𝕜 y ((toWeakSpace 𝕜 H).symm x))
      exact (inner_conj_symm _ _).symm
    rw [heq]
    exact continuous_star.comp (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 H) _)
  continuous_invFun := by
    refine WeakSpace.continuous_of_continuous_eval fun ℓ ↦ ?_
    have heq :
        (fun f : WeakDual 𝕜 H ↦
            WeakSpace.pairing 𝕜 H
              (toWeakSpace 𝕜 H ((InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual f)))
              ℓ) =
          fun f : WeakDual 𝕜 H ↦
            star (f ((InnerProductSpace.toDual 𝕜 H).symm ℓ)) := by
      ext f
      change ℓ ((InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual f)) =
        starRingEnd 𝕜 (f ((InnerProductSpace.toDual 𝕜 H).symm ℓ))
      rw [← InnerProductSpace.toDual_symm_apply (y := ℓ), ← inner_conj_symm,
        InnerProductSpace.toDual_symm_apply]
      rfl
    rw [heq]
    exact continuous_star.comp (WeakDual.continuous_eval continuous_id _)

@[simp]
theorem WeakSpace.homeomorphWeakDual_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (x : WeakSpace 𝕜 H) :
    WeakSpace.homeomorphWeakDual 𝕜 H x =
      StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H ((toWeakSpace 𝕜 H).symm x)) :=
  rfl

@[simp]
theorem WeakSpace.homeomorphWeakDual_symm_apply {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (f : WeakDual 𝕜 H) :
    (WeakSpace.homeomorphWeakDual 𝕜 H).symm f =
      toWeakSpace 𝕜 H ((InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual f)) :=
  rfl

/-- For any Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the weak space
`WeakSpace 𝕜 H` has the Heine–Borel property (`MontelSpace 𝕜 (WeakSpace 𝕜 H)`). -/
theorem WeakSpace.montelSpace_hilbert {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] : MontelSpace 𝕜 (WeakSpace 𝕜 H) where
  heine_borel s hcl hbdd := by
    let φ := WeakSpace.homeomorphWeakDual 𝕜 H
    have hcl_img : IsClosed (φ '' s) := φ.isClosed_image.mpr hcl
    have hpre_bdd : IsBounded (toWeakSpace 𝕜 H ⁻¹' s) := by
      rw [← TauCeti.NormedSpace.isVonNBounded_toWeakSpace_iff 𝕜,
        (toWeakSpace 𝕜 H).surjective.image_preimage]
      exact hbdd
    have hbdd_img : IsBounded (φ '' s) := by
      rw [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded]
      have hset :
          StrongDual.toWeakDual ⁻¹' (φ '' s) =
            InnerProductSpace.toDual 𝕜 H '' (toWeakSpace 𝕜 H ⁻¹' s) := by
        ext f
        constructor
        · rintro ⟨x, hx, hxf⟩
          refine ⟨(toWeakSpace 𝕜 H).symm x, by simpa using hx, ?_⟩
          exact StrongDual.toWeakDual.injective hxf
        · rintro ⟨x, hx, rfl⟩
          exact ⟨toWeakSpace 𝕜 H x, hx, by simp [φ]⟩
      rw [hset]
      exact (InnerProductSpace.toDual 𝕜 H).isometry.lipschitzWith.isBounded_image hpre_bdd
    exact φ.isCompact_image.mp (WeakDual.isCompact_of_bounded_of_closed hbdd_img hcl_img)

/-- For any Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the weak space
`WeakSpace 𝕜 H` (with its canonical right uniformity) is quasi-complete. -/
theorem WeakSpace.quasiCompleteSpace_hilbert {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    @QuasiCompleteSpace 𝕜 (WeakSpace 𝕜 H) _
      (IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 H)) _ _ := by
  let _ : UniformSpace (WeakSpace 𝕜 H) := IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 H)
  have : MontelSpace 𝕜 (WeakSpace 𝕜 H) := WeakSpace.montelSpace_hilbert
  exact QuasiCompleteSpace.of_montelSpace

/-- For any Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the weak space
`WeakSpace 𝕜 H` (with its canonical right uniformity) is sequentially complete. -/
theorem WeakSpace.seqCompleteSpace_hilbert {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    @SeqCompleteSpace (WeakSpace 𝕜 H)
      (IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 H)) := by
  let _ : UniformSpace (WeakSpace 𝕜 H) := IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 H)
  have : IsUniformAddGroup (WeakSpace 𝕜 H) := isUniformAddGroup_of_addCommGroup
  have : QuasiCompleteSpace 𝕜 (WeakSpace 𝕜 H) := WeakSpace.quasiCompleteSpace_hilbert
  exact QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := 𝕜)

/-- For any infinite-dimensional Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
the weak space `WeakSpace 𝕜 H` (with its canonical right uniformity) is not complete. -/
theorem WeakSpace.not_completeSpace_of_not_finiteDimensional_hilbert {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (h_inf : ¬ FiniteDimensional 𝕜 H) :
    ¬ @CompleteSpace (WeakSpace 𝕜 H)
      (IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 H)) := by
  let _ : UniformSpace (WeakSpace 𝕜 H) := IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 H)
  let _ : UniformSpace (WeakDual 𝕜 H) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 H)
  have : IsUniformAddGroup (WeakSpace 𝕜 H) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (WeakDual 𝕜 H) := isUniformAddGroup_of_addCommGroup
  let φ := WeakSpace.homeomorphWeakDual 𝕜 H
  let φAdd : WeakSpace 𝕜 H ≃+ WeakDual 𝕜 H :=
    { φ.toEquiv with
      map_add' := fun x y ↦ by
        change StrongDual.toWeakDual
            (InnerProductSpace.toDual 𝕜 H ((toWeakSpace 𝕜 H).symm (x + y))) =
          StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H ((toWeakSpace 𝕜 H).symm x)) +
            StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H ((toWeakSpace 𝕜 H).symm y))
        simp [map_add] }
  let φUnif : WeakSpace 𝕜 H ≃ᵤ WeakDual 𝕜 H :=
    { φ.toEquiv with
      uniformContinuous_toFun :=
        uniformContinuous_of_continuousAt_zero φAdd.toAddMonoidHom φ.continuous.continuousAt
      uniformContinuous_invFun :=
        uniformContinuous_of_continuousAt_zero φAdd.symm.toAddMonoidHom
          φ.symm.continuous.continuousAt }
  rw [φUnif.completeSpace_iff]
  exact WeakDual.not_completeSpace_of_not_finiteDimensional h_inf

/-- Concrete unconditional witness on the weak topology of $\ell^2(\mathbb{N}, \mathbb{K})$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: `WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)` is nontrivial,
Hausdorff, locally convex, Montel, quasi-complete, and sequentially complete, yet not complete. -/
theorem weakSpace_lp_two_quasiComplete_not_complete (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      T2Space (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      LocallyConvexSpace ℝ (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      MontelSpace 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      @QuasiCompleteSpace 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) _
        (IsTopologicalAddGroup.rightUniformSpace _) _ _ ∧
      @SeqCompleteSpace (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
        (IsTopologicalAddGroup.rightUniformSpace _) ∧
      ¬ @CompleteSpace (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
        (IsTopologicalAddGroup.rightUniformSpace _) := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 2
  have hnt : Nontrivial (WeakSpace 𝕜 L) := by
    let e0 : L := lp.single 2 0 (1 : 𝕜)
    refine ⟨toWeakSpace 𝕜 L 0, toWeakSpace 𝕜 L e0, fun h ↦ ?_⟩
    have h0 : e0 0 = (0 : L) 0 := congr_arg (fun f : L ↦ f 0) ((toWeakSpace 𝕜 L).injective h.symm)
    rw [lp.single_apply_self] at h0
    simp at h0
  exact ⟨hnt, inferInstance, WeakBilin.locallyConvexSpace (B := (topDualPairing 𝕜 L).flip),
    WeakSpace.montelSpace_hilbert, WeakSpace.quasiCompleteSpace_hilbert,
    WeakSpace.seqCompleteSpace_hilbert,
    WeakSpace.not_completeSpace_of_not_finiteDimensional_hilbert (not_finiteDimensional_lp_two 𝕜)⟩

end WeakSpaceHilbertExamples

section DenseIncompleteSubspaces

/-- Every infinite-dimensional normed space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
contains a dense proper submodule $M \le E$ that is neither quasi-complete, sequentially complete,
nor complete. -/
theorem exists_dense_not_quasiComplete_submodule {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (h_inf : ¬ FiniteDimensional 𝕜 E) :
    ∃ M : Submodule 𝕜 E,
      Dense (M : Set E) ∧ M ≠ ⊤ ∧
        ¬ QuasiCompleteSpace 𝕜 M ∧ ¬ SeqCompleteSpace M ∧ ¬ CompleteSpace M := by
  obtain ⟨φ, hφ_nc⟩ := exists_discontinuous_linearMap_of_not_finiteDimensional h_inf
  let M : Submodule 𝕜 E := LinearMap.ker φ
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have hφ0 : φ = 0 := LinearMap.ker_eq_top.mp htop
    exact hφ_nc (hφ0 ▸ continuous_zero)
  have hM_dense : Dense (M : Set E) := by
    let K : Submodule 𝕜 E := M.topologicalClosure
    by_cases hex : ∃ y ∈ K, φ y ≠ 0
    · obtain ⟨y, hyK, hy0⟩ := hex
      have hK_top : K = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hsub : x - (φ x / φ y) • y ∈ M := by
          change φ (x - (φ x / φ y) • y) = 0
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy0, sub_self]
        have hmem : (x - (φ x / φ y) • y) + (φ x / φ y) • y ∈ K :=
          K.add_mem (M.le_topologicalClosure hsub) (K.smul_mem _ hyK)
        simpa [sub_add_cancel] using hmem
      intro x
      have hxK : x ∈ K := hK_top ▸ Submodule.mem_top
      exact hxK
    · push Not at hex
      have hM_cl : IsClosed (M : Set E) := by
        have hKM : K = M := le_antisymm (fun y hy ↦ hex y hy) M.le_topologicalClosure
        have hK_cl : IsClosed (K : Set E) := M.isClosed_topologicalClosure
        rwa [hKM] at hK_cl
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, φ v₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hM_ne_top (LinearMap.ker_eq_top.mpr (LinearMap.ext h))
      let v : E := (φ v₀)⁻¹ • v₀
      have hφv : φ v = 1 := by simp [v, inv_mul_cancel₀ hv₀]
      have hv_not : v ∉ (M : Set E) := by
        change φ v ≠ 0
        rw [hφv]
        exact one_ne_zero
      obtain ⟨r, hr_pos, hball⟩ :=
        Metric.mem_nhds_iff.mp (hM_cl.isOpen_compl.mem_nhds hv_not)
      have hlt_one : ∀ z : E, ‖z‖ < r → ‖φ z‖ < 1 := by
        intro z hz
        by_contra hge
        push Not at hge
        have hφz_ne : φ z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hge)
        let y : E := (φ z)⁻¹ • z
        have hvy_mem : v - y ∈ (M : Set E) := by
          change φ (v - y) = 0
          simp [y, hφv, inv_mul_cancel₀ hφz_ne]
        have hdist : dist (v - y) v < r := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          calc ‖y‖ = ‖(φ z)⁻¹‖ * ‖z‖ := norm_smul _ _
            _ = ‖φ z‖⁻¹ * ‖z‖ := by rw [norm_inv]
            _ ≤ 1 * ‖z‖ :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge) (norm_nonneg z)
            _ < r := by simpa using hz
        exact hball hdist hvy_mem
      have hcont : Continuous φ :=
        (φ.mkContinuous (2 / r) fun x ↦ by
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            let c : ℝ := r / (2 * ‖x‖)
            have hc_pos : 0 < c := by positivity
            have hnorm_cx : ‖(c : 𝕜) • x‖ < r := by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos]
              have hmul : c * ‖x‖ = r / 2 := by
                dsimp [c]
                field_simp
              linarith
            have hlt := hlt_one ((c : 𝕜) • x) hnorm_cx
            rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos] at hlt
            have h1 : c * ‖φ x‖ < 1 := hlt
            have h2 : r * ‖φ x‖ < 2 * ‖x‖ := by
              have := (div_mul_eq_mul_div r (2 * ‖x‖) ‖φ x‖) ▸ h1
              exact (div_lt_one (by positivity : (0 : ℝ) < 2 * ‖x‖)).mp this
            rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm ‖φ x‖ r]
            exact h2.le).continuous
      exact False.elim (hφ_nc hcont)
  have hnot_seq : ¬ SeqCompleteSpace M := by
    intro hseq
    obtain ⟨x, hx⟩ : ∃ x : E, x ∉ M := by
      by_contra h
      push Not at h
      exact hM_ne_top (eq_top_iff.mpr fun x _ ↦ h x)
    obtain ⟨u, huM, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hM_dense x)
    let v : ℕ → M := fun n ↦ ⟨u n, huM n⟩
    have hv_cauchy : CauchySeq v :=
      (isUniformEmbedding_subtypeVal (p := (· ∈ M))).isUniformInducing.cauchy_map_iff.mp (by
        rw [Filter.map_map]
        exact hu_lim.cauchySeq)
    obtain ⟨y, hy⟩ := hseq.cauchySeq_tendsto v hv_cauchy
    have hy_coe : Tendsto u atTop (𝓝 (y : E)) :=
      (continuous_subtypeVal.tendsto y).comp hy
    have hxy : x = (y : E) := tendsto_nhds_unique hu_lim hy_coe
    exact hx (hxy ▸ y.property)
  have hnot_qc : ¬ QuasiCompleteSpace 𝕜 M := fun h ↦
    hnot_seq (QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := 𝕜))
  have hnot_comp : ¬ CompleteSpace M := fun h ↦
    hnot_seq CompleteSpace.toSeqCompleteSpace
  exact ⟨M, hM_dense, hM_ne_top, hnot_qc, hnot_seq, hnot_comp⟩

/-- Concrete unconditional witness on the finitely supported sequence subspace
`TauCeti.finiteSupportL2 𝕜 ≤ lp (fun _ : ℕ ↦ 𝕜) 2` over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$: it is a dense proper normed subspace that is neither quasi-complete, sequentially
complete, nor complete. -/
theorem not_quasiCompleteSpace_finiteSupportL2 (𝕜 : Type*) [RCLike 𝕜] :
    Dense (TauCeti.finiteSupportL2 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      TauCeti.finiteSupportL2 𝕜 ≠ ⊤ ∧
      ¬ QuasiCompleteSpace 𝕜 (TauCeti.finiteSupportL2 𝕜) ∧
      ¬ SeqCompleteSpace (TauCeti.finiteSupportL2 𝕜) ∧
      ¬ CompleteSpace (TauCeti.finiteSupportL2 𝕜) := by
  have hnot_comp : ¬ CompleteSpace (TauCeti.finiteSupportL2 𝕜) :=
    TauCeti.not_completeSpace_finiteSupportL2 𝕜
  have hne_top : TauCeti.finiteSupportL2 𝕜 ≠ ⊤ := fun htop ↦
    TauCeti.not_isClosed_finiteSupportL2 𝕜 (by simp [htop])
  have hnot_qc : ¬ QuasiCompleteSpace 𝕜 (TauCeti.finiteSupportL2 𝕜) := fun h ↦
    hnot_comp (((completeSpace_tfae_of_firstCountable 𝕜 (TauCeti.finiteSupportL2 𝕜)).out 1 2).mpr h)
  have hnot_seq : ¬ SeqCompleteSpace (TauCeti.finiteSupportL2 𝕜) := fun h ↦
    hnot_comp (((completeSpace_tfae_of_firstCountable 𝕜 (TauCeti.finiteSupportL2 𝕜)).out 1 3).mpr h)
  exact ⟨TauCeti.dense_finiteSupportL2 𝕜, hne_top, hnot_qc, hnot_seq, hnot_comp⟩

end DenseIncompleteSubspaces
