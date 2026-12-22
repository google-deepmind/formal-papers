module

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.WithTopology

import PaperLib.Topology.Compactness.CountableNetwork
import PaperLib.Topology.Compactness.Eberlein.AmirLindenstrauss
import PaperLib.Topology.Compactness.Eberlein.Grothendieck
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Eberlein Compact Spaces, Characterizations, Permanence, and Witnesses

This module defines Eberlein compact spaces (`TopologicalSpace.EberleinCompactSpace`) and Eberlein
compact subsets (`TopologicalSpace.IsEberleinCompact`), proves cross-universe reductions and the
four-way characterization (`WeakSpace ℝ E`, `PointwiseContinuousMap Z ℝ`, and pointwise $c_0(T)$),
establishes permanence under embeddings, closed and compact subsets, homeomorphisms, Alexandroff
one-point compactifications of discrete spaces, and compact metrizable spaces, derives sequential
compactness via the Eberlein–Šmulian theorem, and provides positive and negative witnesses. All
results hold under standard Lean axioms.

## Main declarations

- `TopologicalSpace.EberleinCompactSpace`, `TopologicalSpace.eberleinCompactSpace_def`,
  `TopologicalSpace.eberleinCompactSpace_iff`, `TopologicalSpace.IsEberleinCompact`,
  `TopologicalSpace.isEberleinCompact_def`, `TopologicalSpace.isEberleinCompact_iff`,
  `TopologicalSpace.isEberleinCompact_iff_eberleinCompactSpace`
- `TopologicalSpace.EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap`,
  `TopologicalSpace.EberleinCompactSpace.of_isEmbedding_weakSpace`,
  `TopologicalSpace.EberleinCompactSpace.of_isEmbedding_zeroAtInfty_pointwise`,
  `TopologicalSpace.eberleinCompactSpace_tfae`
- `Topology.IsEmbedding.eberleinCompactSpace`, `IsClosed.isEberleinCompact`,
  `IsCompact.isEberleinCompact`, `Homeomorph.eberleinCompactSpace_iff`,
  `OnePoint.instEberleinCompactSpace`, `TopologicalSpace.EberleinCompactSpace.of_metrizableSpace`,
  `TopologicalSpace.EberleinCompactSpace.seqCompactSpace`
- `TopologicalSpace.instEberleinCompactSpaceUnitInterval`,
  `TopologicalSpace.eberleinCompactSpace_onePoint_real`,
  `TopologicalSpace.topologicalDensity_ultrafilter_nat_le_aleph0`,
  `TopologicalSpace.not_seqCompactSpace_ultrafilter_nat`,
  `TopologicalSpace.aleph0_lt_topologicalWeight_ultrafilter_nat`,
  `TopologicalSpace.not_eberleinCompactSpace_ultrafilter_nat`

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped Cardinal OnePoint

namespace TopologicalSpace

universe u v

/-! ### 1. Eberlein compact spaces and subsets -/

section Definitions

/-- A topological space $X : \mathrm{Type}\,u$ is an *Eberlein compact space* if it is compact
Hausdorff and admits a topological embedding into the weak topology `WeakSpace ℝ E` of some real
Banach space $E : \mathrm{Type}\,u$. -/
class EberleinCompactSpace (X : Type u) [TopologicalSpace X] : Prop extends
    CompactSpace X, T2Space X where
  /-- There exists a real Banach space $E$ in the same universe and a topological embedding of $X$
  into `WeakSpace ℝ E`. -/
  exists_banach_isEmbedding :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (φ : X → WeakSpace ℝ E), Topology.IsEmbedding φ

/-- Unfolding equivalence for `TopologicalSpace.EberleinCompactSpace`. -/
@[simp, grind =]
theorem eberleinCompactSpace_iff {X : Type u} [TopologicalSpace X] :
    EberleinCompactSpace X ↔
      CompactSpace X ∧ T2Space X ∧
        ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
          (φ : X → WeakSpace ℝ E), Topology.IsEmbedding φ :=
  ⟨fun h ↦ ⟨h.toCompactSpace, h.toT2Space, h.exists_banach_isEmbedding⟩,
    fun ⟨hc, ht2, h⟩ ↦ @EberleinCompactSpace.mk X _ hc ht2 h⟩

/-- Definitional equality for `TopologicalSpace.EberleinCompactSpace`. -/
theorem eberleinCompactSpace_def (X : Type u) [TopologicalSpace X] :
    EberleinCompactSpace X =
      (CompactSpace X ∧ T2Space X ∧
        ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
          (φ : X → WeakSpace ℝ E), Topology.IsEmbedding φ) :=
  propext eberleinCompactSpace_iff

/-- A subset $K \subseteq X$ is *Eberlein compact* if `↥K` with the subspace topology is an
`EberleinCompactSpace`. -/
def IsEberleinCompact {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  EberleinCompactSpace ↥K

/-- Definitional equality for `TopologicalSpace.IsEberleinCompact`. -/
theorem isEberleinCompact_def {X : Type u} [TopologicalSpace X] (K : Set X) :
    IsEberleinCompact K = EberleinCompactSpace ↥K := by
  rfl

/-- Characterization of `TopologicalSpace.IsEberleinCompact` in terms of
`TopologicalSpace.EberleinCompactSpace`. -/
theorem isEberleinCompact_iff_eberleinCompactSpace {X : Type u} [TopologicalSpace X]
    {K : Set X} :
    IsEberleinCompact K ↔ EberleinCompactSpace ↥K := by
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsEberleinCompact`. -/
@[simp, grind =]
theorem isEberleinCompact_iff {X : Type u} [TopologicalSpace X] {K : Set X} :
    IsEberleinCompact K ↔
      CompactSpace ↥K ∧ T2Space ↥K ∧
        ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
          (φ : ↥K → WeakSpace ℝ E), Topology.IsEmbedding φ := by
  exact eberleinCompactSpace_iff

end Definitions

/-! ### 2. Cross-universe reductions and multi-characterizations -/

section Characterizations

/-- Any compact Hausdorff space $X : \mathrm{Type}\,u$ admitting a topological embedding into
`PointwiseContinuousMap Z ℝ` for a compact space $Z : \mathrm{Type}\,v$ (in any universe $v$) is
an `EberleinCompactSpace` in `Type u`. -/
theorem EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap
    {X : Type u} {Z : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z]
    {φ : X → PointwiseContinuousMap Z ℝ} (hφ : Topology.IsEmbedding φ) :
    EberleinCompactSpace X := by
  let ψ : Z → PointwiseContinuousMap X ℝ := fun z ↦
    PointwiseContinuousMap.ofContinuousMap
      ⟨fun x ↦ φ x z, (PointwiseContinuousMap.continuous_eval_const z).comp hφ.continuous⟩
  have hψ_cont : Continuous ψ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x ↦ (φ x).continuous
  let Z₀ : Set (PointwiseContinuousMap X ℝ) := Set.range ψ
  have hZ₀_cpt : CompactSpace ↥Z₀ := isCompact_iff_compactSpace.mp (isCompact_range hψ_cont)
  let Φ : X → PointwiseContinuousMap ↥Z₀ ℝ := fun x ↦
    PointwiseContinuousMap.ofContinuousMap
      ⟨fun g : ↥Z₀ ↦ g.val x,
        (PointwiseContinuousMap.continuous_eval_const x).comp continuous_subtypeVal⟩
  have hΦ_cont : Continuous Φ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun g ↦ g.val.continuous
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ heq
    apply hφ.injective
    ext z
    exact DFunLike.congr_fun heq ⟨ψ z, Set.mem_range_self z⟩
  let K : Set (PointwiseContinuousMap ↥Z₀ ℝ) := Set.range Φ
  have hK_cpt : IsCompact K := isCompact_range hΦ_cont
  obtain ⟨Θ, hΘ_emb, -⟩ := PointwiseContinuousMap.exists_banach_isEmbedding_of_isCompact hK_cpt
  let Φ₀ : X → ↥K := Set.rangeFactorization Φ
  have hΦ₀_cont : Continuous Φ₀ := hΦ_cont.subtype_mk _
  have hΦ₀_inj : Function.Injective Φ₀ := fun _ _ h ↦
    hΦ_inj (congrArg Subtype.val h)
  have hΦ₀_emb : Topology.IsEmbedding Φ₀ := (hΦ₀_cont.isClosedEmbedding hΦ₀_inj).isEmbedding
  exact @EberleinCompactSpace.mk X _ ‹CompactSpace X› ‹T2Space X›
    ⟨C(↥Z₀, ℝ), inferInstance, inferInstance, inferInstance, Θ ∘ Φ₀, hΘ_emb.comp hΦ₀_emb⟩

/-- Any compact space $X : \mathrm{Type}\,u$ admitting a topological embedding into
`WeakSpace ℝ E` for a real normed space $E : \mathrm{Type}\,v$ (in any universe $v$, without
completeness on $E$) is an `EberleinCompactSpace` in `Type u`. -/
theorem EberleinCompactSpace.of_isEmbedding_weakSpace
    {X : Type u} {E : Type v} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : X → WeakSpace ℝ E} (hφ : Topology.IsEmbedding φ) :
    EberleinCompactSpace X := by
  have hT2 : T2Space X := hφ.t2Space
  let K : Set (WeakSpace ℝ E) := Set.range φ
  have hK_cpt : IsCompact K := isCompact_range hφ.continuous
  obtain ⟨T, tT, hTcpt, _, ψ, hψ_emb, -⟩ :=
    WeakSpace.exists_compact_pointwiseContinuousMap_isEmbedding_of_isCompact hK_cpt
  let : TopologicalSpace T := tT
  let : CompactSpace T := hTcpt
  let φ₀ : X → ↥K := Set.rangeFactorization φ
  have hφ₀_cont : Continuous φ₀ := hφ.continuous.subtype_mk _
  have hφ₀_inj : Function.Injective φ₀ := fun _ _ h ↦ hφ.injective (congrArg Subtype.val h)
  have hφ₀_emb : Topology.IsEmbedding φ₀ := (hφ₀_cont.isClosedEmbedding hφ₀_inj).isEmbedding
  exact EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap (hψ_emb.comp hφ₀_emb)

/-- Any compact Hausdorff space $X : \mathrm{Type}\,u$ admitting a topological embedding into
$\{f : T \to \mathbb{R} \mid f \to 0 \text{ along }\mathrm{cofinite}\}$ (with the subspace
topology from $T \to \mathbb{R}$) for some type $T : \mathrm{Type}\,v$ is an
`EberleinCompactSpace` in `Type u`. -/
theorem EberleinCompactSpace.of_isEmbedding_zeroAtInfty_pointwise
    {X : Type u} {T : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {φ : X → {f : T → ℝ | Tendsto f cofinite (𝓝 0)}} (hφ : Topology.IsEmbedding φ) :
    EberleinCompactSpace X := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := discreteTopology_bot T
  let ι : {f : T → ℝ | Tendsto f cofinite (𝓝 0)} → PointwiseContinuousMap (OnePoint T) ℝ :=
    fun f ↦ PointwiseContinuousMap.ofContinuousMap
        (OnePoint.continuousMapMkDiscrete f.val 0 f.property)
  have hι_cont : Continuous ι := by
    refine PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun z ↦ ?_
    induction z using OnePoint.rec with
    | infty => exact continuous_const
    | coe t => exact (continuous_apply t).comp continuous_subtypeVal
  have hι_inj : Function.Injective ι := by
    intro f g hfg
    ext t
    exact DFunLike.congr_fun hfg (t : OnePoint T)
  have hcomp_emb : Topology.IsEmbedding (ι ∘ φ) :=
    ((hι_cont.comp hφ.continuous).isClosedEmbedding (hι_inj.comp hφ.injective)).isEmbedding
  exact EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap hcomp_emb

/-- Four-way characterization (`List.TFAE`) for a compact Hausdorff space $X : \mathrm{Type}\,u$:
1. $X$ is an `EberleinCompactSpace`;
2. $X$ embeds homeomorphically into `PointwiseContinuousMap Z ℝ` for some compact Hausdorff space
   $Z : \mathrm{Type}\,u$;
3. $X$ embeds homeomorphically into
   $\{f : T \to \mathbb{R} \mid f \to 0 \text{ along }\mathrm{cofinite}\}$ for some type
   $T : \mathrm{Type}\,u$;
4. $X$ embeds homeomorphically into `WeakSpace ℝ E` for some real normed space
   $E : \mathrm{Type}\,u$.
-/
theorem eberleinCompactSpace_tfae (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    [EberleinCompactSpace X,
      ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
        (φ : X → PointwiseContinuousMap Z ℝ), Topology.IsEmbedding φ,
      ∃ (T : Type u) (φ : X → {f : T → ℝ | Tendsto f cofinite (𝓝 0)}), Topology.IsEmbedding φ,
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (φ : X → WeakSpace ℝ E), Topology.IsEmbedding φ].TFAE := by
  tfae_have 1 → 4 := fun h ↦ by
    obtain ⟨E, _, _, _, φ, hφ⟩ := h.exists_banach_isEmbedding
    exact ⟨E, inferInstance, inferInstance, φ, hφ⟩
  tfae_have 4 → 2 := fun ⟨E, _, _, φ, hφ⟩ ↦ by
    let K : Set (WeakSpace ℝ E) := Set.range φ
    have hK : IsCompact K := isCompact_range hφ.continuous
    obtain ⟨Z, tZ, hZcpt, hZt2, ψ, hψ_emb, -⟩ :=
      WeakSpace.exists_compact_pointwiseContinuousMap_isEmbedding_of_isCompact hK
    let : TopologicalSpace Z := tZ
    let φ₀ : X → ↥K := Set.rangeFactorization φ
    have hφ₀ : Topology.IsEmbedding φ₀ :=
      ((hφ.continuous.subtype_mk _).isClosedEmbedding
        fun _ _ h ↦ hφ.injective (congrArg Subtype.val h)).isEmbedding
    exact ⟨Z, tZ, hZcpt, hZt2, ψ ∘ φ₀, hψ_emb.comp hφ₀⟩
  tfae_have 2 → 1 := fun ⟨_, tZ, hZcpt, _, _, hφ⟩ ↦ by
    let : TopologicalSpace _ := tZ
    let : CompactSpace _ := hZcpt
    exact EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap hφ
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨E, _, _, _, φ, hφ⟩ := h.exists_banach_isEmbedding
    let K : Set (WeakSpace ℝ E) := Set.range φ
    have hK : IsCompact K := isCompact_range hφ.continuous
    obtain ⟨T, ψ, hψ_emb⟩ := WeakSpace.exists_isEmbedding_zeroAtInfty_pointwise_of_isCompact hK
    let φ₀ : X → ↥K := Set.rangeFactorization φ
    have hφ₀ : Topology.IsEmbedding φ₀ :=
      ((hφ.continuous.subtype_mk _).isClosedEmbedding
        fun _ _ h ↦ hφ.injective (congrArg Subtype.val h)).isEmbedding
    exact ⟨T, ψ ∘ φ₀, hψ_emb.comp hφ₀⟩
  tfae_have 3 → 1 := fun ⟨_, _, hφ⟩ ↦
    EberleinCompactSpace.of_isEmbedding_zeroAtInfty_pointwise hφ
  tfae_finish

end Characterizations

end TopologicalSpace

/-! ### 3. Permanence properties and sequential compactness -/

section Permanence

open TopologicalSpace

universe u v

/-- Any compact Hausdorff space $X : \mathrm{Type}\,u$ admitting a topological embedding into an
`EberleinCompactSpace` $Y : \mathrm{Type}\,v$ (in any universe $v$) is an `EberleinCompactSpace`.
-/
theorem Topology.IsEmbedding.eberleinCompactSpace
    {X : Type u} {Y : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [EberleinCompactSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) :
    EberleinCompactSpace X := by
  obtain ⟨E, _, _, _, φ, hφ⟩ := EberleinCompactSpace.exists_banach_isEmbedding (X := Y)
  have hX := EberleinCompactSpace.of_isEmbedding_weakSpace (hφ.comp hf)
  exact @EberleinCompactSpace.mk X _ ‹CompactSpace X› ‹T2Space X› hX.exists_banach_isEmbedding

/-- Every closed subset of an `EberleinCompactSpace` is `IsEberleinCompact`. -/
theorem IsClosed.isEberleinCompact {X : Type u} [TopologicalSpace X]
    [EberleinCompactSpace X] {K : Set X} (hK : IsClosed K) : IsEberleinCompact K := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  exact isEberleinCompact_iff_eberleinCompactSpace.mpr
    Topology.IsEmbedding.subtypeVal.eberleinCompactSpace

/-- Every compact subset of an `EberleinCompactSpace` is `IsEberleinCompact`. -/
theorem IsCompact.isEberleinCompact {X : Type u} [TopologicalSpace X]
    [EberleinCompactSpace X] {K : Set X} (hK : IsCompact K) : IsEberleinCompact K :=
  hK.isClosed.isEberleinCompact

/-- Being an `EberleinCompactSpace` is invariant under homeomorphisms (across arbitrary universes).
-/
theorem Homeomorph.eberleinCompactSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    EberleinCompactSpace X ↔ EberleinCompactSpace Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : CompactSpace Y := e.compactSpace
    have : T2Space Y := e.symm.isEmbedding.t2Space
    exact e.symm.isEmbedding.eberleinCompactSpace
  · have : CompactSpace X := e.symm.compactSpace
    have : T2Space X := e.isEmbedding.t2Space
    exact e.isEmbedding.eberleinCompactSpace

/-- The Alexandroff one-point compactification `OnePoint α` of any discrete topological space
$\alpha : \mathrm{Type}\,u$ is an `EberleinCompactSpace`. -/
instance OnePoint.instEberleinCompactSpace (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] : EberleinCompactSpace (OnePoint α) := by
  classical
  let indFn : α → α → ℝ := fun a ↦ Set.indicator {a} (fun _ ↦ (1 : ℝ))
  have hindFn_tend (a : α) : Tendsto (indFn a) cofinite (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton a).subset fun b hb ↦ ?_
    by_contra hba
    exact hb (Set.indicator_of_notMem hba (fun _ ↦ (1 : ℝ))).symm
  let φ₀ : OnePoint α → (α → ℝ) := fun x ↦ OnePoint.elim x 0 indFn
  have hφ₀_tend (x : OnePoint α) : Tendsto (φ₀ x) cofinite (𝓝 0) := by
    induction x using OnePoint.rec with
    | infty => exact tendsto_const_nhds
    | coe a => exact hindFn_tend a
  let φ : OnePoint α → {f : α → ℝ | Tendsto f cofinite (𝓝 0)} :=
    fun x ↦ ⟨φ₀ x, hφ₀_tend x⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_pi fun b ↦ ?_) _
    rw [OnePoint.continuous_iff_from_discrete]
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton b).subset fun a ha ↦ ?_
    by_contra hab
    have hnot : b ∉ ({a} : Set α) := fun h ↦ hab (Set.mem_singleton_iff.mp h).symm
    have heq : φ₀ ∞ b = φ₀ (a : OnePoint α) b :=
      (Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))).symm
    exact ha heq
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hval : φ₀ x = φ₀ y := congrArg Subtype.val hxy
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe b =>
        have hb : (0 : ℝ) = Set.indicator {b} (fun _ ↦ (1 : ℝ)) b := congrFun hval b
        rw [Set.indicator_of_mem (Set.mem_singleton b)] at hb
        exact absurd hb zero_ne_one
    | coe a =>
      induction y using OnePoint.rec with
      | infty =>
        have ha : Set.indicator {a} (fun _ ↦ (1 : ℝ)) a = 0 := congrFun hval a
        rw [Set.indicator_of_mem (Set.mem_singleton a)] at ha
        exact absurd ha one_ne_zero
      | coe b =>
        have ha : Set.indicator {a} (fun _ ↦ (1 : ℝ)) a =
            Set.indicator {b} (fun _ ↦ (1 : ℝ)) a := congrFun hval a
        rw [Set.indicator_of_mem (Set.mem_singleton a)] at ha
        by_contra hne
        have hnot : a ∉ ({b} : Set α) := fun h ↦ hne (congrArg _ (Set.mem_singleton_iff.mp h))
        rw [Set.indicator_of_notMem hnot] at ha
        exact one_ne_zero ha
  exact EberleinCompactSpace.of_isEmbedding_zeroAtInfty_pointwise
    (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding

end Permanence

namespace TopologicalSpace

universe u

section MetrizableAndSeqCompact

/-- Every compact metrizable topological space $X : \mathrm{Type}\,u$ is an
`EberleinCompactSpace`. -/
theorem EberleinCompactSpace.of_metrizableSpace {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : EberleinCompactSpace X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SeparableSpace X := inferInstance
  obtain ⟨j, hj_emb⟩ := exists_isEmbedding_hilbertCube X
  let ψ : HilbertCube → {f : ℕ → ℝ | Tendsto f cofinite (𝓝 0)} := fun u ↦
    ⟨fun n ↦ (u n : ℝ) / ((n : ℝ) + 1), by
      rw [Nat.cofinite_eq_atTop]
      refine squeeze_zero_norm (a := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (u n).property.1, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (u n).property.2 (by positivity)⟩
  have hψ_cont : Continuous ψ := Continuous.subtype_mk
    (continuous_pi fun n ↦ (continuous_subtypeVal.comp (continuous_apply n)).div_const _) _
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    ext n
    have hn : (u n : ℝ) / ((n : ℝ) + 1) = (v n : ℝ) / ((n : ℝ) + 1) :=
      congrFun (congrArg Subtype.val huv) n
    exact (div_left_inj₀ (by positivity)).mp hn
  have hψ_emb : Topology.IsEmbedding ψ := (hψ_cont.isClosedEmbedding hψ_inj).isEmbedding
  exact EberleinCompactSpace.of_isEmbedding_zeroAtInfty_pointwise (hψ_emb.comp hj_emb)

/-- Every `EberleinCompactSpace` is sequentially compact (`SeqCompactSpace`). -/
theorem EberleinCompactSpace.seqCompactSpace {X : Type u} [TopologicalSpace X]
    [EberleinCompactSpace X] : SeqCompactSpace X := by
  obtain ⟨E, _, _, _, φ, hφ⟩ := EberleinCompactSpace.exists_banach_isEmbedding (X := X)
  let K : Set (WeakSpace ℝ E) := Set.range φ
  let K₀ : Set E := (toWeakSpace ℝ E) ⁻¹' K
  have himg : toWeakSpace ℝ E '' K₀ = K :=
    Set.image_preimage_eq K (toWeakSpace ℝ E).surjective
  have hK₀_cpt : IsCompact (toWeakSpace ℝ E '' K₀) := by
    rw [himg]
    exact isCompact_range hφ.continuous
  have hK_seq : IsSeqCompact K := himg ▸ TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK₀_cpt
  have : SeqCompactSpace ↥K := isSeqCompact_iff_seqCompactSpace.mp hK_seq
  let e : X ≃ₜ ↥K := hφ.toHomeomorph
  exact ⟨Set.image_univ_of_surjective e.symm.surjective ▸
    isSeqCompact_univ.image e.symm.continuous.seqContinuous⟩

end MetrizableAndSeqCompact

/-! ### 4. Positive and negative witnesses -/

section Witnesses

/-- Positive metrizable witness: the unit interval `[0, 1]` is an `EberleinCompactSpace`. -/
instance instEberleinCompactSpaceUnitInterval : EberleinCompactSpace unitInterval :=
  EberleinCompactSpace.of_metrizableSpace

/-- Positive non-metrizable, non-second-countable witness: the Alexandroff one-point
compactification `OnePoint (WithTopology ℝ ⊥)` of discrete $\mathbb{R}$ is an
`EberleinCompactSpace`, yet is neither metrizable nor second-countable. -/
theorem eberleinCompactSpace_onePoint_real :
    EberleinCompactSpace (OnePoint (WithTopology ℝ ⊥)) ∧
      ¬ MetrizableSpace (OnePoint (WithTopology ℝ ⊥)) ∧
      ¬ SecondCountableTopology (OnePoint (WithTopology ℝ ⊥)) := by
  have : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have hEb : EberleinCompactSpace (OnePoint (WithTopology ℝ ⊥)) := inferInstance
  have hNotSC : ¬ SecondCountableTopology (OnePoint (WithTopology ℝ ⊥)) := by
    intro hsc
    have hscR : SecondCountableTopology (WithTopology ℝ ⊥) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.secondCountableTopology
    have hsepR : SeparableSpace (WithTopology ℝ ⊥) := inferInstance
    have hcntR : Countable (WithTopology ℝ ⊥) := separableSpace_iff_countable.mp hsepR
    have hcnt : Countable ℝ :=
      Function.Injective.countable (WithTopology.toTopology_injective (⊥ : TopologicalSpace ℝ))
    exact not_countable hcnt
  have hNotMet : ¬ MetrizableSpace (OnePoint (WithTopology ℝ ⊥)) := by
    intro hmet
    let : MetricSpace (OnePoint (WithTopology ℝ ⊥)) :=
      TopologicalSpace.metrizableSpaceMetric (OnePoint (WithTopology ℝ ⊥))
    have : SecondCountableTopology (OnePoint (WithTopology ℝ ⊥)) :=
      EMetric.secondCountable_of_sigmaCompact (OnePoint (WithTopology ℝ ⊥))
    exact hNotSC this
  exact ⟨hEb, hNotMet, hNotSC⟩

/-- The Stone–Čech compactification `Ultrafilter ℕ` of discrete $\mathbb{N}$ is separable, i.e.,
$d(\mathrm{Ultrafilter}\,\mathbb{N}) \le \aleph_0$. -/
theorem topologicalDensity_ultrafilter_nat_le_aleph0 :
    topologicalDensity (Ultrafilter ℕ) ≤ Cardinal.aleph0 := by
  refine (topologicalDensity_le_card_of_dense denseRange_pure).trans ?_
  exact Cardinal.mk_range_le.trans_eq Cardinal.mk_nat

/-- The Stone–Čech compactification `Ultrafilter ℕ` of discrete $\mathbb{N}$ is not sequentially
compact. -/
theorem not_seqCompactSpace_ultrafilter_nat : ¬ SeqCompactSpace (Ultrafilter ℕ) := by
  intro hseq
  obtain ⟨b, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq (pure : ℕ → Ultrafilter ℕ)
  let E : Set ℕ := Set.range (fun k : ℕ ↦ φ (2 * k))
  let U : Set (Ultrafilter ℕ) := {v : Ultrafilter ℕ | E ∈ v}
  have hdisj : ∀ k : ℕ, φ (2 * k + 1) ∉ E := by
    rintro k ⟨j, hj⟩
    have heq := hφ.injective hj
    omega
  by_cases hb : b ∈ U
  · have hmem : U ∈ 𝓝 b := (ultrafilter_isOpen_basic E).mem_nhds hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim hmem)
    have hmemN : pure (φ (2 * N + 1)) ∈ U := hN (2 * N + 1) (by omega)
    exact hdisj N (by simpa [U] using hmemN)
  · have hmem : Uᶜ ∈ 𝓝 b := (ultrafilter_isClosed_basic E).isOpen_compl.mem_nhds hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim hmem)
    have hmemN : pure (φ (2 * N)) ∈ Uᶜ := hN (2 * N) (by omega)
    exact hmemN (show pure (φ (2 * N)) ∈ U from Set.mem_range_self N)

/-- The Stone–Čech compactification `Ultrafilter ℕ` of discrete $\mathbb{N}$ has uncountable
topological weight: $\aleph_0 < w(\mathrm{Ultrafilter}\,\mathbb{N})$. -/
theorem aleph0_lt_topologicalWeight_ultrafilter_nat :
    Cardinal.aleph0 < topologicalWeight (Ultrafilter ℕ) := by
  rw [← not_le, ← secondCountableTopology_iff_topologicalWeight_le_aleph0]
  intro hsc
  exact not_seqCompactSpace_ultrafilter_nat inferInstance

/-- Negative witness: `Ultrafilter ℕ` is a compact Hausdorff space that is not an
`EberleinCompactSpace` (since every Eberlein compact space is sequentially compact, whereas
`Ultrafilter ℕ` is not). -/
theorem not_eberleinCompactSpace_ultrafilter_nat : ¬ EberleinCompactSpace (Ultrafilter ℕ) := by
  intro heb
  exact not_seqCompactSpace_ultrafilter_nat EberleinCompactSpace.seqCompactSpace

end Witnesses

end TopologicalSpace
