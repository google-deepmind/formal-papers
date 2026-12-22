module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Jackson's Subbasis Theorem, Indexed Target Products, and Compact-Covering Pullbacks

This module develops Jackson's subbasis theorem for the compact-open topology on `C(X, Y)`, the
exponential homeomorphism `C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i)` for arbitrary indexed target products
over locally compact or regular domains, permanence properties of compact-covering maps (including
surjective Bourbaki-proper maps and the Bourbaki–Michael theorem for surjective continuous open
maps from weakly locally compact spaces onto Hausdorff spaces), and Engelking's characterization of
compact-covering maps into Tychonoff targets via topological embeddings and topology-inducing
precomposition maps on function spaces.

## Main declarations

* `PaperLib.Topology.IsCompactCoveringMap`: compact-covering maps `φ : X → Y` sending compact
  subsets of `X` onto every compact subset of `Y`, with
  `PaperLib.Topology.isCompactCoveringMap_def`, `PaperLib.Topology.isCompactCoveringMap_iff`,
  `PaperLib.Topology.IsCompactCoveringMap.surjective`,
  `PaperLib.Topology.IsCompactCoveringMap.id`, `PaperLib.Homeomorph.isCompactCoveringMap`,
  `PaperLib.Topology.IsCompactCoveringMap.comp`,
  `PaperLib.IsProperMap.isCompactCoveringMap_of_surjective`, and the Bourbaki–Michael theorem
  `PaperLib.IsOpenMap.isCompactCoveringMap`.
* `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_of_subbasis_of_compact_family`,
  `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_of_subbasis`,
  `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_of_subbasis_of_locallyCompactSpace`,
  `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_of_subbasis_of_regularSpace`: Jackson's
  subbasis theorem generating `ContinuousMap.compactOpen` from subbasic open sets of `Y` along a
  local compact-neighborhood family or over any locally compact or regular domain `X`.
* `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_strictBounds`,
  `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_strictBounds_of_locallyCompactSpace`,
  `PaperLib.ContinuousMap.compactOpen_eq_generateFrom_strictBounds_of_regularSpace`: order-topology
  specialization generating `ContinuousMap.compactOpen` from strict compact upper- and lower-bound
  sets `{f : C(X, Y) | ∀ x ∈ K, f x < b}` and `{f : C(X, Y) | ∀ x ∈ K, a < f x}`.
* `PaperLib.ContinuousMap.piProjEquiv`, `PaperLib.ContinuousMap.continuous_piProjEquiv`,
  `PaperLib.ContinuousMap.continuous_piEquiv_symm`: unconditional coordinate-projection bijection
  `C(X, ∀ i, Y i) ≃ ∀ i, C(X, Y i)` and its unconditional continuity.
* `PaperLib.Homeomorph.continuousMapPiOfOr`, `PaperLib.Homeomorph.continuousMapPi`,
  `PaperLib.Homeomorph.continuousMapPiOfLocallyCompact`: indexed target-product exponential
  homeomorphism `C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i)` over locally compact or regular domains `X`.
* `PaperLib.ContinuousMap.compRightContinuousMap_injective_of_denseRange`,
  `PaperLib.ContinuousMap.isEmbedding_compRightContinuousMap_of_isCompactCoveringMap`,
  `PaperLib.ContinuousMap.range_compRightContinuousMap_of_isQuotientMap`,
  `PaperLib.ContinuousMap.isClosed_range_compRightContinuousMap_of_isQuotientMap`,
  `PaperLib.ContinuousMap.isClosedEmbedding_compRightContinuousMap`: injectivity, embedding,
  fiber-constant range formula, and closed embedding of precomposition
  `compRightContinuousMap Z φ`.
* `PaperLib.ContinuousMap.isCompactCoveringMap_tfae`,
  `PaperLib.ContinuousMap.isCompactCoveringMap_iff_forall_isEmbedding_compRight`,
  `PaperLib.ContinuousMap.isCompactCoveringMap_iff_isInducing_compRight_real`: Engelking's three-way
  characterization of compact-covering maps into Tychonoff spaces `Y`.
* `PaperLib.Topology.isCompactCoveringMap_id_real`, `PaperLib.ContinuousMap.discreteToReal`,
  `PaperLib.Topology.not_isCompactCoveringMap_discreteToReal`,
  `PaperLib.ContinuousMap.not_isInducing_compRight_discreteToReal`,
  `PaperLib.Topology.exists_nontrivial_isCompactCoveringMap`,
  `PaperLib.Topology.exists_nontrivial_continuous_bijective_not_isCompactCoveringMap`: nontrivial
  positive and negative witnesses on `ℝ`.
-/

public section

open Filter Function Set TopologicalSpace Topology

universe u v

namespace PaperLib

/-! ### 1. Compact-Covering Maps and Permanence Properties -/

namespace Topology

section CompactCoveringBasic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `φ : X → Y` between topological spaces is *compact-covering* if every compact subset
`K ⊆ Y` is the image `φ '' L` of some compact subset `L ⊆ X`. -/
@[expose]
def IsCompactCoveringMap (φ : X → Y) : Prop :=
  ∀ ⦃K : Set Y⦄, IsCompact K → ∃ L : Set X, IsCompact L ∧ φ '' L = K

theorem isCompactCoveringMap_def (φ : X → Y) :
    IsCompactCoveringMap φ = ∀ ⦃K : Set Y⦄, IsCompact K → ∃ L : Set X, IsCompact L ∧ φ '' L = K :=
  rfl

@[grind =]
theorem isCompactCoveringMap_iff {φ : X → Y} :
    IsCompactCoveringMap φ ↔ ∀ ⦃K : Set Y⦄, IsCompact K → ∃ L : Set X, IsCompact L ∧ φ '' L = K :=
  Iff.rfl

/-- Every compact-covering map is surjective. -/
theorem IsCompactCoveringMap.surjective {φ : X → Y} (hφ : IsCompactCoveringMap φ) :
    Function.Surjective φ := by
  intro y
  obtain ⟨L, _, hL⟩ := hφ (isCompact_singleton (x := y))
  obtain ⟨x, _, hx⟩ : ∃ x ∈ L, φ x = y := by
    rw [← mem_image, hL]
    exact mem_singleton y
  exact ⟨x, hx⟩

/-- The identity map on any topological space is compact-covering. -/
@[simp]
theorem IsCompactCoveringMap.id : IsCompactCoveringMap (id : X → X) :=
  fun K hK ↦ ⟨K, hK, image_id K⟩

/-- Compact-covering maps are closed under composition. -/
theorem IsCompactCoveringMap.comp {ψ : Y → Z} {φ : X → Y}
    (hψ : IsCompactCoveringMap ψ) (hφ : IsCompactCoveringMap φ) :
    IsCompactCoveringMap (ψ ∘ φ) := by
  intro K hK
  obtain ⟨M, hMc, rfl⟩ := hψ hK
  obtain ⟨L, hLc, rfl⟩ := hφ hMc
  exact ⟨L, hLc, image_comp ψ φ L⟩

end CompactCoveringBasic

end Topology

section CompactCoveringPermanence

open PaperLib.Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every homeomorphism is compact-covering. -/
theorem Homeomorph.isCompactCoveringMap (e : X ≃ₜ Y) : IsCompactCoveringMap e := by
  intro K hK
  refine ⟨e.symm '' K, hK.image e.symm.continuous, ?_⟩
  rw [← image_comp, e.self_comp_symm, image_id]

/-- Postcomposing by a homeomorphism preserves and reflects `IsCompactCoveringMap`. -/
@[simp]
theorem Homeomorph.isCompactCoveringMap_comp_iff (e : Y ≃ₜ Z) {φ : X → Y} :
    IsCompactCoveringMap (e ∘ φ) ↔ IsCompactCoveringMap φ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (Homeomorph.isCompactCoveringMap e.symm).comp h,
    (Homeomorph.isCompactCoveringMap e).comp⟩

/-- Precomposing by a homeomorphism preserves and reflects `IsCompactCoveringMap`. -/
@[simp]
theorem Homeomorph.comp_isCompactCoveringMap_iff (e : X ≃ₜ Y) {ψ : Y → Z} :
    IsCompactCoveringMap (ψ ∘ e) ↔ IsCompactCoveringMap ψ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp (Homeomorph.isCompactCoveringMap e.symm),
    fun h ↦ h.comp (Homeomorph.isCompactCoveringMap e)⟩

/-- Every surjective Bourbaki-proper map is compact-covering. -/
theorem IsProperMap.isCompactCoveringMap_of_surjective {φ : X → Y}
    (hprop : IsProperMap φ) (hsurj : Function.Surjective φ) :
    IsCompactCoveringMap φ :=
  fun K hK ↦ ⟨φ ⁻¹' K, hprop.isCompact_preimage hK, image_preimage_eq K hsurj⟩

/-- **Bourbaki–Michael theorem**: every surjective continuous open map from a weakly locally
compact space onto a Hausdorff space is compact-covering. -/
theorem IsOpenMap.isCompactCoveringMap [WeaklyLocallyCompactSpace X] [T2Space Y] {φ : X → Y}
    (hcont : Continuous φ) (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ) :
    IsCompactCoveringMap φ := by
  intro K hK
  choose M hMc hMnhds using fun x : X ↦ exists_compact_mem_nhds x
  have hcov : K ⊆ ⋃ x : X, φ '' interior (M x) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hMnhds x), rfl⟩
  obtain ⟨F, hFK⟩ :=
    hK.elim_finite_subcover (fun x : X ↦ φ '' interior (M x)) (fun _ ↦ hopen _ isOpen_interior) hcov
  refine ⟨(⋃ x ∈ F, M x) ∩ φ ⁻¹' K,
    (F.isCompact_biUnion fun x _ ↦ hMc x).inter_right (hK.isClosed.preimage hcont), ?_⟩
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, ⟨_, hxK⟩, rfl⟩
    exact hxK
  · obtain ⟨x, hxF, z, hzM, rfl⟩ := mem_iUnion₂.mp (hFK hy)
    exact ⟨z, ⟨mem_biUnion hxF (interior_subset hzM), hy⟩, rfl⟩

end CompactCoveringPermanence

/-! ### 2. Jackson's Subbasis Theorem and Order-Topology Specialization -/

namespace ContinuousMap

open _root_.ContinuousMap

section JacksonSubbasis

variable {X Y : Type*} [TopologicalSpace X] [tY : TopologicalSpace Y]

/-- Local compact-neighborhood refinement when `X` is either locally compact or regular: for every
compact `K ⊆ X`, `x : X`, and `W ∈ 𝓝 x`, there exists a compact `L ⊆ W` with `K ∩ L ∈ 𝓝[K] x`. -/
private lemma exists_isCompact_subset_and_inter_mem_nhdsWithin
    (hX : LocallyCompactSpace X ∨ RegularSpace X) {K : Set X} (hK : IsCompact K) {x : X}
    {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ W ∧ K ∩ L ∈ 𝓝[K] x := by
  rcases hX with hLC | hReg
  · obtain ⟨L, hLnhds, hLW, hLc⟩ := local_compact_nhds hW
    exact ⟨L, hLc, hLW, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hLnhds)⟩
  · obtain ⟨C, hCnhds, hCclosed, hCW⟩ := exists_mem_nhds_isClosed_subset hW
    refine ⟨K ∩ C, hK.inter_right hCclosed, inter_subset_right.trans hCW, ?_⟩
    rw [← inter_assoc, inter_self]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hCnhds)

/-- **Jackson's subbasis theorem (compact-family form)**: if `𝓚` is a family of compact subsets of
`X` such that for every compact `K ⊆ X`, `x ∈ K`, and `W ∈ 𝓝 x` there exists `L ∈ 𝓚` with
`L ⊆ W` and `K ∩ L ∈ 𝓝[K] x`, and if `𝒮` generates the topology of `Y`, then
`ContinuousMap.compactOpen` on `C(X, Y)` is generated by `{f : C(X, Y) | MapsTo f L S}` for
`L ∈ 𝓚` and `S ∈ 𝒮`. -/
theorem compactOpen_eq_generateFrom_of_subbasis_of_compact_family {𝓚 : Set (Set X)}
    {𝒮 : Set (Set Y)} (h𝓚_comp : ∀ L ∈ 𝓚, IsCompact L)
    (h𝓚_nhds : ∀ ⦃K : Set X⦄, IsCompact K → ∀ x ∈ K, ∀ W ∈ 𝓝 x,
      ∃ L ∈ 𝓚, L ⊆ W ∧ K ∩ L ∈ 𝓝[K] x)
    (h𝒮 : tY = generateFrom 𝒮) :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom (Set.image2 (fun L S ↦ {f : C(X, Y) | MapsTo f L S}) 𝓚 𝒮) := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom <| forall_mem_image2.2 fun L hL S hS ↦ ?_
    have hSo : IsOpen S := by
      rw [h𝒮]
      exact isOpen_generateFrom_of_mem hS
    exact isOpen_setOfPred_mapsTo (h𝓚_comp L hL) hSo
  · rw [compactOpen_eq]
    refine le_generateFrom <| forall_mem_image2.2 fun K hK U hU ↦ ?_
    let : TopologicalSpace C(X, Y) :=
      generateFrom (Set.image2 (fun L S ↦ {f : C(X, Y) | MapsTo f L S}) 𝓚 𝒮)
    rw [isOpen_iff_forall_mem_open]
    intro f (hf : MapsTo f K U)
    have hbasis := isTopologicalBasis_of_subbasis h𝒮
    have hpoint : ∀ x ∈ K, ∃ F : Set (Set Y), F.Finite ∧ F ⊆ 𝒮 ∧ f x ∈ ⋂₀ F ∧ ⋂₀ F ⊆ U := by
      intro x hx
      obtain ⟨_, ⟨F, ⟨hFf, hF𝒮⟩, rfl⟩, hfxF, hFU⟩ := hbasis.isOpen_iff.mp hU (f x) (hf hx)
      exact ⟨F, hFf, hF𝒮, hfxF, hFU⟩
    choose! F hFf hF𝒮 hfxF hFU using hpoint
    have hL_ex : ∀ x ∈ K, ∃ L ∈ 𝓚, L ⊆ f ⁻¹' (⋂₀ F x) ∧ K ∩ L ∈ 𝓝[K] x := by
      intro x hx
      have hFo : IsOpen (⋂₀ F x) := (hFf x hx).isOpen_sInter fun S hS ↦ by
        rw [h𝒮]
        exact isOpen_generateFrom_of_mem (hF𝒮 x hx hS)
      have hW : f ⁻¹' (⋂₀ F x) ∈ 𝓝 x :=
        f.continuous.continuousAt.preimage_mem_nhds (hFo.mem_nhds (hfxF x hx))
      exact h𝓚_nhds hK x hx _ hW
    choose! L hL𝓚 hLf hLnhds using hL_ex
    have hK' : IsCompact (univ : Set K) := isCompact_iff_isCompact_univ.mp hK
    have hsub_nhds : ∀ x : K, ((↑) : K → X) ⁻¹' L x ∈ 𝓝 x := by
      intro x
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact mem_comap.mpr ⟨K ∩ L x, hLnhds x x.property, fun _ hy ↦ hy.2⟩
    obtain ⟨A, _, hAK⟩ :=
      hK'.elim_nhds_subcover (fun x : K ↦ ((↑) : K → X) ⁻¹' L x) (fun x _ ↦ hsub_nhds x)
    refine ⟨⋂ x ∈ (A : Set K), ⋂ S ∈ F x.val, {g : C(X, Y) | MapsTo g (L x.val) S}, ?_, ?_, ?_⟩
    · intro g hg y hyK
      obtain ⟨x, hxA, hyL⟩ := mem_iUnion₂.mp (hAK (mem_univ (⟨y, hyK⟩ : K)))
      apply hFU x.val x.property
      intro S hS
      exact mem_iInter₂.mp (mem_iInter₂.mp hg x hxA) S hS hyL
    · exact A.finite_toSet.isOpen_biInter fun x _ ↦
        (hFf x.val x.property).isOpen_biInter fun S hS ↦
          isOpen_generateFrom_of_mem (mem_image2_of_mem (hL𝓚 x.val x.property)
            (hF𝒮 x.val x.property hS))
    · refine mem_iInter₂.mpr fun x _ ↦ mem_iInter₂.mpr fun S hS y hyL ↦ ?_
      exact hLf x.val x.property hyL S hS

/-- **Jackson's subbasis theorem**: when `X` is either locally compact or regular and `𝒮`
generates the topology of `Y`, the sets `{f : C(X, Y) | MapsTo f K S}` for `K` compact in `X` and
`S ∈ 𝒮` generate `ContinuousMap.compactOpen` on `C(X, Y)`. -/
theorem compactOpen_eq_generateFrom_of_subbasis (hX : LocallyCompactSpace X ∨ RegularSpace X)
    {𝒮 : Set (Set Y)} (h𝒮 : tY = generateFrom 𝒮) :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom (Set.image2 (fun K S ↦ {f : C(X, Y) | MapsTo f K S}) {K | IsCompact K} 𝒮) :=
  compactOpen_eq_generateFrom_of_subbasis_of_compact_family (fun _ hL ↦ hL)
    (fun _ hK _ _ _ hW ↦ exists_isCompact_subset_and_inter_mem_nhdsWithin hX hK hW) h𝒮

/-- Jackson's subbasis theorem over a locally compact domain `X`. -/
theorem compactOpen_eq_generateFrom_of_subbasis_of_locallyCompactSpace [LocallyCompactSpace X]
    {𝒮 : Set (Set Y)} (h𝒮 : tY = generateFrom 𝒮) :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom (Set.image2 (fun K S ↦ {f : C(X, Y) | MapsTo f K S}) {K | IsCompact K} 𝒮) :=
  compactOpen_eq_generateFrom_of_subbasis (Or.inl inferInstance) h𝒮

/-- Jackson's subbasis theorem over a regular domain `X`. -/
theorem compactOpen_eq_generateFrom_of_subbasis_of_regularSpace [RegularSpace X]
    {𝒮 : Set (Set Y)} (h𝒮 : tY = generateFrom 𝒮) :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom (Set.image2 (fun K S ↦ {f : C(X, Y) | MapsTo f K S}) {K | IsCompact K} 𝒮) :=
  compactOpen_eq_generateFrom_of_subbasis (Or.inr inferInstance) h𝒮

end JacksonSubbasis

section OrderSubbasis

/-- Over a domain `X` that is either locally compact or regular and a preordered target `Y`
carrying the order topology, the strict compact upper- and lower-bound sets
`{f : C(X, Y) | ∀ x ∈ K, f x < b}` and `{f : C(X, Y) | ∀ x ∈ K, a < f x}` (`K` compact) generate
`ContinuousMap.compactOpen` on `C(X, Y)`. -/
theorem compactOpen_eq_generateFrom_strictBounds_of_preorder {X Y : Type*} [TopologicalSpace X]
    [tY : TopologicalSpace Y] [Preorder Y] [OrderTopology Y]
    (hX : LocallyCompactSpace X ∨ RegularSpace X) :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom
        ({W : Set C(X, Y) |
            ∃ (K : Set X) (b : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, f x < b}} ∪
          {W : Set C(X, Y) |
            ∃ (K : Set X) (a : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, a < f x}}) := by
  have h𝒮 : tY = generateFrom ({S : Set Y | ∃ b : Y, S = Iio b} ∪
      {S : Set Y | ∃ a : Y, S = Ioi a}) := by
    rw [OrderTopology.topology_eq_generate_intervals (α := Y), Preorder.topology]
    congr 1
    ext S
    simp only [mem_union, mem_ofPred_eq]
    exact ⟨fun ⟨a, ha⟩ ↦ ha.elim (fun h ↦ Or.inr ⟨a, h⟩) (fun h ↦ Or.inl ⟨a, h⟩),
      fun h ↦ h.elim (fun ⟨b, hb⟩ ↦ ⟨b, Or.inr hb⟩) (fun ⟨a, ha⟩ ↦ ⟨a, Or.inl ha⟩)⟩
  rw [compactOpen_eq_generateFrom_of_subbasis hX h𝒮]
  congr 1
  ext W
  simp only [mem_image2, mem_union, mem_ofPred_eq, MapsTo]
  constructor
  · rintro ⟨K, hK, S, (⟨b, rfl⟩ | ⟨a, rfl⟩), rfl⟩
    · exact Or.inl ⟨K, b, hK, rfl⟩
    · exact Or.inr ⟨K, a, hK, rfl⟩
  · rintro (⟨K, b, hK, rfl⟩ | ⟨K, a, hK, rfl⟩)
    · exact ⟨K, hK, Iio b, Or.inl ⟨b, rfl⟩, rfl⟩
    · exact ⟨K, hK, Ioi a, Or.inr ⟨a, rfl⟩, rfl⟩

/-- Order-topology specialization of Jackson's subbasis theorem: when `X` is either locally compact
or regular and `Y` is a linearly ordered space carrying the order topology, the strict compact
upper- and lower-bound sets `{f : C(X, Y) | ∀ x ∈ K, f x < b}` and
`{f : C(X, Y) | ∀ x ∈ K, a < f x}` (`K` compact) form a subbasis for `ContinuousMap.compactOpen`. -/
theorem compactOpen_eq_generateFrom_strictBounds {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LinearOrder Y] [OrderTopology Y]
    (hX : LocallyCompactSpace X ∨ RegularSpace X) :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom
        ({W : Set C(X, Y) |
            ∃ (K : Set X) (b : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, f x < b}} ∪
          {W : Set C(X, Y) |
            ∃ (K : Set X) (a : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, a < f x}}) :=
  compactOpen_eq_generateFrom_strictBounds_of_preorder hX

/-- Order-topology strict-bound subbasis for `ContinuousMap.compactOpen` over a locally compact
domain `X`. -/
theorem compactOpen_eq_generateFrom_strictBounds_of_locallyCompactSpace {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y] [LinearOrder Y]
    [OrderTopology Y] :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom
        ({W : Set C(X, Y) |
            ∃ (K : Set X) (b : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, f x < b}} ∪
          {W : Set C(X, Y) |
            ∃ (K : Set X) (a : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, a < f x}}) :=
  compactOpen_eq_generateFrom_strictBounds (Or.inl inferInstance)

/-- Order-topology strict-bound subbasis for `ContinuousMap.compactOpen` over a regular domain
`X`. -/
theorem compactOpen_eq_generateFrom_strictBounds_of_regularSpace {X Y : Type*}
    [TopologicalSpace X] [RegularSpace X] [TopologicalSpace Y] [LinearOrder Y] [OrderTopology Y] :
    (compactOpen : TopologicalSpace C(X, Y)) =
      generateFrom
        ({W : Set C(X, Y) |
            ∃ (K : Set X) (b : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, f x < b}} ∪
          {W : Set C(X, Y) |
            ∃ (K : Set X) (a : Y), IsCompact K ∧ W = {f : C(X, Y) | ∀ x ∈ K, a < f x}}) :=
  compactOpen_eq_generateFrom_strictBounds (Or.inr inferInstance)

end OrderSubbasis

/-! ### 3. Indexed Target-Product Exponential Homeomorphism -/

section PiExponential

variable {ι X : Type*} {Y : ι → Type*} [TopologicalSpace X] [tY : ∀ i, TopologicalSpace (Y i)]

/-- Explicit coordinate-projection bijection `C(X, ∀ i, Y i) ≃ ∀ i, C(X, Y i)` sending `f` to
`fun i ↦ (eval i).comp f`, symmetric to Mathlib's `ContinuousMap.piEquiv`. -/
@[expose]
def piProjEquiv : C(X, ∀ i, Y i) ≃ ∀ i, C(X, Y i) :=
  (piEquiv X Y).symm

theorem piProjEquiv_def :
    (piProjEquiv : C(X, ∀ i, Y i) ≃ ∀ i, C(X, Y i)) = (piEquiv X Y).symm :=
  rfl

@[simp, grind =]
theorem piProjEquiv_apply (f : C(X, ∀ i, Y i)) (i : ι) :
    piProjEquiv f i = (eval i).comp f :=
  rfl

@[simp, grind =]
theorem piProjEquiv_symm_apply (f : ∀ i, C(X, Y i)) :
    piProjEquiv.symm f = pi f :=
  rfl

/-- Coordinate projection `(piEquiv X Y).symm : C(X, ∀ i, Y i) → ∀ i, C(X, Y i)` is unconditionally
continuous for arbitrary topological spaces `X` and `Y i`. -/
theorem continuous_piEquiv_symm :
    Continuous ((piEquiv X Y).symm : C(X, ∀ i, Y i) → ∀ i, C(X, Y i)) :=
  continuous_pi fun i ↦ continuous_postcomp (eval i)

/-- Coordinate projection `piProjEquiv : C(X, ∀ i, Y i) → ∀ i, C(X, Y i)` is unconditionally
continuous for arbitrary topological spaces `X` and `Y i`. -/
theorem continuous_piProjEquiv :
    Continuous (piProjEquiv : C(X, ∀ i, Y i) → ∀ i, C(X, Y i)) :=
  continuous_piEquiv_symm

/-- Subbasis presentation of the product topology on `∀ i, Y i` by single-coordinate preimages of
open sets. -/
private lemma pi_topologicalSpace_eq_generateFrom_eval :
    (Pi.topologicalSpace : TopologicalSpace (∀ i, Y i)) =
      generateFrom {S : Set (∀ i, Y i) |
        ∃ (i : ι) (U : Set (Y i)), IsOpen U ∧ S = Function.eval i ⁻¹' U} := by
  rw [Pi.topologicalSpace]
  have h1 : (⨅ i, TopologicalSpace.induced (Function.eval i) (tY i)) =
      ⨅ i, generateFrom (preimage (Function.eval i) '' {U : Set (Y i) | IsOpen U}) := by
    congr 1
    funext i
    rw [← induced_generateFrom_eq, generateFrom_setOfPred_isOpen]
  rw [h1, ← generateFrom_iUnion]
  congr 1
  ext S
  simp [eq_comm]

/-- Tupling `piEquiv X Y : (∀ i, C(X, Y i)) → C(X, ∀ i, Y i)` is continuous whenever `X` is either
locally compact or regular, proved via Jackson's subbasis theorem. -/
theorem continuous_piEquiv_of_or (hX : LocallyCompactSpace X ∨ RegularSpace X) :
    Continuous (piEquiv X Y : (∀ i, C(X, Y i)) → C(X, ∀ i, Y i)) := by
  have hco := compactOpen_eq_generateFrom_of_subbasis (X := X) (Y := ∀ i, Y i) hX
    (pi_topologicalSpace_eq_generateFrom_eval (Y := Y))
  rw [continuous_def]
  intro W hW
  rw [hco] at hW
  induction hW with
  | basic W hW_mem =>
    obtain ⟨K, hK, _, ⟨i, U, hUo, rfl⟩, rfl⟩ := mem_image2.mp hW_mem
    have heq : piEquiv X Y ⁻¹' {f : C(X, ∀ j, Y j) | MapsTo f K (Function.eval i ⁻¹' U)} =
        Function.eval i ⁻¹' {g : C(X, Y i) | MapsTo g K U} := by
      ext g
      simp [MapsTo]
    rw [heq]
    exact (isOpen_setOfPred_mapsTo hK hUo).preimage (continuous_apply i)
  | univ => exact isOpen_univ
  | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sUnion S _ ih =>
    rw [preimage_sUnion]
    exact isOpen_biUnion fun t ht ↦ ih t ht

/-- Tupling `piEquiv X Y : (∀ i, C(X, Y i)) → C(X, ∀ i, Y i)` is continuous over a regular domain
`X`. -/
theorem continuous_piEquiv [RegularSpace X] :
    Continuous (piEquiv X Y : (∀ i, C(X, Y i)) → C(X, ∀ i, Y i)) :=
  continuous_piEquiv_of_or (Or.inr inferInstance)

/-- Tupling `piEquiv X Y : (∀ i, C(X, Y i)) → C(X, ∀ i, Y i)` is continuous over a locally compact
domain `X`. -/
theorem continuous_piEquiv_of_locallyCompactSpace [LocallyCompactSpace X] :
    Continuous (piEquiv X Y : (∀ i, C(X, Y i)) → C(X, ∀ i, Y i)) :=
  continuous_piEquiv_of_or (Or.inl inferInstance)

end PiExponential

end ContinuousMap

namespace Homeomorph

section PiExponential

variable {ι X : Type*} {Y : ι → Type*} [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]

/-- Indexed target-product exponential homeomorphism `C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i)` when `X`
is either locally compact or regular. -/
@[expose]
def continuousMapPiOfOr (hX : LocallyCompactSpace X ∨ RegularSpace X) :
    C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i) where
  toEquiv := ContinuousMap.piProjEquiv
  continuous_toFun := ContinuousMap.continuous_piProjEquiv
  continuous_invFun := ContinuousMap.continuous_piEquiv_of_or hX

theorem continuousMapPiOfOr_def (hX : LocallyCompactSpace X ∨ RegularSpace X)
    (f : C(X, ∀ i, Y i)) (i : ι) :
    continuousMapPiOfOr hX f i = (_root_.ContinuousMap.eval i).comp f :=
  rfl

@[simp, grind =]
theorem continuousMapPiOfOr_apply (hX : LocallyCompactSpace X ∨ RegularSpace X)
    (f : C(X, ∀ i, Y i)) (i : ι) (x : X) :
    continuousMapPiOfOr hX f i x = f x i :=
  rfl

@[simp, grind =]
theorem continuousMapPiOfOr_symm_apply (hX : LocallyCompactSpace X ∨ RegularSpace X)
    (f : ∀ i, C(X, Y i)) (x : X) (i : ι) :
    (continuousMapPiOfOr hX).symm f x i = f i x :=
  rfl

/-- Indexed target-product exponential homeomorphism `C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i)` over a
regular domain `X`. -/
@[expose]
def continuousMapPi [RegularSpace X] : C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i) :=
  continuousMapPiOfOr (Or.inr inferInstance)

theorem continuousMapPi_def [RegularSpace X] (f : C(X, ∀ i, Y i)) (i : ι) :
    continuousMapPi f i = (_root_.ContinuousMap.eval i).comp f :=
  rfl

@[simp, grind =]
theorem continuousMapPi_apply [RegularSpace X] (f : C(X, ∀ i, Y i)) (i : ι) (x : X) :
    continuousMapPi f i x = f x i :=
  rfl

@[simp, grind =]
theorem continuousMapPi_symm_apply [RegularSpace X] (f : ∀ i, C(X, Y i)) (x : X) (i : ι) :
    continuousMapPi.symm f x i = f i x :=
  rfl

/-- Indexed target-product exponential homeomorphism `C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i)` over a
locally compact domain `X`. -/
@[expose]
def continuousMapPiOfLocallyCompact [LocallyCompactSpace X] :
    C(X, ∀ i, Y i) ≃ₜ ∀ i, C(X, Y i) :=
  continuousMapPiOfOr (Or.inl inferInstance)

theorem continuousMapPiOfLocallyCompact_def [LocallyCompactSpace X] (f : C(X, ∀ i, Y i)) (i : ι) :
    continuousMapPiOfLocallyCompact f i = (_root_.ContinuousMap.eval i).comp f :=
  rfl

@[simp, grind =]
theorem continuousMapPiOfLocallyCompact_apply [LocallyCompactSpace X] (f : C(X, ∀ i, Y i))
    (i : ι) (x : X) :
    continuousMapPiOfLocallyCompact f i x = f x i :=
  rfl

@[simp, grind =]
theorem continuousMapPiOfLocallyCompact_symm_apply [LocallyCompactSpace X]
    (f : ∀ i, C(X, Y i)) (x : X) (i : ι) :
    continuousMapPiOfLocallyCompact.symm f x i = f i x :=
  rfl

end PiExponential

end Homeomorph

/-! ### 4. Precomposition Embeddings and Engelking's Characterization -/

namespace ContinuousMap

open _root_.ContinuousMap PaperLib.Topology

section PrecompEmbedding

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- If `φ : C(X, Y)` has dense range and `Z` is Hausdorff, precomposition
`compRightContinuousMap Z φ : C(Y, Z) → C(X, Z)` is injective. -/
theorem compRightContinuousMap_injective_of_denseRange [T2Space Z] {φ : C(X, Y)}
    (hφ : DenseRange φ) :
    Function.Injective (compRightContinuousMap Z φ) := by
  intro g₁ g₂ h
  ext y
  exact (isClosed_eq g₁.continuous g₂.continuous).closure_subset_iff.mpr
    (by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x) (hφ y)

/-- If `φ : C(X, Y)` is compact-covering, precomposition
`compRightContinuousMap Z φ : C(Y, Z) → C(X, Z)` is a topological embedding for every topological
space `Z`. -/
theorem isEmbedding_compRightContinuousMap_of_isCompactCoveringMap {φ : C(X, Y)}
    (hφ : IsCompactCoveringMap φ) :
    IsEmbedding (compRightContinuousMap Z φ) := by
  refine ⟨⟨?_⟩, ?_⟩
  · refine le_antisymm (compRightContinuousMap Z φ).continuous.le_induced ?_
    refine le_generateFrom <| forall_mem_image2.2 fun K hK U hU ↦ ?_
    obtain ⟨L, hLc, hL_eq⟩ := hφ hK
    refine ⟨{h : C(X, Z) | MapsTo h L U}, isOpen_setOfPred_mapsTo hLc hU, ?_⟩
    ext g
    simp [← hL_eq, mapsTo_image_iff]
  · intro g₁ g₂ h
    ext y
    obtain ⟨x, rfl⟩ := hφ.surjective y
    exact DFunLike.congr_fun h x

/-- For any quotient map `φ : C(X, Y)`, the image of `compRightContinuousMap Z φ` consists precisely
of the continuous maps `h : C(X, Z)` that are constant on the fibers of `φ`. -/
theorem range_compRightContinuousMap_of_isQuotientMap {φ : C(X, Y)} (hq : IsQuotientMap φ) :
    range (compRightContinuousMap Z φ) =
      {h : C(X, Z) | ∀ x₁ x₂ : X, φ x₁ = φ x₂ → h x₁ = h x₂} := by
  refine Subset.antisymm ?_ fun h hh ↦ ?_
  · rintro _ ⟨g, rfl⟩ x₁ x₂ hφx
    exact congrArg g hφx
  · choose s hs using hq.surjective
    let g : Y → Z := fun y ↦ h (s y)
    have hg_comp : g ∘ φ = h := by
      ext x
      exact hh (s (φ x)) x (hs (φ x))
    have hg_cont : Continuous g := hq.continuous_iff.mpr (hg_comp.symm ▸ h.continuous)
    exact ⟨⟨g, hg_cont⟩, _root_.ContinuousMap.ext (congrFun hg_comp)⟩

/-- When `φ : C(X, Y)` is a quotient map and `Z` is Hausdorff, the range of
`compRightContinuousMap Z φ` is closed in `C(X, Z)`. -/
theorem isClosed_range_compRightContinuousMap_of_isQuotientMap [T2Space Z] {φ : C(X, Y)}
    (hq : IsQuotientMap φ) :
    IsClosed (range (compRightContinuousMap Z φ)) := by
  rw [range_compRightContinuousMap_of_isQuotientMap hq]
  have heq : {h : C(X, Z) | ∀ x₁ x₂ : X, φ x₁ = φ x₂ → h x₁ = h x₂} =
      ⋂ (x₁ : X) (x₂ : X) (_ : φ x₁ = φ x₂), {h : C(X, Z) | h x₁ = h x₂} := by
    ext h
    simp
  rw [heq]
  exact isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval_const x₁) (continuous_eval_const x₂)

/-- When `φ : C(X, Y)` is both compact-covering and a quotient map and `Z` is Hausdorff,
`compRightContinuousMap Z φ : C(Y, Z) → C(X, Z)` is a closed embedding. -/
theorem isClosedEmbedding_compRightContinuousMap [T2Space Z] {φ : C(X, Y)}
    (hφ : IsCompactCoveringMap φ) (hq : IsQuotientMap φ) :
    IsClosedEmbedding (compRightContinuousMap Z φ) :=
  ⟨isEmbedding_compRightContinuousMap_of_isCompactCoveringMap hφ,
    isClosed_range_compRightContinuousMap_of_isQuotientMap hq⟩

end PrecompEmbedding

section EngelkingCharacterization

/-- Converse direction of Engelking's theorem: if `Y` is Tychonoff (`T₃.₅`) and precomposition
`compRightContinuousMap ℝ φ : C(Y, ℝ) → C(X, ℝ)` is topology-inducing, then `φ : C(X, Y)` is
compact-covering. -/
theorem isCompactCoveringMap_of_isInducing_compRight_real {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space Y] {φ : C(X, Y)}
    (h : IsInducing (compRightContinuousMap ℝ φ)) :
    IsCompactCoveringMap φ := by
  intro K hK
  let f₀ : C(Y, ℝ) := _root_.ContinuousMap.const Y 0
  let W : Set C(Y, ℝ) := {g : C(Y, ℝ) | MapsTo g K (Ioo (-1 : ℝ) 1)}
  have hW_nhds : W ∈ 𝓝 f₀ :=
    (isOpen_setOfPred_mapsTo hK isOpen_Ioo).mem_nhds
      (fun _ _ ↦ ⟨by norm_num [f₀], by norm_num [f₀]⟩)
  rw [h.nhds_eq_comap] at hW_nhds
  obtain ⟨V, hV_nhds, hVW⟩ := mem_comap.mp hW_nhds
  have hf₀_comp : compRightContinuousMap ℝ φ f₀ = _root_.ContinuousMap.const X 0 := by
    ext x
    rfl
  rw [hf₀_comp] at hV_nhds
  have hbasis := (Metric.nhds_basis_ball (x := (0 : ℝ))).nhds_continuousMapConst (X := X)
  obtain ⟨⟨L₀, ε⟩, ⟨hL₀c, hε⟩, hsub⟩ := hbasis.mem_iff.mp hV_nhds
  have hK_sub : K ⊆ φ '' L₀ := by
    intro y₀ hy₀
    by_contra hy₀_not
    have hclosed : IsClosed (φ '' L₀) := (hL₀c.image φ.continuous).isClosed
    obtain ⟨ψ, hψ_cont, hψ_y₀, hψ_L₀⟩ :=
      CompletelyRegularSpace.completely_regular y₀ (φ '' L₀) hclosed hy₀_not
    let g : C(Y, ℝ) := ⟨fun y ↦ 1 - (ψ y : ℝ), continuous_const.sub hψ_cont.subtypeVal⟩
    have hg_V : compRightContinuousMap ℝ φ g ∈ V := by
      apply hsub
      intro x hx
      have hψ1 : ψ (φ x) = 1 := hψ_L₀ ⟨x, hx, rfl⟩
      simp [g, Metric.mem_ball, hψ1, hε]
    have hy₀_lt : g y₀ ∈ Ioo (-1 : ℝ) 1 := hVW hg_V hy₀
    simp [g, hψ_y₀] at hy₀_lt
  refine ⟨L₀ ∩ φ ⁻¹' K, hL₀c.inter_right (hK.isClosed.preimage φ.continuous), ?_⟩
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, ⟨_, hxK⟩, rfl⟩
    exact hxK
  · obtain ⟨x, hxL₀, rfl⟩ := hK_sub hy
    exact ⟨x, ⟨hxL₀, hy⟩, rfl⟩

/-- **Engelking's precomposition characterization of compact-covering maps**: for a continuous map
`φ : C(X, Y)` into a Tychonoff (`T₃.₅`) space `Y`, the following three conditions are equivalent:
1. `IsCompactCoveringMap φ`;
2. `∀ (Z : Type (max u v)) [TopologicalSpace Z], IsEmbedding (compRightContinuousMap Z φ)`;
3. `IsInducing (compRightContinuousMap ℝ φ)`. -/
theorem isCompactCoveringMap_tfae {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [T35Space Y] (φ : C(X, Y)) :
    List.TFAE
      [IsCompactCoveringMap φ,
        ∀ (Z : Type (max u v)) [TopologicalSpace Z], IsEmbedding (compRightContinuousMap Z φ),
        IsInducing (compRightContinuousMap ℝ φ)] := by
  tfae_have 1 → 2 := fun hφ Z _ ↦ isEmbedding_compRightContinuousMap_of_isCompactCoveringMap hφ
  tfae_have 2 → 3 := fun h ↦ by
    have hemb := h (ULift.{max u v} ℝ)
    let e : ℝ ≃ₜ ULift.{max u v} ℝ := _root_.Homeomorph.ulift.symm
    let E₁ : C(Y, ℝ) ≃ₜ C(Y, ULift.{max u v} ℝ) :=
      _root_.Homeomorph.arrowCongr (_root_.Homeomorph.refl Y) e
    let E₂ : C(X, ℝ) ≃ₜ C(X, ULift.{max u v} ℝ) :=
      _root_.Homeomorph.arrowCongr (_root_.Homeomorph.refl X) e
    have hcomp : E₂ ∘ compRightContinuousMap ℝ φ =
        compRightContinuousMap (ULift.{max u v} ℝ) φ ∘ E₁ := by
      ext g x
      rfl
    rw [← E₂.isInducing.of_comp_iff, hcomp]
    exact hemb.isInducing.comp E₁.isInducing
  tfae_have 3 → 1 := isCompactCoveringMap_of_isInducing_compRight_real
  tfae_finish

/-- Into a Tychonoff (`T₃.₅`) space `Y`, `φ : C(X, Y)` is compact-covering if and only if
precomposition `compRightContinuousMap ℝ φ : C(Y, ℝ) → C(X, ℝ)` is topology-inducing. -/
theorem isCompactCoveringMap_iff_isInducing_compRight_real {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space Y] {φ : C(X, Y)} :
    IsCompactCoveringMap φ ↔ IsInducing (compRightContinuousMap ℝ φ) :=
  (isCompactCoveringMap_tfae φ).out 1 3

/-- Into a Tychonoff (`T₃.₅`) space `Y`, `φ : C(X, Y)` is compact-covering if and only if
precomposition `compRightContinuousMap Z φ : C(Y, Z) → C(X, Z)` is a topological embedding for
every topological space `Z : Type (max u v)`. -/
theorem isCompactCoveringMap_iff_forall_isEmbedding_compRight {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space Y] {φ : C(X, Y)} :
    IsCompactCoveringMap φ ↔
      ∀ (Z : Type (max u v)) [TopologicalSpace Z], IsEmbedding (compRightContinuousMap Z φ) :=
  (isCompactCoveringMap_tfae φ).out 1 2

end EngelkingCharacterization

end ContinuousMap

/-! ### 5. Nontrivial Positive and Negative Witnesses on `ℝ` -/

namespace ContinuousMap

/-- The continuous identity bijection from discrete `ℝ` (`⊥`) to Euclidean `ℝ`. -/
@[expose]
def discreteToReal : @ContinuousMap ℝ ℝ ⊥ _ :=
  @_root_.ContinuousMap.mk ℝ ℝ ⊥ _ id continuous_bot

theorem discreteToReal_def :
    discreteToReal = @_root_.ContinuousMap.mk ℝ ℝ ⊥ _ id continuous_bot :=
  rfl

@[simp, grind =]
theorem coe_discreteToReal :
    @DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
      (@_root_.ContinuousMap.instFunLike ℝ ℝ ⊥ _) discreteToReal = id :=
  rfl

@[simp, grind =]
theorem discreteToReal_apply (x : ℝ) :
    @DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
      (@_root_.ContinuousMap.instFunLike ℝ ℝ ⊥ _) discreteToReal x = x :=
  rfl

/-- `PaperLib.ContinuousMap.discreteToReal` is a bijection on `ℝ`. -/
theorem bijective_discreteToReal :
    Function.Bijective
      (@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
        (@_root_.ContinuousMap.instFunLike ℝ ℝ ⊥ _) discreteToReal) :=
  Function.bijective_id

end ContinuousMap

namespace Topology

/-- Positive concrete witness: the identity map on Euclidean `ℝ` is compact-covering. -/
theorem isCompactCoveringMap_id_real : IsCompactCoveringMap (id : ℝ → ℝ) :=
  IsCompactCoveringMap.id

/-- Negative concrete witness: the continuous identity bijection from discrete `ℝ` (`⊥`) to
Euclidean `ℝ` is not compact-covering, since `[0, 1]` is compact and infinite in Euclidean `ℝ`
whereas compact subsets of discrete `ℝ` are finite. -/
theorem not_isCompactCoveringMap_discreteToReal :
    ¬ @IsCompactCoveringMap ℝ ℝ ⊥ _ id := by
  intro h
  obtain ⟨L, hLc, hL_eq⟩ := h (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hfin : L.Finite :=
    @IsCompact.finite_of_discrete ℝ ⊥ L (@DiscreteTopology.mk ℝ ⊥ rfl) hLc
  rw [image_id] at hL_eq
  rw [hL_eq] at hfin
  exact (Icc_infinite (by norm_num : (0 : ℝ) < 1)) hfin

/-- Nontrivial positive witness for `IsCompactCoveringMap`. -/
theorem exists_nontrivial_isCompactCoveringMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (φ : C(X, Y)), IsCompactCoveringMap φ :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, _root_.ContinuousMap.id ℝ,
    isCompactCoveringMap_id_real⟩

/-- Nontrivial negative witness: there exist nontrivial topological spaces `X` and `Y` and a
continuous bijection `φ : C(X, Y)` that is not compact-covering. -/
theorem exists_nontrivial_continuous_bijective_not_isCompactCoveringMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (φ : C(X, Y)),
      Function.Bijective φ ∧ ¬ IsCompactCoveringMap φ :=
  ⟨ℝ, ℝ, ⊥, inferInstance, inferInstance, inferInstance, ContinuousMap.discreteToReal,
    ContinuousMap.bijective_discreteToReal, not_isCompactCoveringMap_discreteToReal⟩

end Topology

namespace ContinuousMap

/-- Precomposition along `discreteToReal : C((ℝ, ⊥), ℝ)` on real-valued continuous maps is not
topology-inducing. -/
theorem not_isInducing_compRight_discreteToReal :
    ¬ _root_.Topology.IsInducing
        (@_root_.ContinuousMap.compRightContinuousMap ℝ ℝ ℝ ⊥ _ _ discreteToReal) := by
  rw [← @isCompactCoveringMap_iff_isInducing_compRight_real ℝ ℝ ⊥ _ _ discreteToReal]
  exact Topology.not_isCompactCoveringMap_discreteToReal

end ContinuousMap

end PaperLib
