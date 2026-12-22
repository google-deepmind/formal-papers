module

public import PaperLib.Topology.Convenient.CoreCompactGenerated
public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.HSober
public import PaperLib.Topology.DomainTopology.OmegaWellFiltered
public import PaperLib.Topology.DomainTopology.OpenWellFiltered
public import PaperLib.Topology.DomainTopology.UpperVietoris

/-!
# Well-Filterifications, $\omega$-Well-Filterifications, and Smyth Power Spaces

This module establishes well-filteredness and $d$-space properties of the standard
$H$-completions for `SubsetSelection.kf`, `SubsetSelection.kfOmega`, and
`SubsetSelection.directed`, proves Escardó's filtered-intersection and locally compact sober
generation lemmas, and constructs Smyth power spaces (`TopologicalSpace.SmythPowerSpace`) with
their $T_0$, local compactness, and well-filteredness instances.

## Main declarations

- `TopologicalSpace.isWellFilteredSpace_completion_kf`,
  `TopologicalSpace.isOmegaWellFilteredSpace_completion_kfOmega`,
  `TopologicalSpace.isDSpace_completion_directed`: the standard $\mathcal{KF}$-completion,
  $\mathcal{KF}_\omega$-completion, and $\mathcal{D}$-completion of any $T_0$ space are
  well-filtered, $\omega$-well-filtered, and a monotone convergence space ($d$-space),
  respectively.
- `TopologicalSpace.nhdsKer_eq_sInter_interior_isCompactSaturated`,
  `TopologicalSpace.sInter_nhdsKer_image_of_isWellFilteredSpace`,
  `TopologicalSpace.isOpen_coreCompactlyGenerated_iff_locallyCompactSober`: Escardó's Lemmas 8.1
  and 8.2 on filtered intersections of compact saturated images and generation by locally compact
  sober spaces in $T_0$ well-filtered spaces.
- `TopologicalSpace.SmythPowerSpace`, `TopologicalSpace.instT0SpaceSmythPowerSpace`,
  `TopologicalSpace.instLocallyCompactSpaceSmythPowerSpace`,
  `TopologicalSpace.instIsWellFilteredSpaceSmythPowerSpace`: the Smyth power space $P_S(X)$ of
  nonempty compact saturated subsets with the upper Vietoris topology, its $T_0$ separation, local
  compactness (Schalk), and preservation of well-filteredness (Xu--Xi--Zhao).

## References

* Qingguo Li, Hualin Miao, *The core compactly generated topology*, arXiv:2305.00372 (2023)
  (source licensed under CC0 1.0).
-/

public section

open Set Filter Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Standard Well-Filterification, $\omega$-Well-Filterification, and $D$-Completion -/

/-- The standard $\mathcal{KF}$-completion of a $T_0$ space is well-filtered. -/
theorem isWellFilteredSpace_completion_kf (X : Type u) [TopologicalSpace X] [T0Space X] :
    IsWellFilteredSpace (SubsetSelection.kf.Completion X) :=
  SubsetSelection.isHSober_kf_iff_isWellFilteredSpace.mp
    (SubsetSelection.kf.isHSober_completion SubsetSelection.isIrreducible_kf X)

/-- The standard $\mathcal{KF}_\omega$-completion (standard $\omega$-well-filterification) of a
$T_0$ space is $\omega$-well-filtered. -/
theorem isOmegaWellFilteredSpace_completion_kfOmega (X : Type u) [TopologicalSpace X] [T0Space X] :
    IsOmegaWellFilteredSpace (SubsetSelection.kfOmega.Completion X) :=
  SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mp
    (SubsetSelection.kfOmega.isHSober_completion SubsetSelection.isIrreducible_kfOmega X)

/-- The standard $\mathcal{D}$-completion of a $T_0$ space is a monotone convergence space
($d$-space). -/
theorem isDSpace_completion_directed (X : Type u) [TopologicalSpace X] [T0Space X] :
    IsDSpace (SubsetSelection.directed.Completion X) :=
  SubsetSelection.isHSober_directed_iff_isDSpace.mp
    (SubsetSelection.directed.isHSober_completion SubsetSelection.isIrreducible_directed X)

/-! ### 2. Escardó's Filtered-Intersection and Locally Compact Sober Generation Lemmas -/

section EscardoLemmas

/-- **Escardó Lemma 8.1 (local compactness part)**: in any locally compact space $C$, the
neighborhood kernel $\mathrm{nhdsKer}\{x\}$ of any point $x$ equals the intersection of all
compact saturated neighborhoods of $x$. -/
theorem nhdsKer_eq_sInter_interior_isCompactSaturated {C : Type*} [TopologicalSpace C]
    [LocallyCompactSpace C] (x : C) :
    nhdsKer ({x} : Set C) =
      ⋂₀ {K : Set C | IsCompactSaturated K ∧ x ∈ interior K} := by
  refine Subset.antisymm ?_ ?_
  · rintro y hy K ⟨hKcs, hxint⟩
    exact interior_subset
      (mem_nhdsKer.mp hy (interior K) isOpen_interior (singleton_subset_iff.mpr hxint))
  · intro y hy
    rw [mem_nhdsKer]
    intro U hU hxU
    obtain ⟨K₀, hK₀nhds, hK₀U, hK₀comp⟩ :=
      local_compact_nhds (hU.mem_nhds (hxU (mem_singleton x)))
    let K : Set C := nhdsKer K₀
    have hKcs : IsCompactSaturated K := hK₀comp.isCompactSaturated_nhdsKer
    have hKU : K ⊆ U := nhdsKer_minimal hK₀U hU
    have hxint : x ∈ interior K :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset hK₀nhds subset_nhdsKer)
    exact hKU (hy K ⟨hKcs, hxint⟩)

/-- **Escardó Lemma 8.1 (well-filtered image part)**: if $f : X \to Y$ is continuous, $X$ is
well-filtered, and $\mathcal{F}$ is a filtered family of compact saturated subsets of $X$, then
$\bigcap_{K \in \mathcal{F}} \mathrm{nhdsKer}(f(K)) = \mathrm{nhdsKer}(f(\bigcap \mathcal{F}))$. -/
theorem sInter_nhdsKer_image_of_isWellFilteredSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsWellFilteredSpace X] {f : X → Y} (hf : Continuous f)
    {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ) (hK : ∀ K ∈ ℱ, IsCompactSaturated K) :
    (⋂ K ∈ ℱ, nhdsKer (f '' K)) = nhdsKer (f '' ⋂₀ ℱ) := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    rw [mem_nhdsKer]
    intro U hU hfU
    have hsub : ⋂₀ ℱ ⊆ f ⁻¹' U := by
      intro x hx
      exact hfU (mem_image_of_mem f hx)
    obtain ⟨K, hKmem, hKU⟩ :=
      IsWellFilteredSpace.exists_subset_of_sInter_subset hℱ hK (hU.preimage hf) hsub
    exact mem_nhdsKer.mp (mem_iInter₂.mp hy K hKmem) U hU (image_subset_iff.mpr hKU)
  · intro y hy
    rw [mem_iInter₂]
    intro K hKmem
    exact nhdsKer_mono (image_mono (sInter_subset_of_mem hKmem)) hy

private theorem coreCompactSpace_separationQuotient {C : Type u} [TopologicalSpace C]
    [PaperLib.CoreCompactSpace C] :
    PaperLib.CoreCompactSpace (SeparationQuotient C) := by
  rw [PaperLib.coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun q hqU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  let U₀ : Opens C := ⟨SeparationQuotient.mk ⁻¹' (U : Set (SeparationQuotient C)),
    U.isOpen.preimage SeparationQuotient.continuous_mk⟩
  obtain ⟨V₀, hcV₀, hV₀U₀⟩ := PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := U₀) hqU
  let V : Opens (SeparationQuotient C) :=
    ⟨SeparationQuotient.mk '' (V₀ : Set C), SeparationQuotient.isOpenMap_mk _ V₀.isOpen⟩
  have hVU : Order.WayBelow V U := by
    rw [Order.wayBelow_iff_sSup]
    intro 𝒟 h𝒟ne h𝒟dir hU𝒟
    let 𝒟₀ : Set (Opens C) :=
      {W₀ : Opens C | ∃ W ∈ 𝒟, (W₀ : Set C) = SeparationQuotient.mk ⁻¹' (W : Set _)}
    have h𝒟₀ne : 𝒟₀.Nonempty := by
      obtain ⟨W, hW𝒟⟩ := h𝒟ne
      exact ⟨⟨SeparationQuotient.mk ⁻¹' (W : Set _),
        W.isOpen.preimage SeparationQuotient.continuous_mk⟩, W, hW𝒟, rfl⟩
    have h𝒟₀dir : DirectedOn (· ≤ ·) 𝒟₀ := by
      rintro U₁ ⟨W₁, hW₁, hEq₁⟩ U₂ ⟨W₂, hW₂, hEq₂⟩
      obtain ⟨W₃, hW₃, h₁₃, h₂₃⟩ := h𝒟dir W₁ hW₁ W₂ hW₂
      refine ⟨⟨SeparationQuotient.mk ⁻¹' (W₃ : Set _),
        W₃.isOpen.preimage SeparationQuotient.continuous_mk⟩, ⟨W₃, hW₃, rfl⟩, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ (U₁ : Set C) := hx
        rw [hEq₁] at hx'
        exact h₁₃ hx'
      · intro x hx
        have hx' : x ∈ (U₂ : Set C) := hx
        rw [hEq₂] at hx'
        exact h₂₃ hx'
    have hU₀𝒟₀ : U₀ ≤ sSup 𝒟₀ := by
      intro x hxU₀
      obtain ⟨W, hW𝒟, hxW⟩ := Opens.mem_sSup.mp (hU𝒟 hxU₀)
      have hxW' : x ∈ SeparationQuotient.mk ⁻¹' (W : Set (SeparationQuotient C)) := hxW
      exact Opens.mem_sSup.mpr
        ⟨⟨SeparationQuotient.mk ⁻¹' (W : Set _),
          W.isOpen.preimage SeparationQuotient.continuous_mk⟩, ⟨W, hW𝒟, rfl⟩, hxW'⟩
    obtain ⟨W₀, ⟨W, hW𝒟, hEqW⟩, hV₀W₀⟩ :=
      (Order.wayBelow_iff_sSup.mp hV₀U₀) h𝒟₀ne h𝒟₀dir hU₀𝒟₀
    refine ⟨W, hW𝒟, ?_⟩
    rintro _ ⟨x, hxV₀, rfl⟩
    have hxW₀ : x ∈ (W₀ : Set C) := hV₀W₀ hxV₀
    rwa [hEqW] at hxW₀
  exact Opens.mem_sSup.mpr ⟨V, hVU, mem_image_of_mem _ hcV₀⟩

private theorem coreCompactSpace_completion_kf {C₀ : Type u} [TopologicalSpace C₀] [T0Space C₀]
    [PaperLib.CoreCompactSpace C₀] :
    PaperLib.CoreCompactSpace (SubsetSelection.kf.Completion C₀) := by
  let W := SubsetSelection.kf.Completion C₀
  let η : C₀ → W := SubsetSelection.Completion.unit SubsetSelection.kf
  let e : Opens W ≃o Opens C₀ :=
    { toFun := fun U ↦
        ⟨η ⁻¹' (U : Set W), U.isOpen.preimage (SubsetSelection.Completion.continuous_unit _)⟩
      invFun := fun V ↦ ⟨SubsetSelection.Completion.diamond SubsetSelection.kf (V : Set C₀),
        SubsetSelection.Completion.isOpen_diamond V.isOpen⟩
      left_inv := fun U ↦ by
        ext A
        obtain ⟨V, hV, hEq⟩ :=
          (SubsetSelection.Completion.isOpen_iff_exists_isOpen
            SubsetSelection.isIrreducible_kf).mp U.isOpen
        have hpre : η ⁻¹' (U : Set W) = V := by
          rw [hEq]
          exact SubsetSelection.Completion.preimage_unit_diamond hV
        dsimp only [Opens.coe_mk]
        rw [hpre, hEq]
      right_inv := fun V ↦ by
        ext x
        dsimp only [Opens.coe_mk]
        rw [SubsetSelection.Completion.preimage_unit_diamond V.isOpen]
      map_rel_iff' := by
        intro U₁ U₂
        constructor
        · intro hsub A hAU₁
          obtain ⟨V₁, hV₁, hEq₁⟩ :=
            (SubsetSelection.Completion.isOpen_iff_exists_isOpen
              SubsetSelection.isIrreducible_kf).mp U₁.isOpen
          obtain ⟨V₂, hV₂, hEq₂⟩ :=
            (SubsetSelection.Completion.isOpen_iff_exists_isOpen
              SubsetSelection.isIrreducible_kf).mp U₂.isOpen
          have hpre₁ : η ⁻¹' (U₁ : Set W) = V₁ := by
            rw [hEq₁]; exact SubsetSelection.Completion.preimage_unit_diamond hV₁
          have hpre₂ : η ⁻¹' (U₂ : Set W) = V₂ := by
            rw [hEq₂]; exact SubsetSelection.Completion.preimage_unit_diamond hV₂
          have hVsub : V₁ ⊆ V₂ := by
            rw [← hpre₁, ← hpre₂]
            exact hsub
          have hAU₁' : A ∈ (U₁ : Set W) := hAU₁
          rw [hEq₁] at hAU₁'
          change A ∈ (U₂ : Set W)
          rw [hEq₂]
          obtain ⟨x, hxA, hxV₁⟩ := hAU₁'
          exact ⟨x, hxA, hVsub hxV₁⟩
        · intro hsub x hx
          exact hsub hx }
  have hcont : Order.IsContinuousPreorder (Opens W) :=
    @PaperLib.OrderIso.isContinuousPreorder (Opens C₀) (Opens W) _ _ e.symm
      (@PaperLib.CoreCompactSpace.isContinuousPreorder_opens C₀ _ inferInstance)
  exact { isContinuousPreorder_opens := hcont }

/-- **Escardó Lemma 8.2**: in any $T_0$ well-filtered space $X : \mathrm{Type}\ u$, a subset
$U \subseteq X$ is open in the core-compactly generated topology if and only if $\rho^{-1}(U)$ is
open in $C$ for every continuous map $\rho : C \to X$ from a locally compact sober ($T_0$
quasi-sober) space $C : \mathrm{Type}\ u$. -/
theorem isOpen_coreCompactlyGenerated_iff_locallyCompactSober {X : Type u} [TopologicalSpace X]
    [T0Space X] [IsWellFilteredSpace X] {U : Set X} :
    IsOpen[TopologicalSpace.coreCompactlyGenerated.{u} X] U ↔
      ∀ (C : Type u) [TopologicalSpace C] [T0Space C] [LocallyCompactSpace C] [QuasiSober C]
        (ρ : C → X), Continuous ρ → IsOpen (ρ ⁻¹' U) := by
  rw [isOpen_coreCompactlyGenerated_iff]
  constructor
  · intro h C _ _ _ _ ρ hρ
    exact h C ρ hρ
  · intro h C _ _ f hf
    let C₀ := SeparationQuotient C
    have : PaperLib.CoreCompactSpace C₀ := coreCompactSpace_separationQuotient
    let f₀ : C₀ → X := SeparationQuotient.lift f fun _ _ hinsep ↦ (hinsep.map hf).eq
    have hf₀ : Continuous f₀ := SeparationQuotient.continuous_lift_iff.mpr hf
    let W := SubsetSelection.kf.Completion C₀
    have : PaperLib.CoreCompactSpace W := coreCompactSpace_completion_kf
    have : IsWellFilteredSpace W := isWellFilteredSpace_completion_kf C₀
    have : QuasiSober W := quasiSober_of_coreCompactSpace_of_isWellFilteredSpace
    have : LocallyCompactSpace W :=
      (coreCompactSpace_iff_locallyCompactSpace_of_isWellFilteredSpace).mp inferInstance
    have hX_kf : SubsetSelection.kf.{u}.IsHSober X :=
      SubsetSelection.isHSober_kf_iff_isWellFilteredSpace.mpr inferInstance
    let fBar : W → X := SubsetSelection.Completion.lift hX_kf f₀ hf₀
    have hfBar : Continuous fBar := SubsetSelection.Completion.continuous_lift hX_kf f₀ hf₀
    have hW_open : IsOpen (fBar ⁻¹' U) := h W fBar hfBar
    have hcomp : fBar ∘ SubsetSelection.Completion.unit SubsetSelection.kf ∘
        SeparationQuotient.mk = f := by
      ext c
      simp only [Function.comp_apply, fBar, SubsetSelection.Completion.lift_unit, f₀,
        SeparationQuotient.lift_mk]
    rw [← hcomp, Set.preimage_comp, Set.preimage_comp]
    exact (hW_open.preimage (SubsetSelection.Completion.continuous_unit _)).preimage
      SeparationQuotient.continuous_mk

end EscardoLemmas

/-! ### 3. Smyth Power Spaces of Locally Compact and Well-Filtered Spaces -/

section SmythPower

/-- The Smyth power space $P_S(X) = Q(X)$ of a topological space $X$, consisting of all nonempty
compact saturated subsets of $X$ equipped with the upper Vietoris topology. -/
abbrev SmythPowerSpace (X : Type*) [TopologicalSpace X] : Type _ :=
  UpperVietorisSpace (nonemptyCompactSaturateds X)

/-- The Smyth power space $P_S(X)$ is always a $T_0$ space. -/
instance instT0SpaceSmythPowerSpace (X : Type*) [TopologicalSpace X] :
    T0Space (SmythPowerSpace X) :=
  UpperVietorisSpace.t0Space_of_forall_stableUnderGeneralization fun _ hK ↦
    hK.2.stableUnderGeneralization

/-- **Schalk's local compactness theorem**: if $X$ is locally compact, then its Smyth power space
$P_S(X)$ is locally compact. -/
instance instLocallyCompactSpaceSmythPowerSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] :
    LocallyCompactSpace (SmythPowerSpace X) := by
  refine ⟨fun K₀ 𝒲 h𝒲 ↦ ?_⟩
  obtain ⟨U, hUo, hK₀U, hBox⟩ := UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp h𝒲
  obtain ⟨L, hLc, hK₀intL, hLU⟩ := exists_compact_between K₀.mem_family.2.isCompact hUo hK₀U
  let Q : Set X := nhdsKer L
  have hQcs : IsCompactSaturated Q := hLc.isCompactSaturated_nhdsKer
  have hK₀intQ : K₀.carrier ⊆ interior Q := hK₀intL.trans (interior_mono subset_nhdsKer)
  have hQne : Q.Nonempty := K₀.mem_family.1.mono (hK₀intQ.trans interior_subset)
  have hQU : Q ⊆ U := nhdsKer_minimal hLU hUo
  let Qpt : SmythPowerSpace X := ⟨Q, hQne, hQcs⟩
  have hspec_iff : ∀ A B : SmythPowerSpace X, A ⤳ B ↔ A.carrier ⊆ B.carrier :=
    fun _ _ ↦ UpperVietorisSpace.specializes_iff_subset
      (𝒢 := nonemptyCompactSaturateds X) fun _ h ↦ h.2.stableUnderGeneralization
  refine ⟨nhdsKer ({Qpt} : Set (SmythPowerSpace X)), ?_, ?_, isCompact_singleton.nhdsKer⟩
  · refine mem_of_superset
      ((UpperVietorisSpace.isOpen_upperBox isOpen_interior).mem_nhds hK₀intQ) fun K' hK' ↦ ?_
    exact mem_nhdsKer_iff_specializes.mpr
      ⟨Qpt, mem_singleton Qpt, (hspec_iff K' Qpt).mpr (hK'.trans interior_subset)⟩
  · intro K' hK'
    obtain ⟨_, rfl, hsp⟩ := mem_nhdsKer_iff_specializes.mp hK'
    exact hBox (((hspec_iff K' Qpt).mp hsp).trans hQU)

/-- **Xu--Xi--Zhao theorem**: the Smyth power space $P_S(X)$ of a well-filtered space $X$ is
again well-filtered. -/
instance instIsWellFilteredSpaceSmythPowerSpace (X : Type*) [TopologicalSpace X]
    [IsWellFilteredSpace X] :
    IsWellFilteredSpace (SmythPowerSpace X) := by
  rw [isWellFilteredSpace_iff]
  intro ℱ hℱ h𝒦cs 𝒲 h𝒲 hInter
  by_contra hnot
  have hhit : 𝒲ᶜ ∈ hitCloseds ℱ := by
    refine ⟨h𝒲.isClosed_compl, fun 𝒦 h𝒦ℱ ↦ ?_⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hnot ⟨𝒦, h𝒦ℱ, fun K hK ↦ by_contra fun hKW ↦ by
      have hmem : K ∈ 𝒲ᶜ ∩ 𝒦 := ⟨hKW, hK⟩
      rw [hemp] at hmem
      exact hmem⟩
  obtain ⟨𝒜, h𝒜min, h𝒜Wc⟩ :=
    exists_minimalHitCloseds_subset (fun 𝒦 h𝒦ℱ ↦ (h𝒦cs 𝒦 h𝒦ℱ).isCompact) hhit
  let C : Set (SmythPowerSpace X) → Set X := fun 𝒦 ↦ ⋃ K ∈ 𝒜 ∩ 𝒦, K.carrier
  have hCne : ∀ 𝒦 ∈ ℱ, (C 𝒦).Nonempty := by
    intro 𝒦 h𝒦ℱ
    obtain ⟨K₀, hK₀A, hK₀𝒦⟩ := h𝒜min.prop.2 𝒦 h𝒦ℱ
    exact K₀.mem_family.1.mono (subset_biUnion_of_mem (u := fun K : SmythPowerSpace X ↦ K.carrier)
      (show K₀ ∈ 𝒜 ∩ 𝒦 from ⟨hK₀A, hK₀𝒦⟩))
  have hCcs : ∀ 𝒦 ∈ ℱ, IsCompactSaturated (C 𝒦) := by
    intro 𝒦 h𝒦ℱ
    have hAK_comp : IsCompact (𝒜 ∩ 𝒦) :=
      (h𝒦cs 𝒦 h𝒦ℱ).isCompact.inter_left h𝒜min.prop.1
    refine ⟨UpperVietorisSpace.isCompact_biUnion_of_isCompact
        (fun _ (hK : _ ∧ IsCompactSaturated _) ↦ hK.2.isCompact) hAK_comp,
      UpperVietorisSpace.stableUnderGeneralization_biUnion_carrier
        (fun _ (hK : _ ∧ IsCompactSaturated _) ↦ hK.2.stableUnderGeneralization) (𝒜 ∩ 𝒦)⟩
  let 𝒢 : Set (Set X) := C '' ℱ
  have h𝒢filt : IsFilteredFamily 𝒢 := by
    obtain ⟨𝒦₀, h𝒦₀⟩ := hℱ.nonempty
    refine ⟨⟨C 𝒦₀, 𝒦₀, h𝒦₀, rfl⟩, ?_⟩
    rintro _ ⟨𝒦₁, h𝒦₁, rfl⟩ _ ⟨𝒦₂, h𝒦₂, rfl⟩
    obtain ⟨𝒦₃, h𝒦₃, h₃₁, h₃₂⟩ := hℱ.directedOn 𝒦₁ h𝒦₁ 𝒦₂ h𝒦₂
    refine ⟨C 𝒦₃, ⟨𝒦₃, h𝒦₃, rfl⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨K, ⟨hKA, hK₃⟩, hxK⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨K, ⟨hKA, h₃₁ hK₃⟩, hxK⟩
    · intro x hx
      obtain ⟨K, ⟨hKA, hK₃⟩, hxK⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨K, ⟨hKA, h₃₂ hK₃⟩, hxK⟩
  have h𝒢ne : ∀ S ∈ 𝒢, S.Nonempty := by
    rintro _ ⟨𝒦, h𝒦ℱ, rfl⟩
    exact hCne 𝒦 h𝒦ℱ
  have h𝒢cs : ∀ S ∈ 𝒢, IsCompactSaturated S := by
    rintro _ ⟨𝒦, h𝒦ℱ, rfl⟩
    exact hCcs 𝒦 h𝒦ℱ
  have hQ : (⋂₀ 𝒢).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒢) :=
    (IsWellFilteredSpace.isSaturatedWellFilteredSpace
      (X := X)).nonempty_and_isCompactSaturated_sInter
      ((isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompactSaturated
        h𝒢cs).mpr h𝒢filt)
      (fun S hS ↦ (h𝒢cs S hS).stableUnderGeneralization)
      h𝒢ne
  let Qpt : SmythPowerSpace X := ⟨⋂₀ 𝒢, hQ.1, hQ.2⟩
  have hQmem : ∀ 𝒦₀ ∈ ℱ, Qpt ∈ 𝒦₀ := by
    intro 𝒦₀ h𝒦₀
    by_contra hQnot
    have hnotker : Qpt ∉ nhdsKer 𝒦₀ := by
      rwa [PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_eq
        (h𝒦cs 𝒦₀ h𝒦₀).stableUnderGeneralization]
    rw [mem_nhdsKer] at hnotker
    push Not at hnotker
    obtain ⟨𝒲₀, h𝒲₀o, h𝒦₀𝒲₀, hQnot𝒲₀⟩ := hnotker
    obtain ⟨𝒰, h𝒰o, h𝒲₀eq⟩ := UpperVietorisSpace.isOpen_iff_exists_sUnion_upperBox.mp h𝒲₀o
    have hAK₀_comp : IsCompact (𝒜 ∩ 𝒦₀) :=
      (h𝒦cs 𝒦₀ h𝒦₀).isCompact.inter_left h𝒜min.prop.1
    have hAK₀_cov : 𝒜 ∩ 𝒦₀ ⊆ ⋃ U ∈ 𝒰, UpperVietorisSpace.upperBox U := by
      rw [← h𝒲₀eq]
      exact inter_subset_right.trans h𝒦₀𝒲₀
    obtain ⟨ℱ_U, hℱ_Usub, _, hℱ_Ucov⟩ :=
      hAK₀_comp.elim_finite_subcover_image
        (fun U hU ↦ UpperVietorisSpace.isOpen_upperBox (h𝒰o U hU)) hAK₀_cov
    obtain ⟨K₀, hK₀A, hK₀𝒦₀⟩ := h𝒜min.prop.2 𝒦₀ h𝒦₀
    obtain ⟨U₀, hU₀ℱ, hK₀U₀⟩ := mem_iUnion₂.mp (hℱ_Ucov ⟨hK₀A, hK₀𝒦₀⟩)
    have hQnotU₀ : Qpt ∉ UpperVietorisSpace.upperBox U₀ := by
      intro hQU₀
      apply hQnot𝒲₀
      rw [h𝒲₀eq]
      exact mem_iUnion₂.mpr ⟨U₀, hℱ_Usub hU₀ℱ, hQU₀⟩
    have hsub𝒜 : 𝒜 ∩ (UpperVietorisSpace.upperBox U₀)ᶜ ∈ hitCloseds ℱ := by
      refine ⟨h𝒜min.prop.1.inter
          (UpperVietorisSpace.isOpen_upperBox (h𝒰o U₀ (hℱ_Usub hU₀ℱ))).isClosed_compl,
        fun 𝒦 h𝒦ℱ ↦ ?_⟩
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hCsub : C 𝒦 ⊆ U₀ := by
        intro x hx
        obtain ⟨K, ⟨hKA, hK𝒦⟩, hxK⟩ := mem_iUnion₂.mp hx
        have hKU₀ : K ∈ UpperVietorisSpace.upperBox U₀ := by
          by_contra hnotK
          have hmem : K ∈ (𝒜 ∩ (UpperVietorisSpace.upperBox U₀)ᶜ) ∩ 𝒦 := ⟨⟨hKA, hnotK⟩, hK𝒦⟩
          rw [hemp] at hmem
          exact hmem
        exact hKU₀ hxK
      apply hQnotU₀
      intro x hxQ
      exact hCsub (hxQ (C 𝒦) ⟨𝒦, h𝒦ℱ, rfl⟩)
    have h𝒜eq : 𝒜 ∩ (UpperVietorisSpace.upperBox U₀)ᶜ = 𝒜 :=
      h𝒜min.eq_of_subset hsub𝒜 inter_subset_left
    have hK₀notU₀ : K₀ ∉ UpperVietorisSpace.upperBox U₀ := (h𝒜eq.symm.subset hK₀A).2
    exact hK₀notU₀ hK₀U₀
  have hQ𝒲 : Qpt ∈ 𝒲 := hInter fun 𝒦 h𝒦ℱ ↦ hQmem 𝒦 h𝒦ℱ
  obtain ⟨𝒰, h𝒰o, h𝒲eq⟩ := UpperVietorisSpace.isOpen_iff_exists_sUnion_upperBox.mp h𝒲
  rw [h𝒲eq] at hQ𝒲
  obtain ⟨U, hU𝒰, hQU⟩ := mem_iUnion₂.mp hQ𝒲
  obtain ⟨_, ⟨𝒦, h𝒦ℱ, rfl⟩, hCsub⟩ :=
    IsWellFilteredSpace.exists_subset_of_sInter_subset h𝒢filt h𝒢cs (h𝒰o U hU𝒰) hQU
  obtain ⟨K, hKA, hK𝒦⟩ := h𝒜min.prop.2 𝒦 h𝒦ℱ
  have hK𝒲 : K ∈ 𝒲 := by
    rw [h𝒲eq]
    refine mem_iUnion₂.mpr ⟨U, hU𝒰, fun x hxK ↦ ?_⟩
    exact hCsub (mem_iUnion₂.mpr ⟨K, ⟨hKA, hK𝒦⟩, hxK⟩)
  exact h𝒜Wc hKA hK𝒲

end SmythPower

end TopologicalSpace
