module

public import PaperLib.Order.Domain.Quasicontinuous
public import PaperLib.Topology.DomainTopology.CSpace
public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Sets.SpecializationClosure.Defs

import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Directed Spaces, $c$-Spaces, Locally Finitary Compact Spaces, and Joint Continuity

This module develops directed convergence (`TopologicalSpace.DirectedConverges`), directed-open
subsets (`TopologicalSpace.IsDirectedOpen`), directed spaces (`TopologicalSpace.IsDirectedSpace`),
and locally finitary compact spaces (`TopologicalSpace.IsLocallyFinitaryCompact`), connects them to
$c$-spaces (`TopologicalSpace.IsCSpace`), proves the core hierarchy
(`Scott` / `IsCSpace` / `AlexandrovDiscrete` $\Rightarrow$ `IsLocallyFinitaryCompact` $\Rightarrow$
`IsDirectedSpace`), establishes binary-product permanence (`IsCSpace.prod`,
`IsLocallyFinitaryCompact.prod`), characterizes directed spaces that are Scott spaces as $d$-spaces
(`TopologicalSpace.isScott_iff_isDSpace`), proves Lawson's separate-vs-joint continuity
characterization of locally finitary compact spaces
(`TopologicalSpace.isLocallyFinitaryCompact_iff_continuous_of_separatelyContinuous`, Lawson 1985)
together with its $c$-space specialization, proves that locally finitary compact $d$-spaces are
quasicontinuous dcpos in their specialization order
(`TopologicalSpace.isQuasicontinuous_specialization_of_isLocallyFinitaryCompact`), and provides
`[Nontrivial]` positive and negative witnesses.

## Main declarations

- `TopologicalSpace.DirectedConverges`, `TopologicalSpace.IsDirectedOpen`,
  `TopologicalSpace.IsDirectedSpace`: specialization-directed net convergence, directed-open sets,
  and directed spaces (with `_def`, `@[simp, grind =] _iff`, and `T0Space` instance).
- `TopologicalSpace.isCSpace_iff_nhdsKer`,
  `TopologicalSpace.IsCSpace.exists_mem_interior_nhdsKer`,
  `TopologicalSpace.IsLocallyFinitaryCompact`: $c$-space `nhdsKer` characterizations and
  locally finitary compact spaces (with `_def`, `@[simp, grind =] _iff`, binary-product
  permanence `IsCSpace.prod`, `IsLocallyFinitaryCompact.prod`, and Scott-topology bridges from
  `Order.IsContinuousPreorder` and `Order.IsQuasicontinuous`).
- `TopologicalSpace.IsDirectedSpace.of_isScott`,
  `TopologicalSpace.IsLocallyFinitaryCompact.of_isCSpace`,
  `TopologicalSpace.IsCSpace.of_alexandrovDiscrete`,
  `TopologicalSpace.IsDirectedSpace.of_isLocallyFinitaryCompact`,
  `TopologicalSpace.IsDirectedSpace.of_isCSpace`: the example hierarchy connecting Scott spaces,
  $c$-spaces, Alexandrov-discrete spaces, locally finitary compact spaces, and directed spaces.
- `TopologicalSpace.isScott_iff_isDSpace`: a directed space is a Scott space if and only if it is
  a $d$-space.
- `TopologicalSpace.SeparatelyContinuous`,
  `TopologicalSpace.isLocallyFinitaryCompact_iff_continuous_of_separatelyContinuous`,
  `TopologicalSpace.continuous_iff_separatelyContinuous_of_isLocallyFinitaryCompact`,
  `TopologicalSpace.continuous_iff_separatelyContinuous_of_isCSpace`: Lawson's theorem
  characterizing locally finitary compact $T_0$ spaces via automatic joint continuity of separately
  continuous maps, and the $c$-space corollary.
- `TopologicalSpace.isQuasicontinuous_specialization_of_isLocallyFinitaryCompact`: any locally
  finitary compact $d$-space is a quasicontinuous dcpo in its specialization order.
- `TopologicalSpace.instIsCSpaceWithUpperSetBool`,
  `TopologicalSpace.instIsDirectedSpaceWithScottNat`,
  `TopologicalSpace.not_isDirectedSpace_cofinite_nat`: `[Nontrivial]` positive and negative
  witnesses.

## References

* Z. Lyu, X. Xie, H. Kou, *A Note on the Category of c-spaces*, arXiv:2211.12734 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology

namespace TopologicalSpace

section CoreDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset `D : Set X` *directed-converges* to `x : X` (`DirectedConverges D x`) if `D` is a
directed set in the specialization preorder and every open neighborhood of `x` meets `D`. -/
def DirectedConverges (D : Set X) (x : X) : Prop :=
  IsDirectedSet D ∧ ∀ U : Set X, IsOpen U → x ∈ U → (D ∩ U).Nonempty

/-- Unfolding equation for `TopologicalSpace.DirectedConverges`. -/
theorem directedConverges_def (D : Set X) (x : X) :
    DirectedConverges D x =
      (IsDirectedSet D ∧ ∀ U : Set X, IsOpen U → x ∈ U → (D ∩ U).Nonempty) :=
  rfl

/-- Characterization of `TopologicalSpace.DirectedConverges`. -/
@[simp, grind =]
theorem directedConverges_iff {D : Set X} {x : X} :
    DirectedConverges D x ↔ IsDirectedSet D ∧ ∀ U : Set X, IsOpen U → x ∈ U → (D ∩ U).Nonempty :=
  Iff.rfl

/-- `DirectedConverges D x` holds if and only if `D` is directed and `x ∈ closure D`. -/
theorem directedConverges_iff_mem_closure {D : Set X} {x : X} :
    DirectedConverges D x ↔ IsDirectedSet D ∧ x ∈ closure D := by
  simp only [directedConverges_iff, mem_closure_iff, Set.inter_comm D]

/-- A continuous map preserves `TopologicalSpace.DirectedConverges`. -/
theorem DirectedConverges.image {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {D : Set X} {x : X} (hDx : DirectedConverges D x) :
    DirectedConverges (f '' D) (f x) := by
  refine ⟨hDx.1.image hf, fun V hV hfxV ↦ ?_⟩
  obtain ⟨d, hdD, hdV⟩ := hDx.2 (f ⁻¹' V) (hV.preimage hf) hfxV
  exact ⟨f d, mem_image_of_mem f hdD, hdV⟩

/-- If `y` specializes to `x` (`y ⤳ x`, i.e. `x ≤ y` in specialization order), then `{y}`
directed-converges to `x`. -/
theorem directedConverges_singleton_of_specializes {x y : X} (hxy : y ⤳ x) :
    DirectedConverges ({y} : Set X) x :=
  ⟨isDirectedSet_singleton y, fun _ hU hxU ↦ ⟨y, mem_singleton y, hxy.mem_open hU hxU⟩⟩

/-- A subset `V : Set X` is *directed open* if every directed set converging to a point of `V`
intersects `V`. -/
def IsDirectedOpen (V : Set X) : Prop :=
  ∀ ⦃D : Set X⦄ ⦃x : X⦄, DirectedConverges D x → x ∈ V → (D ∩ V).Nonempty

/-- Unfolding equation for `TopologicalSpace.IsDirectedOpen`. -/
theorem isDirectedOpen_def (V : Set X) :
    IsDirectedOpen V =
      (∀ ⦃D : Set X⦄ ⦃x : X⦄, DirectedConverges D x → x ∈ V → (D ∩ V).Nonempty) :=
  rfl

/-- Characterization of `TopologicalSpace.IsDirectedOpen`. -/
@[simp, grind =]
theorem isDirectedOpen_iff {V : Set X} :
    IsDirectedOpen V ↔
      ∀ ⦃D : Set X⦄ ⦃x : X⦄, DirectedConverges D x → x ∈ V → (D ∩ V).Nonempty :=
  Iff.rfl

/-- Every open set is directed open. -/
theorem _root_.IsOpen.isDirectedOpen {V : Set X} (hV : IsOpen V) : IsDirectedOpen V :=
  fun _ _ hDx hxV ↦ hDx.2 V hV hxV

/-- Every directed-open set is saturated (an upper set in the specialization preorder). -/
theorem IsDirectedOpen.stableUnderGeneralization {V : Set X} (hV : IsDirectedOpen V) :
    StableUnderGeneralization V := by
  intro x y hxy hxV
  obtain ⟨z, hz, hzV⟩ := hV (directedConverges_singleton_of_specializes hxy) hxV
  rwa [mem_singleton_iff.mp hz] at hzV

/-- `Set.univ` is directed open. -/
theorem isDirectedOpen_univ : IsDirectedOpen (Set.univ : Set X) :=
  isOpen_univ.isDirectedOpen

/-- Binary intersections preserve `TopologicalSpace.IsDirectedOpen`. -/
theorem IsDirectedOpen.inter {U V : Set X} (hU : IsDirectedOpen U) (hV : IsDirectedOpen V) :
    IsDirectedOpen (U ∩ V) := by
  intro D x hDx ⟨hxU, hxV⟩
  obtain ⟨d₁, hd₁D, hd₁U⟩ := hU hDx hxU
  obtain ⟨d₂, hd₂D, hd₂V⟩ := hV hDx hxV
  obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDx.1.directedOn d₁ hd₁D d₂ hd₂D
  exact ⟨d, hdD, hU.stableUnderGeneralization hd₁d hd₁U, hV.stableUnderGeneralization hd₂d hd₂V⟩

/-- Arbitrary unions preserve `TopologicalSpace.IsDirectedOpen`. -/
theorem isDirectedOpen_sUnion {𝒮 : Set (Set X)} (h𝒮 : ∀ U ∈ 𝒮, IsDirectedOpen U) :
    IsDirectedOpen (⋃₀ 𝒮) := by
  intro D x hDx ⟨U, hU𝒮, hxU⟩
  obtain ⟨d, hdD, hdU⟩ := h𝒮 U hU𝒮 hDx hxU
  exact ⟨d, hdD, U, hU𝒮, hdU⟩

/-- Preimages under continuous maps preserve `TopologicalSpace.IsDirectedOpen`. -/
theorem IsDirectedOpen.preimage {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {V : Set Y} (hV : IsDirectedOpen V) : IsDirectedOpen (f ⁻¹' V) := by
  intro D x hDx hfxV
  obtain ⟨_, ⟨d, hdD, rfl⟩, hfdV⟩ := hV (hDx.image hf) hfxV
  exact ⟨d, hdD, hfdV⟩

end CoreDefs

section SpaceClasses

/-- A topological space `X` is a *directed space* if it is $T_0$ and every directed-open subset of
`X` is open. -/
class IsDirectedSpace (X : Type*) [TopologicalSpace X] : Prop extends T0Space X where
  /-- Every directed-open set is open. -/
  isOpen_of_isDirectedOpen : ∀ ⦃V : Set X⦄, IsDirectedOpen V → IsOpen V

/-- Unfolding characterization of `TopologicalSpace.IsDirectedSpace`. -/
@[simp, grind =]
theorem isDirectedSpace_iff (X : Type*) [TopologicalSpace X] :
    IsDirectedSpace X ↔ T0Space X ∧ ∀ ⦃V : Set X⦄, IsDirectedOpen V → IsOpen V :=
  ⟨fun h ↦ ⟨h.toT0Space, h.isOpen_of_isDirectedOpen⟩, fun ⟨h1, h2⟩ ↦ @IsDirectedSpace.mk X _ h1 h2⟩

/-- In a directed space, a set is open if and only if it is directed open. -/
theorem isOpen_iff_isDirectedOpen {X : Type*} [TopologicalSpace X] [IsDirectedSpace X]
    {V : Set X} :
    IsOpen V ↔ IsDirectedOpen V :=
  ⟨IsOpen.isDirectedOpen, fun hV ↦ IsDirectedSpace.isOpen_of_isDirectedOpen hV⟩

/-- Characterization of `TopologicalSpace.IsCSpace` via `nhdsKer`: for every `x : X` and open
neighborhood `U` of `x`, there exists `y ∈ U` such that `x ∈ interior (nhdsKer {y})` (meaning
`x ∈ int(↑y)`). -/
theorem isCSpace_iff_nhdsKer (X : Type*) [TopologicalSpace X] :
    IsCSpace X ↔
      ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U → ∃ y ∈ U, x ∈ interior (nhdsKer ({y} : Set X)) := by
  have hker : ∀ y : X, nhdsKer ({y} : Set X) = {z : X | z ⤳ y} := fun y ↦ by
    ext z
    exact mem_nhdsKer_singleton
  simp_rw [isCSpace_iff, hker]

/-- In any $c$-space `X`, for every open neighborhood `U` of `x`, there exists `y ∈ U` such that
`x ∈ interior (nhdsKer {y})`. -/
theorem IsCSpace.exists_mem_interior_nhdsKer {X : Type*} [TopologicalSpace X] [IsCSpace X]
    {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y ∈ U, x ∈ interior (nhdsKer ({y} : Set X)) :=
  (isCSpace_iff_nhdsKer X).mp ‹_› hU hxU

/-- A topological space `X` is *locally finitary compact* if it is $T_0$ and for every `x : X` and
open neighborhood `U` of `x`, there exists a finite subset `F ⊆ U` such that
`x ∈ interior (nhdsKer F)` (meaning `x ∈ int(↑F)`). -/
class IsLocallyFinitaryCompact (X : Type*) [TopologicalSpace X] : Prop extends T0Space X where
  /-- For every open neighborhood `U` of `x`, there is a finite `F ⊆ U` with `x ∈ int(↑F)`. -/
  exists_finite_subset_interior_nhdsKer :
    ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U →
      ∃ F ⊆ U, F.Finite ∧ x ∈ interior (nhdsKer F)

/-- Unfolding characterization of `TopologicalSpace.IsLocallyFinitaryCompact`. -/
@[simp, grind =]
theorem isLocallyFinitaryCompact_iff (X : Type*) [TopologicalSpace X] :
    IsLocallyFinitaryCompact X ↔
      T0Space X ∧
        ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U →
          ∃ F ⊆ U, F.Finite ∧ x ∈ interior (nhdsKer F) :=
  ⟨fun h ↦ ⟨h.toT0Space, h.exists_finite_subset_interior_nhdsKer⟩,
    fun ⟨h1, h2⟩ ↦ @IsLocallyFinitaryCompact.mk X _ h1 h2⟩

end SpaceClasses

section HierarchyAndExamples

/-- Every $T_0$ $c$-space is locally finitary compact (taking the singleton finite set `{y}`). -/
instance IsLocallyFinitaryCompact.of_isCSpace (X : Type*) [TopologicalSpace X] [T0Space X]
    [IsCSpace X] : IsLocallyFinitaryCompact X where
  exists_finite_subset_interior_nhdsKer x U hU hxU := by
    obtain ⟨y, hyU, hxy⟩ := IsCSpace.exists_mem_interior_nhdsKer hU hxU
    exact ⟨{y}, singleton_subset_iff.mpr hyU, finite_singleton y, hxy⟩

/-- Every Alexandrov-discrete space is a $c$-space (taking `y = x`). -/
theorem IsCSpace.of_alexandrovDiscrete (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] : IsCSpace X :=
  inferInstance

/-- Every locally finitary compact space is a directed space. -/
instance IsDirectedSpace.of_isLocallyFinitaryCompact (X : Type*) [TopologicalSpace X]
    [IsLocallyFinitaryCompact X] : IsDirectedSpace X where
  isOpen_of_isDirectedOpen V hV := by
    rw [isOpen_iff_mem_nhds]
    intro x hxV
    by_contra hnot
    let ℱ : Set (Set (Specialization X)) :=
      {F : Set (Specialization X) | F.Finite ∧ x ∈ interior (nhdsKer (Specialization.ofEquiv '' F))}
    have hℱne : ℱ.Nonempty := by
      obtain ⟨F, _, hFfin, hxF⟩ :=
        IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer isOpen_univ (mem_univ x)
      refine ⟨Specialization.toEquiv '' F, hFfin.image _, ?_⟩
      have himg : Specialization.ofEquiv '' (Specialization.toEquiv '' F) = F := by
        ext z; simp
      rwa [himg]
    have hℱfin : ∀ F ∈ ℱ, F.Finite := fun _ hF ↦ hF.1
    have hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
        F₃ ⊆ (upperClosure F₁ : Set (Specialization X)) ∩ (upperClosure F₂ : Set _) := by
      intro F₁ hF₁ F₂ hF₂
      let U : Set X := interior (nhdsKer (Specialization.ofEquiv '' F₁)) ∩
        interior (nhdsKer (Specialization.ofEquiv '' F₂))
      have hUopen : IsOpen U := isOpen_interior.inter isOpen_interior
      have hxU : x ∈ U := ⟨hF₁.2, hF₂.2⟩
      obtain ⟨F₃, hF₃U, hF₃fin, hxF₃⟩ :=
        IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hUopen hxU
      refine ⟨Specialization.toEquiv '' F₃, ⟨hF₃fin.image _, ?_⟩, ?_⟩
      · have himg : Specialization.ofEquiv '' (Specialization.toEquiv '' F₃) = F₃ := by
          ext z; simp
        rwa [himg]
      · rintro _ ⟨y, hyF₃, rfl⟩
        have hyU := hF₃U hyF₃
        have h_mem : ∀ (G : Set (Specialization X)),
            y ∈ nhdsKer (Specialization.ofEquiv '' G) →
            Specialization.toEquiv y ∈ (upperClosure G : Set (Specialization X)) := by
          intro G hyG
          rw [mem_nhdsKer_iff_specializes] at hyG
          obtain ⟨_, ⟨g, hgG, rfl⟩, hyg⟩ := hyG
          exact mem_upperClosure.mpr ⟨g, hgG, Specialization.ofEquiv_specializes_ofEquiv.mp hyg⟩
        exact ⟨h_mem F₁ (interior_subset hyU.1), h_mem F₂ (interior_subset hyU.2)⟩
    have hVlow : IsLowerSet ((Specialization.ofEquiv ⁻¹' V)ᶜ : Set (Specialization X)) := by
      rw [← isUpperSet_compl, compl_compl]
      exact PaperLib.TopologicalSpace.Specialization.isUpperSet_ofEquiv_preimage_iff.mpr
        hV.stableUnderGeneralization
    have hhit : ∀ F ∈ ℱ,
        (((Specialization.ofEquiv ⁻¹' V)ᶜ : Set (Specialization X)) ∩
          (upperClosure F : Set (Specialization X))).Nonempty := by
      intro F hF
      by_contra! hemp
      apply hnot
      refine mem_nhds_iff.mpr ⟨interior (nhdsKer (Specialization.ofEquiv '' F)), ?_,
        isOpen_interior, hF.2⟩
      intro y hy
      by_contra hyV
      have hy_upper : Specialization.toEquiv y ∈ (upperClosure F : Set (Specialization X)) := by
        obtain ⟨_, ⟨f, hfF, rfl⟩, hyf⟩ := mem_nhdsKer_iff_specializes.mp (interior_subset hy)
        exact mem_upperClosure.mpr ⟨f, hfF, Specialization.ofEquiv_specializes_ofEquiv.mp hyf⟩
      have hmem : Specialization.toEquiv y ∈
          (Specialization.ofEquiv ⁻¹' V)ᶜ ∩ (upperClosure F : Set (Specialization X)) :=
        ⟨hyV, hy_upper⟩
      rw [hemp] at hmem
      exact hmem
    obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
      Order.exists_directedOn_inter_of_filtered_finite hℱne hℱfin hℱfilt hVlow hhit
    have hDx : DirectedConverges (Specialization.ofEquiv '' D) x := by
      refine ⟨isDirectedSet_iff_specialization.mpr ⟨by simpa using hDne, by simpa using hDdir⟩,
        fun U hU hxU ↦ ?_⟩
      obtain ⟨F, hFU, hFfin, hxF⟩ :=
        IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hU hxU
      have hFmem : Specialization.toEquiv '' F ∈ ℱ := ⟨hFfin.image _, by
        have himg : Specialization.ofEquiv '' (Specialization.toEquiv '' F) = F := by
          ext z; simp
        rwa [himg]⟩
      obtain ⟨d, hdD, hdF⟩ := hDhit _ hFmem
      obtain ⟨_, ⟨f, hfF, rfl⟩, hfd⟩ := mem_upperClosure.mp hdF
      have hfsp : Specialization.ofEquiv d ⤳ f := Specialization.ofEquiv_specializes_ofEquiv.mpr hfd
      exact ⟨Specialization.ofEquiv d, mem_image_of_mem _ hdD, hfsp.mem_open hU (hFU hfF)⟩
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdV⟩ := hV hDx hxV
    exact (hDsub hdD).1 hdV

/-- Every $T_0$ $c$-space is a directed space. -/
instance IsDirectedSpace.of_isCSpace (X : Type*) [TopologicalSpace X] [T0Space X] [IsCSpace X] :
    IsDirectedSpace X :=
  IsDirectedSpace.of_isLocallyFinitaryCompact X

/-- Every poset equipped with the Scott topology is a directed space. -/
theorem IsDirectedSpace.of_isScott (P : Type*) [PartialOrder P] [TopologicalSpace P]
    [Topology.IsScott P univ] : IsDirectedSpace P := by
  refine @IsDirectedSpace.mk P _ inferInstance fun V hV ↦ ?_
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  have hV_upper : IsUpperSet V := by
    intro a b hab haV
    have hsp : b ⤳ a :=
      specializes_iff_mem_closure.mpr
        (Topology.IsScott.closure_singleton (α := P) ▸ mem_Iic.mpr hab)
    exact hV.stableUnderGeneralization hsp haV
  refine ⟨hV_upper, fun D hDne hDdir u hDlub huV ↦ ?_⟩
  have hDu : DirectedConverges D u := by
    refine ⟨⟨hDne, fun x hx y hy ↦ ?_⟩, fun U hU huU ↦ ?_⟩
    · obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x hx y hy
      exact ⟨z, hzD,
        specializes_iff_mem_closure.mpr
          (Topology.IsScott.closure_singleton (α := P) (a := z) ▸ mem_Iic.mpr hxz),
        specializes_iff_mem_closure.mpr
          (Topology.IsScott.closure_singleton (α := P) (a := z) ▸ mem_Iic.mpr hyz)⟩
    · have hUinacc := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (D := univ).mp hU).2
      exact (dirSupInaccOn_univ.mp hUinacc) hDne hDdir hDlub huU
  exact hV hDu huV

/-- A directed space is a Scott space (i.e. its specialization poset is a dcpo and its topology is
the Scott topology on its specialization order) if and only if it is a $d$-space. -/
theorem isScott_iff_isDSpace (X : Type*) [TopologicalSpace X] [IsDirectedSpace X] :
    (Order.IsDirectedComplete (Specialization X) ∧
      @Topology.IsScott (Specialization X) univ _
        (TopologicalSpace.induced Specialization.ofEquiv ‹TopologicalSpace X›)) ↔ IsDSpace X := by
  let tInd : TopologicalSpace (Specialization X) :=
    TopologicalSpace.induced Specialization.ofEquiv ‹TopologicalSpace X›
  have hT0 : T0Space X := inferInstance
  constructor
  · rintro ⟨_, hScott⟩
    refine (isDSpace_iff_isDirectedComplete_and_isOpen_scott (X := X)).mpr ⟨‹_›, fun U hU ↦ ?_⟩
    have hU' : IsOpen[tInd] (Specialization.ofEquiv ⁻¹' U) := isOpen_induced_iff.mpr ⟨U, hU, rfl⟩
    rwa [← @Topology.IsScott.topology_eq (Specialization X) univ _ tInd hScott]
  · intro hD
    obtain ⟨hdc, hopen_scott⟩ := (isDSpace_iff_isDirectedComplete_and_isOpen_scott (X := X)).mp hD
    refine ⟨hdc, @Topology.IsScott.mk (Specialization X) univ _ tInd ?_⟩
    ext S
    constructor
    · intro hS
      obtain ⟨U, hUopen, rfl⟩ := isOpen_induced_iff.mp hS
      exact hopen_scott U hUopen
    · intro hSscott
      let U : Set X := Specialization.toEquiv ⁻¹' S
      change IsOpen[tInd] S
      suffices IsOpen U from isOpen_induced_iff.mpr ⟨U, this, rfl⟩
      apply IsDirectedSpace.isOpen_of_isDirectedOpen
      intro D x hDx hxU
      obtain ⟨hDne, hDdir⟩ := isDirectedSet_iff_specialization.mp hDx.1
      have hDne' : (Specialization.toEquiv '' D).Nonempty := hDne.image _
      have hDdir' : DirectedOn (· ≤ ·) (Specialization.toEquiv '' D) := by
        rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
        obtain ⟨c, hcD, hac, hbc⟩ :=
          hDdir (Specialization.toEquiv a) haD (Specialization.toEquiv b) hbD
        exact ⟨Specialization.toEquiv c, mem_image_of_mem _ hcD, hac, hbc⟩
      obtain ⟨b, hb⟩ := @Order.IsDirectedComplete.exists_isLUB (Specialization X) _ hdc
        (Specialization.toEquiv '' D) hDne' hDdir'
      by_contra! hdisj
      have h_no_mem : ∀ d ∈ D, d ∉ U := fun d hdD hdU ↦ by
        have hmem : d ∈ D ∩ U := ⟨hdD, hdU⟩
        rw [hdisj] at hmem
        exact hmem
      have hb_not_S : b ∉ S := by
        intro hbS
        let : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) univ
        have : Topology.IsScott (Specialization X) univ := ⟨rfl⟩
        have hSinacc := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
          (D := univ).mp hSscott).2
        obtain ⟨d', hd', hd'S⟩ := (dirSupInaccOn_univ.mp hSinacc) hDne' hDdir' hb hbS
        obtain ⟨d, hdD, rfl⟩ := hd'
        exact h_no_mem d hdD hd'S
      have h_open_compl : IsOpen (closure ({Specialization.ofEquiv b} : Set X))ᶜ :=
        isClosed_closure.isOpen_compl
      have hx_mem_compl : x ∈ (closure ({Specialization.ofEquiv b} : Set X))ᶜ := by
        intro hxb
        have hxb_le : Specialization.toEquiv x ≤ b :=
          Specialization.ofEquiv_specializes_ofEquiv.mp (specializes_iff_mem_closure.mpr hxb)
        let : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) univ
        have : Topology.IsScott (Specialization X) univ := ⟨rfl⟩
        have hSup : IsUpperSet S := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hSscott
        exact hb_not_S (hSup hxb_le hxU)
      obtain ⟨d, hdD, hd_compl⟩ := hDx.2 _ h_open_compl hx_mem_compl
      apply hd_compl
      exact specializes_iff_mem_closure.mp
        (Specialization.ofEquiv_specializes_ofEquiv.mpr (hb.1 (mem_image_of_mem _ hdD)))

end HierarchyAndExamples

section ProductPermanence

/-- The binary product of two $c$-spaces is a $c$-space. -/
instance IsCSpace.prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [IsCSpace X] [IsCSpace Y] : IsCSpace (X × Y) := by
  rw [isCSpace_iff_nhdsKer]
  intro p U hU hpU
  obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hsub⟩ := isOpen_prod_iff.mp hU p.1 p.2 hpU
  obtain ⟨y₁, hy₁U₁, hp₁int⟩ := IsCSpace.exists_mem_interior_nhdsKer hU₁ hp₁
  obtain ⟨y₂, hy₂U₂, hp₂int⟩ := IsCSpace.exists_mem_interior_nhdsKer hU₂ hp₂
  refine ⟨(y₁, y₂), hsub ⟨hy₁U₁, hy₂U₂⟩, ?_⟩
  have hprod_eq : (nhdsKer ({(y₁, y₂)} : Set (X × Y))) =
      nhdsKer ({y₁} : Set X) ×ˢ nhdsKer ({y₂} : Set Y) := by
    ext ⟨a, b⟩
    simp only [mem_nhdsKer_singleton, mem_prod, specializes_prod]
  rw [hprod_eq, interior_prod_eq]
  exact ⟨hp₁int, hp₂int⟩

/-- The binary product of two locally finitary compact spaces is locally finitary compact. -/
instance IsLocallyFinitaryCompact.prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [IsLocallyFinitaryCompact X] [IsLocallyFinitaryCompact Y] :
    IsLocallyFinitaryCompact (X × Y) where
  exists_finite_subset_interior_nhdsKer p U hU hpU := by
    obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hsub⟩ := isOpen_prod_iff.mp hU p.1 p.2 hpU
    obtain ⟨F₁, hF₁U₁, hF₁fin, hp₁int⟩ :=
      IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hU₁ hp₁
    obtain ⟨F₂, hF₂U₂, hF₂fin, hp₂int⟩ :=
      IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hU₂ hp₂
    refine ⟨F₁ ×ˢ F₂, fun ⟨a, b⟩ hab ↦ hsub ⟨hF₁U₁ hab.1, hF₂U₂ hab.2⟩,
      hF₁fin.prod hF₂fin, ?_⟩
    have hprod_eq : nhdsKer (F₁ ×ˢ F₂) = nhdsKer F₁ ×ˢ nhdsKer F₂ := by
      ext ⟨a, b⟩
      simp only [mem_nhdsKer_iff_specializes, mem_prod, Prod.exists, specializes_prod]
      exact ⟨fun ⟨x₁, x₂, ⟨hx₁, hx₂⟩, ha, hb⟩ ↦ ⟨⟨x₁, hx₁, ha⟩, ⟨x₂, hx₂, hb⟩⟩,
        fun ⟨⟨x₁, hx₁, ha⟩, ⟨x₂, hx₂, hb⟩⟩ ↦ ⟨x₁, x₂, ⟨hx₁, hx₂⟩, ha, hb⟩⟩
    rw [hprod_eq, interior_prod_eq]
    exact ⟨hp₁int, hp₂int⟩

/-- Scott spaces of continuous preorders are $c$-spaces. -/
theorem IsCSpace.of_isScott_isContinuousPreorder (P : Type*) [PartialOrder P]
    [TopologicalSpace P] [Topology.IsScott P univ] [Order.IsContinuousPreorder P] :
    IsCSpace P := by
  rw [isCSpace_iff_nhdsKer]
  intro x U hU hxU
  obtain ⟨y, hyU, hyx⟩ := (Topology.IsScott.isOpen_iff_wayBelow.mp hU).2 x hxU
  refine ⟨y, hyU, mem_interior.mpr ⟨Order.wayBelowIoi y, fun z hz ↦ ?_,
    Topology.IsScott.isOpen_wayBelowIoi y, hyx⟩⟩
  rw [mem_nhdsKer_singleton, specializes_iff_mem_closure, Topology.IsScott.closure_singleton,
    mem_Iic]
  exact hz.le_of_preorder

/-- Scott spaces of quasicontinuous dcpos are locally finitary compact. -/
theorem IsLocallyFinitaryCompact.of_isScott_isQuasicontinuous (P : Type*) [PartialOrder P]
    [TopologicalSpace P] [Topology.IsScott P univ] [Order.IsDirectedComplete P]
    [Order.IsQuasicontinuous P] : IsLocallyFinitaryCompact P where
  exists_finite_subset_interior_nhdsKer x U hU hxU := by
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ := Order.IsQuasicontinuous.exists_filtered_finite x
    have h_ex : ∃ F ∈ ℱ, F ⊆ U := by
      by_contra! hnot
      have hhit : ∀ F ∈ ℱ, (Uᶜ ∩ (upperClosure F : Set P)).Nonempty := by
        intro F hF
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hnot F hF
        intro y hyF
        by_contra hyU
        have hy_mem : y ∈ Uᶜ ∩ (upperClosure F : Set P) := ⟨hyU, subset_upperClosure hyF⟩
        rw [hemp] at hy_mem
        exact hy_mem
      have hUclow : IsLowerSet (Uᶜ : Set P) :=
        fun _ _ hab ha hb ↦ ha ((Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU) hab hb)
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ := Order.exists_directedOn_inter_of_filtered_finite
        hℱne (fun F hF ↦ (hℱprop F hF).2.1) hℱfilt hUclow hhit
      obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
      have hxu : x ≤ u := hℱinter (mem_iInter₂.mpr fun F hF ↦ by
        obtain ⟨d, hdD, hdF⟩ := hDhit F hF
        exact (upperClosure F).upper (hu.1 hdD) hdF)
      have huU : u ∈ U := (Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU) hxu hxU
      have hU_inacc := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (D := univ).mp hU).2
      obtain ⟨d, hdD, hdU⟩ := (dirSupInaccOn_univ.mp hU_inacc) hDne hDdir hu huU
      exact (hDsub hdD).1 hdU
    obtain ⟨F, hF, hFU⟩ := h_ex
    obtain ⟨_, hFfin, hFx⟩ := hℱprop F hF
    refine ⟨F, hFU, hFfin, mem_interior.mpr ⟨{z : P | Order.SetWayBelow F {z}}, ?_, ?_, hFx⟩⟩
    · intro z hz
      obtain ⟨f, hfF, hfz⟩ := mem_upperClosure.mp (hz.subset_upperClosure (mem_singleton z))
      exact mem_nhdsKer_iff_specializes.mpr ⟨f, hfF,
        specializes_iff_mem_closure.mpr (Topology.IsScott.closure_singleton (α := P) ▸ hfz)⟩
    · rw [Topology.IsScott.topology_eq P univ]
      exact Topology.IsScott.isOpen_setOf_setWayBelow F

end ProductPermanence

section LawsonAndQuasicontinuousBridge

open Topology

universe u

/-- A map `f : X × Y → Z` is *separately continuous* if `f · y` and `f x ·` are continuous for
all `y : Y` and `x : X`. -/
def SeparatelyContinuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X × Y → Z) : Prop :=
  (∀ y : Y, Continuous fun x : X ↦ f (x, y)) ∧ (∀ x : X, Continuous fun y : Y ↦ f (x, y))

lemma separatelyContinuous_def {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X × Y → Z) :
    SeparatelyContinuous f =
      ((∀ y : Y, Continuous fun x : X ↦ f (x, y)) ∧
        (∀ x : X, Continuous fun y : Y ↦ f (x, y))) :=
  rfl

@[simp, grind =]
lemma separatelyContinuous_iff {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X × Y → Z) :
    SeparatelyContinuous f ↔
      ((∀ y : Y, Continuous fun x : X ↦ f (x, y)) ∧
        (∀ x : X, Continuous fun y : Y ↦ f (x, y))) :=
  Iff.rfl

/-- Any jointly continuous map on a product is separately continuous. -/
theorem Continuous.separatelyContinuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X × Y → Z} (hf : Continuous f) : SeparatelyContinuous f :=
  ⟨fun y ↦ hf.comp (Continuous.prodMk_left y), fun x ↦ hf.comp (Continuous.prodMk_right x)⟩

/-- **Lawson's Theorem (`[Lawson85]`, forward direction)**: if `E` is locally finitary compact, then
every separately continuous map `f : X × E → Z` into any topological space `Z` is jointly
continuous. -/
theorem continuous_of_separatelyContinuous_of_isLocallyFinitaryCompact {X E Z : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Z]
    [IsLocallyFinitaryCompact E] {f : X × E → Z} (hf : SeparatelyContinuous f) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, e⟩ W hW
  obtain ⟨U, hUW, hUopen, hfeU⟩ := mem_nhds_iff.mp hW
  have hUe : IsOpen ((fun y : E ↦ f (x, y)) ⁻¹' U) := hUopen.preimage (hf.2 x)
  obtain ⟨F, hFU, hFfin, heF⟩ :=
    IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hUe hfeU
  let V : Set X := ⋂ y ∈ F, (fun x' : X ↦ f (x', y)) ⁻¹' U
  have hVopen : IsOpen V := hFfin.isOpen_biInter fun y _ ↦ hUopen.preimage (hf.1 y)
  have hxV : x ∈ V := mem_iInter₂.mpr fun y hyF ↦ hFU hyF
  have hnhd : V ×ˢ interior (nhdsKer F) ∈ 𝓝 (x, e) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hVopen.mem_nhds hxV) (isOpen_interior.mem_nhds heF)
  refine Filter.mem_map.mpr (Filter.mem_of_superset hnhd ?_)
  rintro ⟨x', e'⟩ ⟨hx'V, he'F⟩
  obtain ⟨y, hyF, hye'⟩ := mem_nhdsKer_iff_specializes.mp (interior_subset he'F)
  exact hUW (hye'.mem_open (hUopen.preimage (hf.2 x')) (mem_iInter₂.mp hx'V y hyF))

/-- **Lawson's Theorem (`[Lawson85]`, characterization)**: a $T_0$ space `E` is locally finitary
compact if and only if for all $T_0$ spaces `X, Z`, every separately continuous map `f : X × E → Z`
is jointly continuous. -/
theorem isLocallyFinitaryCompact_iff_continuous_of_separatelyContinuous (E : Type u)
    [TopologicalSpace E] [T0Space E] :
    IsLocallyFinitaryCompact E ↔
      ∀ (X Z : Type u) [TopologicalSpace X] [T0Space X] [TopologicalSpace Z] [T0Space Z]
        (f : X × E → Z), SeparatelyContinuous f → Continuous f := by
  constructor
  · intro _ X Z _ _ _ _ f hf
    exact continuous_of_separatelyContinuous_of_isLocallyFinitaryCompact hf
  · intro H
    refine ⟨fun e U hU heU ↦ ?_⟩
    let S (y : E) : Set (Opens E) := {W : Opens E | y ∈ W}
    let tOp : TopologicalSpace (Opens E) := TopologicalSpace.generateFrom (Set.range S)
    have hT0Op : @T0Space (Opens E) tOp := by
      refine @T0Space.mk (Opens E) tOp fun W₁ W₂ hW ↦ ?_
      ext y
      constructor
      · intro hy₁
        have hSopen : IsOpen[tOp] (S y) := TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, rfl⟩
        exact ((@inseparable_iff_specializes_and _ tOp W₁ W₂).mp hW).2.mem_open hSopen hy₁
      · intro hy₂
        have hSopen : IsOpen[tOp] (S y) := TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, rfl⟩
        exact ((@inseparable_iff_specializes_and _ tOp W₁ W₂).mp hW).1.mem_open hSopen hy₂
    let f : Opens E × E → ULift.{u} Prop := fun p ↦ ULift.up (p.2 ∈ p.1)
    have hT0Prop : T0Space (ULift.{u} Prop) := Homeomorph.ulift.{u, 0}.isEmbedding.t0Space
    have h_true_sp_false : (True : Prop) ⤳ False := by
      rw [Topology.IsUpperSet.specializes_iff_le]
      intro h
      exact False.elim h
    have h_prop_open_mem : ∀ {P : Set (ULift.{u} Prop)}, IsOpen P →
        ULift.up False ∈ P → ULift.up True ∈ P := fun {P} hP hF ↦ by
      have hpre_open : IsOpen (Homeomorph.ulift.{u, 0}.symm ⁻¹' P) :=
        hP.preimage Homeomorph.ulift.{u, 0}.symm.continuous
      have hF' : (False : Prop) ∈ Homeomorph.ulift.{u, 0}.symm ⁻¹' P := hF
      exact h_true_sp_false.mem_open hpre_open hF'
    have hf_sep : @SeparatelyContinuous (Opens E) E (ULift.{u} Prop) tOp _ _ f := by
      refine ⟨fun y ↦ continuous_def.mpr fun P hP ↦ ?_, fun W ↦ continuous_def.mpr fun P hP ↦ ?_⟩
      · by_cases hT : ULift.up True ∈ P
        · by_cases hF : ULift.up False ∈ P
          · have hpre : (fun W : Opens E ↦ f (W, y)) ⁻¹' P = Set.univ := by
              ext W; simp [f]; by_cases hy : y ∈ W <;> simp [hy, hT, hF]
            rw [hpre]; exact @isOpen_univ _ tOp
          · have hpre : (fun W : Opens E ↦ f (W, y)) ⁻¹' P = S y := by
              ext W; simp [f, S]; by_cases hy : y ∈ W <;> simp [hy, hT, hF]
            rw [hpre]; exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, rfl⟩
        · have hF : ULift.up False ∉ P := fun hF ↦ hT (h_prop_open_mem hP hF)
          have hpre : (fun W : Opens E ↦ f (W, y)) ⁻¹' P = ∅ := by
            ext W; simp [f]; by_cases hy : y ∈ W <;> simp [hy, hT, hF]
          rw [hpre]; exact @isOpen_empty _ tOp
      · by_cases hT : ULift.up True ∈ P
        · by_cases hF : ULift.up False ∈ P
          · have hpre : (fun y : E ↦ f (W, y)) ⁻¹' P = Set.univ := by
              ext y; simp [f]; by_cases hy : y ∈ W <;> simp [hy, hT, hF]
            rw [hpre]; exact isOpen_univ
          · have hpre : (fun y : E ↦ f (W, y)) ⁻¹' P = (W : Set E) := by
              ext y; simp [f]; by_cases hy : y ∈ W <;> simp [hy, hT, hF]
            rw [hpre]; exact W.isOpen
        · have hF : ULift.up False ∉ P := fun hF ↦ hT (h_prop_open_mem hP hF)
          have hpre : (fun y : E ↦ f (W, y)) ⁻¹' P = ∅ := by
            ext y; simp [f]; by_cases hy : y ∈ W <;> simp [hy, hT, hF]
          rw [hpre]; exact isOpen_empty
    have hf_joint :
        @Continuous (Opens E × E) (ULift.{u} Prop)
          (@instTopologicalSpaceProd (Opens E) E tOp _) _ f :=
      @H (Opens E) (ULift.{u} Prop) tOp hT0Op _ hT0Prop f hf_sep
    let Uop : Opens E := ⟨U, hU⟩
    have hO_true : IsOpen ({ULift.up True} : Set (ULift.{u} Prop)) := by
      have h_eq_pre : ({ULift.up True} : Set (ULift.{u} Prop)) =
          Homeomorph.ulift.{u, 0} ⁻¹' ({True} : Set Prop) := by
        ext ⟨p⟩
        change (ULift.up p = ULift.up True) ↔ p = True
        simp
      rw [h_eq_pre]
      have hIci : ({True} : Set Prop) = Ici True := by ext p; simp [eq_iff_iff]
      have hopen : IsOpen ({True} : Set Prop) := by
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet, hIci]
        exact IsUpperSet.Ici True
      exact hopen.preimage Homeomorph.ulift.{u, 0}.continuous
    have hpre_open : @IsOpen (Opens E × E) (@instTopologicalSpaceProd _ _ tOp _)
        (f ⁻¹' {ULift.up True}) :=
      @IsOpen.preimage (Opens E × E) (ULift.{u} Prop) (@instTopologicalSpaceProd _ _ tOp _) _ _
        hf_joint _ hO_true
    have h_mem : (Uop, e) ∈ f ⁻¹' {ULift.up True} := by simp [f, Uop, heU]
    obtain ⟨𝒢, V, h𝒢open, hVopen, hUop𝒢, heV, h𝒢Vsub⟩ :=
      (@isOpen_prod_iff (Opens E) E tOp _ _).mp hpre_open Uop e h_mem
    obtain ⟨_, ⟨F_sets, ⟨hF_fin, hF_sub⟩, rfl⟩, hUopF, hF𝒢⟩ :=
      (@isTopologicalBasis_of_subbasis (Opens E) tOp (Set.range S) rfl).isOpen_iff.mp
        h𝒢open Uop hUop𝒢
    have h_ex : ∀ A ∈ F_sets, ∃ y ∈ U, S y = A := fun A hA ↦ by
      obtain ⟨y, hy⟩ := hF_sub hA
      have hyUop : Uop ∈ A := (mem_sInter.mp hUopF) A hA
      rw [← hy] at hyUop
      exact ⟨y, hyUop, hy⟩
    let φ : Set (Opens E) → E := fun A ↦ by
      classical
      exact if hA : A ∈ F_sets then (h_ex A hA).choose else e
    have hgU : ∀ A ∈ F_sets, φ A ∈ U := fun A hA ↦ by
      have hφ : φ A = (h_ex A hA).choose := dite_eq_left hA
      rw [hφ]
      exact (h_ex A hA).choose_spec.1
    have hgS : ∀ A ∈ F_sets, S (φ A) = A := fun A hA ↦ by
      have hφ : φ A = (h_ex A hA).choose := dite_eq_left hA
      rw [hφ]
      exact (h_ex A hA).choose_spec.2
    let F : Set E := φ '' F_sets
    have hFU : F ⊆ U := by
      rintro _ ⟨A, hAF, rfl⟩
      exact hgU A hAF
    have hFfin : F.Finite := hF_fin.image φ
    refine ⟨F, hFU, hFfin, mem_interior.mpr ⟨V, ?_, hVopen, heV⟩⟩
    intro z hzV
    rw [mem_nhdsKer_iff_specializes]
    by_contra! hmiss
    let Wz : Opens E := ⟨(closure ({z} : Set E))ᶜ, isClosed_closure.isOpen_compl⟩
    have hWz_mem : Wz ∈ ⋂₀ F_sets := by
      rw [mem_sInter]
      intro A hAF
      rw [← hgS A hAF]
      change φ A ∈ (closure ({z} : Set E))ᶜ
      rw [mem_compl_iff, ← specializes_iff_mem_closure]
      exact hmiss (φ A) (mem_image_of_mem φ hAF)
    have hWz_res : f (Wz, z) = ULift.up True :=
      @h𝒢Vsub (Wz, z) ⟨hF𝒢 hWz_mem, hzV⟩
    have hzWz : z ∈ Wz := by
      simpa [f] using congrArg ULift.down hWz_res
    exact hzWz (subset_closure (mem_singleton z))

/-- **Lawson's Theorem (`[Lawson85]`, equivalence form)**: for a locally finitary compact space `E`
and any topological spaces `X, Z`, a map `f : X × E → Z` is jointly continuous if and only if it is
separately continuous. -/
theorem continuous_iff_separatelyContinuous_of_isLocallyFinitaryCompact {X E Z : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Z] [IsLocallyFinitaryCompact E]
    {f : X × E → Z} :
    Continuous f ↔ SeparatelyContinuous f :=
  ⟨Continuous.separatelyContinuous,
    continuous_of_separatelyContinuous_of_isLocallyFinitaryCompact⟩

/-- If `X` is a $c$-space and `Y, Z` are topological spaces, a map `f : X × Y → Z` is jointly
continuous if and only if it is separately continuous. -/
theorem continuous_iff_separatelyContinuous_of_isCSpace {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [IsCSpace X] {f : X × Y → Z} :
    Continuous f ↔ SeparatelyContinuous f := by
  refine ⟨Continuous.separatelyContinuous, fun hf ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩ W hW
  obtain ⟨U, hUW, hUopen, hfxyU⟩ := mem_nhds_iff.mp hW
  have hUx : IsOpen ((fun x' : X ↦ f (x', y)) ⁻¹' U) := hUopen.preimage (hf.1 y)
  obtain ⟨x₀, hx₀U, hxx₀⟩ := IsCSpace.exists_mem_interior_nhdsKer hUx hfxyU
  let V : Set Y := (fun y' : Y ↦ f (x₀, y')) ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage (hf.2 x₀)
  have hyV : y ∈ V := hx₀U
  have hnhd : interior (nhdsKer ({x₀} : Set X)) ×ˢ V ∈ 𝓝 (x, y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (isOpen_interior.mem_nhds hxx₀) (hVopen.mem_nhds hyV)
  refine Filter.mem_map.mpr (Filter.mem_of_superset hnhd ?_)
  rintro ⟨x', y'⟩ ⟨hx'x₀, hy'V⟩
  have hsp : x' ⤳ x₀ := mem_nhdsKer_singleton.mp (interior_subset hx'x₀)
  exact hUW (hsp.mem_open (hUopen.preimage (hf.1 y')) hy'V)

/-- Every locally finitary compact $d$-space is a quasicontinuous dcpo under its specialization
order (equipped with the Scott topology). -/
theorem isQuasicontinuous_specialization_of_isLocallyFinitaryCompact (X : Type*)
    [TopologicalSpace X] [IsLocallyFinitaryCompact X] [IsDSpace X] :
    Order.IsQuasicontinuous (Specialization X) := by
  have hDir : IsDirectedSpace X := inferInstance
  obtain ⟨hdc, hScott⟩ := (isScott_iff_isDSpace X).mpr ‹_›
  let tInd : TopologicalSpace (Specialization X) :=
    TopologicalSpace.induced Specialization.ofEquiv ‹TopologicalSpace X›
  have hScott_eq : @Topology.scott (Specialization X) Set.univ _ = tInd :=
    (@Topology.IsScott.topology_eq (Specialization X) Set.univ _ tInd hScott).symm
  refine ⟨fun x ↦ ?_⟩
  let ℱ : Set (Set (Specialization X)) :=
    {F : Set (Specialization X) | F.Nonempty ∧ F.Finite ∧
      Specialization.ofEquiv x ∈ interior (nhdsKer (Specialization.ofEquiv '' F))}
  have hℱne : ℱ.Nonempty := by
    obtain ⟨F, _, hFfin, hxF⟩ := IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer
      (X := X) isOpen_univ (mem_univ (Specialization.ofEquiv x))
    have hFne : F.Nonempty := by
      obtain ⟨y, hyF, _⟩ := mem_nhdsKer_iff_specializes.mp (interior_subset hxF)
      exact ⟨y, hyF⟩
    refine ⟨Specialization.toEquiv '' F, hFne.image _, hFfin.image _, ?_⟩
    have himg : Specialization.ofEquiv '' (Specialization.toEquiv '' F) = F := by
      ext z; simp
    rwa [himg]
  have h_wb : ∀ F : Set (Specialization X),
      Specialization.ofEquiv x ∈ interior (nhdsKer (Specialization.ofEquiv '' F)) →
      Order.SetWayBelow F {x} := by
    intro F hxF
    apply Order.SetWayBelow.of_mem_interior_scott
    rw [hScott_eq]
    have himg : (upperClosure F : Set (Specialization X)) =
        Specialization.ofEquiv ⁻¹' nhdsKer (Specialization.ofEquiv '' F) := by
      ext z
      rw [mem_preimage, mem_nhdsKer_iff_specializes]
      constructor
      · intro hz
        obtain ⟨f, hfF, hfz⟩ := mem_upperClosure.mp hz
        exact ⟨Specialization.ofEquiv f, mem_image_of_mem _ hfF,
          Specialization.ofEquiv_specializes_ofEquiv.mpr hfz⟩
      · rintro ⟨_, ⟨f, hfF, rfl⟩, hzf⟩
        exact mem_upperClosure.mpr ⟨f, hfF, Specialization.ofEquiv_specializes_ofEquiv.mp hzf⟩
    rw [himg]
    have h_open_pre : IsOpen[tInd]
        (Specialization.ofEquiv ⁻¹' interior (nhdsKer (Specialization.ofEquiv '' F))) :=
      isOpen_induced isOpen_interior
    refine @mem_interior _ tInd _ _ |>.mpr ⟨_, preimage_mono interior_subset, h_open_pre, hxF⟩
  refine ⟨ℱ, hℱne, fun F hF ↦ ⟨hF.1, hF.2.1, h_wb F hF.2.2⟩, ?_, ?_⟩
  · intro F₁ hF₁ F₂ hF₂
    let U : Set X := interior (nhdsKer (Specialization.ofEquiv '' F₁)) ∩
      interior (nhdsKer (Specialization.ofEquiv '' F₂))
    have hUopen : IsOpen U := isOpen_interior.inter isOpen_interior
    have hxU : Specialization.ofEquiv x ∈ U := ⟨hF₁.2.2, hF₂.2.2⟩
    obtain ⟨F₃, hF₃U, hF₃fin, hxF₃⟩ :=
      IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hUopen hxU
    have hF₃ne : F₃.Nonempty := by
      obtain ⟨y, hyF₃, _⟩ := mem_nhdsKer_iff_specializes.mp (interior_subset hxF₃)
      exact ⟨y, hyF₃⟩
    refine ⟨Specialization.toEquiv '' F₃, ⟨hF₃ne.image _, hF₃fin.image _, ?_⟩, ?_⟩
    · have himg : Specialization.ofEquiv '' (Specialization.toEquiv '' F₃) = F₃ := by
        ext z; simp
      rwa [himg]
    · rintro _ ⟨y, hyF₃, rfl⟩
      have hyU := hF₃U hyF₃
      have hmem : ∀ (G : Set (Specialization X)),
          y ∈ nhdsKer (Specialization.ofEquiv '' G) →
          Specialization.toEquiv y ∈ (upperClosure G : Set (Specialization X)) := by
        intro G hyG
        obtain ⟨_, ⟨g, hgG, rfl⟩, hyg⟩ := mem_nhdsKer_iff_specializes.mp hyG
        exact mem_upperClosure.mpr ⟨g, hgG, Specialization.ofEquiv_specializes_ofEquiv.mp hyg⟩
      exact ⟨hmem F₁ (interior_subset hyU.1), hmem F₂ (interior_subset hyU.2)⟩
  · intro y hy
    by_contra hxny
    have hnot_sp : ¬ Specialization.ofEquiv y ⤳ Specialization.ofEquiv x := fun hsp ↦
      hxny (Specialization.ofEquiv_specializes_ofEquiv.mp hsp)
    let U : Set X := (closure ({Specialization.ofEquiv y} : Set X))ᶜ
    have hUopen : IsOpen U := isClosed_closure.isOpen_compl
    have hxU : Specialization.ofEquiv x ∈ U := by
      rw [mem_compl_iff, ← specializes_iff_mem_closure]
      exact hnot_sp
    obtain ⟨F, hFU, hFfin, hxF⟩ :=
      IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer hUopen hxU
    have hFne : F.Nonempty := by
      obtain ⟨z, hzF, _⟩ := mem_nhdsKer_iff_specializes.mp (interior_subset hxF)
      exact ⟨z, hzF⟩
    have hy_mem : y ∈ (upperClosure (Specialization.toEquiv '' F) : Set (Specialization X)) :=
      (mem_iInter₂.mp hy) (Specialization.toEquiv '' F)
        ⟨hFne.image _, hFfin.image _, by
          have himg : Specialization.ofEquiv '' (Specialization.toEquiv '' F) = F := by
            ext z; simp
          rwa [himg]⟩
    obtain ⟨_, ⟨f, hfF, rfl⟩, hfy⟩ := mem_upperClosure.mp hy_mem
    have hyf_sp : Specialization.ofEquiv y ⤳ f :=
      Specialization.ofEquiv_specializes_ofEquiv.mpr hfy
    exact hFU hfF hyf_sp.mem_closure

end LawsonAndQuasicontinuousBridge

section DirectedSpaceWitnesses

/-- Positive `[Nontrivial]` witness: `WithUpperSet Bool` (the Sierpiński space) is a $c$-space,
locally finitary compact, and a directed space. -/
instance instIsCSpaceWithUpperSetBool : IsCSpace (WithUpperSet Bool) :=
  @IsCSpace.of_alexandrovDiscrete _ _
    (Topology.IsUpperSet.toAlexandrovDiscrete (α := WithUpperSet Bool))

private lemma t0Space_withScott_nat : T0Space (WithScott ℕ) :=
  inferInstanceAs (T0Space (WithScott ℕ))

/-- Positive `[Nontrivial]` witness: `WithScott ℕ` is a directed space (as a Scott space). -/
instance instIsDirectedSpaceWithScottNat : IsDirectedSpace (WithScott ℕ) :=
  IsDirectedSpace.of_isScott (WithScott ℕ)

/-- Negative `[Nontrivial]` witness: `ℕ` with the cofinite topology (`CofiniteTopology ℕ`) is a
$T_1$ $d$-space that is not a directed space (every directed subset of a $T_1$ space is a singleton,
so `{0}` is directed-open without being open). -/
theorem not_isDirectedSpace_cofinite_nat : ¬ IsDirectedSpace (CofiniteTopology ℕ) := by
  intro hD
  have hT1 : T1Space (CofiniteTopology ℕ) := inferInstance
  have hDirOpen : IsDirectedOpen ({CofiniteTopology.of 0} : Set (CofiniteTopology ℕ)) := by
    intro D x hDx hx
    have hx_eq : x = CofiniteTopology.of 0 := mem_singleton_iff.mp hx
    subst hx_eq
    obtain ⟨d, hdD⟩ := hDx.1.nonempty
    have hD_sing : D = {d} := by
      ext y
      refine ⟨fun hyD ↦ ?_, fun hy ↦ mem_singleton_iff.mp hy ▸ hdD⟩
      obtain ⟨z, _, hdz, hyz⟩ := hDx.1.directedOn d hdD y hyD
      exact (specializes_iff_eq.mp hyz).symm.trans (specializes_iff_eq.mp hdz)
    subst hD_sing
    by_contra! hmiss
    have hd_ne : d ≠ CofiniteTopology.of 0 := fun heq ↦ by
      have hmem : d ∈ ({d} ∩ ({CofiniteTopology.of 0} : Set (CofiniteTopology ℕ))) :=
        ⟨mem_singleton d, heq ▸ mem_singleton _⟩
      rw [hmiss] at hmem
      exact hmem
    have hU : IsOpen ({d}ᶜ : Set (CofiniteTopology ℕ)) :=
      isClosed_singleton.isOpen_compl
    obtain ⟨_, hd_eq, hd_compl⟩ := hDx.2 _ hU (mem_compl_singleton_iff.mpr hd_ne.symm)
    rw [mem_singleton_iff.mp hd_eq] at hd_compl
    exact hd_compl (mem_singleton d)
  have hOpen := IsDirectedSpace.isOpen_of_isDirectedOpen hDirOpen
  have h_cof : ({CofiniteTopology.of 0}ᶜ : Set (CofiniteTopology ℕ)).Finite :=
    (CofiniteTopology.isOpen_iff.mp hOpen) (singleton_nonempty _)
  have h_fin_univ : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
    have huniv : (Set.univ : Set (CofiniteTopology ℕ)) =
        {CofiniteTopology.of 0} ∪ ({CofiniteTopology.of 0} : Set (CofiniteTopology ℕ))ᶜ :=
      (union_compl_self _).symm
    rw [huniv]
    exact (finite_singleton _).union h_cof
  exact Set.infinite_univ (h_fin_univ.preimage CofiniteTopology.of.injective.injOn)

end DirectedSpaceWitnesses

end TopologicalSpace
