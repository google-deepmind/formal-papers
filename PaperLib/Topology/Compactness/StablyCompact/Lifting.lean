module

public import PaperLib.Topology.DomainTopology.Rudin
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Topological Lifting and Connected Limits

This module constructs the topological lifting $X_\bot = X \sqcup \{\bot\}$
(`PaperLib.TopologicalSpace.TopLift`) of a topological space $X$, establishes its open/closed set
structure, open-embedding inclusion, specialization preorder, universal compactness,
compact-saturated subset classification, and permanence equivalences for $T_0$ separation,
quasi-sobriety, and local compactness, bundles the assignment $(-)_\bot$ into an endofunctor
`PaperLib.TopCat.liftFunctor` on `TopCat`, and proves that `PaperLib.TopCat.liftFunctor` preserves
all connected limits (including all cofiltered limits and directed projective limits indexed by
$I^{\mathrm{op}}$).

## Main definitions

- `PaperLib.TopologicalSpace.TopLift`: the disjoint union $X \sqcup \{\bot\}$ equipped with the
  lifted topology whose open sets are `Set.univ` together with `TopLift.up '' V` for open
  $V \subseteq X$.
- `PaperLib.TopologicalSpace.TopLift.map`, `PaperLib.TopologicalSpace.TopLift.homeomorphCongr`,
  `PaperLib.TopCat.liftFunctor`: functoriality of topological lifting on maps, homeomorphisms, and
  `TopCat`.

## Main results

- `PaperLib.TopologicalSpace.TopLift.isOpen_iff`,
  `PaperLib.TopologicalSpace.TopLift.isOpen_iff_preimage`,
  `PaperLib.TopologicalSpace.TopLift.isOpenEmbedding_up`: open-set characterizations and the
  canonical open embedding `TopLift.up : X → TopLift X`.
- `PaperLib.TopologicalSpace.TopLift.specializes_iff`,
  `PaperLib.TopologicalSpace.TopLift.instCompactSpace`,
  `PaperLib.TopologicalSpace.TopLift.isCompactSaturated_iff`: specialization characterization,
  unconditional compactness of `TopLift X`, and classification of compact saturated subsets of
  `TopLift X`.
- `PaperLib.TopologicalSpace.TopLift.t0Space_iff`,
  `PaperLib.TopologicalSpace.TopLift.quasiSober_iff`,
  `PaperLib.TopologicalSpace.TopLift.locallyCompactSpace_iff`: permanence equivalences between
  `TopLift X` and `X` for $T_0$ separation, quasi-sobriety, and local compactness.
- `PaperLib.Continuous.topLiftMap`: continuity of the lifted map `TopLift.map f`.
- `PaperLib.TopCat.instPreservesLimitLiftFunctor`,
  `PaperLib.TopCat.instPreservesLimitsOfShapeLiftFunctor`,
  `PaperLib.TopCat.instPreservesLimitsOfShapeLiftFunctorOfIsCofiltered`,
  `PaperLib.TopCat.instPreservesLimitsOfShapeLiftFunctorOfIsFiltered`,
  `PaperLib.TopCat.preservesLimitsOfShape_op_liftFunctor`: preservation of connected, cofiltered,
  filtered, and directed-projective limits by `PaperLib.TopCat.liftFunctor`.

## References

- J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge University Press,
  2013, DOI: 10.1017/cbo9781139524438.
- A. Carboni and P. T. Johnstone, *Connected limits, familial representability and Artin glueing*,
  Mathematical Structures in Computer Science **5** (1995), no. 4, 441–459,
  DOI: 10.1017/s0960129500001183.
* Jean Goubault-Larrecq, *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*,
  arXiv:2404.18614 (2024) (source licensed under CC BY 4.0).
-/

public section

universe w v u

open Set Filter Topology CategoryTheory CategoryTheory.Limits

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace

/-! ### Carrier and functorial map on `TopLift` -/

/-- The topological lifting $X_\bot = X \sqcup \{\bot\}$ of a type $X$, adjoining a fresh bottom
point `bot` to a lifted copy `up '' Set.univ` of $X$. -/
inductive TopLift (X : Type u) : Type u
  /-- The adjoined bottom element $\bot \in X_\bot$. -/
  | bot : TopLift X
  /-- The canonical inclusion $\iota \colon X \hookrightarrow X_\bot$. -/
  | up (val : X) : TopLift X

namespace TopLift

section Carrier

variable {X : Type u} {Y : Type v}

/-- `TopLift X` is inhabited by its adjoined bottom point `bot`. -/
instance instInhabited : Inhabited (TopLift X) :=
  ⟨bot⟩

/-- `TopLift X` is always nonempty, witnessed by `bot`. -/
instance instNonempty : Nonempty (TopLift X) :=
  ⟨bot⟩

/-- Whenever `X` is nonempty, `TopLift X` has at least two distinct elements `bot` and `up x`. -/
instance instNontrivial [Nonempty X] : Nontrivial (TopLift X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨bot, up x, nofun⟩⟩

/-- When `X` is empty, `TopLift X` is a subsingleton consisting solely of `bot`. -/
instance instSubsingleton [IsEmpty X] : Subsingleton (TopLift X) :=
  ⟨fun u v ↦ by
    cases u with
    | bot =>
      cases v with
      | bot => rfl
      | up y => exact isEmptyElim y
    | up x => exact isEmptyElim x⟩

/-- The canonical inclusion `TopLift.up : X → TopLift X` is injective. -/
theorem up_injective : Function.Injective (up : X → TopLift X) :=
  fun _ _ h ↦ up.inj h

/-- Injectivity equivalence for `TopLift.up`. -/
@[grind =]
theorem up_inj {x y : X} : up x = up y ↔ x = y :=
  up_injective.eq_iff

/-- No lifted point `up x` equals `bot`. -/
@[simp]
theorem up_ne_bot (x : X) : up x ≠ bot :=
  nofun

/-- `bot` is distinct from every lifted point `up x`. -/
@[simp]
theorem bot_ne_up (x : X) : bot ≠ up x :=
  nofun

/-- `bot` does not belong to the range of `TopLift.up`. -/
theorem bot_notMem_range_up : (bot : TopLift X) ∉ Set.range (up : X → TopLift X) := by
  rintro ⟨x, hx⟩
  exact up_ne_bot x hx

/-- An element of `TopLift X` belongs to `Set.range up` if and only if it is not `bot`. -/
@[grind =]
theorem mem_range_up_iff {u : TopLift X} :
    u ∈ Set.range (up : X → TopLift X) ↔ u ≠ bot := by
  cases u <;> simp

/-- The complement of `Set.range up` in `TopLift X` is `{bot}`. -/
theorem compl_range_up (X : Type u) : (Set.range (up : X → TopLift X))ᶜ = {bot} := by
  ext u
  cases u <;> simp

/-- The complement of `{bot}` in `TopLift X` is `Set.range up`. -/
theorem compl_singleton_bot (X : Type u) :
    ({bot} : Set (TopLift X))ᶜ = Set.range (up : X → TopLift X) := by
  ext u
  cases u <;> simp

/-- `bot` never belongs to `up '' V` for any subset `V : Set X`. -/
theorem bot_notMem_image_up {V : Set X} : (bot : TopLift X) ∉ (up : X → TopLift X) '' V :=
  fun h ↦ bot_notMem_range_up (Set.image_subset_range _ _ h)

/-- Lift a map $f \colon X \to Y$ to $f_\bot \colon X_\bot \to Y_\bot$ by sending `bot` to `bot`
and `up x` to `up (f x)`. -/
@[expose]
def map (f : X → Y) : TopLift X → TopLift Y
  | bot => bot
  | up x => up (f x)

/-- Explicit pattern-matching formula for `PaperLib.TopologicalSpace.TopLift.map`. -/
theorem map_def (f : X → Y) (u : TopLift X) :
    TopLift.map f u = match u with | bot => bot | up x => up (f x) :=
  rfl

/-- `TopLift.map f` fixes `bot`. -/
@[simp, grind =]
theorem map_bot (f : X → Y) : TopLift.map f bot = bot :=
  rfl

/-- `TopLift.map f` sends `up x` to `up (f x)`. -/
@[simp, grind =]
theorem map_up (f : X → Y) (x : X) : TopLift.map f (up x) = up (f x) :=
  rfl

/-- `TopLift.map` sends the identity map on `X` to the identity map on `TopLift X`. -/
@[simp]
theorem map_id : TopLift.map (id : X → X) = id := by
  funext u
  cases u <;> rfl

/-- `TopLift.map` commutes with function composition. -/
theorem map_comp {Z : Type w} (g : Y → Z) (f : X → Y) :
    TopLift.map (g ∘ f) = TopLift.map g ∘ TopLift.map f := by
  funext u
  cases u <;> rfl

/-- `TopLift.map f u` belongs to `Set.range up` if and only if `u` belongs to `Set.range up`. -/
@[grind =]
theorem map_mem_range_up_iff (f : X → Y) {u : TopLift X} :
    TopLift.map f u ∈ Set.range (up : Y → TopLift Y) ↔ u ∈ Set.range (up : X → TopLift X) := by
  cases u <;> simp

/-- The preimage of `Set.range up` under `TopLift.map f` is `Set.range up`. -/
@[simp]
theorem preimage_map_range_up (f : X → Y) :
    TopLift.map f ⁻¹' Set.range (up : Y → TopLift Y) = Set.range (up : X → TopLift X) := by
  ext u
  exact map_mem_range_up_iff f

end Carrier

/-! ### Lifted topology and open embedding -/

section Topology

variable {X : Type u} [TopologicalSpace X]

/-- The lifted topology on `TopLift X`, whose open sets are `Set.univ` together with those subsets
missing `bot` whose preimage under `TopLift.up` is open in `X`. -/
instance instTopologicalSpace : TopologicalSpace (TopLift X) where
  IsOpen U := U = Set.univ ∨ (bot ∉ U ∧ IsOpen (up ⁻¹' U))
  isOpen_univ := Or.inl rfl
  isOpen_inter := by
    rintro U V (rfl | ⟨hUbot, hU⟩) (rfl | ⟨hVbot, hV⟩)
    · exact Or.inl (Set.univ_inter _)
    · rw [Set.univ_inter]
      exact Or.inr ⟨hVbot, hV⟩
    · rw [Set.inter_univ]
      exact Or.inr ⟨hUbot, hU⟩
    · exact Or.inr ⟨fun h ↦ hUbot h.1, hU.inter hV⟩
  isOpen_sUnion := by
    intro S hS
    by_cases hbot : bot ∈ ⋃₀ S
    · refine Or.inl (Set.eq_univ_of_forall fun u ↦ ?_)
      obtain ⟨U, hUS, hbotU⟩ := Set.mem_sUnion.mp hbot
      rcases hS U hUS with rfl | ⟨hno, _⟩
      · exact Set.mem_sUnion_of_mem (Set.mem_univ u) hUS
      · exact (hno hbotU).elim
    · refine Or.inr ⟨hbot, ?_⟩
      rw [Set.preimage_sUnion]
      refine isOpen_biUnion fun U hUS ↦ ?_
      rcases hS U hUS with rfl | ⟨_, hU⟩
      · exact (hbot (Set.mem_sUnion_of_mem (Set.mem_univ _) hUS)).elim
      · exact hU

/-- Preimage characterization of open sets in `TopLift X`. -/
theorem isOpen_iff_preimage {U : Set (TopLift X)} :
    IsOpen U ↔ U = Set.univ ∨ (bot ∉ U ∧ IsOpen (up ⁻¹' U)) :=
  Iff.rfl

/-- Direct-image characterization of open sets in `TopLift X`: an open subset is either `Set.univ`
or `up '' V` for an open subset `V : Set X`. -/
theorem isOpen_iff {U : Set (TopLift X)} :
    IsOpen U ↔ U = Set.univ ∨ ∃ V : Set X, IsOpen V ∧ U = up '' V := by
  rw [isOpen_iff_preimage]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨hbot, hpre⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨up ⁻¹' U, hpre, ?_⟩
      ext u
      cases u with
      | bot => simp [hbot]
      | up x => simp
  · rintro (rfl | ⟨V, hV, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨bot_notMem_image_up, by rwa [Set.preimage_image_eq _ up_injective]⟩

/-- The image `up '' V` is open in `TopLift X` if and only if `V` is open in `X`. -/
@[simp, grind =]
theorem isOpen_image_up {V : Set X} : IsOpen ((up : X → TopLift X) '' V) ↔ IsOpen V := by
  rw [isOpen_iff_preimage, Set.preimage_image_eq _ up_injective]
  refine ⟨?_, fun hV ↦ Or.inr ⟨bot_notMem_image_up, hV⟩⟩
  rintro (h_univ | ⟨_, hV⟩)
  · exact False.elim (bot_notMem_image_up (h_univ ▸ Set.mem_univ bot))
  · exact hV

/-- The lifted copy `Set.range up` of `X` is open in `TopLift X`. -/
theorem isOpen_range_up : IsOpen (Set.range (up : X → TopLift X)) := by
  rw [← Set.image_univ]
  exact isOpen_image_up.mpr isOpen_univ

/-- The singleton `{bot}` is closed in `TopLift X`. -/
theorem isClosed_singleton_bot : IsClosed ({bot} : Set (TopLift X)) := by
  rw [← compl_range_up]
  exact isOpen_range_up.isClosed_compl

/-- An open subset of `TopLift X` contains `bot` if and only if it equals `Set.univ`. -/
theorem isOpen_mem_bot_iff {U : Set (TopLift X)} (hU : IsOpen U) :
    bot ∈ U ↔ U = Set.univ := by
  refine ⟨fun hbot ↦ ?_, fun h ↦ h ▸ Set.mem_univ bot⟩
  rcases isOpen_iff_preimage.mp hU with rfl | ⟨hno, _⟩
  · rfl
  · exact (hno hbot).elim

/-- Every nonempty closed subset of `TopLift X` contains `bot`. -/
theorem bot_mem_of_isClosed_nonempty {C : Set (TopLift X)} (hC : IsClosed C) (hne : C.Nonempty) :
    bot ∈ C := by
  by_contra hbot
  have hcompl : Cᶜ = Set.univ := (isOpen_mem_bot_iff hC.isOpen_compl).mp hbot
  obtain ⟨u, hu⟩ := hne
  have hu' : u ∈ Cᶜ := by
    rw [hcompl]
    exact Set.mem_univ u
  exact hu' hu

/-- The canonical inclusion `TopLift.up : X → TopLift X` is continuous. -/
@[continuity, fun_prop]
theorem continuous_up : Continuous (up : X → TopLift X) :=
  continuous_def.mpr fun U hU ↦ by
    rcases isOpen_iff_preimage.mp hU with rfl | ⟨_, hpre⟩
    · exact isOpen_univ
    · exact hpre

/-- The canonical inclusion `TopLift.up : X → TopLift X` is an open map. -/
theorem isOpenMap_up : IsOpenMap (up : X → TopLift X) :=
  fun _ hV ↦ isOpen_image_up.mpr hV

/-- The canonical inclusion `TopLift.up : X → TopLift X` is an open topological embedding. -/
theorem isOpenEmbedding_up : Topology.IsOpenEmbedding (up : X → TopLift X) :=
  .of_continuous_injective_isOpenMap continuous_up up_injective isOpenMap_up

/-! ### Specialization, compactness, compact saturated sets, and permanence -/

/-- Every element of `TopLift X` specializes to `bot` (`bot ∈ closure {v}` for all `v`). -/
theorem specializes_bot (v : TopLift X) : v ⤳ (bot : TopLift X) :=
  specializes_iff_forall_open.mpr fun U hU hbot ↦ by
    rw [(isOpen_mem_bot_iff hU).mp hbot]
    exact Set.mem_univ v

/-- `bot` never specializes to a lifted point `up x`. -/
theorem not_bot_specializes_up (x : X) : ¬ (bot : TopLift X) ⤳ up x :=
  fun h ↦ bot_notMem_range_up (h.mem_open isOpen_range_up ⟨x, rfl⟩)

/-- Characterization of `Specializes` (`u ⤳ v`, meaning every open neighborhood of `v` contains
`u`) on `TopLift X`: `u ⤳ v` holds if and only if `v = bot` or `u = up x` and `v = up y` with
`x ⤳ y` in `X`. -/
@[grind =]
theorem specializes_iff {u v : TopLift X} :
    u ⤳ v ↔ v = bot ∨ ∃ x y : X, u = up x ∧ v = up y ∧ x ⤳ y := by
  cases v with
  | bot =>
    simp [specializes_bot u]
  | up y =>
    cases u with
    | bot =>
      simp [not_bot_specializes_up y]
    | up x =>
      simpa using isOpenEmbedding_up.isInducing.specializes_iff

/-- For every topological space `X`, `TopLift X` is compact because `Set.univ` is the unique open
neighborhood of `bot`. -/
instance instCompactSpace : CompactSpace (TopLift X) :=
  ⟨isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ by
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ bot))
    have huniv : U i₀ = Set.univ := (isOpen_mem_bot_iff (hU i₀)).mp hi₀
    refine ⟨{i₀}, fun u _ ↦ ?_⟩
    simp [huniv]⟩

/-- A subset `Q` of `TopLift X` is compact saturated if and only if either `Q = Set.univ` or
`Q = up '' K` for a compact saturated subset `K` of `X`. -/
theorem isCompactSaturated_iff {Q : Set (TopLift X)} :
    IsCompactSaturated Q ↔ Q = Set.univ ∨ ∃ K : Set X, IsCompactSaturated K ∧ Q = up '' K := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · rw [_root_.TopologicalSpace.isCompactSaturated_iff] at hQ
    rcases hQ with ⟨hQcomp, hQsat⟩
    by_cases hbot : bot ∈ Q
    · exact Or.inl (Set.eq_univ_of_forall fun v ↦ hQsat (specializes_bot v) hbot)
    · have hQeq : Q = up '' (up ⁻¹' Q) := by
        ext u
        cases u with
        | bot => simp [hbot]
        | up x => simp
      refine Or.inr ⟨up ⁻¹' Q, ?_, hQeq⟩
      rw [_root_.TopologicalSpace.isCompactSaturated_iff]
      refine ⟨?_, fun x y hyx hx ↦ ?_⟩
      · refine isOpenEmbedding_up.isInducing.isCompact_iff.mpr ?_
        rwa [← hQeq]
      · exact hQsat (hyx.map continuous_up) hx
  · rintro (rfl | ⟨K, hK, rfl⟩)
    · exact ⟨isCompact_univ, stableUnderGeneralization_univ⟩
    · rw [_root_.TopologicalSpace.isCompactSaturated_iff] at hK ⊢
      rcases hK with ⟨hKcomp, hKsat⟩
      refine ⟨hKcomp.image continuous_up, fun u v hvu hu ↦ ?_⟩
      obtain ⟨x, hxK, rfl⟩ := hu
      cases v with
      | bot => exact False.elim (not_bot_specializes_up x hvu)
      | up y =>
        exact ⟨y, hKsat (isOpenEmbedding_up.isInducing.specializes_iff.mp hvu) hxK, rfl⟩

/-- `TopLift X` is a $T_0$ space if and only if `X` is a $T_0$ space. -/
@[grind =]
theorem t0Space_iff : T0Space (TopLift X) ↔ T0Space X := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [t0Space_iff_inseparable]
    intro x y hxy
    exact up_injective (hxy.map continuous_up).eq
  · rw [t0Space_iff_inseparable]
    intro u v huv
    rw [inseparable_iff_specializes_and] at huv
    rcases huv with ⟨huv, hvu⟩
    cases u with
    | bot =>
      cases v with
      | bot => rfl
      | up y => exact False.elim (not_bot_specializes_up y huv)
    | up x =>
      cases v with
      | bot => exact False.elim (not_bot_specializes_up x hvu)
      | up y =>
        have hxy : Inseparable x y :=
          inseparable_iff_specializes_and.mpr
            ⟨isOpenEmbedding_up.isInducing.specializes_iff.mp huv,
              isOpenEmbedding_up.isInducing.specializes_iff.mp hvu⟩
        exact congrArg up hxy.eq

/-- `TopLift X` is quasi-sober if and only if `X` is quasi-sober. -/
@[grind =]
theorem quasiSober_iff : QuasiSober (TopLift X) ↔ QuasiSober X := by
  refine ⟨fun _ ↦ isOpenEmbedding_up.quasiSober, fun _ ↦ ⟨fun {C} hC_irr hC_cl ↦ ?_⟩⟩
  have hbotC : bot ∈ C := bot_mem_of_isClosed_nonempty hC_cl hC_irr.nonempty
  by_cases hne : (C ∩ Set.range (up : X → TopLift X)).Nonempty
  · have hF_ne : (up ⁻¹' C).Nonempty := by
      obtain ⟨_, huC, x, rfl⟩ := hne
      exact ⟨x, huC⟩
    have hF_irr : IsIrreducible (up ⁻¹' C) :=
      ⟨hF_ne, hC_irr.isPreirreducible.preimage isOpenEmbedding_up⟩
    have hF_cl : IsClosed (up ⁻¹' C) := hC_cl.preimage continuous_up
    obtain ⟨x, hx⟩ := QuasiSober.sober hF_irr hF_cl
    refine ⟨up x, ?_⟩
    rw [isGenericPoint_def]
    ext u
    rw [← specializes_iff_mem_closure]
    cases u with
    | bot =>
      simp [specializes_bot, hbotC]
    | up y =>
      have hspec : up x ⤳ up y ↔ x ⤳ y := isOpenEmbedding_up.isInducing.specializes_iff
      rw [hspec, specializes_iff_mem_closure, hx.def]
      rfl
  · refine ⟨bot, ?_⟩
    rw [isGenericPoint_def, isClosed_singleton_bot.closure_eq]
    ext u
    cases u with
    | bot => simp [hbotC]
    | up x =>
      simp only [mem_singleton_iff, up_ne_bot, false_iff]
      intro hxC
      exact hne ⟨up x, hxC, ⟨x, rfl⟩⟩

/-- `TopLift X` is locally compact if and only if `X` is locally compact. -/
@[grind =]
theorem locallyCompactSpace_iff : LocallyCompactSpace (TopLift X) ↔ LocallyCompactSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_up.locallyCompactSpace, fun _ ↦ ⟨fun u N hN ↦ ?_⟩⟩
  cases u with
  | bot =>
    obtain ⟨U, hUN, hUopen, hbotU⟩ := mem_nhds_iff.mp hN
    have huniv : U = Set.univ := (isOpen_mem_bot_iff hUopen).mp hbotU
    exact ⟨Set.univ, univ_mem, huniv ▸ hUN, isCompact_univ⟩
  | up x =>
    obtain ⟨K, hKx, hKN, hKc⟩ := local_compact_nhds (continuous_up.continuousAt hN)
    exact ⟨up '' K, isOpenEmbedding_up.isOpenMap.image_mem_nhds hKx,
      Set.image_subset_iff.mpr hKN, hKc.image continuous_up⟩

end Topology

end TopLift

end PaperLib.TopologicalSpace

/-! ### Continuity and homeomorphism congruence for `TopLift.map` -/

namespace PaperLib

section MapContinuity

open PaperLib.TopologicalSpace

/-- If $f \colon X \to Y$ is continuous, then its lifted map $f_\bot \colon X_\bot \to Y_\bot$ is
continuous. -/
@[continuity, fun_prop]
theorem Continuous.topLiftMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    Continuous (TopLift.map f) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  rcases TopLift.isOpen_iff_preimage.mp hU with rfl | ⟨hbot, hpre⟩
  · exact isOpen_univ
  · refine TopLift.isOpen_iff_preimage.mpr (Or.inr ⟨?_, ?_⟩)
    · simpa using hbot
    · exact hpre.preimage hf

namespace TopologicalSpace.TopLift

/-- A homeomorphism $e \colon X \simeq_t Y$ induces a lifted homeomorphism
$e_\bot \colon X_\bot \simeq_t Y_\bot$. -/
@[expose]
def homeomorphCongr {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopLift X ≃ₜ TopLift Y where
  toFun := TopLift.map e
  invFun := TopLift.map e.symm
  left_inv u := by cases u <;> simp
  right_inv v := by cases v <;> simp
  continuous_toFun := Continuous.topLiftMap e.continuous
  continuous_invFun := Continuous.topLiftMap e.continuous_symm

/-- Explicit bundle formula for `PaperLib.TopologicalSpace.TopLift.homeomorphCongr`. -/
theorem homeomorphCongr_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    homeomorphCongr e =
      { toFun := TopLift.map e
        invFun := TopLift.map e.symm
        left_inv := fun u ↦ by cases u <;> simp
        right_inv := fun v ↦ by cases v <;> simp
        continuous_toFun := Continuous.topLiftMap e.continuous
        continuous_invFun := Continuous.topLiftMap e.continuous_symm } :=
  rfl

/-- Pointwise evaluation of `TopLift.homeomorphCongr`. -/
@[simp, grind =]
theorem homeomorphCongr_apply {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (u : TopLift X) :
    homeomorphCongr e u = TopLift.map e u :=
  rfl

/-- Symmetry of `TopLift.homeomorphCongr` commutes with `Homeomorph.symm`. -/
@[simp, grind =]
theorem homeomorphCongr_symm {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    (homeomorphCongr e).symm = homeomorphCongr e.symm :=
  rfl

/-- `TopLift.homeomorphCongr` sends the identity homeomorphism to the identity homeomorphism. -/
@[simp]
theorem homeomorphCongr_refl (X : Type u) [TopologicalSpace X] :
    homeomorphCongr (Homeomorph.refl X) = Homeomorph.refl (TopLift X) := by
  ext u
  cases u <;> rfl

/-- `TopLift.homeomorphCongr` commutes with `Homeomorph.trans`. -/
theorem homeomorphCongr_trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    homeomorphCongr (e₁.trans e₂) = (homeomorphCongr e₁).trans (homeomorphCongr e₂) := by
  ext u
  cases u <;> rfl

end TopologicalSpace.TopLift

end MapContinuity

end PaperLib

/-! ### Lifting endofunctor on `TopCat` and preservation of connected limits -/

namespace PaperLib.TopCat

open PaperLib.TopologicalSpace

/-- The topological lifting endofunctor $(-)_\bot \colon \mathbf{Top} \to \mathbf{Top}$ sending a
space $X$ to `TopLift X` and a continuous map $f \colon X \to Y$ to `TopLift.map f`. -/
@[expose]
def liftFunctor : _root_.TopCat.{u} ⥤ _root_.TopCat.{u} where
  obj X := _root_.TopCat.of (TopLift X)
  map f := _root_.TopCat.ofHom ⟨TopLift.map f, Continuous.topLiftMap f.hom.continuous⟩
  map_id _ := by
    ext u
    cases u <;> rfl
  map_comp _ _ := by
    ext u
    cases u <;> rfl

/-- Explicit functor bundle formula for `PaperLib.TopCat.liftFunctor`. -/
theorem liftFunctor_def :
    liftFunctor.{u} =
      { obj := fun X ↦ _root_.TopCat.of (TopLift X)
        map := fun f ↦
          _root_.TopCat.ofHom ⟨TopLift.map f, Continuous.topLiftMap f.hom.continuous⟩
        map_id := fun _ ↦ by ext u; cases u <;> rfl
        map_comp := fun _ _ ↦ by ext u; cases u <;> rfl } :=
  rfl

/-- Object action of `PaperLib.TopCat.liftFunctor`. -/
@[simp]
theorem liftFunctor_obj (X : _root_.TopCat.{u}) :
    liftFunctor.obj X = _root_.TopCat.of (TopLift X) :=
  rfl

/-- Morphism action of `PaperLib.TopCat.liftFunctor`. -/
@[simp]
theorem liftFunctor_map {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
    liftFunctor.map f =
      _root_.TopCat.ofHom ⟨TopLift.map f, Continuous.topLiftMap f.hom.continuous⟩ :=
  rfl

/-- Pointwise evaluation of `PaperLib.TopCat.liftFunctor.map`. -/
theorem liftFunctor_map_apply {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) (u : TopLift X) :
    liftFunctor.map f u = TopLift.map f u :=
  rfl

section ConnectedLimits

private def unliftElem {Z : Type u} :
    (u : TopLift Z) → u ∈ Set.range (TopLift.up : Z → TopLift Z) → Z
  | .bot, h => False.elim (TopLift.bot_notMem_range_up h)
  | .up z, _ => z

private theorem up_unliftElem {Z : Type u} (u : TopLift Z)
    (hu : u ∈ Set.range (TopLift.up : Z → TopLift Z)) :
    TopLift.up (unliftElem u hu) = u := by
  cases u with
  | bot => exact False.elim (TopLift.bot_notMem_range_up hu)
  | up _ => rfl

private def coneApp {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    (s : Cone (F ⋙ liftFunctor.{u})) (j : J) : C(s.pt, TopLift (F.obj j)) :=
  (s.π.app j).hom

private lemma coneApp_w {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    (s : Cone (F ⋙ liftFunctor.{u})) {j₁ j₂ : J} (φ : j₁ ⟶ j₂) (y : s.pt) :
    TopLift.map (F.map φ) (coneApp s j₁ y) = coneApp s j₂ y :=
  ConcreteCategory.congr_hom (s.w φ) y

private def coneOpen {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    (s : Cone (F ⋙ liftFunctor.{u})) (j : J) : Set s.pt :=
  coneApp s j ⁻¹' Set.range (TopLift.up : F.obj j → TopLift (F.obj j))

private lemma isOpen_coneOpen {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    (s : Cone (F ⋙ liftFunctor.{u})) (j : J) : IsOpen (coneOpen s j) :=
  TopLift.isOpen_range_up.preimage (coneApp s j).continuous

private lemma coneOpen_eq {J : Type v} [Category.{w} J] [IsConnected J]
    {F : J ⥤ _root_.TopCat.{u}} (s : Cone (F ⋙ liftFunctor.{u})) (j j₀ : J) :
    coneOpen s j = coneOpen s j₀ := by
  refine constant_of_preserves_morphisms (coneOpen s) (fun j₁ j₂ φ ↦ ?_) j j₀
  ext y
  change coneApp s j₁ y ∈ Set.range TopLift.up ↔ coneApp s j₂ y ∈ Set.range TopLift.up
  rw [← coneApp_w s φ y, TopLift.map_mem_range_up_iff]

private lemma mem_coneOpen_iff {J : Type v} [Category.{w} J] [IsConnected J]
    {F : J ⥤ _root_.TopCat.{u}} (s : Cone (F ⋙ liftFunctor.{u})) (j j₀ : J) {y : s.pt} :
    coneApp s j y ∈ Set.range (TopLift.up : F.obj j → TopLift (F.obj j)) ↔
      y ∈ coneOpen s j₀ := by
  change y ∈ coneOpen s j ↔ y ∈ coneOpen s j₀
  rw [coneOpen_eq s j j₀]

private def restrictConeToOpen {J : Type v} [Category.{w} J] [IsConnected J]
    {F : J ⥤ _root_.TopCat.{u}} (s : Cone (F ⋙ liftFunctor.{u})) (j₀ : J) :
    Cone F where
  pt := _root_.TopCat.of ↥(coneOpen s j₀)
  π :=
    { app := fun j ↦
        _root_.TopCat.ofHom
          { toFun := fun v ↦
              unliftElem (coneApp s j v.val) ((mem_coneOpen_iff s j j₀).mpr v.property)
            continuous_toFun := by
              refine TopLift.isOpenEmbedding_up.isInducing.continuous_iff.mpr ?_
              have hcomp :
                  (TopLift.up ∘ fun v : ↥(coneOpen s j₀) ↦
                    unliftElem (coneApp s j v.val) ((mem_coneOpen_iff s j j₀).mpr v.property)) =
                    fun v ↦ coneApp s j v.val := by
                funext v
                exact up_unliftElem _ _
              rw [hcomp]
              exact (coneApp s j).continuous.comp continuous_subtypeVal }
      naturality := fun j₁ j₂ φ ↦ by
        ext v
        apply TopLift.up_injective
        dsimp
        rw [← TopLift.map_up, up_unliftElem, up_unliftElem]
        exact (coneApp_w s φ v.val).symm }

private lemma continuous_extendByBot {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    {V : Set Y} (hV : IsOpen V) [DecidablePred (· ∈ V)] {g : ↥V → X} (hg : Continuous g) :
    Continuous (fun y : Y ↦ if hy : y ∈ V then TopLift.up (g ⟨y, hy⟩) else TopLift.bot) := by
  refine continuous_def.mpr fun W hW ↦ ?_
  rcases TopLift.isOpen_iff.mp hW with rfl | ⟨U, hU, rfl⟩
  · exact isOpen_univ
  · have hpre :
        (fun y : Y ↦ if hy : y ∈ V then TopLift.up (g ⟨y, hy⟩) else TopLift.bot) ⁻¹'
            (TopLift.up '' U) =
          Subtype.val '' (g ⁻¹' U) := by
      ext y
      rw [Set.mem_preimage]
      refine ⟨fun h ↦ ?_, ?_⟩
      · split_ifs at h with hy
        · rcases h with ⟨x, hxU, hxeq⟩
          have hgU : ⟨y, hy⟩ ∈ g ⁻¹' U := by
            change g ⟨y, hy⟩ ∈ U
            rwa [← TopLift.up_injective hxeq]
          exact ⟨⟨y, hy⟩, hgU, rfl⟩
        · exact False.elim (TopLift.bot_notMem_image_up h)
      · rintro ⟨⟨a, ha⟩, hgU, rfl⟩
        simp only [ha, ↓reduceDIte]
        exact Set.mem_image_of_mem _ hgU
    rw [hpre]
    exact hV.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hg)

/-- `PaperLib.TopCat.liftFunctor` preserves the limit of every diagram indexed by a connected
category `J`. -/
instance instPreservesLimitLiftFunctor {J : Type v} [Category.{w} J] [IsConnected J]
    (F : J ⥤ _root_.TopCat.{u}) : PreservesLimit F liftFunctor.{u} where
  preserves {c} hc :=
    ⟨by
      classical
      let j₀ : J := Classical.arbitrary J
      refine
        { lift := fun s ↦
            let g : _root_.TopCat.of ↥(coneOpen s j₀) ⟶ c.pt :=
              hc.lift (restrictConeToOpen s j₀)
            _root_.TopCat.ofHom
              ⟨fun y ↦
                  if hy : y ∈ coneOpen s j₀ then TopLift.up (g ⟨y, hy⟩) else TopLift.bot,
                continuous_extendByBot (isOpen_coneOpen s j₀) g.hom.continuous⟩
          fac := fun s j ↦ by
            ext y
            let g : _root_.TopCat.of ↥(coneOpen s j₀) ⟶ c.pt :=
              hc.lift (restrictConeToOpen s j₀)
            change TopLift.map (c.π.app j)
              (if hy : y ∈ coneOpen s j₀ then TopLift.up (g ⟨y, hy⟩) else TopLift.bot) =
              coneApp s j y
            by_cases hy : y ∈ coneOpen s j₀
            · simp only [hy, ↓reduceDIte, TopLift.map_up]
              have hfac : c.π.app j (g ⟨y, hy⟩) = (restrictConeToOpen s j₀).π.app j ⟨y, hy⟩ :=
                ConcreteCategory.congr_hom (hc.fac (restrictConeToOpen s j₀) j) ⟨y, hy⟩
              rw [hfac]
              exact up_unliftElem _ _
            · simp only [hy, ↓reduceDIte, TopLift.map_bot]
              have hyj : coneApp s j y ∉ Set.range (TopLift.up : F.obj j → TopLift (F.obj j)) :=
                fun h ↦ hy ((mem_coneOpen_iff s j j₀).mp h)
              rcases hsy : coneApp s j y with _ | z
              · rfl
              · exact False.elim (hyj ⟨z, hsy.symm⟩)
          uniq := fun s m hm ↦ by
            let g : _root_.TopCat.of ↥(coneOpen s j₀) ⟶ c.pt :=
              hc.lift (restrictConeToOpen s j₀)
            let mHom : C(s.pt, TopLift c.pt) := m.hom
            have hm_mem (y : s.pt) :
                mHom y ∈ Set.range (TopLift.up : c.pt → TopLift c.pt) ↔
                  y ∈ coneOpen s j₀ := by
              have hm₀ : TopLift.map (c.π.app j₀) (mHom y) = coneApp s j₀ y :=
                ConcreteCategory.congr_hom (hm j₀) y
              change mHom y ∈ Set.range TopLift.up ↔ coneApp s j₀ y ∈ Set.range TopLift.up
              rw [← hm₀, TopLift.map_mem_range_up_iff]
            let mV : _root_.TopCat.of ↥(coneOpen s j₀) ⟶ c.pt :=
              _root_.TopCat.ofHom
                { toFun := fun v ↦ unliftElem (mHom v.val) ((hm_mem v.val).mpr v.property)
                  continuous_toFun := by
                    refine TopLift.isOpenEmbedding_up.isInducing.continuous_iff.mpr ?_
                    have hcomp :
                        (TopLift.up ∘ fun v : ↥(coneOpen s j₀) ↦
                          unliftElem (mHom v.val) ((hm_mem v.val).mpr v.property)) =
                          fun v ↦ mHom v.val := by
                      funext v
                      exact up_unliftElem _ _
                    rw [hcomp]
                    exact mHom.continuous.comp continuous_subtypeVal }
            have hmV_eq_g : mV = g := by
              refine hc.uniq (restrictConeToOpen s j₀) mV fun j ↦ ?_
              ext v
              apply TopLift.up_injective
              have hmj : TopLift.map (c.π.app j) (mHom v.val) = coneApp s j v.val :=
                ConcreteCategory.congr_hom (hm j) v.val
              have hup_mV : TopLift.up (mV v) = mHom v.val := up_unliftElem _ _
              have hup_res :
                  TopLift.up ((restrictConeToOpen s j₀).π.app j v) = coneApp s j v.val :=
                up_unliftElem _ _
              change TopLift.up (c.π.app j (mV v)) =
                TopLift.up ((restrictConeToOpen s j₀).π.app j v)
              rw [← TopLift.map_up, hup_mV, hmj, hup_res]
            ext y
            change mHom y =
              if hy : y ∈ coneOpen s j₀ then TopLift.up (g ⟨y, hy⟩) else TopLift.bot
            by_cases hy : y ∈ coneOpen s j₀
            · simp only [hy, ↓reduceDIte, ← hmV_eq_g]
              exact (up_unliftElem (mHom y) ((hm_mem y).mpr hy)).symm
            · simp only [hy, ↓reduceDIte]
              have hym : mHom y ∉ Set.range (TopLift.up : c.pt → TopLift c.pt) :=
                fun h ↦ hy ((hm_mem y).mp h)
              rcases hmy : mHom y with _ | x
              · rfl
              · exact False.elim (hym ⟨x, hmy.symm⟩) }⟩

/-- `PaperLib.TopCat.liftFunctor` preserves all limits of shape `J` whenever `J` is a connected
category. -/
instance instPreservesLimitsOfShapeLiftFunctor {J : Type v} [Category.{w} J] [IsConnected J] :
    PreservesLimitsOfShape J liftFunctor.{u} where

/-- `PaperLib.TopCat.liftFunctor` preserves all limits of shape `J` whenever `J` is a cofiltered
category. -/
instance instPreservesLimitsOfShapeLiftFunctorOfIsCofiltered {J : Type v} [Category.{w} J]
    [IsCofiltered J] : PreservesLimitsOfShape J liftFunctor.{u} := by
  have : IsConnected J := IsCofiltered.isConnected J
  infer_instance

/-- `PaperLib.TopCat.liftFunctor` preserves all limits of shape `J` whenever `J` is a filtered
category. -/
instance instPreservesLimitsOfShapeLiftFunctorOfIsFiltered {J : Type v} [Category.{w} J]
    [IsFiltered J] : PreservesLimitsOfShape J liftFunctor.{u} := by
  have : IsConnected J := IsFiltered.isConnected J
  infer_instance

/-- In particular, `PaperLib.TopCat.liftFunctor` preserves all projective limits indexed by `Iᵒᵖ`
for any nonempty directed preordered set `I`. -/
theorem preservesLimitsOfShape_op_liftFunctor (I : Type v) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : PreservesLimitsOfShape Iᵒᵖ liftFunctor.{u} :=
  inferInstance

end ConnectedLimits

end PaperLib.TopCat
