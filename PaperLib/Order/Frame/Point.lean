module

public import PaperLib.Order.Frame.Nucleus
public import PaperLib.Order.Frame.Subframe
public import Mathlib.Order.Irreducible
public import Mathlib.Topology.Order.Category.FrameAdjunction
public import Mathlib.Topology.Sober

/-!
# Localic Points, Completely Prime Filters, Spatial Frames, and Sober Duality

Develops the point-free spectrum of a complete lattice `L` (`Locale.PT L = FrameHom L Prop`),
bridging localic points, meet-prime elements (`InfPrime`), completely prime filters
(`Order.IsCompletelyPrimeFilter`, `Order.CompletelyPrimeFilter`), spatial complete lattices
(`Order.IsSpatial`), sobriety of localic spectra (`T0Space` and `QuasiSober`), topological sober
duality (`Locale.homeomorphPTOpens`), and atomless pointless Boolean frames realized concretely by
the regular opens of `ℚ` (`TopologicalSpace.Opens.regularOpensSublocale`).

## Main declarations

- `Order.IsCompletelyPrimeFilter`, `Order.CompletelyPrimeFilter`: unbundled and bundled completely
  prime filters of a complete lattice `L`, with nontrivial positive/negative witnesses on `Fin 3`.
- `Order.IsSpatial`, `Locale.spatialOpenHom`, `Locale.spatialOpenOrderIso`: spatial complete
  lattices, spatial reflection `L → 𝒪(pt(L))`, and `L ≃o TopologicalSpace.Opens (Locale.PT L)`.
- `Locale.PT.primeElement`, `Locale.PT.primeElement_eq_rightAdjoint_bot`,
  `Locale.PT.ofInfPrime`, `Locale.PT.orderIsoInfPrimeDual`,
  `Locale.PT.orderIsoCompletelyPrimeFilter`, `Locale.PT.specializes_iff_ge`,
  `Locale.PT.specializes_iff_primeElement_le`, `Order.isSpatial_iff_eq_sInf_infPrime`.
- `Locale.PT.instT0Space`, `Locale.PT.instQuasiSober`, `TopologicalSpace.Opens.instIsSpatial`,
  `Locale.homeomorphPTOpens`,
  `Locale.t0Space_and_quasiSober_iff_isHomeomorph_localePointOfSpacePoint`.
- `Order.isEmpty_pt_of_atomless_completeBooleanAlgebra`,
  `Order.not_isSpatial_of_atomless_completeBooleanAlgebra`,
  `TopologicalSpace.Opens.regularOpensSublocale`,
  `TopologicalSpace.Opens.regularOpensSublocale_eq_booleanization`,
  `TopologicalSpace.Opens.nontrivial_regularOpensSublocale_rat`,
  `TopologicalSpace.Opens.exists_lt_lt_regularOpensSublocale_rat`,
  `TopologicalSpace.Opens.instIsEmptyPTRegularOpensSublocaleRat`,
  `TopologicalSpace.Opens.not_isSpatial_regularOpensSublocale_rat`.

## References

* Partha Pratim Ghosh, *Internal Neighbourhood Structures III: Finite Sum of Subobjects*,
  arXiv:2012.03125 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Completely prime filters and spatial complete lattices -/

namespace Order
section CompletelyPrimeFilterPred
variable {L : Type*} [CompleteLattice L]

/-- A subset `F` of a complete lattice `L` is a completely prime filter if `⊤ ∈ F`, `⊥ ∉ F`, `F` is
closed under binary meets and upward order, and every join in `F` has an element in `F`. -/
def IsCompletelyPrimeFilter (F : Set L) : Prop :=
  ⊤ ∈ F ∧ ⊥ ∉ F ∧ (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧
    (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧ (∀ ⦃S : Set L⦄, sSup S ∈ F → ∃ s ∈ S, s ∈ F)

/-- Unfolding equation for `Order.IsCompletelyPrimeFilter`. -/
lemma isCompletelyPrimeFilter_def (F : Set L) :
    IsCompletelyPrimeFilter F =
      (⊤ ∈ F ∧ ⊥ ∉ F ∧ (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧
        (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧
        (∀ ⦃S : Set L⦄, sSup S ∈ F → ∃ s ∈ S, s ∈ F)) := rfl

@[simp, grind =] lemma isCompletelyPrimeFilter_iff {F : Set L} :
    IsCompletelyPrimeFilter F ↔
      ⊤ ∈ F ∧ ⊥ ∉ F ∧ (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧
        (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧
        (∀ ⦃S : Set L⦄, sSup S ∈ F → ∃ s ∈ S, s ∈ F) := Iff.rfl

/-- Every completely prime filter contains `⊤`. -/
lemma IsCompletelyPrimeFilter.top_mem {F : Set L} (hF : IsCompletelyPrimeFilter F) : ⊤ ∈ F := hF.1

/-- No completely prime filter contains `⊥`. -/
lemma IsCompletelyPrimeFilter.bot_notMem {F : Set L} (hF : IsCompletelyPrimeFilter F) : ⊥ ∉ F :=
  hF.2.1

/-- Completely prime filters are closed under binary meets. -/
lemma IsCompletelyPrimeFilter.inf_mem {F : Set L} (hF : IsCompletelyPrimeFilter F) {x y : L}
    (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F := hF.2.2.1 hx hy

/-- Completely prime filters are upward-closed. -/
lemma IsCompletelyPrimeFilter.mem_of_le {F : Set L} (hF : IsCompletelyPrimeFilter F) {x y : L}
    (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F := hF.2.2.2.1 hx hxy

/-- If a supremum `sSup S` belongs to a completely prime filter `F`, then some `s ∈ S` belongs to
`F`. -/
lemma IsCompletelyPrimeFilter.exists_mem_of_sSup_mem {F : Set L} (hF : IsCompletelyPrimeFilter F)
    {S : Set L} (hS : sSup S ∈ F) : ∃ s ∈ S, s ∈ F := hF.2.2.2.2 hS

/-- A binary meet belongs to a completely prime filter if and only if both factors belong to it. -/
lemma IsCompletelyPrimeFilter.inf_mem_iff {F : Set L} (hF : IsCompletelyPrimeFilter F) {x y : L} :
    x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨hF.mem_of_le h inf_le_left, hF.mem_of_le h inf_le_right⟩,
    fun ⟨hx, hy⟩ ↦ hF.inf_mem hx hy⟩

/-- A supremum `sSup S` belongs to a completely prime filter if and only if some element of `S`
belongs to it. -/
lemma IsCompletelyPrimeFilter.sSup_mem_iff {F : Set L} (hF : IsCompletelyPrimeFilter F)
    {S : Set L} : sSup S ∈ F ↔ ∃ s ∈ S, s ∈ F :=
  ⟨fun h ↦ hF.exists_mem_of_sSup_mem h, fun ⟨_, hsS, hsF⟩ ↦ hF.mem_of_le hsF (le_sSup hsS)⟩

/-- Preimages under order isomorphisms preserve completely prime filters. -/
theorem IsCompletelyPrimeFilter.preimage_orderIso {M : Type*} [CompleteLattice M] (e : M ≃o L)
    {F : Set L} (hF : IsCompletelyPrimeFilter F) : IsCompletelyPrimeFilter (e ⁻¹' F) := by
  refine ⟨by simpa only [Set.mem_preimage, map_top] using hF.top_mem,
    by simpa only [Set.mem_preimage, map_bot] using hF.bot_notMem,
    fun x y hx hy ↦ by simpa only [Set.mem_preimage, map_inf] using hF.inf_mem hx hy,
    fun x y hx hxy ↦ hF.mem_of_le hx (e.monotone hxy), fun S hS ↦ ?_⟩
  rw [Set.mem_preimage, map_sSup] at hS
  obtain ⟨_, ⟨s, hsS, rfl⟩, hyF⟩ := hF.exists_mem_of_sSup_mem hS
  exact ⟨s, hsS, hyF⟩

/-- Completely prime filters transfer invariantly under preimage along an order isomorphism. -/
theorem isCompletelyPrimeFilter_preimage_orderIso_iff {M : Type*} [CompleteLattice M] (e : M ≃o L)
    {F : Set L} : IsCompletelyPrimeFilter (e ⁻¹' F) ↔ IsCompletelyPrimeFilter F :=
  ⟨fun h ↦ by simpa only [Set.preimage_preimage, e.apply_symm_apply, Set.preimage_id'] using
      h.preimage_orderIso e.symm,
    fun h ↦ h.preimage_orderIso e⟩
end CompletelyPrimeFilterPred

/-- Bundled completely prime filter of a complete lattice `L`. -/
structure CompletelyPrimeFilter (L : Type*) [CompleteLattice L] where
  /-- Construct a bundled completely prime filter from a subtype element. -/
  ofSubtype ::
  /-- Underlying subset bundled with its completely prime filter proof. -/
  toSubtype : {F : Set L // IsCompletelyPrimeFilter F}

namespace CompletelyPrimeFilter
section API
variable {L : Type*} [CompleteLattice L]

/-- `SetLike` structure identifying a bundled completely prime filter with its carrier set. -/
instance instSetLike : SetLike (CompletelyPrimeFilter L) L where
  coe F := F.toSubtype.val
  coe_injective F G h := by cases F; cases G; congr; exact Subtype.ext h

/-- Partial order on `CompletelyPrimeFilter L` by set inclusion. -/
instance instPartialOrder : PartialOrder (CompletelyPrimeFilter L) :=
  .ofSetLike (CompletelyPrimeFilter L)

/-- Construct a bundled completely prime filter from a subset `F : Set L` and its proof. -/
def ofSet (F : Set L) (hF : IsCompletelyPrimeFilter F) : CompletelyPrimeFilter L := ⟨⟨F, hF⟩⟩

/-- Unfolding equation for `Order.CompletelyPrimeFilter.ofSet`. -/
lemma ofSet_def (F : Set L) (hF : IsCompletelyPrimeFilter F) : ofSet F hF = ⟨⟨F, hF⟩⟩ := rfl

@[ext] lemma ext {F G : CompletelyPrimeFilter L} (h : ∀ u, u ∈ F ↔ u ∈ G) : F = G := SetLike.ext h

@[simp, norm_cast] lemma coe_ofSet (F : Set L) (hF : IsCompletelyPrimeFilter F) :
    (ofSet F hF : Set L) = F := rfl

@[simp, grind =] lemma mem_ofSet {F : Set L} (hF : IsCompletelyPrimeFilter F) {u : L} :
    u ∈ ofSet F hF ↔ u ∈ F := Iff.rfl

/-- Every bundled `CompletelyPrimeFilter L` satisfies `Order.IsCompletelyPrimeFilter`. -/
lemma isCompletelyPrimeFilter (F : CompletelyPrimeFilter L) :
    IsCompletelyPrimeFilter (F : Set L) := F.toSubtype.property

@[simp] lemma top_mem (F : CompletelyPrimeFilter L) : (⊤ : L) ∈ F :=
  F.isCompletelyPrimeFilter.top_mem

@[simp] lemma bot_notMem (F : CompletelyPrimeFilter L) : (⊥ : L) ∉ F :=
  F.isCompletelyPrimeFilter.bot_notMem

/-- Bundled completely prime filters are closed under binary meets. -/
lemma inf_mem (F : CompletelyPrimeFilter L) {x y : L} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.isCompletelyPrimeFilter.inf_mem hx hy

/-- Bundled completely prime filters are upward-closed. -/
lemma mem_of_le (F : CompletelyPrimeFilter L) {x y : L} (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F :=
  F.isCompletelyPrimeFilter.mem_of_le hx hxy

/-- If a supremum `sSup S` belongs to a bundled completely prime filter `F`, then some `s ∈ S`
belongs to `F`. -/
lemma exists_mem_of_sSup_mem (F : CompletelyPrimeFilter L) {S : Set L} (hS : sSup S ∈ F) :
    ∃ s ∈ S, s ∈ F := F.isCompletelyPrimeFilter.exists_mem_of_sSup_mem hS

@[simp] lemma inf_mem_iff (F : CompletelyPrimeFilter L) {x y : L} : x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  F.isCompletelyPrimeFilter.inf_mem_iff

@[simp] lemma sSup_mem_iff (F : CompletelyPrimeFilter L) {S : Set L} :
    sSup S ∈ F ↔ ∃ s ∈ S, s ∈ F := F.isCompletelyPrimeFilter.sSup_mem_iff
end API
end CompletelyPrimeFilter
section CompletelyPrimeFilterWitnesses

private lemma isCompletelyPrimeFilter_Ici_fin_three {k : Fin 3} (hk : 0 < k) :
    IsCompletelyPrimeFilter (Set.Ici k) := by
  refine ⟨Set.mem_Ici.mpr le_top, fun h0 ↦ hk.not_ge h0,
    fun x y hx hy ↦ Set.mem_Ici.mpr (le_inf hx hy),
    fun x y hx hxy ↦ Set.mem_Ici.mpr (le_trans hx hxy), fun S hS ↦ ?_⟩
  by_contra! h
  let pred : Fin 3 := ⟨k.val - 1, by omega⟩
  have hle : sSup S ≤ pred := sSup_le fun s hs ↦ by
    have hlt : s.val < k.val := Fin.lt_def.mp (lt_of_not_ge (h s hs))
    exact Fin.le_iff_val_le_val.mpr (by dsimp [pred]; omega)
  have hk_le : k.val ≤ pred.val := Fin.le_iff_val_le_val.mp (le_trans hS hle)
  change k.val ≤ k.val - 1 at hk_le
  have hk_pos : 0 < k.val := Fin.lt_def.mp hk
  omega

/-- On the nontrivial 3-element chain `Fin 3`, the principal filter `Set.Ici 1` is a completely
prime filter. -/
theorem isCompletelyPrimeFilter_Ici_one_fin_three :
    IsCompletelyPrimeFilter (Set.Ici (1 : Fin 3)) :=
  isCompletelyPrimeFilter_Ici_fin_three (by decide)

/-- On the nontrivial 3-element chain `Fin 3`, the principal filter `Set.Ici 2` is a completely
prime filter. -/
theorem isCompletelyPrimeFilter_Ici_two_fin_three :
    IsCompletelyPrimeFilter (Set.Ici (2 : Fin 3)) :=
  isCompletelyPrimeFilter_Ici_fin_three (by decide)

/-- On `Fin 3`, `Set.univ` is not a completely prime filter because it contains `⊥ = 0`. -/
theorem not_isCompletelyPrimeFilter_univ_fin_three :
    ¬ IsCompletelyPrimeFilter (Set.univ : Set (Fin 3)) :=
  fun h ↦ h.bot_notMem (Set.mem_univ _)

/-- Positive non-vacuity witness for `Order.IsCompletelyPrimeFilter` on `Fin 3`. -/
theorem exists_isCompletelyPrimeFilter_fin_three : ∃ F : Set (Fin 3), IsCompletelyPrimeFilter F :=
  ⟨Set.Ici 1, isCompletelyPrimeFilter_Ici_one_fin_three⟩

/-- Negative non-tautology witness for `Order.IsCompletelyPrimeFilter` on `Fin 3`. -/
theorem exists_not_isCompletelyPrimeFilter_fin_three :
    ∃ F : Set (Fin 3), ¬ IsCompletelyPrimeFilter F :=
  ⟨Set.univ, not_isCompletelyPrimeFilter_univ_fin_three⟩

/-- The poset `Order.CompletelyPrimeFilter (Fin 3)` has at least two distinct elements. -/
scoped instance CompletelyPrimeFilter.instNontrivialFinThree :
    Nontrivial (CompletelyPrimeFilter (Fin 3)) := by
  refine ⟨⟨.ofSet (Set.Ici 1) isCompletelyPrimeFilter_Ici_one_fin_three,
    .ofSet (Set.Ici 2) isCompletelyPrimeFilter_Ici_two_fin_three, fun h ↦ ?_⟩⟩
  have hmem : (1 : Fin 3) ∈ CompletelyPrimeFilter.ofSet (Set.Ici 1)
      isCompletelyPrimeFilter_Ici_one_fin_three :=
    (CompletelyPrimeFilter.mem_ofSet _).mpr (le_refl (1 : Fin 3))
  rw [h, CompletelyPrimeFilter.mem_ofSet] at hmem
  change (2 : Fin 3) ≤ 1 at hmem
  omega
end CompletelyPrimeFilterWitnesses

/-- A complete lattice `L` is spatial if localic points `Locale.PT L` separate non-inequalities:
whenever `¬ u ≤ v`, some point `ξ : Locale.PT L` satisfies `ξ u` and `¬ ξ v`. -/
class IsSpatial (L : Type*) [CompleteLattice L] : Prop where
  /-- Localic points separate any pair of elements with `¬ u ≤ v`. -/
  exists_pt_of_not_le : ∀ ⦃u v : L⦄, ¬ u ≤ v → ∃ ξ : Locale.PT L, ξ u ∧ ¬ ξ v

/-- Point-separation characterization of `Order.IsSpatial L`. -/
@[grind =] theorem isSpatial_iff {L : Type*} [CompleteLattice L] :
    IsSpatial L ↔ ∀ ⦃u v : L⦄, ¬ u ≤ v → ∃ ξ : Locale.PT L, ξ u ∧ ¬ ξ v :=
  ⟨fun h ↦ h.exists_pt_of_not_le, fun h ↦ ⟨h⟩⟩

/-- In a spatial complete lattice, pointwise implication across all localic points reflects `≤`. -/
theorem IsSpatial.le_of_forall_pt {L : Type*} [CompleteLattice L] [IsSpatial L] {u v : L}
    (h : ∀ ξ : Locale.PT L, ξ u → ξ v) : u ≤ v := by
  by_contra hnot
  obtain ⟨ξ, hξu, hξv⟩ := IsSpatial.exists_pt_of_not_le hnot
  exact hξv (h ξ hξu)
end Order

namespace Locale
section SpatialReflectionExplicit
variable (L : Type*) [CompleteLattice L]

/-- The spatial reflection frame homomorphism `Σ : L → 𝒪(pt(L))` sending `u : L` to the open subset
`{ξ : Locale.PT L | ξ u}` of localic points at which `u` holds. -/
def spatialOpenHom : FrameHom L (TopologicalSpace.Opens (PT L)) where
  toFun u := ⟨openOfElementHom L u, u, rfl⟩
  map_inf' _ _ := by ext; simp
  map_top' := by ext; simp
  map_sSup' _ := by ext; simp

/-- Unfolding equation for `Locale.spatialOpenHom`. -/
lemma spatialOpenHom_def : ⇑(spatialOpenHom L) = fun u ↦ ⟨openOfElementHom L u, u, rfl⟩ := rfl
end SpatialReflectionExplicit
section SpatialReflectionImplicit
variable {L : Type*} [CompleteLattice L]

@[simp, grind =] lemma spatialOpenHom_apply (u : L) :
    spatialOpenHom L u = ⟨{ξ : PT L | ξ u}, u, rfl⟩ := rfl

@[grind =] lemma mem_spatialOpenHom_iff {u : L} {ξ : PT L} :
    ξ ∈ spatialOpenHom L u ↔ ξ u := Iff.rfl

/-- For every complete lattice `L`, the spatial reflection `Locale.spatialOpenHom L` is surjective
onto `TopologicalSpace.Opens (Locale.PT L)`. -/
theorem spatialOpenHom_surjective : Function.Surjective (spatialOpenHom L) := by
  rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩
end SpatialReflectionImplicit
end Locale

namespace Order
section SpatialReflectionIff
variable {L : Type*} [CompleteLattice L]

/-- A complete lattice `L` is spatial if and only if `Locale.spatialOpenHom L` is order-reflecting
(hence an order embedding). -/
theorem isSpatial_iff_spatialOpenHom_le_iff :
    IsSpatial L ↔ ∀ ⦃u v : L⦄, Locale.spatialOpenHom L u ≤ Locale.spatialOpenHom L v ↔ u ≤ v := by
  rw [isSpatial_iff]
  refine ⟨fun h u v ↦ ⟨fun huv ↦ ?_, fun huv ↦ OrderHomClass.mono (Locale.spatialOpenHom L) huv⟩,
    fun h u v huv ↦ ?_⟩
  · by_contra hnot
    obtain ⟨ξ, hξu, hξv⟩ := h hnot
    exact hξv (huv hξu)
  · have hnot : ¬ Locale.spatialOpenHom L u ≤ Locale.spatialOpenHom L v := mt (@h u v).mp huv
    rw [← SetLike.coe_subset_coe, Set.not_subset] at hnot
    simpa only [SetLike.mem_coe, Locale.mem_spatialOpenHom_iff] using hnot

/-- A complete lattice `L` is spatial if and only if `Locale.spatialOpenHom L` is injective. -/
theorem isSpatial_iff_spatialOpenHom_injective :
    IsSpatial L ↔ Function.Injective (Locale.spatialOpenHom L) := by
  rw [isSpatial_iff_spatialOpenHom_le_iff]
  refine ⟨fun h u v huv ↦ le_antisymm ((@h u v).mp huv.le) ((@h v u).mp huv.ge), fun hinj u v ↦ ?_⟩
  refine ⟨fun huv ↦ ?_, fun huv ↦ OrderHomClass.mono (Locale.spatialOpenHom L) huv⟩
  have hinf : Locale.spatialOpenHom L (u ⊓ v) = Locale.spatialOpenHom L u := by
    rw [map_inf, inf_eq_left]; exact huv
  exact inf_eq_left.mp (hinj hinf)
end SpatialReflectionIff
end Order

/-! ### Threefold characterization of localic points -/

namespace Locale.PT
section PrimeElementAndFilters
variable {L : Type*} [CompleteLattice L]

/-- The meet-prime kernel element `p_ξ = sSup {u : L | ¬ ξ u}` associated to a localic point
`ξ : Locale.PT L`. -/
def primeElement (ξ : PT L) : L := sSup {u : L | ¬ ξ u}

/-- Unfolding equation for `Locale.PT.primeElement`. -/
lemma primeElement_def (ξ : PT L) : ξ.primeElement = sSup {u : L | ¬ ξ u} := rfl

/-- The meet-prime kernel element `ξ.primeElement` coincides with `FrameHom.rightAdjoint ξ`
evaluated at `⊥ : Prop`. -/
theorem primeElement_eq_rightAdjoint_bot (ξ : PT L) :
    ξ.primeElement = ξ.rightAdjoint ⊥ :=
  congrArg sSup (Set.ext fun _ ↦ ⟨fun h hξ ↦ h hξ, fun h hξ ↦ h hξ⟩)

@[simp] lemma not_apply_primeElement (ξ : PT L) : ¬ ξ ξ.primeElement := by
  rw [primeElement_def, map_sSup]; rintro ⟨_, ⟨_, hu, rfl⟩, hξu⟩; exact hu hξu

/-- An element `u : L` lies below `ξ.primeElement` if and only if `ξ` refutes `u`. -/
@[simp, grind =] theorem le_primeElement_iff {ξ : PT L} {u : L} : u ≤ ξ.primeElement ↔ ¬ ξ u :=
  ⟨fun h hξu ↦ ξ.not_apply_primeElement (OrderHomClass.mono ξ h hξu), fun hu ↦ le_sSup hu⟩

/-- A point `ξ : Locale.PT L` holds at `u : L` if and only if `u` is not below `ξ.primeElement`. -/
theorem apply_iff_not_le_primeElement {ξ : PT L} {u : L} : ξ u ↔ ¬ u ≤ ξ.primeElement := by
  rw [le_primeElement_iff, Classical.not_not]

/-- For every localic point `ξ : Locale.PT L`, its kernel element `ξ.primeElement` is meet-prime. -/
theorem primeElement_infPrime (ξ : PT L) : InfPrime ξ.primeElement := by
  refine ⟨fun hmax ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact (le_primeElement_iff.mp (hmax le_top)) (by rw [map_top]; trivial)
  · rw [le_primeElement_iff, map_inf] at hxy
    rw [le_primeElement_iff, le_primeElement_iff]
    exact not_and_or.mp hxy

/-- The localic point `ξ_p : Locale.PT L` associated to a meet-prime element `p : L`, sending
`u ↦ ¬ u ≤ p`. -/
def ofInfPrime {p : L} (hp : InfPrime p) : PT L where
  toFun u := ¬ u ≤ p
  map_inf' x y := propext <| by rw [hp.inf_le, not_or]; rfl
  map_top' := eq_true <| by rw [top_le_iff]; exact hp.ne_top
  map_sSup' S := propext <| by
    simp only [sSup_le_iff, sSup_Prop_eq, Set.mem_image, exists_exists_and_eq_and]; push Not; rfl

/-- Unfolding equation for `Locale.PT.ofInfPrime`. -/
lemma ofInfPrime_def {p : L} (hp : InfPrime p) : ⇑(ofInfPrime hp) = fun u ↦ ¬ u ≤ p := rfl

@[simp, grind =] lemma ofInfPrime_apply {p : L} (hp : InfPrime p) (u : L) :
    ofInfPrime hp u ↔ ¬ u ≤ p := Iff.rfl

@[simp] lemma primeElement_ofInfPrime {p : L} (hp : InfPrime p) :
    (ofInfPrime hp).primeElement = p :=
  le_antisymm (sSup_le fun _ hu ↦ Classical.not_not.mp hu)
    (le_primeElement_iff.mpr (not_not_intro le_rfl))

@[simp] lemma ofInfPrime_primeElement (ξ : PT L) : ofInfPrime ξ.primeElement_infPrime = ξ :=
  FrameHom.ext fun _ ↦ propext ξ.apply_iff_not_le_primeElement.symm

/-- Pointwise order on `Locale.PT L` reverses the order on meet-prime kernel elements. -/
theorem le_iff_primeElement_ge {ξ₁ ξ₂ : PT L} : ξ₁ ≤ ξ₂ ↔ ξ₂.primeElement ≤ ξ₁.primeElement := by
  refine ⟨fun h ↦ le_primeElement_iff.mpr fun hξ₁ ↦ ξ₂.not_apply_primeElement (h _ hξ₁),
    fun h u hξ₁ ↦ ?_⟩
  rw [apply_iff_not_le_primeElement] at hξ₁ ⊢
  exact fun hu ↦ hξ₁ (le_trans hu h)

/-- Topological specialization `ξ₁ ⤳ ξ₂` in `Locale.PT L` coincides with `ξ₂ ≤ ξ₁`. -/
theorem specializes_iff_ge {ξ₁ ξ₂ : PT L} : (ξ₁ ⤳ ξ₂) ↔ ξ₂ ≤ ξ₁ := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h u hξ₂ ↦ h {ξ | ξ u} ⟨u, rfl⟩ hξ₂, fun h U hU hξ₂ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (isOpen_iff L U).mp hU
  exact h u hξ₂

/-- Topological specialization `ξ₁ ⤳ ξ₂` in `Locale.PT L` coincides with `ξ₁.primeElement ≤
ξ₂.primeElement`. -/
theorem specializes_iff_primeElement_le {ξ₁ ξ₂ : PT L} :
    (ξ₁ ⤳ ξ₂) ↔ ξ₁.primeElement ≤ ξ₂.primeElement :=
  specializes_iff_ge.trans le_iff_primeElement_ge

/-- The truth set `{u : L | ξ u}` of a localic point `ξ : Locale.PT L` is a completely prime
filter. -/
theorem isCompletelyPrimeFilter_setOf (ξ : PT L) :
    Order.IsCompletelyPrimeFilter {u : L | ξ u} := by
  refine ⟨by rw [Set.mem_ofPred_eq, map_top]; trivial,
    by rw [Set.mem_ofPred_eq, map_bot]; rintro ⟨⟩, ?_, ?_, ?_⟩
  · intro x y hx hy; simp only [Set.mem_ofPred_eq, map_inf] at hx hy ⊢; exact ⟨hx, hy⟩
  · intro x y hx hxy; exact OrderHomClass.mono ξ hxy hx
  · intro S hS
    simpa only [Set.mem_ofPred_eq, map_sSup, sSup_Prop_eq, Set.mem_image,
      exists_exists_and_eq_and] using hS

/-- The bundled completely prime truth filter `{u : L | ξ u}` of a localic point `ξ : Locale.PT L`.
-/
def toCompletelyPrimeFilter (ξ : PT L) : Order.CompletelyPrimeFilter L :=
  .ofSet {u : L | ξ u} ξ.isCompletelyPrimeFilter_setOf

/-- Unfolding equation for `Locale.PT.toCompletelyPrimeFilter`. -/
lemma toCompletelyPrimeFilter_def (ξ : PT L) :
    ξ.toCompletelyPrimeFilter = .ofSet {u : L | ξ u} ξ.isCompletelyPrimeFilter_setOf := rfl

@[simp, grind =] lemma mem_toCompletelyPrimeFilter_iff {ξ : PT L} {u : L} :
    u ∈ ξ.toCompletelyPrimeFilter ↔ ξ u := Iff.rfl

/-- The truth filter of `ofInfPrime hp` is the complement of the principal ideal `Set.Iic p`. -/
@[simp] theorem coe_toCompletelyPrimeFilter_ofInfPrime {p : L} (hp : InfPrime p) :
    ((ofInfPrime hp).toCompletelyPrimeFilter : Set L) = (Set.Iic p)ᶜ := rfl

/-- The localic point `χ_F : Locale.PT L` associated to a bundled completely prime filter `F`. -/
def ofCompletelyPrimeFilter (F : Order.CompletelyPrimeFilter L) : PT L where
  toFun u := u ∈ F
  map_inf' _ _ := propext F.inf_mem_iff
  map_top' := eq_true F.top_mem
  map_sSup' S := propext <| by
    simp only [F.sSup_mem_iff, sSup_Prop_eq, Set.mem_image, exists_exists_and_eq_and]

/-- Unfolding equation for `Locale.PT.ofCompletelyPrimeFilter`. -/
lemma ofCompletelyPrimeFilter_def (F : Order.CompletelyPrimeFilter L) :
    ⇑(ofCompletelyPrimeFilter F) = fun u ↦ u ∈ F := rfl

@[simp, grind =] lemma ofCompletelyPrimeFilter_apply (F : Order.CompletelyPrimeFilter L) (u : L) :
    ofCompletelyPrimeFilter F u ↔ u ∈ F := Iff.rfl

@[simp] lemma toCompletelyPrimeFilter_ofCompletelyPrimeFilter (F : Order.CompletelyPrimeFilter L) :
    (ofCompletelyPrimeFilter F).toCompletelyPrimeFilter = F :=
  Order.CompletelyPrimeFilter.ext fun _ ↦ Iff.rfl

@[simp] lemma ofCompletelyPrimeFilter_toCompletelyPrimeFilter (ξ : PT L) :
    ofCompletelyPrimeFilter ξ.toCompletelyPrimeFilter = ξ := FrameHom.ext fun _ ↦ rfl
end PrimeElementAndFilters
section OrderIsosExplicit
variable (L : Type*) [CompleteLattice L]

/-- Order isomorphism between localic points `Locale.PT L` (ordered pointwise) and the order dual
of meet-prime elements `{p : L // InfPrime p}ᵒᵈ`. -/
def orderIsoInfPrimeDual : PT L ≃o {p : L // InfPrime p}ᵒᵈ where
  toFun ξ := OrderDual.toDual ⟨ξ.primeElement, ξ.primeElement_infPrime⟩
  invFun p := ofInfPrime (OrderDual.ofDual p).property
  left_inv ξ := ξ.ofInfPrime_primeElement
  right_inv p := OrderDual.ofDual.injective (Subtype.ext
      (primeElement_ofInfPrime p.ofDual.property))
  map_rel_iff' := le_iff_primeElement_ge.symm

/-- Order isomorphism between localic points `Locale.PT L` and bundled completely prime filters
`Order.CompletelyPrimeFilter L` ordered by inclusion. -/
def orderIsoCompletelyPrimeFilter : PT L ≃o Order.CompletelyPrimeFilter L where
  toFun := toCompletelyPrimeFilter
  invFun := ofCompletelyPrimeFilter
  left_inv := ofCompletelyPrimeFilter_toCompletelyPrimeFilter
  right_inv := toCompletelyPrimeFilter_ofCompletelyPrimeFilter
  map_rel_iff' := Iff.rfl
end OrderIsosExplicit
section OrderIsosSimp
variable {L : Type*} [CompleteLattice L]

/-- Unfolding equation for `Locale.PT.orderIsoInfPrimeDual`. -/
lemma orderIsoInfPrimeDual_def :
    ⇑(orderIsoInfPrimeDual L) =
      fun ξ : PT L ↦ OrderDual.toDual ⟨ξ.primeElement, ξ.primeElement_infPrime⟩ := rfl

/-- Unfolding equation for `Locale.PT.orderIsoCompletelyPrimeFilter`. -/
lemma orderIsoCompletelyPrimeFilter_def :
    ⇑(orderIsoCompletelyPrimeFilter L) = toCompletelyPrimeFilter := rfl

@[simp] lemma orderIsoInfPrimeDual_apply (ξ : PT L) :
    orderIsoInfPrimeDual L ξ = OrderDual.toDual ⟨ξ.primeElement, ξ.primeElement_infPrime⟩ := rfl

@[simp] lemma orderIsoInfPrimeDual_symm_apply (p : {p : L // InfPrime p}ᵒᵈ) :
    (orderIsoInfPrimeDual L).symm p = ofInfPrime (OrderDual.ofDual p).property := rfl

@[simp] lemma orderIsoCompletelyPrimeFilter_apply (ξ : PT L) :
    orderIsoCompletelyPrimeFilter L ξ = ξ.toCompletelyPrimeFilter := rfl

@[simp] lemma orderIsoCompletelyPrimeFilter_symm_apply (F : Order.CompletelyPrimeFilter L) :
    (orderIsoCompletelyPrimeFilter L).symm F = ofCompletelyPrimeFilter F := rfl
end OrderIsosSimp
end Locale.PT

namespace Order

/-- A complete lattice `L` is spatial if and only if every element `u : L` equals the meet of all
meet-prime elements above `u`. -/
theorem isSpatial_iff_eq_sInf_infPrime {L : Type*} [CompleteLattice L] :
    IsSpatial L ↔ ∀ u : L, u = sInf {p : L | InfPrime p ∧ u ≤ p} := by
  rw [isSpatial_iff]
  refine ⟨fun h u ↦ le_antisymm (le_sInf fun _ hp ↦ hp.2) ?_, fun h u v huv ↦ ?_⟩
  · by_contra hnot
    obtain ⟨ξ, hξs, hξu⟩ := h hnot
    have hmem : ξ.primeElement ∈ {p : L | InfPrime p ∧ u ≤ p} :=
      ⟨ξ.primeElement_infPrime, Locale.PT.le_primeElement_iff.mpr hξu⟩
    exact (Locale.PT.le_primeElement_iff.mp (sInf_le hmem)) hξs
  · rw [h v, le_sInf_iff] at huv
    push Not at huv
    obtain ⟨p, ⟨hp, hvp⟩, hup⟩ := huv
    exact ⟨Locale.PT.ofInfPrime hp, hup, Classical.not_not.mpr hvp⟩
end Order

/-! ### Sobriety of localic spectra, sober duality, and atomless pointless Boolean frames -/

namespace Locale.PT
section Sobriety
variable {L : Type*} [CompleteLattice L]

/-- The localic spectrum `Locale.PT L` of any complete lattice `L` is a `T₀` space. -/
instance instT0Space : T0Space (PT L) :=
  (t0Space_iff_inseparable (PT L)).mpr fun _ _ h ↦
    le_antisymm (specializes_iff_ge.mp h.symm.specializes) (specializes_iff_ge.mp h.specializes)

/-- The localic spectrum `Locale.PT L` of any complete lattice `L` is quasi-sober (hence sober). -/
instance instQuasiSober : QuasiSober (PT L) where
  sober {Z} hZ hZc := by
    let ξZ : PT L :=
      { toFun := fun u ↦ (Z ∩ {ξ : PT L | ξ u}).Nonempty
        map_inf' := fun u v ↦ propext <|
          ⟨fun ⟨ξ, hξZ, hξuv⟩ ↦ by
              rw [Set.mem_ofPred_eq, map_inf] at hξuv
              exact ⟨⟨ξ, hξZ, hξuv.1⟩, ⟨ξ, hξZ, hξuv.2⟩⟩,
            fun ⟨hu, hv⟩ ↦ by
              obtain ⟨ξ, hξZ, hξu, hξv⟩ := hZ.isPreirreducible _ _ ⟨u, rfl⟩ ⟨v, rfl⟩ hu hv
              exact ⟨ξ, hξZ, by rw [Set.mem_ofPred_eq, map_inf]; exact ⟨hξu, hξv⟩⟩⟩
        map_top' := eq_true <| hZ.nonempty.mono fun ξ hξ ↦
          ⟨hξ, by rw [Set.mem_ofPred_eq, map_top]; trivial⟩
        map_sSup' := fun S ↦ propext <| by
          simp only [sSup_Prop_eq, Set.mem_image, exists_exists_and_eq_and]
          refine ⟨fun ⟨ξ, hξZ, hξS⟩ ↦ ?_, fun ⟨s, hsS, ξ, hξZ, hξs⟩ ↦ ?_⟩
          · simp only [Set.mem_ofPred_eq, map_sSup, sSup_Prop_eq, Set.mem_image,
              exists_exists_and_eq_and] at hξS
            obtain ⟨s, hsS, hξs⟩ := hξS
            exact ⟨s, hsS, ξ, hξZ, hξs⟩
          · exact ⟨ξ, hξZ, OrderHomClass.mono ξ (le_sSup hsS) hξs⟩ }
    have hmem_closed : ∀ {C : Set (PT L)}, IsClosed C → (ξZ ∈ C ↔ Z ⊆ C) := by
      intro C hC
      obtain ⟨u, hu⟩ := (isOpen_iff L Cᶜ).mp hC.isOpen_compl
      have hCu : C = {ξ : PT L | ¬ ξ u} := by rw [← compl_compl C, ← hu]; rfl
      rw [hCu]
      change ¬ (Z ∩ {ξ : PT L | ξ u}).Nonempty ↔ Z ⊆ {ξ : PT L | ¬ ξ u}
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h ξ hξZ hξu ↦ h ξ ⟨hξZ, hξu⟩, fun h ξ ⟨hξZ, hξu⟩ ↦ h hξZ hξu⟩
    have hξZ_mem : ξZ ∈ Z := (hmem_closed hZc).mpr Set.Subset.rfl
    exact ⟨ξZ, (isGenericPoint_iff_forall_closed hZc hξZ_mem).mpr
      fun _ hC hξC ↦ (hmem_closed hC).mp hξC⟩
end Sobriety
end Locale.PT

namespace Order

/-- A complete lattice `L` is spatial if and only if `Locale.spatialOpenHom L` is bijective. -/
theorem isSpatial_iff_bijective_spatialOpenHom {L : Type*} [CompleteLattice L] :
    IsSpatial L ↔ Function.Bijective (Locale.spatialOpenHom L) :=
  isSpatial_iff_spatialOpenHom_injective.trans
    ⟨fun hinj ↦ ⟨hinj, Locale.spatialOpenHom_surjective⟩, fun hbij ↦ hbij.1⟩
end Order

namespace Locale
section SpatialOrderIsoExplicit
variable (L : Type*) [CompleteLattice L] [Order.IsSpatial L]

/-- For a spatial complete lattice `L`, the spatial reflection upgrades to an explicit order
isomorphism `L ≃o TopologicalSpace.Opens (Locale.PT L)` whose inverse is the right adjoint
`U ↦ sSup {u : L | spatialOpenHom L u ≤ U}`. -/
def spatialOpenOrderIso : L ≃o TopologicalSpace.Opens (PT L) where
  toFun := spatialOpenHom L
  invFun U := sSup {u : L | spatialOpenHom L u ≤ U}
  left_inv := (spatialOpenHom L).forall_le_iff_rightAdjoint_apply_eq.mp
    fun _ _ h ↦ Order.IsSpatial.le_of_forall_pt h
  right_inv :=
    (spatialOpenHom L).surjective_iff_apply_rightAdjoint_eq.mp spatialOpenHom_surjective
  map_rel_iff' {a b} :=
    have h := Order.isSpatial_iff_spatialOpenHom_le_iff (L := L).mp inferInstance
    @h a b
end SpatialOrderIsoExplicit
section SpatialOrderIsoSimp
variable {L : Type*} [CompleteLattice L] [Order.IsSpatial L]

@[simp] lemma coe_spatialOpenOrderIso : ⇑(spatialOpenOrderIso L) = spatialOpenHom L := rfl

/-- Evaluation formula for `Locale.spatialOpenOrderIso`. -/
lemma spatialOpenOrderIso_apply (u : L) : spatialOpenOrderIso L u = spatialOpenHom L u := rfl

@[simp] lemma spatialOpenOrderIso_symm_apply (U : TopologicalSpace.Opens (PT L)) :
    (spatialOpenOrderIso L).symm U = sSup {u : L | spatialOpenHom L u ≤ U} := rfl
end SpatialOrderIsoSimp
end Locale
section SpaceDuality

/-- For any topological space `X`, the frame of open subsets `TopologicalSpace.Opens X` is spatial.
-/
instance TopologicalSpace.Opens.instIsSpatial {X : Type*} [TopologicalSpace X] :
    Order.IsSpatial (TopologicalSpace.Opens X) where
  exists_pt_of_not_le {U V} hUV := by
    rw [← SetLike.coe_subset_coe, Set.not_subset] at hUV
    obtain ⟨x, hxU, hxV⟩ := hUV
    exact ⟨Locale.localePointOfSpacePoint X x, hxU, hxV⟩

namespace Locale
section OpensHelpers
variable {X : Type*} [TopologicalSpace X]

/-- An open set `U` meets `(ξ.primeElement : Set X)ᶜ` if and only if `ξ U` holds. -/
theorem nonempty_compl_primeElement_inter_iff (ξ : PT (TopologicalSpace.Opens X))
    (U : TopologicalSpace.Opens X) :
    ((ξ.primeElement : Set X)ᶜ ∩ (U : Set X)).Nonempty ↔ ξ U := by
  rw [ξ.apply_iff_not_le_primeElement, ← SetLike.coe_subset_coe]
  refine ⟨fun ⟨x, hxnot, hxU⟩ hsub ↦ hxnot (hsub hxU), fun hnot ↦ ?_⟩
  obtain ⟨x, hxU, hxnot⟩ := Set.not_subset.mp hnot
  exact ⟨x, hxnot, hxU⟩

/-- For every localic point `ξ` of `TopologicalSpace.Opens X`, the closed set
`(ξ.primeElement : Set X)ᶜ` is irreducible. -/
theorem isIrreducible_compl_primeElement (ξ : PT (TopologicalSpace.Opens X)) :
    IsIrreducible ((ξ.primeElement : Set X)ᶜ) := by
  refine ⟨?_, fun A B hA hB hZA hZB ↦ ?_⟩
  · have htop : ((ξ.primeElement : Set X)ᶜ ∩ ((⊤ : TopologicalSpace.Opens X) : Set X)).Nonempty :=
      (nonempty_compl_primeElement_inter_iff ξ ⊤).mpr (by rw [map_top]; trivial)
    exact htop.mono Set.inter_subset_left
  · let U : TopologicalSpace.Opens X := ⟨A, hA⟩
    let V : TopologicalSpace.Opens X := ⟨B, hB⟩
    have hUV : ξ (U ⊓ V) := by
      rw [map_inf]
      exact ⟨(nonempty_compl_primeElement_inter_iff ξ U).mp hZA,
        (nonempty_compl_primeElement_inter_iff ξ V).mp hZB⟩
    exact (nonempty_compl_primeElement_inter_iff ξ (U ⊓ V)).mpr hUV

/-- Continuity of the spatial unit map `Locale.localePointOfSpacePoint X`. -/
theorem continuous_localePointOfSpacePoint : Continuous (localePointOfSpacePoint X) :=
  continuous_def.mpr fun S hS ↦ by
    obtain ⟨U, rfl⟩ := (PT.isOpen_iff _ S).mp hS
    exact U.isOpen
end OpensHelpers
section SoberHomeomorphExplicit
variable (X : Type*) [TopologicalSpace X] [T0Space X] [QuasiSober X]

/-- For a sober (`T₀` and quasi-sober) space `X`, the spatial unit map
`Locale.localePointOfSpacePoint X` upgrades to a homeomorphism
`X ≃ₜ Locale.PT (TopologicalSpace.Opens X)` whose inverse sends `ξ` to the unique generic point of
`(ξ.primeElement : Set X)ᶜ`. -/
noncomputable def homeomorphPTOpens : X ≃ₜ PT (TopologicalSpace.Opens X) where
  toFun := localePointOfSpacePoint X
  invFun ξ := (isIrreducible_compl_primeElement ξ).genericPoint
  left_inv x := by
    let ξ := localePointOfSpacePoint X x
    have hgen := (isIrreducible_compl_primeElement ξ).isGenericPoint_genericPoint
      ξ.primeElement.isOpen.isClosed_compl
    refine (inseparable_iff_forall_isOpen.mpr fun A hA ↦ ?_).eq
    exact (hgen.mem_open_set_iff hA).trans (nonempty_compl_primeElement_inter_iff ξ ⟨A, hA⟩)
  right_inv ξ := FrameHom.ext fun U ↦ propext <| by
    have hgen := (isIrreducible_compl_primeElement ξ).isGenericPoint_genericPoint
      ξ.primeElement.isOpen.isClosed_compl
    exact (hgen.mem_open_set_iff U.isOpen).trans (nonempty_compl_primeElement_inter_iff ξ U)
  continuous_toFun := continuous_localePointOfSpacePoint
  continuous_invFun := continuous_def.mpr fun A hA ↦ ⟨⟨A, hA⟩, Set.ext fun ξ ↦ by
    have hgen := (isIrreducible_compl_primeElement ξ).isGenericPoint_genericPoint
      ξ.primeElement.isOpen.isClosed_compl
    exact ((hgen.mem_open_set_iff hA).trans (nonempty_compl_primeElement_inter_iff ξ ⟨A, hA⟩)).symm⟩
end SoberHomeomorphExplicit
section SoberHomeomorphAPI
variable {X : Type*} [TopologicalSpace X]

@[simp] lemma coe_homeomorphPTOpens [T0Space X] [QuasiSober X] :
    ⇑(homeomorphPTOpens X) = localePointOfSpacePoint X := rfl

/-- Evaluation formula for `Locale.homeomorphPTOpens`. -/
lemma homeomorphPTOpens_apply [T0Space X] [QuasiSober X] (x : X) :
    homeomorphPTOpens X x = localePointOfSpacePoint X x := rfl

/-- The inverse of `Locale.homeomorphPTOpens X` sends each `ξ : Locale.PT (Opens X)` to the generic
point of the irreducible closed subset `(ξ.primeElement : Set X)ᶜ`. -/
theorem isGenericPoint_homeomorphPTOpens_symm [T0Space X] [QuasiSober X]
    (ξ : PT (TopologicalSpace.Opens X)) :
    IsGenericPoint ((homeomorphPTOpens X).symm ξ) ((ξ.primeElement : Set X)ᶜ) :=
  (isIrreducible_compl_primeElement ξ).isGenericPoint_genericPoint
    ξ.primeElement.isOpen.isClosed_compl

@[simp] lemma mem_open_homeomorphPTOpens_symm_iff [T0Space X] [QuasiSober X]
    (ξ : PT (TopologicalSpace.Opens X)) (U : TopologicalSpace.Opens X) :
    (homeomorphPTOpens X).symm ξ ∈ U ↔ ξ U :=
  Eq.to_iff (congrFun (congrArg DFunLike.coe ((homeomorphPTOpens X).apply_symm_apply ξ)) U)

/-- A topological space `X` is sober (`T0Space X ∧ QuasiSober X`) if and only if the spatial unit
map `Locale.localePointOfSpacePoint X` is a homeomorphism. -/
theorem t0Space_and_quasiSober_iff_isHomeomorph_localePointOfSpacePoint :
    (T0Space X ∧ QuasiSober X) ↔ IsHomeomorph (localePointOfSpacePoint X) := by
  refine ⟨fun ⟨ht0, hqs⟩ ↦ ?_, fun hf ↦ ?_⟩
  · let _ := ht0; let _ := hqs
    exact (homeomorphPTOpens X).isHomeomorph
  · exact ⟨(t0Space_iff_inseparable X).mpr fun _ _ hxy ↦ hf.injective (hxy.map hf.continuous).eq,
      hf.isClosedEmbedding.quasiSober⟩
end SoberHomeomorphAPI
end Locale
end SpaceDuality

/-! ### Atomless complete Boolean algebras and the regular opens of `ℚ` -/

namespace Order
section AtomlessPointless
variable {B : Type*} [CompleteBooleanAlgebra B]

/-- Every atomless complete Boolean algebra `B` has empty localic spectrum `Locale.PT B`. -/
theorem isEmpty_pt_of_atomless_completeBooleanAlgebra
    (h_atomless : ∀ b : B, ⊥ < b → ∃ c : B, ⊥ < c ∧ c < b) : IsEmpty (Locale.PT B) := by
  refine ⟨fun ξ ↦ ?_⟩
  let p := ξ.primeElement
  have hp : InfPrime p := ξ.primeElement_infPrime
  have hp_compl_pos : ⊥ < pᶜ :=
    bot_lt_iff_ne_bot.mpr fun hpc ↦ hp.ne_top (compl_eq_bot.mp hpc)
  obtain ⟨c, hc_pos, hc_lt⟩ := h_atomless pᶜ hp_compl_pos
  have hinf : (p ⊔ c) ⊓ (p ⊔ cᶜ) ≤ p := by rw [← sup_inf_left, inf_compl_eq_bot, sup_bot_eq]
  rcases hp.inf_le.mp hinf with hleft | hright
  · exact hc_pos.not_ge (inf_compl_eq_bot (a := p) ▸ le_inf (le_sup_right.trans hleft) hc_lt.le)
  · exact hc_lt.not_ge (compl_le_iff_compl_le.mp (le_sup_right.trans hright))

/-- Every nontrivial atomless complete Boolean algebra `B` is a non-spatial complete lattice. -/
theorem not_isSpatial_of_atomless_completeBooleanAlgebra [Nontrivial B]
    (h_atomless : ∀ b : B, ⊥ < b → ∃ c : B, ⊥ < c ∧ c < b) : ¬ IsSpatial B := by
  intro hs
  have hnot : ¬ (⊤ : B) ≤ ⊥ := fun h ↦ bot_ne_top (top_le_iff.mp h)
  obtain ⟨ξ, _⟩ := IsSpatial.exists_pt_of_not_le hnot
  exact (isEmpty_pt_of_atomless_completeBooleanAlgebra h_atomless).false ξ
end AtomlessPointless
end Order

namespace TopologicalSpace.Opens
section RegularOpensGeneral

/-- The Booleanization sublocale `𝒪(X)_{¬¬}` of regular open subsets `{U : Opens X | Uᶜᶜ = U}` of
a topological space `X`, realized via `Sublocale.booleanization`. -/
abbrev regularOpensSublocale (X : Type*) [TopologicalSpace X] : Sublocale (Opens X) :=
  Sublocale.booleanization

/-- `TopologicalSpace.Opens.regularOpensSublocale X` is definitionally `Sublocale.booleanization`
on `TopologicalSpace.Opens X`. -/
theorem regularOpensSublocale_eq_booleanization (X : Type*) [TopologicalSpace X] :
    regularOpensSublocale X = (Sublocale.booleanization : Sublocale (Opens X)) := rfl

/-- For every nonempty topological space `X`, `regularOpensSublocale X` (`Sublocale.booleanization`
on `Opens X`) is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialRegularOpensSublocale {X : Type*} [TopologicalSpace X] [Nonempty X] :
    Nontrivial (regularOpensSublocale X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hval : ((⊥ : regularOpensSublocale X) : Opens X) =
      ((⊤ : regularOpensSublocale X) : Opens X) := congrArg Subtype.val h
  rw [Sublocale.coe_bot_booleanization, Sublocale.coe_top_carrier] at hval
  have hx : x ∈ (⊥ : Opens X) := hval ▸ mem_top x
  exact Set.notMem_empty x hx
end RegularOpensGeneral
section RegularOpensRat

/-- The complete Boolean algebra `TopologicalSpace.Opens.regularOpensSublocale ℚ` is nontrivial. -/
theorem nontrivial_regularOpensSublocale_rat : Nontrivial (regularOpensSublocale ℚ) :=
  inferInstance

/-- The complete Boolean algebra `TopologicalSpace.Opens.regularOpensSublocale ℚ` of regular open
subsets of `ℚ` is atomless: every nonzero regular open strictly contains a nonzero regular open. -/
theorem exists_lt_lt_regularOpensSublocale_rat (b : regularOpensSublocale ℚ) (hb : ⊥ < b) :
    ∃ c : regularOpensSublocale ℚ, ⊥ < c ∧ c < b := by
  have hne : ((b : Opens ℚ) : Set ℚ).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    apply hb.ne'
    ext1
    rw [Sublocale.coe_bot_booleanization]
    exact Opens.ext hemp
  obtain ⟨q₁, hq₁⟩ := hne
  obtain ⟨l, u, ⟨hlq₁, hq₁u⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((b : Opens ℚ).isOpen.mem_nhds hq₁)
  obtain ⟨m₁, hlm₁, hm₁q₁⟩ := exists_between hlq₁
  obtain ⟨m₂, hq₁m₂, hm₂u⟩ := exists_between hq₁u
  let V₁ : Opens ℚ := ⟨Set.Ioo l q₁, isOpen_Ioo⟩
  let V₂ : Opens ℚ := ⟨Set.Ioo q₁ u, isOpen_Ioo⟩
  have hV₁_le : V₁ ≤ (b : Opens ℚ) := (Set.Ioo_subset_Ioo_right hq₁u.le).trans hsub
  have hV₂_le : V₂ ≤ (b : Opens ℚ) := (Set.Ioo_subset_Ioo_left hlq₁.le).trans hsub
  have hdisj : V₁ ≤ V₂ᶜ := by
    rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    rintro x ⟨hx₁, hx₂⟩
    exact lt_asymm hx₁.2 hx₂.1
  let c : regularOpensSublocale ℚ :=
    ⟨V₁ᶜᶜ, Sublocale.mem_booleanization_iff.mpr (compl_compl_compl V₁ᶜ)⟩
  refine ⟨c, bot_lt_iff_ne_bot.mpr fun hc ↦ ?_, lt_of_le_of_ne ?_ fun hcb ↦ ?_⟩
  · have hval : (c : Opens ℚ) = ⊥ := by rw [hc, Sublocale.coe_bot_booleanization]
    have hm₁c : m₁ ∈ (c : Opens ℚ) :=
      SetLike.coe_subset_coe.mp (le_compl_compl (a := V₁)) ⟨hlm₁, hm₁q₁⟩
    rw [hval] at hm₁c
    exact Set.notMem_empty m₁ hm₁c
  · change V₁ᶜᶜ ≤ (b : Opens ℚ)
    exact (compl_anti (compl_anti hV₁_le)).trans_eq (Sublocale.mem_booleanization_iff.mp b.property)
  · have hc_le_compl : (c : Opens ℚ) ≤ V₂ᶜ :=
      (compl_anti (compl_anti hdisj)).trans_eq (compl_compl_compl V₂)
    have hm₂V₂ : m₂ ∈ V₂ := ⟨hq₁m₂, hm₂u⟩
    have hm₂c : m₂ ∈ (c : Opens ℚ) := hcb ▸ hV₂_le hm₂V₂
    have hbot : m₂ ∈ V₂ ⊓ V₂ᶜ := ⟨hm₂V₂, hc_le_compl hm₂c⟩
    rw [inf_compl_eq_bot] at hbot
    exact Set.notMem_empty m₂ hbot

/-- The complete Boolean frame `TopologicalSpace.Opens.regularOpensSublocale ℚ`
(`(Sublocale.booleanization : Sublocale (Opens ℚ))`) has no localic points. -/
scoped instance instIsEmptyPTRegularOpensSublocaleRat :
    IsEmpty (Locale.PT (regularOpensSublocale ℚ)) :=
  Order.isEmpty_pt_of_atomless_completeBooleanAlgebra exists_lt_lt_regularOpensSublocale_rat

/-- The complete Boolean frame `TopologicalSpace.Opens.regularOpensSublocale ℚ`
(`(Sublocale.booleanization : Sublocale (Opens ℚ))`) is non-spatial. -/
theorem not_isSpatial_regularOpensSublocale_rat :
    ¬ Order.IsSpatial (regularOpensSublocale ℚ) :=
  Order.not_isSpatial_of_atomless_completeBooleanAlgebra exists_lt_lt_regularOpensSublocale_rat
end RegularOpensRat
end TopologicalSpace.Opens
