module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.PFilter
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Order.Minimal

/-!
# Filtering Subsets and Principal Filtering Subsets

This module develops the general order-theoretic theory of filtering subsets and principal
filtering subsets on types equipped with `≤`, preorders, partial orders, meet-semilattices, and
linear orders, bridging directly to Mathlib's `IsUpperSet`, `DirectedOn`, `Set.Ici`,
`Order.IsPFilter`, and `Order.IsIdeal`:

1. **Filtering subsets (
 )**: `_root_.IsFilteringSubset` on `[LE α]` as
   upward closure `(FS1)` (`IsUpperSet F`) and downward directedness `(FS2)`
   (`DirectedOn (· ≥ ·) F`), with `IsFilteringSubset.toUpperSet`, `isFilteringSubset_empty`,
   `isFilteringSubset_univ_iff`, `isFilteringSubset_univ_iff_isCodirectedOrder`, `OrderIso`
   transport, directed unions (`IsFilteringSubset.sUnion`, `IsFilteringSubset.sUnion_of_isChain`,
   `IsFilteringSubset.iUnion`),
   duality with `Order.IsIdeal` via `OrderDual`, bridges to `Order.IsPFilter` and `Order.PFilter`
   (`isFilteringSubset_iff_empty_or_isPFilter`, `Order.PFilter.isFilteringSubset`,
   `IsFilteringSubset.toPFilter`), meet-semilattice characterization, and the linear-order
   equivalence with arbitrary upper sets (`isFilteringSubset_iff_isUpperSet`,
   `IsFilteringSubset.orderIsoUpperSetDual`).
2. **Principal filtering subsets and finiteness / well-foundedness criteria
**: `_root_.IsPrincipalFilteringSubset`
   (`∃ a, F = Set.Ici a`), `IsLeast` characterizations, uniqueness of generators on partial orders
   (`IsPrincipalFilteringSubset.existsUnique`), principality of finite nonempty filtering subsets
   (`IsFilteringSubset.isPrincipalFilteringSubset_of_finite`) and nonempty filtering subsets in
   well-founded preorders (`IsFilteringSubset.isPrincipalFilteringSubset_of_wellFoundedLT`), and
   non-principality of `Set.univ` in preorders without minimal elements
   (`not_isPrincipalFilteringSubset_univ_of_noMinOrder`).
3. **Nontrivial separation witnesses**: explicit
   positive and negative witnesses on `Bool`, `Bool × Bool`
   (`Order.boolProdUpperSetWitness`), `ℤ`, and `ℕ` (`isFilteringSubset_nat_iff`).

## Main declarations

- `IsFilteringSubset`, `isFilteringSubset_def`, `isFilteringSubset_iff`,
  `isFilteringSubset_iff_forall`, `IsFilteringSubset.isUpperSet`, `IsFilteringSubset.mem_of_le`,
  `IsFilteringSubset.directedOn`, `IsFilteringSubset.exists_le`, `IsFilteringSubset.toUpperSet`
- `isFilteringSubset_empty`, `isFilteringSubset_univ_iff`,
  `isFilteringSubset_univ_iff_isCodirectedOrder`, `isFilteringSubset_univ`,
  `IsFilteringSubset.preimage_orderIso`, `IsFilteringSubset.image_orderIso`,
  `isFilteringSubset_preimage_orderIso_iff`, `isFilteringSubset_image_orderIso_iff`,
  `IsFilteringSubset.sUnion`, `IsFilteringSubset.sUnion_of_isChain`, `IsFilteringSubset.iUnion`
- `isFilteringSubset_preimage_ofDual_iff`, `isFilteringSubset_preimage_toDual_iff`,
  `isFilteringSubset_toDual_iff`, `Order.isIdeal_iff_isFilteringSubset_preimage_ofDual`,
  `Order.isIdeal_preimage_ofDual_iff_isFilteringSubset`,
  `Order.isIdeal_iff_isFilteringSubset_preimage_toDual`,
  `Order.isIdeal_preimage_toDual_iff_isFilteringSubset`,
  `isFilteringSubset_iff_empty_or_isIdeal_preimage_ofDual`,
  `isFilteringSubset_iff_empty_or_isIdeal_preimage_toDual`,
  `Order.Ideal.isFilteringSubset_preimage_ofDual`,
  `Order.Ideal.isFilteringSubset_preimage_toDual`
- `isFilteringSubset_Ici`, `isFilteringSubset_upperClosure_iff`,
  `IsFilteringSubset.upperClosure_image_orderHom`, `IsFilteringSubset.eq_univ_of_isBot_mem`,
  `IsFilteringSubset.eq_univ_of_bot_mem`, `isFilteringSubset_and_nonempty_iff_isPFilter`,
  `isFilteringSubset_iff_empty_or_isPFilter`, `Order.IsPFilter.isFilteringSubset`,
  `Order.PFilter.isFilteringSubset`, `IsFilteringSubset.toPFilter`,
  `isFilteringSubset_singleton_iff`, `not_isFilteringSubset_singleton_bot`,
  `isFilteringSubset_iff_isUpperSet_and_inf_mem`, `IsFilteringSubset.inter`,
  `isFilteringSubset_iff_isUpperSet`, `IsFilteringSubset.union`, `IsFilteringSubset.sInter`,
  `IsFilteringSubset.orderIsoUpperSetDual`
- `IsPrincipalFilteringSubset`, `isPrincipalFilteringSubset_def`,
  `isPrincipalFilteringSubset_iff`, `isPrincipalFilteringSubset_Ici`,
  `isPrincipalFilteringSubset_univ_iff`, `isPrincipalFilteringSubset_univ`,
  `IsPrincipalFilteringSubset.preimage_orderIso`, `IsPrincipalFilteringSubset.image_orderIso`,
  `isPrincipalFilteringSubset_preimage_orderIso_iff`,
  `isPrincipalFilteringSubset_image_orderIso_iff`, `IsPrincipalFilteringSubset.nonempty`,
  `IsPrincipalFilteringSubset.isFilteringSubset`, `IsPrincipalFilteringSubset.isPFilter`,
  `not_isPrincipalFilteringSubset_empty`,
  `isPrincipalFilteringSubset_iff_isUpperSet_and_exists_isLeast`,
  `IsFilteringSubset.isPrincipalFilteringSubset_iff_exists_isLeast`,
  `isPrincipalFilteringSubset_iff_isFilteringSubset_and_exists_isLeast`,
  `Order.PFilter.isPrincipalFilteringSubset_iff`, `IsFilteringSubset.exists_le_finset`,
  `IsFilteringSubset.isPrincipalFilteringSubset_of_finite`,
  `isFilteringSubset_iff_empty_or_principal_of_finite`,
  `IsFilteringSubset.isPrincipalFilteringSubset_of_nonempty`,
  `isFilteringSubset_iff_empty_or_principal`,
  `IsFilteringSubset.isPrincipalFilteringSubset_of_wellFoundedLT`,
  `isFilteringSubset_iff_empty_or_principal_of_wellFoundedLT`,
  `not_isPrincipalFilteringSubset_univ_of_noMinOrder`,
  `IsPrincipalFilteringSubset.existsUnique`, `IsPrincipalFilteringSubset.eq_of_isLeast`
- `isPrincipalFilteringSubset_singleton_true_bool`, `isFilteringSubset_singleton_true_bool`,
  `isPrincipalFilteringSubset_univ_bool`, `isFilteringSubset_univ_bool`,
  `not_isFilteringSubset_singleton_false_bool`,
  `Order.boolProdUpperSetWitness`, `Order.not_isFilteringSubset_boolProdUpperSetWitness`,
  `Order.exists_nontrivial_isUpperSet_nonempty_not_isFilteringSubset`,
  `isFilteringSubset_univ_int`, `not_isPrincipalFilteringSubset_univ_int`,
  `exists_nontrivial_isFilteringSubset_nonempty_not_principal_int`,
  `isFilteringSubset_nat_iff`, `isPrincipalFilteringSubset_Ici_one_nat`,
  `not_isFilteringSubset_singleton_zero_nat`
-/

@[expose] public section

section FilteringLE
variable {α β : Type*} [LE α] [LE β]

/-- A subset `F : Set α` of a type equipped with `≤` is *filtering* if it is upward closed
(`IsUpperSet F`) and downward directed (`DirectedOn (· ≥ ·) F`):
`(FS1)` `a ≤ b → a ∈ F → b ∈ F`, and
`(FS2)` `∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, z ≤ x ∧ z ≤ y`. -/
def IsFilteringSubset (F : Set α) : Prop :=
  IsUpperSet F ∧ DirectedOn (· ≥ ·) F

/-- Definitional unfolding of `IsFilteringSubset`. -/
theorem isFilteringSubset_def (F : Set α) :
    IsFilteringSubset F = (IsUpperSet F ∧ DirectedOn (· ≥ ·) F) := rfl

/-- Characterization of `IsFilteringSubset` as upward closure and downward directedness. -/
@[simp, grind =] theorem isFilteringSubset_iff {F : Set α} :
    IsFilteringSubset F ↔ IsUpperSet F ∧ DirectedOn (· ≥ ·) F := Iff.rfl

/-- Explicit quantifier characterization of `IsFilteringSubset`: upward closure `(FS1)` and
downward directedness `(FS2)`. -/
theorem isFilteringSubset_iff_forall {F : Set α} :
    IsFilteringSubset F ↔
      (∀ ⦃a b : α⦄, a ≤ b → a ∈ F → b ∈ F) ∧
        (∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, z ≤ x ∧ z ≤ y) := Iff.rfl

/-- A filtering subset is an upper set. -/
theorem IsFilteringSubset.isUpperSet {F : Set α} (hF : IsFilteringSubset F) : IsUpperSet F := hF.1

/-- Upward closure `(FS1)` of a filtering subset. -/
theorem IsFilteringSubset.mem_of_le {F : Set α} (hF : IsFilteringSubset F) {a b : α}
    (hab : a ≤ b) (ha : a ∈ F) : b ∈ F := hF.1 hab ha

/-- A filtering subset is downward directed. -/
theorem IsFilteringSubset.directedOn {F : Set α} (hF : IsFilteringSubset F) :
    DirectedOn (· ≥ ·) F := hF.2

/-- Downward directedness `(FS2)` of a filtering subset. -/
theorem IsFilteringSubset.exists_le {F : Set α} (hF : IsFilteringSubset F) {x y : α}
    (hx : x ∈ F) (hy : y ∈ F) : ∃ z ∈ F, z ≤ x ∧ z ≤ y := hF.2 x hx y hy

/-- View a filtering subset `F : Set α` as a bundled `UpperSet α`. -/
def IsFilteringSubset.toUpperSet {F : Set α} (hF : IsFilteringSubset F) : UpperSet α :=
  ⟨F, hF.isUpperSet⟩

/-- Definitional unfolding of `IsFilteringSubset.toUpperSet`. -/
theorem IsFilteringSubset.toUpperSet_def {F : Set α} (hF : IsFilteringSubset F) :
    hF.toUpperSet = ⟨F, hF.isUpperSet⟩ := rfl

/-- Underlying carrier set of `IsFilteringSubset.toUpperSet`. -/
@[simp, norm_cast, grind =] theorem IsFilteringSubset.coe_toUpperSet {F : Set α}
    (hF : IsFilteringSubset F) : (hF.toUpperSet : Set α) = F := rfl

/-- Membership criterion for `IsFilteringSubset.toUpperSet`. -/
@[simp, grind =] theorem IsFilteringSubset.mem_toUpperSet {F : Set α}
    (hF : IsFilteringSubset F) {a : α} : a ∈ hF.toUpperSet ↔ a ∈ F := Iff.rfl

/-- The empty subset `∅` is filtering in any type equipped with `≤`. -/
theorem isFilteringSubset_empty : IsFilteringSubset (∅ : Set α) :=
  ⟨isUpperSet_empty, DirectedOn.empty⟩

/-- The whole type `Set.univ` is filtering if and only if it is downward directed. -/
theorem isFilteringSubset_univ_iff :
    IsFilteringSubset (Set.univ : Set α) ↔ DirectedOn (· ≥ ·) (Set.univ : Set α) :=
  ⟨fun h ↦ h.directedOn, fun h ↦ ⟨isUpperSet_univ, h⟩⟩

/-- The whole type `Set.univ` is filtering if and only if `α` is codirected
(`IsCodirectedOrder α`). -/
theorem isFilteringSubset_univ_iff_isCodirectedOrder :
    IsFilteringSubset (Set.univ : Set α) ↔ IsCodirectedOrder α :=
  (isFilteringSubset_univ_iff (α := α)).trans directedOn_univ_iff

/-- In a codirected type (`IsCodirectedOrder α`), `Set.univ` is a filtering subset. -/
theorem isFilteringSubset_univ [IsCodirectedOrder α] : IsFilteringSubset (Set.univ : Set α) :=
  (isFilteringSubset_univ_iff_isCodirectedOrder (α := α)).mpr inferInstance

/-- Preimage of a filtering subset under an order isomorphism `e : α ≃o β` is filtering. -/
theorem IsFilteringSubset.preimage_orderIso (e : α ≃o β) {F : Set β}
    (hF : IsFilteringSubset F) : IsFilteringSubset (e ⁻¹' F) := by
  refine ⟨fun _ _ hab ha ↦ hF.mem_of_le (e.map_rel_iff.mpr hab) ha, fun x hx y hy ↦ ?_⟩
  obtain ⟨z, hz, hzx, hzy⟩ := hF.exists_le hx hy
  refine ⟨e.symm z, ?_, ?_, ?_⟩
  · simpa only [Set.mem_preimage, e.apply_symm_apply] using hz
  · exact e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using hzx)
  · exact e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using hzy)

/-- Direct image of a filtering subset under an order isomorphism `e : α ≃o β` is filtering. -/
theorem IsFilteringSubset.image_orderIso (e : α ≃o β) {F : Set α}
    (hF : IsFilteringSubset F) : IsFilteringSubset (e '' F) := by
  have himg : e '' F = e.symm ⁻¹' F := by
    change (e : α ≃ β) '' F = _
    exact Equiv.image_eq_preimage_symm (e : α ≃ β) F
  rw [himg]
  exact hF.preimage_orderIso e.symm

/-- An order isomorphism `e : α ≃o β` reflects and preserves `IsFilteringSubset` via
preimage. -/
theorem isFilteringSubset_preimage_orderIso_iff (e : α ≃o β) (F : Set β) :
    IsFilteringSubset (e ⁻¹' F) ↔ IsFilteringSubset F :=
  ⟨fun h ↦ by simpa only [e.image_preimage] using h.image_orderIso e,
    fun h ↦ h.preimage_orderIso e⟩

/-- An order isomorphism `e : α ≃o β` preserves and reflects `IsFilteringSubset` via image. -/
theorem isFilteringSubset_image_orderIso_iff (e : α ≃o β) (F : Set α) :
    IsFilteringSubset (e '' F) ↔ IsFilteringSubset F :=
  ⟨fun h ↦ by simpa only [e.preimage_image] using h.preimage_orderIso e,
    fun h ↦ h.image_orderIso e⟩

/-- A directed union (under `⊆`) of filtering subsets is filtering. -/
theorem IsFilteringSubset.sUnion {S : Set (Set α)} (hS : ∀ F ∈ S, IsFilteringSubset F)
    (hdir : DirectedOn (· ⊆ ·) S) : IsFilteringSubset (⋃₀ S) :=
  ⟨isUpperSet_sUnion fun F hF ↦ (hS F hF).isUpperSet,
    Set.directedOn_sUnion hdir fun F hF ↦ (hS F hF).directedOn⟩

/-- A union of a chain (under `⊆`) of filtering subsets is filtering. -/
theorem IsFilteringSubset.sUnion_of_isChain {S : Set (Set α)}
    (hS : ∀ F ∈ S, IsFilteringSubset F) (hC : IsChain (· ⊆ ·) S) :
    IsFilteringSubset (⋃₀ S) :=
  IsFilteringSubset.sUnion hS hC.directedOn

/-- A directed indexed union (under `⊆`) of filtering subsets is filtering. -/
theorem IsFilteringSubset.iUnion {ι : Sort*} {f : ι → Set α}
    (hf : ∀ i, IsFilteringSubset (f i)) (hdir : Directed (· ⊆ ·) f) :
    IsFilteringSubset (⋃ i, f i) :=
  ⟨isUpperSet_iUnion fun i ↦ (hf i).isUpperSet,
    Set.directedOn_iUnion hdir fun i ↦ (hf i).directedOn⟩

/-- A filtering subset containing a bottom element `IsBot a` equals `Set.univ`. -/
theorem IsFilteringSubset.eq_univ_of_isBot_mem {F : Set α} (hF : IsFilteringSubset F) {a : α}
    (ha : a ∈ F) (hbot : IsBot a) : F = Set.univ :=
  Set.eq_univ_of_forall fun b ↦ hF.mem_of_le (hbot b) ha

/-- A filtering subset containing `⊥` equals `Set.univ`. -/
theorem IsFilteringSubset.eq_univ_of_bot_mem [OrderBot α] {F : Set α}
    (hF : IsFilteringSubset F) (hbot : (⊥ : α) ∈ F) : F = Set.univ :=
  hF.eq_univ_of_isBot_mem hbot isBot_bot

end FilteringLE

section OrderDualBridge
variable {α : Type*} [LE α]

/-- Pulling back along `OrderDual.ofDual` identifies filtering subsets of `αᵒᵈ` with downward
closed, upward directed subsets of `α`. -/
theorem isFilteringSubset_preimage_ofDual_iff {I : Set α} :
    IsFilteringSubset (OrderDual.ofDual ⁻¹' I) ↔ IsLowerSet I ∧ DirectedOn (· ≤ ·) I :=
  Iff.rfl

/-- Pulling back along `OrderDual.toDual` identifies filtering subsets of `α` with downward
closed, upward directed subsets of `αᵒᵈ`. -/
theorem isFilteringSubset_preimage_toDual_iff {I : Set αᵒᵈ} :
    IsFilteringSubset (OrderDual.toDual ⁻¹' I) ↔ IsLowerSet I ∧ DirectedOn (· ≤ ·) I :=
  Iff.rfl

/-- Direct image under `OrderDual.toDual` identifies filtering subsets of `αᵒᵈ` with downward
closed, upward directed subsets of `α`. -/
theorem isFilteringSubset_toDual_iff {I : Set α} :
    IsFilteringSubset (OrderDual.toDual '' I) ↔ IsLowerSet I ∧ DirectedOn (· ≤ ·) I := by
  have himg : OrderDual.toDual '' I = OrderDual.ofDual ⁻¹' I :=
    Equiv.image_eq_preimage_symm OrderDual.toDual I
  rw [himg]
  exact isFilteringSubset_preimage_ofDual_iff

/-- A subset `I : Set α` is an `Order.IsIdeal` if and only if it is nonempty and
`OrderDual.ofDual ⁻¹' I` is filtering in `αᵒᵈ`. -/
theorem Order.isIdeal_iff_isFilteringSubset_preimage_ofDual {I : Set α} :
    Order.IsIdeal I ↔ IsFilteringSubset (OrderDual.ofDual ⁻¹' I) ∧ I.Nonempty :=
  ⟨fun h ↦ ⟨⟨h.IsLowerSet, h.Directed⟩, h.Nonempty⟩,
    fun ⟨hF, hne⟩ ↦ ⟨hF.isUpperSet, hne, hF.directedOn⟩⟩

/-- For a subset `F : Set α`, `OrderDual.ofDual ⁻¹' F` is an `Order.IsIdeal` in `αᵒᵈ` iff `F`
is filtering and nonempty. -/
theorem Order.isIdeal_preimage_ofDual_iff_isFilteringSubset {F : Set α} :
    Order.IsIdeal (OrderDual.ofDual ⁻¹' F) ↔ IsFilteringSubset F ∧ F.Nonempty :=
  ⟨fun h ↦ ⟨⟨h.IsLowerSet, h.Directed⟩, h.Nonempty⟩,
    fun ⟨hF, hne⟩ ↦ ⟨hF.isUpperSet, hne, hF.directedOn⟩⟩

/-- A subset `I : Set αᵒᵈ` is an `Order.IsIdeal` if and only if it is nonempty and
`OrderDual.toDual ⁻¹' I` is filtering in `α`. -/
theorem Order.isIdeal_iff_isFilteringSubset_preimage_toDual {I : Set αᵒᵈ} :
    Order.IsIdeal I ↔ IsFilteringSubset (OrderDual.toDual ⁻¹' I) ∧ I.Nonempty :=
  ⟨fun h ↦ ⟨⟨h.IsLowerSet, h.Directed⟩, h.Nonempty⟩,
    fun ⟨hF, hne⟩ ↦ ⟨hF.isUpperSet, hne, hF.directedOn⟩⟩

/-- For a subset `F : Set αᵒᵈ`, `OrderDual.toDual ⁻¹' F` is an `Order.IsIdeal` in `α` iff `F`
is filtering and nonempty. -/
theorem Order.isIdeal_preimage_toDual_iff_isFilteringSubset {F : Set αᵒᵈ} :
    Order.IsIdeal (OrderDual.toDual ⁻¹' F) ↔ IsFilteringSubset F ∧ F.Nonempty :=
  ⟨fun h ↦ ⟨⟨h.IsLowerSet, h.Directed⟩, h.Nonempty⟩,
    fun ⟨hF, hne⟩ ↦ ⟨hF.isUpperSet, hne, hF.directedOn⟩⟩

/-- `F : Set α` is filtering iff `F = ∅` or `OrderDual.ofDual ⁻¹' F` is an `Order.IsIdeal` in
`αᵒᵈ`. -/
theorem isFilteringSubset_iff_empty_or_isIdeal_preimage_ofDual {F : Set α} :
    IsFilteringSubset F ↔ F = ∅ ∨ Order.IsIdeal (OrderDual.ofDual ⁻¹' F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact iff_of_true isFilteringSubset_empty (Or.inl rfl)
  · rw [Order.isIdeal_preimage_ofDual_iff_isFilteringSubset]
    simp [hne, hne.ne_empty]

/-- A subset `F : Set αᵒᵈ` is filtering iff `F = ∅` or `OrderDual.toDual ⁻¹' F` is an
`Order.IsIdeal` in `α`. -/
theorem isFilteringSubset_iff_empty_or_isIdeal_preimage_toDual {F : Set αᵒᵈ} :
    IsFilteringSubset F ↔ F = ∅ ∨ Order.IsIdeal (OrderDual.toDual ⁻¹' F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact iff_of_true isFilteringSubset_empty (Or.inl rfl)
  · rw [Order.isIdeal_preimage_toDual_iff_isFilteringSubset]
    simp [hne, hne.ne_empty]

/-- Every bundled `Order.Ideal α` pulls back along `OrderDual.ofDual` to a filtering subset of
`αᵒᵈ`. -/
theorem Order.Ideal.isFilteringSubset_preimage_ofDual (I : Order.Ideal α) :
    IsFilteringSubset (OrderDual.ofDual ⁻¹' (I : Set α)) :=
  (Order.isIdeal_iff_isFilteringSubset_preimage_ofDual.mp I.isIdeal).1

/-- Every bundled `Order.Ideal αᵒᵈ` pulls back along `OrderDual.toDual` to a filtering subset
of `α`. -/
theorem Order.Ideal.isFilteringSubset_preimage_toDual (I : Order.Ideal αᵒᵈ) :
    IsFilteringSubset (OrderDual.toDual ⁻¹' (I : Set αᵒᵈ)) :=
  (Order.isIdeal_iff_isFilteringSubset_preimage_toDual.mp I.isIdeal).1

end OrderDualBridge

section FilteringPreorder
variable {α : Type*} [Preorder α]

/-- Every principal upper ray `Set.Ici a` is a filtering subset in a preorder. -/
theorem isFilteringSubset_Ici (a : α) : IsFilteringSubset (Set.Ici a) :=
  ⟨IsUpperSet.Ici a, fun _ hx _ hy ↦ ⟨a, le_rfl, hx, hy⟩⟩

/-- In a preorder, the upper closure `upperClosure s` is filtering if and only if `s` is downward
directed. -/
theorem isFilteringSubset_upperClosure_iff {s : Set α} :
    IsFilteringSubset (upperClosure s : Set α) ↔ DirectedOn (· ≥ ·) s := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h ↦ ⟨(upperClosure s).upper, fun x hx y hy ↦ ?_⟩⟩
  · obtain ⟨z, hz, hza, hzb⟩ := h.exists_le (subset_upperClosure ha) (subset_upperClosure hb)
    obtain ⟨c, hcs, hcz⟩ := mem_upperClosure.mp hz
    exact ⟨c, hcs, hcz.trans hza, hcz.trans hzb⟩
  · obtain ⟨a, has, hax⟩ := mem_upperClosure.mp hx
    obtain ⟨b, hbs, hay⟩ := mem_upperClosure.mp hy
    obtain ⟨c, hcs, hca, hcb⟩ := h a has b hbs
    exact ⟨c, subset_upperClosure hcs, hca.trans hax, hcb.trans hay⟩

/-- Pushing a filtering subset forward along a monotone map `f : α →o β` and taking upper
closure yields a filtering subset of `β`. -/
theorem IsFilteringSubset.upperClosure_image_orderHom {β : Type*} [Preorder β] {F : Set α}
    (hF : IsFilteringSubset F) (f : α →o β) :
    IsFilteringSubset (upperClosure (f '' F) : Set β) :=
  isFilteringSubset_upperClosure_iff.mpr <| hF.directedOn.mono_comp fun _ _ h ↦ f.monotone h

/-- A subset of a preorder is an `Order.IsPFilter` if and only if it is a nonempty filtering
subset. -/
theorem isFilteringSubset_and_nonempty_iff_isPFilter {F : Set α} :
    IsFilteringSubset F ∧ F.Nonempty ↔ Order.IsPFilter F :=
  Order.isIdeal_preimage_ofDual_iff_isFilteringSubset.symm

/-- A subset of a preorder is filtering if and only if it is empty or an `Order.IsPFilter`. -/
theorem isFilteringSubset_iff_empty_or_isPFilter {F : Set α} :
    IsFilteringSubset F ↔ F = ∅ ∨ Order.IsPFilter F :=
  isFilteringSubset_iff_empty_or_isIdeal_preimage_ofDual

/-- Every `Order.IsPFilter` is a filtering subset. -/
theorem Order.IsPFilter.isFilteringSubset {F : Set α} (hF : Order.IsPFilter F) :
    IsFilteringSubset F :=
  (isFilteringSubset_and_nonempty_iff_isPFilter.mpr hF).1

/-- Every bundled `Order.PFilter α` has a filtering underlying subset. -/
theorem Order.PFilter.isFilteringSubset (F : Order.PFilter α) : IsFilteringSubset (F : Set α) :=
  F.isPFilter.isFilteringSubset

/-- Promote a nonempty filtering subset to an `Order.PFilter α`. -/
def IsFilteringSubset.toPFilter {F : Set α} (hF : IsFilteringSubset F) (hne : F.Nonempty) :
    Order.PFilter α :=
  (isFilteringSubset_and_nonempty_iff_isPFilter.mp ⟨hF, hne⟩).toPFilter

/-- Definitional unfolding of `IsFilteringSubset.toPFilter`. -/
theorem IsFilteringSubset.toPFilter_def {F : Set α} (hF : IsFilteringSubset F)
    (hne : F.Nonempty) :
    hF.toPFilter hne =
      (isFilteringSubset_and_nonempty_iff_isPFilter.mp ⟨hF, hne⟩).toPFilter := rfl

/-- Underlying carrier set of `IsFilteringSubset.toPFilter`. -/
@[simp, norm_cast, grind =] theorem IsFilteringSubset.coe_toPFilter {F : Set α}
    (hF : IsFilteringSubset F) (hne : F.Nonempty) : (hF.toPFilter hne : Set α) = F := rfl

/-- Membership criterion for `IsFilteringSubset.toPFilter`. -/
@[simp, grind =] theorem IsFilteringSubset.mem_toPFilter {F : Set α} (hF : IsFilteringSubset F)
    (hne : F.Nonempty) {a : α} : a ∈ hF.toPFilter hne ↔ a ∈ F := Iff.rfl

end FilteringPreorder

section FilteringSpecialOrders

/-- In a partial order `α`, a singleton `{a}` is filtering if and only if `a` is maximal. -/
theorem isFilteringSubset_singleton_iff {α : Type*} [PartialOrder α] {a : α} :
    IsFilteringSubset ({a} : Set α) ↔ IsMax a := by
  refine ⟨fun h b hab ↦ ?_, fun h ↦ ⟨fun x y hxy hx ↦ ?_, directedOn_singleton a⟩⟩
  · have hb : b ∈ ({a} : Set α) := h.mem_of_le hab rfl
    exact (Set.mem_singleton_iff.mp hb).le
  · rw [Set.mem_singleton_iff] at hx ⊢
    exact h.eq_of_ge (hx ▸ hxy)

/-- In a nontrivial partial order with bottom `⊥`, `{⊥}` is never a filtering subset. -/
theorem not_isFilteringSubset_singleton_bot {α : Type*} [PartialOrder α] [OrderBot α]
    [Nontrivial α] : ¬ IsFilteringSubset ({(⊥ : α)} : Set α) := by
  rw [isFilteringSubset_singleton_iff]
  obtain ⟨a, ha⟩ := exists_ne (⊥ : α)
  exact fun hmax ↦ ha (le_antisymm (hmax bot_le) bot_le)

/-- In a meet-semilattice `α`, `F : Set α` is filtering if and only if it is an upper set closed
under binary meets `⊓`. -/
theorem isFilteringSubset_iff_isUpperSet_and_inf_mem {α : Type*} [SemilatticeInf α]
    {F : Set α} :
    IsFilteringSubset F ↔ IsUpperSet F ∧ ∀ ⦃x y : α⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F := by
  refine ⟨fun h ↦ ⟨h.isUpperSet, fun x y hx hy ↦ ?_⟩,
    fun ⟨hU, hinf⟩ ↦ ⟨hU, directedOn_of_inf_mem hinf⟩⟩
  obtain ⟨z, hz, hzx, hzy⟩ := h.exists_le hx hy
  exact h.mem_of_le (le_inf hzx hzy) hz

/-- A filtering subset of a meet-semilattice is closed under binary meets `⊓`. -/
theorem IsFilteringSubset.inf_mem {α : Type*} [SemilatticeInf α] {F : Set α}
    (hF : IsFilteringSubset F) {x y : α} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  (isFilteringSubset_iff_isUpperSet_and_inf_mem.mp hF).2 hx hy

/-- In a meet-semilattice, the intersection of two filtering subsets is filtering. -/
theorem IsFilteringSubset.inter {α : Type*} [SemilatticeInf α] {F₁ F₂ : Set α}
    (h₁ : IsFilteringSubset F₁) (h₂ : IsFilteringSubset F₂) :
    IsFilteringSubset (F₁ ∩ F₂) :=
  isFilteringSubset_iff_isUpperSet_and_inf_mem.mpr
    ⟨h₁.isUpperSet.inter h₂.isUpperSet,
      fun _ _ hx hy ↦ ⟨h₁.inf_mem hx.1 hy.1, h₂.inf_mem hx.2 hy.2⟩⟩

section LinearOrder
variable {α : Type*} [LinearOrder α]

/-- In a linear order `α`, every subset is downward directed, so `IsFilteringSubset F` coincides
with `IsUpperSet F`. -/
theorem isFilteringSubset_iff_isUpperSet {F : Set α} : IsFilteringSubset F ↔ IsUpperSet F :=
  ⟨fun h ↦ h.isUpperSet, fun h ↦ ⟨h, Std.Total.directedOn F⟩⟩

/-- In a linear order, the union of two filtering subsets is filtering. -/
theorem IsFilteringSubset.union {F₁ F₂ : Set α} (h₁ : IsFilteringSubset F₁)
    (h₂ : IsFilteringSubset F₂) : IsFilteringSubset (F₁ ∪ F₂) :=
  isFilteringSubset_iff_isUpperSet.mpr (h₁.isUpperSet.union h₂.isUpperSet)

/-- In a linear order, an arbitrary intersection of filtering subsets is filtering. -/
theorem IsFilteringSubset.sInter {S : Set (Set α)} (hS : ∀ F ∈ S, IsFilteringSubset F) :
    IsFilteringSubset (⋂₀ S) :=
  isFilteringSubset_iff_isUpperSet.mpr (isUpperSet_sInter fun F hF ↦ (hS F hF).isUpperSet)

/-- In a linear order `α`, filtering subsets ordered by inclusion `⊆` are order-isomorphic to
`(UpperSet α)ᵒᵈ`. -/
def IsFilteringSubset.orderIsoUpperSetDual :
    {F : Set α // IsFilteringSubset F} ≃o (UpperSet α)ᵒᵈ where
  toFun F := OrderDual.toDual F.property.toUpperSet
  invFun U := ⟨((OrderDual.ofDual U : UpperSet α) : Set α),
    isFilteringSubset_iff_isUpperSet.mpr (OrderDual.ofDual U).upper⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := OrderDual.ofDual_inj.mp (UpperSet.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `IsFilteringSubset.orderIsoUpperSetDual`. -/
theorem IsFilteringSubset.orderIsoUpperSetDual_def (F : {F : Set α // IsFilteringSubset F}) :
    IsFilteringSubset.orderIsoUpperSetDual F = OrderDual.toDual F.property.toUpperSet := rfl

/-- Underlying set of `OrderDual.ofDual (IsFilteringSubset.orderIsoUpperSetDual F)`. -/
@[simp, grind =] theorem IsFilteringSubset.coe_ofDual_orderIsoUpperSetDual_apply
    (F : {F : Set α // IsFilteringSubset F}) :
    ((OrderDual.ofDual (IsFilteringSubset.orderIsoUpperSetDual F) : UpperSet α) : Set α) =
      (F : Set α) := rfl

/-- Underlying set of `IsFilteringSubset.orderIsoUpperSetDual.symm U`. -/
@[simp, grind =] theorem IsFilteringSubset.coe_orderIsoUpperSetDual_symm_apply
    (U : (UpperSet α)ᵒᵈ) :
    ((IsFilteringSubset.orderIsoUpperSetDual.symm U : {F : Set α // IsFilteringSubset F}) :
      Set α) = ((OrderDual.ofDual U : UpperSet α) : Set α) := rfl

end LinearOrder
end FilteringSpecialOrders

section PrincipalFilteringPreorder
variable {α : Type*} [Preorder α]

/-- A subset `F : Set α` of a preorder is a *principal filtering subset* if it equals the
principal upper ray `Set.Ici a` for some `a : α`. -/
def IsPrincipalFilteringSubset (F : Set α) : Prop :=
  ∃ a : α, F = Set.Ici a

/-- Definitional unfolding of `IsPrincipalFilteringSubset`. -/
theorem isPrincipalFilteringSubset_def (F : Set α) :
    IsPrincipalFilteringSubset F = ∃ a : α, F = Set.Ici a := rfl

/-- Characterization of `IsPrincipalFilteringSubset` by existence of a generating element. -/
@[simp, grind =] theorem isPrincipalFilteringSubset_iff {F : Set α} :
    IsPrincipalFilteringSubset F ↔ ∃ a : α, F = Set.Ici a := Iff.rfl

/-- Every principal upper ray `Set.Ici a` is a principal filtering subset. -/
theorem isPrincipalFilteringSubset_Ici (a : α) : IsPrincipalFilteringSubset (Set.Ici a) :=
  ⟨a, rfl⟩

/-- `Set.univ` is principal filtering if and only if `α` has a bottom-like element `IsBot a`. -/
theorem isPrincipalFilteringSubset_univ_iff :
    IsPrincipalFilteringSubset (Set.univ : Set α) ↔ ∃ a : α, IsBot a := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun b ↦ ?_⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (Set.eq_univ_of_forall fun b ↦ ?_).symm⟩⟩
  · have hb : b ∈ Set.Ici a := by rw [← ha]; trivial
    exact hb
  · exact ha b

/-- In a preorder with `OrderBot α`, `Set.univ` is a principal filtering subset generated
by `⊥`. -/
theorem isPrincipalFilteringSubset_univ [OrderBot α] :
    IsPrincipalFilteringSubset (Set.univ : Set α) :=
  ⟨⊥, (Set.eq_univ_of_forall fun _ ↦ bot_le).symm⟩

section OrderIso
variable {β : Type*} [Preorder β]

/-- Preimage of a principal filtering subset under an order isomorphism `e : α ≃o β` is
principal filtering. -/
theorem IsPrincipalFilteringSubset.preimage_orderIso (e : α ≃o β) {F : Set β}
    (hF : IsPrincipalFilteringSubset F) : IsPrincipalFilteringSubset (e ⁻¹' F) := by
  rcases hF with ⟨b, rfl⟩
  refine ⟨e.symm b, Set.ext fun a ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici]
  exact ⟨fun h ↦ e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using h),
    fun h ↦ by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr h⟩

/-- Direct image of a principal filtering subset under an order isomorphism `e : α ≃o β` is
principal filtering. -/
theorem IsPrincipalFilteringSubset.image_orderIso (e : α ≃o β) {F : Set α}
    (hF : IsPrincipalFilteringSubset F) : IsPrincipalFilteringSubset (e '' F) := by
  have himg : e '' F = e.symm ⁻¹' F := by
    change (e : α ≃ β) '' F = _
    exact Equiv.image_eq_preimage_symm (e : α ≃ β) F
  rw [himg]
  exact hF.preimage_orderIso e.symm

/-- An order isomorphism `e : α ≃o β` reflects and preserves `IsPrincipalFilteringSubset` via
preimage. -/
theorem isPrincipalFilteringSubset_preimage_orderIso_iff (e : α ≃o β) (F : Set β) :
    IsPrincipalFilteringSubset (e ⁻¹' F) ↔ IsPrincipalFilteringSubset F :=
  ⟨fun h ↦ by simpa only [e.image_preimage] using h.image_orderIso e,
    fun h ↦ h.preimage_orderIso e⟩

/-- An order isomorphism `e : α ≃o β` preserves and reflects `IsPrincipalFilteringSubset` via
image. -/
theorem isPrincipalFilteringSubset_image_orderIso_iff (e : α ≃o β) (F : Set α) :
    IsPrincipalFilteringSubset (e '' F) ↔ IsPrincipalFilteringSubset F :=
  ⟨fun h ↦ by simpa only [e.preimage_image] using h.preimage_orderIso e,
    fun h ↦ h.image_orderIso e⟩

end OrderIso

/-- Every principal filtering subset of a preorder is nonempty. -/
theorem IsPrincipalFilteringSubset.nonempty {F : Set α}
    (hF : IsPrincipalFilteringSubset F) : F.Nonempty := by
  rcases hF with ⟨a, rfl⟩
  exact ⟨a, le_rfl⟩

/-- Every principal filtering subset of a preorder is filtering. -/
theorem IsPrincipalFilteringSubset.isFilteringSubset {F : Set α}
    (hF : IsPrincipalFilteringSubset F) : IsFilteringSubset F := by
  rcases hF with ⟨a, rfl⟩
  exact isFilteringSubset_Ici a

/-- Every principal filtering subset of a preorder is an `Order.IsPFilter`. -/
theorem IsPrincipalFilteringSubset.isPFilter {F : Set α}
    (hF : IsPrincipalFilteringSubset F) : Order.IsPFilter F :=
  isFilteringSubset_and_nonempty_iff_isPFilter.mp ⟨hF.isFilteringSubset, hF.nonempty⟩

/-- The empty subset `∅` is never a principal filtering subset of a preorder. -/
theorem not_isPrincipalFilteringSubset_empty : ¬ IsPrincipalFilteringSubset (∅ : Set α) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- A subset of a preorder is principal filtering if and only if it is an upper set admitting a
least element. -/
theorem isPrincipalFilteringSubset_iff_isUpperSet_and_exists_isLeast {F : Set α} :
    IsPrincipalFilteringSubset F ↔ IsUpperSet F ∧ ∃ a : α, IsLeast F a := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨hU, a, ha⟩ ↦ ⟨a, Set.ext fun x ↦ ?_⟩⟩
  · subst ha
    exact ⟨IsUpperSet.Ici a, a, le_rfl, fun _ h ↦ h⟩
  · exact ⟨fun hx ↦ ha.2 hx, fun hax ↦ hU hax ha.1⟩

/-- A filtering subset of a preorder is principal filtering if and only if it admits a least
element. -/
theorem IsFilteringSubset.isPrincipalFilteringSubset_iff_exists_isLeast {F : Set α}
    (hF : IsFilteringSubset F) : IsPrincipalFilteringSubset F ↔ ∃ a : α, IsLeast F a := by
  rw [isPrincipalFilteringSubset_iff_isUpperSet_and_exists_isLeast]
  exact and_iff_right hF.isUpperSet

/-- A subset of a preorder is principal filtering if and only if it is filtering and admits a
least element. -/
theorem isPrincipalFilteringSubset_iff_isFilteringSubset_and_exists_isLeast {F : Set α} :
    IsPrincipalFilteringSubset F ↔ IsFilteringSubset F ∧ ∃ a : α, IsLeast F a :=
  ⟨fun h ↦
      ⟨h.isFilteringSubset,
        h.isFilteringSubset.isPrincipalFilteringSubset_iff_exists_isLeast.mp h⟩,
    fun ⟨hF, hleast⟩ ↦ hF.isPrincipalFilteringSubset_iff_exists_isLeast.mpr hleast⟩

/-- The underlying set of a bundled `Order.PFilter α` is principal filtering if and only if the
filter is `Order.PFilter.principal a` for some `a : α`. -/
theorem Order.PFilter.isPrincipalFilteringSubset_iff (F : Order.PFilter α) :
    IsPrincipalFilteringSubset (F : Set α) ↔ ∃ a : α, F = Order.PFilter.principal a :=
  exists_congr fun a ↦
    ⟨fun h ↦ SetLike.coe_injective
       (h.trans (Set.ext fun _ ↦ (Order.PFilter.mem_principal (y := a)).symm)),
     fun h ↦ h ▸ Set.ext fun _ ↦ Order.PFilter.mem_principal⟩

/-- Every nonempty finite subset `s` of a filtering subset `F` in a preorder has a common lower
bound `z ∈ F`. -/
theorem IsFilteringSubset.exists_le_finset {F : Set α} (hF : IsFilteringSubset F)
    {s : Finset α} (hs : s.Nonempty) (hsF : (s : Set α) ⊆ F) :
    ∃ z ∈ F, ∀ x ∈ s, z ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    have haF : a ∈ F := hsF (Finset.mem_insert_self a s)
    by_cases hsn : s.Nonempty
    · obtain ⟨w, hwF, hw⟩ := ih hsn fun x hx ↦ hsF (Finset.mem_insert_of_mem hx)
      obtain ⟨z, hzF, hza, hzw⟩ := hF.exists_le haF hwF
      refine ⟨z, hzF, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hza
      · exact hzw.trans (hw x hxs)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsn]
      exact ⟨a, haF, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ le_rfl⟩

/-- Every finite nonempty filtering subset of a preorder is principal filtering. -/
theorem IsFilteringSubset.isPrincipalFilteringSubset_of_finite {F : Set α}
    (hF : IsFilteringSubset F) (hfin : F.Finite) (hne : F.Nonempty) :
    IsPrincipalFilteringSubset F := by
  have hsne : hfin.toFinset.Nonempty := Finset.coe_nonempty.mp (by rwa [hfin.coe_toFinset])
  have hsF : (hfin.toFinset : Set α) ⊆ F := hfin.coe_toFinset.subset
  obtain ⟨z, hzF, hz⟩ := hF.exists_le_finset hsne hsF
  refine ⟨z, Set.ext fun x ↦ ⟨fun hx ↦ hz x (hfin.mem_toFinset.mpr hx), fun hzx ↦ ?_⟩⟩
  exact hF.mem_of_le hzx hzF

/-- A finite subset of a preorder is filtering if and only if it is empty or principal
filtering. -/
theorem isFilteringSubset_iff_empty_or_principal_of_finite {F : Set α} (hfin : F.Finite) :
    IsFilteringSubset F ↔ F = ∅ ∨ IsPrincipalFilteringSubset F := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (hF.isPrincipalFilteringSubset_of_finite hfin hne)
  · rintro (rfl | hP)
    · exact isFilteringSubset_empty
    · exact hP.isFilteringSubset

/-- Every nonempty filtering subset of a finite preorder is principal filtering. -/
theorem IsFilteringSubset.isPrincipalFilteringSubset_of_nonempty [Finite α] {F : Set α}
    (hF : IsFilteringSubset F) (hne : F.Nonempty) : IsPrincipalFilteringSubset F :=
  hF.isPrincipalFilteringSubset_of_finite (Set.toFinite F) hne

/-- In a finite preorder, `F` is filtering if and only if `F = ∅` or `F` is principal
filtering. -/
theorem isFilteringSubset_iff_empty_or_principal [Finite α] {F : Set α} :
    IsFilteringSubset F ↔ F = ∅ ∨ IsPrincipalFilteringSubset F :=
  isFilteringSubset_iff_empty_or_principal_of_finite (Set.toFinite F)

/-- Every nonempty filtering subset of a well-founded preorder (`WellFoundedLT α`) is principal
filtering. -/
theorem IsFilteringSubset.isPrincipalFilteringSubset_of_wellFoundedLT [WellFoundedLT α]
    {F : Set α} (hF : IsFilteringSubset F) (hne : F.Nonempty) : IsPrincipalFilteringSubset F := by
  obtain ⟨z, hzmin⟩ := exists_minimal_of_wellFoundedLT (· ∈ F) hne
  exact hF.isPrincipalFilteringSubset_iff_exists_isLeast.mpr
    ⟨z, hzmin.1, fun _ hx ↦ hF.directedOn.le_of_minimal hzmin hx⟩

/-- In a well-founded preorder (`WellFoundedLT α`), `F` is filtering if and only if `F = ∅` or
`F` is principal filtering. -/
theorem isFilteringSubset_iff_empty_or_principal_of_wellFoundedLT [WellFoundedLT α] {F : Set α} :
    IsFilteringSubset F ↔ F = ∅ ∨ IsPrincipalFilteringSubset F := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (hF.isPrincipalFilteringSubset_of_wellFoundedLT hne)
  · rintro (rfl | hP)
    · exact isFilteringSubset_empty
    · exact hP.isFilteringSubset

/-- In a preorder without minimal elements (`NoMinOrder α`), `Set.univ` is never principal
filtering. -/
theorem not_isPrincipalFilteringSubset_univ_of_noMinOrder [NoMinOrder α] :
    ¬ IsPrincipalFilteringSubset (Set.univ : Set α) := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hba⟩ := exists_lt a
  have hb : b ∈ Set.Ici a := by rw [← ha]; trivial
  exact hba.not_ge hb

end PrincipalFilteringPreorder

section PrincipalFilteringPartialOrder
variable {α : Type*} [PartialOrder α]

/-- In a partial order, the generator of a principal filtering subset is unique. -/
theorem IsPrincipalFilteringSubset.existsUnique {F : Set α}
    (hF : IsPrincipalFilteringSubset F) : ∃! a : α, F = Set.Ici a := by
  rcases hF with ⟨a, rfl⟩
  exact ⟨a, rfl, fun b hb ↦ (Set.Ici_injective hb).symm⟩

/-- If `F = Set.Ici a` and `b` is a least element of `F` in a partial order, then `a = b`. -/
theorem IsPrincipalFilteringSubset.eq_of_isLeast {F : Set α} {a b : α}
    (ha : F = Set.Ici a) (hb : IsLeast F b) : a = b := by
  have haL : IsLeast F a := ha ▸ isLeast_Ici
  exact haL.unique hb

end PrincipalFilteringPartialOrder

section SeparationWitnesses

/-- `{true}` is a principal filtering subset of `Bool`. -/
theorem isPrincipalFilteringSubset_singleton_true_bool :
    IsPrincipalFilteringSubset ({true} : Set Bool) :=
  ⟨true, Set.ext fun b ↦ by cases b <;> decide⟩

/-- `{true}` is a filtering subset of `Bool`. -/
theorem isFilteringSubset_singleton_true_bool : IsFilteringSubset ({true} : Set Bool) :=
  isPrincipalFilteringSubset_singleton_true_bool.isFilteringSubset

/-- `Set.univ` is a principal filtering subset of `Bool` (generated by `false`). -/
theorem isPrincipalFilteringSubset_univ_bool :
    IsPrincipalFilteringSubset (Set.univ : Set Bool) :=
  isPrincipalFilteringSubset_univ

/-- `Set.univ` is a filtering subset of `Bool`. -/
theorem isFilteringSubset_univ_bool : IsFilteringSubset (Set.univ : Set Bool) :=
  isFilteringSubset_univ

/-- `{false}` is not a filtering subset of `Bool` because it fails upward closure `(FS1)`. -/
theorem not_isFilteringSubset_singleton_false_bool : ¬ IsFilteringSubset ({false} : Set Bool) :=
  not_isFilteringSubset_singleton_bot

/-- Nontrivial positive witness on `Bool`: there exists a principal filtering subset. -/
theorem exists_nontrivial_isPrincipalFilteringSubset_bool :
    Nontrivial Bool ∧ ∃ F : Set Bool, IsPrincipalFilteringSubset F :=
  ⟨inferInstance, {true}, isPrincipalFilteringSubset_singleton_true_bool⟩

/-- Nontrivial separation witness on `Bool`: `∅` is filtering yet not principal filtering. -/
theorem exists_nontrivial_isFilteringSubset_not_principal_bool :
    Nontrivial Bool ∧ ∃ F : Set Bool, IsFilteringSubset F ∧ ¬ IsPrincipalFilteringSubset F :=
  ⟨inferInstance, ∅, isFilteringSubset_empty, not_isPrincipalFilteringSubset_empty⟩

/-- Nontrivial negative witness on `Bool`: `{false}` is nonempty yet not filtering. -/
theorem exists_nontrivial_nonempty_not_isFilteringSubset_bool :
    Nontrivial Bool ∧ ∃ F : Set Bool, F.Nonempty ∧ ¬ IsFilteringSubset F :=
  ⟨inferInstance, {false}, Set.singleton_nonempty false,
    not_isFilteringSubset_singleton_false_bool⟩

namespace Order

/-- Subset `Set.Ici (true, false) ∪ Set.Ici (false, true) = {(true, false), (false, true),
(true, true)}` of `Bool × Bool` separating nonempty upper sets from filtering subsets. -/
def boolProdUpperSetWitness : Set (Bool × Bool) :=
  Set.Ici (true, false) ∪ Set.Ici (false, true)

/-- Definitional unfolding of `Order.boolProdUpperSetWitness`. -/
theorem boolProdUpperSetWitness_def :
    boolProdUpperSetWitness = Set.Ici (true, false) ∪ Set.Ici (false, true) := rfl

/-- Membership criterion for `Order.boolProdUpperSetWitness`. -/
@[simp, grind =] theorem mem_boolProdUpperSetWitness_iff {x : Bool × Bool} :
    x ∈ boolProdUpperSetWitness ↔ x ≠ (false, false) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [boolProdUpperSetWitness]

/-- `Order.boolProdUpperSetWitness` is an upper set in `Bool × Bool`. -/
theorem isUpperSet_boolProdUpperSetWitness : IsUpperSet boolProdUpperSetWitness :=
  (IsUpperSet.Ici (true, false)).union (IsUpperSet.Ici (false, true))

/-- `Order.boolProdUpperSetWitness` is nonempty. -/
theorem nonempty_boolProdUpperSetWitness : boolProdUpperSetWitness.Nonempty :=
  ⟨(true, false), mem_boolProdUpperSetWitness_iff.mpr (by decide)⟩

/-- `Order.boolProdUpperSetWitness` fails downward directedness `(FS2)`, hence is not a filtering
subset of `Bool × Bool`. -/
theorem not_isFilteringSubset_boolProdUpperSetWitness :
    ¬ IsFilteringSubset boolProdUpperSetWitness := fun hF ↦ by
  obtain ⟨⟨a, b⟩, hmem, hle₁, hle₂⟩ :=
    hF.exists_le (mem_boolProdUpperSetWitness_iff.mpr (by decide) :
      (true, false) ∈ boolProdUpperSetWitness)
      (mem_boolProdUpperSetWitness_iff.mpr (by decide) :
      (false, true) ∈ boolProdUpperSetWitness)
  exact mem_boolProdUpperSetWitness_iff.mp hmem
    (Prod.ext (le_bot_iff.mp hle₂.1) (le_bot_iff.mp hle₁.2))

/-- Sharpness witness on `Bool × Bool`: there exists a nonempty upper set that fails `(FS2)`. -/
theorem exists_nontrivial_isUpperSet_nonempty_not_isFilteringSubset :
    Nontrivial (Bool × Bool) ∧
      ∃ U : Set (Bool × Bool), IsUpperSet U ∧ U.Nonempty ∧ ¬ IsFilteringSubset U :=
  ⟨inferInstance, boolProdUpperSetWitness, isUpperSet_boolProdUpperSetWitness,
    nonempty_boolProdUpperSetWitness, not_isFilteringSubset_boolProdUpperSetWitness⟩

end Order

/-- `Set.univ : Set ℤ` is a filtering subset of `ℤ`. -/
theorem isFilteringSubset_univ_int : IsFilteringSubset (Set.univ : Set ℤ) :=
  isFilteringSubset_univ

/-- `Set.univ : Set ℤ` is not a principal filtering subset of `ℤ`. -/
theorem not_isPrincipalFilteringSubset_univ_int :
    ¬ IsPrincipalFilteringSubset (Set.univ : Set ℤ) := by
  rintro ⟨a, ha⟩
  have h : a - 1 ∈ Set.Ici a := by rw [← ha]; trivial
  have hle : a ≤ a - 1 := h
  omega

/-- Sharpness witness on `ℤ`: `Set.univ` is a nonempty filtering subset that is not principal. -/
theorem exists_nontrivial_isFilteringSubset_nonempty_not_principal_int :
    Nontrivial ℤ ∧
      ∃ F : Set ℤ, IsFilteringSubset F ∧ F.Nonempty ∧ ¬ IsPrincipalFilteringSubset F :=
  ⟨inferInstance, Set.univ, isFilteringSubset_univ_int, Set.univ_nonempty,
    not_isPrincipalFilteringSubset_univ_int⟩

/-- Classification of filtering subsets of `ℕ`: `F : Set ℕ` is filtering if and only if
`F = ∅` or `F = Set.Ici n` for some `n : ℕ`. -/
theorem isFilteringSubset_nat_iff {F : Set ℕ} :
    IsFilteringSubset F ↔ F = ∅ ∨ ∃ n : ℕ, F = Set.Ici n :=
  isFilteringSubset_iff_empty_or_principal_of_wellFoundedLT.trans
    (or_congr_right isPrincipalFilteringSubset_iff)

/-- `Set.Ici (1 : ℕ)` is a principal filtering subset of `ℕ`. -/
theorem isPrincipalFilteringSubset_Ici_one_nat :
    IsPrincipalFilteringSubset (Set.Ici (1 : ℕ)) :=
  isPrincipalFilteringSubset_Ici 1

/-- `{0}` is not a filtering subset of `ℕ`. -/
theorem not_isFilteringSubset_singleton_zero_nat : ¬ IsFilteringSubset ({(0 : ℕ)} : Set ℕ) :=
  not_isFilteringSubset_singleton_bot

/-- Nontrivial positive witness on `ℕ`: `Set.Ici 1` is principal filtering. -/
theorem exists_nontrivial_isPrincipalFilteringSubset_nat :
    Nontrivial ℕ ∧ ∃ F : Set ℕ, IsPrincipalFilteringSubset F :=
  ⟨inferInstance, Set.Ici 1, isPrincipalFilteringSubset_Ici_one_nat⟩

/-- Nontrivial separation witness on `ℕ`: `∅` is filtering and not principal. -/
theorem exists_nontrivial_isFilteringSubset_not_principal_nat :
    Nontrivial ℕ ∧ ∃ F : Set ℕ, IsFilteringSubset F ∧ ¬ IsPrincipalFilteringSubset F :=
  ⟨inferInstance, ∅, isFilteringSubset_empty, not_isPrincipalFilteringSubset_empty⟩

/-- Nontrivial negative witness on `ℕ`: `{0}` is nonempty and not filtering. -/
theorem exists_nontrivial_nonempty_not_isFilteringSubset_nat :
    Nontrivial ℕ ∧ ∃ F : Set ℕ, F.Nonempty ∧ ¬ IsFilteringSubset F :=
  ⟨inferInstance, {0}, Set.singleton_nonempty 0, not_isFilteringSubset_singleton_zero_nat⟩

end SeparationWitnesses
