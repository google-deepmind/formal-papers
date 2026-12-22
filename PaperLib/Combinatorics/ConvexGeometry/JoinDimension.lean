module

public import PaperLib.Combinatorics.ConvexGeometry.Defs
public import PaperLib.Order.Dimension.Containment.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# Monotone Closure Spaces, Closure Joins, and Convex Dimension

This module develops monotone (chain) closure spaces (`Set.IsMonotoneClosureSpace`), their
cardinality characterization `F.ncard = Nat.card α + 1` and canonical bijection with linear orders
`LinearOrder α` (`Set.linearOrderEquivMonotoneConvexGeometry`), binary and finite indexed joins in
the lattice of closure spaces (`Set.closureJoin`, `Set.closureJoinFam`), the **Edelman–Jamison join
theorem** (`Set.IsConvexGeometryFamily.closureJoin`,
`Set.IsConvexGeometryFamily.exists_eq_closureJoinFam_monotone`), and **convex dimension**
(`Set.HasConvexDimAtMost`, `Set.convexDim`, `ClosureOperator.HasConvexDimAtMost`,
`ClosureOperator.convexDim`), together with the general order-dimension lower bounds
`Order.posetDim {S : c.Closeds // SupIrred S} ≤ c.convexDim` and
`Order.orderDim {S : c.Closeds // SupIrred S} ≤ c.convexDim`.

## Main declarations

- **Monotone closure spaces**: `Set.IsMonotoneClosureSpace`, `Set.IsMonotoneConvexGeometry`,
  `Set.IsMonotoneClosureSpace.isConvexGeometryFamily_iff_ncard_eq`, `Set.linearOrderLowerSetFamily`,
  `Set.isMonotoneConvexGeometry_linearOrderLowerSetFamily`,
  `Set.convexityHull_linearOrderLowerSetFamily`, `Set.linearOrderEquivMonotoneConvexGeometry`.
- **Closure joins**: `Set.closureJoin`, `Set.isClosureSpace_closureJoin`, `Set.closureJoin_least`,
  `Set.closureJoinFam`, `Set.isClosureSpace_closureJoinFam`, `Set.convexityHull_closureJoinFam`.
- **Edelman–Jamison join theorem**: `Set.IsConvexGeometryFamily.closureJoin`,
  `Set.IsConvexGeometryFamily.closureJoinFam`,
  `Set.IsConvexGeometryFamily.exists_monotoneConvexGeometry_mem`,
  `Set.IsConvexGeometryFamily.exists_eq_closureJoinFam_monotone`.
- **Convex dimension**: `Set.HasConvexDimAtMost`, `Set.convexDim`,
  `ClosureOperator.HasConvexDimAtMost`, `ClosureOperator.convexDim`,
  `ClosureOperator.hasConvexDimAtMost_iff_exists_linearOrder`,
  `ClosureOperator.IsConvexGeometry.posetDim_supIrred_le_convexDim`,
  `ClosureOperator.IsConvexGeometry.orderDim_supIrred_le_convexDim`.

## References

* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set

namespace Set

/-! ### Monotone Closure Spaces and Linear Orders -/

section MonotoneClosureSpace

variable {α : Type*}

/-- A family `F : Set (Set α)` is a *monotone closure space* on `α` if `F` is a closure space and
forms a chain under set inclusion `IsChain (· ⊆ ·) F`. -/
def IsMonotoneClosureSpace (F : Set (Set α)) : Prop :=
  IsClosureSpace F ∧ IsChain (· ⊆ ·) F

/-- Definitional equality for `Set.IsMonotoneClosureSpace`. -/
theorem isMonotoneClosureSpace_def (F : Set (Set α)) :
    IsMonotoneClosureSpace F = (IsClosureSpace F ∧ IsChain (· ⊆ ·) F) :=
  rfl

/-- Logical characterization of `Set.IsMonotoneClosureSpace`. -/
@[grind =]
theorem isMonotoneClosureSpace_iff {F : Set (Set α)} :
    IsMonotoneClosureSpace F ↔ IsClosureSpace F ∧ IsChain (· ⊆ ·) F :=
  Iff.rfl

/-- A family `F : Set (Set α)` is a *monotone convex geometry* (or *linear geometry*) on `α` if it
is a convex geometry (`Set.IsConvexGeometryFamily F`) and forms a chain under inclusion. -/
def IsMonotoneConvexGeometry (F : Set (Set α)) : Prop :=
  IsConvexGeometryFamily F ∧ IsChain (· ⊆ ·) F

/-- Definitional equality for `Set.IsMonotoneConvexGeometry`. -/
theorem isMonotoneConvexGeometry_def (F : Set (Set α)) :
    IsMonotoneConvexGeometry F = (IsConvexGeometryFamily F ∧ IsChain (· ⊆ ·) F) :=
  rfl

/-- Logical characterization of `Set.IsMonotoneConvexGeometry`. -/
@[grind =]
theorem isMonotoneConvexGeometry_iff {F : Set (Set α)} :
    IsMonotoneConvexGeometry F ↔ IsConvexGeometryFamily F ∧ IsChain (· ⊆ ·) F :=
  Iff.rfl

/-- Every monotone convex geometry is a monotone closure space. -/
theorem IsMonotoneConvexGeometry.isMonotoneClosureSpace {F : Set (Set α)}
    (h : IsMonotoneConvexGeometry F) : IsMonotoneClosureSpace F :=
  ⟨⟨h.1.isConvexityFamily.univ_mem, fun _ _ hA hB ↦ h.1.isConvexityFamily.inter_mem hA hB⟩, h.2⟩

/-- Every inclusion chain `F : Set (Set α)` containing `Set.univ` is automatically a monotone
closure space. -/
theorem isMonotoneClosureSpace_of_isChain {F : Set (Set α)} (huniv : Set.univ ∈ F)
    (hch : IsChain (· ⊆ ·) F) : IsMonotoneClosureSpace F := by
  refine ⟨⟨huniv, fun A B hA hB ↦ ?_⟩, hch⟩
  rcases hch.total hA hB with hAB | hBA
  · rwa [inter_eq_self_of_subset_left hAB]
  · rwa [inter_eq_self_of_subset_right hBA]

private theorem ncard_injOn_of_isChain [Finite α] {F : Set (Set α)} (hch : IsChain (· ⊆ ·) F) :
    InjOn Set.ncard F := by
  intro A hA B hB hEq
  rcases hch.total hA hB with hAB | hBA
  · exact Set.eq_of_subset_of_ncard_le hAB hEq.ge
  · exact (Set.eq_of_subset_of_ncard_le hBA hEq.le).symm

/-- Any inclusion chain `F : Set (Set α)` on a finite type `α` satisfies
`F.ncard ≤ Nat.card α + 1`. -/
theorem ncard_le_natCard_add_one_of_isChain [Finite α] {F : Set (Set α)}
    (hch : IsChain (· ⊆ ·) F) : F.ncard ≤ Nat.card α + 1 := by
  have himg_sub : Set.ncard '' F ⊆ Set.Iic (Nat.card α) := by
    rintro _ ⟨A, _, rfl⟩
    rw [mem_Iic]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (subset_univ A)
  have hinj := ncard_injOn_of_isChain hch
  have hle : F.ncard ≤ (Set.Iic (Nat.card α)).ncard := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard himg_sub (Set.finite_Iic _)
  have hIic : (Set.Iic (Nat.card α)).ncard = Nat.card α + 1 := by
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
  omega

/-- **Cardinality characterization of monotone convex geometries**: on a finite ground type `α`, a
monotone closure space `F` is a convex geometry if and only if `F.ncard = Nat.card α + 1`. -/
theorem IsMonotoneClosureSpace.isConvexGeometryFamily_iff_ncard_eq [Finite α] {F : Set (Set α)}
    (hF : IsMonotoneClosureSpace F) :
    IsConvexGeometryFamily F ↔ F.ncard = Nat.card α + 1 := by
  classical
  rw [isConvexGeometryFamily_iff_hasUpwardExtension hF.1]
  have hinj := ncard_injOn_of_isChain hF.2
  have himg_sub : Set.ncard '' F ⊆ Set.Iic (Nat.card α) := by
    rintro _ ⟨A, _, rfl⟩
    rw [mem_Iic]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (subset_univ A)
  have hIic_card : (Set.Iic (Nat.card α)).ncard = Nat.card α + 1 := by
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
  constructor
  · rintro ⟨hempty, hup⟩
    suffices hsurj : Set.Iic (Nat.card α) ⊆ Set.ncard '' F by
      have hEq : Set.ncard '' F = Set.Iic (Nat.card α) := subset_antisymm himg_sub hsurj
      rw [← hinj.ncard_image, hEq, hIic_card]
    intro k hk
    rw [mem_Iic] at hk
    induction k with
    | zero => exact ⟨∅, hempty, Set.ncard_empty α⟩
    | succ m ih =>
      obtain ⟨Y, hYF, hYcard⟩ := ih (by omega)
      have hYne : Y ≠ Set.univ := by
        intro hEq
        rw [hEq, Set.ncard_univ] at hYcard
        omega
      obtain ⟨a, haY, haF⟩ := hup hYF hYne
      exact ⟨insert a Y, haF, by rw [Set.ncard_insert_of_notMem haY, hYcard]⟩
  · intro hcard
    have himg_eq : Set.ncard '' F = Set.Iic (Nat.card α) := by
      refine Set.eq_of_subset_of_ncard_le himg_sub ?_ (Set.finite_Iic _)
      rw [hinj.ncard_image, hcard, hIic_card]
    have hex_card : ∀ k ≤ Nat.card α, ∃ A ∈ F, A.ncard = k := by
      intro k hk
      have hmem : k ∈ Set.ncard '' F := by
        rw [himg_eq, mem_Iic]
        exact hk
      exact hmem
    refine ⟨?_, fun Y hYF hYne ↦ ?_⟩
    · obtain ⟨A, hAF, hA0⟩ := hex_card 0 (Nat.zero_le _)
      have hAemp : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp hA0
      rwa [hAemp] at hAF
    · have hYlt : Y.ncard < Nat.card α := by
        have hle : Y.ncard ≤ (Set.univ : Set α).ncard := Set.ncard_le_ncard (subset_univ Y)
        rw [Set.ncard_univ] at hle
        refine lt_of_le_of_ne hle fun hEq ↦ hYne ?_
        exact Set.eq_of_subset_of_ncard_le (subset_univ Y) (by rw [Set.ncard_univ, hEq])
      obtain ⟨Z, hZF, hZcard⟩ := hex_card (Y.ncard + 1) hYlt
      have hYZ : Y ⊆ Z := by
        rcases hF.2.total hYF hZF with hYZ | hZY
        · exact hYZ
        · exfalso
          have hle := Set.ncard_le_ncard hZY
          omega
      have hne_sdiff : (Z \ Y).Nonempty := by
        rw [← ne_empty_iff_nonempty]
        intro hemp
        have hZY : Z ⊆ Y := sdiff_eq_empty.mp hemp
        have hEq : Y = Z := subset_antisymm hYZ hZY
        have hYeqZ : Y.ncard = Z.ncard := congrArg Set.ncard hEq
        omega
      obtain ⟨a, haZ, haY⟩ := hne_sdiff
      have hins_sub : insert a Y ⊆ Z := insert_subset haZ hYZ
      have hins_eq : insert a Y = Z := by
        refine Set.eq_of_subset_of_ncard_le hins_sub ?_
        rw [Set.ncard_insert_of_notMem haY, hZcard]
      exact ⟨a, haY, hins_eq ▸ hZF⟩

/-- The family `{S : Set α | ∀ ⦃x y : α⦄, x ∈ S → L.le y x → y ∈ S}` of lower sets associated to a
linear order `L : LinearOrder α`. -/
def linearOrderLowerSetFamily {α : Type*} (L : LinearOrder α) : Set (Set α) :=
  {S : Set α | ∀ ⦃x y : α⦄, x ∈ S → @LE.le α L.toLE y x → y ∈ S}

@[simp, grind =]
theorem mem_linearOrderLowerSetFamily_iff {α : Type*} {L : LinearOrder α} {S : Set α} :
    S ∈ linearOrderLowerSetFamily L ↔ ∀ ⦃x y : α⦄, x ∈ S → @LE.le α L.toLE y x → y ∈ S :=
  Iff.rfl

/-- For every linear order `L : LinearOrder α`, `Set.linearOrderLowerSetFamily L` is a monotone
closure space on `α`. -/
theorem isMonotoneClosureSpace_linearOrderLowerSetFamily {α : Type*} (L : LinearOrder α) :
    IsMonotoneClosureSpace (linearOrderLowerSetFamily L) := by
  refine isMonotoneClosureSpace_of_isChain (fun _ _ _ _ ↦ mem_univ _) fun A hA B hB _ ↦ ?_
  by_contra! hnot
  rcases hnot with ⟨hAB, hBA⟩
  obtain ⟨a, haA, haB⟩ := not_subset.mp hAB
  obtain ⟨b, hbB, hbA⟩ := not_subset.mp hBA
  rcases @le_total α L a b with hab | hba
  · exact haB (hB hbB hab)
  · exact hbA (hA haA hba)

/-- On a finite ground type `α`, `Set.linearOrderLowerSetFamily L` is a monotone convex geometry
for every `L : LinearOrder α`. -/
theorem isMonotoneConvexGeometry_linearOrderLowerSetFamily [Finite α] (L : LinearOrder α) :
    IsMonotoneConvexGeometry (linearOrderLowerSetFamily L) := by
  have hmon := isMonotoneClosureSpace_linearOrderLowerSetFamily L
  refine ⟨(isConvexGeometryFamily_iff_hasUpwardExtension hmon.1).mpr ⟨?_, ?_⟩, hmon.2⟩
  · intro x _ hx _
    exact False.elim (notMem_empty x hx)
  · classical
    intro Y hY hYne
    have hcne : ({x : α | x ∉ Y} : Set α).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hYne
      ext x
      simp only [mem_univ, iff_true]
      by_contra hxY
      have hx_mem : x ∈ ({z : α | z ∉ Y} : Set α) := hxY
      rw [hemp] at hx_mem
      exact notMem_empty x hx_mem
    -- Pick an `L`-minimal element of `α \ Y`.
    let _ : LinearOrder α := L
    obtain ⟨a, haY, ha_min⟩ :=
      Set.Finite.exists_minimal (Set.toFinite ({x : α | x ∉ Y})) hcne
    refine ⟨a, haY, fun x y hx hyx ↦ ?_⟩
    rcases mem_insert_iff.mp hx with rfl | hxY
    · by_cases hyY : y ∈ Y
      · exact mem_insert_of_mem x hyY
      · have hay : x ≤ y := ha_min hyY hyx
        have hxy : y = x := le_antisymm hyx hay
        exact hxy ▸ mem_insert x Y
    · exact mem_insert_of_mem a (hY hxY hyx)

/-- Explicit hull formula for `Set.linearOrderLowerSetFamily L`:
`convexityHull (linearOrderLowerSetFamily L) Y = {x | ∃ y ∈ Y, x ≤_L y}`. -/
@[simp]
theorem convexityHull_linearOrderLowerSetFamily {α : Type*} (L : LinearOrder α) (Y : Set α) :
    convexityHull (linearOrderLowerSetFamily L) Y =
      {x : α | ∃ y ∈ Y, @LE.le α L.toLE x y} := by
  let D : Set α := {x : α | ∃ y ∈ Y, @LE.le α L.toLE x y}
  have hD_mem : D ∈ linearOrderLowerSetFamily L := by
    rintro x z ⟨y, hy, hxy⟩ hzx
    exact ⟨y, hy, @le_trans α L.toPreorder z x y hzx hxy⟩
  have hYD : Y ⊆ D := fun y hy ↦ ⟨y, hy, @le_refl α L.toPreorder y⟩
  refine subset_antisymm (convexityHull_min hYD hD_mem) ?_
  rintro x ⟨y, hyY, hxy⟩ Z ⟨hZL, hYZ⟩
  exact hZL (hYZ hyY) hxy

/-- Recovering the underlying `LinearOrder α` from a monotone convex geometry `F` on a finite
ground type `α` via `x ≤ y ↔ convexityHull F {x} ⊆ convexityHull F {y}`. -/
@[instance_reducible]
noncomputable def IsMonotoneConvexGeometry.toLinearOrder [Finite α] {F : Set (Set α)}
    (hF : IsMonotoneConvexGeometry F) : LinearOrder α :=
  let leRel (x y : α) : Prop := convexityHull F {x} ⊆ convexityHull F {y}
  let ltRel (x y : α) : Prop := leRel x y ∧ ¬ leRel y x
  { le := leRel
    lt := ltRel
    le_refl := fun _ ↦ Subset.rfl
    le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_antisymm := fun x y hxy hyx ↦ by
      let hc := hF.1.isConvexityFamily.closureOperator
      have hfam : hc.closedSetFamily = F := by
        ext S
        rw [ClosureOperator.mem_closedSetFamily_iff,
          hF.1.isConvexityFamily.isClosed_closureOperator_iff]
      have hCG : hc.IsConvexGeometry := by
        rw [ClosureOperator.isConvexGeometry_iff_isConvexGeometryFamily, hfam]
        exact hF.1
      have hEq : hc.toCloseds {x} = hc.toCloseds {y} :=
        Subtype.ext (subset_antisymm hxy hyx)
      exact hCG.toCloseds_singleton_injective hEq
    le_total := fun x y ↦
      hF.2.total (convexityHull_mem hF.1.isConvexityFamily {x})
        (convexityHull_mem hF.1.isConvexityFamily {y})
    toDecidableLE := fun x y ↦ Classical.propDecidable (leRel x y)
    toDecidableEq := Classical.decEq α
    toDecidableLT := fun x y ↦ Classical.propDecidable (ltRel x y) }

/-- **Canonical bijection between linear orders and monotone convex geometries** on a finite ground
type `α`. -/
noncomputable def linearOrderEquivMonotoneConvexGeometry (α : Type*) [Finite α] :
    LinearOrder α ≃ {F : Set (Set α) // IsMonotoneConvexGeometry F} where
  toFun L := ⟨linearOrderLowerSetFamily L, isMonotoneConvexGeometry_linearOrderLowerSetFamily L⟩
  invFun F := F.property.toLinearOrder
  left_inv L := by
    refine @LinearOrder.ext α _ L fun x y ↦ ?_
    change (convexityHull (linearOrderLowerSetFamily L) {x} ⊆
      convexityHull (linearOrderLowerSetFamily L) {y}) ↔ @LE.le α L.toLE x y
    rw [convexityHull_linearOrderLowerSetFamily, convexityHull_linearOrderLowerSetFamily]
    refine ⟨fun h ↦ ?_, fun hxy z ⟨u, hu, hzu⟩ ↦ ?_⟩
    · obtain ⟨u, hu, hxu⟩ := h ⟨x, mem_singleton x, @le_refl α L.toPreorder x⟩
      exact (mem_singleton_iff.mp hu) ▸ hxu
    · rw [mem_singleton_iff] at hu
      exact ⟨y, mem_singleton y, @le_trans α L.toPreorder z x y (hu ▸ hzu) hxy⟩
  right_inv := by
    rintro ⟨F, hF⟩
    apply Subtype.ext
    set L := hF.toLinearOrder
    have hsub : F ⊆ linearOrderLowerSetFamily L := by
      intro S hSF x y hxS hyx
      have hy_hull : convexityHull F {y} ⊆ convexityHull F {x} := hyx
      have hx_hull_sub : convexityHull F {x} ⊆ S :=
        convexityHull_min (singleton_subset_iff.mpr hxS) hSF
      exact hx_hull_sub (hy_hull (subset_convexityHull F {y} (mem_singleton y)))
    have hcardF : F.ncard = Nat.card α + 1 :=
      (hF.isMonotoneClosureSpace.isConvexGeometryFamily_iff_ncard_eq).mp hF.1
    have hcardL : (linearOrderLowerSetFamily L).ncard = Nat.card α + 1 :=
      ((isMonotoneClosureSpace_linearOrderLowerSetFamily L).isConvexGeometryFamily_iff_ncard_eq).mp
        (isMonotoneConvexGeometry_linearOrderLowerSetFamily L).1
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega)).symm

@[simp]
theorem coe_linearOrderEquivMonotoneConvexGeometry_apply [Finite α] (L : LinearOrder α) :
    ((linearOrderEquivMonotoneConvexGeometry α L :
      {F : Set (Set α) // IsMonotoneConvexGeometry F}) : Set (Set α)) =
      linearOrderLowerSetFamily L :=
  rfl

@[simp]
theorem coe_linearOrderLowerSetFamily_symm [Finite α]
    (F : {F : Set (Set α) // IsMonotoneConvexGeometry F}) :
    linearOrderLowerSetFamily ((linearOrderEquivMonotoneConvexGeometry α).symm F) = F.val := by
  have h := (linearOrderEquivMonotoneConvexGeometry α).apply_symm_apply F
  exact congrArg Subtype.val h

end MonotoneClosureSpace

/-! ### Closure Joins and the Edelman–Jamison Join Theorem -/

section ClosureJoin

variable {α : Type*}

/-- The *join* `F ∨ K` of two set families `F, K : Set (Set α)` in the lattice of closure spaces,
consisting of all intersections `A ∩ B` with `A ∈ F` and `B ∈ K`. -/
def closureJoin (F K : Set (Set α)) : Set (Set α) :=
  {S : Set α | ∃ A ∈ F, ∃ B ∈ K, S = A ∩ B}

/-- Definitional equality for `Set.closureJoin`. -/
theorem closureJoin_def (F K : Set (Set α)) :
    closureJoin F K = {S : Set α | ∃ A ∈ F, ∃ B ∈ K, S = A ∩ B} :=
  rfl

@[simp, grind =]
theorem mem_closureJoin_iff {F K : Set (Set α)} {S : Set α} :
    S ∈ closureJoin F K ↔ ∃ A ∈ F, ∃ B ∈ K, S = A ∩ B :=
  Iff.rfl

/-- If `Set.univ ∈ K`, then `F ⊆ closureJoin F K`. -/
theorem subset_closureJoin_left {F K : Set (Set α)} (hK : Set.univ ∈ K) :
    F ⊆ closureJoin F K :=
  fun A hA ↦ ⟨A, hA, Set.univ, hK, (inter_univ A).symm⟩

/-- If `Set.univ ∈ F`, then `K ⊆ closureJoin F K`. -/
theorem subset_closureJoin_right {F K : Set (Set α)} (hF : Set.univ ∈ F) :
    K ⊆ closureJoin F K :=
  fun B hB ↦ ⟨Set.univ, hF, B, hB, (univ_inter B).symm⟩

/-- The join of two closure spaces is a closure space. -/
theorem isClosureSpace_closureJoin {F K : Set (Set α)} (hF : IsClosureSpace F)
    (hK : IsClosureSpace K) : IsClosureSpace (closureJoin F K) := by
  refine ⟨⟨Set.univ, hF.univ_mem, Set.univ, hK.univ_mem, (inter_univ _).symm⟩, ?_⟩
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  refine ⟨A₁ ∩ A₂, hF.inter_mem hA₁ hA₂, B₁ ∩ B₂, hK.inter_mem hB₁ hB₂, ?_⟩
  ext x
  simp [and_assoc, and_left_comm]

/-- `Set.closureJoin F K` is the smallest closure space containing both `F` and `K`. -/
theorem closureJoin_least {F K T : Set (Set α)} (hT : IsClosureSpace T) (hFT : F ⊆ T)
    (hKT : K ⊆ T) : closureJoin F K ⊆ T := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact hT.inter_mem (hFT hA) (hKT hB)

/-- Indexed join `⋁ i, M i` of an `ι`-indexed family of closure spaces `M : ι → Set (Set α)`,
consisting of all intersections `⋂ i, A i` with `∀ i, A i ∈ M i` (giving `{Set.univ}` when `ι` is
empty). -/
def closureJoinFam {ι : Type*} (M : ι → Set (Set α)) : Set (Set α) :=
  {S : Set α | ∃ A : ι → Set α, (∀ i, A i ∈ M i) ∧ S = ⋂ i, A i}

/-- Definitional equality for `Set.closureJoinFam`. -/
theorem closureJoinFam_def {ι : Type*} (M : ι → Set (Set α)) :
    closureJoinFam M = {S : Set α | ∃ A : ι → Set α, (∀ i, A i ∈ M i) ∧ S = ⋂ i, A i} :=
  rfl

@[simp, grind =]
theorem mem_closureJoinFam_iff {ι : Type*} {M : ι → Set (Set α)} {S : Set α} :
    S ∈ closureJoinFam M ↔ ∃ A : ι → Set α, (∀ i, A i ∈ M i) ∧ S = ⋂ i, A i :=
  Iff.rfl

/-- Every factor `M j` lies in `closureJoinFam M` when each `M i` contains `Set.univ`. -/
theorem subset_closureJoinFam {ι : Type*} {M : ι → Set (Set α)} (huniv : ∀ i, Set.univ ∈ M i)
    (j : ι) : M j ⊆ closureJoinFam M := by
  classical
  intro B hB
  refine ⟨fun i ↦ if i = j then B else Set.univ, fun i ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · simpa [hij] using hB
    · simp [hij, huniv i]
  · ext x
    simp only [mem_iInter]
    exact ⟨fun hx i ↦ by split_ifs <;> simp [hx], fun hx ↦ by simpa using hx j⟩

/-- The indexed join of any family of closure spaces is a closure space. -/
theorem isClosureSpace_closureJoinFam {ι : Type*} {M : ι → Set (Set α)}
    (hM : ∀ i, IsClosureSpace (M i)) : IsClosureSpace (closureJoinFam M) := by
  refine ⟨⟨fun _ ↦ Set.univ, fun i ↦ (hM i).univ_mem, by simp⟩, ?_⟩
  rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
  refine ⟨fun i ↦ A₁ i ∩ A₂ i, fun i ↦ (hM i).inter_mem (hA₁ i) (hA₂ i), ?_⟩
  ext x
  simp [forall_and]

/-- On a finite ground type `α`, the convex hull with respect to `closureJoinFam M` of closure
spaces `M i` equals the intersection `⋂ i, convexityHull (M i) Y`. -/
theorem convexityHull_closureJoinFam [Finite α] {ι : Type*} {M : ι → Set (Set α)}
    (hM : ∀ i, IsClosureSpace (M i)) (Y : Set α) :
    convexityHull (closureJoinFam M) Y = ⋂ i, convexityHull (M i) Y := by
  have hmem : (⋂ i, convexityHull (M i) Y) ∈ closureJoinFam M :=
    ⟨fun i ↦ convexityHull (M i) Y, fun i ↦ (hM i).convexityHull_mem Y, rfl⟩
  have hsubY : Y ⊆ ⋂ i, convexityHull (M i) Y :=
    subset_iInter fun i ↦ subset_convexityHull (M i) Y
  refine subset_antisymm (convexityHull_min hsubY hmem) fun x hx ↦ ?_
  rw [mem_convexityHull_iff]
  rintro _ ⟨A, hA, rfl⟩ hYA
  rw [mem_iInter] at hx ⊢
  intro i
  have hYAi : Y ⊆ A i := fun y hy ↦ (mem_iInter.mp (hYA hy)) i
  exact convexityHull_min hYAi (hA i) (hx i)

/-- **Edelman–Jamison Join Theorem, Part 1** (Edelman and Jamison, 1985): on a finite ground type
`α`, if `F` and `K` are convex geometries, then their join `closureJoin F K` is a convex
geometry. -/
theorem IsConvexGeometryFamily.closureJoin [Finite α] {F K : Set (Set α)}
    (hF : IsConvexGeometryFamily F) (hK : IsConvexGeometryFamily K) :
    IsConvexGeometryFamily (Set.closureJoin F K) := by
  have hFcs : IsClosureSpace F := ⟨hF.isConvexityFamily.univ_mem,
    fun _ _ hA hB ↦ hF.isConvexityFamily.inter_mem hA hB⟩
  have hKcs : IsClosureSpace K := ⟨hK.isConvexityFamily.univ_mem,
    fun _ _ hA hB ↦ hK.isConvexityFamily.inter_mem hA hB⟩
  obtain ⟨hF0, hFup⟩ := (isConvexGeometryFamily_iff_hasUpwardExtension hFcs).mp hF
  obtain ⟨hK0, hKup⟩ := (isConvexGeometryFamily_iff_hasUpwardExtension hKcs).mp hK
  rw [isConvexGeometryFamily_iff_hasUpwardExtension (isClosureSpace_closureJoin hFcs hKcs)]
  -- Auxiliary induction on `(Set.univ \ A).ncard` when `B ⊈ A`.
  have hstep : ∀ n : ℕ, ∀ A ∈ F, ∀ B ∈ K, (Set.univ \ A).ncard = n →
      A ∩ B ≠ Set.univ → ¬ (B ⊆ A) →
      ∃ a ∉ A ∩ B, insert a (A ∩ B) ∈ Set.closureJoin F K := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A hAF B hBK hncard hABne hBnotA
      have hAne : A ≠ Set.univ := fun hEq ↦ hBnotA (hEq ▸ subset_univ B)
      obtain ⟨a, haA, haAF⟩ := hFup hAF hAne
      by_cases haB : a ∈ B
      · refine ⟨a, fun h ↦ haA h.1, insert a A, haAF, B, hBK, ?_⟩
        ext x
        simp only [mem_insert_iff, mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun hxa ↦ ⟨Or.inl hxa, hxa ▸ haB⟩)
          (fun hx ↦ ⟨Or.inr hx.1, hx.2⟩),
          fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun hxA ↦ Or.inr ⟨hxA, h2⟩)⟩
      · have hinter_eq : insert a A ∩ B = A ∩ B := by
          ext x
          simp only [mem_inter_iff, mem_insert_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun hxa ↦ haB (hxa ▸ h2)), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
        have hBnotA' : ¬ (B ⊆ insert a A) := by
          intro hsub
          apply hBnotA
          intro x hxB
          exact (hsub hxB).resolve_left fun hxa ↦ haB (hxa ▸ hxB)
        have hssub : Set.univ \ insert a A ⊂ Set.univ \ A := by
          refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ⟨mem_univ x, fun hxA ↦ hx.2 (Or.inr hxA)⟩,
            fun hEq ↦ ?_⟩
          have ha_in : a ∈ Set.univ \ A := ⟨mem_univ a, haA⟩
          exact (hEq ▸ ha_in).2 (mem_insert a A)
        have hlt : (Set.univ \ insert a A).ncard < n :=
          hncard ▸ Set.ncard_lt_ncard hssub (Set.toFinite _)
        rw [← hinter_eq]
        exact ih _ hlt (insert a A) haAF B hBK rfl (hinter_eq ▸ hABne) hBnotA'
  refine ⟨⟨∅, hF0, ∅, hK0, (inter_self ∅).symm⟩, ?_⟩
  rintro _ ⟨A, hAF, B, hBK, rfl⟩ hABne
  by_cases hBA : B ⊆ A
  · have hABeq : A ∩ B = B := inter_eq_self_of_subset_right hBA
    have hBne : B ≠ Set.univ := hABeq ▸ hABne
    obtain ⟨b, hbB, hbBK⟩ := hKup hBK hBne
    by_cases hbA : b ∈ A
    · refine ⟨b, fun h ↦ hbB h.2, A, hAF, insert b B, hbBK, ?_⟩
      rw [hABeq]
      ext x
      simp only [mem_insert_iff, mem_inter_iff]
      exact ⟨fun h ↦ h.elim (fun hxb ↦ ⟨hxb ▸ hbA, Or.inl hxb⟩)
        (fun hxB ↦ ⟨hBA hxB, Or.inr hxB⟩),
        fun ⟨_, h2⟩ ↦ h2⟩
    · have hinter_eq : A ∩ insert b B = A ∩ B := by
        ext x
        simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left (fun hxb ↦ hbA (hxb ▸ h1))⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
      have hnot_sub : ¬ (insert b B ⊆ A) := fun hsub ↦ hbA (hsub (mem_insert b B))
      rw [← hinter_eq]
      exact hstep (Set.univ \ A).ncard A hAF (insert b B) hbBK rfl (hinter_eq ▸ hABne) hnot_sub
  · exact hstep (Set.univ \ A).ncard A hAF B hBK rfl hABne hBA

/-- Finite nonempty indexed join of convex geometries on a finite ground type `α` is a convex
geometry. -/
theorem IsConvexGeometryFamily.closureJoinFam [Finite α] {ι : Type*} [Finite ι] [Nonempty ι]
    {M : ι → Set (Set α)} (hM : ∀ i, IsConvexGeometryFamily (M i)) :
    IsConvexGeometryFamily (Set.closureJoinFam M) := by
  classical
  cases nonempty_fintype ι
  have hfin : ∀ (S : Finset ι), S.Nonempty →
      IsConvexGeometryFamily {T : Set α | ∃ A : ι → Set α, (∀ i ∈ S, A i ∈ M i) ∧
        T = ⋂ i ∈ S, A i} := by
    intro S
    refine Finset.Nonempty.cons_induction ?_ ?_
    · intro a
      have hEq : {T : Set α | ∃ A : ι → Set α, (∀ i ∈ ({a} : Finset ι), A i ∈ M i) ∧
          T = ⋂ i ∈ ({a} : Finset ι), A i} = M a := by
        ext T
        constructor
        · rintro ⟨A, hA, rfl⟩
          simpa using hA a (Finset.mem_singleton_self a)
        · intro hT
          exact ⟨fun _ ↦ T, fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ hT, by simp⟩
      rw [hEq]
      exact hM a
    · intro a s has _ ih
      let Fs : Set (Set α) :=
        {T : Set α | ∃ A : ι → Set α, (∀ i ∈ s, A i ∈ M i) ∧ T = ⋂ i ∈ s, A i}
      have hEq :
          {T : Set α | ∃ A : ι → Set α, (∀ i ∈ Finset.cons a s has, A i ∈ M i) ∧
            T = ⋂ i ∈ Finset.cons a s has, A i} = Set.closureJoin (M a) Fs := by
        ext T
        constructor
        · rintro ⟨A, hA, rfl⟩
          refine ⟨A a, hA a (Finset.mem_cons_self a s), ⋂ i ∈ s, A i,
            ⟨A, fun i hi ↦ hA i (Finset.mem_cons.mpr (Or.inr hi)), rfl⟩, ?_⟩
          ext x
          simp
        · rintro ⟨U, hU, V, ⟨A, hA, rfl⟩, rfl⟩
          refine ⟨fun i ↦ if i = a then U else A i, fun i hi ↦ ?_, ?_⟩
          · rcases Finset.mem_cons.mp hi with rfl | his
            · simpa using hU
            · have hia : i ≠ a := fun hEq ↦ has (hEq ▸ his)
              simpa [hia] using hA i his
          · ext x
            simp only [mem_inter_iff, mem_iInter, Finset.mem_cons]
            constructor
            · rintro ⟨hxU, hxA⟩ i (rfl | his)
              · simp [hxU]
              · have hia : i ≠ a := fun hEq ↦ has (hEq ▸ his)
                simp [hia, hxA i his]
            · intro hx
              refine ⟨by simpa using hx a (Or.inl rfl), fun i his ↦ ?_⟩
              have hia : i ≠ a := fun hEq ↦ has (hEq ▸ his)
              simpa [hia] using hx i (Or.inr his)
      rw [hEq]
      exact (hM a).closureJoin ih
  have huniv_eq :
      {T : Set α | ∃ A : ι → Set α, (∀ i ∈ (Finset.univ : Finset ι), A i ∈ M i) ∧
        T = ⋂ i ∈ (Finset.univ : Finset ι), A i} = Set.closureJoinFam M := by
    ext T
    simp [Set.closureJoinFam]
  rw [← huniv_eq]
  exact hfin Finset.univ Finset.univ_nonempty

/-- In any convex geometry `F` on a finite ground type `α`, every convex set `Y ∈ F` belongs to a
monotone convex geometry `M ⊆ F`. -/
theorem IsConvexGeometryFamily.exists_monotoneConvexGeometry_mem [Finite α] {F : Set (Set α)}
    (hF : IsConvexGeometryFamily F) {Y : Set α} (hYF : Y ∈ F) :
    ∃ M : Set (Set α), IsMonotoneConvexGeometry M ∧ M ⊆ F ∧ Y ∈ M := by
  classical
  have hFcs : IsClosureSpace F := ⟨hF.isConvexityFamily.univ_mem,
    fun _ _ hA hB ↦ hF.isConvexityFamily.inter_mem hA hB⟩
  obtain ⟨_, hFup⟩ := (isConvexGeometryFamily_iff_hasUpwardExtension hFcs).mp hF
  -- Downward chain from `Y` to `∅` by deleting extreme points.
  have hdown : ∀ m : ℕ, ∀ S ∈ F, S.ncard = m →
      ∃ D : Set (Set α), IsChain (· ⊆ ·) D ∧ D ⊆ F ∧ S ∈ D ∧
        (∀ A ∈ D, A ⊆ S) ∧ (∀ j ≤ m, ∃ A ∈ D, A.ncard = j) := by
    intro m
    induction m with
    | zero =>
      intro S hSF hS0
      refine ⟨{S}, IsChain.singleton, singleton_subset_iff.mpr hSF, mem_singleton S,
        fun A hA ↦ (mem_singleton_iff.mp hA).le, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      exact ⟨S, mem_singleton S, hj0 ▸ hS0⟩
    | succ k ih =>
      intro S hSF hSk
      have hSne : S.Nonempty := by
        rw [← Set.ncard_pos]
        omega
      obtain ⟨x, hxS, hxF⟩ := hF.convexityExt_nonempty hSF hSne
      have hcard_diff : (S \ {x}).ncard = k := by
        have h1 : insert x (S \ {x}) = S := insert_sdiff_singleton.trans (insert_eq_of_mem hxS)
        have hxnot : x ∉ S \ {x} := fun h ↦ h.2 rfl
        have h2 := Set.ncard_insert_of_notMem hxnot
        rw [h1] at h2
        omega
      obtain ⟨D₀, hch₀, hsub₀, _, hall₀, hcards₀⟩ := ih (S \ {x}) hxF hcard_diff
      refine ⟨insert S D₀, ?_, insert_subset hSF hsub₀, mem_insert S D₀, ?_, fun j hj ↦ ?_⟩
      · exact hch₀.insert fun A hAD _ ↦ Or.inr ((hall₀ A hAD).trans sdiff_subset)
      · intro A hA
        rcases mem_insert_iff.mp hA with rfl | hAD
        · exact Subset.rfl
        · exact (hall₀ A hAD).trans sdiff_subset
      · rcases Nat.of_le_succ hj with hjk | rfl
        · obtain ⟨A, hAD, hAc⟩ := hcards₀ j hjk
          exact ⟨A, mem_insert_of_mem S hAD, hAc⟩
        · exact ⟨S, mem_insert S D₀, hSk⟩
  -- Upward chain from `Y` to `Set.univ` by one-point upward extensions.
  have hup_chain : ∀ r : ℕ, ∀ S ∈ F, (Set.univ \ S).ncard = r →
      ∃ U : Set (Set α), IsChain (· ⊆ ·) U ∧ U ⊆ F ∧ S ∈ U ∧ Set.univ ∈ U ∧
        (∀ B ∈ U, S ⊆ B) ∧ (∀ j ≤ r, ∃ B ∈ U, B.ncard = S.ncard + j) := by
    intro r
    induction r with
    | zero =>
      intro S hSF hSr
      have hSuniv : S = Set.univ := by
        have hemp : Set.univ \ S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hSr
        exact eq_univ_of_univ_subset (sdiff_eq_empty.mp hemp)
      refine ⟨{S}, IsChain.singleton, singleton_subset_iff.mpr hSF, mem_singleton S,
        hSuniv ▸ mem_singleton S, fun B hB ↦ (mem_singleton_iff.mp hB).symm.le, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      exact ⟨S, mem_singleton S, by omega⟩
    | succ k ih =>
      intro S hSF hSr
      have hSne : S ≠ Set.univ := by
        intro hEq
        rw [hEq, sdiff_self, Set.ncard_empty] at hSr
        omega
      obtain ⟨a, haS, haSF⟩ := hFup hSF hSne
      have hdiff_card : (Set.univ \ insert a S).ncard = k := by
        have h1 : insert a (Set.univ \ insert a S) = Set.univ \ S := by
          ext u
          simp only [mem_insert_iff, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h ↦ h.elim (fun hua ↦ hua ▸ haS) (fun hnot uS ↦ hnot (Or.inr uS)),
            fun huS ↦ by by_cases hua : u = a <;> simp [hua, huS]⟩
        have hanot : a ∉ Set.univ \ insert a S := fun h ↦ h.2 (mem_insert a S)
        have h2 := Set.ncard_insert_of_notMem hanot
        rw [h1] at h2
        omega
      obtain ⟨U₀, hch₀, hsub₀, _, huniv₀, hall₀, hcards₀⟩ := ih (insert a S) haSF hdiff_card
      refine ⟨insert S U₀, ?_, insert_subset hSF hsub₀, mem_insert S U₀,
        mem_insert_of_mem S huniv₀, ?_, fun j hj ↦ ?_⟩
      · exact hch₀.insert fun B hBU _ ↦ Or.inl ((subset_insert a S).trans (hall₀ B hBU))
      · intro B hB
        rcases mem_insert_iff.mp hB with rfl | hBU
        · exact Subset.rfl
        · exact (subset_insert a S).trans (hall₀ B hBU)
      · rcases j with _ | j'
        · exact ⟨S, mem_insert S U₀, by omega⟩
        · obtain ⟨B, hBU, hBc⟩ := hcards₀ j' (by omega)
          refine ⟨B, mem_insert_of_mem S hBU, ?_⟩
          rw [hBc, Set.ncard_insert_of_notMem haS]
          omega
  obtain ⟨D, hchD, hDF, hYD, hallD, hcardsD⟩ := hdown Y.ncard Y hYF rfl
  obtain ⟨U, hchU, hUF, _, hunivU, hallU, hcardsU⟩ := hup_chain (Set.univ \ Y).ncard Y hYF rfl
  let M : Set (Set α) := D ∪ U
  have hchM : IsChain (· ⊆ ·) M := by
    intro A hA B hB hne
    rcases hA with hAD | hAU <;> rcases hB with hBD | hBU
    · exact hchD hAD hBD hne
    · exact Or.inl ((hallD A hAD).trans (hallU B hBU))
    · exact Or.inr ((hallD B hBD).trans (hallU A hAU))
    · exact hchU hAU hBU hne
  have hmonM : IsMonotoneClosureSpace M :=
    isMonotoneClosureSpace_of_isChain (Or.inr hunivU) hchM
  have htot_card : Y.ncard + (Set.univ \ Y).ncard = Nat.card α := by
    have h1 := ncard_sdiff_add_ncard_of_subset (subset_univ Y)
    rw [Set.ncard_univ] at h1
    omega
  have hM_card : M.ncard = Nat.card α + 1 := by
    refine le_antisymm (ncard_le_natCard_add_one_of_isChain hchM) ?_
    have hinj := ncard_injOn_of_isChain hchM
    have hsurj : Set.Iic (Nat.card α) ⊆ Set.ncard '' M := by
      intro k hk
      rw [mem_Iic] at hk
      by_cases hkY : k ≤ Y.ncard
      · obtain ⟨A, hAD, hAc⟩ := hcardsD k hkY
        exact ⟨A, Or.inl hAD, hAc⟩
      · obtain ⟨B, hBU, hBc⟩ := hcardsU (k - Y.ncard) (by omega)
        exact ⟨B, Or.inr hBU, by omega⟩
    calc
      Nat.card α + 1 = (Set.Iic (Nat.card α)).ncard := by
        rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
      _ ≤ (Set.ncard '' M).ncard := Set.ncard_le_ncard hsurj (M.toFinite.image _)
      _ = M.ncard := hinj.ncard_image
  exact ⟨M, ⟨(hmonM.isConvexGeometryFamily_iff_ncard_eq).mpr hM_card, hchM⟩,
    union_subset hDF hUF, Or.inl hYD⟩

/-- **Edelman–Jamison Join Theorem, Part 2** (Edelman and Jamison, 1985): every convex geometry `F`
on a finite ground type `α` is the join of a finite collection of monotone convex geometries on
`α`. -/
theorem IsConvexGeometryFamily.exists_eq_closureJoinFam_monotone [Finite α] {F : Set (Set α)}
    (hF : IsConvexGeometryFamily F) :
    ∃ (k : ℕ) (M : Fin k → Set (Set α)),
      (∀ i, IsMonotoneConvexGeometry (M i)) ∧ F = Set.closureJoinFam M := by
  classical
  cases nonempty_fintype α
  choose M hMmon hMsub hYmem using fun Y : {Y : Set α // Y ∈ F} ↦
    hF.exists_monotoneConvexGeometry_mem Y.property
  let k := Fintype.card {Y : Set α // Y ∈ F}
  let e : Fin k ≃ {Y : Set α // Y ∈ F} := (Fintype.equivFin _).symm
  refine ⟨k, fun i ↦ M (e i), fun i ↦ hMmon (e i), subset_antisymm ?_ ?_⟩
  · intro Y hYF
    let i : Fin k := e.symm ⟨Y, hYF⟩
    have hei : e i = ⟨Y, hYF⟩ := e.apply_symm_apply _
    have hYi : Y ∈ M (e i) := hei.symm ▸ hYmem ⟨Y, hYF⟩
    exact subset_closureJoinFam (fun j ↦ (hMmon (e j)).1.isConvexityFamily.univ_mem) i hYi
  · rintro _ ⟨A, hA, rfl⟩
    have hmemF : ∀ i : Fin k, A i ∈ F := fun i ↦ hMsub (e i) (hA i)
    exact hF.isConvexityFamily.iInter_mem hmemF

end ClosureJoin

/-! ### Convex Dimension -/

section ConvexDim

variable {α : Type*}

/-- A family `F : Set (Set α)` has *convex dimension at most `k`* (Edelman and Jamison, 1985) if
`F = Set.closureJoinFam M` for some family `M : Fin k → Set (Set α)` of `k` monotone convex
geometries on `α`. -/
def HasConvexDimAtMost (k : ℕ) (F : Set (Set α)) : Prop :=
  ∃ M : Fin k → Set (Set α), (∀ i, IsMonotoneConvexGeometry (M i)) ∧ F = closureJoinFam M

/-- Definitional equality for `Set.HasConvexDimAtMost`. -/
theorem hasConvexDimAtMost_def (k : ℕ) (F : Set (Set α)) :
    HasConvexDimAtMost k F =
      ∃ M : Fin k → Set (Set α), (∀ i, IsMonotoneConvexGeometry (M i)) ∧ F = closureJoinFam M :=
  rfl

/-- Logical characterization of `Set.HasConvexDimAtMost`. -/
@[grind =]
theorem hasConvexDimAtMost_iff {k : ℕ} {F : Set (Set α)} :
    HasConvexDimAtMost k F ↔
      ∃ M : Fin k → Set (Set α), (∀ i, IsMonotoneConvexGeometry (M i)) ∧ F = closureJoinFam M :=
  Iff.rfl

/-- Having convex dimension `0` means `F = {Set.univ}`. -/
@[simp]
theorem hasConvexDimAtMost_zero_iff {F : Set (Set α)} :
    HasConvexDimAtMost 0 F ↔ F = {Set.univ} := by
  constructor
  · rintro ⟨M, _, rfl⟩
    ext S
    simp [closureJoinFam]
  · rintro rfl
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    ext S
    simp [closureJoinFam]

/-- Having convex dimension at most `1` means `F` is itself a monotone convex geometry. -/
@[simp]
theorem hasConvexDimAtMost_one_iff {F : Set (Set α)} :
    HasConvexDimAtMost 1 F ↔ IsMonotoneConvexGeometry F := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hEq : closureJoinFam M = M 0 := by
      ext S
      constructor
      · rintro ⟨A, hA, rfl⟩
        have h1 : (⋂ i : Fin 1, A i) = A 0 := by
          ext x; simp [Fin.forall_fin_one]
        rw [h1]
        exact hA 0
      · intro hS
        exact ⟨fun _ ↦ S, fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ hS,
          by ext x; simp⟩
    rw [hEq]
    exact hM 0
  · intro hF
    refine ⟨fun _ ↦ F, fun _ ↦ hF, ?_⟩
    ext S
    constructor
    · intro hS
      exact ⟨fun _ ↦ S, fun _ ↦ hS, by ext x; simp⟩
    · rintro ⟨A, hA, rfl⟩
      have h1 : (⋂ i : Fin 1, A i) = A 0 := by ext x; simp [Fin.forall_fin_one]
      rw [h1]
      exact hA 0

/-- Monotonicity of `Set.HasConvexDimAtMost` for `1 ≤ k₁ ≤ k₂` (and on `IsEmpty α` for `k₁ = 0`). -/
theorem HasConvexDimAtMost.mono {k₁ k₂ : ℕ} {F : Set (Set α)}
    (h : HasConvexDimAtMost k₁ F) (hF : IsConvexGeometryFamily F) (hle : k₁ ≤ k₂) :
    HasConvexDimAtMost k₂ F := by
  by_cases hk₁ : 1 ≤ k₁
  · rcases h with ⟨M, hM, rfl⟩
    let idx (j : Fin k₂) : Fin k₁ := if hj : (j : ℕ) < k₁ then ⟨j, hj⟩ else ⟨0, hk₁⟩
    refine ⟨fun j ↦ M (idx j), fun j ↦ hM (idx j), ?_⟩
    ext S
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun j ↦ A (idx j), fun j ↦ hA (idx j), ?_⟩
      ext x
      simp only [mem_iInter]
      refine ⟨fun hx j ↦ hx (idx j), fun hx i ↦ ?_⟩
      have hi : idx ⟨i, i.isLt.trans_le hle⟩ = i := by simp [idx, i.isLt]
      exact hi ▸ hx ⟨i, i.isLt.trans_le hle⟩
    · rintro ⟨B, hB, rfl⟩
      refine ⟨fun i ↦ ⋂ (j : Fin k₂) (_ : idx j = i), B j, fun i ↦ ?_, ?_⟩
      · exact (hM i).1.isConvexityFamily.iInter_mem fun j ↦
          (hM i).1.isConvexityFamily.iInter_mem fun hij ↦ hij ▸ hB j
      · ext x
        simp only [mem_iInter]
        exact ⟨fun hx _ j _ ↦ hx j, fun hx j ↦ hx (idx j) j rfl⟩
  · have hk₁0 : k₁ = 0 := by omega
    subst hk₁0
    have hFeq : F = {Set.univ} := hasConvexDimAtMost_zero_iff.mp h
    have hemp_eq : (∅ : Set α) = Set.univ := by
      have h0 : ∅ ∈ F := hF.isConvexityFamily.empty_mem
      rwa [hFeq, mem_singleton_iff] at h0
    have hEmpty : IsEmpty α := ⟨fun x ↦ notMem_empty x (hemp_eq.symm ▸ mem_univ x)⟩
    have hmonF : IsMonotoneConvexGeometry F := by
      rw [hFeq]
      exact ⟨hFeq ▸ hF, IsChain.singleton⟩
    refine ⟨fun _ ↦ F, fun _ ↦ hmonF, ?_⟩
    rw [hFeq]
    ext S
    constructor
    · intro hS
      rw [mem_singleton_iff] at hS
      subst hS
      exact ⟨fun _ ↦ Set.univ, fun _ ↦ mem_singleton _, by simp⟩
    · rintro ⟨_, _, rfl⟩
      rw [mem_singleton_iff]
      ext x
      exact hEmpty.elim x

/-- The *convex dimension* (Edelman and Jamison, 1985) of a set family `F : Set (Set α)`,
defined as `sInf {k : ℕ | Set.HasConvexDimAtMost k F}`. -/
noncomputable def convexDim (F : Set (Set α)) : ℕ :=
  sInf {k : ℕ | HasConvexDimAtMost k F}

/-- Definitional equality for `Set.convexDim`. -/
theorem convexDim_def (F : Set (Set α)) :
    convexDim F = sInf {k : ℕ | HasConvexDimAtMost k F} :=
  rfl

/-- Every convex geometry `F` on a finite ground type `α` attains its convex dimension:
`HasConvexDimAtMost (convexDim F) F`. -/
theorem IsConvexGeometryFamily.hasConvexDimAtMost_convexDim [Finite α] {F : Set (Set α)}
    (hF : IsConvexGeometryFamily F) : HasConvexDimAtMost (convexDim F) F := by
  obtain ⟨k, M, hM, hEq⟩ := hF.exists_eq_closureJoinFam_monotone
  exact Nat.sInf_mem (s := {t : ℕ | HasConvexDimAtMost t F}) ⟨k, M, hM, hEq⟩

/-- On a finite ground type `α`, for every convex geometry `F`, `convexDim F ≤ k ↔
HasConvexDimAtMost k F`. -/
@[simp]
theorem IsConvexGeometryFamily.convexDim_le_iff [Finite α] {F : Set (Set α)}
    (hF : IsConvexGeometryFamily F) {k : ℕ} :
    convexDim F ≤ k ↔ HasConvexDimAtMost k F :=
  ⟨fun hle ↦ (hF.hasConvexDimAtMost_convexDim).mono hF hle, fun hk ↦ Nat.sInf_le hk⟩

/-- On a nonempty finite ground type `α`, every convex geometry `F` satisfies `1 ≤ convexDim F`. -/
theorem IsConvexGeometryFamily.one_le_convexDim [Finite α] [Nonempty α] {F : Set (Set α)}
    (hF : IsConvexGeometryFamily F) : 1 ≤ convexDim F := by
  by_contra hlt
  have h0 : convexDim F = 0 := by omega
  have hEq : F = {Set.univ} :=
    hasConvexDimAtMost_zero_iff.mp (h0 ▸ hF.hasConvexDimAtMost_convexDim)
  have hemp : (∅ : Set α) = Set.univ := by
    have hmem := hF.isConvexityFamily.empty_mem
    rwa [hEq, mem_singleton_iff] at hmem
  obtain ⟨x⟩ := ‹Nonempty α›
  exact notMem_empty x (hemp.symm ▸ mem_univ x)

end ConvexDim

end Set

namespace ClosureOperator

/-! ### Convex Dimension of Closure Operators and Order-Dimension Comparison -/

section ClosureConvexDim

variable {α : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` has *convex dimension at most `k`* if its
closed-set family `c.closedSetFamily` satisfies `Set.HasConvexDimAtMost k c.closedSetFamily`. -/
def HasConvexDimAtMost (k : ℕ) (c : ClosureOperator (Set α)) : Prop :=
  Set.HasConvexDimAtMost k c.closedSetFamily

/-- Definitional equality for `ClosureOperator.HasConvexDimAtMost`. -/
theorem hasConvexDimAtMost_def (k : ℕ) (c : ClosureOperator (Set α)) :
    c.HasConvexDimAtMost k = Set.HasConvexDimAtMost k c.closedSetFamily :=
  rfl

/-- The *convex dimension* of a closure operator `c : ClosureOperator (Set α)` (Edelman and
Jamison, 1985), defined as `Set.convexDim c.closedSetFamily`. -/
noncomputable def convexDim (c : ClosureOperator (Set α)) : ℕ :=
  Set.convexDim c.closedSetFamily

/-- Definitional equality for `ClosureOperator.convexDim`. -/
theorem convexDim_def (c : ClosureOperator (Set α)) :
    c.convexDim = Set.convexDim c.closedSetFamily :=
  rfl

/-- Characterization of `ClosureOperator.HasConvexDimAtMost k c` on a finite ground type `α` via
`k` linear orders `L : Fin k → LinearOrder α` whose lower-set hulls intersect to `c`:
`c Y = ⋂ i, {x : α | ∃ y ∈ Y, x ≤_{L i} y}` for every `Y : Set α`. -/
theorem hasConvexDimAtMost_iff_exists_linearOrder [Finite α] (c : ClosureOperator (Set α))
    {k : ℕ} :
    c.HasConvexDimAtMost k ↔
      ∃ L : Fin k → LinearOrder α,
        ∀ Y : Set α, c Y = ⋂ i, {x : α | ∃ y ∈ Y, @LE.le α (L i).toLE x y} := by
  constructor
  · rintro ⟨M, hM, hEq⟩
    let L (i : Fin k) : LinearOrder α :=
      (Set.linearOrderEquivMonotoneConvexGeometry α).symm ⟨M i, hM i⟩
    have hML : ∀ i, M i = Set.linearOrderLowerSetFamily (L i) := fun i ↦
      (Set.coe_linearOrderLowerSetFamily_symm ⟨M i, hM i⟩).symm
    refine ⟨L, fun Y ↦ ?_⟩
    rw [← c.convexityHull_closedSetFamily, hEq,
      Set.convexityHull_closureJoinFam (fun i ↦ (hM i).isMonotoneClosureSpace.1)]
    refine iInter_congr fun i ↦ ?_
    rw [hML i, Set.convexityHull_linearOrderLowerSetFamily]
  · rintro ⟨L, hL⟩
    refine ⟨fun i ↦ Set.linearOrderLowerSetFamily (L i),
      fun i ↦ Set.isMonotoneConvexGeometry_linearOrderLowerSetFamily (L i), ?_⟩
    have hc_eq : c =
        (Set.isClosureSpace_closureJoinFam fun i ↦
          (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (L i)).1).closureOperator := by
      ext Y x
      rw [hL Y, Set.IsClosureSpace.coe_closureOperator,
        Set.convexityHull_closureJoinFam fun i ↦
          (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (L i)).1]
      simp only [Set.convexityHull_linearOrderLowerSetFamily]
    rw [hc_eq, closedSetFamily_closureOperator]

/-- Every finite convex geometry `c : ClosureOperator (Set α)` attains its convex dimension. -/
theorem IsConvexGeometry.hasConvexDimAtMost_convexDim [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) : c.HasConvexDimAtMost c.convexDim :=
  ((c.isConvexGeometry_iff_isConvexGeometryFamily).mp hc).hasConvexDimAtMost_convexDim

/-- On a finite ground type `α`, `c.convexDim ≤ k ↔ c.HasConvexDimAtMost k` for every convex
geometry `c`. -/
@[simp]
theorem IsConvexGeometry.convexDim_le_iff [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) {k : ℕ} :
    c.convexDim ≤ k ↔ c.HasConvexDimAtMost k :=
  ((c.isConvexGeometry_iff_isConvexGeometryFamily).mp hc).convexDim_le_iff

/-- On a nonempty finite ground type `α`, every convex geometry `c` has `1 ≤ c.convexDim`. -/
theorem IsConvexGeometry.one_le_convexDim [Finite α] [Nonempty α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) : 1 ≤ c.convexDim :=
  ((c.isConvexGeometry_iff_isConvexGeometryFamily).mp hc).one_le_convexDim

/-- For any finite convex geometry `c` on `α`, the Dushnik–Miller order dimension of its poset
`{S : c.Closeds // SupIrred S}` of join-irreducible closed sets is bounded above by
`c.convexDim`. -/
theorem IsConvexGeometry.posetDim_supIrred_le_convexDim [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) :
    Order.posetDim {S : c.Closeds // SupIrred S} ≤ c.convexDim := by
  classical
  cases nonempty_fintype α
  obtain ⟨L, hL⟩ :=
    (c.hasConvexDimAtMost_iff_exists_linearOrder).mp hc.hasConvexDimAtMost_convexDim
  let e := hc.equivSupIrredCloseds
  let leP (x y : α) : Prop := c.toCloseds {x} ≤ c.toCloseds {y}
  let posetα : PartialOrder α :=
    { le := leP
      lt := fun x y ↦ leP x y ∧ ¬ leP y x
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun x y hxy hyx ↦
        hc.toCloseds_singleton_injective (le_antisymm hxy hyx) }
  let iso : @OrderIso α {S : c.Closeds // SupIrred S} posetα.toLE _ :=
    @OrderIso.ofRelIsoLT α {S : c.Closeds // SupIrred S} posetα _
      { toEquiv := e
        map_rel_iff' := @fun x y ↦ by
          change (e x < e y) ↔ (leP x y ∧ ¬ leP y x)
          rw [lt_iff_le_not_ge]
          rfl }
  have hrealα : @Order.IsRealizer α posetα.toLE (Fin c.convexDim)
      (fun i x y ↦ @LE.le α (L i).toLE x y) := by
    refine @Order.IsRealizer.of_forall_isLinearOrder α posetα.toLE (Fin c.convexDim)
      (fun i x y ↦ @LE.le α (L i).toLE x y)
      (fun i ↦
        { refl := (L i).le_refl
          trans := (L i).le_trans
          antisymm := (L i).le_antisymm
          total := (L i).le_total })
      (fun x y ↦ ?_)
    change (c.toCloseds {x} ≤ c.toCloseds {y}) ↔ ∀ i, @LE.le α (L i).toLE x y
    rw [c.toCloseds_singleton_le_iff, hL {y}]
    simp
  rw [Order.posetDim_le_iff_exists_isRealizer]
  exact (@OrderIso.exists_isRealizer_iff α {S : c.Closeds // SupIrred S}
    posetα.toLE _ (Fin c.convexDim) iso).mp ⟨_, hrealα⟩

/-- Extended `ℕ∞` form of `ClosureOperator.IsConvexGeometry.posetDim_supIrred_le_convexDim`. -/
theorem IsConvexGeometry.orderDim_supIrred_le_convexDim [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) :
    Order.orderDim {S : c.Closeds // SupIrred S} ≤ c.convexDim := by
  rw [← Order.coe_posetDim_eq_orderDim {S : c.Closeds // SupIrred S}]
  exact Nat.cast_le.mpr hc.posetDim_supIrred_le_convexDim

end ClosureConvexDim

end ClosureOperator
