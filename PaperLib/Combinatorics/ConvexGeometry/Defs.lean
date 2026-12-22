module

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import Mathlib.Order.Birkhoff
public import Mathlib.Order.Closure
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# Closure Spaces, Anti-Exchange Duality, Join-Irreducibles, and Down-Set Geometries

This module develops the duality between closure operators on `Set α` and closure spaces on `α`,
equivalent characterizations of finite convex geometries (`ClosureOperator.IsConvexGeometry`,
`Set.IsConvexGeometryFamily`, and one-point upward extensions `Set.HasUpwardExtension`), the
complete lattice structure on `c.Closeds` (`ClosureOperator.instCompleteLatticeCloseds`), the
canonical bijection `x ↦ c.toCloseds {x}` onto join-irreducible closed sets
`{S : c.Closeds // SupIrred S}`, and the down-set convex geometry of a partially ordered set.

## Main declarations

- **Closure spaces & finite duality**: `Set.IsClosureSpace`, `Set.isClosureSpace_def`,
  `Set.isClosureSpace_iff`, `ClosureOperator.closedSetFamily`,
  `ClosureOperator.isClosureSpace_closedSetFamily`,
  `ClosureOperator.convexityHull_closedSetFamily`, `Set.IsClosureSpace.closureOperator`,
  `ClosureOperator.equivClosureSpace`, `ClosureOperator.instCompleteLatticeCloseds`.
- **Equivalent convex geometry axioms**: `ClosureOperator.IsConvexGeometry`,
  `Set.HasUpwardExtension`, `ClosureOperator.isConvexGeometry_iff_isConvexGeometryFamily`,
  `Set.isConvexGeometryFamily_iff_hasUpwardExtension`,
  `ClosureOperator.isConvexGeometry_iff_hasUpwardExtension`.
- **Join-irreducible closed sets**:
  `ClosureOperator.IsConvexGeometry.supIrred_toCloseds_singleton`,
  `ClosureOperator.IsConvexGeometry.toCloseds_singleton_injective`,
  `ClosureOperator.IsConvexGeometry.equivSupIrredCloseds`.
- **Down-set convex geometries**: `Order.downClosure`, `Order.isClosed_downClosure_iff`,
  `Order.isConvexGeometry_downClosure`, `Order.downClosureClosedsOrderIsoLowerSet`,
  `Order.downClosureSupIrredOrderIso`.

## References

* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set

namespace Set

section ClosureSpace

variable {α : Type*} {F : Set (Set α)}

/-- A family `F : Set (Set α)` of subsets of `α` is a *closure space* on `α` if `Set.univ ∈ F`
and `F` is closed under binary intersections (`Y ∈ F → Z ∈ F → Y ∩ Z ∈ F`). -/
def IsClosureSpace (F : Set (Set α)) : Prop :=
  Set.univ ∈ F ∧ ∀ ⦃Y Z : Set α⦄, Y ∈ F → Z ∈ F → Y ∩ Z ∈ F

/-- Definitional equality for `Set.IsClosureSpace`. -/
theorem isClosureSpace_def (F : Set (Set α)) :
    IsClosureSpace F = (Set.univ ∈ F ∧ ∀ ⦃Y Z : Set α⦄, Y ∈ F → Z ∈ F → Y ∩ Z ∈ F) :=
  rfl

/-- Logical characterization of `Set.IsClosureSpace`. -/
@[grind =]
theorem isClosureSpace_iff :
    IsClosureSpace F ↔ Set.univ ∈ F ∧ ∀ ⦃Y Z : Set α⦄, Y ∈ F → Z ∈ F → Y ∩ Z ∈ F :=
  Iff.rfl

/-- `Set.univ` belongs to every closure space. -/
theorem IsClosureSpace.univ_mem (hF : IsClosureSpace F) : Set.univ ∈ F :=
  hF.1

/-- Binary intersection stability of a closure space. -/
theorem IsClosureSpace.inter_mem (hF : IsClosureSpace F) {Y Z : Set α} (hY : Y ∈ F)
    (hZ : Z ∈ F) : Y ∩ Z ∈ F :=
  hF.2 hY hZ

/-- On a finite ground type `α`, a closure space `F` is closed under arbitrary set intersections
`⋂₀ D`. -/
theorem IsClosureSpace.sInter_mem [Finite α] (hF : IsClosureSpace F) ⦃D : Set (Set α)⦄
    (hDF : D ⊆ F) : ⋂₀ D ∈ F :=
  Set.Finite.induction_on_subset (motive := fun E _ ↦ ⋂₀ E ∈ F) D D.toFinite
    (by simpa using hF.univ_mem) fun haD _ _ ih ↦ by
      rw [sInter_insert]
      exact hF.inter_mem (hDF haD) ih

/-- On a finite ground type `α`, `Set.convexityHull F Y ∈ F` for every closure space `F` and
every `Y : Set α`. -/
theorem IsClosureSpace.convexityHull_mem [Finite α] (hF : IsClosureSpace F) (Y : Set α) :
    convexityHull F Y ∈ F :=
  convexityHull_mem_of_sInter hF.sInter_mem Y

/-- Bundled `ClosureOperator (Set α)` associated to a closure space `F` on a finite type `α`,
acting by `Y ↦ Set.convexityHull F Y = ⋂₀ {Z ∈ F | Y ⊆ Z}`. -/
def IsClosureSpace.closureOperator [Finite α] (hF : IsClosureSpace F) : ClosureOperator (Set α) :=
  ClosureOperator.ofPred (convexityHull F) (· ∈ F) (subset_convexityHull F) hF.convexityHull_mem
    fun _ _ ↦ convexityHull_min

@[simp]
theorem IsClosureSpace.coe_closureOperator [Finite α] (hF : IsClosureSpace F) :
    ⇑hF.closureOperator = convexityHull F :=
  rfl

@[simp]
theorem IsClosureSpace.isClosed_closureOperator_iff [Finite α] (hF : IsClosureSpace F)
    {Y : Set α} : hF.closureOperator.IsClosed Y ↔ Y ∈ F :=
  Iff.rfl

/-- The *one-point upward extension property* for a family `F : Set (Set α)`: `∅ ∈ F` and every
proper member `Y ∈ F` (`Y ≠ Set.univ`) admits `a ∉ Y` such that `insert a Y ∈ F`. -/
def HasUpwardExtension (F : Set (Set α)) : Prop :=
  ∅ ∈ F ∧ ∀ ⦃Y : Set α⦄, Y ∈ F → Y ≠ Set.univ → ∃ a ∉ Y, insert a Y ∈ F

/-- Definitional equality for `Set.HasUpwardExtension`. -/
theorem hasUpwardExtension_def (F : Set (Set α)) :
    HasUpwardExtension F =
      (∅ ∈ F ∧ ∀ ⦃Y : Set α⦄, Y ∈ F → Y ≠ Set.univ → ∃ a ∉ Y, insert a Y ∈ F) :=
  rfl

/-- Logical characterization of `Set.HasUpwardExtension`. -/
@[grind =]
theorem hasUpwardExtension_iff :
    HasUpwardExtension F ↔
      ∅ ∈ F ∧ ∀ ⦃Y : Set α⦄, Y ∈ F → Y ≠ Set.univ → ∃ a ∉ Y, insert a Y ∈ F :=
  Iff.rfl

/-- Equivalence on a finite ground type `α` between Minkowski–Krein–Milman convex geometries
(`Set.IsConvexGeometryFamily F`) and closure spaces satisfying the one-point upward extension
property (`Set.HasUpwardExtension F`). -/
theorem isConvexGeometryFamily_iff_hasUpwardExtension [Finite α] (hF : IsClosureSpace F) :
    IsConvexGeometryFamily F ↔ HasUpwardExtension F := by
  classical
  constructor
  · intro hCG
    have hCF : IsConvexityFamily F := hCG.isConvexityFamily
    have hAE : HasAntiExchange F := hCG.hasAntiExchange
    refine ⟨hCF.empty_mem, fun Y hY hYne ↦ ?_⟩
    let U : Set (Set α) := {Z ∈ F | Y ⊂ Z}
    have hUne : U.Nonempty :=
      ⟨Set.univ, hF.univ_mem, ssubset_iff_subset_ne.mpr ⟨subset_univ Y, hYne⟩⟩
    obtain ⟨M, ⟨hMF, hYM⟩, hMmin⟩ := U.toFinite.exists_minimal hUne
    obtain ⟨a, haM, haY⟩ : ∃ a, a ∈ M ∧ a ∉ Y := exists_of_ssubset hYM
    refine ⟨a, haY, ?_⟩
    have haHull_sub : convexityHull F (insert a Y) ⊆ M :=
      convexityHull_min (insert_subset haM hYM.subset) hMF
    have haHull_mem : convexityHull F (insert a Y) ∈ U :=
      ⟨hF.convexityHull_mem _, ssubset_of_subset_not_subset
        ((subset_insert a Y).trans (subset_convexityHull F _))
        fun hsub ↦ haY (hsub (subset_convexityHull F _ (mem_insert a Y)))⟩
    have haHull_eq : convexityHull F (insert a Y) = M :=
      subset_antisymm haHull_sub (hMmin haHull_mem haHull_sub)
    suffices hMeq : insert a Y = M by
      rw [hMeq]
      exact hMF
    refine subset_antisymm (insert_subset haM hYM.subset) fun b hbM ↦ ?_
    by_cases hbY : b ∈ Y
    · exact mem_insert_of_mem a hbY
    · by_cases hba : b = a
      · exact hba ▸ mem_insert a Y
      · exfalso
        have hbHull_sub : convexityHull F (insert b Y) ⊆ M :=
          convexityHull_min (insert_subset hbM hYM.subset) hMF
        have hbHull_mem : convexityHull F (insert b Y) ∈ U :=
          ⟨hF.convexityHull_mem _, ssubset_of_subset_not_subset
            ((subset_insert b Y).trans (subset_convexityHull F _))
            fun hsub ↦ hbY (hsub (subset_convexityHull F _ (mem_insert b Y)))⟩
        have hbHull_eq : convexityHull F (insert b Y) = M :=
          subset_antisymm hbHull_sub (hMmin hbHull_mem hbHull_sub)
        have hb_in_a : b ∈ convexityHull F (insert a Y) := haHull_eq.symm ▸ hbM
        have ha_in_b : a ∈ convexityHull F (insert b Y) := hbHull_eq.symm ▸ haM
        exact hAE hY hbY haY hba hb_in_a ha_in_b
  · rintro ⟨hempty, hup⟩
    have hconv : IsConvexityFamily F :=
      isConvexityFamily_of_finite hempty hF.univ_mem fun _ _ hS hT ↦ hF.inter_mem hS hT
    rw [isConvexGeometryFamily_iff_hasAntiExchange hconv]
    intro Y hY x y hxY hyY hxy hx_in_y hy_in_x
    let V : Set (Set α) := {Z ∈ F | Y ⊆ Z ∧ x ∉ Z ∧ y ∉ Z}
    have hVne : V.Nonempty := ⟨Y, hY, Subset.rfl, hxY, hyY⟩
    obtain ⟨W, ⟨hWF, hYW, hxW, hyW⟩, hWmax⟩ := V.toFinite.exists_maximal hVne
    have hWne : W ≠ Set.univ := fun hEq ↦ hxW (hEq ▸ mem_univ x)
    obtain ⟨a, haW, haWF⟩ := hup hWF hWne
    by_cases hax : a = x
    · subst hax
      have hsub : convexityHull F (insert a Y) ⊆ insert a W :=
        convexityHull_min (insert_subset_insert hYW) haWF
      have hy_mem : y ∈ insert a W := hsub hy_in_x
      rcases mem_insert_iff.mp hy_mem with hyx | hyW'
      · exact hxy hyx.symm
      · exact hyW hyW'
    · by_cases hay : a = y
      · subst hay
        have hsub : convexityHull F (insert a Y) ⊆ insert a W :=
          convexityHull_min (insert_subset_insert hYW) haWF
        have hx_mem : x ∈ insert a W := hsub hx_in_y
        rcases mem_insert_iff.mp hx_mem with hxy' | hxW'
        · exact hxy hxy'
        · exact hxW hxW'
      · have hmemV : insert a W ∈ V :=
          ⟨haWF, hYW.trans (subset_insert a W),
            fun h ↦ (mem_insert_iff.mp h).elim (fun h' ↦ hax h'.symm) hxW,
            fun h ↦ (mem_insert_iff.mp h).elim (fun h' ↦ hay h'.symm) hyW⟩
        have hle : insert a W ⊆ W := hWmax hmemV (subset_insert a W)
        exact haW (hle (mem_insert a W))

end ClosureSpace

end Set

namespace ClosureOperator

section CompleteLatticeCloseds

/-- Complete lattice structure on the closed elements `c.Closeds` of a closure operator `c` on any
complete lattice `L`, lifted along the canonical Galois insertion `c.gi` (`A ⊓ B = A ∩ B` and
`A ⊔ B = c (A ⊔ B)`). -/
instance instCompleteLatticeCloseds {L : Type*} [CompleteLattice L] (c : ClosureOperator L) :
    CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

@[simp]
theorem coe_bot_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L) :
    ((⊥ : c.Closeds) : L) = c ⊥ :=
  rfl

@[simp]
theorem coe_top_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L) :
    ((⊤ : c.Closeds) : L) = ⊤ :=
  rfl

@[simp]
theorem coe_sup_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L)
    (A B : c.Closeds) : ((A ⊔ B : c.Closeds) : L) = c ((A : L) ⊔ (B : L)) :=
  rfl

@[simp]
theorem coe_inf_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L)
    (A B : c.Closeds) : ((A ⊓ B : c.Closeds) : L) = (A : L) ⊓ (B : L) :=
  rfl

end CompleteLatticeCloseds

section ClosureDuality

variable {α : Type*}

/-- The family `{Y : Set α | c Y = Y}` of closed sets of a closure operator `c : ClosureOperator
(Set α)`. -/
def closedSetFamily (c : ClosureOperator (Set α)) : Set (Set α) :=
  {Y : Set α | c Y = Y}

/-- Definitional equality for `ClosureOperator.closedSetFamily`. -/
theorem closedSetFamily_def (c : ClosureOperator (Set α)) :
    c.closedSetFamily = {Y : Set α | c Y = Y} :=
  rfl

@[simp, grind =]
theorem mem_closedSetFamily_iff {c : ClosureOperator (Set α)} {Y : Set α} :
    Y ∈ c.closedSetFamily ↔ c.IsClosed Y :=
  c.isClosed_iff.symm

/-- For every closure operator `c : ClosureOperator (Set α)`, `c.closedSetFamily` is a closure
space on `α`. -/
theorem isClosureSpace_closedSetFamily (c : ClosureOperator (Set α)) :
    Set.IsClosureSpace c.closedSetFamily := by
  refine ⟨?_, fun Y Z hY hZ ↦ ?_⟩
  · rw [mem_closedSetFamily_iff, c.isClosed_iff]
    exact eq_univ_of_univ_subset (c.le_closure Set.univ)
  · rw [mem_closedSetFamily_iff, c.isClosed_iff] at hY hZ ⊢
    exact subset_antisymm
      (subset_inter ((c.monotone inter_subset_left).trans_eq hY)
        ((c.monotone inter_subset_right).trans_eq hZ))
      (c.le_closure (Y ∩ Z))

/-- Every closure operator `c : ClosureOperator (Set α)` is recovered from its closed-set family via
`Set.convexityHull c.closedSetFamily Y = c Y`. -/
@[simp]
theorem convexityHull_closedSetFamily (c : ClosureOperator (Set α)) (Y : Set α) :
    Set.convexityHull c.closedSetFamily Y = c Y := by
  refine subset_antisymm ?_ (fun x hx Z hZ ↦ ?_)
  · exact Set.convexityHull_min (c.le_closure Y)
      (c.mem_closedSetFamily_iff.mpr (c.isClosed_closure Y))
  · exact hZ.1 ▸ c.monotone hZ.2 hx

@[simp]
theorem closedSetFamily_closureOperator [Finite α] {F : Set (Set α)} (hF : Set.IsClosureSpace F) :
    hF.closureOperator.closedSetFamily = F := by
  ext Y
  rw [mem_closedSetFamily_iff, hF.isClosed_closureOperator_iff]

@[simp]
theorem closureOperator_closedSetFamily [Finite α] (c : ClosureOperator (Set α)) :
    c.isClosureSpace_closedSetFamily.closureOperator = c := by
  ext Y x
  simp

/-- Bijective duality between closure operators `ClosureOperator (Set α)` and closure spaces
`{F : Set (Set α) // Set.IsClosureSpace F}` on a finite ground type `α`. -/
def equivClosureSpace (α : Type*) [Finite α] :
    ClosureOperator (Set α) ≃ {F : Set (Set α) // Set.IsClosureSpace F} where
  toFun c := ⟨c.closedSetFamily, c.isClosureSpace_closedSetFamily⟩
  invFun F := F.property.closureOperator
  left_inv c := c.closureOperator_closedSetFamily
  right_inv F := Subtype.ext (closedSetFamily_closureOperator F.property)

@[simp]
theorem coe_equivClosureSpace_apply [Finite α] (c : ClosureOperator (Set α)) :
    ((equivClosureSpace α c : {F : Set (Set α) // Set.IsClosureSpace F}) : Set (Set α)) =
      c.closedSetFamily :=
  rfl

@[simp]
theorem equivClosureSpace_symm_apply [Finite α] (F : {F : Set (Set α) // Set.IsClosureSpace F}) :
    (equivClosureSpace α).symm F = F.property.closureOperator :=
  rfl

end ClosureDuality

/-! ### Anti-Exchange Convex Geometry Operators and Join-Irreducibles -/

section ConvexGeometry

variable {α : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` is a *convex geometry* (anti-exchange closure
operator) if `c ∅ = ∅` and for every closed set `Y` and distinct elements `x, y ∉ Y`,
`x ∈ c (insert y Y)` implies `y ∉ c (insert x Y)`. -/
def IsConvexGeometry (c : ClosureOperator (Set α)) : Prop :=
  c ∅ = ∅ ∧ ∀ ⦃Y : Set α⦄, c.IsClosed Y → ∀ ⦃x y : α⦄, x ∉ Y → y ∉ Y → x ≠ y →
    x ∈ c (insert y Y) → y ∉ c (insert x Y)

/-- Definitional equality for `ClosureOperator.IsConvexGeometry`. -/
theorem isConvexGeometry_def (c : ClosureOperator (Set α)) :
    c.IsConvexGeometry =
      (c ∅ = ∅ ∧ ∀ ⦃Y : Set α⦄, c.IsClosed Y → ∀ ⦃x y : α⦄, x ∉ Y → y ∉ Y → x ≠ y →
        x ∈ c (insert y Y) → y ∉ c (insert x Y)) :=
  rfl

/-- Logical characterization of `ClosureOperator.IsConvexGeometry`. -/
@[grind =]
theorem isConvexGeometry_iff {c : ClosureOperator (Set α)} :
    c.IsConvexGeometry ↔
      c ∅ = ∅ ∧ ∀ ⦃Y : Set α⦄, c.IsClosed Y → ∀ ⦃x y : α⦄, x ∉ Y → y ∉ Y → x ≠ y →
        x ∈ c (insert y Y) → y ∉ c (insert x Y) :=
  Iff.rfl

/-- In a convex geometry closure operator, `c ∅ = ∅`. -/
theorem IsConvexGeometry.closure_empty {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) :
    c ∅ = ∅ :=
  hc.1

/-- Anti-exchange axiom for a convex geometry closure operator. -/
theorem IsConvexGeometry.antiExchange {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry)
    {Y : Set α} (hY : c.IsClosed Y) {x y : α} (hx : x ∉ Y) (hy : y ∉ Y) (hxy : x ≠ y)
    (hx_in : x ∈ c (insert y Y)) : y ∉ c (insert x Y) :=
  hc.2 hY hx hy hxy hx_in

/-- On a finite ground type `α`, `c.IsConvexGeometry` holds if and only if `c.closedSetFamily` is a
Minkowski–Krein–Milman convex geometry (`Set.IsConvexGeometryFamily`). -/
theorem isConvexGeometry_iff_isConvexGeometryFamily [Finite α] (c : ClosureOperator (Set α)) :
    c.IsConvexGeometry ↔ Set.IsConvexGeometryFamily c.closedSetFamily := by
  constructor
  · intro hc
    have hempty : ∅ ∈ c.closedSetFamily := hc.closure_empty
    have hconv : Set.IsConvexityFamily c.closedSetFamily :=
      Set.isConvexityFamily_of_finite hempty c.isClosureSpace_closedSetFamily.univ_mem
        fun _ _ hS hT ↦ c.isClosureSpace_closedSetFamily.inter_mem hS hT
    rw [Set.isConvexGeometryFamily_iff_hasAntiExchange hconv]
    intro Y hY x y hx hy hxy hx_in hy_in
    rw [c.convexityHull_closedSetFamily] at hx_in hy_in
    exact hc.antiExchange (c.mem_closedSetFamily_iff.mp hY) hx hy hxy hx_in hy_in
  · intro hCG
    have hAE := hCG.hasAntiExchange
    refine ⟨hCG.isConvexityFamily.empty_mem, fun Y hY x y hx hy hxy hx_in hy_in ↦ ?_⟩
    rw [← c.convexityHull_closedSetFamily] at hx_in hy_in
    exact hAE (c.mem_closedSetFamily_iff.mpr hY) hx hy hxy hx_in hy_in

/-- On a finite ground type `α`, `c.IsConvexGeometry` holds if and only if `c.closedSetFamily`
satisfies the one-point upward extension property (`Set.HasUpwardExtension`). -/
theorem isConvexGeometry_iff_hasUpwardExtension [Finite α] (c : ClosureOperator (Set α)) :
    c.IsConvexGeometry ↔ Set.HasUpwardExtension c.closedSetFamily :=
  (c.isConvexGeometry_iff_isConvexGeometryFamily).trans
    (Set.isConvexGeometryFamily_iff_hasUpwardExtension c.isClosureSpace_closedSetFamily)

/-- In a finite convex geometry `c`, `c {x} \ {x}` is closed for every `x : α`. -/
theorem IsConvexGeometry.isClosed_closure_singleton_sdiff [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) (x : α) : c.IsClosed (c {x} \ {x}) := by
  have hCG : Set.IsConvexGeometryFamily c.closedSetFamily :=
    (c.isConvexGeometry_iff_isConvexGeometryFamily).mp hc
  have hx_mem : x ∈ c {x} := c.le_closure {x} (mem_singleton x)
  obtain ⟨u, hu⟩ :=
    hCG.convexityExt_nonempty (c.mem_closedSetFamily_iff.mpr (c.isClosed_closure {x})) ⟨x, hx_mem⟩
  have husub : u ∈ ({x} : Set α) := by
    have hsub := Set.convexityExt_convexityHull_subset c.closedSetFamily {x}
    rw [c.convexityHull_closedSetFamily] at hsub
    exact hsub hu
  rw [mem_singleton_iff] at husub
  subst husub
  exact c.mem_closedSetFamily_iff.mp hu.2

/-- In a finite convex geometry `c`, every singleton closure `c.toCloseds {x}` is join-irreducible
(`SupIrred`) in the lattice `c.Closeds`. -/
theorem IsConvexGeometry.supIrred_toCloseds_singleton [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) (x : α) : SupIrred (c.toCloseds {x}) := by
  rw [SupIrred, isMin_iff_eq_bot]
  refine ⟨fun hbot ↦ ?_, fun A B hsup ↦ ?_⟩
  · have hbot_coe : (c.toCloseds {x} : Set α) = (⊥ : c.Closeds) := congrArg Subtype.val hbot
    have hx_mem : x ∈ (c.toCloseds {x} : Set α) := c.le_closure {x} (mem_singleton x)
    have hbot_eq : ((⊥ : c.Closeds) : Set α) = ∅ := hc.closure_empty
    rw [hbot_coe, hbot_eq] at hx_mem
    exact notMem_empty x hx_mem
  · by_contra! hne
    rcases hne with ⟨hneA, hneB⟩
    have hAle : A ≤ c.toCloseds {x} := hsup ▸ le_sup_left
    have hBle : B ≤ c.toCloseds {x} := hsup ▸ le_sup_right
    have hxA : x ∉ (A : Set α) := by
      intro hxA
      apply hneA
      apply le_antisymm hAle
      change c {x} ⊆ A.val
      exact (c.monotone (singleton_subset_iff.mpr hxA)).trans_eq A.property.closure_eq
    have hxB : x ∉ (B : Set α) := by
      intro hxB
      apply hneB
      apply le_antisymm hBle
      change c {x} ⊆ B.val
      exact (c.monotone (singleton_subset_iff.mpr hxB)).trans_eq B.property.closure_eq
    let K : c.Closeds := ⟨c {x} \ {x}, hc.isClosed_closure_singleton_sdiff x⟩
    have hAK : A ≤ K := fun z hz ↦ ⟨hAle hz, fun hzx ↦ hxA (hzx ▸ hz)⟩
    have hBK : B ≤ K := fun z hz ↦ ⟨hBle hz, fun hzx ↦ hxB (hzx ▸ hz)⟩
    have hsupK : c.toCloseds {x} ≤ K := hsup ▸ sup_le hAK hBK
    exact (hsupK (c.le_closure {x} (mem_singleton x))).2 rfl

/-- In a convex geometry `c` (on any type `α`), the singleton closure map `x ↦ c.toCloseds {x}` is
injective (`x = y` whenever `c {x} = c {y}`). -/
theorem IsConvexGeometry.toCloseds_singleton_injective {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) : Injective (fun x : α ↦ c.toCloseds {x}) := by
  intro x y hEq
  by_contra hxy
  have hval : c {x} = c {y} := congrArg Subtype.val hEq
  have hcl_empty : c.IsClosed (∅ : Set α) := c.isClosed_iff.mpr hc.closure_empty
  have hx_in_y : x ∈ c (insert y ∅) := by
    rw [insert_empty_eq, ← hval]
    exact c.le_closure {x} (mem_singleton x)
  have hy_in_x : y ∈ c (insert x ∅) := by
    rw [insert_empty_eq, hval]
    exact c.le_closure {y} (mem_singleton y)
  exact hc.antiExchange hcl_empty (notMem_empty x) (notMem_empty y) hxy hx_in_y hy_in_x

/-- For any closure operator `c : ClosureOperator (Set α)` on a finite ground type `α`, every
join-irreducible closed set `S : c.Closeds` has the form `c.toCloseds {x}` for some `x ∈ S`. -/
theorem exists_eq_toCloseds_singleton_of_supIrred [Finite α] (c : ClosureOperator (Set α))
    {S : c.Closeds} (hS : SupIrred S) :
    ∃ x : α, c.toCloseds {x} = S := by
  classical
  cases nonempty_fintype α
  let B : Finset α := S.val.toFinset
  have hsup_eq : B.sup (fun x ↦ c.toCloseds {x}) = S := by
    apply le_antisymm
    · refine Finset.sup_le fun x hx ↦ ?_
      rw [Set.mem_toFinset] at hx
      change c {x} ⊆ S.val
      exact (c.monotone (singleton_subset_iff.mpr hx)).trans_eq S.property.closure_eq
    · intro x hx
      have hxB : x ∈ B := Set.mem_toFinset.mpr hx
      have hle : c.toCloseds {x} ≤ B.sup (fun u ↦ c.toCloseds {u}) :=
        Finset.le_sup (f := fun u ↦ c.toCloseds {u}) hxB
      exact hle (c.le_closure {x} (mem_singleton x))
  obtain ⟨x, _, hxEq⟩ := hS.finset_sup_eq hsup_eq
  exact ⟨x, hxEq⟩

/-- **Join-irreducible singleton bijection** (Adaricheva and Nation, 2016): in a finite convex
geometry `c`, the map `x ↦ c.toCloseds {x}` is a bijection between the ground set `α` and the
subtype `{S : c.Closeds // SupIrred S}` of join-irreducible closed sets. -/
noncomputable def IsConvexGeometry.equivSupIrredCloseds [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) : α ≃ {S : c.Closeds // SupIrred S} :=
  Equiv.ofBijective
    (fun x ↦ ⟨c.toCloseds {x}, hc.supIrred_toCloseds_singleton x⟩)
    ⟨fun x y h ↦ hc.toCloseds_singleton_injective (congrArg Subtype.val h),
      fun ⟨S, hS⟩ ↦ by
        obtain ⟨x, hx⟩ := c.exists_eq_toCloseds_singleton_of_supIrred hS
        exact ⟨x, Subtype.ext hx⟩⟩

@[simp]
theorem IsConvexGeometry.coe_equivSupIrredCloseds_apply [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) (x : α) :
    ((IsConvexGeometry.equivSupIrredCloseds hc x : {S : c.Closeds // SupIrred S}) : c.Closeds) =
      c.toCloseds {x} :=
  rfl

/-- Characterization of the order on join-irreducible closed sets via singleton closures:
`c.toCloseds {x} ≤ c.toCloseds {y} ↔ x ∈ c {y}`. -/
@[simp]
theorem toCloseds_singleton_le_iff (c : ClosureOperator (Set α)) {x y : α} :
    c.toCloseds {x} ≤ c.toCloseds {y} ↔ x ∈ c {y} :=
  ⟨fun h ↦ h (c.le_closure {x} (mem_singleton x)),
    fun hx ↦ (c.monotone (singleton_subset_iff.mpr hx)).trans_eq (c.idempotent {y})⟩

end ConvexGeometry

end ClosureOperator

namespace Order

/-! ### Down-Set Convex Geometry of a Partially Ordered Set -/

section DownSetConvexGeometry

/-- The *down-set closure operator* on a preordered type `P`, sending `Y : Set P` to the smallest
lower set `{x : P | ∃ y ∈ Y, x ≤ y}` containing `Y`. -/
def downClosure (P : Type*) [Preorder P] : ClosureOperator (Set P) :=
  ClosureOperator.ofPred (fun Y ↦ {x : P | ∃ y ∈ Y, x ≤ y}) IsLowerSet
    (fun _ x hx ↦ ⟨x, hx, le_rfl⟩)
    (fun _ _ _ hab ⟨y, hy, hby⟩ ↦ ⟨y, hy, hab.trans hby⟩)
    (fun _ _ hYZ hZ _ ⟨_, hy, hxy⟩ ↦ hZ hxy (hYZ hy))

@[simp]
theorem downClosure_apply {P : Type*} [Preorder P] (Y : Set P) :
    downClosure P Y = {x : P | ∃ y ∈ Y, x ≤ y} :=
  rfl

@[simp]
theorem mem_downClosure_iff {P : Type*} [Preorder P] {Y : Set P} {x : P} :
    x ∈ downClosure P Y ↔ ∃ y ∈ Y, x ≤ y :=
  Iff.rfl

@[simp]
theorem isClosed_downClosure_iff {P : Type*} [Preorder P] {Y : Set P} :
    (downClosure P).IsClosed Y ↔ IsLowerSet Y :=
  Iff.rfl

/-- The down-set closure of a singleton `{x}` equals `Set.Iic x`. -/
theorem downClosure_singleton {P : Type*} [Preorder P] (x : P) :
    downClosure P {x} = Set.Iic x := by
  ext y
  simp

/-- For every partially ordered set `P`, `Order.downClosure P` is an anti-exchange convex geometry
operator on `Set P`. -/
theorem isConvexGeometry_downClosure (P : Type*) [PartialOrder P] :
    (downClosure P).IsConvexGeometry := by
  refine ⟨by ext x; simp, fun Y hY x y hxY hyY hxy hx_in hy_in ↦ ?_⟩
  rw [isClosed_downClosure_iff] at hY
  rw [mem_downClosure_iff] at hx_in hy_in
  rcases hx_in with ⟨u, hu, hxu⟩
  rcases hy_in with ⟨v, hv, hyv⟩
  have hxy_le : x ≤ y := by
    rcases mem_insert_iff.mp hu with rfl | huY
    · exact hxu
    · exact False.elim (hxY (hY hxu huY))
  have hyx_le : y ≤ x := by
    rcases mem_insert_iff.mp hv with rfl | hvY
    · exact hyv
    · exact False.elim (hyY (hY hyv hvY))
  exact hxy (le_antisymm hxy_le hyx_le)

/-- Order isomorphism between `(Order.downClosure P).Closeds` and `LowerSet P`. -/
def downClosureClosedsOrderIsoLowerSet (P : Type*) [Preorder P] :
    (downClosure P).Closeds ≃o LowerSet P where
  toFun S := ⟨S.val, (isClosed_downClosure_iff (P := P)).mp S.property⟩
  invFun L := ⟨L.carrier, (isClosed_downClosure_iff (P := P)).mpr L.lower'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_downClosureClosedsOrderIsoLowerSet_apply {P : Type*} [Preorder P]
    (S : (downClosure P).Closeds) :
    ((downClosureClosedsOrderIsoLowerSet P S : LowerSet P) : Set P) = S.val :=
  rfl

/-- On any finite partially ordered set `P`, the map `x ↦ (downClosure P).toCloseds {x}` (`= Iic x`)
is an order isomorphism `P ≃o {S : (downClosure P).Closeds // SupIrred S}`. -/
noncomputable def downClosureSupIrredOrderIso (P : Type*) [PartialOrder P] [Finite P] :
    P ≃o {S : (downClosure P).Closeds // SupIrred S} :=
  OrderIso.ofRelIsoLT
    { toEquiv := (isConvexGeometry_downClosure P).equivSupIrredCloseds
      map_rel_iff' := @fun x y ↦ by
        have hle : ∀ a b : P,
            (isConvexGeometry_downClosure P).equivSupIrredCloseds a ≤
              (isConvexGeometry_downClosure P).equivSupIrredCloseds b ↔ a ≤ b := by
          intro a b
          change (downClosure P).toCloseds {a} ≤ (downClosure P).toCloseds {b} ↔ a ≤ b
          rw [ClosureOperator.toCloseds_singleton_le_iff, downClosure_singleton, mem_Iic]
        rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle x y, hle y x] }

@[simp]
theorem coe_downClosureSupIrredOrderIso_apply {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    ((downClosureSupIrredOrderIso P x : {S : (downClosure P).Closeds // SupIrred S}) :
      (downClosure P).Closeds) = (downClosure P).toCloseds {x} :=
  rfl

end DownSetConvexGeometry

end Order
