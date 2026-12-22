module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.Atoms
public import Mathlib.Order.LatticeIntervals
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases

/-!
# Intermediate Elements, Extremal Layers, and Finite Bitmask Posets

For a partial order `α` and endpoints `a, b : α`, this module develops proper, maximal, and
minimal intermediate elements (`a < x < b`), covering and `IsCoatom`/`IsAtom` bridges (`Set.Icc`,
`BoundedOrder`, `Subgroup G`), `OrderIso` and interval anti-isomorphism equivalences (`Nat.card`
invariance), an obstruction to least upper bounds from two distinct minimal upper bounds, and the
decidable finite poset/lattice constructor `Order.BitPoset` on `Fin n`.

## Main declarations

- Predicates & sets: `Order.IsProperIntermediate`, `Order.IsMaximalIntermediate`,
  `Order.IsMinimalIntermediate`, `Order.properIntermediateSet`, `Order.maximalIntermediateSet`,
  `Order.minimalIntermediateSet`, with `_def`, `_iff`, `mem_*`, `Set.Ioo`, and `CovBy` APIs.
- Duality & atom/coatom bridges: `Order.isMaximalIntermediate_toDual_iff`,
  `Order.isMinimalIntermediate_toDual_iff`, `Order.isMaximalIntermediate_of_dual`,
  `Order.isMinimalIntermediate_of_dual`, `Order.isMaximalIntermediate_top_iff_isCoatom`,
  `Order.isMinimalIntermediate_bot_iff_isAtom`, `Order.isMaximalIntermediate_bot_top_iff_isCoatom`,
  `Order.isMinimalIntermediate_bot_top_iff_isAtom`, `Order.isMaximalIntermediate_iff_isCoatom_Icc`,
  `Order.isMinimalIntermediate_iff_isAtom_Icc`, `Order.subgroup_isMaximalIntermediate_top_iff`.
- Isomorphism & anti-isomorphism transport: `Order.properIntermediateEquiv`,
  `Order.maximalIntermediateEquiv`, `Order.minimalIntermediateEquiv`,
  `Order.maximalIntermediateEquivMinimalOfDualIso`,
  `Order.minimalIntermediateEquivMaximalOfDualIso`, `Order.properIntermediateEquivOfDualIsoIcc`,
  `Order.maximalIntermediateEquivMinimal`, `Order.minimalIntermediateEquivMaximal`,
  `Order.natCard_maximalIntermediateSet_eq_minimal`,
  `Order.natCard_minimalIntermediateSet_eq_maximal`.
- Non-lattice obstruction: `Order.incomparable_of_two_minimal_ub`,
  `Order.not_exists_isLUB_of_two_minimal_ub`, `Order.not_exists_isLUB_of_minimal_ub_not_le`,
  `Order.ne_toPartialOrder_of_two_minimal_ub`, `Order.not_exists_isGLB_of_two_maximal_lb`.
- Finite bitmask posets: `Order.BitPoset`, `Order.BitPoset.relOfMask`, `Order.BitPoset.equivFin`,
  `Order.BitPoset.partialOrder`, `Order.BitPoset.boundedOrder`, `Order.BitPoset.lattice`,
  `Order.BitPoset.decidableLE`, `Order.BitPoset.covers`,
  `Order.BitPoset.maximalIntermediateFinset`, `Order.BitPoset.minimalIntermediateFinset`,
  `Order.BitPoset.natCard_maximalIntermediateSet_eq_card_filter`,
  `Order.BitPoset.natCard_minimalIntermediateSet_eq_card_filter`,
  `Order.BitPoset.fintypeCard_maximalIntermediateSet_eq_card_filter`,
  `Order.BitPoset.fintypeCard_minimalIntermediateSet_eq_card_filter`.
- `[Nontrivial]` witnesses on `Set (Fin 2)`, `Fin 3`, `Fin 4`, `Bool`, `BitPoset.diamondRel`,
  and `BitPoset.crownRel`.
-/

@[expose] public section

namespace Order

section Basic

variable {α : Type*} [PartialOrder α] {a b x y : α}

/-- `x` is strictly intermediate between `a` and `b` in a partial order (`a < x ∧ x < b`). -/
def IsProperIntermediate (a b x : α) : Prop := a < x ∧ x < b

/-- Definitional equality for `Order.IsProperIntermediate`. -/
theorem isProperIntermediate_def (a b x : α) : IsProperIntermediate a b x = (a < x ∧ x < b) := rfl

@[simp, grind =] theorem isProperIntermediate_iff : IsProperIntermediate a b x ↔ a < x ∧ x < b :=
  Iff.rfl

/-- Bridge identifying `Order.IsProperIntermediate a b x` with membership in `Set.Ioo a b`. -/
theorem isProperIntermediate_iff_mem_Ioo : IsProperIntermediate a b x ↔ x ∈ Set.Ioo a b := Iff.rfl

/-- A proper intermediate element lies in `Set.Icc a b`. -/
theorem IsProperIntermediate.mem_Icc (h : IsProperIntermediate a b x) : x ∈ Set.Icc a b :=
  ⟨h.1.le, h.2.le⟩

/-- Existence of a proper intermediate element implies `a < b`. -/
theorem IsProperIntermediate.lt_endpoints (h : IsProperIntermediate a b x) : a < b := h.1.trans h.2

/-- `x` is a maximal proper intermediate element between `a` and `b`. -/
def IsMaximalIntermediate (a b x : α) : Prop :=
  IsProperIntermediate a b x ∧ ∀ y : α, IsProperIntermediate a b y → x ≤ y → y = x

/-- Definitional equality for `Order.IsMaximalIntermediate`. -/
theorem isMaximalIntermediate_def (a b x : α) :
    IsMaximalIntermediate a b x =
      (IsProperIntermediate a b x ∧ ∀ y : α, IsProperIntermediate a b y → x ≤ y → y = x) := rfl

@[grind =] theorem isMaximalIntermediate_iff :
    IsMaximalIntermediate a b x ↔ a < x ∧ x < b ∧ ∀ y : α, a < y → y < b → x ≤ y → y = x :=
  ⟨fun ⟨⟨hax, hxb⟩, hmax⟩ ↦ ⟨hax, hxb, fun y hay hyb hxy ↦ hmax y ⟨hay, hyb⟩ hxy⟩,
    fun ⟨hax, hxb, hmax⟩ ↦ ⟨⟨hax, hxb⟩, fun y ⟨hay, hyb⟩ hxy ↦ hmax y hay hyb hxy⟩⟩

/-- A maximal intermediate element lies in `Set.Icc a b`. -/
theorem IsMaximalIntermediate.mem_Icc (h : IsMaximalIntermediate a b x) : x ∈ Set.Icc a b :=
  h.1.mem_Icc

/-- Any proper intermediate `y ≥ x` above a maximal intermediate `x` equals `x`. -/
theorem IsMaximalIntermediate.eq_of_le (h : IsMaximalIntermediate a b x)
    (hy : IsProperIntermediate a b y) (hxy : x ≤ y) : y = x := h.2 y hy hxy

/-- Characterization of maximal intermediate elements by upper-endpoint covering. -/
theorem isMaximalIntermediate_iff_forall_gt :
    IsMaximalIntermediate a b x ↔ a < x ∧ x < b ∧ ∀ y : α, x < y → y ≤ b → y = b := by
  rw [isMaximalIntermediate_iff]
  exact ⟨fun ⟨hax, hxb, hmax⟩ ↦ ⟨hax, hxb, fun y hxy hyb ↦ by_contra fun hne ↦
      hxy.ne' (hmax y (hax.trans hxy) (lt_of_le_of_ne hyb hne) hxy.le)⟩,
    fun ⟨hax, hxb, hcov⟩ ↦ ⟨hax, hxb, fun y _ hyb hxy ↦ by_contra fun hne ↦
      hyb.ne (hcov y (lt_of_le_of_ne hxy (Ne.symm hne)) hyb.le)⟩⟩

/-- Characterization of maximal intermediate elements via Mathlib's covering relation `⋖`. -/
theorem isMaximalIntermediate_iff_covBy : IsMaximalIntermediate a b x ↔ a < x ∧ x ⋖ b := by
  rw [isMaximalIntermediate_iff_forall_gt, covBy_iff_lt_and_eq_or_eq]
  exact ⟨fun ⟨hax, hxb, hcov⟩ ↦ ⟨hax, hxb, fun y hxy hyb ↦
      (eq_or_lt_of_le hxy).imp Eq.symm fun hlt ↦ hcov y hlt hyb⟩,
    fun ⟨hax, hxb, hcov⟩ ↦ ⟨hax, hxb, fun y hxy hyb ↦ (hcov y hxy.le hyb).resolve_left hxy.ne'⟩⟩

/-- `x` is a minimal proper intermediate element between `a` and `b`. -/
def IsMinimalIntermediate (a b x : α) : Prop :=
  IsProperIntermediate a b x ∧ ∀ y : α, IsProperIntermediate a b y → y ≤ x → y = x

/-- Definitional equality for `Order.IsMinimalIntermediate`. -/
theorem isMinimalIntermediate_def (a b x : α) :
    IsMinimalIntermediate a b x =
      (IsProperIntermediate a b x ∧ ∀ y : α, IsProperIntermediate a b y → y ≤ x → y = x) := rfl

@[grind =] theorem isMinimalIntermediate_iff :
    IsMinimalIntermediate a b x ↔ a < x ∧ x < b ∧ ∀ y : α, a < y → y < b → y ≤ x → y = x :=
  ⟨fun ⟨⟨hax, hxb⟩, hmin⟩ ↦ ⟨hax, hxb, fun y hay hyb hyx ↦ hmin y ⟨hay, hyb⟩ hyx⟩,
    fun ⟨hax, hxb, hmin⟩ ↦ ⟨⟨hax, hxb⟩, fun y ⟨hay, hyb⟩ hyx ↦ hmin y hay hyb hyx⟩⟩

/-- A minimal intermediate element lies in `Set.Icc a b`. -/
theorem IsMinimalIntermediate.mem_Icc (h : IsMinimalIntermediate a b x) : x ∈ Set.Icc a b :=
  h.1.mem_Icc

/-- Any proper intermediate `y ≤ x` below a minimal intermediate `x` equals `x`. -/
theorem IsMinimalIntermediate.eq_of_ge (h : IsMinimalIntermediate a b x)
    (hy : IsProperIntermediate a b y) (hyx : y ≤ x) : y = x := h.2 y hy hyx

/-- Maximal intermediate elements in `αᵒᵈ` correspond to minimal intermediate elements in `α`. -/
@[simp, grind =] theorem isMaximalIntermediate_toDual_iff :
    IsMaximalIntermediate (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual x) ↔
      IsMinimalIntermediate a b x := by
  rw [isMaximalIntermediate_iff, isMinimalIntermediate_iff]
  exact ⟨fun ⟨hbx, hxa, hmax⟩ ↦ ⟨hxa, hbx, fun y hay hyb hyx ↦
      congrArg OrderDual.ofDual (hmax (OrderDual.toDual y) hyb hay hyx)⟩,
    fun ⟨hax, hxb, hmin⟩ ↦ ⟨hxb, hax, fun y hby hya hxy ↦
      congrArg OrderDual.toDual (hmin (OrderDual.ofDual y) hya hby hxy)⟩⟩

/-- Minimal intermediate elements in `αᵒᵈ` correspond to maximal intermediate elements in `α`. -/
@[simp, grind =] theorem isMinimalIntermediate_toDual_iff :
    IsMinimalIntermediate (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual x) ↔
      IsMaximalIntermediate a b x := by
  rw [isMinimalIntermediate_iff, isMaximalIntermediate_iff]
  exact ⟨fun ⟨hbx, hxa, hmin⟩ ↦ ⟨hxa, hbx, fun y hay hyb hxy ↦
      congrArg OrderDual.ofDual (hmin (OrderDual.toDual y) hyb hay hxy)⟩,
    fun ⟨hax, hxb, hmax⟩ ↦ ⟨hxb, hax, fun y hby hya hyx ↦
      congrArg OrderDual.toDual (hmax (OrderDual.ofDual y) hya hby hyx)⟩⟩

/-- Transfer from minimal intermediate elements in `α` to maximal intermediate elements in `αᵒᵈ`. -/
theorem isMaximalIntermediate_of_dual (h : IsMinimalIntermediate a b x) :
    IsMaximalIntermediate (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual x) :=
  isMaximalIntermediate_toDual_iff.mpr h

/-- Transfer from maximal intermediate elements in `α` to minimal intermediate elements in `αᵒᵈ`. -/
theorem isMinimalIntermediate_of_dual (h : IsMaximalIntermediate a b x) :
    IsMinimalIntermediate (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual x) :=
  isMinimalIntermediate_toDual_iff.mpr h

@[simp, grind =] theorem isMaximalIntermediate_ofDual_iff {a b x : αᵒᵈ} :
    IsMaximalIntermediate (OrderDual.ofDual b) (OrderDual.ofDual a) (OrderDual.ofDual x) ↔
      IsMinimalIntermediate a b x :=
  (isMinimalIntermediate_toDual_iff (a := OrderDual.ofDual b) (b := OrderDual.ofDual a)
    (x := OrderDual.ofDual x)).symm

@[simp, grind =] theorem isMinimalIntermediate_ofDual_iff {a b x : αᵒᵈ} :
    IsMinimalIntermediate (OrderDual.ofDual b) (OrderDual.ofDual a) (OrderDual.ofDual x) ↔
      IsMaximalIntermediate a b x :=
  (isMaximalIntermediate_toDual_iff (a := OrderDual.ofDual b) (b := OrderDual.ofDual a)
    (x := OrderDual.ofDual x)).symm

/-- Characterization of minimal intermediate elements by lower-endpoint covering. -/
theorem isMinimalIntermediate_iff_forall_lt :
    IsMinimalIntermediate a b x ↔ a < x ∧ x < b ∧ ∀ y : α, a ≤ y → y < x → y = a := by
  rw [← isMaximalIntermediate_toDual_iff, isMaximalIntermediate_iff_forall_gt]
  exact ⟨fun ⟨hxb, hax, hcov⟩ ↦ ⟨hax, hxb, fun y hay hyx ↦
      congrArg OrderDual.ofDual (hcov (OrderDual.toDual y) hyx hay)⟩,
    fun ⟨hax, hxb, hcov⟩ ↦ ⟨hxb, hax, fun y hxy hya ↦
      congrArg OrderDual.toDual (hcov (OrderDual.ofDual y) hya hxy)⟩⟩

/-- Characterization of minimal intermediate elements via Mathlib's covering relation `⋖`. -/
theorem isMinimalIntermediate_iff_covBy : IsMinimalIntermediate a b x ↔ a ⋖ x ∧ x < b := by
  rw [← isMaximalIntermediate_toDual_iff, isMaximalIntermediate_iff_covBy, and_comm]
  simp [toDual_covBy_toDual_iff]

/-- The set of proper intermediate elements between `a` and `b`. -/
def properIntermediateSet (a b : α) : Set α := {x | IsProperIntermediate a b x}

theorem properIntermediateSet_def (a b : α) :
    properIntermediateSet a b = {x | IsProperIntermediate a b x} := rfl

/-- `Order.properIntermediateSet a b` coincides with the open interval `Set.Ioo a b`. -/
theorem properIntermediateSet_eq_Ioo (a b : α) : properIntermediateSet a b = Set.Ioo a b := rfl

@[simp, grind =] theorem mem_properIntermediateSet :
    x ∈ properIntermediateSet a b ↔ a < x ∧ x < b := Iff.rfl

theorem mem_properIntermediateSet_iff :
    x ∈ properIntermediateSet a b ↔ IsProperIntermediate a b x := Iff.rfl

/-- `properIntermediateSet a b` is contained in `Set.Icc a b`. -/
theorem properIntermediateSet_subset_Icc (a b : α) : properIntermediateSet a b ⊆ Set.Icc a b :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- The set of maximal proper intermediate elements between `a` and `b`. -/
def maximalIntermediateSet (a b : α) : Set α := {x | IsMaximalIntermediate a b x}

theorem maximalIntermediateSet_def (a b : α) :
    maximalIntermediateSet a b = {x | IsMaximalIntermediate a b x} := rfl

@[simp, grind =] theorem mem_maximalIntermediateSet :
    x ∈ maximalIntermediateSet a b ↔ IsMaximalIntermediate a b x := Iff.rfl

/-- Every maximal intermediate element is proper intermediate. -/
theorem maximalIntermediateSet_subset_proper (a b : α) :
    maximalIntermediateSet a b ⊆ properIntermediateSet a b := fun _ hx ↦ hx.1

/-- The set of minimal proper intermediate elements between `a` and `b`. -/
def minimalIntermediateSet (a b : α) : Set α := {x | IsMinimalIntermediate a b x}

theorem minimalIntermediateSet_def (a b : α) :
    minimalIntermediateSet a b = {x | IsMinimalIntermediate a b x} := rfl

@[simp, grind =] theorem mem_minimalIntermediateSet :
    x ∈ minimalIntermediateSet a b ↔ IsMinimalIntermediate a b x := Iff.rfl

/-- Every minimal intermediate element is proper intermediate. -/
theorem minimalIntermediateSet_subset_proper (a b : α) :
    minimalIntermediateSet a b ⊆ properIntermediateSet a b := fun _ hx ↦ hx.1

/-! ### Bridges to `IsCoatom`, `IsAtom`, `Set.Icc`, and `Subgroup` -/

/-- With top `⊤`, maximal intermediate elements in `(a, ⊤)` are coatoms strictly above `a`. -/
theorem isMaximalIntermediate_top_iff_isCoatom [OrderTop α] :
    IsMaximalIntermediate a ⊤ x ↔ a < x ∧ IsCoatom x := by
  rw [isMaximalIntermediate_iff_covBy, covBy_top_iff]

/-- With bottom `⊥`, minimal intermediate elements in `(⊥, b)` are atoms strictly below `b`. -/
theorem isMinimalIntermediate_bot_iff_isAtom [OrderBot α] :
    IsMinimalIntermediate ⊥ b x ↔ x < b ∧ IsAtom x := by
  rw [isMinimalIntermediate_iff_covBy, bot_covBy_iff, and_comm]

/-- In a bounded order, `x` is maximal intermediate in `(⊥, ⊤)` iff `x ≠ ⊥` and `IsCoatom x`. -/
theorem isMaximalIntermediate_bot_top_iff_isCoatom [BoundedOrder α] :
    IsMaximalIntermediate (⊥ : α) ⊤ x ↔ x ≠ ⊥ ∧ IsCoatom x := by
  rw [isMaximalIntermediate_top_iff_isCoatom, bot_lt_iff_ne_bot]

/-- When `⊥ < x` in a bounded order, `IsMaximalIntermediate ⊥ ⊤ x ↔ IsCoatom x`. -/
theorem isMaximalIntermediate_bot_top_iff_of_bot_lt [BoundedOrder α] (hx : ⊥ < x) :
    IsMaximalIntermediate (⊥ : α) ⊤ x ↔ IsCoatom x := by
  rw [isMaximalIntermediate_top_iff_isCoatom, and_iff_right hx]

/-- In a bounded order, `x` is minimal intermediate in `(⊥, ⊤)` iff `x ≠ ⊤` and `IsAtom x`. -/
theorem isMinimalIntermediate_bot_top_iff_isAtom [BoundedOrder α] :
    IsMinimalIntermediate (⊥ : α) ⊤ x ↔ x ≠ ⊤ ∧ IsAtom x := by
  rw [isMinimalIntermediate_bot_iff_isAtom, lt_top_iff_ne_top]

/-- When `x < ⊤` in a bounded order, `IsMinimalIntermediate ⊥ ⊤ x ↔ IsAtom x`. -/
theorem isMinimalIntermediate_bot_top_iff_of_lt_top [BoundedOrder α] (hx : x < ⊤) :
    IsMinimalIntermediate (⊥ : α) ⊤ x ↔ IsAtom x := by
  rw [isMinimalIntermediate_bot_iff_isAtom, and_iff_right hx]

/-- Characterization of `IsMaximalIntermediate a b` via `IsCoatom` in `Set.Icc a b`. -/
theorem isMaximalIntermediate_iff_isCoatom_Icc [Fact (a ≤ b)] {x : Set.Icc a b} :
    IsMaximalIntermediate a b x.val ↔ (x : α) ≠ a ∧ IsCoatom x := by
  rw [isMaximalIntermediate_iff_forall_gt, IsCoatom]
  exact ⟨fun ⟨hax, hxb, hcov⟩ ↦ ⟨hax.ne', fun h ↦ hxb.ne (congrArg Subtype.val h),
      fun y hxy ↦ Subtype.ext (hcov y.val hxy y.property.2)⟩,
    fun ⟨hne, htop, hcov⟩ ↦ ⟨lt_of_le_of_ne x.property.1 hne.symm,
      lt_of_le_of_ne x.property.2 (fun h ↦ htop (Subtype.ext h)),
      fun y hxy hyb ↦ congrArg Subtype.val (hcov ⟨y, x.property.1.trans hxy.le, hyb⟩ hxy)⟩⟩

/-- Characterization of `IsMinimalIntermediate a b` via `IsAtom` in `Set.Icc a b`. -/
theorem isMinimalIntermediate_iff_isAtom_Icc [Fact (a ≤ b)] {x : Set.Icc a b} :
    IsMinimalIntermediate a b x.val ↔ (x : α) ≠ b ∧ IsAtom x := by
  rw [isMinimalIntermediate_iff_forall_lt, IsAtom]
  exact ⟨fun ⟨hax, hxb, hcov⟩ ↦ ⟨hxb.ne, fun h ↦ hax.ne' (congrArg Subtype.val h),
      fun y hyx ↦ Subtype.ext (hcov y.val y.property.1 hyx)⟩,
    fun ⟨hne, hbot, hcov⟩ ↦ ⟨lt_of_le_of_ne x.property.1 (fun h ↦ hbot (Subtype.ext h.symm)),
      lt_of_le_of_ne x.property.2 hne,
      fun y hay hyx ↦ congrArg Subtype.val (hcov ⟨y, hay, hyx.le.trans x.property.2⟩ hyx)⟩⟩

/-- Maximal intermediate subgroups between `H` and `⊤` are maximal proper subgroups above `H`. -/
theorem subgroup_isMaximalIntermediate_top_iff {G : Type*} [Group G] {H M : Subgroup G} :
    IsMaximalIntermediate H ⊤ M ↔ H < M ∧ IsCoatom M := isMaximalIntermediate_top_iff_isCoatom

/-- Set-level characterization of maximal intermediate subgroups between `H` and `⊤`. -/
theorem subgroup_maximalIntermediateSet_top {G : Type*} [Group G] (H : Subgroup G) :
    maximalIntermediateSet H ⊤ = {M : Subgroup G | H < M ∧ IsCoatom M} := by
  ext M; exact subgroup_isMaximalIntermediate_top_iff

end Basic

/-! ### Order-isomorphism transport and interval anti-isomorphism duality -/

section Transport

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Order isomorphisms preserve `Order.IsProperIntermediate`. -/
theorem isProperIntermediate_map_iff (e : α ≃o β) {a b x : α} :
    IsProperIntermediate (e a) (e b) (e x) ↔ IsProperIntermediate a b x := by simp

/-- Order isomorphisms preserve `Order.IsMaximalIntermediate`. -/
theorem isMaximalIntermediate_map_iff (e : α ≃o β) {a b x : α} :
    IsMaximalIntermediate (e a) (e b) (e x) ↔ IsMaximalIntermediate a b x := by
  simp only [isMaximalIntermediate_iff, e.lt_iff_lt]
  refine ⟨fun ⟨hax, hxb, hmax⟩ ↦ ⟨hax, hxb, fun y hay hyb hxy ↦ e.injective
      (hmax (e y) (e.lt_iff_lt.mpr hay) (e.lt_iff_lt.mpr hyb) (e.le_iff_le.mpr hxy))⟩,
    fun ⟨hax, hxb, hmax⟩ ↦ ⟨hax, hxb, fun y hay hyb hxy ↦ ?_⟩⟩
  have hy' := hmax (e.symm y) (by simpa using e.symm.lt_iff_lt.mpr hay)
    (by simpa using e.symm.lt_iff_lt.mpr hyb) (by simpa using e.symm.le_iff_le.mpr hxy)
  simp [← hy']

/-- Order isomorphisms preserve `Order.IsMinimalIntermediate`. -/
theorem isMinimalIntermediate_map_iff (e : α ≃o β) {a b x : α} :
    IsMinimalIntermediate (e a) (e b) (e x) ↔ IsMinimalIntermediate a b x := by
  rw [← isMaximalIntermediate_toDual_iff, ← isMaximalIntermediate_toDual_iff]
  exact isMaximalIntermediate_map_iff e.dual

/-- Explicit bijection on proper intermediate sets induced by `e : α ≃o β`. -/
def properIntermediateEquiv (e : α ≃o β) (a b : α) :
    properIntermediateSet a b ≃ properIntermediateSet (e a) (e b) :=
  e.toEquiv.subtypeEquiv fun _ ↦ (isProperIntermediate_map_iff e).symm

@[simp, grind =] theorem properIntermediateEquiv_apply (e : α ≃o β) (a b : α)
    (x : properIntermediateSet a b) : (properIntermediateEquiv e a b x : β) = e x.val := rfl

@[simp, grind =] theorem properIntermediateEquiv_symm_apply (e : α ≃o β) (a b : α)
    (y : properIntermediateSet (e a) (e b)) :
    ((properIntermediateEquiv e a b).symm y : α) = e.symm y.val := rfl

/-- Explicit bijection on maximal intermediate sets induced by `e : α ≃o β`. -/
def maximalIntermediateEquiv (e : α ≃o β) (a b : α) :
    maximalIntermediateSet a b ≃ maximalIntermediateSet (e a) (e b) :=
  e.toEquiv.subtypeEquiv fun _ ↦ (isMaximalIntermediate_map_iff e).symm

@[simp, grind =] theorem maximalIntermediateEquiv_apply (e : α ≃o β) (a b : α)
    (x : maximalIntermediateSet a b) : (maximalIntermediateEquiv e a b x : β) = e x.val := rfl

@[simp, grind =] theorem maximalIntermediateEquiv_symm_apply (e : α ≃o β) (a b : α)
    (y : maximalIntermediateSet (e a) (e b)) :
    ((maximalIntermediateEquiv e a b).symm y : α) = e.symm y.val := rfl

/-- Explicit bijection on minimal intermediate sets induced by `e : α ≃o β`. -/
def minimalIntermediateEquiv (e : α ≃o β) (a b : α) :
    minimalIntermediateSet a b ≃ minimalIntermediateSet (e a) (e b) :=
  e.toEquiv.subtypeEquiv fun _ ↦ (isMinimalIntermediate_map_iff e).symm

@[simp, grind =] theorem minimalIntermediateEquiv_apply (e : α ≃o β) (a b : α)
    (x : minimalIntermediateSet a b) : (minimalIntermediateEquiv e a b x : β) = e x.val := rfl

@[simp, grind =] theorem minimalIntermediateEquiv_symm_apply (e : α ≃o β) (a b : α)
    (y : minimalIntermediateSet (e a) (e b)) :
    ((minimalIntermediateEquiv e a b).symm y : α) = e.symm y.val := rfl

/-- Bijection mapping `maximalIntermediateSet a b` to
`minimalIntermediateSet (ofDual (e b)) (ofDual (e a))` along `e : α ≃o βᵒᵈ`. -/
def maximalIntermediateEquivMinimalOfDualIso (e : α ≃o βᵒᵈ) (a b : α) :
    maximalIntermediateSet a b ≃
      minimalIntermediateSet (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a)) :=
  (e.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun x ↦ by
    change IsMaximalIntermediate a b x ↔
      IsMinimalIntermediate (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))
        (OrderDual.ofDual (e x))
    rw [isMinimalIntermediate_ofDual_iff, isMaximalIntermediate_map_iff]

@[simp, grind =] theorem maximalIntermediateEquivMinimalOfDualIso_apply (e : α ≃o βᵒᵈ) (a b : α)
    (x : maximalIntermediateSet a b) :
    (maximalIntermediateEquivMinimalOfDualIso e a b x : β) = OrderDual.ofDual (e x.val) := rfl

@[simp, grind =] theorem maximalIntermediateEquivMinimalOfDualIso_symm_apply (e : α ≃o βᵒᵈ)
    (a b : α) (y : minimalIntermediateSet (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))) :
    ((maximalIntermediateEquivMinimalOfDualIso e a b).symm y : α) =
      e.symm (OrderDual.toDual y.val) := rfl

/-- Bijection mapping `minimalIntermediateSet a b` to
`maximalIntermediateSet (ofDual (e b)) (ofDual (e a))` along `e : α ≃o βᵒᵈ`. -/
def minimalIntermediateEquivMaximalOfDualIso (e : α ≃o βᵒᵈ) (a b : α) :
    minimalIntermediateSet a b ≃
      maximalIntermediateSet (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a)) :=
  (e.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun x ↦ by
    change IsMinimalIntermediate a b x ↔
      IsMaximalIntermediate (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))
        (OrderDual.ofDual (e x))
    rw [isMaximalIntermediate_ofDual_iff, isMinimalIntermediate_map_iff]

@[simp, grind =] theorem minimalIntermediateEquivMaximalOfDualIso_apply (e : α ≃o βᵒᵈ) (a b : α)
    (x : minimalIntermediateSet a b) :
    (minimalIntermediateEquivMaximalOfDualIso e a b x : β) = OrderDual.ofDual (e x.val) := rfl

@[simp, grind =] theorem minimalIntermediateEquivMaximalOfDualIso_symm_apply (e : α ≃o βᵒᵈ)
    (a b : α) (y : maximalIntermediateSet (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))) :
    ((minimalIntermediateEquivMaximalOfDualIso e a b).symm y : α) =
      e.symm (OrderDual.toDual y.val) := rfl

/-- Any interval anti-isomorphism `Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ` sends `a` to `toDual d`. -/
theorem dualIsoIcc_map_left {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (hab : a ≤ b) (hcd : c ≤ d) :
    e ⟨a, Set.left_mem_Icc.mpr hab⟩ = OrderDual.toDual ⟨d, Set.right_mem_Icc.mpr hcd⟩ :=
  le_antisymm
    ((e.le_iff_le.mpr (e.symm (OrderDual.toDual ⟨d,
      Set.right_mem_Icc.mpr hcd⟩)).property.1).trans_eq
      (e.apply_symm_apply _))
    (OrderDual.ofDual (e ⟨a, Set.left_mem_Icc.mpr hab⟩)).property.2

/-- Any interval anti-isomorphism `Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ` sends `b` to `toDual c`. -/
theorem dualIsoIcc_map_right {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (hab : a ≤ b) (hcd : c ≤ d) :
    e ⟨b, Set.right_mem_Icc.mpr hab⟩ = OrderDual.toDual ⟨c, Set.left_mem_Icc.mpr hcd⟩ :=
  le_antisymm (OrderDual.ofDual (e ⟨b, Set.right_mem_Icc.mpr hab⟩)).property.1
    ((e.apply_symm_apply _).symm.trans_le
      (e.le_iff_le.mpr (e.symm (OrderDual.toDual ⟨c, Set.left_mem_Icc.mpr hcd⟩)).property.2))

/-- An interval anti-isomorphism preserves strict intermediacy in the forward direction. -/
theorem isProperIntermediate_of_dualIsoIcc {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) {x : α} (hx : IsProperIntermediate a b x) :
    IsProperIntermediate c d (OrderDual.ofDual (e ⟨x, hx.mem_Icc⟩)).val := by
  have hab : a ≤ b := hx.lt_endpoints.le
  have hcd : c ≤ d := (OrderDual.ofDual (e ⟨x, hx.mem_Icc⟩)).property.1.trans
    (OrderDual.ofDual (e ⟨x, hx.mem_Icc⟩)).property.2
  have h1 := e.lt_iff_lt.mpr (show (⟨a, Set.left_mem_Icc.mpr hab⟩ : Set.Icc a b) <
    ⟨x, hx.mem_Icc⟩ from hx.1)
  have h2 := e.lt_iff_lt.mpr (show (⟨x, hx.mem_Icc⟩ : Set.Icc a b) <
    ⟨b, Set.right_mem_Icc.mpr hab⟩ from hx.2)
  rw [dualIsoIcc_map_left e hab hcd] at h1; rw [dualIsoIcc_map_right e hab hcd] at h2
  exact ⟨h2, h1⟩

/-- Forward map of an interval anti-isomorphism sends maximal to minimal intermediate elements. -/
theorem isMinimalIntermediate_of_dualIsoIcc {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) {x : α} (hx : IsMaximalIntermediate a b x) :
    IsMinimalIntermediate c d (OrderDual.ofDual (e ⟨x, hx.mem_Icc⟩)).val := by
  refine ⟨isProperIntermediate_of_dualIsoIcc e hx.1, fun z hz hzx ↦ ?_⟩
  have hle : (⟨x, hx.mem_Icc⟩ : Set.Icc a b) ≤ e.symm (OrderDual.toDual ⟨z, hz.mem_Icc⟩) := by
    simpa using e.symm.le_iff_le.mpr (show e ⟨x, hx.mem_Icc⟩ ≤
      OrderDual.toDual ⟨z, hz.mem_Icc⟩ from hzx)
  have heq : e.symm (OrderDual.toDual ⟨z, hz.mem_Icc⟩) = ⟨x, hx.mem_Icc⟩ :=
    Subtype.ext (hx.eq_of_le (isProperIntermediate_of_dualIsoIcc (e.dual.symm) hz) hle)
  simpa [e.apply_symm_apply] using congrArg (fun t ↦ (OrderDual.ofDual (e t)).val) heq

/-- Explicit bijection between `properIntermediateSet a b` and `properIntermediateSet c d` induced
by an interval anti-isomorphism `e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ`. -/
def properIntermediateEquivOfDualIsoIcc {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) :
    properIntermediateSet a b ≃ properIntermediateSet c d where
  toFun x := ⟨(OrderDual.ofDual (e ⟨x.val, x.property.mem_Icc⟩)).val,
    isProperIntermediate_of_dualIsoIcc e x.property⟩
  invFun y := ⟨(e.symm (OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩)).val,
    isProperIntermediate_of_dualIsoIcc e.dual.symm y.property⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

@[simp, grind =] theorem properIntermediateEquivOfDualIsoIcc_apply {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (x : properIntermediateSet a b) :
    (properIntermediateEquivOfDualIsoIcc e x : β) =
      (OrderDual.ofDual (e ⟨x.val, x.property.mem_Icc⟩)).val := rfl

@[simp, grind =] theorem properIntermediateEquivOfDualIsoIcc_symm_apply {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (y : properIntermediateSet c d) :
    ((properIntermediateEquivOfDualIsoIcc e).symm y : α) =
      (e.symm (OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩)).val := rfl

/-- Explicit bijection mapping `maximalIntermediateSet a b` onto `minimalIntermediateSet c d`
induced by an interval anti-isomorphism `e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ`. -/
def maximalIntermediateEquivMinimal {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) :
    maximalIntermediateSet a b ≃ minimalIntermediateSet c d where
  toFun x := ⟨(OrderDual.ofDual (e ⟨x.val, x.property.mem_Icc⟩)).val,
    isMinimalIntermediate_of_dualIsoIcc e x.property⟩
  invFun y := ⟨(e.symm (OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩)).val, by
    refine ⟨isProperIntermediate_of_dualIsoIcc e.dual.symm y.property.1, fun z hz hxz ↦ ?_⟩
    have hle : OrderDual.toDual (⟨y.val, y.property.mem_Icc⟩ : Set.Icc c d) ≤
      e ⟨z, hz.mem_Icc⟩ := by
      simpa [e.apply_symm_apply] using e.le_iff_le.mpr
        (show e.symm (OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩) ≤ ⟨z, hz.mem_Icc⟩ from hxz)
    have heq : e ⟨z, hz.mem_Icc⟩ = OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩ :=
      congrArg OrderDual.toDual (Subtype.ext
        (y.property.eq_of_ge (isProperIntermediate_of_dualIsoIcc e hz) hle))
    simpa [e.symm_apply_apply] using congrArg (fun t ↦ (e.symm t).val) heq⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

@[simp, grind =] theorem maximalIntermediateEquivMinimal_apply {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (x : maximalIntermediateSet a b) :
    (maximalIntermediateEquivMinimal e x : β) =
      (OrderDual.ofDual (e ⟨x.val, x.property.mem_Icc⟩)).val := rfl

@[simp, grind =] theorem maximalIntermediateEquivMinimal_symm_apply {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (y : minimalIntermediateSet c d) :
    ((maximalIntermediateEquivMinimal e).symm y : α) =
      (e.symm (OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩)).val := rfl

/-- Dual explicit bijection mapping `minimalIntermediateSet a b` onto `maximalIntermediateSet c d`
induced by an interval anti-isomorphism `e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ`. -/
def minimalIntermediateEquivMaximal {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) :
    minimalIntermediateSet a b ≃ maximalIntermediateSet c d :=
  (maximalIntermediateEquivMinimal (e.dual.symm : Set.Icc c d ≃o (Set.Icc a b)ᵒᵈ)).symm

@[simp, grind =] theorem minimalIntermediateEquivMaximal_apply {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (x : minimalIntermediateSet a b) :
    (minimalIntermediateEquivMaximal e x : β) =
      (OrderDual.ofDual (e ⟨x.val, x.property.mem_Icc⟩)).val := rfl

@[simp, grind =] theorem minimalIntermediateEquivMaximal_symm_apply {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) (y : maximalIntermediateSet c d) :
    ((minimalIntermediateEquivMaximal e).symm y : α) =
      (e.symm (OrderDual.toDual ⟨y.val, y.property.mem_Icc⟩)).val := rfl

/-- Cardinality invariance of `maximalIntermediateSet` under `e : α ≃o β`. -/
theorem natCard_maximalIntermediateSet_congr (e : α ≃o β) (a b : α) :
    Nat.card (maximalIntermediateSet a b) = Nat.card (maximalIntermediateSet (e a) (e b)) :=
  Nat.card_congr (maximalIntermediateEquiv e a b)

/-- Cardinality invariance of `minimalIntermediateSet` under `e : α ≃o β`. -/
theorem natCard_minimalIntermediateSet_congr (e : α ≃o β) (a b : α) :
    Nat.card (minimalIntermediateSet a b) = Nat.card (minimalIntermediateSet (e a) (e b)) :=
  Nat.card_congr (minimalIntermediateEquiv e a b)

/-- Cardinality equality induced by a global order anti-isomorphism `e : α ≃o βᵒᵈ`. -/
theorem natCard_maximalIntermediateSet_eq_minimal_of_dualIso (e : α ≃o βᵒᵈ) (a b : α) :
    Nat.card (maximalIntermediateSet a b) =
      Nat.card (minimalIntermediateSet (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))) :=
  Nat.card_congr (maximalIntermediateEquivMinimalOfDualIso e a b)

/-- Interval anti-isomorphism cardinality equality:
`Nat.card (maximalIntermediateSet a b) = Nat.card (minimalIntermediateSet c d)`. -/
theorem natCard_maximalIntermediateSet_eq_minimal {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) :
    Nat.card (maximalIntermediateSet a b) = Nat.card (minimalIntermediateSet c d) :=
  Nat.card_congr (maximalIntermediateEquivMinimal e)

/-- Dual interval anti-isomorphism cardinality equality:
`Nat.card (minimalIntermediateSet a b) = Nat.card (maximalIntermediateSet c d)`. -/
theorem natCard_minimalIntermediateSet_eq_maximal {a b : α} {c d : β}
    (e : Set.Icc a b ≃o (Set.Icc c d)ᵒᵈ) :
    Nat.card (minimalIntermediateSet a b) = Nat.card (maximalIntermediateSet c d) :=
  Nat.card_congr (minimalIntermediateEquivMaximal e)

end Transport

/-! ### Obstruction to least upper bounds from two distinct minimal upper bounds -/

section NonLattice

variable {α : Type*} [PartialOrder α]

/-- Two distinct minimal upper bounds of `{a, b}` are necessarily incomparable. -/
theorem incomparable_of_two_minimal_ub {a b u₁ u₂ : α}
    (ha₁ : a ≤ u₁) (hb₁ : b ≤ u₁) (ha₂ : a ≤ u₂) (hb₂ : b ≤ u₂) (hne : u₁ ≠ u₂)
    (hmin₁ : ∀ z, a ≤ z → b ≤ z → z ≤ u₁ → z = u₁)
    (hmin₂ : ∀ z, a ≤ z → b ≤ z → z ≤ u₂ → z = u₂) : ¬ u₁ ≤ u₂ ∧ ¬ u₂ ≤ u₁ :=
  ⟨fun h ↦ hne (hmin₂ u₁ ha₁ hb₁ h), fun h ↦ hne.symm (hmin₁ u₂ ha₂ hb₂ h)⟩

/-- If `u₁` is a minimal upper bound of `{a, b}` and `u₂` is an upper bound with `¬ u₁ ≤ u₂`,
then `{a, b}` has no least upper bound. -/
theorem not_exists_isLUB_of_minimal_ub_not_le {a b u₁ u₂ : α}
    (ha₁ : a ≤ u₁) (hb₁ : b ≤ u₁) (ha₂ : a ≤ u₂) (hb₂ : b ≤ u₂)
    (hnotle : ¬ u₁ ≤ u₂) (hmin₁ : ∀ z, a ≤ z → b ≤ z → z ≤ u₁ → z = u₁) :
    ¬ ∃ u : α, IsLUB ({a, b} : Set α) u := by
  rintro ⟨u, hu_ub, hu_least⟩
  have hu1 : u ≤ u₁ := hu_least fun _ hx ↦ by rcases hx with rfl | rfl; exacts [ha₁, hb₁]
  have hu2 : u ≤ u₂ := hu_least fun _ hx ↦ by rcases hx with rfl | rfl; exacts [ha₂, hb₂]
  exact hnotle ((hmin₁ u (hu_ub (by simp)) (hu_ub (by simp)) hu1) ▸ hu2)

/-- Two distinct minimal upper bounds `u₁ ≠ u₂` of `{a, b}` preclude any least upper bound. -/
theorem not_exists_isLUB_of_two_minimal_ub {a b u₁ u₂ : α}
    (ha₁ : a ≤ u₁) (hb₁ : b ≤ u₁) (ha₂ : a ≤ u₂) (hb₂ : b ≤ u₂) (hne : u₁ ≠ u₂)
    (hmin₁ : ∀ z, a ≤ z → b ≤ z → z ≤ u₁ → z = u₁)
    (hmin₂ : ∀ z, a ≤ z → b ≤ z → z ≤ u₂ → z = u₂) : ¬ ∃ u : α, IsLUB ({a, b} : Set α) u :=
  not_exists_isLUB_of_minimal_ub_not_le ha₁ hb₁ ha₂ hb₂
    (incomparable_of_two_minimal_ub ha₁ hb₁ ha₂ hb₂ hne hmin₁ hmin₂).1 hmin₁

/-- Under two distinct minimal upper bounds of `{a, b}`, no `SemilatticeSup α` agrees with the
ambient `PartialOrder α`. -/
theorem ne_toPartialOrder_of_two_minimal_ub {a b u₁ u₂ : α}
    (ha₁ : a ≤ u₁) (hb₁ : b ≤ u₁) (ha₂ : a ≤ u₂) (hb₂ : b ≤ u₂) (hne : u₁ ≠ u₂)
    (hmin₁ : ∀ z, a ≤ z → b ≤ z → z ≤ u₁ → z = u₁)
    (hmin₂ : ∀ z, a ≤ z → b ≤ z → z ≤ u₂ → z = u₂)
    (s : SemilatticeSup α) : s.toPartialOrder ≠ ‹PartialOrder α› := by
  intro h
  have hlub : @IsLUB α s.toPartialOrder.toLE {a, b} (s.sup a b) := @isLUB_pair α s a b
  rw [h] at hlub
  exact not_exists_isLUB_of_two_minimal_ub ha₁ hb₁ ha₂ hb₂ hne hmin₁ hmin₂ ⟨_, hlub⟩

/-- Dual obstruction: two distinct maximal lower bounds of `{a, b}` preclude any `IsGLB`. -/
theorem not_exists_isGLB_of_two_maximal_lb {a b l₁ l₂ : α}
    (ha₁ : l₁ ≤ a) (hb₁ : l₁ ≤ b) (ha₂ : l₂ ≤ a) (hb₂ : l₂ ≤ b) (hne : l₁ ≠ l₂)
    (hmax₁ : ∀ z, z ≤ a → z ≤ b → l₁ ≤ z → z = l₁)
    (hmax₂ : ∀ z, z ≤ a → z ≤ b → l₂ ≤ z → z = l₂) : ¬ ∃ l : α, IsGLB ({a, b} : Set α) l := by
  rintro ⟨l, hl_lb, hl_greatest⟩
  have hl1 : l₁ ≤ l := hl_greatest fun _ hx ↦ by rcases hx with rfl | rfl; exacts [ha₁, hb₁]
  have hl2 : l₂ ≤ l := hl_greatest fun _ hx ↦ by rcases hx with rfl | rfl; exacts [ha₂, hb₂]
  exact hne ((hmax₁ l (hl_lb (by simp)) (hl_lb (by simp)) hl1).symm.trans
    (hmax₂ l (hl_lb (by simp)) (hl_lb (by simp)) hl2))

end NonLattice

/-! ### Finite `Bool`-table / down-set bitmask posets (`Order.BitPoset`) -/

/-- Finite carrier indexed by `Fin n` carrying the decidable order relation
`x ≤ y ↔ r x.val y.val = true`. -/
@[ext]
structure BitPoset {n : ℕ} (r : Fin n → Fin n → Bool) where
  /-- The underlying index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

namespace BitPoset

variable {n : ℕ}

/-- Down-set bitmask relation: `i ≤ j` iff bit `i` is set in `mask j`. -/
def relOfMask (mask : Fin n → ℕ) (i j : Fin n) : Bool := (mask j).testBit i.val

@[simp, grind =] theorem relOfMask_apply (mask : Fin n → ℕ) (i j : Fin n) :
    relOfMask mask i j = (mask j).testBit i.val := rfl

/-- Underlying relation predicate `r x.val y.val = true`. -/
def le {r : Fin n → Fin n → Bool} (x y : BitPoset r) : Prop := r x.val y.val = true

@[simp, grind =] theorem le_def {r : Fin n → Fin n → Bool} (x y : BitPoset r) :
    BitPoset.le x y ↔ r x.val y.val = true := Iff.rfl

/-- Canonical equivalence between `BitPoset r` and `Fin n`. -/
def equivFin (r : Fin n → Fin n → Bool) : BitPoset r ≃ Fin n where
  toFun := BitPoset.val; invFun := BitPoset.mk; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem equivFin_apply (r : Fin n → Fin n → Bool) (x : BitPoset r) :
    equivFin r x = x.val := rfl

@[simp, grind =] theorem equivFin_symm_apply (r : Fin n → Fin n → Bool) (i : Fin n) :
    (equivFin r).symm i = ⟨i⟩ := rfl

/-- `Fintype` instance on `BitPoset r` transported from `Fin n`. -/
instance instFintype {r : Fin n → Fin n → Bool} : Fintype (BitPoset r) :=
  Fintype.ofEquiv (Fin n) (equivFin r).symm

@[simp, grind =] theorem card_eq (r : Fin n → Fin n → Bool) : Fintype.card (BitPoset r) = n := by
  rw [Fintype.card_congr (equivFin r), Fintype.card_fin]

/-- Decidability of `≤` on `BitPoset r` from compatibility with `r`. -/
@[instance_reducible]
def decidableLE (r : Fin n → Fin n → Bool) [LE (BitPoset r)]
    (hle : ∀ x y : BitPoset r, x ≤ y ↔ r x.val y.val = true) :
    DecidableRel ((· ≤ ·) : BitPoset r → BitPoset r → Prop) :=
  fun x y ↦ decidable_of_iff (r x.val y.val = true) (hle x y).symm

/-- Constructs a `PartialOrder` on `BitPoset r` from `Bool`-decidable order axioms. -/
@[instance_reducible]
def partialOrder (r : Fin n → Fin n → Bool)
    (hrefl : ∀ i : Fin n, r i i = true)
    (hantisymm : ∀ i j : Fin n, r i j = true → r j i = true → i = j)
    (htrans : ∀ i j k : Fin n, r i j = true → r j k = true → r i k = true) :
    PartialOrder (BitPoset r) where
  le x y := r x.val y.val = true
  le_refl x := hrefl x.val
  le_trans _ _ _ h₁ h₂ := htrans _ _ _ h₁ h₂
  le_antisymm _ _ h₁ h₂ := BitPoset.ext (hantisymm _ _ h₁ h₂)

/-- Constructs a `BoundedOrder` on `BitPoset r` compatible with `[LE (BitPoset r)]`. -/
@[instance_reducible]
def boundedOrder (r : Fin n → Fin n → Bool) [LE (BitPoset r)]
    (hle : ∀ x y : BitPoset r, x ≤ y ↔ r x.val y.val = true)
    (b t : Fin n) (hbot : ∀ i : Fin n, r b i = true) (htop : ∀ i : Fin n, r i t = true) :
    BoundedOrder (BitPoset r) where
  bot := ⟨b⟩; bot_le x := (hle ⟨b⟩ x).mpr (hbot x.val)
  top := ⟨t⟩; le_top x := (hle x ⟨t⟩).mpr (htop x.val)

/-- Constructs a `Lattice` on `BitPoset r` from `Bool`-decidable order and join/meet axioms. -/
@[instance_reducible]
def lattice (r : Fin n → Fin n → Bool) (supOp infOp : Fin n → Fin n → Fin n)
    (hrefl : ∀ i : Fin n, r i i = true)
    (hantisymm : ∀ i j : Fin n, r i j = true → r j i = true → i = j)
    (htrans : ∀ i j k : Fin n, r i j = true → r j k = true → r i k = true)
    (hle_sup_left : ∀ i j : Fin n, r i (supOp i j) = true)
    (hle_sup_right : ∀ i j : Fin n, r j (supOp i j) = true)
    (hsup_le : ∀ i j k : Fin n, r i k = true → r j k = true → r (supOp i j) k = true)
    (hinf_le_left : ∀ i j : Fin n, r (infOp i j) i = true)
    (hinf_le_right : ∀ i j : Fin n, r (infOp i j) j = true)
    (hle_inf : ∀ i j k : Fin n, r k i = true → r k j = true → r k (infOp i j) = true) :
    Lattice (BitPoset r) where
  le x y := r x.val y.val = true
  le_refl x := hrefl x.val
  le_trans _ _ _ h₁ h₂ := htrans _ _ _ h₁ h₂
  le_antisymm _ _ h₁ h₂ := BitPoset.ext (hantisymm _ _ h₁ h₂)
  sup x y := ⟨supOp x.val y.val⟩
  le_sup_left x y := hle_sup_left x.val y.val
  le_sup_right x y := hle_sup_right x.val y.val
  sup_le x y z hxz hyz := hsup_le x.val y.val z.val hxz hyz
  inf x y := ⟨infOp x.val y.val⟩
  inf_le_left x y := hinf_le_left x.val y.val
  inf_le_right x y := hinf_le_right x.val y.val
  le_inf a b c hab hac := hle_inf b.val c.val a.val hab hac

/-- Decidable covering test for `r`: `x < y` with no strictly intermediate `z`. -/
def covers (r : Fin n → Fin n → Bool) (x y : Fin n) : Bool :=
  r x y && !r y x && decide (∀ z : Fin n, r x z = true → r z y = true → z = x ∨ z = y)

theorem covers_def (r : Fin n → Fin n → Bool) (x y : Fin n) :
    covers r x y = (r x y && !r y x &&
      decide (∀ z : Fin n, r x z = true → r z y = true → z = x ∨ z = y)) := rfl

@[simp, grind =] theorem covers_eq_true_iff (r : Fin n → Fin n → Bool) (x y : Fin n) :
    covers r x y = true ↔ r x y = true ∧ r y x = false ∧
      ∀ z : Fin n, r x z = true → r z y = true → z = x ∨ z = y := by simp [covers, and_assoc]

/-- Decidable `Finset` of maximal intermediate indices between `a` and `b`. -/
def maximalIntermediateFinset (r : Fin n → Fin n → Bool) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ r a x && !r x a && covers r x b

theorem maximalIntermediateFinset_def (r : Fin n → Fin n → Bool) (a b : Fin n) :
    maximalIntermediateFinset r a b =
      Finset.univ.filter fun x ↦ r a x && !r x a && covers r x b := rfl

@[simp, grind =] theorem mem_maximalIntermediateFinset (r : Fin n → Fin n → Bool) (a b x : Fin n) :
    x ∈ maximalIntermediateFinset r a b ↔
      r a x = true ∧ r x a = false ∧ covers r x b = true := by
  simp [maximalIntermediateFinset, and_assoc]

/-- Decidable `Finset` of minimal intermediate indices between `a` and `b`. -/
def minimalIntermediateFinset (r : Fin n → Fin n → Bool) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ covers r a x && r x b && !r b x

theorem minimalIntermediateFinset_def (r : Fin n → Fin n → Bool) (a b : Fin n) :
    minimalIntermediateFinset r a b =
      Finset.univ.filter fun x ↦ covers r a x && r x b && !r b x := rfl

@[simp, grind =] theorem mem_minimalIntermediateFinset (r : Fin n → Fin n → Bool) (a b x : Fin n) :
    x ∈ minimalIntermediateFinset r a b ↔
      covers r a x = true ∧ r x b = true ∧ r b x = false := by
  simp [minimalIntermediateFinset, and_assoc]

section CompatiblePartialOrder

variable {r : Fin n → Fin n → Bool} [PartialOrder (BitPoset r)]

/-- When `[PartialOrder (BitPoset r)]` agrees with `r`, `BitPoset.covers` characterizes `CovBy`. -/
theorem covers_eq_true_iff_covBy (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true)
    (x y : BitPoset r) : covers r x.val y.val = true ↔ x ⋖ y := by
  have hlt : ∀ u v : BitPoset r, u < v ↔ r u.val v.val = true ∧ r v.val u.val = false := by
    intro u v; rw [lt_iff_le_not_ge, hle, hle, Bool.not_eq_true]
  rw [covers_eq_true_iff, covBy_iff_lt_and_eq_or_eq]
  refine ⟨fun ⟨hxy, hyx, hmid⟩ ↦ ⟨(hlt x y).mpr ⟨hxy, hyx⟩, fun z hxz hzy ↦
      (hmid z.val ((hle x z).mp hxz) ((hle z y).mp hzy)).imp BitPoset.ext BitPoset.ext⟩,
    fun ⟨hxy, hmid⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (hlt x y).mp hxy
  exact ⟨h1, h2, fun z hxz hzy ↦ (hmid ⟨z⟩ ((hle x ⟨z⟩).mpr hxz) ((hle ⟨z⟩ y).mpr hzy)).imp
      (congrArg BitPoset.val) (congrArg BitPoset.val)⟩

/-- Membership in `maximalIntermediateFinset` characterizes `Order.IsMaximalIntermediate`. -/
theorem mem_maximalIntermediateFinset_iff_isMaximalIntermediate
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b x : BitPoset r) :
    x.val ∈ maximalIntermediateFinset r a.val b.val ↔ IsMaximalIntermediate a b x := by
  rw [mem_maximalIntermediateFinset, isMaximalIntermediate_iff_covBy,
    covers_eq_true_iff_covBy hle x b, lt_iff_le_not_ge, hle, hle, Bool.not_eq_true, and_assoc]

/-- Membership in `minimalIntermediateFinset` characterizes `Order.IsMinimalIntermediate`. -/
theorem mem_minimalIntermediateFinset_iff_isMinimalIntermediate
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b x : BitPoset r) :
    x.val ∈ minimalIntermediateFinset r a.val b.val ↔ IsMinimalIntermediate a b x := by
  rw [mem_minimalIntermediateFinset, isMinimalIntermediate_iff_covBy,
    covers_eq_true_iff_covBy hle a x, lt_iff_le_not_ge, hle, hle, Bool.not_eq_true]

/-- Equivalence identifying `maximalIntermediateSet a b` with the filtered `Finset`. -/
def maximalIntermediateEquivFinset
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r) :
    maximalIntermediateSet a b ≃ {x : Fin n // x ∈ maximalIntermediateFinset r a.val b.val} :=
  (equivFin r).subtypeEquiv fun x ↦
    (mem_maximalIntermediateFinset_iff_isMaximalIntermediate hle a b x).symm

@[simp, grind =] theorem maximalIntermediateEquivFinset_apply
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r)
    (x : maximalIntermediateSet a b) :
    (maximalIntermediateEquivFinset hle a b x : Fin n) = x.val.val := rfl

/-- Equivalence identifying `minimalIntermediateSet a b` with the filtered `Finset`. -/
def minimalIntermediateEquivFinset
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r) :
    minimalIntermediateSet a b ≃ {x : Fin n // x ∈ minimalIntermediateFinset r a.val b.val} :=
  (equivFin r).subtypeEquiv fun x ↦
    (mem_minimalIntermediateFinset_iff_isMinimalIntermediate hle a b x).symm

@[simp, grind =] theorem minimalIntermediateEquivFinset_apply
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r)
    (x : minimalIntermediateSet a b) :
    (minimalIntermediateEquivFinset hle a b x : Fin n) = x.val.val := rfl

/-- Computes `Nat.card (maximalIntermediateSet a b)` via `Finset.filter`. -/
theorem natCard_maximalIntermediateSet_eq_card_filter
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r) :
    Nat.card (maximalIntermediateSet a b) = (maximalIntermediateFinset r a.val b.val).card := by
  rw [Nat.card_congr (maximalIntermediateEquivFinset hle a b), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Computes `Nat.card (minimalIntermediateSet a b)` via `Finset.filter`. -/
theorem natCard_minimalIntermediateSet_eq_card_filter
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r) :
    Nat.card (minimalIntermediateSet a b) = (minimalIntermediateFinset r a.val b.val).card := by
  rw [Nat.card_congr (minimalIntermediateEquivFinset hle a b), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Computes `Fintype.card (maximalIntermediateSet a b)` via `Finset.filter`. -/
theorem fintypeCard_maximalIntermediateSet_eq_card_filter
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r)
    [Fintype (maximalIntermediateSet a b)] :
    Fintype.card (maximalIntermediateSet a b) = (maximalIntermediateFinset r a.val b.val).card := by
  rw [Fintype.card_congr (maximalIntermediateEquivFinset hle a b), Fintype.card_coe]

/-- Computes `Fintype.card (minimalIntermediateSet a b)` via `Finset.filter`. -/
theorem fintypeCard_minimalIntermediateSet_eq_card_filter
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r)
    [Fintype (minimalIntermediateSet a b)] :
    Fintype.card (minimalIntermediateSet a b) = (minimalIntermediateFinset r a.val b.val).card := by
  rw [Fintype.card_congr (minimalIntermediateEquivFinset hle a b), Fintype.card_coe]

/-- Bounded-order specialization computing `Nat.card (maximalIntermediateSet ⊥ ⊤)`. -/
theorem natCard_maximalIntermediateSet_bot_top_eq [BoundedOrder (BitPoset r)]
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) :
    Nat.card (maximalIntermediateSet (⊥ : BitPoset r) ⊤) =
      (maximalIntermediateFinset r (⊥ : BitPoset r).val (⊤ : BitPoset r).val).card :=
  natCard_maximalIntermediateSet_eq_card_filter hle ⊥ ⊤

/-- Bounded-order specialization computing `Nat.card (minimalIntermediateSet ⊥ ⊤)`. -/
theorem natCard_minimalIntermediateSet_bot_top_eq [BoundedOrder (BitPoset r)]
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) :
    Nat.card (minimalIntermediateSet (⊥ : BitPoset r) ⊤) =
      (minimalIntermediateFinset r (⊥ : BitPoset r).val (⊤ : BitPoset r).val).card :=
  natCard_minimalIntermediateSet_eq_card_filter hle ⊥ ⊤

end CompatiblePartialOrder

/-- Decidable `Finset` of proper intermediate indices between `a` and `b` for a Boolean order
relation `r` on `Fin n`. -/
def properIntermediateFinset (r : Fin n → Fin n → Bool) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ r a x && !r x a && r x b && !r b x

theorem properIntermediateFinset_def (r : Fin n → Fin n → Bool) (a b : Fin n) :
    properIntermediateFinset r a b =
      Finset.univ.filter fun x ↦ r a x && !r x a && r x b && !r b x := rfl

@[simp, grind =] theorem mem_properIntermediateFinset (r : Fin n → Fin n → Bool) (a b x : Fin n) :
    x ∈ properIntermediateFinset r a b ↔
      r a x = true ∧ r x a = false ∧ r x b = true ∧ r b x = false := by
  simp [properIntermediateFinset, and_assoc]

/-- First common upper bound of `i` and `j` in `0, ..., n - 1` under the down-set bitmask `mask`.
For topologically ordered finite lattices, this computes `i ⊔ j`. -/
def supOpOfMask {n : ℕ} [NeZero n] (mask : Fin n → ℕ) (i j : Fin n) : Fin n :=
  ((List.finRange n).filter fun k ↦ relOfMask mask i k && relOfMask mask j k).headD 0

theorem supOpOfMask_def {n : ℕ} [NeZero n] (mask : Fin n → ℕ) (i j : Fin n) :
    supOpOfMask mask i j =
      ((List.finRange n).filter fun k ↦ relOfMask mask i k && relOfMask mask j k).headD 0 := rfl

/-- Last common lower bound of `i` and `j` in `0, ..., n - 1` under the down-set bitmask `mask`.
For topologically ordered finite lattices, this computes `i ⊓ j`. -/
def infOpOfMask {n : ℕ} [NeZero n] (mask : Fin n → ℕ) (i j : Fin n) : Fin n :=
  ((List.finRange n).reverse.filter fun k ↦ relOfMask mask k i && relOfMask mask k j).headD 0

theorem infOpOfMask_def {n : ℕ} [NeZero n] (mask : Fin n → ℕ) (i j : Fin n) :
    infOpOfMask mask i j =
      ((List.finRange n).reverse.filter
        fun k ↦ relOfMask mask k i && relOfMask mask k j).headD 0 := rfl

/-- Constructs a `Lattice` on `BitPoset (relOfMask mask)` using `supOpOfMask` and `infOpOfMask`
from a single decidable conjunction of lattice axioms. -/
@[instance_reducible]
def latticeOfMask {n : ℕ} [NeZero n] (mask : Fin n → ℕ)
    (h : (∀ i : Fin n, relOfMask mask i i = true) ∧
      (∀ i j : Fin n, relOfMask mask i j = true → relOfMask mask j i = true → i = j) ∧
      (∀ i j k : Fin n, relOfMask mask i j = true → relOfMask mask j k = true →
        relOfMask mask i k = true) ∧
      (∀ i j : Fin n, relOfMask mask i (supOpOfMask mask i j) = true) ∧
      (∀ i j : Fin n, relOfMask mask j (supOpOfMask mask i j) = true) ∧
      (∀ i j k : Fin n, relOfMask mask i k = true → relOfMask mask j k = true →
        relOfMask mask (supOpOfMask mask i j) k = true) ∧
      (∀ i j : Fin n, relOfMask mask (infOpOfMask mask i j) i = true) ∧
      (∀ i j : Fin n, relOfMask mask (infOpOfMask mask i j) j = true) ∧
      (∀ i j k : Fin n, relOfMask mask k i = true → relOfMask mask k j = true →
        relOfMask mask k (infOpOfMask mask i j) = true)) :
    Lattice (BitPoset (relOfMask mask)) :=
  BitPoset.lattice (relOfMask mask) (supOpOfMask mask) (infOpOfMask mask)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

/-- Constructs a `BoundedOrder` on `BitPoset (relOfMask mask)` with `⊥ = ⟨0⟩` and
`⊤ = ⟨⟨n - 1, _⟩⟩` from a single decidable conjunction. -/
@[instance_reducible]
def boundedOrderOfMask {n : ℕ} [NeZero n] (mask : Fin n → ℕ)
    [PartialOrder (BitPoset (relOfMask mask))]
    (hle : ∀ x y : BitPoset (relOfMask mask), x ≤ y ↔ relOfMask mask x.val y.val = true)
    (h : (∀ i : Fin n, relOfMask mask 0 i = true) ∧
      (∀ i : Fin n, relOfMask mask i ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = true)) :
    BoundedOrder (BitPoset (relOfMask mask)) :=
  boundedOrder (relOfMask mask) hle 0 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ h.1 h.2

/-- Decidability of `<` on `BitPoset r` from compatibility of `≤` with `r`. -/
@[instance_reducible]
def decidableLT (r : Fin n → Fin n → Bool) [PartialOrder (BitPoset r)]
    (hle : ∀ x y : BitPoset r, x ≤ y ↔ r x.val y.val = true) :
    DecidableRel ((· < ·) : BitPoset r → BitPoset r → Prop) :=
  fun x y ↦ decidable_of_iff (r x.val y.val = true ∧ r y.val x.val ≠ true) <| by
    change (r x.val y.val = true ∧ r y.val x.val ≠ true) ↔ x < y
    rw [lt_iff_le_not_ge, hle, hle]

section ProperCompatiblePartialOrder

variable {r : Fin n → Fin n → Bool} [PartialOrder (BitPoset r)]

/-- Membership in `properIntermediateFinset` characterizes `Order.IsProperIntermediate`. -/
theorem mem_properIntermediateFinset_iff_isProperIntermediate
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b x : BitPoset r) :
    x.val ∈ properIntermediateFinset r a.val b.val ↔ IsProperIntermediate a b x := by
  rw [mem_properIntermediateFinset, isProperIntermediate_iff, lt_iff_le_not_ge, lt_iff_le_not_ge,
    hle, hle, hle, hle, Bool.not_eq_true, Bool.not_eq_true, and_assoc]

/-- Explicit bijection identifying `Order.properIntermediateSet a b` with the filtered `Finset`. -/
def properIntermediateEquivFinset
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r) :
    properIntermediateSet a b ≃ {x : Fin n // x ∈ properIntermediateFinset r a.val b.val} :=
  (equivFin r).subtypeEquiv fun x ↦
    (mem_properIntermediateFinset_iff_isProperIntermediate hle a b x).symm

@[simp, grind =] theorem properIntermediateEquivFinset_apply
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r)
    (x : properIntermediateSet a b) : (properIntermediateEquivFinset hle a b x : Fin n) =
      x.val.val :=
  rfl

@[simp, grind =] theorem properIntermediateEquivFinset_symm_apply
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r)
    (y : {x : Fin n // x ∈ properIntermediateFinset r a.val b.val}) :
    ((properIntermediateEquivFinset hle a b).symm y : BitPoset r) = ⟨y.val⟩ := rfl

/-- Computes `Nat.card (Order.properIntermediateSet a b)` via `Finset.filter`. -/
theorem natCard_properIntermediateSet_eq_card_filter
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) (a b : BitPoset r) :
    Nat.card (properIntermediateSet a b) = (properIntermediateFinset r a.val b.val).card := by
  rw [Nat.card_congr (properIntermediateEquivFinset hle a b), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Bounded-order specialization computing `Nat.card (Order.properIntermediateSet ⊥ ⊤)`. -/
theorem natCard_properIntermediateSet_bot_top_eq [BoundedOrder (BitPoset r)]
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) :
    Nat.card (properIntermediateSet (⊥ : BitPoset r) ⊤) =
      (properIntermediateFinset r (⊥ : BitPoset r).val (⊤ : BitPoset r).val).card :=
  natCard_properIntermediateSet_eq_card_filter hle ⊥ ⊤

/-- Simultaneous `(proper, minimal, maximal)` cardinality computation in a bounded `BitPoset`. -/
theorem natCard_intermediate_triple_bot_top_eq [BoundedOrder (BitPoset r)]
    (hle : ∀ u v : BitPoset r, u ≤ v ↔ r u.val v.val = true) {p mn mx : ℕ}
    (h : (properIntermediateFinset r (⊥ : BitPoset r).val (⊤ : BitPoset r).val).card = p ∧
      (minimalIntermediateFinset r (⊥ : BitPoset r).val (⊤ : BitPoset r).val).card = mn ∧
      (maximalIntermediateFinset r (⊥ : BitPoset r).val (⊤ : BitPoset r).val).card = mx) :
    Nat.card (properIntermediateSet (⊥ : BitPoset r) ⊤) = p ∧
      Nat.card (minimalIntermediateSet (⊥ : BitPoset r) ⊤) = mn ∧
      Nat.card (maximalIntermediateSet (⊥ : BitPoset r) ⊤) = mx :=
  ⟨(natCard_properIntermediateSet_bot_top_eq hle).trans h.1,
    (natCard_minimalIntermediateSet_bot_top_eq hle).trans h.2.1,
    (natCard_maximalIntermediateSet_bot_top_eq hle).trans h.2.2⟩

end ProperCompatiblePartialOrder

end BitPoset

/-! ### Concrete `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma properIntermediate_setFin2_iff (s : Set (Fin 2)) :
    IsProperIntermediate (∅ : Set (Fin 2)) Set.univ s ↔ s = {0} ∨ s = {1} := by
  rw [isProperIntermediate_iff]
  constructor
  · rintro ⟨hne, hnu⟩
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · exfalso; exact hnu.ne (by ext x; fin_cases x <;> simp [h0, h1])
    · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])
    · exact Or.inr (by ext x; fin_cases x <;> simp [h0, h1])
    · exfalso; exact hne.ne' (by ext x; fin_cases x <;> simp [h0, h1])
  · rintro (rfl | rfl)
    · exact ⟨Set.empty_ssubset.mpr (Set.singleton_nonempty 0), Set.ssubset_univ_iff.mpr fun h ↦
        by simpa using (h.symm ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ ({0} : Set (Fin 2)))⟩
    · exact ⟨Set.empty_ssubset.mpr (Set.singleton_nonempty 1), Set.ssubset_univ_iff.mpr fun h ↦
        by simpa using (h.symm ▸ Set.mem_univ (0 : Fin 2) : (0 : Fin 2) ∈ ({1} : Set (Fin 2)))⟩

private lemma not_subset_fin2 (i j : Fin 2) (hij : i ≠ j) : ¬ ({i} : Set (Fin 2)) ⊆ {j} :=
  fun h ↦ hij (by simpa using h (show i ∈ ({i} : Set (Fin 2)) from rfl))

/-- On `Set (Fin 2)`, `properIntermediateSet ∅ Set.univ = { {0}, {1} }`. -/
theorem properIntermediateSet_setFin2 :
    properIntermediateSet (∅ : Set (Fin 2)) Set.univ = {{0}, {1}} := by
  ext s; rw [mem_properIntermediateSet_iff, properIntermediate_setFin2_iff]; simp

/-- On `Set (Fin 2)`, `maximalIntermediateSet ∅ Set.univ = { {0}, {1} }`. -/
theorem maximalIntermediateSet_setFin2 :
    maximalIntermediateSet (∅ : Set (Fin 2)) Set.univ = {{0}, {1}} := by
  ext s; rw [mem_maximalIntermediateSet, isMaximalIntermediate_def]
  simp only [properIntermediate_setFin2_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨And.left, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl, fun _ hy h ↦ hy.elim id fun e ↦
      (not_subset_fin2 0 1 (by decide) (e ▸ h)).elim⟩
  · exact ⟨Or.inr rfl, fun _ hy h ↦ hy.elim (fun e ↦
      (not_subset_fin2 1 0 (by decide) (e ▸ h)).elim) id⟩

/-- On `Set (Fin 2)`, `minimalIntermediateSet ∅ Set.univ = { {0}, {1} }`. -/
theorem minimalIntermediateSet_setFin2 :
    minimalIntermediateSet (∅ : Set (Fin 2)) Set.univ = {{0}, {1}} := by
  ext s; rw [mem_minimalIntermediateSet, isMinimalIntermediate_def]
  simp only [properIntermediate_setFin2_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨And.left, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl, fun _ hy h ↦ hy.elim id fun e ↦
      (not_subset_fin2 1 0 (by decide) (e ▸ h)).elim⟩
  · exact ⟨Or.inr rfl, fun _ hy h ↦ hy.elim (fun e ↦
      (not_subset_fin2 0 1 (by decide) (e ▸ h)).elim) id⟩

/-- On `Set (Fin 2)`, `properIntermediateSet ∅ Set.univ` has cardinality `2`. -/
theorem natCard_properIntermediateSet_setFin2 :
    Nat.card (properIntermediateSet (∅ : Set (Fin 2)) Set.univ) = 2 := by
  rw [properIntermediateSet_setFin2]
  have hne : ({0} : Set (Fin 2)) ≠ {1} := fun h ↦ not_subset_fin2 0 1 (by decide) (h ▸ le_rfl)
  classical
  have heq : (({ {0}, {1} } : Set (Set (Fin 2))) : Type) ≃ Fin 2 :=
    { toFun := fun s ↦ if s.val = {0} then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨{0}, by simp⟩ else ⟨{1}, by simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ by rcases hs with rfl | rfl <;> simp [hne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On `Fin 3`, the unique maximal intermediate element between `0` and `2` is `1`. -/
theorem maximalIntermediateSet_fin3 : maximalIntermediateSet (0 : Fin 3) 2 = {1} := by
  ext x; rw [mem_maximalIntermediateSet, isMaximalIntermediate_iff]; fin_cases x <;> decide

/-- On `Fin 3`, the unique minimal intermediate element between `0` and `2` is `1`. -/
theorem minimalIntermediateSet_fin3 : minimalIntermediateSet (0 : Fin 3) 2 = {1} := by
  ext x; rw [mem_minimalIntermediateSet, isMinimalIntermediate_iff]; fin_cases x <;> decide

/-- On `Fin 4`, `1` is minimal not maximal intermediate, `2` is maximal not minimal intermediate,
and `0` is not proper intermediate between `0` and `3`. -/
theorem exists_strict_intermediate_separations_fin4 :
    IsMinimalIntermediate (0 : Fin 4) 3 1 ∧ ¬ IsMaximalIntermediate (0 : Fin 4) 3 1 ∧
      IsMaximalIntermediate (0 : Fin 4) 3 2 ∧ ¬ IsMinimalIntermediate (0 : Fin 4) 3 2 ∧
      ¬ IsProperIntermediate (0 : Fin 4) 3 0 := by
  rw [isMinimalIntermediate_iff, isMaximalIntermediate_iff, isMaximalIntermediate_iff,
    isMinimalIntermediate_iff, isProperIntermediate_iff]; decide

/-- Sharpness witness for `isMaximalIntermediate_bot_top_iff_isCoatom` on `Bool`. -/
theorem isCoatom_false_not_isMaximalIntermediate_bool :
    IsCoatom (false : Bool) ∧ ¬ IsMaximalIntermediate (⊥ : Bool) ⊤ false :=
  ⟨⟨by decide, fun b hb ↦ by cases b <;> simp_all⟩, by rw [isMaximalIntermediate_iff]; decide⟩

/-- Sharpness witness for `isMinimalIntermediate_bot_top_iff_isAtom` on `Bool`. -/
theorem isAtom_true_not_isMinimalIntermediate_bool :
    IsAtom (true : Bool) ∧ ¬ IsMinimalIntermediate (⊥ : Bool) ⊤ true :=
  ⟨⟨by decide, fun b hb ↦ by cases b <;> simp_all⟩, by rw [isMinimalIntermediate_iff]; decide⟩

namespace BitPoset

/-- Down-set bitmask encoding of the 4-element diamond `M_2` (`0 < 1, 2 < 3`). -/
def diamondMask (j : Fin 4) : ℕ := match j.val with | 0 => 1 | 1 => 3 | 2 => 5 | _ => 15

/-- Boolean order relation of the 4-element diamond `M_2`. -/
def diamondRel : Fin 4 → Fin 4 → Bool := relOfMask diamondMask

/-- Explicit join operation on the 4-element diamond `M_2`. -/
def diamondSup (i j : Fin 4) : Fin 4 :=
  if i = j then i else if i = 0 then j else if j = 0 then i else 3

/-- Explicit meet operation on the 4-element diamond `M_2`. -/
def diamondInf (i j : Fin 4) : Fin 4 :=
  if i = j then i else if i = 3 then j else if j = 3 then i else 0

/-- `Lattice` instance on the 4-element diamond `BitPoset diamondRel`. -/
instance instLatticeDiamond : Lattice (BitPoset diamondRel) :=
  BitPoset.lattice diamondRel diamondSup diamondInf (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `BoundedOrder` instance on the 4-element diamond `BitPoset diamondRel`. -/
instance instBoundedOrderDiamond : BoundedOrder (BitPoset diamondRel) :=
  BitPoset.boundedOrder diamondRel (fun _ _ ↦ Iff.rfl) 0 3 (by decide) (by decide)

/-- Decidable order relation on `BitPoset diamondRel`. -/
instance instDecidableLEDiamond :
    DecidableRel ((· ≤ ·) : BitPoset diamondRel → BitPoset diamondRel → Prop) :=
  BitPoset.decidableLE diamondRel (fun _ _ ↦ Iff.rfl)

/-- `BitPoset diamondRel` is nontrivial (`⟨0⟩ ≠ ⟨3⟩`). -/
instance instNontrivialDiamond : Nontrivial (BitPoset diamondRel) := ⟨⟨⟨0⟩, ⟨3⟩, by decide⟩⟩

/-- In the 4-element `BitPoset` diamond, there are `2` maximal intermediate elements in `(⊥, ⊤)`. -/
theorem natCard_maximalIntermediateSet_diamond :
    Nat.card (maximalIntermediateSet (⊥ : BitPoset diamondRel) ⊤) = 2 := by
  rw [natCard_maximalIntermediateSet_bot_top_eq (fun _ _ ↦ Iff.rfl)]; decide

/-- In the 4-element `BitPoset` diamond, there are `2` minimal intermediate elements in `(⊥, ⊤)`. -/
theorem natCard_minimalIntermediateSet_diamond :
    Nat.card (minimalIntermediateSet (⊥ : BitPoset diamondRel) ⊤) = 2 := by
  rw [natCard_minimalIntermediateSet_bot_top_eq (fun _ _ ↦ Iff.rfl)]; decide

/-- Down-set bitmask encoding of the 4-element crown poset (`0, 1 < 2, 3`). -/
def crownMask (j : Fin 4) : ℕ := match j.val with | 0 => 1 | 1 => 2 | 2 => 7 | _ => 11

/-- Boolean order relation of the 4-element crown poset (`0, 1 < 2, 3`). -/
def crownRel : Fin 4 → Fin 4 → Bool := relOfMask crownMask

/-- `PartialOrder` instance on the 4-element crown `BitPoset crownRel`. -/
instance instPartialOrderCrown : PartialOrder (BitPoset crownRel) :=
  BitPoset.partialOrder crownRel (by decide) (by decide) (by decide)

/-- Decidable order relation on `BitPoset crownRel`. -/
instance instDecidableLECrown :
    DecidableRel ((· ≤ ·) : BitPoset crownRel → BitPoset crownRel → Prop) :=
  BitPoset.decidableLE crownRel (fun _ _ ↦ Iff.rfl)

/-- `BitPoset crownRel` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivialCrown : Nontrivial (BitPoset crownRel) := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private lemma crown_min_ub (u : Fin 4) (hu : u = 2 ∨ u = 3) (z : BitPoset crownRel)
    (h0 : (⟨0⟩ : BitPoset crownRel) ≤ z) (h1 : (⟨1⟩ : BitPoset crownRel) ≤ z)
    (hzu : z ≤ ⟨u⟩) : z = ⟨u⟩ := by
  rcases z with ⟨z⟩; rcases hu with rfl | rfl <;> (revert h0 h1 hzu; fin_cases z <;> decide)

private lemma crown_max_lb (l : Fin 4) (hl : l = 0 ∨ l = 1) (z : BitPoset crownRel)
    (h2 : z ≤ (⟨2⟩ : BitPoset crownRel)) (h3 : z ≤ (⟨3⟩ : BitPoset crownRel))
    (hlz : ⟨l⟩ ≤ z) : z = ⟨l⟩ := by
  rcases z with ⟨z⟩; rcases hl with rfl | rfl <;> (revert h2 h3 hlz; fin_cases z <;> decide)

/-- In `BitPoset crownRel`, `{⟨0⟩, ⟨1⟩}` has distinct minimal upper bounds `⟨2⟩, ⟨3⟩`, hence no
least upper bound. -/
theorem not_exists_isLUB_crown :
    ¬ ∃ u : BitPoset crownRel, IsLUB ({⟨0⟩, ⟨1⟩} : Set (BitPoset crownRel)) u :=
  not_exists_isLUB_of_two_minimal_ub (u₁ := ⟨2⟩) (u₂ := ⟨3⟩) (by decide) (by decide) (by decide)
    (by decide) (by decide) (crown_min_ub 2 (Or.inl rfl)) (crown_min_ub 3 (Or.inr rfl))

/-- In `BitPoset crownRel`, `{⟨2⟩, ⟨3⟩}` has distinct maximal lower bounds `⟨0⟩, ⟨1⟩`, hence no
greatest lower bound. -/
theorem not_exists_isGLB_crown :
    ¬ ∃ l : BitPoset crownRel, IsGLB ({⟨2⟩, ⟨3⟩} : Set (BitPoset crownRel)) l :=
  not_exists_isGLB_of_two_maximal_lb (l₁ := ⟨0⟩) (l₂ := ⟨1⟩) (by decide) (by decide) (by decide)
    (by decide) (by decide) (crown_max_lb 0 (Or.inl rfl)) (crown_max_lb 1 (Or.inr rfl))

/-- No `SemilatticeSup` instance on `BitPoset crownRel` agrees with `instPartialOrderCrown`. -/
theorem ne_toPartialOrder_crown (s : SemilatticeSup (BitPoset crownRel)) :
    s.toPartialOrder ≠ instPartialOrderCrown :=
  ne_toPartialOrder_of_two_minimal_ub (a := ⟨0⟩) (b := ⟨1⟩) (u₁ := ⟨2⟩) (u₂ := ⟨3⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (crown_min_ub 2 (Or.inl rfl)) (crown_min_ub 3 (Or.inr rfl)) s

end BitPoset

end Witnesses

end Order
