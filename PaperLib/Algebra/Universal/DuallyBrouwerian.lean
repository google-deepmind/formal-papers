/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect

/-!
# Dually Brouwerian Join-Semilattices, Compact Congruences, and Congruence Distributivity

This module develops `Prop`-valued distributive lattices (`PaperLib.IsDistribLattice`), dually
Brouwerian join-semilattices (`PaperLib.IsDuallyBrouwerian`) and their canonical binary difference
operation `PaperLib.dualDiff`, compact-element order isomorphisms
(`PaperLib.OrderIso.isCompactElement_iff`, `PaperLib.OrderIso.compactElementOrderIso`), the
compact congruence lower-bounded join-semilattice `PaperLib.FirstOrder.Language.CompactCongruence`,
the Blok–Pigozzi Structure Theorem deducing congruence distributivity of `L.Congruence M` from dual
Brouwerianity of `CompactCongruence L M`, and concrete positive and negative separation witnesses on
`Bool`, `ZMod 2` over `FirstOrder.Language.ring`, and the 5-element modular diamond lattice
`PaperLib.DiamondM3`, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.IsDistribLattice`, `PaperLib.IsDistribLattice.toDistribLattice`,
  `PaperLib.DistribLattice.toIsDistribLattice`, `PaperLib.IsDistribLattice.toIsModularLattice`,
  `PaperLib.OrderIso.isDistribLattice`, `PaperLib.OrderIso.isDistribLattice_iff`: `Prop`-valued
  mixin for distributive lattices, bridges to `DistribLattice` and `IsModularLattice`, and
  invariance across order isomorphisms.
- `PaperLib.IsDuallyBrouwerian`, `PaperLib.dualDiff`, `PaperLib.dualDiff_le_iff`,
  `PaperLib.eq_dualDiff_iff`, `PaperLib.dualDiff_unique`, `PaperLib.sup_dualDiff`,
  `PaperLib.dualDiff_sup`: dually Brouwerian join-semilattices, canonical dual Brouwerian
  difference `dualDiff`, uniqueness, Galois connection, monotonicity, and join/difference laws.
- `PaperLib.GeneralizedCoheytingAlgebra.toIsDuallyBrouwerian`, `PaperLib.dualDiff_eq_sdiff`,
  `PaperLib.IsDuallyBrouwerian.toGeneralizedCoheytingAlgebra`,
  `PaperLib.IsDuallyBrouwerian.isDistribLattice`: equivalence with `GeneralizedCoheytingAlgebra`
  on lower-bounded lattices and distributivity of dually Brouwerian lattices.
- `PaperLib.OrderIso.isCompactElement_iff`, `PaperLib.OrderIso.compactElementOrderIso`,
  `PaperLib.IsCompactElement.exists_compact_le_of_le_sup`: preservation of compact elements and
  restriction of complete lattice order isomorphisms to compact elements, plus compact join
  decomposition in algebraic lattices.
- `PaperLib.FirstOrder.Language.CompactCongruence`,
  `PaperLib.FirstOrder.Language.CompactCongruence.principal`,
  `PaperLib.FirstOrder.Language.CompactCongruence.ofFinset`,
  `PaperLib.FirstOrder.Language.CompactCongruence.exists_finset_eq_sup_principal`,
  `PaperLib.FirstOrder.Language.Equiv.compactCongruenceOrderIso`: compact congruence
  join-semilattice, principal and finite-set constructors, finite join representation, and
  isomorphism transfer.
- `PaperLib.FirstOrder.Language.CompactCongruence.exists_compactCongruence_le_of_le_sup`,
  `PaperLib.FirstOrder.Language.CompactCongruence.dualDiff_le_iff_congruence`,
  `PaperLib.FirstOrder.Language.CompactCongruence.isDistribLattice_congruence_of_isDuallyBrouwerian`
  (extended residuation against arbitrary congruences and the Blok–Pigozzi Structure Theorem).
- `PaperLib.DiamondM3`, `PaperLib.DiamondM3.not_isDistribLattice`,
  `PaperLib.DiamondM3.not_isDuallyBrouwerian`,
  `PaperLib.FirstOrder.Language.zmod2_isDuallyBrouwerian_compactCongruence`,
  `PaperLib.FirstOrder.Language.zmod2_isDistribLattice_congruence`: positive and negative nontrivial
  witnesses separating modular, distributive, and dually Brouwerian lattices and congruences.

## References

* Adriana Balan, Alexander Kurz, *An equational approach to enriched distributivity*,
  arXiv:2112.13290 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w w'

namespace PaperLib

/-! ### Prop-Valued Distributive Lattices -/

/-- `Prop`-valued mixin asserting that a `Lattice` satisfies the distributive law
`(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)` (parallel to `IsModularLattice`). -/
class IsDistribLattice (α : Type*) [Lattice α] : Prop where
  /-- Infimum distributes over supremum: `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)`. -/
  le_sup_inf : ∀ x y z : α, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)

/-- Characterization of `IsDistribLattice` via `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)`. -/
theorem isDistribLattice_iff {α : Type*} [Lattice α] :
    IsDistribLattice α ↔ ∀ x y z : α, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) :=
  ⟨fun h ↦ h.le_sup_inf, fun h ↦ ⟨h⟩⟩

/-- Upgrade `[Lattice α] [IsDistribLattice α]` to a bundled `DistribLattice α`. -/
@[expose, instance_reducible]
def IsDistribLattice.toDistribLattice {α : Type*} [Lattice α] [IsDistribLattice α] :
    DistribLattice α where
  le_sup_inf := IsDistribLattice.le_sup_inf
namespace DistribLattice
/-- Every bundled `DistribLattice` satisfies the `Prop`-valued mixin `IsDistribLattice`. -/
instance toIsDistribLattice {α : Type*} [DistribLattice α] : IsDistribLattice α where
  le_sup_inf _ _ _ := _root_.le_sup_inf
end DistribLattice

namespace IsDistribLattice

section Lattice
variable {α : Type*} [Lattice α]
/-- Construct `IsDistribLattice α` from the dual distributive inequality
`x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem of_inf_sup_le (h : ∀ x y z : α, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)) : IsDistribLattice α :=
  let _ : DistribLattice α := DistribLattice.ofInfSupLe h
  inferInstance
variable [IsDistribLattice α]
/-- Left distributivity of join over meet: `x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)`. -/
theorem sup_inf_left (x y z : α) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) :=
  let _ : DistribLattice α := toDistribLattice; _root_.sup_inf_left x y z

/-- Right distributivity of join over meet: `(x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z)`. -/
theorem sup_inf_right (x y z : α) : (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) :=
  let _ : DistribLattice α := toDistribLattice; _root_.sup_inf_right x y z

/-- Left distributivity of meet over join: `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem inf_sup_left (x y z : α) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  let _ : DistribLattice α := toDistribLattice; _root_.inf_sup_left x y z

/-- Right distributivity of meet over join: `(x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z)`. -/
theorem inf_sup_right (x y z : α) : (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z) :=
  let _ : DistribLattice α := toDistribLattice; _root_.inf_sup_right x y z

/-- Meet-over-join inequality `x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)` in an `IsDistribLattice`. -/
theorem inf_sup_le {x y z : α} : x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z) := (inf_sup_left x y z).le

/-- Relative complement cancellation in an `IsDistribLattice`: if `x ⊓ z = y ⊓ z` and
`x ⊔ z = y ⊔ z`, then `x = y`. -/
theorem eq_of_inf_eq_sup_eq {x y z : α} (h₁ : x ⊓ z = y ⊓ z) (h₂ : x ⊔ z = y ⊔ z) : x = y :=
  let _ : DistribLattice α := toDistribLattice; _root_.eq_of_inf_eq_sup_eq h₁ h₂

/-- Every distributive lattice (`IsDistribLattice`) is modular (`IsModularLattice`). -/
instance toIsModularLattice : IsModularLattice α :=
  let _ : DistribLattice α := toDistribLattice; inferInstance

end Lattice

end IsDistribLattice
/-- Characterization of `IsDistribLattice` by left distributivity of meet over join
`x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem isDistribLattice_iff_inf_sup_left {α : Type*} [Lattice α] :
    IsDistribLattice α ↔ ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  ⟨fun _ ↦ IsDistribLattice.inf_sup_left,
   fun h ↦ IsDistribLattice.of_inf_sup_le fun x y z ↦ (h x y z).le⟩

/-- Characterization of `IsDistribLattice` by left distributivity of join over meet
`x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)`. -/
theorem isDistribLattice_iff_sup_inf_left {α : Type*} [Lattice α] :
    IsDistribLattice α ↔ ∀ x y z : α, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) :=
  ⟨fun _ ↦ IsDistribLattice.sup_inf_left, fun h ↦ ⟨fun x y z ↦ (h x y z).ge⟩⟩
namespace OrderDual
/-- Order-dual preservation of `IsDistribLattice`. -/
instance instIsDistribLattice {α : Type*} [Lattice α] [IsDistribLattice α] :
    IsDistribLattice αᵒᵈ :=
  let _ : DistribLattice α := IsDistribLattice.toDistribLattice; inferInstance
end OrderDual

namespace Prod
/-- Binary product preservation of `IsDistribLattice`. -/
instance instIsDistribLattice {α β : Type*} [Lattice α] [Lattice β] [IsDistribLattice α]
    [IsDistribLattice β] : IsDistribLattice (α × β) where
  le_sup_inf x y z := ⟨IsDistribLattice.le_sup_inf x.1 y.1 z.1,
    IsDistribLattice.le_sup_inf x.2 y.2 z.2⟩
end Prod

namespace Pi
/-- Dependent product preservation of `IsDistribLattice`. -/
instance instIsDistribLattice {ι : Type*} {α : ι → Type*} [∀ i, Lattice (α i)]
    [∀ i, IsDistribLattice (α i)] : IsDistribLattice (∀ i, α i) where
  le_sup_inf x y z i := IsDistribLattice.le_sup_inf (x i) (y i) (z i)
end Pi
/-- Transfer `IsDistribLattice` forward along an order isomorphism `e : α ≃o β`. -/
theorem OrderIso.isDistribLattice {α β : Type*} [Lattice α] [Lattice β] [IsDistribLattice α]
    (e : α ≃o β) : IsDistribLattice β where
  le_sup_inf x y z := by
    rw [← e.symm.le_iff_le, map_inf, map_sup, map_sup, map_sup, map_inf]
    exact IsDistribLattice.le_sup_inf (e.symm x) (e.symm y) (e.symm z)

/-- Order isomorphisms between lattices preserve and reflect `IsDistribLattice`. -/
theorem OrderIso.isDistribLattice_iff {α β : Type*} [Lattice α] [Lattice β] (e : α ≃o β) :
    IsDistribLattice α ↔ IsDistribLattice β :=
  ⟨fun _ ↦ OrderIso.isDistribLattice e, fun _ ↦ OrderIso.isDistribLattice e.symm⟩

/-! ### Dually Brouwerian Join-Semilattices and Dual Difference Calculus -/

/-- Pointwise uniqueness of an element witnessing the dual Brouwerian residuation law for fixed
`a, b` in a join-semilattice. -/
theorem eq_of_forall_le_iff_le_sup {α : Type*} [SemilatticeSup α] {a b d₁ d₂ : α}
    (h₁ : ∀ x : α, d₁ ≤ x ↔ a ≤ b ⊔ x) (h₂ : ∀ x : α, d₂ ≤ x ↔ a ≤ b ⊔ x) : d₁ = d₂ :=
  le_antisymm ((h₁ d₂).mpr ((h₂ d₂).mp le_rfl)) ((h₂ d₁).mpr ((h₁ d₁).mp le_rfl))

/-- A join-semilattice `α` is dually Brouwerian if for every pair `a, b : α` there exists an
element `d : α` (necessarily unique) satisfying `d ≤ x ↔ a ≤ b ⊔ x` for all `x : α`. -/
class IsDuallyBrouwerian (α : Type*) [SemilatticeSup α] : Prop where
  /-- Existence of a dual Brouwerian difference `d` for every pair `a, b : α`. -/
  exists_dualDiff : ∀ a b : α, ∃ d : α, ∀ x : α, d ≤ x ↔ a ≤ b ⊔ x

/-- Characterization of `IsDuallyBrouwerian` by pointwise existence of dual Brouwerian
differences. -/
theorem isDuallyBrouwerian_iff {α : Type*} [SemilatticeSup α] :
    IsDuallyBrouwerian α ↔ ∀ a b : α, ∃ d : α, ∀ x : α, d ≤ x ↔ a ≤ b ⊔ x :=
  ⟨fun h ↦ h.exists_dualDiff, fun h ↦ ⟨h⟩⟩

/-- Canonical dual Brouwerian difference `dualDiff a b` (the least `x` with `a ≤ b ⊔ x`) on a
dually Brouwerian join-semilattice. -/
@[expose]
noncomputable def dualDiff {α : Type*} [SemilatticeSup α] [IsDuallyBrouwerian α] (a b : α) : α :=
  (IsDuallyBrouwerian.exists_dualDiff a b).choose

section SemilatticeSup
variable {α : Type*} [SemilatticeSup α] [IsDuallyBrouwerian α]
/-- Fundamental residuation law for `dualDiff`: `dualDiff a b ≤ x ↔ a ≤ b ⊔ x`. -/
@[simp, grind =] theorem dualDiff_le_iff {a b x : α} : dualDiff a b ≤ x ↔ a ≤ b ⊔ x :=
  (IsDuallyBrouwerian.exists_dualDiff a b).choose_spec x

/-- Commuted residuation law for `dualDiff`: `dualDiff a b ≤ x ↔ a ≤ x ⊔ b`. -/
theorem dualDiff_le_iff' {a b x : α} : dualDiff a b ≤ x ↔ a ≤ x ⊔ b := by
  rw [dualDiff_le_iff, sup_comm]

/-- Characterization of `d = dualDiff a b` by the universal residuation equivalence. -/
theorem eq_dualDiff_iff {a b d : α} : d = dualDiff a b ↔ ∀ x : α, d ≤ x ↔ a ≤ b ⊔ x :=
  ⟨by rintro rfl x; exact dualDiff_le_iff,
   fun hd ↦ eq_of_forall_le_iff_le_sup hd fun _ ↦ dualDiff_le_iff⟩

/-- Symmetric characterization `dualDiff a b = d` by the universal residuation equivalence. -/
theorem dualDiff_eq_iff {a b d : α} : dualDiff a b = d ↔ ∀ x : α, d ≤ x ↔ a ≤ b ⊔ x := by
  rw [eq_comm, eq_dualDiff_iff]

/-- Uniqueness of `dualDiff a b`: any `d` satisfying `∀ x, d ≤ x ↔ a ≤ b ⊔ x` equals
`dualDiff a b`. -/
theorem dualDiff_unique {a b d : α} (h : ∀ x : α, d ≤ x ↔ a ≤ b ⊔ x) : d = dualDiff a b :=
  eq_dualDiff_iff.mpr h

/-- For each `b : α`, `fun a ↦ dualDiff a b` is left adjoint to `fun x ↦ b ⊔ x`. -/
theorem gc_dualDiff_sup (b : α) : GaloisConnection (fun a : α ↦ dualDiff a b) (b ⊔ ·) :=
  fun _ _ ↦ dualDiff_le_iff

/-- Unit of the dual Brouwerian residuation: `a ≤ b ⊔ dualDiff a b`. -/
theorem le_sup_dualDiff (a b : α) : a ≤ b ⊔ dualDiff a b := dualDiff_le_iff.mp le_rfl

/-- Upper bound `dualDiff a b ≤ a`. -/
theorem dualDiff_le_left (a b : α) : dualDiff a b ≤ a := dualDiff_le_iff.mpr le_sup_right

/-- Absorption identity `b ⊔ dualDiff a b = b ⊔ a` in any dually Brouwerian join-semilattice. -/
@[simp] theorem sup_dualDiff_self (a b : α) : b ⊔ dualDiff a b = b ⊔ a :=
  le_antisymm (sup_le le_sup_left ((dualDiff_le_left a b).trans le_sup_right))
    (sup_le le_sup_left (le_sup_dualDiff a b))

/-- Covariant monotonicity of `dualDiff` in its first argument. -/
@[gcongr] theorem dualDiff_mono_left {a₁ a₂ b : α} (ha : a₁ ≤ a₂) :
    dualDiff a₁ b ≤ dualDiff a₂ b :=
  dualDiff_le_iff.mpr (ha.trans (le_sup_dualDiff a₂ b))

/-- Contravariant antitonicity of `dualDiff` in its second argument. -/
@[gcongr] theorem dualDiff_anti_right {a b₁ b₂ : α} (hb : b₁ ≤ b₂) :
    dualDiff a b₂ ≤ dualDiff a b₁ :=
  dualDiff_le_iff.mpr ((le_sup_dualDiff a b₁).trans (sup_le_sup_right hb _))

/-- Combined variance of `dualDiff`: monotone in the first argument and antitone in the second. -/
@[gcongr] theorem dualDiff_mono {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    dualDiff a₁ b₁ ≤ dualDiff a₂ b₂ :=
  (dualDiff_mono_left ha).trans (dualDiff_anti_right hb)

/-- Left join-additivity of `dualDiff`: `dualDiff (a₁ ⊔ a₂) b = dualDiff a₁ b ⊔ dualDiff a₂ b`. -/
@[simp] theorem sup_dualDiff (a₁ a₂ b : α) :
    dualDiff (a₁ ⊔ a₂) b = dualDiff a₁ b ⊔ dualDiff a₂ b :=
  (dualDiff_unique fun _ ↦ by rw [sup_le_iff, dualDiff_le_iff, dualDiff_le_iff, sup_le_iff]).symm

/-- Iterated difference law: `dualDiff a (b₁ ⊔ b₂) = dualDiff (dualDiff a b₁) b₂`. -/
theorem dualDiff_sup (a b₁ b₂ : α) : dualDiff a (b₁ ⊔ b₂) = dualDiff (dualDiff a b₁) b₂ :=
  (dualDiff_unique fun _ ↦ by rw [dualDiff_le_iff, dualDiff_le_iff, sup_assoc]).symm

/-- Right-commutativity of iterated `dualDiff`. -/
theorem dualDiff_right_comm (a b₁ b₂ : α) :
    dualDiff (dualDiff a b₁) b₂ = dualDiff (dualDiff a b₂) b₁ := by
  rw [← dualDiff_sup, sup_comm, dualDiff_sup]

/-- Subadditivity (triangle inequality) of `dualDiff`:
`dualDiff a c ≤ dualDiff a b ⊔ dualDiff b c`. -/
theorem dualDiff_triangle (a b c : α) : dualDiff a c ≤ dualDiff a b ⊔ dualDiff b c :=
  dualDiff_le_iff.mpr <| calc
    a ≤ b ⊔ dualDiff a b := le_sup_dualDiff a b
    _ ≤ (c ⊔ dualDiff b c) ⊔ dualDiff a b := sup_le_sup_right (le_sup_dualDiff b c) _
    _ = c ⊔ (dualDiff a b ⊔ dualDiff b c) := by ac_rfl

end SemilatticeSup

section OrderBot
variable {α : Type*} [SemilatticeSup α] [OrderBot α] [IsDuallyBrouwerian α]
/-- Vanishing criterion on a lower-bounded dually Brouwerian join-semilattice:
`dualDiff a b = ⊥ ↔ a ≤ b`. -/
@[simp, grind =] theorem dualDiff_eq_bot_iff {a b : α} : dualDiff a b = ⊥ ↔ a ≤ b := by
  rw [← le_bot_iff, dualDiff_le_iff, sup_bot_eq]

/-- Self-difference vanishes: `dualDiff a a = ⊥`. -/
@[simp] theorem dualDiff_self (a : α) : dualDiff a a = ⊥ := dualDiff_eq_bot_iff.mpr le_rfl

/-- Difference from `⊥` vanishes: `dualDiff ⊥ b = ⊥`. -/
@[simp] theorem bot_dualDiff (b : α) : dualDiff (⊥ : α) b = ⊥ := dualDiff_eq_bot_iff.mpr bot_le

/-- Difference modulo `⊥` is the identity: `dualDiff a ⊥ = a`. -/
@[simp] theorem dualDiff_bot (a : α) : dualDiff a ⊥ = a :=
  le_antisymm (dualDiff_le_left a ⊥) (by simpa only [bot_sup_eq] using le_sup_dualDiff a ⊥)

end OrderBot

namespace Prod
/-- Binary product of dually Brouwerian join-semilattices is dually Brouwerian. -/
instance instIsDuallyBrouwerian {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    [IsDuallyBrouwerian α] [IsDuallyBrouwerian β] : IsDuallyBrouwerian (α × β) where
  exists_dualDiff p q := ⟨(dualDiff p.1 q.1, dualDiff p.2 q.2), fun x ↦ by
    change dualDiff p.1 q.1 ≤ x.1 ∧ dualDiff p.2 q.2 ≤ x.2 ↔ p.1 ≤ q.1 ⊔ x.1 ∧ p.2 ≤ q.2 ⊔ x.2
    rw [dualDiff_le_iff, dualDiff_le_iff]⟩
end Prod

namespace Pi
/-- Dependent product of dually Brouwerian join-semilattices is dually Brouwerian. -/
instance instIsDuallyBrouwerian {ι : Type*} {α : ι → Type*} [∀ i, SemilatticeSup (α i)]
    [∀ i, IsDuallyBrouwerian (α i)] : IsDuallyBrouwerian (∀ i, α i) where
  exists_dualDiff f g := ⟨fun i ↦ dualDiff (f i) (g i), fun x ↦ by
    simp only [Pi.le_def, Pi.sup_apply, dualDiff_le_iff]⟩
end Pi

/-- Transfer `IsDuallyBrouwerian` forward along an order isomorphism `e : α ≃o β` between
join-semilattices. -/
theorem OrderIso.isDuallyBrouwerian {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    [IsDuallyBrouwerian α] (e : α ≃o β) : IsDuallyBrouwerian β where
  exists_dualDiff a b := ⟨e (dualDiff (e.symm a) (e.symm b)), fun x ↦ by
    rw [← e.le_symm_apply, dualDiff_le_iff, ← map_sup, e.symm.le_iff_le]⟩

/-- Order isomorphisms between join-semilattices preserve and reflect `IsDuallyBrouwerian`. -/
theorem OrderIso.isDuallyBrouwerian_iff {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    (e : α ≃o β) : IsDuallyBrouwerian α ↔ IsDuallyBrouwerian β :=
  ⟨fun _ ↦ OrderIso.isDuallyBrouwerian e, fun _ ↦ OrderIso.isDuallyBrouwerian e.symm⟩

/-- Every order isomorphism `e : α ≃o β` between dually Brouwerian join-semilattices commutes with
`dualDiff`. -/
theorem OrderIso.map_dualDiff {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    [IsDuallyBrouwerian α] [IsDuallyBrouwerian β] (e : α ≃o β) (a b : α) :
    e (dualDiff a b) = dualDiff (e a) (e b) :=
  dualDiff_unique fun x ↦ by
    rw [← e.le_symm_apply, dualDiff_le_iff, ← e.le_symm_apply, map_sup, OrderIso.symm_apply_apply]

namespace GeneralizedCoheytingAlgebra
/-- Every `GeneralizedCoheytingAlgebra` is dually Brouwerian via its co-Heyting difference `\`. -/
instance toIsDuallyBrouwerian {α : Type*}
    [GeneralizedCoheytingAlgebra α] : IsDuallyBrouwerian α where
  exists_dualDiff a b := ⟨a \ b, fun x ↦ GeneralizedCoheytingAlgebra.sdiff_le_iff a b x⟩
end GeneralizedCoheytingAlgebra
/-- On any `GeneralizedCoheytingAlgebra`, `dualDiff a b` coincides with the co-Heyting difference
`a \ b`. -/
theorem dualDiff_eq_sdiff {α : Type*} [GeneralizedCoheytingAlgebra α] (a b : α) :
    dualDiff a b = a \ b :=
  (dualDiff_unique fun _ ↦ _root_.sdiff_le_iff).symm

/-- Upgrade a dually Brouwerian lower-bounded lattice to a `GeneralizedCoheytingAlgebra` with
`sdiff := dualDiff`. -/
@[expose, instance_reducible]
noncomputable def IsDuallyBrouwerian.toGeneralizedCoheytingAlgebra {α : Type*} [Lattice α]
    [OrderBot α] [IsDuallyBrouwerian α] : GeneralizedCoheytingAlgebra α where
  sdiff := dualDiff
  sdiff_le_iff _ _ _ := dualDiff_le_iff

/-- Every lattice whose underlying join-semilattice is dually Brouwerian is distributive
(`IsDistribLattice`). -/
theorem IsDuallyBrouwerian.isDistribLattice {α : Type*} [Lattice α] [IsDuallyBrouwerian α] :
    IsDistribLattice α := by
  refine IsDistribLattice.of_inf_sup_le fun a b c ↦ ?_
  have hle : a ⊓ (b ⊔ c) ≤ b ⊔ (a ⊓ c) := by
    rw [← dualDiff_le_iff]
    exact le_inf ((dualDiff_le_left _ b).trans inf_le_left) (dualDiff_le_iff.mpr inf_le_right)
  rw [sup_comm (a ⊓ b) (a ⊓ c), ← dualDiff_le_iff]
  exact le_inf ((dualDiff_le_left _ _).trans inf_le_left)
    (dualDiff_le_iff.mpr (hle.trans (sup_comm b (a ⊓ c)).le))

/-! ### Compact Elements under Order Isomorphisms and Algebraic Join Decomposition -/

private lemma orderIso_isCompactElement {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {x : α} (hx : IsCompactElement x) : IsCompactElement (e x) := by
  intro s u hsne hsdir hlu hle
  have hlu' : IsLUB (e.symm '' s) (e.symm u) := by
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact e.symm.monotone (hlu.1 hy)
    · rw [OrderIso.symm_apply_le]
      exact hlu.2 fun y hy ↦ (OrderIso.symm_apply_le e).mp (ha ⟨y, hy, rfl⟩)
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hx _ (e.symm u) (hsne.image e.symm)
    (hsdir.mono_comp fun _ _ h ↦ e.symm.monotone h) hlu' ((OrderIso.le_symm_apply e).mpr hle)
  exact ⟨z, hz, (OrderIso.le_symm_apply e).mp hy⟩

/-- Order isomorphisms between preorders preserve and reflect compact elements. -/
@[simp] theorem OrderIso.isCompactElement_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {x : α} : IsCompactElement (e x) ↔ IsCompactElement x :=
  ⟨fun hx ↦ e.symm_apply_apply x ▸ orderIso_isCompactElement e.symm hx,
   fun hx ↦ orderIso_isCompactElement e hx⟩

/-- Restriction of a complete-lattice order isomorphism `e : α ≃o β` to an order isomorphism
`{x : α // IsCompactElement x} ≃o {y : β // IsCompactElement y}` between compact elements. -/
@[expose]
def OrderIso.compactElementOrderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) : {x : α // IsCompactElement x} ≃o {y : β // IsCompactElement y} where
  toFun x := ⟨e x.val, (OrderIso.isCompactElement_iff e).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (OrderIso.isCompactElement_iff e.symm).mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff

/-- Underlying value of `e.compactElementOrderIso x` is `e x.1`. -/
@[simp] theorem OrderIso.coe_compactElementOrderIso_apply {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (e : α ≃o β) (x : {x : α // IsCompactElement x}) :
    (OrderIso.compactElementOrderIso e x : β) = e x.val := rfl

/-- Underlying value of `e.compactElementOrderIso.symm y` is `e.symm y.1`. -/
@[simp] theorem OrderIso.coe_compactElementOrderIso_symm_apply {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (e : α ≃o β) (y : {y : β // IsCompactElement y}) :
    ((OrderIso.compactElementOrderIso e).symm y : α) = e.symm y.val := rfl

/-- `OrderIso.compactElementOrderIso` sends the identity order isomorphism to the identity. -/
@[simp] theorem OrderIso.compactElementOrderIso_refl (α : Type*) [CompleteLattice α] :
    OrderIso.compactElementOrderIso (OrderIso.refl α) =
      OrderIso.refl {x : α // IsCompactElement x} := by
  ext; rfl

/-- `OrderIso.compactElementOrderIso` commutes with inversion `OrderIso.symm`. -/
@[simp] theorem OrderIso.compactElementOrderIso_symm {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (e : α ≃o β) :
    OrderIso.compactElementOrderIso e.symm = (OrderIso.compactElementOrderIso e).symm := by ext; rfl

/-- Functoriality of `OrderIso.compactElementOrderIso` under composition of order isomorphisms. -/
theorem OrderIso.compactElementOrderIso_trans {α β γ : Type*} [CompleteLattice α]
    [CompleteLattice β] [CompleteLattice γ] (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    OrderIso.compactElementOrderIso (e₁.trans e₂) =
      (OrderIso.compactElementOrderIso e₁).trans (OrderIso.compactElementOrderIso e₂) := by
  ext; rfl

/-- In any compactly generated complete lattice, if a compact element `k` lies below `b ⊔ c`, then
`k ≤ b₀ ⊔ c₀` for some compact elements `b₀ ≤ b` and `c₀ ≤ c`. -/
theorem IsCompactElement.exists_compact_le_of_le_sup {α : Type*} [CompleteLattice α]
    [IsCompactlyGenerated α] {k b c : α} (hk : IsCompactElement k) (h : k ≤ b ⊔ c) :
    ∃ b₀ c₀ : α,
      IsCompactElement b₀ ∧ IsCompactElement c₀ ∧ b₀ ≤ b ∧ c₀ ≤ c ∧ k ≤ b₀ ⊔ c₀ := by
  let S : Set α :=
    {u | ∃ b₀ c₀ : α, IsCompactElement b₀ ∧ IsCompactElement c₀ ∧ b₀ ≤ b ∧ c₀ ≤ c ∧ u = b₀ ⊔ c₀}
  have hne : S.Nonempty :=
    ⟨⊥, ⊥, ⊥, IsCompactElement.bot, IsCompactElement.bot, bot_le, bot_le, (sup_bot_eq ⊥).symm⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨b₁, c₁, hb₁c, hc₁c, hb₁, hc₁, rfl⟩ _ ⟨b₂, c₂, hb₂c, hc₂c, hb₂, hc₂, rfl⟩
    exact ⟨(b₁ ⊔ b₂) ⊔ (c₁ ⊔ c₂),
      ⟨b₁ ⊔ b₂, c₁ ⊔ c₂, hb₁c.sup hb₂c, hc₁c.sup hc₂c, sup_le hb₁ hb₂, sup_le hc₁ hc₂, rfl⟩,
      sup_le_sup le_sup_left le_sup_left, sup_le_sup le_sup_right le_sup_right⟩
  have hsSup : sSup S = b ⊔ c := by
    refine le_antisymm (sSup_le ?_) (sup_le ?_ ?_)
    · rintro _ ⟨b₀, c₀, -, -, hb₀, hc₀, rfl⟩; exact sup_le_sup hb₀ hc₀
    · conv_lhs => rw [← sSup_compact_le_eq b]
      exact sSup_le fun b₀ ⟨hb₀c, hb₀⟩ ↦
        le_sSup ⟨b₀, ⊥, hb₀c, IsCompactElement.bot, hb₀, bot_le, (sup_bot_eq b₀).symm⟩
    · conv_lhs => rw [← sSup_compact_le_eq c]
      exact sSup_le fun c₀ ⟨hc₀c, hc₀⟩ ↦
        le_sSup ⟨⊥, c₀, IsCompactElement.bot, hc₀c, bot_le, hc₀, (bot_sup_eq c₀).symm⟩
  rw [← hsSup] at h
  obtain ⟨_, ⟨b₀, c₀, hb₀c, hc₀c, hb₀, hc₀, rfl⟩, hk_le⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le k).mp hk S hne hdir h
  exact ⟨b₀, c₀, hb₀c, hc₀c, hb₀, hc₀, hk_le⟩

/-! ### The Compact Congruence Semilattice $\mathrm{Con}_\omega(M)$ and Blok–Pigozzi Theorem -/

namespace FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder _root_.FirstOrder.Language

/-- The lower-bounded join-semilattice `CompactCongruence L M` (`\mathrm{Con}_\omega(M)`) of
compact (equivalently, finitely generated) `L`-congruences on an `L`-structure `M`. -/
@[expose]
def CompactCongruence (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  {c : L.Congruence M // IsCompactElement c}

namespace CompactCongruence

section Semilattice
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Underlying bundled `L.Congruence M` of a compact congruence. -/
@[expose, coe] def toCongruence (θ : CompactCongruence L M) : L.Congruence M := θ.val

/-- Canonical coercion from `CompactCongruence L M` to `L.Congruence M`. -/
instance instCoeOut : CoeOut (CompactCongruence L M) (L.Congruence M) := ⟨toCongruence⟩

/-- Coercion from `CompactCongruence L M` to `L.Congruence M` is injective. -/
theorem coe_injective : Function.Injective ((↑) : CompactCongruence L M → L.Congruence M) :=
  fun _ _ h ↦ Subtype.ext h

/-- Two compact congruences are equal iff their underlying congruences in `L.Congruence M` are
equal. -/
@[ext] theorem ext {θ₁ θ₂ : CompactCongruence L M}
    (h : (θ₁ : L.Congruence M) = (θ₂ : L.Congruence M)) : θ₁ = θ₂ := Subtype.ext h

/-- Coercing a compact congruence built from `⟨c, hc⟩` recovers `c`. -/
@[simp, norm_cast] theorem coe_mk (c : L.Congruence M) (hc : IsCompactElement c) :
    ((⟨c, hc⟩ : CompactCongruence L M) : L.Congruence M) = c := rfl

/-- Two compact congruences coerce to equal congruences iff they are equal. -/
@[simp, norm_cast, grind =] theorem coe_inj {θ₁ θ₂ : CompactCongruence L M} :
    (θ₁ : L.Congruence M) = (θ₂ : L.Congruence M) ↔ θ₁ = θ₂ := Subtype.ext_iff.symm

/-- Every `θ : CompactCongruence L M` coerces to a compact element of `L.Congruence M`. -/
@[simp] theorem coe_isCompactElement (θ : CompactCongruence L M) :
    IsCompactElement (θ : L.Congruence M) := θ.property

/-- Join-semilattice structure on `CompactCongruence L M` ordered by congruence inclusion and
equipped with binary congruence join. -/
instance instSemilatticeSup : SemilatticeSup (CompactCongruence L M) where
  le θ₁ θ₂ := (θ₁ : L.Congruence M) ≤ (θ₂ : L.Congruence M)
  lt θ₁ θ₂ := (θ₁ : L.Congruence M) < (θ₂ : L.Congruence M)
  le_refl θ := le_refl (θ : L.Congruence M)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  sup θ₁ θ₂ := ⟨(θ₁ : L.Congruence M) ⊔ (θ₂ : L.Congruence M), θ₁.property.sup θ₂.property⟩
  le_sup_left θ₁ θ₂ := le_sup_left (a := (θ₁ : L.Congruence M)) (b := (θ₂ : L.Congruence M))
  le_sup_right θ₁ θ₂ := le_sup_right (a := (θ₁ : L.Congruence M)) (b := (θ₂ : L.Congruence M))
  sup_le _ _ _ := sup_le

/-- Least compact congruence `⊥` (the equality congruence on `M`). -/
instance instOrderBot : OrderBot (CompactCongruence L M) where
  bot := ⟨⊥, IsCompactElement.bot⟩
  bot_le θ := bot_le (a := (θ : L.Congruence M))

/-- `CompactCongruence L M` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (CompactCongruence L M) := ⟨⊥⟩

/-- Coercion sends `⊥ : CompactCongruence L M` to `⊥ : L.Congruence M`. -/
@[simp, norm_cast, grind =] theorem coe_bot :
    ((⊥ : CompactCongruence L M) : L.Congruence M) = ⊥ := rfl

/-- Coercion preserves binary joins `θ₁ ⊔ θ₂`. -/
@[simp, norm_cast, grind =] theorem coe_sup (θ₁ θ₂ : CompactCongruence L M) :
    ((θ₁ ⊔ θ₂ : CompactCongruence L M) : L.Congruence M) =
      (θ₁ : L.Congruence M) ⊔ (θ₂ : L.Congruence M) := rfl

/-- Coercion preserves and reflects the partial order `≤` on `CompactCongruence L M`. -/
@[simp, norm_cast, grind =] theorem coe_le_coe {θ₁ θ₂ : CompactCongruence L M} :
    (θ₁ : L.Congruence M) ≤ (θ₂ : L.Congruence M) ↔ θ₁ ≤ θ₂ := Iff.rfl

/-- Coercion preserves and reflects the strict order `<` on `CompactCongruence L M`. -/
@[simp, norm_cast, grind =] theorem coe_lt_coe {θ₁ θ₂ : CompactCongruence L M} :
    (θ₁ : L.Congruence M) < (θ₂ : L.Congruence M) ↔ θ₁ < θ₂ := Iff.rfl

/-- A compact congruence coerces to `⊥ : L.Congruence M` iff it equals `⊥`. -/
@[simp, grind =] theorem coe_eq_bot_iff {θ : CompactCongruence L M} :
    (θ : L.Congruence M) = ⊥ ↔ θ = ⊥ := by
  rw [← coe_bot (L := L) (M := M), coe_inj]

/-- Coercion to `L.Congruence M` commutes with finitary `Finset.sup` joins. -/
@[simp, norm_cast] theorem coe_finsetSup {ι : Type*} (s : Finset ι)
    (f : ι → CompactCongruence L M) :
    ((s.sup f : CompactCongruence L M) : L.Congruence M) =
      s.sup fun i ↦ (f i : L.Congruence M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.sup_insert, coe_sup, ih, Finset.sup_insert]

/-- Principal compact congruence on `M` generated by a single pair `(a, b)`. -/
@[expose]
def principal (a b : M) : CompactCongruence L M :=
  ⟨Congruence.principal a b, Congruence.isCompactElement_principal a b⟩

/-- Underlying congruence of `CompactCongruence.principal a b` is `Congruence.principal a b`. -/
@[simp, grind =] theorem coe_principal (a b : M) :
    ((principal a b : CompactCongruence L M) : L.Congruence M) = Congruence.principal a b := rfl

/-- The principal compact congruence generated by a diagonal pair `(a, a)` is `⊥`. -/
@[simp, grind =] theorem principal_self (a : M) :
    CompactCongruence.principal (L := L) a a = (⊥ : CompactCongruence L M) :=
  ext (Congruence.principal_self a)

/-- Symmetry of principal compact congruences: `principal a b = principal b a`. -/
theorem principal_symm (a b : M) : principal (L := L) a b = principal b a :=
  ext <| le_antisymm
    (Congruence.principal_le_iff.mpr
      ((Congruence.principal b a).symm (Congruence.self_principal b a)))
    (Congruence.principal_le_iff.mpr
      ((Congruence.principal a b).symm (Congruence.self_principal a b)))

/-- Universal property of `principal a b` in `CompactCongruence L M`: `principal a b ≤ θ` iff `θ`
relates `a` and `b`. -/
@[simp, grind =] theorem principal_le_iff {a b : M} {θ : CompactCongruence L M} :
    principal a b ≤ θ ↔ (θ : L.Congruence M) a b := by
  rw [← coe_le_coe, coe_principal, Congruence.principal_le_iff]

/-- `CompactCongruence L M` is a subsingleton if and only if `M` is a subsingleton. -/
theorem subsingleton_iff : Subsingleton (CompactCongruence L M) ↔ Subsingleton M := by
  refine ⟨fun _ ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hbot : principal (L := L) x y = ⊥ := Subsingleton.elim _ _
    have hrel : (⊥ : L.Congruence M) x y := by
      rw [← coe_bot (L := L) (M := M), ← hbot, coe_principal]
      exact Congruence.self_principal x y
    exact Congruence.bot_rel.mp hrel
  · have : Subsingleton (L.Congruence M) := inferInstance
    exact coe_injective.subsingleton

/-- `CompactCongruence L M` is nontrivial if and only if `M` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (CompactCongruence L M) ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_subsingleton_iff_nontrivial]

/-- On a subsingleton carrier `M`, `CompactCongruence L M` is a subsingleton. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (CompactCongruence L M) :=
  subsingleton_iff.mpr inferInstance

/-- On a nontrivial carrier `M`, `CompactCongruence L M` is nontrivial. -/
instance instNontrivial [Nontrivial M] : Nontrivial (CompactCongruence L M) :=
  nontrivial_iff.mpr inferInstance

/-- Compact congruence generated by a finite set of pairs `F : Finset (M × M)`. -/
@[expose]
def ofFinset (F : Finset (M × M)) : CompactCongruence L M :=
  ⟨Congruence.conGenSet (↑F), Congruence.isCompactElement_conGenSet_of_finite F.finite_toSet⟩

/-- Underlying congruence of `ofFinset F` is `Congruence.conGenSet (↑F)`. -/
@[simp, grind =] theorem coe_ofFinset (F : Finset (M × M)) :
    ((ofFinset F : CompactCongruence L M) : L.Congruence M) = Congruence.conGenSet (↑F) := rfl

/-- Universal property of `ofFinset F`: `ofFinset F ≤ θ` iff `θ` relates every pair in `F`. -/
@[grind =] theorem ofFinset_le_iff {F : Finset (M × M)} {θ : CompactCongruence L M} :
    ofFinset F ≤ θ ↔ ∀ p ∈ F, (θ : L.Congruence M) p.1 p.2 := by
  rw [← coe_le_coe, coe_ofFinset, Congruence.conGenSet_le_iff]
  simp only [Finset.mem_coe]

/-- The compact congruence generated by the empty `Finset` is `⊥`. -/
@[simp] theorem ofFinset_empty : ofFinset (L := L) (∅ : Finset (M × M)) = ⊥ := ext (by simp)

/-- `ofFinset {(a, b)}` coincides with the principal compact congruence `principal a b`. -/
theorem ofFinset_singleton (a b : M) : ofFinset (L := L) {(a, b)} = principal a b :=
  ext (by simp [Congruence.conGenSet_singleton])

/-- `ofFinset F` equals the finitary join `F.sup fun p ↦ principal p.1 p.2`. -/
theorem ofFinset_eq_sup_principal (F : Finset (M × M)) :
    ofFinset (L := L) F = F.sup fun p ↦ principal p.1 p.2 := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ ?_)
  · rw [ofFinset_le_iff]
    intro p hp
    exact (coe_le_coe.mpr (Finset.le_sup (f := fun q : M × M ↦ principal (L := L) q.1 q.2) hp))
      (Congruence.self_principal p.1 p.2)
  · rw [principal_le_iff, coe_ofFinset]
    exact Congruence.le_conGenSet_of_mem hp

/-- Every compact congruence on `M` is of the form `ofFinset F` for some `F : Finset (M × M)`. -/
theorem ofFinset_surjective : Function.Surjective (ofFinset (L := L) (M := M)) := fun θ ↦ by
  obtain ⟨F, hF⟩ := Congruence.isCompactElement_iff_exists_finset.mp θ.coe_isCompactElement
  exact ⟨F, ext hF⟩

/-- Every compact congruence `θ : L.CompactCongruence M` is a finitary join of principal compact
congruences over a `Finset (M × M)`. -/
theorem exists_finset_eq_sup_principal (θ : CompactCongruence L M) :
    ∃ F : Finset (M × M), θ = F.sup fun p ↦ principal p.1 p.2 := by
  obtain ⟨F, rfl⟩ := ofFinset_surjective θ
  exact ⟨F, ofFinset_eq_sup_principal F⟩

/-! #### Extended Residuation and Blok–Pigozzi Structure Theorem -/

/-- Two-sided algebraic compactness reduction in `L.Congruence M`: if `(θ : L.Congruence M) ≤ β ⊔ χ`
for arbitrary `β, χ : L.Congruence M`, then `θ ≤ b₀ ⊔ c₀` for some compact congruences
`b₀ ≤ β` and `c₀ ≤ χ`. -/
theorem exists_compactCongruence_le_of_le_sup_sup {θ : CompactCongruence L M}
    {β χ : L.Congruence M} (h : (θ : L.Congruence M) ≤ β ⊔ χ) :
    ∃ b₀ c₀ : CompactCongruence L M,
      (b₀ : L.Congruence M) ≤ β ∧ (c₀ : L.Congruence M) ≤ χ ∧ θ ≤ b₀ ⊔ c₀ := by
  obtain ⟨b₀, c₀, hb₀c, hc₀c, hb₀, hc₀, hle⟩ :=
    IsCompactElement.exists_compact_le_of_le_sup θ.coe_isCompactElement h
  exact ⟨⟨b₀, hb₀c⟩, ⟨c₀, hc₀c⟩, hb₀, hc₀, hle⟩

/-- Algebraic compactness reduction when the first summand `ψ` is compact: if
`(θ : L.Congruence M) ≤ (ψ : L.Congruence M) ⊔ χ` for an arbitrary congruence
`χ : L.Congruence M`, then `θ ≤ ψ ⊔ ξ` for some compact congruence `ξ` with
`(ξ : L.Congruence M) ≤ χ`. -/
theorem exists_compactCongruence_le_of_le_sup {θ ψ : CompactCongruence L M} {χ : L.Congruence M}
    (h : (θ : L.Congruence M) ≤ (ψ : L.Congruence M) ⊔ χ) :
    ∃ ξ : CompactCongruence L M, (ξ : L.Congruence M) ≤ χ ∧ θ ≤ ψ ⊔ ξ := by
  obtain ⟨b₀, ξ, hb₀, hξ, hle⟩ := exists_compactCongruence_le_of_le_sup_sup h
  exact ⟨ξ, hξ, hle.trans (sup_le_sup_right (coe_le_coe.mp hb₀) ξ)⟩

/-- Extended dual Brouwerian residuation law against *arbitrary* congruences: when
`CompactCongruence L M` is dually Brouwerian, `((dualDiff θ ψ : CompactCongruence L M) :
L.Congruence M) ≤ χ ↔ (θ : L.Congruence M) ≤ (ψ : L.Congruence M) ⊔ χ` holds for every
(not necessarily compact) congruence `χ : L.Congruence M`. -/
theorem dualDiff_le_iff_congruence [IsDuallyBrouwerian (CompactCongruence L M)]
    {θ ψ : CompactCongruence L M} {χ : L.Congruence M} :
    ((dualDiff θ ψ : CompactCongruence L M) : L.Congruence M) ≤ χ ↔
      (θ : L.Congruence M) ≤ (ψ : L.Congruence M) ⊔ χ := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hunit :
        (θ : L.Congruence M) ≤
          (ψ : L.Congruence M) ⊔ ((dualDiff θ ψ : CompactCongruence L M) : L.Congruence M) := by
      rw [← coe_sup, coe_le_coe]; exact le_sup_dualDiff θ ψ
    exact hunit.trans (sup_le_sup_left hle _)
  · obtain ⟨ξ, hξ, hθ⟩ := exists_compactCongruence_le_of_le_sup hle
    exact (coe_le_coe.mpr (dualDiff_le_iff.mpr hθ)).trans hξ

/-- **Blok–Pigozzi Structure Theorem**: for any first-order language `L` and any `L`-structure `M`,
if the compact congruence join-semilattice `CompactCongruence L M` is dually Brouwerian, then the
full congruence lattice `L.Congruence M` is distributive (`IsDistribLattice`). -/
theorem isDistribLattice_congruence_of_isDuallyBrouwerian
    [IsDuallyBrouwerian (CompactCongruence L M)] : IsDistribLattice (L.Congruence M) := by
  refine IsDistribLattice.of_inf_sup_le fun α β γ ↦ ?_
  rw [le_iff_forall_isCompactElement]
  intro k hk hk_le
  let a₀ : CompactCongruence L M := ⟨k, hk⟩
  have ha₀_α : (a₀ : L.Congruence M) ≤ α := hk_le.trans inf_le_left
  have ha₀_βγ : (a₀ : L.Congruence M) ≤ β ⊔ γ := hk_le.trans inf_le_right
  obtain ⟨b₀, c₀, hb₀, hc₀, ha₀_bc⟩ := exists_compactCongruence_le_of_le_sup_sup ha₀_βγ
  let d₁ : CompactCongruence L M := dualDiff a₀ b₀
  have hd₁_inf : (d₁ : L.Congruence M) ≤ α ⊓ γ :=
    le_inf ((coe_le_coe.mpr (dualDiff_le_left a₀ b₀)).trans ha₀_α)
      ((coe_le_coe.mpr (dualDiff_le_iff.mpr ha₀_bc)).trans hc₀)
  have ha₀_d₁b₀ : a₀ ≤ d₁ ⊔ b₀ := by rw [sup_comm]; exact le_sup_dualDiff a₀ b₀
  let d₂ : CompactCongruence L M := dualDiff a₀ d₁
  have hd₂_inf : (d₂ : L.Congruence M) ≤ α ⊓ β :=
    le_inf ((coe_le_coe.mpr (dualDiff_le_left a₀ d₁)).trans ha₀_α)
      ((coe_le_coe.mpr (dualDiff_le_iff.mpr ha₀_d₁b₀)).trans hb₀)
  have hunit : (a₀ : L.Congruence M) ≤ (d₁ : L.Congruence M) ⊔ (d₂ : L.Congruence M) := by
    rw [← coe_sup, coe_le_coe]; exact le_sup_dualDiff a₀ d₁
  rw [sup_comm (α ⊓ β) (α ⊓ γ)]
  exact hunit.trans (sup_le_sup hd₁_inf hd₂_inf)

end Semilattice

end CompactCongruence

section CompactCongruenceTransfer
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- Order isomorphism `CompactCongruence L M ≃o CompactCongruence L N` induced by an
`L`-isomorphism `e : M ≃[L] N` via `e.congruenceOrderIso`. -/
@[expose]
def Equiv.compactCongruenceOrderIso (e : M ≃[L] N) :
    CompactCongruence L M ≃o CompactCongruence L N :=
  OrderIso.compactElementOrderIso e.congruenceOrderIso

/-- Underlying congruence of `e.compactCongruenceOrderIso θ` is `e.congruenceOrderIso θ`. -/
@[simp, grind =] theorem Equiv.coe_compactCongruenceOrderIso_apply (e : M ≃[L] N)
    (θ : CompactCongruence L M) :
    ((Equiv.compactCongruenceOrderIso e θ : CompactCongruence L N) : L.Congruence N) =
      e.congruenceOrderIso θ := rfl

/-- Underlying congruence of `e.compactCongruenceOrderIso.symm ψ` is
`e.congruenceOrderIso.symm ψ`. -/
@[simp, grind =] theorem Equiv.coe_compactCongruenceOrderIso_symm_apply (e : M ≃[L] N)
    (ψ : CompactCongruence L N) :
    (((Equiv.compactCongruenceOrderIso e).symm ψ : CompactCongruence L M) : L.Congruence M) =
      e.congruenceOrderIso.symm ψ := rfl

/-- `Equiv.compactCongruenceOrderIso` sends `Equiv.refl L M` to the identity order isomorphism. -/
@[simp] theorem Equiv.compactCongruenceOrderIso_refl :
    Equiv.compactCongruenceOrderIso (_root_.FirstOrder.Language.Equiv.refl L M) =
      OrderIso.refl (CompactCongruence L M) := by
  ext c x y; rfl

/-- `Equiv.compactCongruenceOrderIso` commutes with inversion `Equiv.symm`. -/
@[simp] theorem Equiv.compactCongruenceOrderIso_symm (e : M ≃[L] N) :
    Equiv.compactCongruenceOrderIso e.symm = (Equiv.compactCongruenceOrderIso e).symm := by
  ext d x y; rfl

/-- Functoriality of `Equiv.compactCongruenceOrderIso` with respect to composition of
`L`-isomorphisms. -/
theorem Equiv.compactCongruenceOrderIso_comp {P : Type*} [L.Structure P]
    (g : N ≃[L] P) (f : M ≃[L] N) :
    Equiv.compactCongruenceOrderIso (g.comp f) =
      (Equiv.compactCongruenceOrderIso f).trans (Equiv.compactCongruenceOrderIso g) := by
  ext c x y; rfl

/-- `Equiv.compactCongruenceOrderIso` maps `principal a b` to `principal (e a) (e b)`. -/
@[simp] theorem Equiv.compactCongruenceOrderIso_principal (e : M ≃[L] N) (a b : M) :
    Equiv.compactCongruenceOrderIso e (CompactCongruence.principal a b) =
      CompactCongruence.principal (e a) (e b) := by
  apply CompactCongruence.ext
  refine eq_of_forall_ge_iff fun d ↦ ?_
  rw [Equiv.coe_compactCongruenceOrderIso_apply, ← e.congruenceOrderIso.le_symm_apply,
    CompactCongruence.coe_principal, CompactCongruence.coe_principal, Congruence.principal_le_iff,
    Congruence.principal_le_iff, e.congruenceOrderIso_symm_apply_rel]

end CompactCongruenceTransfer

end FirstOrder.Language

/-! ### Nontrivial Positive and Negative Witnesses -/

/-- Non-vacuity witness: `Bool` is a nontrivial dually Brouwerian lattice with
`dualDiff true false = true`. -/
theorem bool_dualDiff_true_false : dualDiff true false = true := by
  rw [dualDiff_eq_sdiff]; decide

/-- Positive witness: there exists a nontrivial lower-bounded lattice (`Bool`) satisfying both
`IsDuallyBrouwerian` and `IsDistribLattice`. -/
theorem exists_nontrivial_isDuallyBrouwerian :
    ∃ (α : Type) (_ : Lattice α) (_ : OrderBot α),
      Nontrivial α ∧ IsDuallyBrouwerian α ∧ IsDistribLattice α :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Concrete 5-element modular non-distributive diamond lattice `M₃` (`bot`, three pairwise
incomparable atoms `a`, `b`, `c`, and `top`). -/
inductive DiamondM3 : Type
  /-- Least element of `DiamondM3`. -/
  | bot : DiamondM3
  /-- First atom of `DiamondM3`. -/
  | a : DiamondM3
  /-- Second atom of `DiamondM3`. -/
  | b : DiamondM3
  /-- Third atom of `DiamondM3`. -/
  | c : DiamondM3
  /-- Greatest element of `DiamondM3`. -/
  | top : DiamondM3
  deriving DecidableEq

namespace DiamondM3
/-- Partial order relation on `DiamondM3`. -/
@[expose] def le : DiamondM3 → DiamondM3 → Prop
  | .bot, _ => True
  | _, .top => True
  | x, y => x = y

/-- Decidability of `DiamondM3.le`. -/
instance instDecidableRelLE : DecidableRel le := fun x y ↦ by
  cases x <;> cases y <;> dsimp [le] <;> infer_instance

/-- Binary join operation on `DiamondM3`. -/
@[expose] def sup : DiamondM3 → DiamondM3 → DiamondM3
  | .bot, y => y
  | x, .bot => x
  | x, y => if x = y then x else .top

/-- Binary meet operation on `DiamondM3`. -/
@[expose] def inf : DiamondM3 → DiamondM3 → DiamondM3
  | .top, y => y
  | x, .top => x
  | x, y => if x = y then x else .bot

/-- Lattice structure on the 5-element diamond `DiamondM3`. -/
instance instLattice : Lattice DiamondM3 where
  le := le
  sup := sup
  inf := inf
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `DiamondM3`. -/
instance instDecidableLE : DecidableRel (· ≤ · : DiamondM3 → DiamondM3 → Prop) :=
  instDecidableRelLE

/-- Lower-bounded order structure on `DiamondM3` with least element `DiamondM3.bot`. -/
instance instOrderBot : OrderBot DiamondM3 where
  bot := .bot
  bot_le x := by cases x <;> trivial

/-- Upper-bounded order structure on `DiamondM3` with greatest element `DiamondM3.top`. -/
instance instOrderTop : OrderTop DiamondM3 where
  top := .top
  le_top x := by cases x <;> trivial

/-- `DiamondM3` is inhabited by `⊥`. -/
instance instInhabited : Inhabited DiamondM3 := ⟨⊥⟩

/-- `DiamondM3` is nontrivial (`DiamondM3.bot ≠ DiamondM3.top`). -/
instance instNontrivial : Nontrivial DiamondM3 := ⟨⟨.bot, .top, by decide⟩⟩

/-- `DiamondM3` is a modular lattice (`IsModularLattice`). -/
instance instIsModularLattice : IsModularLattice DiamondM3 where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    revert hxz; cases x <;> cases y <;> cases z <;> decide

/-- The 5-element modular diamond lattice `DiamondM3` is not distributive (`¬ IsDistribLattice`). -/
theorem not_isDistribLattice : ¬ IsDistribLattice DiamondM3 := fun h ↦ by
  have hdist : (DiamondM3.a ⊓ (.b ⊔ .c)) = (DiamondM3.a ⊓ .b) ⊔ (DiamondM3.a ⊓ .c) :=
    h.inf_sup_left .a .b .c
  nomatch hdist

/-- Explicit residuation obstruction in `DiamondM3`: the atoms `a` and `b` admit no dual Brouwerian
difference `d` satisfying `∀ x, d ≤ x ↔ a ≤ b ⊔ x`. -/
theorem not_exists_dualDiff_a_b : ¬ ∃ d : DiamondM3, ∀ x : DiamondM3, d ≤ x ↔ .a ≤ .b ⊔ x := by
  rintro ⟨d, hd⟩
  have hda : d ≤ .a := (hd .a).mpr (by decide)
  have hdc : d ≤ .c := (hd .c).mpr (by decide)
  have hbot : d = .bot := le_bot_iff.mp (le_inf hda hdc)
  have hab : DiamondM3.a ≤ .b ⊔ .bot := (hd .bot).mp hbot.le
  revert hab; decide

/-- The 5-element modular diamond lattice `DiamondM3` is not dually Brouwerian
(`¬ IsDuallyBrouwerian`). -/
theorem not_isDuallyBrouwerian : ¬ IsDuallyBrouwerian DiamondM3 :=
  fun h ↦ not_isDistribLattice h.isDistribLattice

end DiamondM3
/-- Negative witness: there exists a nontrivial modular lower-bounded lattice (`DiamondM3`) that is
neither distributive nor dually Brouwerian. -/
theorem exists_nontrivial_not_isDuallyBrouwerian :
    ∃ (α : Type) (_ : Lattice α) (_ : OrderBot α),
      Nontrivial α ∧ IsModularLattice α ∧ ¬ IsDistribLattice α ∧ ¬ IsDuallyBrouwerian α :=
  ⟨DiamondM3, inferInstance, inferInstance, inferInstance, inferInstance,
    DiamondM3.not_isDistribLattice, DiamondM3.not_isDuallyBrouwerian⟩

namespace FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder _root_.FirstOrder.Language

section RingWitnesses
/-- Local `CompatibleRing` instance equipping `ZMod 2` with its canonical `Language.ring`-structure
inside the witnesses section. -/
@[instance_reducible]
local instance instCompatibleRingZMod2 : Ring.CompatibleRing (ZMod 2) :=
  Ring.compatibleRingOfRing (ZMod 2)

private lemma zmod2_principal_one_zero_eq_top :
    Congruence.principal (L := Language.ring) (1 : ZMod 2) 0 = ⊤ := by
  rcases zmod2_isSimpleStructure.eq_bot_or_eq_top
    (Congruence.principal (L := Language.ring) (1 : ZMod 2) 0) with
    hbot | htop
  · exfalso
    have h10 : (⊥ : Language.ring.Congruence (ZMod 2)) 1 0 :=
      hbot ▸ Congruence.self_principal (L := Language.ring) (1 : ZMod 2) 0
    have heq : (1 : ZMod 2) = 0 := Congruence.bot_rel.mp h10
    revert heq; decide
  · exact htop

private lemma zmod2_compactCongruence_eq_bot_or_principal
    (θ : CompactCongruence Language.ring (ZMod 2)) :
    θ = ⊥ ∨ θ = CompactCongruence.principal (1 : ZMod 2) 0 := by
  rcases zmod2_isSimpleStructure.eq_bot_or_eq_top
    (θ : Language.ring.Congruence (ZMod 2)) with
    hbot | htop
  · exact .inl (CompactCongruence.coe_eq_bot_iff.mp hbot)
  · refine .inr (CompactCongruence.ext ?_)
    rw [htop, CompactCongruence.coe_principal, zmod2_principal_one_zero_eq_top]

/-- Over `Language.ring`, the compact congruence join-semilattice of `ZMod 2` is nontrivial. -/
theorem zmod2_nontrivial_compactCongruence :
    Nontrivial (CompactCongruence Language.ring (ZMod 2)) := inferInstance

/-- Over `Language.ring`, the compact congruence join-semilattice of `ZMod 2` is dually
Brouwerian. -/
theorem zmod2_isDuallyBrouwerian_compactCongruence :
    IsDuallyBrouwerian (CompactCongruence Language.ring (ZMod 2)) where
  exists_dualDiff θ ψ := by
    rcases zmod2_compactCongruence_eq_bot_or_principal ψ with rfl | rfl
    · refine ⟨θ, fun _ ↦ ?_⟩; rw [bot_sup_eq]
    · refine ⟨⊥, fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ bot_le⟩⟩
      have hle : θ ≤ CompactCongruence.principal (1 : ZMod 2) 0 := by
        rw [← CompactCongruence.coe_le_coe, CompactCongruence.coe_principal,
          zmod2_principal_one_zero_eq_top]
        exact le_top
      exact hle.trans le_sup_left

/-- Over `Language.ring`, the congruence lattice of `ZMod 2` is distributive, witnessed via the
Blok–Pigozzi Structure Theorem (`isDistribLattice_congruence_of_isDuallyBrouwerian`). -/
theorem zmod2_isDistribLattice_congruence :
    IsDistribLattice (Language.ring.Congruence (ZMod 2)) := by
  have : IsDuallyBrouwerian (CompactCongruence Language.ring (ZMod 2)) :=
    zmod2_isDuallyBrouwerian_compactCongruence
  exact CompactCongruence.isDistribLattice_congruence_of_isDuallyBrouwerian

/-- Non-vacuity witness: there exists a nontrivial `Language.ring`-structure (`ZMod 2`) whose
compact congruence join-semilattice is nontrivial and dually Brouwerian and whose full congruence
lattice is distributive. -/
theorem exists_nontrivial_isDuallyBrouwerian_compactCongruence :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      Nontrivial M ∧ Nontrivial (CompactCongruence Language.ring M) ∧
        IsDuallyBrouwerian (CompactCongruence Language.ring M) ∧
        IsDistribLattice (Language.ring.Congruence M) :=
  ⟨ZMod 2, inferInstance, inferInstance, zmod2_nontrivial_compactCongruence,
    zmod2_isDuallyBrouwerian_compactCongruence, zmod2_isDistribLattice_congruence⟩

end RingWitnesses

end FirstOrder.Language

end PaperLib
