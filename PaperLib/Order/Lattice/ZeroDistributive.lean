module

public import Mathlib.Order.Concept
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Ideal
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Sublattice
public import Mathlib.Order.WithBot

import Mathlib.Order.PropInstances

/-!
# Zero-Distributive Lattices and Disjointness Polars

This module formalizes $0$-distributive lattices (`IsZeroDistributive`), transfer results along
injective `⊥`-preserving lattice homomorphisms and order isomorphisms, canonical instances on
distributive lattices, products, dependent function spaces, principal lower intervals, `WithTop`,
`WithBot`, sublattices containing `⊥`, and ideals, together with disjointness polar ideals
(`Order.disjointIdeal`) and their correspondence with the formal concept lattice
`Concept L L (Disjoint : L → L → Prop)`.

## Main declarations

- `IsZeroDistributive`, `isZeroDistributive_iff`, `IsZeroDistributive.disjoint_sup_left`,
  `IsZeroDistributive.disjoint_sup_right`, `IsZeroDistributive.disjoint_sup_left_iff`,
  `IsZeroDistributive.disjoint_sup_right_iff`, `IsZeroDistributive.sup_inf_eq_bot`,
  `IsZeroDistributive.inf_sup_eq_bot`, `IsZeroDistributive.finsetSup_inf_eq_bot`,
  `IsZeroDistributive.inf_finsetSup_eq_bot`: typeclass and disjointness calculus for
  $0$-distributive lattices.
- `IsZeroDistributive.of_injective`, `OrderIso.isZeroDistributive`,
  `OrderIso.isZeroDistributive_iff`: pullback along `⊥`-preserving injective lattice homomorphisms
  and invariance under order isomorphisms.
- `DistribLattice.toIsZeroDistributive`, `Prod.instIsZeroDistributive`,
  `Pi.instIsZeroDistributive`, `Set.Iic.instIsZeroDistributive`, `WithTop.instIsZeroDistributive`,
  `WithBot.instIsZeroDistributive`, `Sublattice.isZeroDistributive_of_bot_mem`,
  `Order.Ideal.isZeroDistributive`, `Order.Ideal.instIsZeroDistributive`: canonical instances and
  inheritance for sublattices and ideals.
- `Order.disjointIdeal`, `Order.coe_disjointIdeal`, `Order.mem_disjointIdeal_iff`,
  `Order.disjointIdeal_anti`, `Order.disjointIdeal_empty`, `Order.disjointIdeal_univ`,
  `Order.subset_disjointIdeal_disjointIdeal`, `Order.disjointIdeal_disjointIdeal_disjointIdeal`,
  `Order.inf_eq_bot_iff_le_disjointIdeal`: disjointness polar ideals, Galois closure properties,
  and ideal-pseudocomplement adjunction.
- `Order.lowerPolar_disjoint_eq_upperPolar`, `Order.isIntent_disjoint_iff_isExtent`,
  `Order.isIdeal_of_isExtent_disjoint`, `Order.isIdeal_of_isIntent_disjoint`,
  `Order.IsClosedDisjointIdeal`, `Order.disjointExtentOrderIsoConcept`,
  `Order.disjointExtentOrderIsoClosedIdeal`, `Order.closedDisjointIdealDualOrderIso`,
  `Order.conceptDisjointSwapOrderIso`: order isomorphism between disjointness-extent ideals and
  `Concept L L (Disjoint : L → L → Prop)`, and the order-reversing involution on closed
  disjointness ideals.
- `IsZeroDistributive.exists_nontrivial`, `Order.exists_nontrivial_disjointIdeal_proper`,
  `Order.exists_intermediate_concept_disjoint`, `Set.Iic.exists_nontrivial_isZeroDistributive`,
  `WithTop.exists_nontrivial_isZeroDistributive`, `Sublattice.exists_nontrivial_isZeroDistributive`,
  `Order.Ideal.exists_nontrivial_isZeroDistributive`: concrete nontrivial witnesses on `Bool`,
  `Fin 2 → Bool`, `Set.Iic`, `WithTop`, sublattices, and ideals.

## References

* Ivan Chajda, Helmut Länger, *Quasimodules over bounded lattices*, arXiv:2411.00730 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section ZeroDistributiveBasic

/-- A lattice `L` with bottom element `⊥` is $0$-distributive if the join of two elements disjoint
from a common element `z` is again disjoint from `z`. -/
class IsZeroDistributive (L : Type*) [Lattice L] [OrderBot L] : Prop where
  /-- In a $0$-distributive lattice, `Disjoint x z` and `Disjoint y z` imply
  `Disjoint (x ⊔ y) z`. -/
  disjoint_sup_left' : ∀ {x y z : L}, Disjoint x z → Disjoint y z → Disjoint (x ⊔ y) z

/-- A lattice `L` with `⊥` is $0$-distributive if and only if `x ⊓ z = ⊥` and `y ⊓ z = ⊥` imply
`(x ⊔ y) ⊓ z = ⊥` for all `x, y, z : L`. -/
theorem isZeroDistributive_iff {L : Type*} [Lattice L] [OrderBot L] :
    IsZeroDistributive L ↔ ∀ x y z : L, x ⊓ z = ⊥ → y ⊓ z = ⊥ → (x ⊔ y) ⊓ z = ⊥ :=
  ⟨fun ⟨h⟩ _ _ _ hx hy ↦ (h (disjoint_iff.mpr hx) (disjoint_iff.mpr hy)).eq_bot,
    fun h ↦ ⟨fun {x y z} hx hy ↦ disjoint_iff.mpr (h x y z hx.eq_bot hy.eq_bot)⟩⟩

namespace IsZeroDistributive

section Calculus

variable {L : Type*} [Lattice L] [OrderBot L] [IsZeroDistributive L]

section Binary

variable {x y z : L}

/-- In a $0$-distributive lattice, if `x` and `y` are disjoint from `z`, then `x ⊔ y` is disjoint
from `z`. -/
theorem disjoint_sup_left (hx : Disjoint x z) (hy : Disjoint y z) : Disjoint (x ⊔ y) z :=
  disjoint_sup_left' hx hy

/-- In a $0$-distributive lattice, if `z` is disjoint from `x` and `y`, then `z` is disjoint from
`x ⊔ y`. -/
theorem disjoint_sup_right (hx : Disjoint z x) (hy : Disjoint z y) : Disjoint z (x ⊔ y) :=
  (disjoint_sup_left hx.symm hy.symm).symm

/-- In a $0$-distributive lattice, `x ⊔ y` is disjoint from `z` if and only if both `x` and `y`
are disjoint from `z`. -/
@[simp, grind =]
theorem disjoint_sup_left_iff : Disjoint (x ⊔ y) z ↔ Disjoint x z ∧ Disjoint y z :=
  ⟨fun h ↦ ⟨h.mono_left le_sup_left, h.mono_left le_sup_right⟩,
    fun h ↦ disjoint_sup_left h.1 h.2⟩

/-- In a $0$-distributive lattice, `z` is disjoint from `x ⊔ y` if and only if `z` is disjoint
from both `x` and `y`. -/
@[simp, grind =]
theorem disjoint_sup_right_iff : Disjoint z (x ⊔ y) ↔ Disjoint z x ∧ Disjoint z y :=
  ⟨fun h ↦ ⟨h.mono_right le_sup_left, h.mono_right le_sup_right⟩,
    fun h ↦ disjoint_sup_right h.1 h.2⟩

/-- In a $0$-distributive lattice, `x ⊓ z = ⊥` and `y ⊓ z = ⊥` imply `(x ⊔ y) ⊓ z = ⊥`. -/
theorem sup_inf_eq_bot (hx : x ⊓ z = ⊥) (hy : y ⊓ z = ⊥) : (x ⊔ y) ⊓ z = ⊥ :=
  (disjoint_sup_left (disjoint_iff.mpr hx) (disjoint_iff.mpr hy)).eq_bot

/-- In a $0$-distributive lattice, `z ⊓ x = ⊥` and `z ⊓ y = ⊥` imply `z ⊓ (x ⊔ y) = ⊥`. -/
theorem inf_sup_eq_bot (hx : z ⊓ x = ⊥) (hy : z ⊓ y = ⊥) : z ⊓ (x ⊔ y) = ⊥ :=
  (disjoint_sup_right (disjoint_iff.mpr hx) (disjoint_iff.mpr hy)).eq_bot

/-- In a $0$-distributive lattice, `(x ⊔ y) ⊓ z = ⊥` if and only if `x ⊓ z = ⊥` and
`y ⊓ z = ⊥`. -/
theorem sup_inf_eq_bot_iff : (x ⊔ y) ⊓ z = ⊥ ↔ x ⊓ z = ⊥ ∧ y ⊓ z = ⊥ := by
  simp only [← disjoint_iff, disjoint_sup_left_iff]

/-- In a $0$-distributive lattice, `z ⊓ (x ⊔ y) = ⊥` if and only if `z ⊓ x = ⊥` and
`z ⊓ y = ⊥`. -/
theorem inf_sup_eq_bot_iff : z ⊓ (x ⊔ y) = ⊥ ↔ z ⊓ x = ⊥ ∧ z ⊓ y = ⊥ := by
  simp only [← disjoint_iff, disjoint_sup_right_iff]

end Binary

/-- In a $0$-distributive lattice, `s.sup f` is disjoint from `z` if and only if every `f i`
(`i ∈ s`) is disjoint from `z`. -/
@[simp, grind =]
theorem disjoint_finsetSup_left_iff {ι : Type*} {s : Finset ι} {f : ι → L} {z : L} :
    Disjoint (s.sup f) z ↔ ∀ i ∈ s, Disjoint (f i) z := by
  refine ⟨fun h i hi ↦ h.mono_left (Finset.le_sup hi), fun h ↦ ?_⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    exact disjoint_sup_left (h a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- In a $0$-distributive lattice, `z` is disjoint from `s.sup f` if and only if `z` is disjoint
from every `f i` (`i ∈ s`). -/
@[simp, grind =]
theorem disjoint_finsetSup_right_iff {ι : Type*} {s : Finset ι} {f : ι → L} {z : L} :
    Disjoint z (s.sup f) ↔ ∀ i ∈ s, Disjoint z (f i) := by
  simp_rw [disjoint_comm (a := z), disjoint_finsetSup_left_iff]

/-- In a $0$-distributive lattice, if `f i` is disjoint from `z` for all `i ∈ s`, then `s.sup f`
is disjoint from `z`. -/
theorem disjoint_finsetSup_left {ι : Type*} {s : Finset ι} {f : ι → L} {z : L}
    (h : ∀ i ∈ s, Disjoint (f i) z) : Disjoint (s.sup f) z :=
  disjoint_finsetSup_left_iff.mpr h

/-- In a $0$-distributive lattice, if `z` is disjoint from `f i` for all `i ∈ s`, then `z` is
disjoint from `s.sup f`. -/
theorem disjoint_finsetSup_right {ι : Type*} {s : Finset ι} {f : ι → L} {z : L}
    (h : ∀ i ∈ s, Disjoint z (f i)) : Disjoint z (s.sup f) :=
  disjoint_finsetSup_right_iff.mpr h

/-- In a $0$-distributive lattice, `f i ⊓ z = ⊥` for all `i ∈ s` implies `s.sup f ⊓ z = ⊥`. -/
theorem finsetSup_inf_eq_bot {ι : Type*} {s : Finset ι} {f : ι → L} {z : L}
    (h : ∀ i ∈ s, f i ⊓ z = ⊥) : s.sup f ⊓ z = ⊥ :=
  (disjoint_finsetSup_left fun i hi ↦ disjoint_iff.mpr (h i hi)).eq_bot

/-- In a $0$-distributive lattice, `z ⊓ f i = ⊥` for all `i ∈ s` implies `z ⊓ s.sup f = ⊥`. -/
theorem inf_finsetSup_eq_bot {ι : Type*} {s : Finset ι} {f : ι → L} {z : L}
    (h : ∀ i ∈ s, z ⊓ f i = ⊥) : z ⊓ s.sup f = ⊥ :=
  (disjoint_finsetSup_right fun i hi ↦ disjoint_iff.mpr (h i hi)).eq_bot

/-- In a $0$-distributive lattice, `s.sup f ⊓ z = ⊥` if and only if `f i ⊓ z = ⊥` for all
`i ∈ s`. -/
theorem finsetSup_inf_eq_bot_iff {ι : Type*} {s : Finset ι} {f : ι → L} {z : L} :
    s.sup f ⊓ z = ⊥ ↔ ∀ i ∈ s, f i ⊓ z = ⊥ := by
  simp only [← disjoint_iff, disjoint_finsetSup_left_iff]

/-- In a $0$-distributive lattice, `z ⊓ s.sup f = ⊥` if and only if `z ⊓ f i = ⊥` for all
`i ∈ s`. -/
theorem inf_finsetSup_eq_bot_iff {ι : Type*} {s : Finset ι} {f : ι → L} {z : L} :
    z ⊓ s.sup f = ⊥ ↔ ∀ i ∈ s, z ⊓ f i = ⊥ := by
  simp only [← disjoint_iff, disjoint_finsetSup_right_iff]

end Calculus

section Transfer

/-- Pulling back `IsZeroDistributive` along an injective `⊥`-preserving lattice homomorphism. -/
theorem of_injective {F L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]
    (f : F) [FunLike F L M] [LatticeHomClass F L M] [IsZeroDistributive M]
    (hf : Function.Injective f) (hbot : f ⊥ = ⊥) : IsZeroDistributive L := by
  rw [isZeroDistributive_iff]
  intro x y z hx hy
  apply hf
  rw [map_inf, map_sup, hbot]
  refine sup_inf_eq_bot ?_ ?_
  · rw [← map_inf, hx, hbot]
  · rw [← map_inf, hy, hbot]

/-- Transporting `IsZeroDistributive` forward along an order isomorphism. -/
theorem _root_.OrderIso.isZeroDistributive {L M : Type*} [Lattice L] [OrderBot L] [Lattice M]
    [OrderBot M] [IsZeroDistributive L] (e : L ≃o M) : IsZeroDistributive M :=
  of_injective e.symm e.symm.injective (OrderIso.map_bot e.symm)

/-- An order isomorphism preserves and reflects `IsZeroDistributive`. -/
theorem _root_.OrderIso.isZeroDistributive_iff {L M : Type*} [Lattice L] [OrderBot L] [Lattice M]
    [OrderBot M] (e : L ≃o M) : IsZeroDistributive L ↔ IsZeroDistributive M :=
  ⟨fun _ ↦ e.isZeroDistributive, fun _ ↦ e.symm.isZeroDistributive⟩

end Transfer

end IsZeroDistributive

end ZeroDistributiveBasic

section ZeroDistributiveInstances

/-- Every distributive lattice with a bottom element is $0$-distributive. -/
instance (priority := 100) DistribLattice.toIsZeroDistributive {L : Type*} [DistribLattice L]
    [OrderBot L] : IsZeroDistributive L where
  disjoint_sup_left' := Disjoint.sup_left

/-- The product of two $0$-distributive lattices is $0$-distributive. -/
instance Prod.instIsZeroDistributive {L₁ L₂ : Type*} [Lattice L₁] [OrderBot L₁]
    [IsZeroDistributive L₁] [Lattice L₂] [OrderBot L₂] [IsZeroDistributive L₂] :
    IsZeroDistributive (L₁ × L₂) where
  disjoint_sup_left' {x y z} hxz hyz := by
    rw [Prod.disjoint_iff] at hxz hyz ⊢
    exact ⟨IsZeroDistributive.disjoint_sup_left hxz.1 hyz.1,
      IsZeroDistributive.disjoint_sup_left hxz.2 hyz.2⟩

/-- A dependent product of $0$-distributive lattices is $0$-distributive. -/
instance Pi.instIsZeroDistributive {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    [∀ i, OrderBot (L i)] [∀ i, IsZeroDistributive (L i)] :
    IsZeroDistributive (∀ i, L i) where
  disjoint_sup_left' {f g h} hfh hgh := by
    rw [Pi.disjoint_iff] at hfh hgh ⊢
    exact fun i ↦ IsZeroDistributive.disjoint_sup_left (hfh i) (hgh i)

/-- Every principal lower interval `Set.Iic a` in a $0$-distributive lattice is
$0$-distributive. -/
instance Set.Iic.instIsZeroDistributive {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L] {a : L} : IsZeroDistributive (Set.Iic a) where
  disjoint_sup_left' {x y z} hxz hyz := by
    rw [Set.Iic.disjoint_iff] at hxz hyz ⊢
    exact IsZeroDistributive.disjoint_sup_left hxz hyz

/-- Adjoining a new top element to a $0$-distributive lattice preserves $0$-distributivity. -/
instance WithTop.instIsZeroDistributive {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L] : IsZeroDistributive (WithTop L) where
  disjoint_sup_left' {x y z} hxz hyz := by
    cases x with
    | top =>
      rw [top_disjoint.mp hxz]
      exact disjoint_bot_right
    | coe a =>
      cases y with
      | top =>
        rw [top_disjoint.mp hyz]
        exact disjoint_bot_right
      | coe b =>
        cases z with
        | top =>
          rw [disjoint_top.mp hxz, disjoint_top.mp hyz, sup_idem]
          exact disjoint_bot_left
        | coe c =>
          rw [disjoint_iff, ← WithTop.coe_sup, ← WithTop.coe_inf, ← WithTop.coe_bot,
            WithTop.coe_inj]
          rw [disjoint_iff, ← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_inj] at hxz hyz
          exact IsZeroDistributive.sup_inf_eq_bot hxz hyz

/-- Adjoining a new bottom element to any lattice yields a $0$-distributive lattice. -/
instance WithBot.instIsZeroDistributive {L : Type*} [Lattice L] :
    IsZeroDistributive (WithBot L) where
  disjoint_sup_left' {x y z} hxz hyz := by
    rw [disjoint_iff] at hxz hyz ⊢
    change WithBot.map₂ (· ⊓ ·) x z = ⊥ at hxz
    change WithBot.map₂ (· ⊓ ·) y z = ⊥ at hyz
    change WithBot.map₂ (· ⊓ ·) (x ⊔ y) z = ⊥
    rw [WithBot.map₂_eq_bot_iff] at hxz hyz ⊢
    rcases hxz with rfl | rfl
    · rcases hyz with rfl | rfl
      · left; exact bot_sup_eq ⊥
      · right; rfl
    · right; rfl

/-- A sublattice containing `⊥` of a $0$-distributive lattice is $0$-distributive when equipped
with `Subtype.orderBot hbot`. -/
theorem Sublattice.isZeroDistributive_of_bot_mem {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L] (S : Sublattice L) (hbot : (⊥ : L) ∈ S) :
    let : OrderBot S := Subtype.orderBot hbot
    IsZeroDistributive S := by
  let : OrderBot S := Subtype.orderBot hbot
  exact IsZeroDistributive.of_injective S.subtype Subtype.coe_injective
    (Subtype.coe_bot hbot)

/-- An order ideal `K` of a $0$-distributive lattice `L`, equipped with `Subtype.lattice` and
`Subtype.orderBot K.bot_mem`, is $0$-distributive. -/
theorem Order.Ideal.isZeroDistributive {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L] (K : Order.Ideal L) :
    let : Lattice K := Subtype.lattice (fun _ _ hx hy ↦ Order.Ideal.sup_mem hx hy)
      (fun _ _ hx _ ↦ K.lower inf_le_left hx)
    let : OrderBot K := Subtype.orderBot K.bot_mem
    IsZeroDistributive K := by
  let : Lattice K := Subtype.lattice (fun _ _ hx hy ↦ Order.Ideal.sup_mem hx hy)
    (fun _ _ hx _ ↦ K.lower inf_le_left hx)
  let : OrderBot K := Subtype.orderBot K.bot_mem
  exact IsZeroDistributive.of_injective
    (LatticeHom.subtypeVal (fun _ _ hx hy ↦ Order.Ideal.sup_mem hx hy)
      (fun _ _ hx _ ↦ K.lower inf_le_left hx))
    Subtype.coe_injective (Subtype.coe_bot K.bot_mem)

end ZeroDistributiveInstances

section DisjointnessPolars

namespace Order

section PolarSymmetry

variable {L : Type*} [PartialOrder L] [OrderBot L]

/-- Because `Disjoint` is symmetric, its lower polar coincides with its upper polar on any
partial order with bottom. -/
theorem lowerPolar_disjoint_eq_upperPolar (A : Set L) :
    lowerPolar (Disjoint : L → L → Prop) A = upperPolar (Disjoint : L → L → Prop) A := by
  ext x
  simp only [mem_lowerPolar_iff, mem_upperPolar_iff, disjoint_comm]

/-- On a partial order with bottom, intents and extents of `Disjoint` coincide. -/
theorem isIntent_disjoint_iff_isExtent {s : Set L} :
    IsIntent (Disjoint : L → L → Prop) s ↔ IsExtent (Disjoint : L → L → Prop) s := by
  simp only [IsIntent, IsExtent, Set.mem_range]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
  · rwa [lowerPolar_disjoint_eq_upperPolar]
  · rwa [← lowerPolar_disjoint_eq_upperPolar]

end PolarSymmetry

section DisjointIdeal

variable {L : Type*} [Lattice L] [OrderBot L] [IsZeroDistributive L]

/-- The disjointness polar ideal $A^\perp = \{x \in L \mid \forall a \in A,\; a \perp x\}$ of a
subset `A : Set L` in a $0$-distributive lattice `L`. -/
def disjointIdeal (A : Set L) : Order.Ideal L where
  toLowerSet :=
    { carrier := upperPolar (Disjoint : L → L → Prop) A
      lower' := fun _ _ hxy hy _ ha ↦ (hy ha).mono_right hxy }
  nonempty' := ⟨⊥, fun _ _ ↦ disjoint_bot_right⟩
  directed' := fun x hx y hy ↦ ⟨x ⊔ y, fun _ ha ↦
    IsZeroDistributive.disjoint_sup_right (hx ha) (hy ha), le_sup_left, le_sup_right⟩

/-- Underlying set of `Order.disjointIdeal A` as `upperPolar Disjoint A`. -/
@[simp, grind =]
lemma coe_disjointIdeal (A : Set L) :
    (disjointIdeal A : Set L) = upperPolar (Disjoint : L → L → Prop) A := rfl

/-- Membership in `Order.disjointIdeal A`: `x ∈ disjointIdeal A` if and only if every `a ∈ A` is
disjoint from `x`. -/
@[simp, grind =]
lemma mem_disjointIdeal_iff {A : Set L} {x : L} :
    x ∈ disjointIdeal A ↔ ∀ ⦃a : L⦄, a ∈ A → Disjoint a x := Iff.rfl

/-- `Order.disjointIdeal` is antitone with respect to subset inclusion. -/
theorem disjointIdeal_anti : Antitone (disjointIdeal (L := L)) :=
  fun _ _ h ↦ upperPolar_anti Disjoint h

/-- The disjointness polar ideal of the empty set is the top ideal `⊤`. -/
@[simp, grind =]
theorem disjointIdeal_empty : disjointIdeal (∅ : Set L) = ⊤ :=
  Order.Ideal.ext (upperPolar_empty Disjoint)

/-- The disjointness polar ideal of `Set.univ` is the bottom ideal `⊥`. -/
@[simp, grind =]
theorem disjointIdeal_univ : disjointIdeal (Set.univ : Set L) = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ (disjoint_self.mp (hx (Set.mem_univ x))).le

/-- The disjointness polar ideal of `{⊥}` is the top ideal `⊤`. -/
@[simp, grind =]
theorem disjointIdeal_singleton_bot : disjointIdeal ({⊥} : Set L) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ha ↦ (Set.mem_singleton_iff.mp ha) ▸ disjoint_bot_left

/-- The disjointness polar ideal of a binary union is the meet of the disjointness polar
ideals. -/
theorem disjointIdeal_union (A B : Set L) :
    disjointIdeal (A ∪ B) = disjointIdeal A ⊓ disjointIdeal B :=
  Order.Ideal.ext (upperPolar_union Disjoint A B)

/-- The disjointness polar ideal of an indexed union is the infimum of the disjointness polar
ideals. -/
theorem disjointIdeal_iUnion {ι : Sort*} (f : ι → Set L) :
    disjointIdeal (⋃ i, f i) = ⨅ i, disjointIdeal (f i) := by
  rw [SetLike.ext_iff]
  intro x
  simp only [mem_disjointIdeal_iff, Set.mem_iUnion, iInf, Order.Ideal.mem_sInf,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h i a ha ↦ h (a := a) i ha, fun h a i ha ↦ h i ha⟩

/-- Galois adjunction for `Order.disjointIdeal` on sets:
$B \subseteq A^\perp \iff A \subseteq B^\perp$. -/
theorem subset_disjointIdeal_iff {A B : Set L} :
    B ⊆ (disjointIdeal A : Set L) ↔ A ⊆ (disjointIdeal B : Set L) := by
  refine ⟨fun h a ha b hb ↦ (h hb ha).symm, fun h b hb a ha ↦ (h ha hb).symm⟩

/-- Galois adjunction for `Order.disjointIdeal` on ideals:
$I \le J^\perp \iff J \le I^\perp$. -/
theorem le_disjointIdeal_iff {I J : Order.Ideal L} :
    I ≤ disjointIdeal (J : Set L) ↔ J ≤ disjointIdeal (I : Set L) :=
  subset_disjointIdeal_iff

/-- Every subset `A : Set L` is contained in its double disjointness polar ideal
`(A^\perp)^\perp`. -/
theorem subset_disjointIdeal_disjointIdeal (A : Set L) :
    A ⊆ (disjointIdeal (disjointIdeal A : Set L) : Set L) :=
  subset_disjointIdeal_iff.mp Set.Subset.rfl

/-- Every ideal `I : Order.Ideal L` is contained in its double disjointness polar ideal
`(I^\perp)^\perp`. -/
theorem le_disjointIdeal_disjointIdeal (I : Order.Ideal L) :
    I ≤ disjointIdeal (disjointIdeal (I : Set L) : Set L) :=
  subset_disjointIdeal_disjointIdeal (I : Set L)

/-- Triple disjointness polar cancellation: `((A^\perp)^\perp)^\perp = A^\perp`. -/
@[grind =]
theorem disjointIdeal_disjointIdeal_disjointIdeal (A : Set L) :
    disjointIdeal (disjointIdeal (disjointIdeal A : Set L) : Set L) = disjointIdeal A :=
  le_antisymm (disjointIdeal_anti (subset_disjointIdeal_disjointIdeal A))
    (subset_disjointIdeal_disjointIdeal (disjointIdeal A : Set L))

/-- The disjointness polar ideal of the join of two ideals equals the meet of their disjointness
polar ideals. -/
theorem disjointIdeal_sup (I J : Order.Ideal L) :
    disjointIdeal ((I ⊔ J : Order.Ideal L) : Set L) =
      disjointIdeal (I : Set L) ⊓ disjointIdeal (J : Set L) := by
  refine le_antisymm (le_inf (disjointIdeal_anti (le_sup_left : I ≤ I ⊔ J))
    (disjointIdeal_anti (le_sup_right : J ≤ I ⊔ J))) ?_
  rintro x ⟨hxI, hxJ⟩ a ha
  rcases Order.Ideal.mem_sup.mp ha with ⟨i, hi, j, hj, haij⟩
  exact (IsZeroDistributive.disjoint_sup_left (hxI hi) (hxJ hj)).mono_left haij

/-- Every ideal `I : Order.Ideal L` is disjoint in `Order.Ideal L` from its disjointness polar
`Order.disjointIdeal I`. -/
theorem inf_disjointIdeal_eq_bot (I : Order.Ideal L) :
    I ⊓ disjointIdeal (I : Set L) = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxI, hxP⟩
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff]
  exact disjoint_self.mp (hxP hxI)

/-- Pseudocomplement adjunction in `Order.Ideal L`: `I ⊓ J = ⊥` if and only if
`J ≤ Order.disjointIdeal I`. -/
theorem inf_eq_bot_iff_le_disjointIdeal {I J : Order.Ideal L} :
    I ⊓ J = ⊥ ↔ J ≤ disjointIdeal (I : Set L) := by
  refine ⟨fun h b hb a ha ↦ ?_, fun h ↦ eq_bot_iff.mpr fun x ⟨hxI, hxJ⟩ ↦ ?_⟩
  · rw [disjoint_iff]
    have hmem : a ⊓ b ∈ I ⊓ J := ⟨I.lower inf_le_left ha, J.lower inf_le_right hb⟩
    rw [h, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
    exact hmem
  · rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff]
    exact disjoint_self.mp (h hxJ hxI)

/-- The lattice of order ideals `Order.Ideal L` of a $0$-distributive lattice `L` is
$0$-distributive. -/
instance Ideal.instIsZeroDistributive : IsZeroDistributive (Order.Ideal L) where
  disjoint_sup_left' {I J K} hIK hJK := by
    rw [disjoint_iff, inf_eq_bot_iff_le_disjointIdeal] at hIK hJK ⊢
    rw [← le_disjointIdeal_iff] at hIK hJK ⊢
    exact sup_le hIK hJK

end DisjointIdeal

end Order

section IdealCharacterization

/-- A lattice `L` with `⊥` is $0$-distributive if and only if the upper polar of `Disjoint` along
every subset `A : Set L` is an order ideal. -/
theorem isZeroDistributive_iff_isIdeal_upperPolar {L : Type*} [Lattice L] [OrderBot L] :
    IsZeroDistributive L ↔ ∀ A : Set L, Order.IsIdeal (upperPolar (Disjoint : L → L → Prop) A) := by
  refine ⟨fun _ A ↦ (Order.disjointIdeal A).isIdeal, fun h ↦ ⟨fun {x y z} hx hy ↦ ?_⟩⟩
  have hid := h {z}
  have hx' : x ∈ upperPolar (Disjoint : L → L → Prop) {z} := by simpa using hx.symm
  have hy' : y ∈ upperPolar (Disjoint : L → L → Prop) {z} := by simpa using hy.symm
  obtain ⟨w, hw, hxw, hyw⟩ := hid.Directed x hx' y hy'
  have hsup : x ⊔ y ∈ upperPolar (Disjoint : L → L → Prop) {z} :=
    hid.IsLowerSet (sup_le hxw hyw) hw
  exact ((mem_upperPolar_singleton (Disjoint : L → L → Prop)).mp hsup).symm

/-- The lattice of order ideals `Order.Ideal L` is $0$-distributive if and only if `L` is
$0$-distributive. -/
theorem Order.Ideal.isZeroDistributive_iff {L : Type*} [Lattice L] [OrderBot L] :
    IsZeroDistributive (Order.Ideal L) ↔ IsZeroDistributive L := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  let f : LatticeHom L (Order.Ideal L) :=
    { toFun := Order.Ideal.principal
      map_sup' := fun x y ↦ by
        rw [SetLike.ext_iff]
        intro z
        simp only [Order.Ideal.mem_principal, Order.Ideal.mem_sup]
        exact ⟨fun h ↦ ⟨x, le_rfl, y, le_rfl, h⟩,
          fun ⟨a, ha, b, hb, hz⟩ ↦ hz.trans (sup_le_sup ha hb)⟩
      map_inf' := fun x y ↦ by
        rw [SetLike.ext_iff]
        intro z
        simp [Order.Ideal.mem_principal] }
  have hinj : Function.Injective (Order.Ideal.principal : L → Order.Ideal L) := fun x y h ↦
    le_antisymm (Order.Ideal.mem_principal.mp (h ▸ Order.Ideal.mem_principal_self))
      (Order.Ideal.mem_principal.mp (h.symm ▸ Order.Ideal.mem_principal_self))
  exact IsZeroDistributive.of_injective f hinj Order.Ideal.principal_bot

end IdealCharacterization

namespace Order

section ConceptAndClosedIdeals

variable {L : Type*} [Lattice L] [OrderBot L] [IsZeroDistributive L]

/-- In a $0$-distributive lattice, every extent of `Disjoint` is an order ideal. -/
theorem isIdeal_of_isExtent_disjoint {s : Set L}
    (hs : IsExtent (Disjoint : L → L → Prop) s) : IsIdeal s := by
  rcases hs with ⟨t, rfl⟩
  rw [lowerPolar_disjoint_eq_upperPolar]
  exact (disjointIdeal t).isIdeal

/-- In a $0$-distributive lattice, every intent of `Disjoint` is an order ideal. -/
theorem isIdeal_of_isIntent_disjoint {t : Set L}
    (ht : IsIntent (Disjoint : L → L → Prop) t) : IsIdeal t := by
  rcases ht with ⟨s, rfl⟩
  exact (disjointIdeal s).isIdeal

/-- The carrier of `Order.disjointIdeal A` is always an extent of `Disjoint`. -/
theorem isExtent_disjointIdeal (A : Set L) :
    IsExtent (Disjoint : L → L → Prop) (disjointIdeal A : Set L) := by
  rw [coe_disjointIdeal, ← lowerPolar_disjoint_eq_upperPolar]
  exact isExtent_lowerPolar

/-- An order ideal `I` has a `Disjoint`-extent carrier if and only if it equals its double
disjointness polar ideal `disjointIdeal (disjointIdeal I)`. -/
theorem isExtent_disjoint_ideal_iff {I : Order.Ideal L} :
    IsExtent (Disjoint : L → L → Prop) (I : Set L) ↔
      disjointIdeal (disjointIdeal (I : Set L) : Set L) = I := by
  rw [isExtent_iff, lowerPolar_disjoint_eq_upperPolar]
  exact ⟨fun h ↦ Order.Ideal.ext h, fun h ↦ congrArg SetLike.coe h⟩

/-- A closed disjointness ideal `I` contains `disjointIdeal (disjointIdeal A)` if and only if
`A ⊆ I`. -/
theorem disjointIdeal_disjointIdeal_le_iff {A : Set L} {I : Order.Ideal L}
    (hI : disjointIdeal (disjointIdeal (I : Set L) : Set L) = I) :
    disjointIdeal (disjointIdeal A : Set L) ≤ I ↔ A ⊆ I :=
  ⟨fun h ↦ (subset_disjointIdeal_disjointIdeal A).trans h,
    fun h ↦ hI ▸ disjointIdeal_anti (disjointIdeal_anti h)⟩

variable (L) in
/-- In a $0$-distributive lattice `L`, the order ideals whose carriers are extents of `Disjoint`
form a poset canonically order-isomorphic to `Concept L L (Disjoint : L → L → Prop)`. -/
def disjointExtentOrderIsoConcept :
    {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)} ≃o
      Concept L L (Disjoint : L → L → Prop) where
  toFun I := Concept.ofIsExtent (Disjoint : L → L → Prop) (I.val : Set L) I.property
  invFun c := ⟨(isIdeal_of_isExtent_disjoint c.isExtent_extent).toIdeal, c.isExtent_extent⟩
  left_inv _ := Subtype.ext (Order.Ideal.ext rfl)
  right_inv _ := Concept.ext rfl
  map_rel_iff' := Iff.rfl

/-- Definitional characterization of `Order.disjointExtentOrderIsoConcept`. -/
theorem disjointExtentOrderIsoConcept_def
    (I : {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)}) :
    disjointExtentOrderIsoConcept L I =
      Concept.ofIsExtent (Disjoint : L → L → Prop) (I.val : Set L) I.property := rfl

/-- Extent of `Order.disjointExtentOrderIsoConcept L I` as `(I.1 : Set L)`. -/
@[simp, grind =]
theorem disjointExtentOrderIsoConcept_apply_extent
    (I : {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)}) :
    (disjointExtentOrderIsoConcept L I).extent = (I.val : Set L) := rfl

/-- Intent of `Order.disjointExtentOrderIsoConcept L I` as `(disjointIdeal I : Set L)`. -/
@[simp, grind =]
theorem disjointExtentOrderIsoConcept_apply_intent
    (I : {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)}) :
    (disjointExtentOrderIsoConcept L I).intent = (disjointIdeal (I.val : Set L) : Set L) := rfl

/-- Carrier set of `(Order.disjointExtentOrderIsoConcept L).symm c` as `c.extent`. -/
@[simp, grind =]
theorem coe_disjointExtentOrderIsoConcept_symm_apply
    (c : Concept L L (Disjoint : L → L → Prop)) :
    (((disjointExtentOrderIsoConcept L).symm c).val : Set L) = c.extent := rfl

/-- An order ideal `I : Order.Ideal L` is a **closed disjointness ideal** if it equals its double
disjointness polar ideal `disjointIdeal (disjointIdeal I)`. -/
def IsClosedDisjointIdeal (I : Order.Ideal L) : Prop :=
  disjointIdeal (disjointIdeal (I : Set L) : Set L) = I

/-- Definitional characterization of `Order.IsClosedDisjointIdeal`. -/
lemma isClosedDisjointIdeal_def (I : Order.Ideal L) :
    IsClosedDisjointIdeal I ↔ disjointIdeal (disjointIdeal (I : Set L) : Set L) = I := Iff.rfl

/-- An order ideal `I` satisfies `Order.IsClosedDisjointIdeal I` if and only if
`disjointIdeal (disjointIdeal I) = I`. -/
@[grind =]
lemma isClosedDisjointIdeal_iff {I : Order.Ideal L} :
    IsClosedDisjointIdeal I ↔ disjointIdeal (disjointIdeal (I : Set L) : Set L) = I := Iff.rfl

/-- Every disjointness polar ideal `Order.disjointIdeal A` is closed. -/
theorem isClosedDisjointIdeal_disjointIdeal (A : Set L) :
    IsClosedDisjointIdeal (disjointIdeal A) :=
  disjointIdeal_disjointIdeal_disjointIdeal A

/-- An order ideal is a closed disjointness ideal if and only if its carrier is a
`Disjoint`-extent. -/
theorem isClosedDisjointIdeal_iff_isExtent {I : Order.Ideal L} :
    IsClosedDisjointIdeal I ↔ IsExtent (Disjoint : L → L → Prop) (I : Set L) :=
  isExtent_disjoint_ideal_iff.symm

variable (L) in
/-- Canonical order isomorphism identifying `Disjoint`-extent ideals with closed disjointness
ideals. -/
def disjointExtentOrderIsoClosedIdeal :
    {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)} ≃o
      {I : Order.Ideal L // IsClosedDisjointIdeal I} where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ isClosedDisjointIdeal_iff_isExtent.symm
  map_rel_iff' := Iff.rfl

/-- Underlying ideal of `Order.disjointExtentOrderIsoClosedIdeal L I`. -/
@[simp, grind =]
theorem coe_disjointExtentOrderIsoClosedIdeal_apply
    (I : {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)}) :
    (disjointExtentOrderIsoClosedIdeal L I).val = I.val := rfl

/-- Underlying ideal of `(Order.disjointExtentOrderIsoClosedIdeal L).symm I`. -/
@[simp, grind =]
theorem coe_disjointExtentOrderIsoClosedIdeal_symm_apply
    (I : {I : Order.Ideal L // IsClosedDisjointIdeal I}) :
    ((disjointExtentOrderIsoClosedIdeal L).symm I).val = I.val := rfl

variable (L) in
/-- The disjointness polar map `I ↦ Order.disjointIdeal I` defines an order-reversing involution
on the poset of closed disjointness ideals. -/
def closedDisjointIdealDualOrderIso :
    ({I : Order.Ideal L // IsClosedDisjointIdeal I})ᵒᵈ ≃o
      {I : Order.Ideal L // IsClosedDisjointIdeal I} where
  toFun I :=
    ⟨disjointIdeal ((OrderDual.ofDual I).val : Set L), isClosedDisjointIdeal_disjointIdeal _⟩
  invFun J :=
    OrderDual.toDual
      ⟨disjointIdeal (J.val : Set L), isClosedDisjointIdeal_disjointIdeal _⟩
  left_inv I := OrderDual.ext (Subtype.ext (OrderDual.ofDual I).property)
  right_inv J := Subtype.ext J.property
  map_rel_iff' {I₁ I₂} := by
    change disjointIdeal ((OrderDual.ofDual I₁).val : Set L) ≤
        disjointIdeal ((OrderDual.ofDual I₂).val : Set L) ↔ I₁ ≤ I₂
    rw [← OrderDual.ofDual_le_ofDual (a := I₂) (b := I₁)]
    refine ⟨fun h ↦ ?_, fun h ↦ disjointIdeal_anti h⟩
    have h' : disjointIdeal (disjointIdeal ((OrderDual.ofDual I₂).val : Set L) : Set L) ≤
        disjointIdeal (disjointIdeal ((OrderDual.ofDual I₁).val : Set L) : Set L) :=
      disjointIdeal_anti h
    have h₁ : disjointIdeal (disjointIdeal ((OrderDual.ofDual I₁).val : Set L) : Set L) =
        (OrderDual.ofDual I₁).val := (OrderDual.ofDual I₁).property
    have h₂ : disjointIdeal (disjointIdeal ((OrderDual.ofDual I₂).val : Set L) : Set L) =
        (OrderDual.ofDual I₂).val := (OrderDual.ofDual I₂).property
    rwa [h₁, h₂] at h'

/-- Definitional unfolding of `Order.closedDisjointIdealDualOrderIso`. -/
theorem closedDisjointIdealDualOrderIso_def
    (I : ({I : Order.Ideal L // IsClosedDisjointIdeal I})ᵒᵈ) :
    closedDisjointIdealDualOrderIso L I =
      ⟨disjointIdeal ((OrderDual.ofDual I).val : Set L),
        isClosedDisjointIdeal_disjointIdeal _⟩ := rfl

/-- Underlying ideal of `Order.closedDisjointIdealDualOrderIso L I`. -/
@[simp, grind =]
theorem coe_closedDisjointIdealDualOrderIso_apply
    (I : ({I : Order.Ideal L // IsClosedDisjointIdeal I})ᵒᵈ) :
    (closedDisjointIdealDualOrderIso L I).val = disjointIdeal ((OrderDual.ofDual I).val : Set L) :=
      rfl

/-- Underlying ideal of `(Order.closedDisjointIdealDualOrderIso L).symm J`. -/
@[simp, grind =]
theorem coe_closedDisjointIdealDualOrderIso_symm_apply
    (J : {I : Order.Ideal L // IsClosedDisjointIdeal I}) :
    (OrderDual.ofDual ((closedDisjointIdealDualOrderIso L).symm J)).val =
      disjointIdeal (J.val : Set L) := rfl

/-- Applying `Order.closedDisjointIdealDualOrderIso L` twice recovers the original closed ideal. -/
theorem closedDisjointIdealDualOrderIso_involutive
    (I : {I : Order.Ideal L // IsClosedDisjointIdeal I}) :
    closedDisjointIdealDualOrderIso L
      (OrderDual.toDual (closedDisjointIdealDualOrderIso L (OrderDual.toDual I))) = I :=
  Subtype.ext I.property

end ConceptAndClosedIdeals

section ConceptSwap

variable {L : Type*} [PartialOrder L] [OrderBot L]

variable (L) in
/-- Swapping extent and intent defines an order-reversing involution on
`Concept L L (Disjoint : L → L → Prop)`. -/
def conceptDisjointSwapOrderIso :
    (Concept L L (Disjoint : L → L → Prop))ᵒᵈ ≃o Concept L L (Disjoint : L → L → Prop) where
  toFun c :=
    { extent := (OrderDual.ofDual c).intent
      intent := (OrderDual.ofDual c).extent
      upperPolar_extent := by
        rw [← lowerPolar_disjoint_eq_upperPolar]
        exact (OrderDual.ofDual c).lowerPolar_intent
      lowerPolar_intent := by
        rw [lowerPolar_disjoint_eq_upperPolar]
        exact (OrderDual.ofDual c).upperPolar_extent }
  invFun d :=
    OrderDual.toDual
      { extent := d.intent
        intent := d.extent
        upperPolar_extent := by
          rw [← lowerPolar_disjoint_eq_upperPolar]
          exact d.lowerPolar_intent
        lowerPolar_intent := by
          rw [lowerPolar_disjoint_eq_upperPolar]
          exact d.upperPolar_extent }
  left_inv c := OrderDual.ext (Concept.ext rfl)
  right_inv _ := Concept.ext rfl
  map_rel_iff' := Concept.intent_subset_intent_iff

/-- Extent of `Order.conceptDisjointSwapOrderIso L c`. -/
@[simp, grind =]
theorem conceptDisjointSwapOrderIso_apply_extent
    (c : (Concept L L (Disjoint : L → L → Prop))ᵒᵈ) :
    (conceptDisjointSwapOrderIso L c).extent = (OrderDual.ofDual c).intent := rfl

/-- Intent of `Order.conceptDisjointSwapOrderIso L c`. -/
@[simp, grind =]
theorem conceptDisjointSwapOrderIso_apply_intent
    (c : (Concept L L (Disjoint : L → L → Prop))ᵒᵈ) :
    (conceptDisjointSwapOrderIso L c).intent = (OrderDual.ofDual c).extent := rfl

/-- Extent of `(Order.conceptDisjointSwapOrderIso L).symm d`. -/
@[simp, grind =]
theorem conceptDisjointSwapOrderIso_symm_apply_extent
    (d : Concept L L (Disjoint : L → L → Prop)) :
    (OrderDual.ofDual ((conceptDisjointSwapOrderIso L).symm d)).extent = d.intent := rfl

end ConceptSwap

/-- `Order.disjointExtentOrderIsoConcept` intertwines `Order.disjointIdeal` with swapping
extent and intent via `Order.conceptDisjointSwapOrderIso`. -/
theorem disjointExtentOrderIsoConcept_disjointIdeal {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L]
    (I : {I : Order.Ideal L // IsExtent (Disjoint : L → L → Prop) (I : Set L)}) :
    disjointExtentOrderIsoConcept L ⟨disjointIdeal (I.val : Set L), isExtent_disjointIdeal _⟩ =
      conceptDisjointSwapOrderIso L (OrderDual.toDual (disjointExtentOrderIsoConcept L I)) :=
  Concept.ext rfl

end Order

end DisjointnessPolars

section ZeroDistributiveWitnesses

/-- Positive nontrivial witness: `Bool` is a nontrivial $0$-distributive lattice. -/
theorem IsZeroDistributive.exists_nontrivial :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : Nontrivial L),
      IsZeroDistributive L :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- On `Fin 2 → Bool`, the disjointness polar ideal of the singleton `{fun i ↦ decide (i = 0)}`
is the principal ideal generated by `fun i ↦ decide (i = 1)`. -/
theorem Order.disjointIdeal_singleton_fin2_bool :
    Order.disjointIdeal ({fun i : Fin 2 ↦ decide (i = 0)} : Set (Fin 2 → Bool)) =
      Order.Ideal.principal (fun i : Fin 2 ↦ decide (i = 1)) := by
  rw [SetLike.ext_iff]
  intro f
  simp only [Order.mem_disjointIdeal_iff, Set.mem_singleton_iff, forall_eq,
    Pi.disjoint_iff, Fin.forall_fin_two, Order.Ideal.mem_principal, Pi.le_def]
  simp only [disjoint_iff]
  cases f 0 <;> cases f 1 <;> simp

/-- Non-degenerate polar witness: on `Fin 2 → Bool`, `Order.disjointIdeal` sends
`{fun i ↦ decide (i = 0)}` to an ideal distinct from both `⊥` and `⊤`. -/
theorem Order.exists_nontrivial_disjointIdeal_proper :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : IsZeroDistributive L)
      (_ : Nontrivial L) (A : Set L),
      Order.disjointIdeal A ≠ ⊥ ∧ Order.disjointIdeal A ≠ ⊤ := by
  refine ⟨Fin 2 → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    {fun i : Fin 2 ↦ decide (i = 0)}, ?_, ?_⟩
  · rw [Order.disjointIdeal_singleton_fin2_bool]
    intro h
    have hmem : (fun i : Fin 2 ↦ decide (i = 1)) ∈
        Order.Ideal.principal (fun i : Fin 2 ↦ decide (i = 1)) := Order.Ideal.mem_principal_self
    rw [h, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
    have h1 := congrFun hmem 1
    simp at h1
  · rw [Order.disjointIdeal_singleton_fin2_bool]
    intro h
    have hmem : (fun i : Fin 2 ↦ decide (i = 0)) ∈ (⊤ : Order.Ideal (Fin 2 → Bool)) := trivial
    rw [← h, Order.Ideal.mem_principal] at hmem
    have h0 : (true : Bool) ≤ false := by simpa using hmem 0
    exact absurd h0 (by decide)

/-- Nontrivial formal concept witness: `Concept (Fin 2 → Bool) (Fin 2 → Bool) Disjoint` contains an
intermediate concept strictly between `⊥` and `⊤`. -/
theorem Order.exists_intermediate_concept_disjoint :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : IsZeroDistributive L)
      (c : Concept L L (Disjoint : L → L → Prop)), ⊥ < c ∧ c < ⊤ := by
  let e₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let e₁ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let I₁ : Order.Ideal (Fin 2 → Bool) := Order.disjointIdeal {e₀}
  let I₀ : Order.Ideal (Fin 2 → Bool) := Order.disjointIdeal (I₁ : Set (Fin 2 → Bool))
  let c : Concept (Fin 2 → Bool) (Fin 2 → Bool) (Disjoint : _ → _ → Prop) :=
    Order.disjointExtentOrderIsoConcept (Fin 2 → Bool)
      ⟨I₀, Order.isExtent_disjointIdeal (I₁ : Set (Fin 2 → Bool))⟩
  refine ⟨Fin 2 → Bool, inferInstance, inferInstance, inferInstance, c, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hext : (⊥ : Concept (Fin 2 → Bool) (Fin 2 → Bool) Disjoint).extent = c.extent :=
      congrArg Concept.extent h
    have he₀ : e₀ ∈ c.extent := by
      change e₀ ∈ (I₀ : Set (Fin 2 → Bool))
      exact Order.subset_disjointIdeal_disjointIdeal {e₀} rfl
    rw [← hext] at he₀
    have hbot : e₀ ∈ lowerPolar (Disjoint : (Fin 2 → Bool) → _ → Prop) Set.univ := he₀
    have hself : Disjoint e₀ e₀ := hbot (b := e₀) trivial
    have h0 := congrFun (disjoint_self.mp hself) 0
    simp [e₀] at h0
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hext : c.extent = (⊤ : Concept (Fin 2 → Bool) (Fin 2 → Bool) Disjoint).extent :=
      congrArg Concept.extent h
    have he₁ : e₁ ∈ c.extent := by
      rw [hext]
      trivial
    have hdisj : Disjoint e₁ e₁ := by
      change e₁ ∈ Order.disjointIdeal (I₁ : Set (Fin 2 → Bool)) at he₁
      rw [Order.mem_disjointIdeal_iff] at he₁
      apply he₁
      change e₁ ∈ Order.disjointIdeal {e₀}
      rw [Order.disjointIdeal_singleton_fin2_bool]
      exact Order.Ideal.mem_principal_self
    have h1 := congrFun (disjoint_self.mp hdisj) 1
    simp [e₁] at h1

/-- Interval witness: on `Fin 2 → Bool`, `Set.Iic (⊤ : Fin 2 → Bool)` is a nontrivial
$0$-distributive lattice. -/
theorem Set.Iic.exists_nontrivial_isZeroDistributive :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : IsZeroDistributive L) (a : L),
      Nontrivial (Set.Iic a) ∧ IsZeroDistributive (Set.Iic a) := by
  refine ⟨Fin 2 → Bool, inferInstance, inferInstance, inferInstance, ⊤, ?_, inferInstance⟩
  exact ⟨⟨⟨⊥, Set.mem_Iic.mpr bot_le⟩, ⟨⊤, Set.mem_Iic.mpr le_rfl⟩, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp at h0⟩⟩

/-- `WithTop` witness: `WithTop (Fin 2 → Bool)` is a nontrivial $0$-distributive lattice. -/
theorem WithTop.exists_nontrivial_isZeroDistributive :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : IsZeroDistributive L) (_ : Nontrivial L),
      IsZeroDistributive (WithTop L) ∧ Nontrivial (WithTop L) :=
  ⟨Fin 2 → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- Sublattice witness: on `Fin 2 → Bool`, `(⊤ : Sublattice (Fin 2 → Bool))` contains `⊥`, is
nontrivial, and is $0$-distributive. -/
theorem Sublattice.exists_nontrivial_isZeroDistributive :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : IsZeroDistributive L)
      (S : Sublattice L) (hbot : (⊥ : L) ∈ S),
      Nontrivial S ∧
        (let : OrderBot S := Subtype.orderBot hbot
        IsZeroDistributive S) := by
  refine ⟨Fin 2 → Bool, inferInstance, inferInstance, inferInstance, ⊤, trivial, ?_,
    Sublattice.isZeroDistributive_of_bot_mem ⊤ trivial⟩
  exact ⟨⟨⟨⊥, trivial⟩, ⟨⊤, trivial⟩, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp at h0⟩⟩

/-- Ideal witness: on `Fin 2 → Bool`, the principal ideal generated by
`fun i : Fin 2 ↦ decide (i = 0)` is nontrivial and $0$-distributive. -/
theorem Order.Ideal.exists_nontrivial_isZeroDistributive :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : IsZeroDistributive L)
      (K : Order.Ideal L),
      Nontrivial K ∧
        (let : Lattice K := Subtype.lattice (fun _ _ hx hy ↦ Order.Ideal.sup_mem hx hy)
          (fun _ _ hx _ ↦ K.lower inf_le_left hx)
        let : OrderBot K := Subtype.orderBot K.bot_mem
        IsZeroDistributive K) := by
  let e₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let K : Order.Ideal (Fin 2 → Bool) := Order.Ideal.principal e₀
  refine ⟨Fin 2 → Bool, inferInstance, inferInstance, inferInstance, K, ?_,
    Order.Ideal.isZeroDistributive K⟩
  refine ⟨⟨⟨⊥, K.bot_mem⟩, ⟨e₀, Order.Ideal.mem_principal_self⟩, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Subtype.val h) 0
  simp [e₀] at h0

end ZeroDistributiveWitnesses
