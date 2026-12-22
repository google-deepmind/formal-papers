/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SelectionPrinciples.Covers
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Topology.Order.UpperLowerSetTopology

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Covering Properties of Linearly and Well-Ordered Lower-Set Topologies

This module develops the order-theoretic and covering-property theory of lower-set topologies
(`Topology.IsLowerSet` and `Topology.WithLowerSet`) on linearly ordered and well-ordered types,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Order-theoretic and cardinality instances** (`Nontrivial`, `PartialOrder`, `LinearOrder`,
   `WellFoundedLT`, `NoMaxOrder`, `OrderBot`, `Countable`, `Uncountable`) and `@[scoped simp]`
   bridges (`toLowerSet_lt_iff`, `ofLowerSet_lt_iff`, `toLowerSet_bot`, `ofLowerSet_bot`,
   `typeLT_withLowerSet`) on `Topology.WithLowerSet α`.
2. **Open-set trichotomy and well-order classification**: inclusion comparability
   (`Topology.IsLowerSet.subset_or_subset_of_isOpen`) and star comparability
   (`Topology.IsLowerSet.star_sdiff_eq_empty_of_le`) on linearly ordered lower-set spaces, and the
   exact classification of open sets on well-ordered lower-set spaces as `Set.univ` or unique
   principal initial segments `Set.Iio b` (`Order.isLowerSet_iff_eq_univ_or_exists_eq_Iio`,
   `Topology.IsLowerSet.isOpen_iff_eq_univ_or_exists_eq_Iio`,
   `Topology.IsLowerSet.existsUnique_eq_Iio_of_isOpen_ne_univ`).
3. **Finite initial segments**: order-type bound `≤ ω` and countability for well-orders with finite
   initial segments (`Order.type_le_omega0_of_wellFoundedLT_finite_Iio`,
   `Order.countable_of_wellFoundedLT_finite_Iio`).
4. **Collapse of cover classes**: equality `omegaOpenCovers α = properOpenCovers α` and
   `largeOpenCovers α = properOpenCovers α` on nonempty linearly ordered lower-set spaces,
   emptiness of `properOpenCovers α` under `OrderTop`, and canonical $\omega$-open covers
   `Set.range Set.Iio` under `NoMaxOrder`.
5. **Exact cofinality dichotomy for open $\gamma$-covers**: on well-ordered lower-set spaces, every
   open $\gamma$-cover is countable (`Topology.IsLowerSet.countable_of_mem_gammaOpenCovers`), no
   countable proper open cover exists when $\aleph_0 < \mathrm{cof}(\mathrm{typeLT}\,\alpha)$
   (`Topology.IsLowerSet.not_mem_properOpenCovers_of_countable_of_aleph0_lt_cof`), and
   `(gammaOpenCovers α).Nonempty ↔ (Ordinal.type (α := α) (· < ·)).cof = Cardinal.aleph0`
   (`Topology.IsLowerSet.nonempty_gammaOpenCovers_iff_cof_eq_aleph0`), verified via fundamental
   sequences together with benchmark examples on `ℕ`, `(Ordinal.omega Ordinal.omega0).ToType`,
   `(Ordinal.omega 1).ToType`, and `Set.Iio (Ordinal.omega 1)`.

## Main definitions

- `Topology.WithLowerSet.instNontrivial`, `Topology.WithLowerSet.instPartialOrder`,
  `Topology.WithLowerSet.instLinearOrder`, `Topology.WithLowerSet.instWellFoundedLT`,
  `Topology.WithLowerSet.instNoMaxOrder`, `Topology.WithLowerSet.instOrderBot`,
  `Topology.WithLowerSet.instCountable`, `Topology.WithLowerSet.instUncountable`: scoped
  order-theoretic and cardinality instances transported to `Topology.WithLowerSet α`.

## Main results

- `Topology.WithLowerSet.toLowerSet_lt_iff`, `Topology.WithLowerSet.ofLowerSet_lt_iff`,
  `Topology.WithLowerSet.toLowerSet_bot`, `Topology.WithLowerSet.ofLowerSet_bot`,
  `Topology.WithLowerSet.typeLT_withLowerSet`: `@[scoped simp]` order and ordinal-type bridges on
  `Topology.WithLowerSet α`.
- `Topology.IsLowerSet.subset_or_subset_of_isOpen`,
  `Topology.IsLowerSet.star_sdiff_eq_empty_of_le`,
  `Order.isLowerSet_iff_eq_univ_or_exists_eq_Iio`,
  `Topology.IsLowerSet.isOpen_iff_eq_univ_or_exists_eq_Iio`,
  `Topology.IsLowerSet.existsUnique_eq_Iio_of_isOpen_ne_univ`: open-set comparability and
  classification of opens in linearly and well-ordered lower-set topologies.
- `Order.type_le_omega0_of_wellFoundedLT_finite_Iio`,
  `Order.countable_of_wellFoundedLT_finite_Iio`: order-type and countability bounds for well-orders
  with finite initial segments.
- `Topology.IsLowerSet.properOpenCovers_eq_empty_of_orderTop`,
  `Topology.IsLowerSet.isOmegaCover_of_mem_properOpenCovers`,
  `Topology.IsLowerSet.isLargeCover_of_mem_properOpenCovers`,
  `Topology.IsLowerSet.omegaOpenCovers_eq_properOpenCovers`,
  `Topology.IsLowerSet.largeOpenCovers_eq_properOpenCovers`,
  `Topology.IsLowerSet.range_Iio_mem_omegaOpenCovers`,
  `Topology.IsLowerSet.nonempty_omegaOpenCovers_of_noMaxOrder`: collapse of proper, large, and
  $\omega$-open covers on linearly ordered lower-set spaces.
- `Order.nonempty_of_one_lt_cof`, `Order.noMaxOrder_of_one_lt_cof`,
  `Order.nonempty_of_aleph0_lt_cof`, `Order.noMaxOrder_of_aleph0_lt_cof`,
  `Topology.IsLowerSet.countable_of_mem_gammaOpenCovers`,
  `Topology.IsLowerSet.not_mem_properOpenCovers_of_countable_of_aleph0_lt_cof`,
  `Topology.IsLowerSet.not_mem_gammaOpenCovers_of_aleph0_lt_cof`,
  `Topology.IsLowerSet.gammaOpenCovers_eq_empty_of_aleph0_lt_cof`,
  `Topology.IsLowerSet.nonempty_omegaOpenCovers_of_aleph0_lt_cof`,
  `Topology.IsLowerSet.exists_mem_gammaOpenCovers_of_cof_eq_aleph0`,
  `Topology.IsLowerSet.nonempty_gammaOpenCovers_iff_cof_eq_aleph0`: cofinality dichotomy for open
  $\gamma$-covers on well-ordered lower-set spaces.
- `Topology.WithLowerSet.exists_mem_gammaOpenCovers_withLowerSet_nat`,
  `Topology.WithLowerSet.uncountable_and_nonempty_gammaOpenCovers_withLowerSet_omega_omega0`,
  `Topology.WithLowerSet.nontrivial_withLowerSet_omega_one`,
  `Topology.WithLowerSet.noMaxOrder_withLowerSet_omega_one`,
  `Topology.WithLowerSet.uncountable_withLowerSet_omega_one`,
  `Topology.WithLowerSet.nonempty_omegaOpenCovers_withLowerSet_omega_one`,
  `Topology.WithLowerSet.gammaOpenCovers_withLowerSet_omega_one`,
  `Topology.WithLowerSet.nontrivial_withLowerSet_Iio_omega_one`,
  `Topology.WithLowerSet.noMaxOrder_withLowerSet_Iio_omega_one`,
  `Topology.WithLowerSet.uncountable_withLowerSet_Iio_omega_one`,
  `Topology.WithLowerSet.nonempty_omegaOpenCovers_withLowerSet_Iio_omega_one`,
  `Topology.WithLowerSet.gammaOpenCovers_withLowerSet_Iio_omega_one`: concrete instantiations on
  `ℕ`, $\omega_\omega$, and $\omega_1$.

## References

- [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A compendium
  of continuous lattices*][GierzEtAl1980] (1980), Springer-Verlag, Berlin–New York,
  ISBN 3-540-10111-X, MR614752.
- [R. Engelking, *General topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, ISBN 3-88538-006-4, MR1039321.
- M. Scheepers, *Combinatorics of open covers I: Ramsey theory*, Topology and its Applications 69
  (1996), 31–62.
- T. Jech, *Set Theory* (2003), 3rd Millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, Ch. 3 & Ch. 5, ISBN 978-3-540-44085-7.
* Dominic van der Zypen, *${Ω\choose T}\neq {Ω\choose Γ}$*, arXiv:2509.00032 (2025) (source
  licensed under CC BY 4.0).

## Tags

lower-set topology, Alexandrov topology, well-order, cofinality, selection principles, omega-cover,
gamma-cover
-/

public section

open Set TopologicalSpace Topology

/-! ### Order-Theoretic Instances and `@[simp]` Bridges on `Topology.WithLowerSet` -/

namespace Topology.WithLowerSet

section InstancesAndSimp
variable {α : Type*}

/-- `Topology.WithLowerSet α` inherits `Nontrivial` from `α`. -/
scoped instance instNontrivial [Nontrivial α] : Nontrivial (WithLowerSet α) := ‹Nontrivial α›

/-- `Topology.WithLowerSet α` inherits `PartialOrder` from `α`. -/
scoped instance instPartialOrder [PartialOrder α] : PartialOrder (WithLowerSet α) :=
  ‹PartialOrder α›

/-- `Topology.WithLowerSet α` inherits `LinearOrder` from `α`. -/
scoped instance instLinearOrder [LinearOrder α] : LinearOrder (WithLowerSet α) := ‹LinearOrder α›

/-- `Topology.WithLowerSet α` inherits `WellFoundedLT` from `α`. -/
scoped instance instWellFoundedLT [Preorder α] [WellFoundedLT α] :
    WellFoundedLT (WithLowerSet α) := ‹WellFoundedLT α›

/-- `Topology.WithLowerSet α` inherits `NoMaxOrder` from `α`. -/
scoped instance instNoMaxOrder [Preorder α] [NoMaxOrder α] : NoMaxOrder (WithLowerSet α) :=
  ‹NoMaxOrder α›

/-- `Topology.WithLowerSet α` inherits `OrderBot` from `α`. -/
scoped instance instOrderBot [Preorder α] [OrderBot α] : OrderBot (WithLowerSet α) := ‹OrderBot α›

/-- `Topology.WithLowerSet α` inherits `Countable` from `α`. -/
scoped instance instCountable [Countable α] : Countable (WithLowerSet α) := ‹Countable α›

/-- `Topology.WithLowerSet α` inherits `Uncountable` from `α`. -/
scoped instance instUncountable [Uncountable α] : Uncountable (WithLowerSet α) := ‹Uncountable α›

/-- Strict order equivalence for `toLowerSet`. -/
@[scoped simp, scoped grind =]
theorem toLowerSet_lt_iff [Preorder α] {a b : α} :
    toLowerSet a < toLowerSet b ↔ a < b := Iff.rfl

/-- Strict order equivalence for `ofLowerSet`. -/
@[scoped simp, scoped grind =]
theorem ofLowerSet_lt_iff [Preorder α] {a b : WithLowerSet α} :
    ofLowerSet a < ofLowerSet b ↔ a < b := Iff.rfl

/-- `toLowerSet` preserves `⊥`. -/
@[scoped simp, scoped grind =]
theorem toLowerSet_bot [Preorder α] [OrderBot α] :
    toLowerSet (⊥ : α) = ⊥ := rfl

/-- `ofLowerSet` preserves `⊥`. -/
@[scoped simp, scoped grind =]
theorem ofLowerSet_bot [Preorder α] [OrderBot α] :
    ofLowerSet (⊥ : WithLowerSet α) = ⊥ := rfl

/-- Equipping a well-order with the lower-set topology preserves its order type. -/
@[scoped simp]
theorem typeLT_withLowerSet [LinearOrder α] [WellFoundedLT α] :
    Ordinal.type (α := WithLowerSet α) (· < ·) = Ordinal.type (α := α) (· < ·) :=
  (ofLowerSetOrderIso (α := α)).ordinalType_congr

end InstancesAndSimp

end Topology.WithLowerSet

/-! ### Open-Set Trichotomy, Chain Comparability, and Well-Order Classification -/

namespace Topology.IsLowerSet

section LinearOrder
variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- In a linearly ordered space equipped with the lower-set topology, the open sets are totally
ordered by inclusion. -/
theorem subset_or_subset_of_isOpen {U V : Set α} (hU : IsOpen U) (hV : IsOpen V) :
    U ⊆ V ∨ V ⊆ U :=
  (isOpen_iff_isLowerSet.mp hU).total (isOpen_iff_isLowerSet.mp hV)

end LinearOrder

section Preorder
variable {α : Type*} [Preorder α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- In a preordered space equipped with the lower-set topology, if `x ≤ y`, then every open set in
a family `𝒰` containing `y` also contains `x`. -/
theorem star_sdiff_eq_empty_of_le {𝒰 : Set (Set α)} (hopen : ∀ U ∈ 𝒰, IsOpen U)
    {x y : α} (hxy : x ≤ y) :
    {U ∈ 𝒰 | y ∈ U} \ {U ∈ 𝒰 | x ∈ U} = ∅ :=
  sdiff_eq_empty.mpr fun U ⟨hU𝒰, hyU⟩ ↦
    ⟨hU𝒰, (isOpen_iff_isLowerSet.mp (hopen U hU𝒰)) hxy hyU⟩

end Preorder

end Topology.IsLowerSet

namespace Order

section WellOrdered
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- In a well-ordered set, a subset is a lower set if and only if it is either the whole space or
a principal open initial segment `Set.Iio b`. -/
theorem isLowerSet_iff_eq_univ_or_exists_eq_Iio {U : Set α} :
    IsLowerSet U ↔ U = univ ∨ ∃ b : α, U = Iio b := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · by_cases hne : U = univ
    · exact Or.inl hne
    · have hc : Uᶜ.Nonempty := nonempty_compl.mpr hne
      let b : α := wellFounded_lt.min Uᶜ hc
      refine Or.inr ⟨b, ext fun x ↦ ⟨fun hxU ↦ ?_, fun hxIio ↦ ?_⟩⟩
      · by_contra hbx
        rw [mem_Iio, not_lt] at hbx
        exact (wellFounded_lt.min_mem Uᶜ hc) (hU hbx hxU)
      · exact wellFounded_lt.mem_of_lt_min_compl hxIio
  · rintro (rfl | ⟨b, rfl⟩)
    · exact isLowerSet_univ
    · exact IsLowerSet.Iio b

end WellOrdered

end Order

namespace Topology.IsLowerSet

section WellOrdered
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- In a well-ordered set equipped with the lower-set topology, a subset is open if and only if it
is `Set.univ` or a principal open initial segment `Set.Iio b`. -/
theorem isOpen_iff_eq_univ_or_exists_eq_Iio {U : Set α} :
    IsOpen U ↔ U = univ ∨ ∃ b : α, U = Iio b :=
  isOpen_iff_isLowerSet.trans Order.isLowerSet_iff_eq_univ_or_exists_eq_Iio

/-- In a well-ordered set equipped with the lower-set topology, every proper open set is uniquely
represented as `Set.Iio b`. -/
theorem existsUnique_eq_Iio_of_isOpen_ne_univ {U : Set α} (hU : IsOpen U) (hne : U ≠ univ) :
    ∃! b : α, U = Iio b := by
  obtain ⟨b, rfl⟩ := (isOpen_iff_eq_univ_or_exists_eq_Iio.mp hU).resolve_left hne
  exact ⟨b, rfl, fun c hc ↦ Iio_inj.mp hc.symm⟩

end WellOrdered

end Topology.IsLowerSet

/-! ### Well-Orders with Finite Initial Segments and Limit-Ordinal Cofinality -/

namespace Order

section WellOrderCountable
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- A well-ordered set in which every initial segment `Set.Iio x` is finite has order type at most
`Ordinal.omega0`. -/
theorem type_le_omega0_of_wellFoundedLT_finite_Iio (hfin : ∀ x : α, (Iio x).Finite) :
    Ordinal.type (α := α) (· < ·) ≤ Ordinal.omega0 := by
  refine le_of_forall_lt fun o ho ↦ ?_
  rw [← Ordinal.typein_enum (r := (· < ·)) ho, ← Cardinal.ord_aleph0, Cardinal.lt_ord,
    Ordinal.card_typein]
  exact Cardinal.mk_subtype_lt_aleph0_iff.mpr (hfin _)

/-- A well-ordered set in which every initial segment `Set.Iio x` is finite is countable. -/
theorem countable_of_wellFoundedLT_finite_Iio (hfin : ∀ x : α, (Iio x).Finite) : Countable α := by
  have hle : (Ordinal.type (α := α) (· < ·)).card ≤ Cardinal.aleph0 := by
    simpa only [Ordinal.card_omega0] using
      Ordinal.card_le_card (type_le_omega0_of_wellFoundedLT_finite_Iio hfin)
  rw [Ordinal.card_type] at hle
  exact Cardinal.mk_le_aleph0_iff.mp hle

end WellOrderCountable

section LimitCofinality
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- A well-ordered set whose order type has cofinality strictly greater than `1` is nonempty. -/
theorem nonempty_of_one_lt_cof (hcof : 1 < (Ordinal.type (α := α) (· < ·)).cof) : Nonempty α :=
  Ordinal.type_ne_zero_iff_nonempty.mp (Ordinal.one_lt_cof_iff.mp hcof).ne_zero

/-- A well-ordered set whose order type has cofinality strictly greater than `1` has no maximum
element. -/
theorem noMaxOrder_of_one_lt_cof (hcof : 1 < (Ordinal.type (α := α) (· < ·)).cof) :
    NoMaxOrder α :=
  Ordinal.isSuccPrelimit_type_lt_iff.mp (Ordinal.one_lt_cof_iff.mp hcof).isSuccPrelimit

/-- A well-ordered set whose order type has uncountable cofinality is nonempty. -/
theorem nonempty_of_aleph0_lt_cof
    (hcof : Cardinal.aleph0 < (Ordinal.type (α := α) (· < ·)).cof) : Nonempty α :=
  nonempty_of_one_lt_cof (Cardinal.one_lt_aleph0.trans hcof)

/-- A well-ordered set whose order type has uncountable cofinality has no maximum element. -/
theorem noMaxOrder_of_aleph0_lt_cof
    (hcof : Cardinal.aleph0 < (Ordinal.type (α := α) (· < ·)).cof) : NoMaxOrder α :=
  noMaxOrder_of_one_lt_cof (Cardinal.one_lt_aleph0.trans hcof)

end LimitCofinality

end Order

/-! ### Open Cover Classes in Linearly Ordered Lower-Set Topologies -/

namespace Topology.IsLowerSet

section OrderTop
variable (α : Type*) [Preorder α] [OrderTop α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- Any preordered space with a greatest element `⊤` admits no proper open covers in its lower-set
topology, because every lower set containing `⊤` equals `Set.univ`. -/
theorem properOpenCovers_eq_empty_of_orderTop : properOpenCovers α = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨hopen, hprop⟩ := mem_properOpenCovers_iff.mp h𝒰
  obtain ⟨U, hU𝒰, htopU⟩ := hprop.exists_mem (⊤ : α)
  have hUniv : U = univ := (isOpen_iff_isLowerSet.mp (hopen U hU𝒰)).top_mem.mp htopU
  exact (isProperCover_iff.mp hprop).2 (hUniv ▸ hU𝒰)

end OrderTop

section LinearCovers
variable {α : Type*} [Nonempty α] [LinearOrder α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- On any nonempty linearly ordered lower-set space, every proper open cover is an open
$\omega$-cover. -/
theorem isOmegaCover_of_mem_properOpenCovers {𝒰 : Set (Set α)} (h𝒰 : 𝒰 ∈ properOpenCovers α) :
    IsOmegaCover 𝒰 := by
  obtain ⟨hopen, hprop⟩ := mem_properOpenCovers_iff.mp h𝒰
  refine isOmegaCover_iff.mpr ⟨hprop, fun A ↦ ?_⟩
  by_cases hAne : A.Nonempty
  · let m : α := A.max' hAne
    obtain ⟨U, hU𝒰, hmU⟩ := hprop.exists_mem m
    refine ⟨U, hU𝒰, fun x hx ↦ ?_⟩
    exact (isOpen_iff_isLowerSet.mp (hopen U hU𝒰)) (A.le_max' x hx) hmU
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    obtain ⟨x₀⟩ := ‹Nonempty α›
    obtain ⟨U, hU𝒰, _⟩ := hprop.exists_mem x₀
    exact ⟨U, hU𝒰, by simp⟩

/-- On any nonempty linearly ordered lower-set space, every proper open cover is a large open
cover. -/
theorem isLargeCover_of_mem_properOpenCovers {𝒰 : Set (Set α)} (h𝒰 : 𝒰 ∈ properOpenCovers α) :
    IsLargeCover 𝒰 :=
  (isOmegaCover_of_mem_properOpenCovers h𝒰).isLargeCover

variable (α) in
/-- On any nonempty linearly ordered lower-set space, open $\omega$-covers coincide with proper open
covers: `omegaOpenCovers α = properOpenCovers α`. -/
theorem omegaOpenCovers_eq_properOpenCovers : omegaOpenCovers α = properOpenCovers α := by
  refine Subset.antisymm
    ((omegaOpenCovers_subset_largeOpenCovers α).trans (largeOpenCovers_subset_properOpenCovers α))
    fun 𝒰 h𝒰 ↦ ?_
  exact mem_omegaOpenCovers_iff.mpr
    ⟨(mem_properOpenCovers_iff.mp h𝒰).1, isOmegaCover_of_mem_properOpenCovers h𝒰⟩

variable (α) in
/-- On any nonempty linearly ordered lower-set space, large open covers coincide with proper open
covers: `largeOpenCovers α = properOpenCovers α`. -/
theorem largeOpenCovers_eq_properOpenCovers : largeOpenCovers α = properOpenCovers α := by
  refine Subset.antisymm (largeOpenCovers_subset_properOpenCovers α) fun 𝒰 h𝒰 ↦ ?_
  exact mem_largeOpenCovers_iff.mpr
    ⟨(mem_properOpenCovers_iff.mp h𝒰).1, isLargeCover_of_mem_properOpenCovers h𝒰⟩

end LinearCovers

section NoMaxOrderCovers
variable (α : Type*) [Nonempty α] [LinearOrder α] [NoMaxOrder α]
  [TopologicalSpace α] [Topology.IsLowerSet α]

/-- On any nonempty linearly ordered lower-set space without a maximum element, the family
`Set.range Set.Iio` of principal open initial segments is an open $\omega$-cover. -/
theorem range_Iio_mem_omegaOpenCovers :
    range (Iio : α → Set α) ∈ omegaOpenCovers α := by
  rw [omegaOpenCovers_eq_properOpenCovers]
  refine mem_properOpenCovers_iff.mpr
    ⟨?_, isProperCover_iff.mpr ⟨(sUnion_range (Iio : α → Set α)).trans iUnion_Iio, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact isOpen_iff_isLowerSet.mpr (IsLowerSet.Iio a)
  · rintro ⟨a, ha⟩
    exact lt_irrefl a (show a ∈ Iio a from ha.symm ▸ mem_univ a)

/-- Every nonempty linearly ordered lower-set space without a maximum element admits an open
$\omega$-cover. -/
theorem nonempty_omegaOpenCovers_of_noMaxOrder : (omegaOpenCovers α).Nonempty :=
  ⟨_, range_Iio_mem_omegaOpenCovers α⟩

end NoMaxOrderCovers

/-! ### Exact Cofinality Dichotomy for Open $\gamma$-Covers on Well-Orders -/

section WellOrderedGamma
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] [TopologicalSpace α] [Topology.IsLowerSet α]

private lemma exists_upperBound_of_isOpen_notMem_univ {𝒰 : Set (Set α)}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (huniv : univ ∉ 𝒰) :
    ∃ b : 𝒰 → α, ∀ U : 𝒰, U.val = Iio (b U) :=
  Classical.axiomOfChoice fun U : 𝒰 ↦
    (existsUnique_eq_Iio_of_isOpen_ne_univ (hopen U.val U.property) fun h ↦ huniv
        (h ▸ U.property)).exists

/-- On a well-ordered space equipped with the lower-set topology, every open $\gamma$-cover is
countable. -/
theorem countable_of_mem_gammaOpenCovers {𝒰 : Set (Set α)} (h𝒰 : 𝒰 ∈ gammaOpenCovers α) :
    𝒰.Countable := by
  obtain ⟨hopen, hgam⟩ := mem_gammaOpenCovers_iff.mp h𝒰
  obtain ⟨hprop, _, hmiss⟩ := isGammaCover_iff.mp hgam
  obtain ⟨b, hb⟩ := exists_upperBound_of_isOpen_notMem_univ hopen (isProperCover_iff.mp hprop).2
  have hb_inj : Function.Injective b := fun U₁ U₂ hEq ↦ Subtype.ext (by rw [hb U₁, hb U₂, hEq])
  let S : Set α := range b
  let φ : S → Set α := fun y ↦ Iio y.val
  have hφ_inj : Function.Injective φ := fun _ _ hEq ↦ Subtype.ext (Iio_injective hEq)
  have hfin_Iio : ∀ x : S, (Iio x).Finite := fun x ↦ by
    have hφ_sub : φ '' Iio x ⊆ {V ∈ 𝒰 | x.val ∉ V} := by
      rintro _ ⟨y, hyx, rfl⟩
      obtain ⟨W, hW⟩ := y.property
      refine ⟨?_, fun hxmem ↦ lt_asymm (show x.val < y.val from hxmem) hyx⟩
      change Iio y.val ∈ 𝒰
      rw [← hW, ← hb W]
      exact W.property
    exact ((hmiss x.val).subset hφ_sub).of_finite_image hφ_inj.injOn
  have : Countable S := Order.countable_of_wellFoundedLT_finite_Iio hfin_Iio
  have hfac_inj : Function.Injective (rangeFactorization b) := fun U₁ U₂ hEq ↦
    hb_inj (congrArg Subtype.val hEq)
  exact countable_coe_iff.mp hfac_inj.countable

/-- On a well-ordered lower-set space whose order type has uncountable cofinality, no countable
family of sets is a proper open cover. -/
theorem not_mem_properOpenCovers_of_countable_of_aleph0_lt_cof
    (hcof : Cardinal.aleph0 < (Ordinal.type (α := α) (· < ·)).cof)
    {𝒰 : Set (Set α)} (hcnt : 𝒰.Countable) :
    𝒰 ∉ properOpenCovers α := by
  intro h𝒰
  obtain ⟨hopen, hprop⟩ := mem_properOpenCovers_iff.mp h𝒰
  obtain ⟨b, hb⟩ := exists_upperBound_of_isOpen_notMem_univ hopen (isProperCover_iff.mp hprop).2
  have : Countable 𝒰 := hcnt.to_subtype
  have hsup : ⨆ U : 𝒰, Ordinal.typein (α := α) (· < ·) (b U) <
      Ordinal.type (α := α) (· < ·) :=
    Ordinal.iSup_lt_of_lt_cof (Cardinal.mk_le_aleph0.trans_lt hcof)
      fun U ↦ Ordinal.typein_lt_type (· < ·) (b U)
  let x : α := Ordinal.enum (α := α) (· < ·) ⟨⨆ U : 𝒰, Ordinal.typein (α := α) (· < ·) (b U), hsup⟩
  obtain ⟨U, hU𝒰, hxU⟩ := hprop.exists_mem x
  have hxlt : x < b ⟨U, hU𝒰⟩ := by
    change x ∈ (⟨U, hU𝒰⟩ : 𝒰).val at hxU
    rwa [hb ⟨U, hU𝒰⟩] at hxU
  have hordlt : Ordinal.typein (α := α) (· < ·) x <
      Ordinal.typein (α := α) (· < ·) (b ⟨U, hU𝒰⟩) :=
    (Ordinal.typein_lt_typein (· < ·)).mpr hxlt
  rw [Ordinal.typein_enum] at hordlt
  exact hordlt.not_ge
    (Ordinal.le_iSup (fun V : 𝒰 ↦ Ordinal.typein (α := α) (· < ·) (b V)) ⟨U, hU𝒰⟩)

/-- On a well-ordered lower-set space whose order type has uncountable cofinality, no family of
sets is an open $\gamma$-cover. -/
theorem not_mem_gammaOpenCovers_of_aleph0_lt_cof
    (hcof : Cardinal.aleph0 < (Ordinal.type (α := α) (· < ·)).cof)
    (𝒰 : Set (Set α)) :
    𝒰 ∉ gammaOpenCovers α := fun h𝒰 ↦
  not_mem_properOpenCovers_of_countable_of_aleph0_lt_cof hcof
    (countable_of_mem_gammaOpenCovers h𝒰)
    (((gammaOpenCovers_subset_omegaOpenCovers α).trans
      ((omegaOpenCovers_subset_largeOpenCovers α).trans
        (largeOpenCovers_subset_properOpenCovers α))) h𝒰)

variable (α) in
/-- A well-ordered lower-set space whose order type has uncountable cofinality admits no open
$\gamma$-covers: `gammaOpenCovers α = ∅`. -/
theorem gammaOpenCovers_eq_empty_of_aleph0_lt_cof
    (hcof : Cardinal.aleph0 < (Ordinal.type (α := α) (· < ·)).cof) :
    gammaOpenCovers α = ∅ :=
  eq_empty_iff_forall_notMem.mpr (not_mem_gammaOpenCovers_of_aleph0_lt_cof hcof)

variable (α) in
/-- A well-ordered lower-set space whose order type has uncountable cofinality always admits an
open $\omega$-cover. -/
theorem nonempty_omegaOpenCovers_of_aleph0_lt_cof
    (hcof : Cardinal.aleph0 < (Ordinal.type (α := α) (· < ·)).cof) :
    (omegaOpenCovers α).Nonempty := by
  have : Nonempty α := Order.nonempty_of_aleph0_lt_cof hcof
  have : NoMaxOrder α := Order.noMaxOrder_of_aleph0_lt_cof hcof
  exact nonempty_omegaOpenCovers_of_noMaxOrder α

/-- On a well-ordered lower-set space whose order type has cofinality $\aleph_0$, there exists an
open $\gamma$-cover (constructed from a fundamental sequence of length $\omega$). -/
theorem exists_mem_gammaOpenCovers_of_cof_eq_aleph0
    (hcof : (Ordinal.type (α := α) (· < ·)).cof = Cardinal.aleph0) :
    ∃ 𝒰 : Set (Set α), 𝒰 ∈ gammaOpenCovers α := by
  have hord : (Ordinal.type (α := α) (· < ·)).cof.ord = Ordinal.omega0 := by
    rw [hcof, Cardinal.ord_aleph0]
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq hord
  let a : ℕ → α := fun n ↦
    Ordinal.enum (α := α) (· < ·) (f ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩)
  have ha_strict : StrictMono a := fun m n hmn ↦ by
    dsimp only [a]
    rw [Ordinal.enum_lt_enum (r := (· < ·))]
    exact hf.strictMono (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hmn))
  let U : ℕ → Set α := fun n ↦ Iio (a n)
  have hU_inj : Function.Injective U := Iio_injective.comp ha_strict.injective
  have hU_open : ∀ V ∈ range U, IsOpen V := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_iff_isLowerSet.mpr (IsLowerSet.Iio (a n))
  have hU_univ : ∀ n, U n ≠ univ := fun n hEq ↦
    lt_irrefl (a n) (show a n ∈ U n from hEq.symm ▸ mem_univ (a n))
  have hU_evt : ∀ x : α, ∀ᶠ n in Filter.atTop, x ∈ U n := fun x ↦ by
    obtain ⟨_, ⟨⟨k, hk⟩, rfl⟩, hxk⟩ :=
      hf.isCofinal_range ⟨Ordinal.typein (α := α) (· < ·) x, Ordinal.typein_lt_type (· < ·) x⟩
    obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.mp hk
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    have hx_le : x ≤ a N := le_of_not_gt fun hgt ↦ by
      dsimp only [a] at hgt
      rw [← Ordinal.enum_typein (α := α) (· < ·) x, Ordinal.enum_lt_enum (r := (· < ·))] at hgt
      exact hgt.not_ge hxk
    exact hx_le.trans_lt (ha_strict (Nat.lt_of_succ_le hn))
  exact ⟨range U, mem_gammaOpenCovers_iff.mpr
    ⟨hU_open, isGammaCover_range_of_injective_eventually_mem hU_inj hU_univ hU_evt⟩⟩

variable (α) in
/-- **Cofinality Dichotomy for Open $\gamma$-Covers**: a well-ordered lower-set space admits an
open $\gamma$-cover if and only if the cofinality of its order type equals $\aleph_0$. -/
theorem nonempty_gammaOpenCovers_iff_cof_eq_aleph0 :
    (gammaOpenCovers α).Nonempty ↔
      (Ordinal.type (α := α) (· < ·)).cof = Cardinal.aleph0 := by
  refine ⟨fun ⟨𝒰, h𝒰⟩ ↦ ?_, fun hcof ↦ exists_mem_gammaOpenCovers_of_cof_eq_aleph0 hcof⟩
  obtain ⟨hopen, hgam⟩ := mem_gammaOpenCovers_iff.mp h𝒰
  have hprop : IsProperCover 𝒰 := (isGammaCover_iff.mp hgam).1
  have huniv : univ ∉ 𝒰 := (isProperCover_iff.mp hprop).2
  have hne : Nonempty α := by
    obtain ⟨U, hU𝒰, _⟩ := (isOmegaCover_iff.mp hgam.isOmegaCover).2 ∅
    have hU_ne : U ≠ univ := fun hEq ↦ huniv (hEq ▸ hU𝒰)
    obtain ⟨x, _⟩ := nonempty_compl.mpr hU_ne
    exact ⟨x⟩
  have hnomax : NoMaxOrder α := by
    refine ⟨fun m ↦ ?_⟩
    obtain ⟨U, hU𝒰, hmU⟩ := hprop.exists_mem m
    obtain ⟨b, hb, -⟩ := existsUnique_eq_Iio_of_isOpen_ne_univ (hopen U hU𝒰)
      fun hEq ↦ huniv (hEq ▸ hU𝒰)
    exact ⟨b, by rwa [hb] at hmU⟩
  have hlim : Order.IsSuccLimit (Ordinal.type (α := α) (· < ·)) :=
    Ordinal.isSuccLimit_iff.mpr
      ⟨Ordinal.type_ne_zero_of_nonempty _, Ordinal.isSuccPrelimit_type_lt⟩
  have hge : Cardinal.aleph0 ≤ (Ordinal.type (α := α) (· < ·)).cof :=
    Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hlim)
  have hle : (Ordinal.type (α := α) (· < ·)).cof ≤ Cardinal.aleph0 := by
    by_contra! hgt
    exact not_mem_gammaOpenCovers_of_aleph0_lt_cof hgt 𝒰 h𝒰
  exact le_antisymm hle hge

end WellOrderedGamma

end Topology.IsLowerSet

/-! ### Concrete Benchmark Witnesses (`ℕ`, $\omega_\omega$, and $\omega_1$) -/

namespace Topology.WithLowerSet

section Witnesses

/-- Countable benchmark witness: `Topology.WithLowerSet ℕ` admits an open $\gamma$-cover. -/
theorem exists_mem_gammaOpenCovers_withLowerSet_nat :
    (gammaOpenCovers (WithLowerSet ℕ)).Nonempty := by
  rw [IsLowerSet.nonempty_gammaOpenCovers_iff_cof_eq_aleph0, typeLT_withLowerSet,
    Ordinal.type_nat_lt, Ordinal.cof_omega0]

universe u

private lemma aleph0_lt_cof_withLowerSet_omega_one :
    Cardinal.aleph0 <
      (Ordinal.type (α := WithLowerSet (Ordinal.omega.{u} 1).ToType) (· < ·)).cof := by
  rw [typeLT_withLowerSet, Ordinal.type_toType, Cardinal.cof_omega_one, Cardinal.aleph0_lt_aleph]
  exact zero_lt_one

private lemma aleph0_lt_cof_withLowerSet_Iio_omega_one :
    Cardinal.aleph0 <
      (Ordinal.type (α := WithLowerSet (Iio (Ordinal.omega.{u} 1))) (· < ·)).cof := by
  rw [typeLT_withLowerSet, Ordinal.type_lt_Iio, ← Ordinal.lift_cof, Cardinal.cof_omega_one,
    ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_lt, Cardinal.aleph0_lt_aleph]
  exact zero_lt_one

/-- Uncountable singular-ordinal witness:
`Topology.WithLowerSet (Ordinal.omega Ordinal.omega0).ToType` is uncountable yet admits an open
$\gamma$-cover because $\mathrm{cof}(\omega_\omega) = \aleph_0$. -/
theorem uncountable_and_nonempty_gammaOpenCovers_withLowerSet_omega_omega0 :
    Uncountable (WithLowerSet (Ordinal.omega.{u} Ordinal.omega0.{u}).ToType) ∧
      (gammaOpenCovers
        (WithLowerSet (Ordinal.omega.{u} Ordinal.omega0.{u}).ToType)).Nonempty := by
  have : Uncountable (Ordinal.omega.{u} Ordinal.omega0.{u}).ToType := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_toType, Ordinal.card_omega,
      Cardinal.aleph0_lt_aleph]
    exact Ordinal.omega0_pos
  refine ⟨inferInstance, ?_⟩
  rw [IsLowerSet.nonempty_gammaOpenCovers_iff_cof_eq_aleph0, typeLT_withLowerSet,
    Ordinal.type_toType, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

/-- `Topology.WithLowerSet (Ordinal.omega 1).ToType` is nontrivial. -/
theorem nontrivial_withLowerSet_omega_one :
    Nontrivial (WithLowerSet (Ordinal.omega.{u} 1).ToType) := by
  have h01 : (0 : Ordinal.{u}) < 1 := zero_lt_one
  have h1lt : (1 : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
    Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have hlt : Ordinal.enum (α := (Ordinal.omega.{u} 1).ToType) (· < ·)
      ⟨0, (Ordinal.type_toType _).symm ▸ Ordinal.omega_pos 1⟩ <
      Ordinal.enum (α := (Ordinal.omega.{u} 1).ToType) (· < ·)
        ⟨1, (Ordinal.type_toType _).symm ▸ h1lt⟩ :=
    Ordinal.enum_lt_enum.mpr (Subtype.mk_lt_mk.mpr h01)
  exact ⟨⟨toLowerSet _, toLowerSet _, fun h ↦ hlt.ne (congrArg ofLowerSet h)⟩⟩

/-- `Topology.WithLowerSet (Ordinal.omega 1).ToType` has no maximum element. -/
theorem noMaxOrder_withLowerSet_omega_one :
    NoMaxOrder (WithLowerSet (Ordinal.omega.{u} 1).ToType) := by
  have : NoMaxOrder (Ordinal.omega.{u} 1).ToType := by
    rw [← Cardinal.ord_aleph 1]
    exact Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  exact inferInstance

/-- `Topology.WithLowerSet (Ordinal.omega 1).ToType` is uncountable. -/
theorem uncountable_withLowerSet_omega_one :
    Uncountable (WithLowerSet (Ordinal.omega.{u} 1).ToType) := by
  have : Uncountable (Ordinal.omega.{u} 1).ToType := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_toType, Ordinal.card_omega,
      Cardinal.aleph0_lt_aleph]
    exact zero_lt_one
  exact inferInstance

/-- `Topology.WithLowerSet (Ordinal.omega 1).ToType` admits an open $\omega$-cover. -/
theorem nonempty_omegaOpenCovers_withLowerSet_omega_one :
    (omegaOpenCovers (WithLowerSet (Ordinal.omega.{u} 1).ToType)).Nonempty :=
  IsLowerSet.nonempty_omegaOpenCovers_of_aleph0_lt_cof _ aleph0_lt_cof_withLowerSet_omega_one

/-- `Topology.WithLowerSet (Ordinal.omega 1).ToType` admits no open $\gamma$-covers. -/
theorem gammaOpenCovers_withLowerSet_omega_one :
    gammaOpenCovers (WithLowerSet (Ordinal.omega.{u} 1).ToType) = ∅ :=
  IsLowerSet.gammaOpenCovers_eq_empty_of_aleph0_lt_cof _ aleph0_lt_cof_withLowerSet_omega_one

/-- `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` is nontrivial. -/
theorem nontrivial_withLowerSet_Iio_omega_one :
    Nontrivial (WithLowerSet (Iio (Ordinal.omega.{u} 1))) := by
  have h1lt : (1 : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
    Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  exact ⟨⟨toLowerSet ⟨0, Ordinal.omega_pos 1⟩, toLowerSet ⟨1, h1lt⟩,
    fun h ↦ zero_ne_one (congrArg (fun x ↦ (ofLowerSet x).val) h)⟩⟩

/-- `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` has no maximum element. -/
theorem noMaxOrder_withLowerSet_Iio_omega_one :
    NoMaxOrder (WithLowerSet (Iio (Ordinal.omega.{u} 1))) := by
  have : NoMaxOrder (Iio (Ordinal.omega.{u} 1)) :=
    (Cardinal.isSuccLimit_omega 1).isSuccPrelimit.noMaxOrder_Iio
  exact inferInstance

/-- `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` is uncountable. -/
theorem uncountable_withLowerSet_Iio_omega_one :
    Uncountable (WithLowerSet (Iio (Ordinal.omega.{u} 1))) := by
  have : Uncountable (Iio (Ordinal.omega.{u} 1)) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Ordinal.cardinalMk_Iio, Ordinal.card_omega,
      ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_lt, Cardinal.aleph0_lt_aleph]
    exact zero_lt_one
  exact inferInstance

/-- `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` admits an open $\omega$-cover. -/
theorem nonempty_omegaOpenCovers_withLowerSet_Iio_omega_one :
    (omegaOpenCovers (WithLowerSet (Iio (Ordinal.omega.{u} 1)))).Nonempty :=
  IsLowerSet.nonempty_omegaOpenCovers_of_aleph0_lt_cof _ aleph0_lt_cof_withLowerSet_Iio_omega_one

/-- `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` admits no open $\gamma$-covers. -/
theorem gammaOpenCovers_withLowerSet_Iio_omega_one :
    gammaOpenCovers (WithLowerSet (Iio (Ordinal.omega.{u} 1))) = ∅ :=
  IsLowerSet.gammaOpenCovers_eq_empty_of_aleph0_lt_cof _ aleph0_lt_cof_withLowerSet_Iio_omega_one

end Witnesses

end Topology.WithLowerSet

end
