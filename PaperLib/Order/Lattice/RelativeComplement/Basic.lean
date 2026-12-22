module

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Combinatorics.Enumerative.LucasLattice
public import PaperLib.Order.Lattice.ForbiddenSublattice
public import PaperLib.Order.Lattice.PrimeCongruence
public import PaperLib.Order.MobiusInversion.CrapoComplement
public import PaperLib.Order.Lattice.OrthomodularPoset.Saturated
public import PaperLib.Order.Lattice.Trellis.SpecialElements
public import Mathlib.Order.LatticeIntervals

/-!
# Relative Complements, Unbounded Poset Complements, and Distributive/Modular Triples

This module develops the order-theoretic foundations of relative complementation in partially
ordered sets and lattices, unbounded poset complements, and distributive and modular triples:

1. **Relative complements in posets and lattices (`PaperLib.Order.relComplSet`)**:
   - Defines `PaperLib.Order.relComplSet a b x` as the set of elements `y` satisfying
     `upperBounds {x, y} = upperBounds {b}` and `lowerBounds {x, y} = lowerBounds {a}` (equivalently
     `IsLUB {x, y} b ∧ IsGLB {x, y} a`), together with symmetry, inclusion in `Set.Icc a b`,
     order-convexity (`Set.OrdConnected`), order-duality, order-isomorphism transport, lattice
     specializations (`x ⊔ y = b ∧ x ⊓ y = a` and `IsCompl` in `Set.Icc a b` and `[⊥, ⊤]`), and
     the bridge to Crapo's `Finset.relComplFinset`.
2. **Relatively complemented posets and lattices (`PaperLib.Order.IsRelativelyComplemented`)**:
   - Defines the `Prop`-class `PaperLib.Order.IsRelativelyComplemented P`, characterizes it on
     lattices via `x ⊔ y = b ∧ x ⊓ y = a` and interval `ComplementedLattice (Set.Icc a b)`
     instances, proves permanence under `OrderDual` and `OrderIso`, bridges to
     `_root_.IsRelativelyComplemented` in `PaperLib.Order.Lattice.PrimeCongruence`, and derives
     `ComplementedLattice L` on bounded relatively complemented lattices as well as instances for
     Boolean algebras and complemented modular lattices.
3. **Unbounded poset complements (`PaperLib.Order.IsPosetCompl`)**:
   - Defines Chajda's unbounded poset complement predicate `PaperLib.Order.IsPosetCompl a b` via
     `lowerBounds (upperBounds {a, b}) = Set.univ` and
     `upperBounds (lowerBounds {a, b}) = Set.univ`, establishes symmetry, duality, order-isomorphism
     invariance, and equivalence with `IsCompl` on bounded posets.
4. **Distributive and modular triples (`PaperLib.Order.IsLatticeDistribTriple`,
   `PaperLib.Order.IsLatticeModularTriple`, `PaperLib.Order.IsDistribTriple`,
   `PaperLib.Order.IsModularTriple`)**:
   - Formalizes distributive and modular triples in both lattices and general posets (bridging
     `PaperLib.Order.IsLatticeDistribTriple` to `PaperLib.Order.IsJoinDistribTriple`)
     together with their symmetry, dual-cone characterizations, order-duality and order-isomorphism
     equivalences, and global characterizations of `IsDistribLattice`, `IsModularLattice`,
     `Order.IsDistributivePoset`, and `Order.IsModularPoset`. Note that because modular triples
     require `a ≤ c` as a conjunct, the global modular characterizations quantify over ordered pairs
     `a ≤ c`.
5. **Nontrivial separation witnesses**:
   - Concrete witnesses on `Bool`, `Fin 3`, `PentagonN5`, `ModularM (Fin 3)`, `DiamondM3`,
     `Greechie3x3`, and the $6$-element unbounded crown poset `_root_.CrownPoset 3`.

## Main definitions

- `PaperLib.Order.relComplSet`: set of relative complements of `x` in `[a, b]`.
- `PaperLib.Order.IsRelativelyComplemented`: `Prop`-class of relatively complemented posets.
- `PaperLib.Order.IsPosetCompl`: Chajda's unbounded poset complement predicate.
- `PaperLib.Order.IsLatticeDistribTriple`, `PaperLib.Order.IsLatticeModularTriple`: distributive
  and modular triples in lattices.
- `PaperLib.Order.IsDistribTriple`, `PaperLib.Order.IsModularTriple`: distributive and modular
  triples in arbitrary partial orders.

## Main results

- `PaperLib.Order.mem_relComplSet_iff_isLUB_isGLB`, `PaperLib.Order.ordConnected_relComplSet`,
  `PaperLib.Order.mem_relComplSet_iff_sup_inf`, `PaperLib.Order.mem_relComplSet_Icc_iff_isCompl`,
  `PaperLib.Order.coe_relComplFinset_eq_relComplSet`
- `PaperLib.Order.isRelativelyComplemented_iff_sup_inf`,
  `PaperLib.Order.isRelativelyComplemented_iff_complementedLattice_Icc`,
  `PaperLib.Order.isRelativelyComplemented_iff_primeCongruence`,
  `PaperLib.Order.IsRelativelyComplemented.toComplementedLattice`,
  `PaperLib.Order.ModularLattice.isRelativelyComplemented_of_complemented`
- `PaperLib.Order.isPosetCompl_iff_isCompl`
- `PaperLib.Order.isDistribLattice_iff_forall_isLatticeDistribTriple`,
  `PaperLib.Order.isModularLattice_iff_forall_isLatticeModularTriple`,
  `PaperLib.Order.isDistribTriple_iff_isLatticeDistribTriple`,
  `PaperLib.Order.isModularTriple_iff_isLatticeModularTriple`,
  `PaperLib.Order.isDistributivePoset_iff_forall_isDistribTriple`,
  `PaperLib.Order.isModularPoset_iff_forall_isModularTriple`

## References

- G. Birkhoff, *Lattice Theory*, American Mathematical Society, 1940.
- H. H. Crapo, *The Möbius function of a lattice*, J. Combinatorial Theory 1 (1966), 126–131,
  DOI `10.1016/s0021-9800(66)80009-1`.
- I. Chajda, *Complemented ordered sets*, Arch. Math. (Brno) 28 (1992), 25–34.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  DOI `10.1007/978-3-0348-0018-1`.
- I. Chajda and H. Länger, *Conditions forcing the existence of relative complements in lattices
  and posets*, Math. Slovaca (2023), DOI `10.1515/ms-2023-0003`.
-/

public section

namespace PaperLib.Order

section ConeHelpers

private lemma upperBounds_eq_singleton_iff_isLUB {P : Type*} [PartialOrder P]
    (s : Set P) (b : P) :
    upperBounds s = upperBounds {b} ↔ IsLUB s b := by
  refine ⟨fun h ↦ ⟨?_, fun u hu ↦ ?_⟩, fun h ↦ ?_⟩
  · have hb : b ∈ upperBounds ({b} : Set P) := by simp
    rwa [← h] at hb
  · rw [h] at hu
    exact hu rfl
  · rw [h.upperBounds_eq, upperBounds_singleton]

private lemma lowerBounds_eq_singleton_iff_isGLB {P : Type*} [PartialOrder P]
    (s : Set P) (a : P) :
    lowerBounds s = lowerBounds {a} ↔ IsGLB s a := by
  refine ⟨fun h ↦ ⟨?_, fun l hl ↦ ?_⟩, fun h ↦ ?_⟩
  · have ha : a ∈ lowerBounds ({a} : Set P) := by simp
    rwa [← h] at ha
  · rw [h] at hl
    exact hl rfl
  · rw [h.lowerBounds_eq, lowerBounds_singleton]

private lemma ofDual_preimage_singleton {P : Type*} (a : P) :
    OrderDual.ofDual ⁻¹' ({a} : Set P) = {OrderDual.toDual a} := by
  ext x
  rcases x with y
  rfl

private lemma ofDual_preimage_pair {P : Type*} (a b : P) :
    OrderDual.ofDual ⁻¹' ({a, b} : Set P) = {OrderDual.toDual a, OrderDual.toDual b} := by
  ext x
  rcases x with y
  rfl

private lemma upperBounds_ofDual_preimage {P : Type*} [PartialOrder P] (s : Set P) :
    upperBounds (OrderDual.ofDual ⁻¹' s) = OrderDual.ofDual ⁻¹' lowerBounds s := by
  ext x
  rcases x with y
  rfl

private lemma lowerBounds_ofDual_preimage {P : Type*} [PartialOrder P] (s : Set P) :
    lowerBounds (OrderDual.ofDual ⁻¹' s) = OrderDual.ofDual ⁻¹' upperBounds s := by
  ext x
  rcases x with y
  rfl

private lemma preimage_ofDual_eq_iff {P : Type*} (s t : Set P) :
    OrderDual.ofDual ⁻¹' s = OrderDual.ofDual ⁻¹' t ↔ s = t :=
  ⟨fun h ↦ by ext x; exact Set.ext_iff.mp h (OrderDual.toDual x), congrArg _⟩

private lemma upperBounds_orderIso_pair {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a b : P) :
    upperBounds ({e a, e b} : Set Q) = e '' upperBounds {a, b} := by
  rw [← Set.image_pair, e.upperBounds_image]

private lemma lowerBounds_orderIso_pair {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a b : P) :
    lowerBounds ({e a, e b} : Set Q) = e '' lowerBounds {a, b} := by
  rw [← Set.image_pair, e.lowerBounds_image]

private lemma upperBounds_orderIso_singleton {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a : P) :
    upperBounds ({e a} : Set Q) = e '' upperBounds {a} := by
  rw [← Set.image_singleton, e.upperBounds_image]

private lemma lowerBounds_orderIso_singleton {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a : P) :
    lowerBounds ({e a} : Set Q) = e '' lowerBounds {a} := by
  rw [← Set.image_singleton, e.lowerBounds_image]

private lemma upperBounds_orderIso_image {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (s : Set P) :
    upperBounds (e '' s) = e '' upperBounds s :=
  e.upperBounds_image

private lemma lowerBounds_orderIso_image {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (s : Set P) :
    lowerBounds (e '' s) = e '' lowerBounds s :=
  e.lowerBounds_image

end ConeHelpers

/-! ### 1. Relative Complements in Posets and Lattices -/

section RelComplSet

/-- The set of relative complements of `x` in the interval `[a, b]` of a partial order `P`,
consisting of all `y : P` with `upperBounds {x, y} = upperBounds {b}` and
`lowerBounds {x, y} = lowerBounds {a}`. -/
@[expose] def relComplSet {P : Type*} [PartialOrder P] (a b x : P) : Set P :=
  {y : P | upperBounds {x, y} = upperBounds {b} ∧ lowerBounds {x, y} = lowerBounds {a}}

/-- Definitional expansion of `Order.relComplSet`. -/
theorem relComplSet_def {P : Type*} [PartialOrder P] (a b x : P) :
    relComplSet a b x =
      {y : P | upperBounds {x, y} = upperBounds {b} ∧ lowerBounds {x, y} = lowerBounds {a}} :=
  rfl

/-- Membership characterization for `Order.relComplSet`. -/
@[simp, grind =]
theorem mem_relComplSet_iff {P : Type*} [PartialOrder P] {a b x y : P} :
    y ∈ relComplSet a b x ↔
      upperBounds {x, y} = upperBounds {b} ∧ lowerBounds {x, y} = lowerBounds {a} :=
  Iff.rfl

/-- Characterization of `Order.relComplSet` in terms of least upper bounds and greatest lower
bounds: `y ∈ relComplSet a b x` iff `IsLUB {x, y} b` and `IsGLB {x, y} a`. -/
theorem mem_relComplSet_iff_isLUB_isGLB {P : Type*} [PartialOrder P] {a b x y : P} :
    y ∈ relComplSet a b x ↔ IsLUB {x, y} b ∧ IsGLB {x, y} a := by
  rw [mem_relComplSet_iff, upperBounds_eq_singleton_iff_isLUB,
    lowerBounds_eq_singleton_iff_isGLB]

/-- Symmetry of relative complement membership: `y ∈ relComplSet a b x ↔ x ∈ relComplSet a b y`. -/
theorem mem_relComplSet_comm {P : Type*} [PartialOrder P] {a b x y : P} :
    y ∈ relComplSet a b x ↔ x ∈ relComplSet a b y := by
  simp only [mem_relComplSet_iff, Set.pair_comm]

/-- Explicit-argument symmetry equivalence for `Order.relComplSet`. -/
theorem relComplSet_comm {P : Type*} [PartialOrder P] (a b x y : P) :
    y ∈ relComplSet a b x ↔ x ∈ relComplSet a b y :=
  mem_relComplSet_comm

/-- Every relative complement of `x` with respect to `(a, b)` lies in `Set.Icc a b`. -/
theorem mem_relComplSet_Icc {P : Type*} [PartialOrder P] {a b x y : P}
    (hy : y ∈ relComplSet a b x) : y ∈ Set.Icc a b := by
  rw [mem_relComplSet_iff_isLUB_isGLB] at hy
  exact ⟨hy.2.1 (Set.mem_insert_of_mem x rfl), hy.1.1 (Set.mem_insert_of_mem x rfl)⟩

/-- `Order.relComplSet a b x` is a subset of the closed interval `Set.Icc a b`. -/
theorem relComplSet_subset_Icc {P : Type*} [PartialOrder P] (a b x : P) :
    relComplSet a b x ⊆ Set.Icc a b :=
  fun _ hy ↦ mem_relComplSet_Icc hy

/-- In any partial order, `Order.relComplSet a b x` is order-connected (convex). -/
theorem ordConnected_relComplSet {P : Type*} [PartialOrder P] (a b x : P) :
    (relComplSet a b x).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro y₁ hy₁ y₂ hy₂ _
  change ∀ z ∈ Set.Icc y₁ y₂, z ∈ relComplSet a b x
  intro z hz
  rw [mem_relComplSet_iff_isLUB_isGLB] at hy₁ hy₂ ⊢
  refine ⟨⟨?_, fun u hu ↦ ?_⟩, ⟨?_, fun l hl ↦ ?_⟩⟩
  · rintro w (hw | hw) <;> rw [hw]
    · exact hy₁.1.1 (Or.inl rfl)
    · exact hz.2.trans (hy₂.1.1 (Or.inr rfl))
  · refine hy₁.1.2 ?_
    rintro w (hw | hw) <;> rw [hw]
    · exact hu (Or.inl rfl)
    · exact hz.1.trans (hu (Or.inr rfl))
  · rintro w (hw | hw) <;> rw [hw]
    · exact hy₁.2.1 (Or.inl rfl)
    · exact (hy₁.2.1 (Or.inr rfl)).trans hz.1
  · refine hy₂.2.2 ?_
    rintro w (hw | hw) <;> rw [hw]
    · exact hl (Or.inl rfl)
    · exact (hl (Or.inr rfl)).trans hz.2

/-- Membership in `Order.relComplSet` in the order dual `Pᵒᵈ`. -/
theorem mem_relComplSet_toDual_iff {P : Type*} [PartialOrder P] {a b x y : P} :
    OrderDual.toDual y ∈
        relComplSet (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual x) ↔
      y ∈ relComplSet a b x := by
  rw [mem_relComplSet_iff, mem_relComplSet_iff, ← ofDual_preimage_pair x y,
    ← ofDual_preimage_singleton b, ← ofDual_preimage_singleton a,
    upperBounds_ofDual_preimage, upperBounds_ofDual_preimage,
    lowerBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
    preimage_ofDual_eq_iff, preimage_ofDual_eq_iff, and_comm]

/-- Order-duality preimage identity for `Order.relComplSet`. -/
theorem relComplSet_toDual {P : Type*} [PartialOrder P] (a b x : P) :
    relComplSet (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual x) =
      OrderDual.ofDual ⁻¹' relComplSet a b x := by
  ext y
  exact mem_relComplSet_toDual_iff

/-- Order isomorphisms preserve and reflect membership in `PaperLib.Order.relComplSet`. -/
theorem OrderIso.mem_relComplSet_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b x y : P} :
    e y ∈ relComplSet (e a) (e b) (e x) ↔ y ∈ relComplSet a b x := by
  rw [PaperLib.Order.mem_relComplSet_iff, PaperLib.Order.mem_relComplSet_iff,
    upperBounds_orderIso_pair, upperBounds_orderIso_singleton,
    lowerBounds_orderIso_pair, lowerBounds_orderIso_singleton,
    Set.image_eq_image e.injective, Set.image_eq_image e.injective]

/-- Order isomorphisms transport `PaperLib.Order.relComplSet` via direct image. -/
theorem OrderIso.map_relComplSet {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a b x : P) :
    e '' relComplSet a b x = relComplSet (e a) (e b) (e x) := by
  ext q
  obtain ⟨y, rfl⟩ := e.surjective q
  rw [e.injective.mem_set_image, OrderIso.mem_relComplSet_iff e]

/-- When `a ≰ b`, `Order.relComplSet a b x` is empty. -/
theorem relComplSet_eq_empty_of_not_le {P : Type*} [PartialOrder P] {a b : P}
    (h : ¬ a ≤ b) (x : P) :
    relComplSet a b x = ∅ := by
  ext y
  simp only [mem_relComplSet_iff_isLUB_isGLB, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hlub, hglb⟩
  exact h ((hglb.1 (Set.mem_insert x {y})).trans (hlub.1 (Set.mem_insert x {y})))

section Lattice

variable {L : Type*} [Lattice L]

/-- In a lattice `L`, `y ∈ relComplSet a b x` iff `x ⊔ y = b` and `x ⊓ y = a`. -/
theorem mem_relComplSet_iff_sup_inf {a b x y : L} :
    y ∈ relComplSet a b x ↔ x ⊔ y = b ∧ x ⊓ y = a := by
  rw [mem_relComplSet_iff_isLUB_isGLB]
  refine ⟨fun ⟨hlub, hglb⟩ ↦ ⟨(hlub.unique isLUB_pair).symm, (hglb.unique isGLB_pair).symm⟩,
    fun ⟨hsup, hinf⟩ ↦ ⟨hsup ▸ isLUB_pair, hinf ▸ isGLB_pair⟩⟩

/-- In a lattice `L`, relative complements in `[a, b]` coincide with complements `IsCompl` in
the interval lattice `Set.Icc a b`. -/
theorem mem_relComplSet_Icc_iff_isCompl {a b : L} [Fact (a ≤ b)] (x y : Set.Icc a b) :
    (y : L) ∈ relComplSet a b (x : L) ↔ IsCompl x y := by
  rw [mem_relComplSet_iff_sup_inf, Set.Icc.isCompl_iff, and_comm]

/-- In a bounded lattice `L`, relative complements in `[⊥, ⊤]` coincide with global lattice
complements `IsCompl`. -/
theorem mem_relComplSet_bot_top_iff_isCompl [BoundedOrder L] {x y : L} :
    y ∈ relComplSet (⊥ : L) ⊤ x ↔ IsCompl x y := by
  rw [mem_relComplSet_iff_sup_inf, isCompl_iff, disjoint_iff, codisjoint_iff, and_comm]

/-- In a locally finite lattice `L`, membership in Crapo's `Finset.relComplFinset a b x`
coincides with membership in `Order.relComplSet a b x`. -/
theorem mem_relComplFinset_iff_mem_relComplSet [LocallyFiniteOrder L] [DecidableEq L]
    {a b x y : L} :
    y ∈ Finset.relComplFinset a b x ↔ y ∈ relComplSet a b x := by
  rw [Finset.mem_relComplFinset, Finset.mem_Icc, mem_relComplSet_iff_sup_inf,
    sup_comm x y, inf_comm x y]
  refine ⟨fun ⟨_, hinf, hsup⟩ ↦ ⟨hsup, hinf⟩, fun ⟨hsup, hinf⟩ ↦ ?_⟩
  exact ⟨⟨hinf ▸ inf_le_left, hsup ▸ le_sup_left⟩, hinf, hsup⟩

/-- In a locally finite lattice `L`, Crapo's `Finset.relComplFinset a b x` coerces as a `Set L`
to `Order.relComplSet a b x`. -/
theorem coe_relComplFinset_eq_relComplSet [LocallyFiniteOrder L] [DecidableEq L] (a b x : L) :
    (Finset.relComplFinset a b x : Set L) = relComplSet a b x :=
  Set.ext fun _ ↦ mem_relComplFinset_iff_mem_relComplSet

end Lattice

end RelComplSet

/-! ### 2. Relatively Complemented Posets and Lattices -/

section RelativelyComplemented

/-- A partially ordered set `P` is *relatively complemented* if every element `x` of any
nonempty closed interval `[a, b]` (`a ≤ b`) has at least one relative complement in
`Order.relComplSet a b x`. -/
class IsRelativelyComplemented (P : Type*) [PartialOrder P] : Prop where
  /-- Every `x ∈ [a, b]` (`a ≤ b`) admits a relative complement in `Order.relComplSet a b x`. -/
  exists_mem_relComplSet :
    ∀ ⦃a b : P⦄, a ≤ b → ∀ x ∈ Set.Icc a b, (relComplSet a b x).Nonempty

/-- Definitional unfolding of `Order.IsRelativelyComplemented`. -/
theorem isRelativelyComplemented_def (P : Type*) [PartialOrder P] :
    IsRelativelyComplemented P ↔
      ∀ ⦃a b : P⦄, a ≤ b → ∀ x ∈ Set.Icc a b, (relComplSet a b x).Nonempty :=
  ⟨fun h ↦ h.exists_mem_relComplSet, fun h ↦ ⟨h⟩⟩

section Poset

variable {P : Type*} [PartialOrder P]

/-- Explicit characterization of `PaperLib.Order.IsRelativelyComplemented`. -/
@[grind =]
theorem isRelativelyComplemented_iff :
    IsRelativelyComplemented P ↔
      ∀ a b : P, a ≤ b → ∀ x ∈ Set.Icc a b, ∃ y : P, y ∈ relComplSet a b x :=
  ⟨fun h _ _ hab x hx ↦ h.exists_mem_relComplSet hab x hx,
    fun h ↦ ⟨fun _ _ hab x hx ↦ h _ _ hab x hx⟩⟩

/-- The order dual `Pᵒᵈ` of a relatively complemented poset `P` is relatively complemented. -/
instance instIsRelativelyComplementedOrderDual [hP : IsRelativelyComplemented P] :
    IsRelativelyComplemented Pᵒᵈ where
  exists_mem_relComplSet {a b} hab x hx := by
    obtain ⟨y, hy⟩ := @IsRelativelyComplemented.exists_mem_relComplSet P _ hP
      (OrderDual.ofDual b) (OrderDual.ofDual a) hab (OrderDual.ofDual x) ⟨hx.2, hx.1⟩
    exact ⟨OrderDual.toDual y,
      (@mem_relComplSet_toDual_iff P _
        (OrderDual.ofDual b) (OrderDual.ofDual a) (OrderDual.ofDual x) y).mpr hy⟩

/-- Order-duality equivalence for `PaperLib.Order.IsRelativelyComplemented`. -/
theorem isRelativelyComplemented_orderDual_iff :
    IsRelativelyComplemented Pᵒᵈ ↔ IsRelativelyComplemented P :=
  ⟨fun h ↦ @instIsRelativelyComplementedOrderDual Pᵒᵈ _ h, fun _ ↦ inferInstance⟩

private lemma isRelativelyComplemented_of_orderIso {Q : Type*} [PartialOrder Q]
    (e : P ≃o Q) [IsRelativelyComplemented P] : IsRelativelyComplemented Q where
  exists_mem_relComplSet {a b} hab x hx := by
    have hab' : e.symm a ≤ e.symm b := e.symm.monotone hab
    have hx' : e.symm x ∈ Set.Icc (e.symm a) (e.symm b) :=
      ⟨e.symm.monotone hx.1, e.symm.monotone hx.2⟩
    obtain ⟨y, hy⟩ := IsRelativelyComplemented.exists_mem_relComplSet hab' _ hx'
    refine ⟨e y, ?_⟩
    have hy' := (OrderIso.mem_relComplSet_iff e).mpr hy
    simpa only [e.apply_symm_apply] using hy'

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsRelativelyComplemented`. -/
theorem OrderIso.isRelativelyComplemented_iff {Q : Type*} [PartialOrder Q]
    (e : P ≃o Q) :
    IsRelativelyComplemented P ↔ IsRelativelyComplemented Q :=
  ⟨fun _ ↦ isRelativelyComplemented_of_orderIso e,
    fun _ ↦ isRelativelyComplemented_of_orderIso e.symm⟩

end Poset

section Lattice

/-- Lattice characterization of `Order.IsRelativelyComplemented` via joins and meets. -/
theorem isRelativelyComplemented_iff_sup_inf {L : Type*} [Lattice L] :
    IsRelativelyComplemented L ↔
      ∀ a b : L, a ≤ b → ∀ x ∈ Set.Icc a b, ∃ y : L, x ⊔ y = b ∧ x ⊓ y = a := by
  simp only [isRelativelyComplemented_iff, mem_relComplSet_iff_sup_inf]

/-- A lattice `L` is relatively complemented iff every nonempty interval `Set.Icc a b` is a
complemented lattice. -/
theorem isRelativelyComplemented_iff_complementedLattice_Icc {L : Type*} [Lattice L] :
    IsRelativelyComplemented L ↔
      ∀ a b : L, ∀ _ : Fact (a ≤ b), ComplementedLattice (Set.Icc a b) := by
  refine ⟨fun h a b hab ↦ ⟨fun x ↦ ?_⟩,
    fun h ↦ isRelativelyComplemented_iff.mpr fun a b hab x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h.exists_mem_relComplSet hab.out (x : L) x.property
    refine ⟨⟨y, mem_relComplSet_Icc hy⟩, ?_⟩
    exact (mem_relComplSet_Icc_iff_isCompl x ⟨y, mem_relComplSet_Icc hy⟩).mp hy
  · let _ : Fact (a ≤ b) := ⟨hab⟩
    obtain ⟨y, hy⟩ :=
      @ComplementedLattice.exists_isCompl (Set.Icc a b) _ _ (h a b inferInstance) ⟨x, hx⟩
    exact ⟨(y : L), (mem_relComplSet_Icc_iff_isCompl ⟨x, hx⟩ y).mpr hy⟩

/-- Every bounded relatively complemented lattice is a complemented lattice. -/
theorem IsRelativelyComplemented.toComplementedLattice {L : Type*}
    [Lattice L] [BoundedOrder L] [IsRelativelyComplemented L] :
    ComplementedLattice L where
  exists_isCompl x := by
    obtain ⟨y, hy⟩ := IsRelativelyComplemented.exists_mem_relComplSet
      (bot_le : (⊥ : L) ≤ ⊤) x ⟨bot_le, le_top⟩
    exact ⟨y, mem_relComplSet_bot_top_iff_isCompl.mp hy⟩

/-- On any lattice `L`, `PaperLib.Order.IsRelativelyComplemented L` is equivalent to the
lattice-specific `_root_.IsRelativelyComplemented L` from
`PaperLib.Order.Lattice.PrimeCongruence`. -/
theorem isRelativelyComplemented_iff_primeCongruence {L : Type*} [Lattice L] :
    IsRelativelyComplemented L ↔ _root_.IsRelativelyComplemented L := by
  rw [isRelativelyComplemented_iff_sup_inf, _root_.isRelativelyComplemented_iff]
  refine ⟨fun h a b x hax hxb ↦ ?_, fun h a b _ x hx ↦ ?_⟩
  · obtain ⟨y, hsup, hinf⟩ := h a b (hax.trans hxb) x ⟨hax, hxb⟩
    exact ⟨y, hinf ▸ inf_le_right, hsup ▸ le_sup_right, hinf, hsup⟩
  · obtain ⟨y, _, _, hinf, hsup⟩ := h hx.1 hx.2
    exact ⟨y, hsup, hinf⟩

/-- Every Boolean algebra is relatively complemented (derived via
`_root_.BooleanAlgebra.isRelativelyComplemented`). -/
instance (priority := 100) BooleanAlgebra.instIsRelativelyComplemented
    {B : Type*} [BooleanAlgebra B] : IsRelativelyComplemented B :=
  isRelativelyComplemented_iff_primeCongruence.mpr
    (_root_.BooleanAlgebra.isRelativelyComplemented B)

/-- Every complemented modular lattice is relatively complemented (derived via
`_root_.ModularLattice.isRelativelyComplemented_of_complemented`). -/
theorem ModularLattice.isRelativelyComplemented_of_complemented {L : Type*}
    [Lattice L] [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L] :
    IsRelativelyComplemented L :=
  isRelativelyComplemented_iff_primeCongruence.mpr
    (_root_.ModularLattice.isRelativelyComplemented_of_complemented L)

end Lattice

end RelativelyComplemented

/-! ### 3. Unbounded Poset Complements -/

section PosetCompl

/-- Chajda's unbounded poset complement predicate: `a` and `b` are poset complements in `P` iff
`lowerBounds (upperBounds {a, b}) = Set.univ` and
`upperBounds (lowerBounds {a, b}) = Set.univ`. -/
@[expose] def IsPosetCompl {P : Type*} [PartialOrder P] (a b : P) : Prop :=
  lowerBounds (upperBounds {a, b}) = Set.univ ∧ upperBounds (lowerBounds {a, b}) = Set.univ

/-- Definitional equality for `Order.IsPosetCompl`. -/
theorem isPosetCompl_def {P : Type*} [PartialOrder P] (a b : P) :
    IsPosetCompl a b =
      (lowerBounds (upperBounds {a, b}) = Set.univ ∧
        upperBounds (lowerBounds {a, b}) = Set.univ) :=
  rfl

/-- Unfolding biconditional for `Order.IsPosetCompl`. -/
@[simp, grind =]
theorem isPosetCompl_iff {P : Type*} [PartialOrder P] {a b : P} :
    IsPosetCompl a b ↔
      lowerBounds (upperBounds {a, b}) = Set.univ ∧
        upperBounds (lowerBounds {a, b}) = Set.univ :=
  Iff.rfl

/-- Symmetry of `Order.IsPosetCompl`. -/
theorem IsPosetCompl.symm {P : Type*} [PartialOrder P] {a b : P}
    (h : IsPosetCompl a b) : IsPosetCompl b a := by
  rw [isPosetCompl_iff, Set.pair_comm]
  exact h

/-- Commutativity biconditional for `Order.IsPosetCompl`. -/
theorem isPosetCompl_comm {P : Type*} [PartialOrder P] {a b : P} :
    IsPosetCompl a b ↔ IsPosetCompl b a :=
  ⟨IsPosetCompl.symm, IsPosetCompl.symm⟩

/-- Order-duality equivalence for `Order.IsPosetCompl`. -/
theorem isPosetCompl_toDual_iff {P : Type*} [PartialOrder P] {a b : P} :
    IsPosetCompl (OrderDual.toDual a) (OrderDual.toDual b) ↔ IsPosetCompl a b := by
  rw [isPosetCompl_iff, isPosetCompl_iff, ← ofDual_preimage_pair,
    upperBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
    lowerBounds_ofDual_preimage, upperBounds_ofDual_preimage,
    ← Set.preimage_univ (f := OrderDual.ofDual),
    preimage_ofDual_eq_iff, preimage_ofDual_eq_iff, and_comm]

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsPosetCompl`. -/
theorem OrderIso.isPosetCompl_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b : P} :
    IsPosetCompl (e a) (e b) ↔ IsPosetCompl a b := by
  have huniv : (Set.univ : Set Q) = e '' Set.univ :=
    (Set.image_univ_of_surjective e.surjective).symm
  rw [PaperLib.Order.isPosetCompl_iff, PaperLib.Order.isPosetCompl_iff,
    upperBounds_orderIso_pair, lowerBounds_orderIso_pair,
    lowerBounds_orderIso_image, upperBounds_orderIso_image,
    huniv, Set.image_eq_image e.injective, Set.image_eq_image e.injective]

/-- In a bounded partial order `P`, `Order.IsPosetCompl a b` is equivalent to `IsCompl a b`. -/
theorem isPosetCompl_iff_isCompl {P : Type*} [PartialOrder P] [BoundedOrder P] {a b : P} :
    IsPosetCompl a b ↔ IsCompl a b := by
  have hdisj : Disjoint a b ↔ upperBounds (lowerBounds {a, b}) = Set.univ := by
    refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun y x hx ↦ ?_, fun h x hxa hxb ↦ ?_⟩
    · exact (h (hx (Set.mem_insert a {b})) (hx (Set.mem_insert_of_mem a rfl))).trans bot_le
    · have hbot : (⊥ : P) ∈ upperBounds (lowerBounds {a, b}) := h ▸ Set.mem_univ ⊥
      exact hbot (by rintro z (rfl | rfl) <;> assumption)
  have hcodisj : Codisjoint a b ↔ lowerBounds (upperBounds {a, b}) = Set.univ := by
    refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun y x hx ↦ ?_, fun h x hax hbx ↦ ?_⟩
    · exact le_top.trans (h (hx (Set.mem_insert a {b})) (hx (Set.mem_insert_of_mem a rfl)))
    · have htop : (⊤ : P) ∈ lowerBounds (upperBounds {a, b}) := h ▸ Set.mem_univ ⊤
      exact htop (by rintro z (rfl | rfl) <;> assumption)
  rw [isPosetCompl_iff, isCompl_iff, hdisj, hcodisj, and_comm]

end PosetCompl

/-! ### 4. Distributive and Modular Triples in Lattices and Posets -/

section Triples

/-- A triple `(a, b, c)` in a lattice `L` is *distributive* if `(a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c)`. -/
@[expose] def IsLatticeDistribTriple {L : Type*} [Lattice L] (a b c : L) : Prop :=
  (a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c)

/-- Definitional equality for `Order.IsLatticeDistribTriple`. -/
theorem isLatticeDistribTriple_def {L : Type*} [Lattice L] (a b c : L) :
    IsLatticeDistribTriple a b c = ((a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c)) :=
  rfl

/-- Unfolding biconditional for `Order.IsLatticeDistribTriple`. -/
@[simp, grind =]
theorem isLatticeDistribTriple_iff {L : Type*} [Lattice L] {a b c : L} :
    IsLatticeDistribTriple a b c ↔ (a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c) :=
  Iff.rfl

/-- Left-argument symmetry for `Order.IsLatticeDistribTriple`. -/
theorem isLatticeDistribTriple_comm_left {L : Type*} [Lattice L] {a b c : L} :
    IsLatticeDistribTriple a b c ↔ IsLatticeDistribTriple b a c := by
  simp only [isLatticeDistribTriple_iff, sup_comm a b, sup_comm (a ⊓ c) (b ⊓ c)]

/-- Dual-lattice characterization of `Order.IsLatticeDistribTriple` on `OrderDual.toDual`. -/
theorem isLatticeDistribTriple_toDual_iff {L : Type*} [Lattice L] {a b c : L} :
    IsLatticeDistribTriple (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual c) ↔
      (a ⊓ b) ⊔ c = (a ⊔ c) ⊓ (b ⊔ c) :=
  ⟨fun h ↦ congrArg OrderDual.ofDual h, fun h ↦ congrArg OrderDual.toDual h⟩

private lemma isLatticeDistribTriple_toDual_of_isModularLattice {L : Type*} [Lattice L]
    [IsModularLattice L] {x y z : L} (hxyz : IsLatticeDistribTriple x y z) :
    IsLatticeDistribTriple (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z) := by
  rw [isLatticeDistribTriple_toDual_iff]
  have h1 : (y ⊔ z) ⊓ (x ⊔ y) = y ⊔ (x ⊓ z) := by
    rw [sup_inf_assoc_of_le z (le_sup_right : y ≤ x ⊔ y), inf_comm z (x ⊔ y), hxyz,
      sup_comm (x ⊓ z) (y ⊓ z), ← sup_assoc, sup_inf_self]
  have h2 : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
    calc
      x ⊓ (y ⊔ z) = (x ⊓ (x ⊔ y)) ⊓ (y ⊔ z) := by rw [inf_sup_self]
      _ = x ⊓ ((y ⊔ z) ⊓ (x ⊔ y)) := by rw [inf_assoc, inf_comm (x ⊔ y) (y ⊔ z)]
      _ = x ⊓ ((x ⊓ z) ⊔ y) := by rw [h1, sup_comm]
      _ = ((x ⊓ z) ⊔ y) ⊓ x := inf_comm _ _
      _ = (x ⊓ z) ⊔ (y ⊓ x) := sup_inf_assoc_of_le y inf_le_left
      _ = (x ⊓ y) ⊔ (x ⊓ z) := by rw [inf_comm y x, sup_comm]
  calc
    (x ⊓ y) ⊔ z = z ⊔ (x ⊓ y) := sup_comm _ _
    _ = (z ⊔ (z ⊓ x)) ⊔ (x ⊓ y) := by rw [sup_inf_self]
    _ = z ⊔ ((x ⊓ y) ⊔ (x ⊓ z)) := by rw [inf_comm z x, sup_assoc, sup_comm (x ⊓ z) (x ⊓ y)]
    _ = z ⊔ (x ⊓ (y ⊔ z)) := by rw [h2]
    _ = (z ⊔ x) ⊓ (y ⊔ z) := (sup_inf_assoc_of_le x (le_sup_right : z ≤ y ⊔ z)).symm
    _ = (x ⊔ z) ⊓ (y ⊔ z) := by rw [sup_comm z x]

/-- In a modular lattice, `Order.IsLatticeDistribTriple` is invariant under `OrderDual.toDual`. -/
theorem isLatticeDistribTriple_toDual_iff_of_isModularLattice {L : Type*} [Lattice L]
    [IsModularLattice L] {a b c : L} :
    IsLatticeDistribTriple (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual c) ↔
      IsLatticeDistribTriple a b c :=
  ⟨fun hdual ↦ congrArg OrderDual.ofDual
      (isLatticeDistribTriple_toDual_iff.mp
        (isLatticeDistribTriple_toDual_of_isModularLattice hdual)),
    isLatticeDistribTriple_toDual_of_isModularLattice⟩

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsLatticeDistribTriple`. -/
theorem OrderIso.isLatticeDistribTriple_iff {L M : Type*} [Lattice L] [Lattice M]
    (e : L ≃o M) {a b c : L} :
    IsLatticeDistribTriple (e a) (e b) (e c) ↔ IsLatticeDistribTriple a b c := by
  simp only [PaperLib.Order.isLatticeDistribTriple_iff, ← map_sup, ← map_inf,
    EmbeddingLike.apply_eq_iff_eq]

/-- In any lattice `L`, `PaperLib.Order.IsLatticeDistribTriple a b c` coincides with
`PaperLib.Order.IsJoinDistribTriple`. -/
theorem isLatticeDistribTriple_iff_isJoinDistribTriple {L : Type*} [Lattice L] {a b c : L} :
    IsLatticeDistribTriple a b c ↔ PaperLib.Order.IsJoinDistribTriple a b c :=
  Iff.rfl

/-- A triple `(a, b, c)` in a lattice `L` is *modular* if `a ≤ c` and
`(a ⊔ b) ⊓ c = a ⊔ (b ⊓ c)`. -/
@[expose] def IsLatticeModularTriple {L : Type*} [Lattice L] (a b c : L) : Prop :=
  a ≤ c ∧ (a ⊔ b) ⊓ c = a ⊔ (b ⊓ c)

/-- Definitional equality for `PaperLib.Order.IsLatticeModularTriple`. -/
theorem isLatticeModularTriple_def {L : Type*} [Lattice L] (a b c : L) :
    IsLatticeModularTriple a b c = (a ≤ c ∧ (a ⊔ b) ⊓ c = a ⊔ (b ⊓ c)) :=
  rfl

/-- Unfolding biconditional for `PaperLib.Order.IsLatticeModularTriple`. -/
@[simp, grind =]
theorem isLatticeModularTriple_iff {L : Type*} [Lattice L] {a b c : L} :
    IsLatticeModularTriple a b c ↔ a ≤ c ∧ (a ⊔ b) ⊓ c = a ⊔ (b ⊓ c) :=
  Iff.rfl

/-- Every modular triple in a lattice is a distributive triple. -/
theorem IsLatticeModularTriple.isLatticeDistribTriple {L : Type*} [Lattice L] {a b c : L}
    (h : IsLatticeModularTriple a b c) : IsLatticeDistribTriple a b c := by
  rw [isLatticeDistribTriple_iff, h.2, inf_eq_left.mpr h.1]

/-- Order-duality equivalence for `PaperLib.Order.IsLatticeModularTriple`
(reversing `(a, b, c)`). -/
theorem isLatticeModularTriple_toDual_iff {L : Type*} [Lattice L] {a b c : L} :
    IsLatticeModularTriple (OrderDual.toDual c) (OrderDual.toDual b) (OrderDual.toDual a) ↔
      IsLatticeModularTriple a b c := by
  rw [isLatticeModularTriple_iff, isLatticeModularTriple_iff, OrderDual.toDual_le_toDual]
  refine and_congr_right fun _ ↦ ?_
  rw [← toDual_inf, ← toDual_sup, ← toDual_sup, ← toDual_inf,
    sup_comm b a, inf_comm c (a ⊔ b), sup_comm (c ⊓ b) a, inf_comm c b]
  exact ⟨fun h ↦ (congrArg OrderDual.ofDual h).symm, fun h ↦ (congrArg OrderDual.toDual h).symm⟩

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsLatticeModularTriple`. -/
theorem OrderIso.isLatticeModularTriple_iff {L M : Type*} [Lattice L] [Lattice M]
    (e : L ≃o M) {a b c : L} :
    IsLatticeModularTriple (e a) (e b) (e c) ↔ IsLatticeModularTriple a b c := by
  simp only [PaperLib.Order.isLatticeModularTriple_iff, e.le_iff_le, ← map_sup, ← map_inf,
    EmbeddingLike.apply_eq_iff_eq]

/-- A triple `(a, b, c)` in a partial order `P` is *distributive* if
`lowerBounds (upperBounds {a, b} ∪ {c}) = lowerBounds (upperBounds (lowerBounds {a, c} ∪
lowerBounds {b, c}))`. -/
@[expose] def IsDistribTriple {P : Type*} [PartialOrder P] (a b c : P) : Prop :=
  lowerBounds (upperBounds {a, b} ∪ {c}) =
    lowerBounds (upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c}))

/-- Definitional equality for `Order.IsDistribTriple`. -/
theorem isDistribTriple_def {P : Type*} [PartialOrder P] (a b c : P) :
    IsDistribTriple a b c =
      (lowerBounds (upperBounds {a, b} ∪ {c}) =
        lowerBounds (upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c}))) :=
  rfl

/-- Unfolding biconditional for `Order.IsDistribTriple`. -/
@[simp, grind =]
theorem isDistribTriple_iff {P : Type*} [PartialOrder P] {a b c : P} :
    IsDistribTriple a b c ↔
      lowerBounds (upperBounds {a, b} ∪ {c}) =
        lowerBounds (upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c})) :=
  Iff.rfl

/-- Left-argument symmetry for `Order.IsDistribTriple`. -/
theorem isDistribTriple_comm_left {P : Type*} [PartialOrder P] {a b c : P} :
    IsDistribTriple a b c ↔ IsDistribTriple b a c := by
  simp only [isDistribTriple_iff, Set.pair_comm a b,
    Set.union_comm (lowerBounds {a, c}) (lowerBounds {b, c})]

/-- Dual upper-cone identity implied by `Order.IsDistribTriple`. -/
theorem IsDistribTriple.upperBounds_eq {P : Type*} [PartialOrder P] {a b c : P}
    (h : IsDistribTriple a b c) :
    upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c}) =
      upperBounds (lowerBounds (upperBounds {a, b} ∪ {c})) := by
  have hlow := congrArg upperBounds h
  rwa [upperBounds_lowerBounds_upperBounds, eq_comm] at hlow

/-- Dual-poset characterization of `Order.IsDistribTriple` on `OrderDual.toDual`. -/
theorem isDistribTriple_toDual_iff {P : Type*} [PartialOrder P] {a b c : P} :
    IsDistribTriple (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual c) ↔
      upperBounds (lowerBounds {a, b} ∪ {c}) =
        upperBounds (lowerBounds (upperBounds {a, c} ∪ upperBounds {b, c})) := by
  rw [isDistribTriple_iff, ← ofDual_preimage_pair a b, ← ofDual_preimage_pair a c,
    ← ofDual_preimage_pair b c, ← ofDual_preimage_singleton c,
    upperBounds_ofDual_preimage, lowerBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
    ← Set.preimage_union, ← Set.preimage_union,
    lowerBounds_ofDual_preimage, upperBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
    preimage_ofDual_eq_iff]

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsDistribTriple`. -/
theorem OrderIso.isDistribTriple_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b c : P} :
    IsDistribTriple (e a) (e b) (e c) ↔ IsDistribTriple a b c := by
  rw [PaperLib.Order.isDistribTriple_iff, PaperLib.Order.isDistribTriple_iff,
    upperBounds_orderIso_pair, lowerBounds_orderIso_pair, lowerBounds_orderIso_pair,
    ← Set.image_singleton, ← Set.image_union, ← Set.image_union,
    lowerBounds_orderIso_image, upperBounds_orderIso_image, lowerBounds_orderIso_image,
    Set.image_eq_image e.injective]

/-- A triple `(a, b, c)` in a partial order `P` is *modular* if `a ≤ c` and
`lowerBounds (upperBounds {a, b} ∪ {c}) = lowerBounds (upperBounds ({a} ∪ lowerBounds {b, c}))`. -/
@[expose] def IsModularTriple {P : Type*} [PartialOrder P] (a b c : P) : Prop :=
  a ≤ c ∧
    lowerBounds (upperBounds {a, b} ∪ {c}) =
      lowerBounds (upperBounds ({a} ∪ lowerBounds {b, c}))

/-- Definitional equality for `PaperLib.Order.IsModularTriple`. -/
theorem isModularTriple_def {P : Type*} [PartialOrder P] (a b c : P) :
    IsModularTriple a b c =
      (a ≤ c ∧
        lowerBounds (upperBounds {a, b} ∪ {c}) =
          lowerBounds (upperBounds ({a} ∪ lowerBounds {b, c}))) :=
  rfl

/-- Unfolding biconditional for `PaperLib.Order.IsModularTriple`. -/
@[simp, grind =]
theorem isModularTriple_iff {P : Type*} [PartialOrder P] {a b c : P} :
    IsModularTriple a b c ↔
      a ≤ c ∧
        lowerBounds (upperBounds {a, b} ∪ {c}) =
          lowerBounds (upperBounds ({a} ∪ lowerBounds {b, c})) :=
  Iff.rfl

/-- Dual upper-cone identity implied by `PaperLib.Order.IsModularTriple`. -/
theorem IsModularTriple.upperBounds_eq {P : Type*} [PartialOrder P] {a b c : P}
    (h : IsModularTriple a b c) :
    upperBounds ({a} ∪ lowerBounds {b, c}) =
      upperBounds (lowerBounds (upperBounds {a, b} ∪ {c})) := by
  have hlow := congrArg upperBounds h.2
  rwa [upperBounds_lowerBounds_upperBounds, eq_comm] at hlow

/-- Characterization of `PaperLib.Order.IsModularTriple` via the dual upper-cone identity. -/
theorem isModularTriple_iff_upperBounds {P : Type*} [PartialOrder P] {a b c : P} :
    IsModularTriple a b c ↔
      a ≤ c ∧
        upperBounds ({a} ∪ lowerBounds {b, c}) =
          upperBounds (lowerBounds (upperBounds {a, b} ∪ {c})) := by
  refine ⟨fun h ↦ ⟨h.1, h.upperBounds_eq⟩, fun ⟨hac, hup⟩ ↦ ⟨hac, ?_⟩⟩
  have hlow := congrArg lowerBounds hup
  rwa [lowerBounds_upperBounds_lowerBounds, eq_comm] at hlow

/-- Every modular triple in a partial order is a distributive triple. -/
theorem IsModularTriple.isDistribTriple {P : Type*} [PartialOrder P] {a b c : P}
    (h : IsModularTriple a b c) : IsDistribTriple a b c := by
  have hlow : lowerBounds {a, c} = lowerBounds {a} := by
    ext x
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨hxa, _⟩ ↦ hxa, fun hxa ↦ ⟨hxa, hxa.trans h.1⟩⟩
  have hup : upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c}) =
      upperBounds ({a} ∪ lowerBounds {b, c}) := by
    rw [upperBounds_union, hlow, lowerBounds_singleton, upperBounds_Iic,
      ← upperBounds_singleton, ← upperBounds_union]
  rw [isDistribTriple_iff, hup]
  exact h.2

/-- Order-duality equivalence for `PaperLib.Order.IsModularTriple` (reversing `(a, b, c)`). -/
theorem isModularTriple_toDual_iff {P : Type*} [PartialOrder P] {a b c : P} :
    IsModularTriple (OrderDual.toDual c) (OrderDual.toDual b) (OrderDual.toDual a) ↔
      IsModularTriple a b c := by
  rw [isModularTriple_iff, OrderDual.toDual_le_toDual, ← ofDual_preimage_pair c b,
    ← ofDual_preimage_pair b a, ← ofDual_preimage_singleton a, ← ofDual_preimage_singleton c,
    upperBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
    ← Set.preimage_union, ← Set.preimage_union,
    upperBounds_ofDual_preimage, lowerBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
    preimage_ofDual_eq_iff, Set.pair_comm c b, Set.pair_comm b a,
    Set.union_comm (lowerBounds {b, c}) {a}, Set.union_comm {c} (upperBounds {a, b}),
    ← isModularTriple_iff_upperBounds]

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsModularTriple`. -/
theorem OrderIso.isModularTriple_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b c : P} :
    IsModularTriple (e a) (e b) (e c) ↔ IsModularTriple a b c := by
  rw [PaperLib.Order.isModularTriple_iff, PaperLib.Order.isModularTriple_iff, e.le_iff_le,
    upperBounds_orderIso_pair, lowerBounds_orderIso_pair,
    ← Set.image_singleton, ← Set.image_singleton, ← Set.image_union, ← Set.image_union,
    lowerBounds_orderIso_image, upperBounds_orderIso_image, lowerBounds_orderIso_image,
    Set.image_eq_image e.injective]

end Triples

/-! ### 5. Global Lattice and Poset Characterizations -/

section GlobalCharacterizations

private lemma lattice_lowerBounds_upperBounds_union_singleton {L : Type*} [Lattice L]
    (x y z : L) :
    lowerBounds (upperBounds {x, y} ∪ {z}) = Set.Iic ((x ⊔ y) ⊓ z) := by
  rw [lowerBounds_union, isLUB_pair.upperBounds_eq, isLeast_Ici.lowerBounds_eq,
    lowerBounds_singleton]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_Iic, le_inf_iff]

private lemma lattice_lowerBounds_upperBounds_lowerBounds_union {L : Type*} [Lattice L]
    (x y z : L) :
    lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) =
      Set.Iic ((x ⊓ z) ⊔ (y ⊓ z)) := by
  have hup : upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) =
      Set.Ici ((x ⊓ z) ⊔ (y ⊓ z)) := by
    rw [upperBounds_union, isGLB_pair.lowerBounds_eq, isGLB_pair.lowerBounds_eq,
      upperBounds_Iic, upperBounds_Iic]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Ici, sup_le_iff]
  rw [hup, isLeast_Ici.lowerBounds_eq]

private lemma lattice_lowerBounds_upperBounds_singleton_union_lowerBounds {L : Type*} [Lattice L]
    (x y z : L) :
    lowerBounds (upperBounds ({x} ∪ lowerBounds {y, z})) = Set.Iic (x ⊔ (y ⊓ z)) := by
  have hup : upperBounds ({x} ∪ lowerBounds {y, z}) = Set.Ici (x ⊔ (y ⊓ z)) := by
    rw [upperBounds_union, upperBounds_singleton, isGLB_pair.lowerBounds_eq, upperBounds_Iic]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Ici, sup_le_iff]
  rw [hup, isLeast_Ici.lowerBounds_eq]

/-- A lattice `L` is distributive iff every triple `(a, b, c)` is a lattice distributive triple. -/
theorem isDistribLattice_iff_forall_isLatticeDistribTriple {L : Type*} [Lattice L] :
    IsDistribLattice L ↔ ∀ a b c : L, IsLatticeDistribTriple a b c := by
  refine ⟨fun h a b c ↦ @IsDistribLattice.inf_sup_right L _ h a b c, fun h ↦ ?_⟩
  refine IsDistribLattice.of_inf_sup_le fun x y z ↦ ?_
  rw [inf_comm x (y ⊔ z), (isLatticeDistribTriple_iff.mp (h y z x)), inf_comm y x, inf_comm z x]

/-- A lattice `L` is modular iff every triple `(a, b, c)` with `a ≤ c` is a lattice modular
triple. -/
theorem isModularLattice_iff_forall_isLatticeModularTriple {L : Type*} [Lattice L] :
    IsModularLattice L ↔ ∀ a b c : L, a ≤ c → IsLatticeModularTriple a b c := by
  refine ⟨fun h a b c hac ↦ ⟨hac, @sup_inf_assoc_of_le L _ h a b c hac⟩,
    fun h ↦ ⟨fun {x} y {z} hxz ↦ ?_⟩⟩
  exact (h x y z hxz).2.le

/-- In any lattice `L`, `Order.IsDistribTriple a b c` is equivalent to
`Order.IsLatticeDistribTriple a b c`. -/
theorem isDistribTriple_iff_isLatticeDistribTriple {L : Type*} [Lattice L] {a b c : L} :
    IsDistribTriple a b c ↔ IsLatticeDistribTriple a b c := by
  rw [isDistribTriple_iff, isLatticeDistribTriple_iff,
    lattice_lowerBounds_upperBounds_union_singleton,
    lattice_lowerBounds_upperBounds_lowerBounds_union, Set.Iic_inj]

/-- In any lattice `L`, `Order.IsModularTriple a b c` is equivalent to
`Order.IsLatticeModularTriple a b c`. -/
theorem isModularTriple_iff_isLatticeModularTriple {L : Type*} [Lattice L] {a b c : L} :
    IsModularTriple a b c ↔ IsLatticeModularTriple a b c := by
  rw [isModularTriple_iff, isLatticeModularTriple_iff,
    lattice_lowerBounds_upperBounds_union_singleton,
    lattice_lowerBounds_upperBounds_singleton_union_lowerBounds, Set.Iic_inj]

/-- A partial order `P` is a distributive poset iff every triple `(a, b, c)` is a distributive
triple. -/
theorem isDistributivePoset_iff_forall_isDistribTriple {P : Type*} [PartialOrder P] :
    IsDistributivePoset P ↔ ∀ a b c : P, IsDistribTriple a b c := by
  rw [isDistributivePoset_def]
  exact ⟨fun h a b c ↦ h a b c, fun h a b c ↦ h a b c⟩

/-- A partial order `P` is a modular poset iff every triple `(a, b, c)` with `a ≤ c` is a
modular triple. -/
theorem isModularPoset_iff_forall_isModularTriple {P : Type*} [PartialOrder P] :
    IsModularPoset P ↔ ∀ a b c : P, a ≤ c → IsModularTriple a b c := by
  rw [isModularPoset_def]
  exact ⟨fun h a b c hac ↦ ⟨hac, h hac⟩, fun h a b c hac ↦ (h a b c hac).2⟩

end GlobalCharacterizations

/-! ### 6. Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness: `Bool` is a nontrivial relatively complemented lattice (derived via
`_root_.BooleanAlgebra.isRelativelyComplemented`). -/
theorem bool_isRelativelyComplemented : IsRelativelyComplemented Bool :=
  isRelativelyComplemented_iff_primeCongruence.mpr
    (_root_.BooleanAlgebra.isRelativelyComplemented Bool)

/-- Existence of a nontrivial bounded relatively complemented lattice (`Bool`). -/
theorem exists_nontrivial_isRelativelyComplemented :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L),
      Nontrivial L ∧ IsRelativelyComplemented L :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, bool_isRelativelyComplemented⟩

/-- In `Fin 3`, the middle element `1` has no relative complement in `[0, 2]`. -/
theorem fin_three_relComplSet_zero_two_one : relComplSet (0 : Fin 3) 2 1 = ∅ := by
  ext y
  rw [mem_relComplSet_iff_sup_inf, Set.mem_empty_iff_false, iff_false]
  fin_cases y <;> decide

/-- Negative witness: `Fin 3` is a nontrivial distributive (hence modular) lattice that is not
relatively complemented. -/
theorem not_isRelativelyComplemented_fin_three : ¬ IsRelativelyComplemented (Fin 3) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_mem_relComplSet (by decide : (0 : Fin 3) ≤ 2) 1 (by decide)
  rw [fin_three_relComplSet_zero_two_one] at hy
  exact hy

/-- Transport of `_root_.exists_not_isRelativelyComplemented` from
`PaperLib.Order.Lattice.PrimeCongruence` to `Order.IsRelativelyComplemented`. -/
theorem exists_nontrivial_lattice_not_isRelativelyComplemented :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L), ¬ IsRelativelyComplemented L := by
  obtain ⟨L, hN, hL, hnot⟩ := _root_.exists_not_isRelativelyComplemented
  exact ⟨L, hN, hL, fun h ↦ hnot (isRelativelyComplemented_iff_primeCongruence.mp h)⟩

/-- Existence of a nontrivial bounded distributive lattice (`Fin 3`) that is not relatively
complemented. -/
theorem exists_nontrivial_distribLattice_not_isRelativelyComplemented :
    ∃ (L : Type) (_ : DistribLattice L) (_ : BoundedOrder L),
      Nontrivial L ∧ ¬ IsRelativelyComplemented L :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, not_isRelativelyComplemented_fin_three⟩

/-- In the pentagon lattice `PentagonN5`, `(⊥, .a, ⊤)` is both distributive and modular. -/
theorem pentagonN5_isLatticeDistribTriple_bot_a_top :
    IsLatticeDistribTriple (⊥ : PentagonN5) .a ⊤ := by
  rw [isLatticeDistribTriple_iff]
  decide

/-- In `PentagonN5`, `(⊥, .a, ⊤)` is a lattice modular triple. -/
theorem pentagonN5_isLatticeModularTriple_bot_a_top :
    IsLatticeModularTriple (⊥ : PentagonN5) .a ⊤ := by
  rw [isLatticeModularTriple_iff]
  decide

/-- In `PentagonN5`, `(.a, .c, .b)` fails `Order.IsLatticeModularTriple`. -/
theorem pentagonN5_not_isLatticeModularTriple_a_c_b :
    ¬ IsLatticeModularTriple PentagonN5.a .c .b := by
  rw [isLatticeModularTriple_iff]
  decide

/-- In `PentagonN5`, `(.a, .c, .b)` fails `Order.IsLatticeDistribTriple`. -/
theorem pentagonN5_not_isLatticeDistribTriple_a_c_b :
    ¬ IsLatticeDistribTriple PentagonN5.a .c .b := by
  rw [isLatticeDistribTriple_iff]
  decide

/-- Sharpness witness on `PentagonN5`: a nontrivial non-modular lattice admitting both a
distributive/modular triple `(⊥, .a, ⊤)` and a non-modular/non-distributive triple
`(.a, .c, .b)`. -/
theorem pentagonN5_triple_sharpness :
    Nontrivial PentagonN5 ∧ ¬ IsModularLattice PentagonN5 ∧
      (∃ x y z : PentagonN5, IsLatticeDistribTriple x y z ∧ IsLatticeModularTriple x y z) ∧
      (∃ x y z : PentagonN5, ¬ IsLatticeModularTriple x y z ∧ ¬ IsLatticeDistribTriple x y z) :=
  ⟨inferInstance, PentagonN5.not_isModularLattice,
    ⟨⊥, .a, ⊤, pentagonN5_isLatticeDistribTriple_bot_a_top,
      pentagonN5_isLatticeModularTriple_bot_a_top⟩,
    ⟨.a, .c, .b, pentagonN5_not_isLatticeModularTriple_a_c_b,
      pentagonN5_not_isLatticeDistribTriple_a_c_b⟩⟩

/-- In `ModularM (Fin 3)`, `(.atom 0, .atom 1, ⊤)` is a modular triple. -/
theorem modularM_fin_three_isLatticeModularTriple :
    IsLatticeModularTriple (ModularM.atom (0 : Fin 3)) (.atom 1) ⊤ :=
  ⟨le_top, by rw [inf_top_eq, inf_top_eq]⟩

/-- In `ModularM (Fin 3)`, `(.atom 0, .atom 1, .atom 2)` is not a distributive triple. -/
theorem modularM_fin_three_not_isLatticeDistribTriple :
    ¬ IsLatticeDistribTriple (ModularM.atom (0 : Fin 3)) (.atom 1) (.atom 2) := by
  rw [isLatticeDistribTriple_iff]
  have h01 : ModularM.atom (0 : Fin 3) ⊔ .atom 1 = ⊤ :=
    ModularM.atom_sup_atom_of_ne (by decide)
  have h02 : ModularM.atom (0 : Fin 3) ⊓ .atom 2 = ⊥ :=
    ModularM.atom_inf_atom_of_ne (by decide)
  have h12 : ModularM.atom (1 : Fin 3) ⊓ .atom 2 = ⊥ :=
    ModularM.atom_inf_atom_of_ne (by decide)
  rw [h01, top_inf_eq, h02, h12, sup_bot_eq]
  decide

/-- Sharpness witness on `ModularM (Fin 3)`: a nontrivial modular non-distributive lattice
admitting a modular triple and a non-distributive triple. -/
private theorem modularM_fin_three_triple_witness :
    Nontrivial (ModularM (Fin 3)) ∧ IsModularLattice (ModularM (Fin 3)) ∧
      ¬ IsDistribLattice (ModularM (Fin 3)) ∧
      (∃ a b c : ModularM (Fin 3), IsLatticeModularTriple a b c) ∧
      (∃ a b c : ModularM (Fin 3), ¬ IsLatticeDistribTriple a b c) :=
  ⟨inferInstance, inferInstance, ModularM.not_isDistribLattice_fin_three,
    ⟨.atom 0, .atom 1, ⊤, modularM_fin_three_isLatticeModularTriple⟩,
    ⟨.atom 0, .atom 1, .atom 2, modularM_fin_three_not_isLatticeDistribTriple⟩⟩

/-- In `DiamondM3`, `(.a, .b, ⊤)` is modular while `(.a, .b, .c)` is not distributive. -/
private theorem diamondM3_triple_witness :
    Nontrivial DiamondM3 ∧ IsModularLattice DiamondM3 ∧ ¬ IsDistribLattice DiamondM3 ∧
      IsLatticeModularTriple DiamondM3.a .b ⊤ ∧ ¬ IsLatticeDistribTriple DiamondM3.a .b .c :=
  ⟨inferInstance, inferInstance, DiamondM3.not_isDistribLattice,
    by rw [isLatticeModularTriple_iff]; decide,
    by rw [isLatticeDistribTriple_iff]; decide⟩

/-- In Greechie's non-lattice orthomodular poset `Greechie3x3`, `atom r c` and `coatom r c` are
poset complements (`Order.IsPosetCompl`). -/
theorem greechie3x3_isPosetCompl_atom_coatom (r c : Fin 3) :
    IsPosetCompl (Greechie3x3.atom r c) (Greechie3x3.coatom r c) := by
  rw [← Greechie3x3.compl_atom, isPosetCompl_iff_isCompl, isCompl_iff]
  refine ⟨fun z hzx hzxc ↦ (Orthoposet.isGLB_compl (Greechie3x3.atom r c)).2 ?_,
    fun z hxz hxcz ↦ (Orthoposet.isLUB_compl (Greechie3x3.atom r c)).2 ?_⟩
  · rintro w (rfl | rfl) <;> assumption
  · rintro w (rfl | rfl) <;> assumption

/-- In `Greechie3x3`, `coatom 2 1` is a relative complement of `coatom 1 2` in `[atom 0 0, ⊤]`,
even though `coatom 1 2` and `coatom 2 1` admit no infimum in `Greechie3x3`. -/
theorem greechie3x3_coatom_mem_relComplSet :
    Greechie3x3.coatom 2 1 ∈
      relComplSet (Greechie3x3.atom 0 0) ⊤ (Greechie3x3.coatom 1 2) := by
  rw [mem_relComplSet_iff_isLUB_isGLB]
  refine ⟨⟨?_, fun u hu ↦ ?_⟩, ⟨?_, fun l hl ↦ ?_⟩⟩
  · rintro w (rfl | rfl) <;> exact le_top
  · have h1 : Greechie3x3.coatom 1 2 ≤ u := hu (Set.mem_insert _ _)
    have h2 : Greechie3x3.coatom 2 1 ≤ u := hu (Set.mem_insert_of_mem _ rfl)
    rcases (Greechie3x3.coatom_le_iff).mp h1 with rfl | rfl
    · exact absurd h2 (by decide)
    · exact le_rfl
  · rintro w (rfl | rfl) <;> decide
  · have h1 : l ≤ Greechie3x3.coatom 1 2 := hl (Set.mem_insert _ _)
    have h2 : l ≤ Greechie3x3.coatom 2 1 := hl (Set.mem_insert_of_mem _ rfl)
    revert h1 h2
    cases l with
    | bot => decide
    | top => decide
    | atom r c => fin_cases r <;> fin_cases c <;> decide
    | coatom r c => fin_cases r <;> fin_cases c <;> decide

/-- The canonical $6$-element crown poset `CrownPoset 3` is nontrivial (`Sum.inl 0 ≠ Sum.inr 2`). -/
theorem crownPoset_three_nontrivial : Nontrivial (CrownPoset 3) :=
  ⟨⟨Sum.inl 0, Sum.inr 2, Sum.inl_ne_inr⟩⟩

/-- `CrownPoset 3` has no least element. -/
theorem crownPoset_three_not_exists_bot : ¬ ∃ b : CrownPoset 3, ∀ x : CrownPoset 3, b ≤ x := by
  rintro ⟨b, hb⟩
  have h0 := hb (Sum.inl 0)
  have h1 := hb (Sum.inl 1)
  change crownPosetLE b (Sum.inl 0) at h0
  change crownPosetLE b (Sum.inl 1) at h1
  cases b with
  | inl i =>
    have h0' : i = 0 := h0
    have h1' : i = 1 := h1
    exact absurd (h0'.symm.trans h1') (by decide)
  | inr i =>
    exact False.elim h0

/-- `CrownPoset 3` has no greatest element. -/
theorem crownPoset_three_not_exists_top : ¬ ∃ t : CrownPoset 3, ∀ x : CrownPoset 3, x ≤ t := by
  rintro ⟨t, ht⟩
  have h0 := ht (Sum.inr 0)
  have h1 := ht (Sum.inr 1)
  change crownPosetLE (Sum.inr 0) t at h0
  change crownPosetLE (Sum.inr 1) t at h1
  cases t with
  | inl i =>
    exact False.elim h0
  | inr i =>
    have h0' : (0 : Fin 3) = i := h0
    have h1' : (1 : Fin 3) = i := h1
    exact absurd (h0'.trans h1'.symm) (by decide)

/-- `CrownPoset 3` admits no compatible `Lattice` structure because `Sum.inl 0` and `Sum.inr 2`
have no common upper bound. -/
theorem crownPoset_three_not_exists_lattice :
    ¬ ∃ inst : Lattice (CrownPoset 3), inst.toPartialOrder = instPartialOrderCrownPoset 3 := by
  rintro ⟨inst, hinst⟩
  let u : CrownPoset 3 := @Max.max (CrownPoset 3) inst.toMax (Sum.inl 0) (Sum.inr 2)
  have h1 := @le_sup_left (CrownPoset 3) inst.toSemilatticeSup (Sum.inl 0) (Sum.inr 2)
  have h2 := @le_sup_right (CrownPoset 3) inst.toSemilatticeSup (Sum.inl 0) (Sum.inr 2)
  change @LE.le (CrownPoset 3) inst.toPartialOrder.toLE (Sum.inl 0) u at h1
  change @LE.le (CrownPoset 3) inst.toPartialOrder.toLE (Sum.inr 2) u at h2
  rw [hinst] at h1 h2
  change crownPosetLE (Sum.inl 0) u at h1
  change crownPosetLE (Sum.inr 2) u at h2
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i, u = Sum.inl i) ∨ (∃ i, u = Sum.inr i) := by
    cases u with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr i => exact Or.inr ⟨i, rfl⟩
  · rw [hi] at h2
    exact False.elim h2
  · rw [hi] at h1 h2
    have h2' : (2 : Fin 3) = i := h2
    subst h2'
    rcases h1 with h | h <;> exact absurd h (by decide)

/-- In the unbounded non-lattice poset `CrownPoset 3`, `Sum.inl 0` and `Sum.inr 2` are poset
complements (`Order.IsPosetCompl`). -/
theorem crownPoset_three_isPosetCompl :
    IsPosetCompl (P := CrownPoset 3) (Sum.inl 0) (Sum.inr 2) := by
  refine (isPosetCompl_iff (P := CrownPoset 3)).mpr ⟨?_, ?_⟩
  · rw [Set.eq_univ_iff_forall]
    intro y x hx
    have hx1 := hx (Set.mem_insert _ _)
    have hx2 := hx (Set.mem_insert_of_mem _ rfl)
    change crownPosetLE (Sum.inl 0) x at hx1
    change crownPosetLE (Sum.inr 2) x at hx2
    exfalso
    cases x with
    | inl i => exact False.elim hx2
    | inr i =>
      have hx2' : (2 : Fin 3) = i := hx2
      subst hx2'
      rcases hx1 with h | h <;> exact absurd h (by decide)
  · rw [Set.eq_univ_iff_forall]
    intro y x hx
    have hx1 := hx (Set.mem_insert _ _)
    have hx2 := hx (Set.mem_insert_of_mem _ rfl)
    change crownPosetLE x (Sum.inl 0) at hx1
    change crownPosetLE x (Sum.inr 2) at hx2
    exfalso
    cases x with
    | inl i =>
      have hx1' : i = 0 := hx1
      subst hx1'
      rcases hx2 with h | h <;> exact absurd h (by decide)
    | inr i => exact False.elim hx1

end Witnesses

end PaperLib.Order
