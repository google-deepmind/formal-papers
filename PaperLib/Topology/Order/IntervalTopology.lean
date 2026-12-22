module

public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.Topology.Order.LawsonTopology

/-!
# Frink's Interval Topology and the Frink–Birkhoff Lattice Compactness Theorem

This module introduces Frink's interval topology (`Topology.interval`) on preorders, develops its
subbasis, topological basis, closed-ray, continuity, self-duality, separation, and order/Lawson
comparison properties, proves the Frink–Birkhoff lattice compactness theorem characterizing
completeness of lattices by compactness of their interval topology, and constructs sharp
`[Nontrivial]` counterexamples showing both that the lattice hypothesis cannot be weakened to a
partial order (`Order.CrownFour`) and that the interval topology on an infinite-width complete
modular lattice (`ModularM`) fails Hausdorff separation and order-closedness.

## Main declarations

- `Topology.interval`, `Topology.interval_def`, `Topology.IsInterval`, `Topology.isInterval_iff`,
  `Topology.IsInterval.topology_eq`, `Topology.WithInterval`, `Topology.WithInterval.homeomorph`,
  `Topology.WithInterval.toDualHomeomorph`, `Topology.IsInterval.intervalBasis`:
  Frink's interval topology `Topology.lower α ⊓ Topology.upper α`, mixin predicate, type synonym,
  dual homeomorphism, and finite-ray complement basis.
- `Topology.interval_eq_generateFrom`, `Topology.IsInterval.isTopologicalBasis`,
  `Topology.IsInterval.instClosedIciTopology`, `Topology.IsInterval.instClosedIicTopology`,
  `Topology.IsInterval.isClosed_Icc`, `Topology.IsInterval.isClosed_upperClosure_of_finite`,
  `Topology.IsInterval.isClosed_lowerClosure_of_finite`, `Topology.IsInterval.continuous_iff`,
  `OrderIso.toHomeomorphOfIsInterval`, `Topology.interval_orderDual`, `OrderDual.instIsInterval`,
  `Topology.isInterval_orderDual_iff`, `Topology.IsInterval.toT1Space`,
  `Topology.interval_le_lower`, `Topology.interval_le_upper`, `Topology.lawson_le_interval`,
  `Topology.interval_eq_preorderTopology`, `Topology.isInterval_iff_orderTopology`,
  `Topology.IsInterval.toOrderTopology`, `Topology.lawson_eq_interval_of_completeLinearOrder`:
  subbasis, basis, closed rays, continuity, self-duality, $T_1$ separation, and comparisons.
- `Topology.IsInterval.compactSpace`, `Topology.WithInterval.instCompactSpace`,
  `Topology.IsInterval.exists_isLUB_of_compactSpace`,
  `Topology.IsInterval.exists_isGLB_of_compactSpace`, `Topology.IsInterval.compactSpace_tfae`,
  `Topology.IsInterval.compactSpace_iff_forall_exists_isLUB`,
  `Topology.IsInterval.exists_completeLattice_of_compactSpace`:
  Frink's compactness theorem (1942) and the Birkhoff–Frink lattice completeness characterization.
- `Order.CrownFour`, `Order.instDecidableEqCrownFour`, `Order.CrownFour.not_exists_isLUB_pair`,
  `Order.CrownFour.not_exists_isGLB_pair`,
  `Topology.exists_compact_isInterval_partialOrder_not_forall_exists_isLUB`, `ModularM.sSupSet`,
  `ModularM.instCompleteLattice`, `ModularM.finite_compl_of_isOpen_withInterval`,
  `ModularM.isOpen_withInterval_iff`, `ModularM.interval_eq_cofinite`,
  `ModularM.instIrreducibleSpaceWithInterval`, `ModularM.not_t2Space_withInterval`,
  `ModularM.not_orderClosedTopology_withInterval`, `ModularM.not_t2Space_withInterval_nat`,
  `ModularM.not_orderClosedTopology_withInterval_nat`,
  `Topology.exists_completeLattice_compact_isInterval_not_t2Space_not_orderClosedTopology`:
  sharp `[Nontrivial]` counterexamples on the 4-crown poset and infinite-width `ModularM`.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace Topology

/-! ### Definition of the interval topology -/

/-- Frink's interval topology on a preorder `α`, defined as `Topology.lower α ⊓ Topology.upper α`
in `TopologicalSpace α` (the coarsest topology in which all closed rays `Ici a` and `Iic a` are
closed). -/
@[instance_reducible]
def interval (α : Type*) [Preorder α] : TopologicalSpace α :=
  Topology.lower α ⊓ Topology.upper α

/-- Definitional equation for `Topology.interval`. -/
lemma interval_def (α : Type*) [Preorder α] : interval α = lower α ⊓ upper α := rfl

/-- Mixin predicate asserting that the ambient topology on a preordered space `α` coincides with
Frink's interval topology `Topology.interval α`. -/
class IsInterval (α : Type*) [TopologicalSpace α] [Preorder α] : Prop where
  /-- The ambient topology on `α` equals `Topology.interval α`. -/
  topology_eq_interval : ‹TopologicalSpace α› = interval α

/-- Characterization of `Topology.IsInterval` as equality of the ambient topology with
`Topology.interval α`. -/
@[grind =]
lemma isInterval_iff (α : Type*) [TopologicalSpace α] [Preorder α] :
    IsInterval α ↔ ‹TopologicalSpace α› = interval α :=
  ⟨fun h ↦ h.topology_eq_interval, fun h ↦ ⟨h⟩⟩

/-- In a space satisfying `Topology.IsInterval`, the ambient topology equals `interval α`. -/
lemma IsInterval.topology_eq (α : Type*) [TopologicalSpace α] [Preorder α] [IsInterval α] :
    ‹TopologicalSpace α› = interval α :=
  IsInterval.topology_eq_interval

/-- Type synonym equipping a preorder `α` with Frink's interval topology `Topology.interval α`. -/
def WithInterval (α : Type*) := α

namespace WithInterval

section Carrier

variable {α : Type*}

/-- Canonical identity equivalence from `α` to `Topology.WithInterval α`. -/
@[match_pattern] def toInterval : α ≃ WithInterval α := Equiv.refl _

/-- Canonical identity equivalence from `Topology.WithInterval α` to `α`. -/
@[match_pattern] def ofInterval : WithInterval α ≃ α := Equiv.refl _

/-- The inverse of `toInterval` is `ofInterval`. -/
@[simp] lemma toInterval_symm : (@toInterval α).symm = ofInterval := rfl

/-- The inverse of `ofInterval` is `toInterval`. -/
@[simp] lemma ofInterval_symm : (@ofInterval α).symm = toInterval := rfl

/-- Applying `toInterval` after `ofInterval` is the identity on `WithInterval α`. -/
@[simp] lemma toInterval_ofInterval (a : WithInterval α) : toInterval (ofInterval a) = a := rfl

/-- Applying `ofInterval` after `toInterval` is the identity on `α`. -/
@[simp] lemma ofInterval_toInterval (a : α) : ofInterval (toInterval a) = a := rfl

/-- `toInterval` is injective. -/
lemma toInterval_inj {a b : α} : toInterval a = toInterval b ↔ a = b := Iff.rfl

/-- `ofInterval` is injective. -/
lemma ofInterval_inj {a b : WithInterval α} : ofInterval a = ofInterval b ↔ a = b := Iff.rfl

/-- Recursor for `Topology.WithInterval`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {motive : WithInterval α → Sort*} (h : ∀ a, motive (toInterval a)) :
    ∀ a, motive a := fun a ↦ h (ofInterval a)

/-- `WithInterval α` inherits `Nonempty` from `α`. -/
instance instNonempty [Nonempty α] : Nonempty (WithInterval α) := ‹Nonempty α›

/-- `WithInterval α` inherits `Inhabited` from `α`. -/
instance instInhabited [Inhabited α] : Inhabited (WithInterval α) := ‹Inhabited α›

/-- `WithInterval α` inherits `Nontrivial` from `α`. -/
instance instNontrivial [Nontrivial α] : Nontrivial (WithInterval α) := ‹Nontrivial α›

/-- `WithInterval α` inherits `Subsingleton` from `α`. -/
instance instSubsingleton [Subsingleton α] : Subsingleton (WithInterval α) := ‹Subsingleton α›

/-- `WithInterval α` inherits `Finite` from `α`. -/
instance instFinite [Finite α] : Finite (WithInterval α) := ‹Finite α›

/-- `WithInterval α` inherits `Preorder` from `α`. -/
instance instPreorder [Preorder α] : Preorder (WithInterval α) := ‹Preorder α›

/-- `WithInterval α` inherits `PartialOrder` from `α`. -/
instance instPartialOrder [PartialOrder α] : PartialOrder (WithInterval α) := ‹PartialOrder α›

/-- `WithInterval α` inherits `LinearOrder` from `α`. -/
instance instLinearOrder [LinearOrder α] : LinearOrder (WithInterval α) := ‹LinearOrder α›

/-- `WithInterval α` inherits `SemilatticeSup` from `α`. -/
instance instSemilatticeSup [SemilatticeSup α] : SemilatticeSup (WithInterval α) := ‹_›

/-- `WithInterval α` inherits `SemilatticeInf` from `α`. -/
instance instSemilatticeInf [SemilatticeInf α] : SemilatticeInf (WithInterval α) := ‹_›

/-- `WithInterval α` inherits `Lattice` from `α`. -/
instance instLattice [Lattice α] : Lattice (WithInterval α) := ‹_›

/-- `WithInterval α` inherits `BoundedOrder` from `α`. -/
instance instBoundedOrder [Preorder α] [BoundedOrder α] : BoundedOrder (WithInterval α) := ‹_›

/-- `WithInterval α` inherits `CompleteLattice` from `α`. -/
instance instCompleteLattice [CompleteLattice α] : CompleteLattice (WithInterval α) := ‹_›

end Carrier

section Preorder

variable {α : Type*} [Preorder α]

/-- Canonical interval topology on `WithInterval α`. -/
instance instTopologicalSpace : TopologicalSpace (WithInterval α) := interval (WithInterval α)

/-- `WithInterval α` satisfies `Topology.IsInterval`. -/
instance instIsInterval : IsInterval (WithInterval α) := ⟨rfl⟩

/-- `toInterval` preserves and reflects the preorder `≤`. -/
@[simp] lemma toInterval_le_toInterval {x y : α} : toInterval x ≤ toInterval y ↔ x ≤ y := Iff.rfl

/-- `toInterval` preserves and reflects the strict order `<`. -/
@[simp] lemma toInterval_lt_toInterval {x y : α} : toInterval x < toInterval y ↔ x < y := Iff.rfl

/-- `ofInterval` preserves and reflects the preorder `≤`. -/
@[simp] lemma ofInterval_le_ofInterval {x y : WithInterval α} :
    ofInterval x ≤ ofInterval y ↔ x ≤ y := Iff.rfl

/-- `ofInterval` preserves and reflects the strict order `<`. -/
@[simp] lemma ofInterval_lt_ofInterval {x y : WithInterval α} :
    ofInterval x < ofInterval y ↔ x < y := Iff.rfl

/-- A preimage under `ofInterval` is open in `WithInterval α` iff the set is open in
`Topology.interval α`. -/
lemma isOpen_preimage_ofInterval {s : Set α} :
    IsOpen (ofInterval ⁻¹' s) ↔ IsOpen[interval α] s := Iff.rfl

/-- A preimage under `ofInterval` is closed in `WithInterval α` iff the set is closed in
`Topology.interval α`. -/
lemma isClosed_preimage_ofInterval {s : Set α} :
    IsClosed (ofInterval ⁻¹' s) ↔ IsClosed[interval α] s := Iff.rfl

/-- A subset of `WithInterval α` is open iff its preimage under `toInterval` is open in
`Topology.interval α`. -/
lemma isOpen_def {T : Set (WithInterval α)} :
    IsOpen T ↔ IsOpen[interval α] (toInterval ⁻¹' T) := Iff.rfl

/-- Canonical homeomorphism `WithInterval α ≃ₜ α` when `α` carries its interval topology. -/
def homeomorph [TopologicalSpace α] [IsInterval α] : WithInterval α ≃ₜ α :=
  ofInterval.toHomeomorphOfIsInducing ⟨IsInterval.topology_eq α ▸ induced_id.symm⟩

/-- Forward evaluation of `WithInterval.homeomorph`. -/
@[simp] lemma homeomorph_apply [TopologicalSpace α] [IsInterval α] (x : WithInterval α) :
    homeomorph x = ofInterval x := rfl

/-- Inverse evaluation of `WithInterval.homeomorph`. -/
@[simp] lemma homeomorph_symm_apply [TopologicalSpace α] [IsInterval α] (x : α) :
    homeomorph.symm x = toInterval x := rfl

end Preorder

end WithInterval

/-- Self-duality of Frink's interval topology: reversing the preorder swaps the lower and upper
topologies and preserves their meet `Topology.interval`. -/
theorem interval_orderDual (α : Type*) [Preorder α] :
    Topology.interval αᵒᵈ = Topology.interval α :=
  inf_comm (Topology.upper α) (Topology.lower α)

/-- Canonical homeomorphism `WithInterval α ≃ₜ WithInterval αᵒᵈ` witnessing self-duality of the
interval topology. -/
def WithInterval.toDualHomeomorph {α : Type*} [Preorder α] :
    WithInterval α ≃ₜ WithInterval αᵒᵈ where
  toFun x := WithInterval.toInterval (OrderDual.toDual (WithInterval.ofInterval x))
  invFun x := WithInterval.toInterval (OrderDual.ofDual (WithInterval.ofInterval x))
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := continuous_def.mpr fun s hs ↦ by
    rw [WithInterval.isOpen_def] at hs ⊢
    change IsOpen[interval αᵒᵈ] (WithInterval.toInterval ⁻¹' s) at hs
    rwa [interval_orderDual] at hs
  continuous_invFun := continuous_def.mpr fun s hs ↦ by
    rw [WithInterval.isOpen_def] at hs ⊢
    have hs' : IsOpen[interval αᵒᵈ] (WithInterval.toInterval ⁻¹' s) := by rwa [interval_orderDual]
    exact hs'

/-- Forward evaluation of `WithInterval.toDualHomeomorph`. -/
@[simp]
lemma WithInterval.toDualHomeomorph_apply {α : Type*} [Preorder α] (x : WithInterval α) :
    WithInterval.toDualHomeomorph x =
      WithInterval.toInterval (OrderDual.toDual (WithInterval.ofInterval x)) := rfl

/-- Inverse evaluation of `WithInterval.toDualHomeomorph`. -/
@[simp]
lemma WithInterval.toDualHomeomorph_symm_apply {α : Type*} [Preorder α] (x : WithInterval αᵒᵈ) :
    WithInterval.toDualHomeomorph.symm x =
      WithInterval.toInterval (OrderDual.ofDual (WithInterval.ofInterval x)) := rfl

/-- Canonical open basis for Frink's interval topology on a preorder `α`, consisting of
intersections `(upperClosure F)ᶜ ∩ (lowerClosure G)ᶜ` for finite subsets `F, G ⊆ α`. -/
def IsInterval.intervalBasis (α : Type*) [Preorder α] : Set (Set α) :=
  {s | ∃ F G : Set α, F.Finite ∧ G.Finite ∧
    (upperClosure F : Set α)ᶜ ∩ (lowerClosure G : Set α)ᶜ = s}

/-- Definitional equation for `Topology.IsInterval.intervalBasis`. -/
lemma IsInterval.intervalBasis_def (α : Type*) [Preorder α] :
    IsInterval.intervalBasis α =
      {s | ∃ F G : Set α, F.Finite ∧ G.Finite ∧
        (upperClosure F : Set α)ᶜ ∩ (lowerClosure G : Set α)ᶜ = s} := rfl

/-- Membership characterization for `Topology.IsInterval.intervalBasis`. -/
@[simp, grind =]
lemma IsInterval.mem_intervalBasis_iff {α : Type*} [Preorder α] {s : Set α} :
    s ∈ IsInterval.intervalBasis α ↔
      ∃ F G : Set α, F.Finite ∧ G.Finite ∧
        (upperClosure F : Set α)ᶜ ∩ (lowerClosure G : Set α)ᶜ = s := Iff.rfl

/-! ### Subbasis, basis, duality, and comparisons -/

/-- Subbasis presentation of `Topology.interval α` as the topology generated by complements of
principal closed rays `(Ici a)ᶜ` and `(Iic a)ᶜ`. -/
theorem interval_eq_generateFrom (α : Type*) [Preorder α] :
    Topology.interval α =
      TopologicalSpace.generateFrom ({s | ∃ a : α, (Ici a)ᶜ = s} ∪ {s | ∃ a : α, (Iic a)ᶜ = s}) :=
  (generateFrom_union _ _).symm

namespace IsInterval

section Preorder

variable {α β : Type*} [Preorder α] [TopologicalSpace α] [IsInterval α]

/-- Every closed upper ray `Ici a` is closed in the interval topology. -/
instance instClosedIciTopology : ClosedIciTopology α where
  isClosed_Ici a := by
    rw [← isOpen_compl_iff, IsInterval.topology_eq α, interval_eq_generateFrom]
    exact isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)

/-- Every closed lower ray `Iic a` is closed in the interval topology. -/
instance instClosedIicTopology : ClosedIicTopology α where
  isClosed_Iic a := by
    rw [← isOpen_compl_iff, IsInterval.topology_eq α, interval_eq_generateFrom]
    exact isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)

/-- Every closed order interval `Icc a b` is closed in the interval topology. -/
theorem isClosed_Icc (a b : α) : IsClosed (Icc a b) := by
  rw [← Ici_inter_Iic]
  exact isClosed_Ici.inter isClosed_Iic

/-- The upper closure of any finite subset is closed in the interval topology. -/
theorem isClosed_upperClosure_of_finite {s : Set α} (hs : s.Finite) :
    IsClosed (upperClosure s : Set α) := by
  rw [coe_upperClosure]
  exact hs.isClosed_biUnion fun a _ ↦ isClosed_Ici

/-- The lower closure of any finite subset is closed in the interval topology. -/
theorem isClosed_lowerClosure_of_finite {s : Set α} (hs : s.Finite) :
    IsClosed (lowerClosure s : Set α) := by
  rw [coe_lowerClosure]
  exact hs.isClosed_biUnion fun a _ ↦ isClosed_Iic

/-- Complements of finite unions of principal upper and lower rays (`intervalBasis α`) form a
topological basis for the interval topology. -/
theorem isTopologicalBasis : IsTopologicalBasis (intervalBasis α) := by
  refine IsTopologicalBasis.of_isOpen_of_subset ?_
    (isTopologicalBasis_of_subbasis
      ((IsInterval.topology_eq α).trans (interval_eq_generateFrom α))) ?_
  · rintro s ⟨F, G, hF, hG, rfl⟩
    exact (isClosed_upperClosure_of_finite hF).isOpen_compl.inter
      (isClosed_lowerClosure_of_finite hG).isOpen_compl
  · rintro s ⟨k, ⟨hk_fin, hk_sub⟩, rfl⟩
    let kL : Set (Set α) := {u ∈ k | ∃ a : α, (Ici a)ᶜ = u}
    let kR : Set (Set α) := {u ∈ k | ∃ b : α, (Iic b)ᶜ = u}
    have hk_eq : k = kL ∪ kR := by
      ext u
      refine ⟨fun hu ↦ ?_, fun hu ↦ hu.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
      rcases hk_sub hu with hL | hR
      · exact Or.inl ⟨hu, hL⟩
      · exact Or.inr ⟨hu, hR⟩
    have hkL_fin : Finite kL := (hk_fin.subset fun u (h : u ∈ kL) ↦ h.1).to_subtype
    have hkR_fin : Finite kR := (hk_fin.subset fun u (h : u ∈ kR) ↦ h.1).to_subtype
    choose fL hfL using fun u : kL ↦ u.property.2
    choose fR hfR using fun u : kR ↦ u.property.2
    refine ⟨range fL, range fR, finite_range fL, finite_range fR, ?_⟩
    change (upperClosure (range fL) : Set α)ᶜ ∩ (lowerClosure (range fR) : Set α)ᶜ = ⋂₀ k
    rw [hk_eq, sInter_union, coe_upperClosure, coe_lowerClosure, compl_iUnion₂, compl_iUnion₂,
      biInter_range, biInter_range]
    congr 1
    · rw [sInter_eq_iInter]
      exact iInter_congr hfL
    · rw [sInter_eq_iInter]
      exact iInter_congr hfR

/-- A map into a space with the interval topology is continuous if and only if the preimages of all
principal closed rays `Ici a` and `Iic a` are closed. -/
theorem continuous_iff [TopologicalSpace β] {f : β → α} :
    Continuous f ↔ ∀ a : α, IsClosed (f ⁻¹' Ici a) ∧ IsClosed (f ⁻¹' Iic a) := by
  rw [IsInterval.topology_eq α, interval_eq_generateFrom, continuous_generateFrom_iff]
  constructor
  · intro h a
    exact ⟨isOpen_compl_iff.mp (h _ (Or.inl ⟨a, rfl⟩)),
      isOpen_compl_iff.mp (h _ (Or.inr ⟨a, rfl⟩))⟩
  · rintro h u (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (h a).1.isOpen_compl
    · exact (h a).2.isOpen_compl

end Preorder

end IsInterval

/-- Any order isomorphism `e : α ≃o β` between preorders equipped with their interval topologies
induces a homeomorphism `α ≃ₜ β`. -/
def _root_.OrderIso.toHomeomorphOfIsInterval {α β : Type*} [Preorder α] [Preorder β]
    [TopologicalSpace α] [TopologicalSpace β] [IsInterval α] [IsInterval β]
    (e : α ≃o β) : α ≃ₜ β where
  toEquiv := e.toEquiv
  continuous_toFun := IsInterval.continuous_iff.mpr fun b ↦
    ⟨e.preimage_Ici b ▸ isClosed_Ici, e.preimage_Iic b ▸ isClosed_Iic⟩
  continuous_invFun := IsInterval.continuous_iff.mpr fun a ↦
    ⟨e.symm.preimage_Ici a ▸ isClosed_Ici, e.symm.preimage_Iic a ▸ isClosed_Iic⟩

/-- Forward evaluation of `OrderIso.toHomeomorphOfIsInterval`. -/
@[simp]
lemma _root_.OrderIso.toHomeomorphOfIsInterval_apply {α β : Type*} [Preorder α] [Preorder β]
    [TopologicalSpace α] [TopologicalSpace β] [IsInterval α] [IsInterval β]
    (e : α ≃o β) (x : α) : e.toHomeomorphOfIsInterval x = e x := rfl

/-- Inverse evaluation of `OrderIso.toHomeomorphOfIsInterval`. -/
@[simp]
lemma _root_.OrderIso.toHomeomorphOfIsInterval_symm_apply {α β : Type*} [Preorder α] [Preorder β]
    [TopologicalSpace α] [TopologicalSpace β] [IsInterval α] [IsInterval β]
    (e : α ≃o β) (y : β) : e.toHomeomorphOfIsInterval.symm y = e.symm y := rfl

end Topology

namespace OrderDual

/-- If `α` carries its interval topology, then so does its order dual `αᵒᵈ`. -/
instance instIsInterval {α : Type*} [Preorder α] [TopologicalSpace α]
    [IsInterval α] : IsInterval αᵒᵈ where
  topology_eq_interval := (IsInterval.topology_eq α).trans (interval_orderDual α).symm

end OrderDual

namespace Topology

/-- A preordered topological space carries its interval topology if and only if its order dual
does. -/
@[simp]
lemma isInterval_orderDual_iff {α : Type*} [Preorder α] [TopologicalSpace α] :
    IsInterval αᵒᵈ ↔ IsInterval α :=
  ⟨fun h ↦ ⟨h.topology_eq_interval.trans (interval_orderDual α)⟩,
    fun h ↦ @OrderDual.instIsInterval α _ _ h⟩

namespace IsInterval

/-- On any partial order, Frink's interval topology is $T_1$ because `{a} = Ici a ∩ Iic a`. -/
instance (priority := 90) toT1Space {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [IsInterval α] : T1Space α where
  t1 a := Icc_self a ▸ IsInterval.isClosed_Icc a a

end IsInterval

/-- The interval topology is finer than the lower topology (`interval α ≤ lower α`). -/
theorem interval_le_lower (α : Type*) [Preorder α] : Topology.interval α ≤ Topology.lower α :=
  inf_le_left

/-- The interval topology is finer than the upper topology (`interval α ≤ upper α`). -/
theorem interval_le_upper (α : Type*) [Preorder α] : Topology.interval α ≤ Topology.upper α :=
  inf_le_right

/-- On any preorder, the Lawson topology is finer than Frink's interval topology
(`lawson α ≤ interval α`), since every principal lower ray `Iic a` is Scott-closed. -/
theorem lawson_le_interval (α : Type*) [Preorder α] :
    Topology.lawson α ≤ Topology.interval α := by
  refine inf_le_inf_left _ ?_
  rw [upper]
  refine le_generateFrom fun s hs ↦ ?_
  rcases hs with ⟨a, rfl⟩
  let _ : TopologicalSpace α := scott α univ
  have : IsScott α univ := ⟨rfl⟩
  exact isClosed_Iic.isOpen_compl

/-- On a linear order, Frink's interval topology agrees with `Preorder.topology α`. -/
theorem interval_eq_preorderTopology (α : Type*) [LinearOrder α] :
    Topology.interval α = Preorder.topology α :=
  lower_inf_upper_eq_preorderTopology α

/-- On a linear order, `Topology.IsInterval` is equivalent to `OrderTopology`. -/
theorem isInterval_iff_orderTopology (α : Type*) [LinearOrder α] [TopologicalSpace α] :
    IsInterval α ↔ OrderTopology α := by
  rw [isInterval_iff, interval_eq_preorderTopology]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.topology_eq_generate_intervals⟩

namespace IsInterval

/-- Every linear order equipped with its interval topology is an `OrderTopology`. -/
instance (priority := 90) toOrderTopology {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [IsInterval α] : OrderTopology α :=
  (isInterval_iff_orderTopology α).mp ‹_›

end IsInterval

/-- On a complete linear order, the Lawson topology coincides with Frink's interval topology. -/
theorem lawson_eq_interval_of_completeLinearOrder (α : Type*) [CompleteLinearOrder α] :
    Topology.lawson α = Topology.interval α := by
  rw [lawson, interval_def, IsScott.scott_eq_upper_of_completeLinearOrder]

/-- Non-vacuity witness: `WithInterval Bool` is a nontrivial linear order satisfying
`Topology.IsInterval`. -/
theorem exists_nontrivial_isInterval :
    ∃ (α : Type) (instLO : LinearOrder α) (instTS : TopologicalSpace α),
      Nontrivial α ∧ @IsInterval α instTS instLO.toPartialOrder.toPreorder :=
  ⟨WithInterval Bool, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness: `Bool` equipped with the indiscrete topology `⊤` is a nontrivial linear
order not satisfying `Topology.IsInterval` (since `{true}` is not closed in `⊤`). -/
theorem exists_nontrivial_not_isInterval :
    ∃ (α : Type) (instLO : LinearOrder α) (instTS : TopologicalSpace α),
      Nontrivial α ∧ ¬ @IsInterval α instTS instLO.toPartialOrder.toPreorder := by
  refine ⟨Bool, inferInstance, ⊤, inferInstance, ?_⟩
  intro hI
  have hT1 : @T1Space Bool ⊤ := @IsInterval.toT1Space Bool _ ⊤ hI
  have hop : IsOpen[⊤] ({true}ᶜ : Set Bool) := (@isClosed_singleton Bool ⊤ hT1 true).isOpen_compl
  rcases (TopologicalSpace.isOpen_top_iff _).mp hop with hempty | huniv
  · have hf : false ∈ ({true}ᶜ : Set Bool) := Bool.false_ne_true
    exact notMem_empty false (hempty ▸ hf)
  · have ht : true ∈ ({true}ᶜ : Set Bool) := huniv ▸ mem_univ true
    exact ht rfl

/-! ### Frink–Birkhoff compactness -/

namespace IsInterval

/-- **Frink's Theorem (1942)**: Every complete lattice equipped with its interval topology is
compact. -/
theorem compactSpace {L : Type*} [CompleteLattice L] [TopologicalSpace L] [IsInterval L] :
    CompactSpace L := by
  constructor
  refine isCompact_generateFrom
    ((IsInterval.topology_eq L).trans (interval_eq_generateFrom L)) fun P hP hcov ↦ ?_
  by_contra! hno
  let A : Set L := {a | (Ici a)ᶜ ∈ P}
  let B : Set L := {b | (Iic b)ᶜ ∈ P}
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    intro a ha b hb
    by_contra hle
    have hcov_ab : (univ : Set L) ⊆ ⋃₀ {(Ici a)ᶜ, (Iic b)ᶜ} := by
      intro x _
      rw [sUnion_pair, mem_union, mem_compl_iff, mem_Ici, mem_compl_iff, mem_Iic]
      by_contra! hx
      exact hle (hx.1.trans hx.2)
    have hsub : ({(Ici a)ᶜ, (Iic b)ᶜ} : Set (Set L)) ⊆ P := by
      rintro s (rfl | rfl)
      · exact ha
      · exact hb
    exact hno {(Ici a)ᶜ, (Iic b)ᶜ} hsub ((finite_singleton _).insert _) hcov_ab
  have hsup_le : ∀ b ∈ B, sSup A ≤ b := fun b hb ↦ sSup_le fun a ha ↦ hab a ha b hb
  obtain ⟨u, huP, hxu⟩ := mem_sUnion.mp (hcov (mem_univ (sSup A)))
  rcases hP huP with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact hxu (le_sSup huP)
  · exact hxu (hsup_le b huP)

end IsInterval

namespace WithInterval

/-- `WithInterval L` is compact for every complete lattice `L`. -/
instance instCompactSpace {L : Type*} [CompleteLattice L] :
    CompactSpace (WithInterval L) :=
  IsInterval.compactSpace

end WithInterval

namespace IsInterval

/-- **Birkhoff–Frink Completeness Theorem (suprema)**: In a nonempty lattice `L` whose interval
topology is compact, every subset `S : Set L` admits a least upper bound. -/
theorem exists_isLUB_of_compactSpace {L : Type*} [Lattice L] [Nonempty L]
    [TopologicalSpace L] [IsInterval L] [CompactSpace L] (S : Set L) :
    ∃ u : L, IsLUB S u := by
  let C : Set (Set L) := {t | ∃ s ∈ S, t = Ici s} ∪ {t | ∃ u ∈ upperBounds S, t = Iic u}
  have hne : (⋂₀ C).Nonempty := by
    refine CompactSpace.nonempty_sInter ?_ ?_
    · rintro t (⟨s, _, rfl⟩ | ⟨u, _, rfl⟩)
      · exact isClosed_Ici
      · exact isClosed_Iic
    · intro F hF hFfin
      classical
      let FL : Set (Set L) := {t ∈ F | ∃ s ∈ S, t = Ici s}
      let FR : Set (Set L) := {t ∈ F | ∃ u ∈ upperBounds S, t = Iic u}
      have hFLfin : FL.Finite := hFfin.subset fun t h ↦ h.1
      have hFRfin : FR.Finite := hFfin.subset fun t h ↦ h.1
      have hFeq : F = FL ∪ FR := by
        ext t
        refine ⟨fun ht ↦ ?_, fun ht ↦ ht.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
        rcases hF ht with hs | hu
        · exact Or.inl ⟨ht, hs⟩
        · exact Or.inr ⟨ht, hu⟩
      choose gL hgLS hgL using fun t : FL ↦ t.property.2
      choose gR hgRS hgR using fun t : FR ↦ t.property.2
      have : Fintype FL := hFLfin.fintype
      have : Fintype FR := hFRfin.fintype
      rcases FL.eq_empty_or_nonempty with hFL0 | hFLne
      · rcases FR.eq_empty_or_nonempty with hFR0 | hFRne
        · rw [hFeq, hFL0, hFR0, empty_union, sInter_empty]
          exact univ_nonempty
        · have hR_fin : (Finset.univ : Finset FR).Nonempty :=
            Finset.univ_nonempty_iff.mpr hFRne.to_subtype
          refine ⟨Finset.univ.inf' hR_fin gR, ?_⟩
          rw [hFeq, hFL0, empty_union, mem_sInter]
          intro t ht
          have ht_eq : t = Iic (gR ⟨t, ht⟩) := hgR ⟨t, ht⟩
          rw [ht_eq, mem_Iic]
          exact Finset.inf'_le gR (Finset.mem_univ ⟨t, ht⟩)
      · have hL_fin : (Finset.univ : Finset FL).Nonempty :=
          Finset.univ_nonempty_iff.mpr hFLne.to_subtype
        refine ⟨Finset.univ.sup' hL_fin gL, ?_⟩
        rw [hFeq, sInter_union, mem_inter_iff, mem_sInter, mem_sInter]
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht_eq : t = Ici (gL ⟨t, ht⟩) := hgL ⟨t, ht⟩
          rw [ht_eq, mem_Ici]
          exact Finset.le_sup' gL (Finset.mem_univ ⟨t, ht⟩)
        · have ht_eq : t = Iic (gR ⟨t, ht⟩) := hgR ⟨t, ht⟩
          rw [ht_eq, mem_Iic]
          exact Finset.sup'_le hL_fin gL fun i _ ↦ hgRS ⟨t, ht⟩ (hgLS i)
  rcases hne with ⟨m, hm⟩
  exact ⟨m, fun s hs ↦ mem_Ici.mp (mem_sInter.mp hm _ (Or.inl ⟨s, hs, rfl⟩)),
    fun u hu ↦ mem_Iic.mp (mem_sInter.mp hm _ (Or.inr ⟨u, hu, rfl⟩))⟩

/-- **Birkhoff–Frink Completeness Theorem (infima)**: In a nonempty lattice `L` whose interval
topology is compact, every subset `S : Set L` admits a greatest lower bound. -/
theorem exists_isGLB_of_compactSpace {L : Type*} [Lattice L] [Nonempty L]
    [TopologicalSpace L] [IsInterval L] [hC : CompactSpace L] (S : Set L) :
    ∃ l : L, IsGLB S l := by
  have : CompactSpace Lᵒᵈ := hC
  exact exists_isLUB_of_compactSpace (L := Lᵒᵈ) (OrderDual.ofDual ⁻¹' S)

/-- **Frink–Birkhoff Lattice Compactness Theorem** (`List.TFAE` form, valid unconditionally on
possibly empty lattices): for any lattice `L` equipped with its interval topology, compactness of
`L` is equivalent to conditionally-nonempty existence of all suprema, conditionally-nonempty
existence of all infima, and emptiness or extension of `‹Lattice L›` to a `CompleteLattice`. -/
theorem compactSpace_tfae (L : Type*) [Lattice L] [TopologicalSpace L] [hI : IsInterval L] :
    List.TFAE
      [CompactSpace L,
       Nonempty L → ∀ S : Set L, ∃ u : L, IsLUB S u,
       Nonempty L → ∀ S : Set L, ∃ l : L, IsGLB S l,
       IsEmpty L ∨ ∃ inst : CompleteLattice L, inst.toLattice = ‹Lattice L›] := by
  tfae_have 1 → 2 := fun hC hne S ↦ @exists_isLUB_of_compactSpace L _ hne _ hI hC S
  tfae_have 2 → 3 := fun h hne S ↦ by
    obtain ⟨u, hu⟩ := h hne (lowerBounds S)
    exact ⟨u, isLUB_lowerBounds.mp hu⟩
  tfae_have 3 → 4 := fun h ↦ by
    rcases isEmpty_or_nonempty L with hE | hne
    · exact Or.inl hE
    · right
      have hsup : ∀ S : Set L, ∃ u : L, IsLUB S u := fun S ↦ by
        obtain ⟨l, hl⟩ := h hne (upperBounds S)
        exact ⟨l, isGLB_upperBounds.mp hl⟩
      choose sSupFn hsSupFn using hsup
      let supInst : SupSet L := ⟨sSupFn⟩
      let clBase : CompleteLattice L := completeLatticeOfSup L hsSupFn
      let cl : CompleteLattice L :=
        { ‹Lattice L› with
          top := clBase.top, le_top := clBase.le_top
          bot := clBase.bot, bot_le := clBase.bot_le
          sSup := clBase.sSup, sInf := clBase.sInf
          isLUB_sSup := clBase.isLUB_sSup, isGLB_sInf := clBase.isGLB_sInf }
      exact ⟨cl, rfl⟩
  tfae_have 4 → 1 := by
    rintro (hE | ⟨inst, hlat⟩)
    · infer_instance
    · have hpre : inst.toPartialOrder.toPreorder = ‹Lattice L›.toPartialOrder.toPreorder :=
        congrArg (@PartialOrder.toPreorder L)
          (congrArg (@SemilatticeInf.toPartialOrder L)
            (congrArg (@Lattice.toSemilatticeInf L) hlat))
      have hI' : @IsInterval L _ inst.toPartialOrder.toPreorder :=
        ⟨hI.topology_eq_interval.trans (by rw [hpre])⟩
      exact @compactSpace L inst _ hI'
  tfae_finish

/-- In a nonempty lattice `L` equipped with its interval topology, `L` is compact if and only if
every subset `S : Set L` has a least upper bound. -/
theorem compactSpace_iff_forall_exists_isLUB {L : Type*} [Lattice L] [Nonempty L]
    [TopologicalSpace L] [IsInterval L] :
    CompactSpace L ↔ ∀ S : Set L, ∃ u : L, IsLUB S u := by
  have h12 : CompactSpace L ↔ (Nonempty L → ∀ S : Set L, ∃ u : L, IsLUB S u) :=
    (compactSpace_tfae L).out 1 2
  exact h12.trans ⟨fun h ↦ h ‹Nonempty L›, fun h _ ↦ h⟩

/-- Every nonempty lattice `L` that is compact in its interval topology extends to a
`CompleteLattice` with the same underlying `Lattice` structure. -/
theorem exists_completeLattice_of_compactSpace {L : Type*} [Lattice L] [Nonempty L]
    [TopologicalSpace L] [IsInterval L] [CompactSpace L] :
    ∃ inst : CompleteLattice L, inst.toLattice = ‹Lattice L› := by
  have h14 : CompactSpace L ↔
      (IsEmpty L ∨ ∃ inst : CompleteLattice L, inst.toLattice = ‹Lattice L›) :=
    (compactSpace_tfae L).out 1 4
  rcases h14.mp ‹CompactSpace L› with hE | hCL
  · exact (not_isEmpty_of_nonempty L hE).elim
  · exact hCL

end IsInterval

end Topology

/-! ### Sharp counterexample 1: 4-element crown poset (`Order.CrownFour`) -/

namespace Order

/-- The four-element crown poset $\{a_0, a_1, b_0, b_1\}$ with minimal elements `a0`, `a1` both
strictly below maximal elements `b0`, `b1` and no other strict comparabilities. -/
inductive CrownFour : Type
  /-- First minimal element $a_0$. -/ | a0 : CrownFour
  /-- Second minimal element $a_1$. -/ | a1 : CrownFour
  /-- First maximal element $b_0$. -/ | b0 : CrownFour
  /-- Second maximal element $b_1$. -/ | b1 : CrownFour

/-- Computable decidable equality on `Order.CrownFour`. -/
@[instance_reducible]
def instDecidableEqCrownFour : DecidableEq CrownFour
  | .a0, .a0 => isTrue rfl
  | .a0, .a1 => isFalse (fun h ↦ nomatch h)
  | .a0, .b0 => isFalse (fun h ↦ nomatch h)
  | .a0, .b1 => isFalse (fun h ↦ nomatch h)
  | .a1, .a0 => isFalse (fun h ↦ nomatch h)
  | .a1, .a1 => isTrue rfl
  | .a1, .b0 => isFalse (fun h ↦ nomatch h)
  | .a1, .b1 => isFalse (fun h ↦ nomatch h)
  | .b0, .a0 => isFalse (fun h ↦ nomatch h)
  | .b0, .a1 => isFalse (fun h ↦ nomatch h)
  | .b0, .b0 => isTrue rfl
  | .b0, .b1 => isFalse (fun h ↦ nomatch h)
  | .b1, .a0 => isFalse (fun h ↦ nomatch h)
  | .b1, .a1 => isFalse (fun h ↦ nomatch h)
  | .b1, .b0 => isFalse (fun h ↦ nomatch h)
  | .b1, .b1 => isTrue rfl

attribute [instance] instDecidableEqCrownFour

namespace CrownFour

/-- Enumeration of the four elements of `Order.CrownFour`. -/
instance instFintype : Fintype CrownFour where
  elems := {.a0, .a1, .b0, .b1}
  complete x := by cases x <;> decide

/-- `Order.CrownFour` is nontrivial (`a0 ≠ a1`). -/
instance instNontrivial : Nontrivial CrownFour := ⟨⟨.a0, .a1, fun h ↦ nomatch h⟩⟩

/-- Partial order on `Order.CrownFour` in which `a0, a1 ≤ b0, b1` and `x ≤ x`. -/
instance instPartialOrder : PartialOrder CrownFour where
  le x y := x = y ∨ (x = .a0 ∨ x = .a1) ∧ (y = .b0 ∨ y = .b1)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', _⟩
      · exact Or.inr ⟨hx, hy⟩
      · rcases hy with rfl | rfl <;> rcases hy' with h | h <;> cases h
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · rcases hyx with rfl | ⟨hy', _⟩
      · rfl
      · rcases hy with rfl | rfl <;> rcases hy' with h | h <;> cases h

/-- Characterization of the partial order `≤` on `Order.CrownFour`. -/
@[simp, grind =]
lemma le_iff {x y : CrownFour} :
    x ≤ y ↔ x = y ∨ (x = .a0 ∨ x = .a1) ∧ (y = .b0 ∨ y = .b1) := Iff.rfl

/-- `WithInterval Order.CrownFour` is compact (since `CrownFour` is finite). -/
instance instCompactSpaceWithInterval : CompactSpace (Topology.WithInterval CrownFour) :=
  Finite.compactSpace

/-- In `Order.CrownFour`, `{a0, a1}` has minimal upper bounds `b0` and `b1`, hence no least upper
bound. -/
theorem not_exists_isLUB_pair : ¬ ∃ u : CrownFour, IsLUB {.a0, .a1} u := by
  rintro ⟨u, hu1, hu2⟩
  have h0 : CrownFour.a0 ≤ u := hu1 (mem_insert _ _)
  have h1 : CrownFour.a1 ≤ u := hu1 (mem_insert_of_mem _ (mem_singleton _))
  have hb0 : u ≤ CrownFour.b0 := hu2 fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  have hb1 : u ≤ CrownFour.b1 := hu2 fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  cases u <;> simp at h0 h1 hb0 hb1

/-- In `Order.CrownFour`, `{b0, b1}` has maximal lower bounds `a0` and `a1`, hence no greatest lower
bound. -/
theorem not_exists_isGLB_pair : ¬ ∃ l : CrownFour, IsGLB {.b0, .b1} l := by
  rintro ⟨l, hl1, hl2⟩
  have h0 : l ≤ CrownFour.b0 := hl1 (mem_insert _ _)
  have h1 : l ≤ CrownFour.b1 := hl1 (mem_insert_of_mem _ (mem_singleton _))
  have ha0 : CrownFour.a0 ≤ l := hl2 fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  have ha1 : CrownFour.a1 ≤ l := hl2 fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  cases l <;> simp at h0 h1 ha0 ha1

end CrownFour

end Order

/-- Sharp counterexample showing that in the Birkhoff–Frink lattice compactness theorem, the
`Lattice` hypothesis cannot be weakened to `PartialOrder`: there exists a nontrivial finite
partial order whose interval topology is compact, yet not every subset admits a least upper
bound. -/
theorem Topology.exists_compact_isInterval_partialOrder_not_forall_exists_isLUB :
    ∃ (P : Type) (instPO : PartialOrder P) (instTS : TopologicalSpace P),
      Nontrivial P ∧ @Topology.IsInterval P instTS instPO.toPreorder ∧
        @CompactSpace P instTS ∧ ¬ ∀ S : Set P, ∃ u : P, IsLUB S u := by
  refine ⟨Topology.WithInterval Order.CrownFour, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  intro hall
  obtain ⟨u, hu⟩ := hall {Topology.WithInterval.toInterval .a0,
    Topology.WithInterval.toInterval .a1}
  refine Order.CrownFour.not_exists_isLUB_pair ⟨Topology.WithInterval.ofInterval u, ?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact hu.1 (mem_insert _ _)
    · exact hu.1 (mem_insert_of_mem _ (mem_singleton _))
  · intro b hb
    refine hu.2 ?_
    rintro x (rfl | rfl)
    · exact hb (mem_insert _ _)
    · exact hb (mem_insert_of_mem _ (mem_singleton _))

/-! ### Sharp counterexample 2: Infinite-width modular lattice `ModularM I` -/

namespace ModularM

section CompleteLatticeAndTopology

variable {I : Type*}

/-- Explicit supremum operator on the height-two modular lattice `ModularM I`: returns `bot` if
`S ⊆ {bot}`, `atom i` if `S ⊆ {bot, atom i}` with `atom i ∈ S`, and `top` otherwise. -/
noncomputable def sSupSet (S : Set (ModularM I)) : ModularM I :=
  @ite _ (S ⊆ {bot}) (Classical.propDecidable _) bot
    (@dite _ (∃ i : I, S ⊆ {bot, atom i}) (Classical.propDecidable _)
      (fun h ↦ atom (Classical.choose h)) (fun _ ↦ top))

/-- Definitional equation for `ModularM.sSupSet`. -/
lemma sSupSet_def (S : Set (ModularM I)) :
    sSupSet S =
      @ite _ (S ⊆ {bot}) (Classical.propDecidable _) bot
        (@dite _ (∃ i : I, S ⊆ {bot, atom i}) (Classical.propDecidable _)
          (fun h ↦ atom (Classical.choose h)) (fun _ ↦ top)) := rfl

/-- Every subset `S` of `ModularM I` has `ModularM.sSupSet S` as its least upper bound. -/
theorem isLUB_sSupSet (S : Set (ModularM I)) : IsLUB S (sSupSet S) := by
  classical
  dsimp [sSupSet]
  split_ifs with hbot hatom
  · refine ⟨fun x hx ↦ ?_, fun _ _ ↦ bot_le⟩
    have hx' : x = bot := mem_singleton_iff.mp (hbot hx)
    rw [hx']
  · set i := Classical.choose hatom
    have hi : S ⊆ {bot, atom i} := Classical.choose_spec hatom
    have hiS : atom i ∈ S := by
      by_contra hni
      exact hbot fun x hx ↦ (hi hx).elim (fun h ↦ h ▸ mem_singleton bot) fun h ↦ (hni (h ▸ hx)).elim
    refine ⟨fun x hx ↦ ?_, fun _ hz ↦ hz hiS⟩
    rcases hi hx with rfl | rfl
    · exact bot_le
    · exact le_rfl
  · refine ⟨fun _ _ ↦ le_top, fun z hz ↦ ?_⟩
    rcases z with _ | k | _
    · exfalso
      exact hbot fun x hx ↦ mem_singleton_iff.mpr (le_bot_iff.mp (hz hx))
    · exfalso
      refine hatom ⟨k, fun x hx ↦ ?_⟩
      rcases le_def.mp (hz hx) with rfl | h | rfl
      · exact mem_insert _ _
      · cases h
      · exact mem_insert_of_mem _ (mem_singleton _)
    · exact le_rfl

/-- Complete lattice structure on `ModularM I`, extending `ModularM.instLattice` and
`ModularM.instBoundedOrder`. -/
noncomputable instance instCompleteLattice : CompleteLattice (ModularM I) :=
  let clBase := @completeLatticeOfSup (ModularM I) instPartialOrder ⟨sSupSet⟩ isLUB_sSupSet
  { instLattice, instBoundedOrder with
    sSup := clBase.sSup, sInf := clBase.sInf
    isLUB_sSup := clBase.isLUB_sSup, isGLB_sInf := clBase.isGLB_sInf }

private lemma finite_Ici_of_ne_bot {x : ModularM I} (hx : x ≠ bot) :
    (Ici x : Set (ModularM I)).Finite := by
  rcases x with _ | i | _
  · exact (hx rfl).elim
  · refine ({atom i, top} : Set (ModularM I)).toFinite.subset fun y hy ↦ ?_
    rcases le_def.mp hy with h | rfl | rfl
    · exact (hx h).elim
    · exact mem_insert_of_mem _ (mem_singleton _)
    · exact mem_insert _ _
  · refine ({top} : Set (ModularM I)).toFinite.subset fun y hy ↦ ?_
    rcases le_def.mp hy with h | rfl | hy'
    · cases h
    · exact mem_singleton _
    · exact hy' ▸ mem_singleton top

private lemma finite_Iic_of_ne_top {x : ModularM I} (hx : x ≠ top) :
    (Iic x : Set (ModularM I)).Finite := by
  rcases x with _ | i | _
  · refine ({bot} : Set (ModularM I)).toFinite.subset fun y hy ↦ ?_
    rcases le_def.mp hy with rfl | h | hy'
    · exact mem_singleton _
    · cases h
    · exact hy' ▸ mem_singleton bot
  · refine ({bot, atom i} : Set (ModularM I)).toFinite.subset fun y hy ↦ ?_
    rcases le_def.mp hy with rfl | h | rfl
    · exact mem_insert _ _
    · exact (hx h).elim
    · exact mem_insert_of_mem _ (mem_singleton _)
  · exact (hx rfl).elim

/-- Every nonempty open subset of `WithInterval (ModularM I)` has finite complement: for `x ≠ ⊥`
the upper ray `Ici x` has at most `2` elements, and for `x ≠ ⊤` the lower ray `Iic x` has at most
`2` elements. -/
theorem finite_compl_of_isOpen_withInterval {U : Set (Topology.WithInterval (ModularM I))}
    (hU : IsOpen U) (hne : U.Nonempty) : Uᶜ.Finite := by
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨B, ⟨F, G, hF, hG, rfl⟩, hxB, hBU⟩ :=
    Topology.IsInterval.isTopologicalBasis.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hF_bot : Topology.WithInterval.toInterval (bot : ModularM I) ∉ F :=
    fun hmem ↦ hxB.1 (mem_upperClosure.mpr ⟨_, hmem, bot_le⟩)
  have hG_top : Topology.WithInterval.toInterval (top : ModularM I) ∉ G :=
    fun hmem ↦ hxB.2 (mem_lowerClosure.mpr ⟨_, hmem, le_top⟩)
  have hsub : Uᶜ ⊆ (upperClosure F : Set (Topology.WithInterval (ModularM I))) ∪
      (lowerClosure G : Set (Topology.WithInterval (ModularM I))) := by
    simpa only [compl_inter, compl_compl] using compl_subset_compl.mpr hBU
  refine (Set.Finite.union ?_ ?_).subset hsub
  · rw [coe_upperClosure]
    refine hF.biUnion fun y hy ↦ finite_Ici_of_ne_bot fun h ↦ hF_bot ?_
    have hy_eq : y = Topology.WithInterval.toInterval bot :=
      (Topology.WithInterval.toInterval_ofInterval y).symm.trans
        (congrArg Topology.WithInterval.toInterval h)
    rwa [← hy_eq]
  · rw [coe_lowerClosure]
    refine hG.biUnion fun y hy ↦ finite_Iic_of_ne_top fun h ↦ hG_top ?_
    have hy_eq : y = Topology.WithInterval.toInterval top :=
      (Topology.WithInterval.toInterval_ofInterval y).symm.trans
        (congrArg Topology.WithInterval.toInterval h)
    rwa [← hy_eq]

/-- Exact open-set characterization of Frink's interval topology on `ModularM I` (for arbitrary
index type `I`): a subset of `WithInterval (ModularM I)` is open if and only if it is empty or
cofinite. -/
theorem isOpen_withInterval_iff {U : Set (Topology.WithInterval (ModularM I))} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rcases U.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (finite_compl_of_isOpen_withInterval hU hne)
  · rintro (rfl | hfin)
    · exact isOpen_empty
    · rw [← compl_compl U, isOpen_compl_iff]
      exact hfin.isClosed

/-- For any index type `I`, Frink's interval topology on the height-two modular lattice
`ModularM I` coincides with the cofinite topology `TopologicalSpace.cofinite`. -/
theorem interval_eq_cofinite (I : Type*) :
    Topology.interval (ModularM I) = TopologicalSpace.cofinite := by
  ext U
  change IsOpen (Topology.WithInterval.ofInterval ⁻¹' U) ↔ (U.Nonempty → Uᶜ.Finite)
  rw [isOpen_withInterval_iff]
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hne' : (Topology.WithInterval.ofInterval ⁻¹' U).Nonempty := hne
    refine ⟨fun h _ ↦ h.resolve_left hne'.ne_empty, fun h ↦ Or.inr (h hne)⟩

/-- When `I` is infinite, `WithInterval (ModularM I)` is hyperconnected (`IrreducibleSpace`),
because any two nonempty open subsets have finite complements in an infinite carrier. -/
instance instIrreducibleSpaceWithInterval [Infinite I] :
    IrreducibleSpace (Topology.WithInterval (ModularM I)) where
  isPreirreducible_univ u v hu hv hsu hsv := by
    rw [univ_inter] at hsu hsv ⊢
    have hinf : Infinite (Topology.WithInterval (ModularM I)) :=
      Infinite.of_injective (fun i : I ↦ Topology.WithInterval.toInterval (atom i))
        (fun i j hij ↦ atom.inj hij)
    have hfin : (u ∩ v)ᶜ.Finite := by
      rw [compl_inter]
      exact (finite_compl_of_isOpen_withInterval hu hsu).union
        (finite_compl_of_isOpen_withInterval hv hsv)
    simpa only [compl_compl] using hfin.infinite_compl.nonempty
  toNonempty := ⟨Topology.WithInterval.toInterval bot⟩

/-- When `I` is infinite, Frink's interval topology on `ModularM I` is not Hausdorff (`T2Space`). -/
theorem not_t2Space_withInterval (I : Type*) [Infinite I] :
    ¬ T2Space (Topology.WithInterval (ModularM I)) := by
  intro hT2
  let x := Topology.WithInterval.toInterval (bot : ModularM I)
  let y := Topology.WithInterval.toInterval (top : ModularM I)
  have hxy : x ≠ y := fun h ↦ nomatch h
  obtain ⟨u, v, hu, hv, hxu, hyv, hdisj⟩ := @t2_separation _ _ hT2 _ _ hxy
  obtain ⟨z, hzu, hzv⟩ := nonempty_preirreducible_inter hu hv ⟨x, hxu⟩ ⟨y, hyv⟩
  exact Set.disjoint_left.mp hdisj hzu hzv

/-- When `I` is infinite, Frink's interval topology on `ModularM I` is not an
`OrderClosedTopology`. -/
theorem not_orderClosedTopology_withInterval (I : Type*) [Infinite I] :
    ¬ OrderClosedTopology (Topology.WithInterval (ModularM I)) := by
  intro hOC
  exact not_t2Space_withInterval I (@OrderClosedTopology.to_t2Space _ _ _ hOC)

/-- Concrete specialization on `ModularM ℕ`: `WithInterval (ModularM ℕ)` is not Hausdorff. -/
theorem not_t2Space_withInterval_nat : ¬ T2Space (Topology.WithInterval (ModularM ℕ)) :=
  not_t2Space_withInterval ℕ

/-- Concrete specialization on `ModularM ℕ`: `WithInterval (ModularM ℕ)` is not order-closed. -/
theorem not_orderClosedTopology_withInterval_nat :
    ¬ OrderClosedTopology (Topology.WithInterval (ModularM ℕ)) :=
  not_orderClosedTopology_withInterval ℕ

end CompleteLatticeAndTopology

end ModularM

/-- Existential witness on `WithInterval (ModularM ℕ)` showing that a nontrivial complete modular
lattice can be compact and $T_1$ in Frink's interval topology while failing both $T_2$ separation
and `OrderClosedTopology`. -/
theorem Topology.exists_completeLattice_compact_isInterval_not_t2Space_not_orderClosedTopology :
    ∃ (L : Type) (instCL : CompleteLattice L) (instTS : TopologicalSpace L),
      Nontrivial L ∧ @IsModularLattice L instCL.toLattice ∧
        @Topology.IsInterval L instTS instCL.toPartialOrder.toPreorder ∧
        @CompactSpace L instTS ∧ @T1Space L instTS ∧
        ¬ @T2Space L instTS ∧ ¬ @OrderClosedTopology L instTS instCL.toPartialOrder.toPreorder := by
  refine ⟨Topology.WithInterval (ModularM ℕ), inferInstance, inferInstance, inferInstance,
    ?_, inferInstance, inferInstance, inferInstance,
    ModularM.not_t2Space_withInterval_nat, ModularM.not_orderClosedTopology_withInterval_nat⟩
  exact (inferInstance : IsModularLattice (ModularM ℕ))
