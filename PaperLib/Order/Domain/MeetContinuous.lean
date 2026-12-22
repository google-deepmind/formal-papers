/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Order.ScottTopology
public import PaperLib.Order.Domain.ChainComplete

import Mathlib.Data.Nat.Pairing

/-!
# Meet-Continuous Preorders, L-DCPOs, and Countable Scott Test Families

This module develops meet-continuous directed-complete preorders (`Order.IsMeetContinuousDcpo`),
locally complete directed-complete partial orders (`Order.IsLDcpo`, where every principal lower
set `Set.Iic r` is a complete lattice), complete Scott test families
(`Order.IsCompleteScottTestFamily`), and the Miao--Xi--Li--Zhao countable Scott-test product
criterion (`Topology.IsScott.scott_prod_eq_of_isCompleteScottTestFamily`). All definitions and
theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Order.IsMeetContinuousDcpo`: mixin class on a directed-complete preorder asserting that whenever
  `x ≤ u` for a least upper bound `u` of a nonempty directed subset `D`, `x` lies in the Scott
  closure of `Set.Iic x ∩ (lowerClosure D : Set P)`.
* `Order.IsLDcpo`: mixin class extending `Order.IsDirectedComplete` on a partial order by
  requiring every principal lower set `Set.Iic r` to admit all least upper bounds.
* `Order.IsLDcpo.completeLatticeIic`: induced `CompleteLattice` structure on `Set.Iic r` in an
  L-dcpo, agreeing with the ambient subtype partial order.
* `Order.IsCompleteScottTestFamily`: predicate on a family `𝒟 : Set (Set P)` of nonempty directed
  sets characterizing Scott openness of upper sets via inaccessibility on `𝒟`.

## Main results

* `Order.isMeetContinuousDcpo_iff`, `Order.IsMeetContinuousDcpo.mem_closure_withScott_iff`,
  `Order.IsMeetContinuousDcpo.mem_closure_of_isScott`: unfolding and neighborhood/closure
  characterizations of meet continuity.
* `Order.IsMeetContinuousDcpo.of_isContinuousPreorder`, `Order.IsMeetContinuousDcpo.of_orderIso`,
  `Order.isMeetContinuousDcpo_iff_of_orderIso`, `Order.IsMeetContinuousDcpo.prod`,
  `Order.isMeetContinuousDcpo_set_nat`: continuity implication, order-isomorphism invariance, binary
  product closure, and nontrivial witness `Set ℕ`.
* `Order.isLDcpo_iff`, `Order.IsLDcpo.completeLatticeIic_toPartialOrder`,
  `Order.IsLDcpo.isLUB_sSup_completeLatticeIic`, `Order.isLDcpo_iff_nonempty_completeLattice`:
  structural characterizations of L-dcpos via complete-lattice principal ideals.
* `Order.IsLDcpo.instOfCompleteLattice`, `Order.IsLDcpo.instPUnit`, `Order.IsLDcpo.instProd`,
  `Order.IsLDcpo.instPi`, `Order.IsLDcpo.of_orderIso`, `Order.isLDcpo_iff_of_orderIso`:
  permanence across complete lattices, `PUnit`, `Prod`, `Pi`, and order isomorphisms.
* `Order.isLDcpo_set_nat`, `Order.not_isLDcpo_nat`, `Order.isDirectedComplete_nonpos_int`,
  `Order.isMeetContinuousDcpo_nonpos_int`, `Order.isLUB_nonempty_Iic_nonpos_int`,
  `Order.not_isLDcpo_nonpos_int`: positive and negative separating witnesses on `Set ℕ`, `ℕ`, and
  `Set.Iic (0 : ℤ)`.
* `Order.isCompleteScottTestFamily_iff`, `Order.isCompleteScottTestFamily_def`,
  `Order.IsCompleteScottTestFamily.nonempty_mem`, `Order.IsCompleteScottTestFamily.directedOn_mem`,
  `Order.IsCompleteScottTestFamily.isOpen_iff_of_isUpperSet`,
  `Order.IsCompleteScottTestFamily.insert_singleton`, `Order.isCompleteScottTestFamily_directed`:
  basic API, singleton enlargement, and maximal complete Scott test family.
* `Topology.IsScott.scott_prod_eq_of_isCompleteScottTestFamily`: if two partial orders admit
  countable complete Scott test families, then the Scott topology on their product coincides with
  the product of their Scott topologies.

## References

* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York (1980),
  ISBN `3-540-10111-X`, MR614752, `doi:10.1007/978-3-642-67678-9`.
* S. Abramsky and A. Jung, *Domain Theory*, in *Handbook of Logic in Computer Science, Vol. 3:
  Semantic Structures* (S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, eds.), Clarendon Press,
  Oxford (1994), 1–168, ISBN `0-19-853762-X`, zbMATH `0829.68111`.
* J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge University Press
  (2013), `doi:10.1017/cbo9781139524438`.
* H. Kou, Y.-M. Liu, and M.-K. Luo, *On meet-continuous dcpos*, in *Domains and Processes*,
  Kluwer (2003).
* X. Jia, A. Jung, and Q. Li, *A note on coherence of dcpos*, Topology Appl. (2019).
* H. Miao, X. Xi, Q. Li, and D. Zhao, *Not every countable dcpo is Scott-product compatible* /
  countable Scott test families for product Scott topologies (2023).
* Xiaoquan Xu, *Scott topologies on meet-continuous domains*, arXiv:2609.21274 (2026) (source
  licensed under CC BY 4.0).

## Tags

domain theory, meet-continuous dcpo, L-dcpo, Scott topology, Scott test family, product topology
-/

public section

open Set Topology

namespace Order

/-! ### Scott Preimage Helper -/

private lemma continuous_scott_of_scottContinuous {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : UpperScottContinuous f) :
    @Continuous α β (scott α univ) (scott β univ) f := by
  let _ : TopologicalSpace α := scott α univ
  let _ : TopologicalSpace β := scott β univ
  have _ : IsScott α univ := ⟨rfl⟩
  have _ : IsScott β univ := ⟨rfl⟩
  exact (IsScott.upperScottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ trivial)).mp (upperScottContinuousOn_univ.mpr hf)

private lemma isOpen_scott_preimage_of_scottContinuous {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : UpperScottContinuous f) {W : Set β} (hW : IsOpen[scott β univ] W) :
    IsOpen[scott α univ] (f ⁻¹' W) :=
  @IsOpen.preimage α β (scott α univ) (scott β univ) f (continuous_scott_of_scottContinuous hf)
    W hW

/-! ### Meet-Continuous Preorders -/

/-- A directed-complete preorder `P` is *meet-continuous* if whenever `D` is a nonempty directed
subset with least upper bound `u` and `x ≤ u`, the element `x` lies in the Scott closure of
`Set.Iic x ∩ (lowerClosure D : Set P)`. -/
class IsMeetContinuousDcpo (P : Type*) [Preorder P] [IsDirectedComplete P] : Prop where
  /-- Every `x` bounded above by the directed supremum of `D` belongs to the Scott closure of
  `Set.Iic x ∩ (lowerClosure D : Set P)`. -/
  mem_closure_scott :
    ∀ ⦃x : P⦄ ⦃D : Set P⦄ ⦃u : P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
      WithScott.toScott x ∈ closure (WithScott.ofScott ⁻¹' (Iic x ∩ (lowerClosure D : Set P)))

section MeetContinuousDcpo

/-- Unfolding characterization of `Order.IsMeetContinuousDcpo`. -/
@[simp, grind =]
theorem isMeetContinuousDcpo_iff {P : Type*} [Preorder P] [IsDirectedComplete P] :
    IsMeetContinuousDcpo P ↔
      ∀ ⦃x : P⦄ ⦃D : Set P⦄ ⦃u : P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
        WithScott.toScott x ∈
          closure (WithScott.ofScott ⁻¹' (Iic x ∩ (lowerClosure D : Set P))) :=
  ⟨fun h ↦ h.mem_closure_scott, fun h ↦ ⟨h⟩⟩

/-- Neighborhood characterization of closure in `Topology.WithScott P`. -/
theorem IsMeetContinuousDcpo.mem_closure_withScott_iff {P : Type*} [Preorder P] {x : P}
    {S : Set P} :
    WithScott.toScott x ∈ closure (WithScott.ofScott ⁻¹' S) ↔
      ∀ U : Set P, IsOpen[scott P univ] U → x ∈ U → (U ∩ S).Nonempty := by
  rw [mem_closure_iff]
  constructor
  · intro h U hU hxU
    have hU' : IsOpen (WithScott.ofScott ⁻¹' U) := hU
    obtain ⟨y, hyU, hyS⟩ := h (WithScott.ofScott ⁻¹' U) hU' hxU
    exact ⟨WithScott.ofScott y, hyU, hyS⟩
  · intro h V hV hxV
    have hV' : IsOpen[scott P univ] (WithScott.toScott ⁻¹' V) := hV
    obtain ⟨y, hyV, hyS⟩ := h (WithScott.toScott ⁻¹' V) hV' hxV
    exact ⟨WithScott.toScott y, hyV, hyS⟩

/-- In a meet-continuous directed-complete preorder equipped with a Scott topology, any `x` below
a directed supremum `u` of `D` belongs to the closure of
`Set.Iic x ∩ (lowerClosure D : Set P)`. -/
theorem IsMeetContinuousDcpo.mem_closure_of_isScott {P : Type*} [Preorder P]
    [IsDirectedComplete P] [IsMeetContinuousDcpo P] [TopologicalSpace P] [IsScott P univ]
    {x : P} {D : Set P} {u : P} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (hDlub : IsLUB D u) (hxu : x ≤ u) :
    x ∈ closure (Iic x ∩ (lowerClosure D : Set P)) := by
  have hmem := IsMeetContinuousDcpo.mem_closure_scott hDne hDdir hDlub hxu
  rw [mem_closure_iff]
  intro U hU hxU
  rw [IsScott.topology_eq P univ] at hU
  exact (IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmem) U hU hxU

/-- Every continuous directed-complete preorder is meet-continuous. -/
theorem IsMeetContinuousDcpo.of_isContinuousPreorder {P : Type*} [Preorder P]
    [IsDirectedComplete P] [IsContinuousPreorder P] : IsMeetContinuousDcpo P where
  mem_closure_scott _ _ u hDne hDdir hDlub hxu := by
    refine IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U hU hxU ↦ ?_
    let _ : TopologicalSpace P := scott P univ
    have _ : IsScott P univ := ⟨rfl⟩
    obtain ⟨_, hwb⟩ := IsScott.isOpen_iff_wayBelow.mp hU
    obtain ⟨w, hwU, hwx⟩ := hwb _ hxU
    obtain ⟨d, hdD, hwd⟩ := (wayBelow_iff.mp hwx) u hDne hDdir hDlub hxu
    exact ⟨w, hwU, hwx.le_of_preorder, d, hdD, hwd⟩

/-- Meet continuity transfers forward along an order isomorphism. -/
theorem IsMeetContinuousDcpo.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsDirectedComplete P] [IsDirectedComplete Q] [IsMeetContinuousDcpo P] (e : P ≃o Q) :
    IsMeetContinuousDcpo Q where
  mem_closure_scott y D v hDne hDdir hDlub hyv := by
    refine IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun W hW hyW ↦ ?_
    have hesc : UpperScottContinuous e := fun d _ _ u hu ↦ by
      rw [e.isLUB_image]
      simpa using hu
    have hU : IsOpen[scott P univ] (e ⁻¹' W) :=
      isOpen_scott_preimage_of_scottContinuous hesc hW
    have hDne' : (e.symm '' D).Nonempty := hDne.image e.symm
    have hDdir' : DirectedOn (· ≤ ·) (e.symm '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.symm.monotone h)
    have hDlub' : IsLUB (e.symm '' D) (e.symm v) := by
      rw [e.symm.isLUB_image]
      simpa using hDlub
    have hmem :=
      IsMeetContinuousDcpo.mem_closure_scott hDne' hDdir' hDlub' (e.symm.monotone hyv)
    obtain ⟨p, hpU, hpx, d', ⟨d, hdD, rfl⟩, hpd⟩ :=
      (IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmem) (e ⁻¹' W) hU
        (by simpa [mem_preimage] using hyW)
    refine ⟨e p, hpU, ?_, d, hdD, ?_⟩
    · simpa using e.monotone hpx
    · simpa using e.monotone hpd

/-- Meet continuity is invariant under order isomorphism. -/
theorem isMeetContinuousDcpo_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsDirectedComplete P] [IsDirectedComplete Q] (e : P ≃o Q) :
    IsMeetContinuousDcpo P ↔ IsMeetContinuousDcpo Q :=
  ⟨fun _ ↦ IsMeetContinuousDcpo.of_orderIso e, fun _ ↦ IsMeetContinuousDcpo.of_orderIso e.symm⟩

/-- Binary products of meet-continuous directed-complete preorders are meet-continuous. -/
theorem IsMeetContinuousDcpo.prod {P Q : Type*} [Preorder P] [Preorder Q]
    [IsDirectedComplete P] [IsDirectedComplete Q] [IsMeetContinuousDcpo P]
    [IsMeetContinuousDcpo Q] :
    IsMeetContinuousDcpo (P × Q) where
  mem_closure_scott x D u hDne hDdir hDlub hxu := by
    refine IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun W hW hxW ↦ ?_
    have hU : IsOpen[scott P univ] ((fun p : P ↦ (p, x.2)) ⁻¹' W) :=
      isOpen_scott_preimage_of_scottContinuous
        (UpperScottContinuous.id.prodMk (UpperScottContinuous.const x.2)) hW
    have hD₁ne : (Prod.fst '' D).Nonempty := hDne.image Prod.fst
    have hD₁dir : DirectedOn (· ≤ ·) (Prod.fst '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)
    have hD₁lub : IsLUB (Prod.fst '' D) u.1 := (isLUB_prod.mp hDlub).1
    have hmemP := IsMeetContinuousDcpo.mem_closure_scott hD₁ne hD₁dir hD₁lub hxu.1
    obtain ⟨a, haU, hax, _, ⟨d₁, hd₁D, rfl⟩, had₁⟩ :=
      (IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmemP) _ hU hxW
    have hV : IsOpen[scott Q univ] ((fun q : Q ↦ (a, q)) ⁻¹' W) :=
      isOpen_scott_preimage_of_scottContinuous
        ((UpperScottContinuous.const a).prodMk UpperScottContinuous.id) hW
    have hD₂ne : (Prod.snd '' D).Nonempty := hDne.image Prod.snd
    have hD₂dir : DirectedOn (· ≤ ·) (Prod.snd '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)
    have hD₂lub : IsLUB (Prod.snd '' D) u.2 := (isLUB_prod.mp hDlub).2
    have hmemQ := IsMeetContinuousDcpo.mem_closure_scott hD₂ne hD₂dir hD₂lub hxu.2
    obtain ⟨b, hbV, hbx, _, ⟨d₂, hd₂D, rfl⟩, hbd₂⟩ :=
      (IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmemQ) _ hV haU
    obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
    exact ⟨(a, b), hbV, ⟨hax, hbx⟩, d, hdD, had₁.trans hd₁d.1, hbd₂.trans hd₂d.2⟩

/-- Positive `[Nontrivial]` witness: `Set ℕ` is meet-continuous. -/
theorem isMeetContinuousDcpo_set_nat : IsMeetContinuousDcpo (Set ℕ) :=
  let _ : IsContinuousPreorder (Set ℕ) := instIsContinuousPreorderOfIsCompactlyGenerated
  IsMeetContinuousDcpo.of_isContinuousPreorder

end MeetContinuousDcpo

/-! ### L-DCPOs -/

/-- A directed-complete partial order `P` is an *L-dcpo* if every principal lower set `Set.Iic r`
has all least upper bounds (equivalently, every `Set.Iic r` is a complete lattice). -/
class IsLDcpo (P : Type*) [PartialOrder P] : Prop extends IsDirectedComplete P where
  /-- Every subset of a principal lower set `Set.Iic r` has a least upper bound in `Set.Iic r`. -/
  exists_isLUB_Iic : ∀ (r : P) (S : Set (Iic r)), ∃ u : Iic r, IsLUB S u

section LDcpo

/-- Unfolding characterization of `Order.IsLDcpo`. -/
@[simp, grind =]
theorem isLDcpo_iff {P : Type*} [PartialOrder P] :
    IsLDcpo P ↔
      (∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u) ∧
        ∀ (r : P) (S : Set (Iic r)), ∃ u : Iic r, IsLUB S u :=
  ⟨fun h ↦ ⟨h.toIsDirectedComplete.exists_isLUB, h.exists_isLUB_Iic⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsLDcpo.mk P _ ⟨h₁⟩ h₂⟩

/-- Complete-lattice structure on a principal lower set `Set.Iic r` in an L-dcpo, extending the
ambient subtype partial order. -/
@[expose, instance_reducible]
noncomputable def IsLDcpo.completeLatticeIic {P : Type*} [PartialOrder P] [IsLDcpo P]
    (r : P) : CompleteLattice (Iic r) :=
  let _ : SupSet (Iic r) := ⟨fun S ↦ (IsLDcpo.exists_isLUB_Iic r S).choose⟩
  completeLatticeOfSup (Iic r) fun S ↦ (IsLDcpo.exists_isLUB_Iic r S).choose_spec

/-- The complete lattice `Order.IsLDcpo.completeLatticeIic r` agrees with the ambient subtype
partial order on `Set.Iic r`. -/
theorem IsLDcpo.completeLatticeIic_toPartialOrder {P : Type*} [PartialOrder P] [IsLDcpo P]
    (r : P) :
    (IsLDcpo.completeLatticeIic r).toPartialOrder = (inferInstance : PartialOrder (Iic r)) :=
  rfl

/-- In `Order.IsLDcpo.completeLatticeIic r`, `sSup S` is a least upper bound of `S` with respect
to the ambient subtype order on `Set.Iic r`. -/
theorem IsLDcpo.isLUB_sSup_completeLatticeIic {P : Type*} [PartialOrder P] [IsLDcpo P] (r : P)
    (S : Set (Iic r)) :
    IsLUB S (@sSup (Iic r) (IsLDcpo.completeLatticeIic r).toSupSet S) := by
  let L := IsLDcpo.completeLatticeIic r
  have hL : @IsLUB (Iic r) L.toPartialOrder.toPreorder.toLE S (@sSup (Iic r) L.toSupSet S) :=
    @isLUB_sSup (Iic r) L.toCompleteSemilatticeSup S
  have hpo : L.toPartialOrder = (inferInstance : PartialOrder (Iic r)) :=
    IsLDcpo.completeLatticeIic_toPartialOrder r
  have hle : L.toPartialOrder.toPreorder.toLE = (inferInstance : PartialOrder (Iic r)).toLE :=
    congrArg (·.toLE) hpo
  rwa [hle] at hL

/-- A partial order is an L-dcpo if and only if it is directed-complete and every principal lower
set `Set.Iic r` admits a compatible `CompleteLattice` structure. -/
theorem isLDcpo_iff_nonempty_completeLattice {P : Type*} [PartialOrder P] :
    IsLDcpo P ↔ IsDirectedComplete P ∧
      ∀ r : P, ∃ L : CompleteLattice (Iic r),
        L.toPartialOrder = (inferInstance : PartialOrder (Iic r)) := by
  constructor
  · intro h
    exact ⟨h.toIsDirectedComplete, fun r ↦
      ⟨IsLDcpo.completeLatticeIic r, IsLDcpo.completeLatticeIic_toPartialOrder r⟩⟩
  · rintro ⟨hDC, hL⟩
    refine @IsLDcpo.mk P _ hDC fun r S ↦ ?_
    obtain ⟨L, hpo⟩ := hL r
    refine ⟨@sSup (Iic r) L.toSupSet S, ?_⟩
    have hLUB :
        @IsLUB (Iic r) L.toPartialOrder.toPreorder.toLE S (@sSup (Iic r) L.toSupSet S) :=
      @isLUB_sSup (Iic r) L.toCompleteSemilatticeSup S
    have hle : L.toPartialOrder.toPreorder.toLE = (inferInstance : PartialOrder (Iic r)).toLE :=
      congrArg (·.toLE) hpo
    rwa [hle] at hLUB

/-- Every complete lattice is an L-dcpo. -/
instance IsLDcpo.instOfCompleteLattice {L : Type*} [CompleteLattice L] : IsLDcpo L where
  exists_isLUB_Iic r S := by
    have hle : sSup (Subtype.val '' S) ≤ r := sSup_le fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property
    refine ⟨⟨sSup (Subtype.val '' S), hle⟩, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · exact Subtype.coe_le_coe.mp (le_sSup (Set.mem_image_of_mem Subtype.val hx))
    · exact Subtype.coe_le_coe.mp (sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hb hy))

/-- `PUnit` is an L-dcpo. -/
instance IsLDcpo.instPUnit : IsLDcpo PUnit where
  exists_isLUB_Iic _ _ := ⟨⟨PUnit.unit, trivial⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Binary products of L-dcpos are L-dcpos. -/
instance IsLDcpo.instProd {P Q : Type*} [PartialOrder P] [PartialOrder Q] [IsLDcpo P]
    [IsLDcpo Q] : IsLDcpo (P × Q) where
  exists_isLUB_Iic r S := by
    let S₁ : Set (Iic r.1) := (fun x : Iic r ↦ ⟨x.val.1, x.property.1⟩) '' S
    let S₂ : Set (Iic r.2) := (fun x : Iic r ↦ ⟨x.val.2, x.property.2⟩) '' S
    obtain ⟨u₁, hu₁⟩ := IsLDcpo.exists_isLUB_Iic r.1 S₁
    obtain ⟨u₂, hu₂⟩ := IsLDcpo.exists_isLUB_Iic r.2 S₂
    refine ⟨⟨(u₁.val, u₂.val), ⟨u₁.property, u₂.property⟩⟩, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · exact ⟨hu₁.1 ⟨x, hx, rfl⟩, hu₂.1 ⟨x, hx, rfl⟩⟩
    · have hb₁ : (⟨b.val.1, b.property.1⟩ : Iic r.1) ∈ upperBounds S₁ := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hb hx).1
      have hb₂ : (⟨b.val.2, b.property.2⟩ : Iic r.2) ∈ upperBounds S₂ := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hb hx).2
      exact ⟨hu₁.2 hb₁, hu₂.2 hb₂⟩

/-- Indexed products of L-dcpos are L-dcpos. -/
instance IsLDcpo.instPi {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    [∀ i, IsLDcpo (P i)] : IsLDcpo (∀ i, P i) where
  exists_isLUB_Iic r S := by
    choose u hu using fun i ↦ IsLDcpo.exists_isLUB_Iic (r i)
      ((fun f : Iic r ↦ (⟨f.val i, f.property i⟩ : Iic (r i))) '' S)
    refine ⟨⟨fun i ↦ (u i).val, fun i ↦ (u i).property⟩, fun f hf i ↦ ?_, fun b hb i ↦ ?_⟩
    · exact (hu i).1 ⟨f, hf, rfl⟩
    · have hbi : (⟨b.val i, b.property i⟩ : Iic (r i)) ∈
          upperBounds ((fun f : Iic r ↦ (⟨f.val i, f.property i⟩ : Iic (r i))) '' S) := by
        rintro _ ⟨f, hf, rfl⟩
        exact hb hf i
      exact (hu i).2 hbi

/-- The L-dcpo property transfers forward along an order isomorphism. -/
theorem IsLDcpo.of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] [IsLDcpo P]
    (e : P ≃o Q) : IsLDcpo Q := by
  have hDC : IsDirectedComplete Q := IsDirectedComplete.of_orderIso e
  refine @IsLDcpo.mk Q _ hDC fun r S ↦ ?_
  let S' : Set (Iic (e.symm r)) :=
    (fun y : Iic r ↦ (⟨e.symm y.val, e.symm.monotone y.property⟩ : Iic (e.symm r))) '' S
  obtain ⟨u, hu⟩ := IsLDcpo.exists_isLUB_Iic (e.symm r) S'
  refine ⟨⟨e u.val, e.le_symm_apply.mp (mem_Iic.mp u.property)⟩, fun y hy ↦ ?_, fun b hb ↦ ?_⟩
  · have hmem : (⟨e.symm y.val, e.symm.monotone y.property⟩ : Iic (e.symm r)) ∈ S' := ⟨y, hy, rfl⟩
    have hle : e.symm y.val ≤ u.val := hu.1 hmem
    exact Subtype.coe_le_coe.mp (by simpa using e.monotone hle)
  · apply Subtype.coe_le_coe.mp
    change e u.val ≤ b.val
    rw [← e.le_symm_apply]
    have hb' : (⟨e.symm b.val, e.symm.monotone (mem_Iic.mp b.property)⟩ : Iic (e.symm r)) ∈
        upperBounds S' := by
      rintro _ ⟨y, hy, rfl⟩
      exact e.symm.monotone (hb hy)
    exact hu.2 hb'

/-- The L-dcpo property is invariant under order isomorphism. -/
theorem isLDcpo_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    IsLDcpo P ↔ IsLDcpo Q :=
  ⟨fun _ ↦ IsLDcpo.of_orderIso e, fun _ ↦ IsLDcpo.of_orderIso e.symm⟩

/-- Positive `[Nontrivial]` witness: `Set ℕ` is an L-dcpo. -/
theorem isLDcpo_set_nat : IsLDcpo (Set ℕ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `ℕ` is not an L-dcpo (though every principal ideal is a
complete lattice, `ℕ` is not directed-complete). -/
theorem not_isLDcpo_nat : ¬ IsLDcpo ℕ :=
  fun h ↦ not_isDirectedComplete_nat h.toIsDirectedComplete

/-- The nonpositive integers `Set.Iic (0 : ℤ)` are directed-complete. -/
theorem isDirectedComplete_nonpos_int : IsDirectedComplete (Iic (0 : ℤ)) where
  exists_isLUB D hne _ := by
    obtain ⟨m, hmS, hmmax⟩ := Int.exists_greatest_of_bdd
      ⟨0, fun z ⟨y, _, hy⟩ ↦ hy ▸ y.property⟩
      (hne.image Subtype.val)
    obtain ⟨u, huD, rfl⟩ := hmS
    refine ⟨u, fun y hy ↦ hmmax y.val ⟨y, hy, rfl⟩, fun b hb ↦ hb huD⟩

/-- The nonpositive integers `Set.Iic (0 : ℤ)` form a meet-continuous directed-complete poset. -/
theorem isMeetContinuousDcpo_nonpos_int :
    @IsMeetContinuousDcpo (Iic (0 : ℤ)) _ isDirectedComplete_nonpos_int := by
  refine @IsMeetContinuousDcpo.mk (Iic (0 : ℤ)) _ isDirectedComplete_nonpos_int
    fun x D u hDne _ hDlub hxu ↦ ?_
  obtain ⟨m, hmS, hmmax⟩ := Int.exists_greatest_of_bdd
    ⟨0, fun z ⟨y, _, hy⟩ ↦ hy ▸ y.property⟩
    (hDne.image Subtype.val)
  obtain ⟨d, hdD, rfl⟩ := hmS
  have hd_lub : IsLUB D d := ⟨fun y hy ↦ hmmax y.val ⟨y, hy, rfl⟩, fun b hb ↦ hb hdD⟩
  have hdu : d = u := hd_lub.unique hDlub
  have hxd : x ≤ d := hdu ▸ hxu
  refine IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U _ hxU ↦ ?_
  exact ⟨x, hxU, mem_Iic.mpr le_rfl, d, hdD, hxd⟩

/-- Every nonempty subset of a principal ideal in `Set.Iic (0 : ℤ)` has a least upper bound. -/
theorem isLUB_nonempty_Iic_nonpos_int (r : Iic (0 : ℤ)) (S : Set (Iic r)) (hne : S.Nonempty) :
    ∃ u : Iic r, IsLUB S u := by
  obtain ⟨m, hmT, hmmax⟩ := Int.exists_greatest_of_bdd
    ⟨r.val, fun z ⟨y, _, hy⟩ ↦ hy ▸ y.property⟩
    (hne.image fun x : Iic r ↦ x.val.val)
  obtain ⟨u, huS, rfl⟩ := hmT
  exact ⟨u, fun y hy ↦ hmmax y.val.val ⟨y, hy, rfl⟩, fun b hb ↦ hb huS⟩

/-- Negative `[Nontrivial]` witness: the nonpositive integers `Set.Iic (0 : ℤ)` are a
meet-continuous directed-complete poset in which every nonempty subset of a principal ideal has a
least upper bound, yet they fail `Order.IsLDcpo` because principal ideals lack bottom elements. -/
theorem not_isLDcpo_nonpos_int : ¬ IsLDcpo (Iic (0 : ℤ)) := by
  intro h
  let r : Iic (0 : ℤ) := ⟨0, mem_Iic.mpr le_rfl⟩
  obtain ⟨u, hu⟩ := @IsLDcpo.exists_isLUB_Iic (Iic (0 : ℤ)) _ h r ∅
  have hu0 : u.val.val ≤ 0 := mem_Iic.mp u.val.property
  let v : Iic r := ⟨⟨u.val.val - 1, mem_Iic.mpr (by omega)⟩,
    mem_Iic.mpr (by change u.val.val - 1 ≤ 0; omega)⟩
  have huv : u ≤ v := hu.2 (by simp)
  have hvlt : u.val.val ≤ u.val.val - 1 := huv
  omega

end LDcpo

/-! ### Complete Scott Test Families -/

/-- A family `𝒟 : Set (Set P)` of nonempty directed subsets of a partial order `P` is a
*complete Scott test family* if an upper set `U` is Scott-open if and only if `U` is inaccessible
by directed suprema of sets in `𝒟`. -/
def IsCompleteScottTestFamily {P : Type*} [PartialOrder P] (𝒟 : Set (Set P)) : Prop :=
  (∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧
    ∀ ⦃U : Set P⦄, IsUpperSet U →
      (IsOpen[scott P univ] U ↔ ∀ D ∈ 𝒟, ∀ ⦃u : P⦄, IsLUB D u → u ∈ U → (D ∩ U).Nonempty)

section ScottTestFamily

variable {P : Type*} [PartialOrder P]

/-- Characterization of `Order.IsCompleteScottTestFamily`. -/
@[simp, grind =]
theorem isCompleteScottTestFamily_iff {𝒟 : Set (Set P)} :
    IsCompleteScottTestFamily 𝒟 ↔
      (∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧
        ∀ ⦃U : Set P⦄, IsUpperSet U →
          (IsOpen[scott P univ] U ↔
            ∀ D ∈ 𝒟, ∀ ⦃u : P⦄, IsLUB D u → u ∈ U → (D ∩ U).Nonempty) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Unfolding equation for `Order.IsCompleteScottTestFamily`. -/
theorem isCompleteScottTestFamily_def (𝒟 : Set (Set P)) :
    IsCompleteScottTestFamily 𝒟 =
      ((∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧
        ∀ ⦃U : Set P⦄, IsUpperSet U →
          (IsOpen[scott P univ] U ↔
            ∀ D ∈ 𝒟, ∀ ⦃u : P⦄, IsLUB D u → u ∈ U → (D ∩ U).Nonempty)) :=
  propext isCompleteScottTestFamily_iff

/-- Every member of a complete Scott test family is nonempty. -/
theorem IsCompleteScottTestFamily.nonempty_mem {𝒟 : Set (Set P)}
    (h𝒟 : IsCompleteScottTestFamily 𝒟) {D : Set P} (hD : D ∈ 𝒟) : D.Nonempty :=
  (h𝒟.1 D hD).1

/-- Every member of a complete Scott test family is upward-directed. -/
theorem IsCompleteScottTestFamily.directedOn_mem {𝒟 : Set (Set P)}
    (h𝒟 : IsCompleteScottTestFamily 𝒟) {D : Set P} (hD : D ∈ 𝒟) : DirectedOn (· ≤ ·) D :=
  (h𝒟.1 D hD).2

/-- Scott-openness characterization for upper sets along a complete Scott test family. -/
theorem IsCompleteScottTestFamily.isOpen_iff_of_isUpperSet {𝒟 : Set (Set P)}
    (h𝒟 : IsCompleteScottTestFamily 𝒟) {U : Set P} (hU : IsUpperSet U) :
    IsOpen[scott P univ] U ↔ ∀ D ∈ 𝒟, ∀ ⦃u : P⦄, IsLUB D u → u ∈ U → (D ∩ U).Nonempty :=
  h𝒟.2 hU

/-- Enlarging a complete Scott test family by a singleton preserves completeness as a test
family. -/
theorem IsCompleteScottTestFamily.insert_singleton {𝒟 : Set (Set P)}
    (h𝒟 : IsCompleteScottTestFamily 𝒟) (a : P) :
    IsCompleteScottTestFamily (insert ({a} : Set P) 𝒟) := by
  refine ⟨fun D hD ↦ ?_, fun U hU ↦ ?_⟩
  · rcases hD with rfl | hD
    · exact ⟨singleton_nonempty a, directedOn_singleton a⟩
    · exact h𝒟.1 D hD
  · constructor
    · intro hUopen D hD u hDlub huU
      let _ : TopologicalSpace P := scott P univ
      have _ : IsScott P univ := ⟨rfl⟩
      have hUinacc : DirSupInacc U :=
        dirSupInaccOn_univ.mp ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp
          hUopen).2
      rcases hD with rfl | hD
      · exact hUinacc (singleton_nonempty a) (directedOn_singleton a) hDlub huU
      · exact (h𝒟.isOpen_iff_of_isUpperSet hU).mp hUopen D hD hDlub huU
    · intro htest
      refine (h𝒟.isOpen_iff_of_isUpperSet hU).mpr fun D hD u hDlub huU ↦ ?_
      exact htest D (mem_insert_of_mem _ hD) hDlub huU

/-- The family of all nonempty directed subsets of `P` is a complete Scott test family. -/
theorem isCompleteScottTestFamily_directed :
    IsCompleteScottTestFamily {D : Set P | D.Nonempty ∧ DirectedOn (· ≤ ·) D} := by
  refine ⟨fun _ hD ↦ hD, fun U hU ↦ ?_⟩
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  exact ⟨fun h D hD _ hDlub huU ↦ h.2 hD.1 hD.2 hDlub huU,
    fun h ↦ ⟨hU, fun _ hDne hDdir _ hDlub huU ↦ h _ ⟨hDne, hDdir⟩ hDlub huU⟩⟩

end ScottTestFamily

end Order

/-! ### Miao--Xi--Li--Zhao Countable Scott-Test Product Criterion -/

namespace Topology

namespace IsScott

private lemma exists_mem_directed_forall_slice {α β : Type*} [Preorder α] [Preorder β]
    {W : Set β} (hW : IsOpen[scott β univ] W) {S : Set α} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) {u : α} {n : ℕ} {φ : ℕ → α → β}
    (hmono : ∀ j, Monotone (φ j)) (hlub : ∀ j ≤ n, IsLUB (φ j '' S) (φ j u))
    (huW : ∀ j ≤ n, φ j u ∈ W) :
    ∃ d ∈ S, ∀ j ≤ n, φ j d ∈ W := by
  let _ : TopologicalSpace β := scott β univ
  have _ : IsScott β univ := ⟨rfl⟩
  have hWup : IsUpperSet W := isUpperSet_of_isOpen (D := univ) hW
  have hWinacc : DirSupInacc W :=
    dirSupInaccOn_univ.mp ((isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hW).2
  have hstep : ∀ j ≤ n, ∃ d ∈ S, φ j d ∈ W := fun j hj ↦ by
    have hdir' : DirectedOn (· ≤ ·) (φ j '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ hmono j h)
    obtain ⟨_, ⟨d, hdS, rfl⟩, hdW⟩ :=
      hWinacc (hSne.image _) hdir' (hlub j hj) (huW j hj)
    exact ⟨d, hdS, hdW⟩
  clear hlub huW
  induction n with
  | zero =>
    obtain ⟨d, hdS, hdW⟩ := hstep 0 le_rfl
    exact ⟨d, hdS, fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; exact hdW⟩
  | succ k ih =>
    obtain ⟨d₁, hd₁S, hd₁W⟩ := ih fun j hj ↦ hstep j (Nat.le_succ_of_le hj)
    obtain ⟨d₂, hd₂S, hd₂W⟩ := hstep (k + 1) le_rfl
    obtain ⟨d, hdS, hd₁d, hd₂d⟩ := hSdir d₁ hd₁S d₂ hd₂S
    refine ⟨d, hdS, fun j hj ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hjk | rfl
    · exact hWup (hmono j hd₁d) (hd₁W j (Nat.lt_succ_iff.mp hjk))
    · exact hWup (hmono (k + 1) hd₂d) hd₂W

private lemma scott_le_prod_scott (P Q : Type*) [Preorder P] [Preorder Q] :
    scott (P × Q) univ ≤ @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) := by
  have hfst : @Continuous (P × Q) P (scott (P × Q) univ) (scott P univ) Prod.fst :=
    Order.continuous_scott_of_scottContinuous UpperScottContinuous.fst
  have hsnd : @Continuous (P × Q) Q (scott (P × Q) univ) (scott Q univ) Prod.snd :=
    Order.continuous_scott_of_scottContinuous UpperScottContinuous.snd
  exact le_inf (continuous_iff_le_induced.mp hfst) (continuous_iff_le_induced.mp hsnd)

private def ScottTestGood {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (a : P) (b : Q) (W : Set (P × Q)) (D : ℕ → Set P) (E : ℕ → Set Q)
    (n : ℕ) (f : ℕ → P × Q) : Prop :=
  f 0 = (a, b) ∧
    (∀ i ≤ n, ∀ j ≤ n, ((f i).1, (f j).2) ∈ W) ∧
    (∀ k < n,
      ((∃ u : P, IsLUB (D (Nat.unpair k).2) u ∧ (f (Nat.unpair k).1).1 ≤ u) →
        (f (k + 1)).1 ∈ D (Nat.unpair k).2) ∧
      ((∃ v : Q, IsLUB (E (Nat.unpair k).2) v ∧ (f (Nat.unpair k).1).2 ≤ v) →
        (f (k + 1)).2 ∈ E (Nat.unpair k).2))

private noncomputable def scottTestStep {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {a : P} {b : Q} {W : Set (P × Q)} (hW : IsOpen[scott (P × Q) univ] W) (hWup : IsUpperSet W)
    {𝒟P' : Set (Set P)} {𝒟Q' : Set (Set Q)}
    (hP' : Order.IsCompleteScottTestFamily 𝒟P') (hQ' : Order.IsCompleteScottTestFamily 𝒟Q')
    {D : ℕ → Set P} {E : ℕ → Set Q} (hDmem : ∀ m, D m ∈ 𝒟P') (hEmem : ∀ m, E m ∈ 𝒟Q')
    (n : ℕ) (x : {f : ℕ → P × Q // ScottTestGood a b W D E n f}) :
    {g : ℕ → P × Q // ScottTestGood a b W D E (n + 1) g ∧ ∀ k ≤ n, g k = x.val k} := by
  classical
  rcases x with ⟨f, hf0, hfW, hfk⟩
  let i := (Nat.unpair n).1
  let m := (Nat.unpair n).2
  have hin : i ≤ n := Nat.unpair_left_le n
  -- Step 1: Choose `pNext : P` meeting all current second coordinates in `W` and entering `D m`
  -- whenever `(f i).1` lies below a least upper bound of `D m`.
  have hPstep : ∃ pNext : P, (∀ j ≤ n, (pNext, (f j).2) ∈ W) ∧
      ((∃ u : P, IsLUB (D m) u ∧ (f i).1 ≤ u) → pNext ∈ D m) := by
    by_cases hp : ∃ u : P, IsLUB (D m) u ∧ (f i).1 ≤ u
    · obtain ⟨u, hu, hiu⟩ := hp
      have hW_u : ∀ j ≤ n, (u, (f j).2) ∈ W := fun j hj ↦
        hWup (Prod.mk_le_mk.mpr ⟨hiu, le_rfl⟩) (hfW i hin j hj)
      have hPne := hP'.nonempty_mem (hDmem m)
      obtain ⟨d, hdD, hdW⟩ := exists_mem_directed_forall_slice hW hPne
        (hP'.directedOn_mem (hDmem m)) (u := u) (φ := fun j p ↦ (p, (f j).2))
        (fun _ _ _ h ↦ Prod.mk_le_mk.mpr ⟨h, le_rfl⟩)
        (fun _ _ ↦ ⟨by rintro _ ⟨p, hp, rfl⟩; exact ⟨hu.1 hp, le_rfl⟩,
          fun _ hb ↦ ⟨hu.2 fun p hp ↦ (hb ⟨p, hp, rfl⟩).1,
            (hb ⟨hPne.some, hPne.some_mem, rfl⟩).2⟩⟩)
        hW_u
      exact ⟨d, hdW, fun _ ↦ hdD⟩
    · refine ⟨a, fun j hj ↦ ?_, fun h ↦ absurd h hp⟩
      simpa [hf0] using hfW 0 (Nat.zero_le n) j hj
  let pNext : P := Classical.choose hPstep
  have hpW : ∀ j ≤ n, (pNext, (f j).2) ∈ W := (Classical.choose_spec hPstep).1
  have hpD : (∃ u : P, IsLUB (D m) u ∧ (f i).1 ≤ u) → pNext ∈ D m :=
    (Classical.choose_spec hPstep).2
  -- Step 2: Extend the first-coordinate prefix to `n + 1` and choose `qNext : Q` symmetrically.
  let pSeq : ℕ → P := fun k ↦ if k = n + 1 then pNext else (f k).1
  have hpSeq_i : ∀ k ≤ n + 1, (pSeq k, (f i).2) ∈ W := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hkn | rfl
    · simp only [pSeq, Nat.ne_of_lt hkn, ↓reduceIte]
      exact hfW k (Nat.lt_succ_iff.mp hkn) i hin
    · simp only [pSeq, ↓reduceIte]
      exact hpW i hin
  have hQstep : ∃ qNext : Q, (∀ k ≤ n + 1, (pSeq k, qNext) ∈ W) ∧
      ((∃ v : Q, IsLUB (E m) v ∧ (f i).2 ≤ v) → qNext ∈ E m) := by
    by_cases hq : ∃ v : Q, IsLUB (E m) v ∧ (f i).2 ≤ v
    · obtain ⟨v, hv, hiv⟩ := hq
      have hW_v : ∀ k ≤ n + 1, (pSeq k, v) ∈ W := fun k hk ↦
        hWup (Prod.mk_le_mk.mpr ⟨le_rfl, hiv⟩) (hpSeq_i k hk)
      have hQne := hQ'.nonempty_mem (hEmem m)
      obtain ⟨e, heE, heW⟩ := exists_mem_directed_forall_slice hW hQne
        (hQ'.directedOn_mem (hEmem m)) (u := v) (φ := fun k q ↦ (pSeq k, q))
        (fun _ _ _ h ↦ Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)
        (fun _ _ ↦ ⟨by rintro _ ⟨q, hq, rfl⟩; exact ⟨le_rfl, hv.1 hq⟩,
          fun _ hb ↦ ⟨(hb ⟨hQne.some, hQne.some_mem, rfl⟩).1,
            hv.2 fun q hq ↦ (hb ⟨q, hq, rfl⟩).2⟩⟩)
        hW_v
      exact ⟨e, heW, fun _ ↦ heE⟩
    · refine ⟨b, fun k hk ↦ ?_, fun h ↦ absurd h hq⟩
      rcases Nat.lt_or_eq_of_le hk with hkn | rfl
      · simp only [pSeq, Nat.ne_of_lt hkn, ↓reduceIte]
        simpa [hf0] using hfW k (Nat.lt_succ_iff.mp hkn) 0 (Nat.zero_le n)
      · simp only [pSeq, ↓reduceIte]
        simpa [hf0] using hpW 0 (Nat.zero_le n)
  let qNext : Q := Classical.choose hQstep
  have hqW : ∀ k ≤ n + 1, (pSeq k, qNext) ∈ W := (Classical.choose_spec hQstep).1
  have hqE : (∃ v : Q, IsLUB (E m) v ∧ (f i).2 ≤ v) → qNext ∈ E m :=
    (Classical.choose_spec hQstep).2
  -- Step 3: Package the updated sequence `g` and verify `ScottTestGood` at stage `n + 1`.
  let g : ℕ → P × Q := fun k ↦ if k = n + 1 then (pNext, qNext) else f k
  have hg_agree : ∀ k ≤ n, g k = f k := fun k hk ↦ by
    simp [g, Nat.ne_of_lt (Nat.lt_succ_iff.mpr hk)]
  have hg_fst : ∀ k, (g k).1 = pSeq k := fun k ↦ by
    by_cases hk : k = n + 1 <;> simp [g, pSeq, hk]
  refine ⟨g, ⟨?_, ?_, ?_⟩, hg_agree⟩
  · exact hg_agree 0 (Nat.zero_le n) ▸ hf0
  · intro k hk l hl
    rcases Nat.lt_or_eq_of_le hl with hln | rfl
    · rw [hg_agree l (Nat.lt_succ_iff.mp hln)]
      rcases Nat.lt_or_eq_of_le hk with hkn | rfl
      · rw [hg_agree k (Nat.lt_succ_iff.mp hkn)]
        exact hfW k (Nat.lt_succ_iff.mp hkn) l (Nat.lt_succ_iff.mp hln)
      · simp only [g, ↓reduceIte]
        exact hpW l (Nat.lt_succ_iff.mp hln)
    · simp only [g, ↓reduceIte]
      rw [hg_fst k]
      exact hqW k hk
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
    · have hk1 : k + 1 ≤ n := hkn
      have hik : (Nat.unpair k).1 ≤ n := (Nat.unpair_left_le k).trans hkn.le
      simpa [hg_agree (k + 1) hk1, hg_agree (Nat.unpair k).1 hik] using hfk k hkn
    · have hik_ne : (Nat.unpair k).1 ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hin)
      simp only [g, ↓reduceIte, hik_ne]
      exact ⟨hpD, hqE⟩

/-- **Miao--Xi--Li--Zhao Product Criterion**: if `P` and `Q` are partial orders admitting
countable complete Scott test families `𝒟P` and `𝒟Q`, then the Scott topology on `P × Q`
coincides with the product of the Scott topologies on `P` and `Q`. -/
theorem scott_prod_eq_of_isCompleteScottTestFamily {P Q : Type*}
    [PartialOrder P] [PartialOrder Q]
    {𝒟P : Set (Set P)} {𝒟Q : Set (Set Q)}
    (h𝒟P : 𝒟P.Countable) (h𝒟Q : 𝒟Q.Countable)
    (hP : Order.IsCompleteScottTestFamily 𝒟P)
    (hQ : Order.IsCompleteScottTestFamily 𝒟Q) :
    scott (P × Q) univ =
      @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) := by
  refine le_antisymm (scott_le_prod_scott P Q) ?_
  intro W hW
  have hWup : IsUpperSet W := by
    let _ : TopologicalSpace (P × Q) := scott (P × Q) univ
    have _ : IsScott (P × Q) univ := ⟨rfl⟩
    exact isUpperSet_of_isOpen (D := univ) hW
  rw [@isOpen_iff_forall_mem_open (P × Q)
    (@instTopologicalSpaceProd P Q (scott P univ) (scott Q univ))]
  rintro ⟨a, b⟩ habW
  -- Step 1: Adjoin `{a}` and `{b}` and enumerate the resulting countable Scott test families.
  let 𝒟P' : Set (Set P) := insert ({a} : Set P) 𝒟P
  let 𝒟Q' : Set (Set Q) := insert ({b} : Set Q) 𝒟Q
  have hP' : Order.IsCompleteScottTestFamily 𝒟P' := hP.insert_singleton a
  have hQ' : Order.IsCompleteScottTestFamily 𝒟Q' := hQ.insert_singleton b
  have : Nonempty 𝒟P' := (insert_nonempty _ _).to_subtype
  have : Countable 𝒟P' := (h𝒟P.insert _).to_subtype
  have : Nonempty 𝒟Q' := (insert_nonempty _ _).to_subtype
  have : Countable 𝒟Q' := (h𝒟Q.insert _).to_subtype
  obtain ⟨eP, heP⟩ := exists_surjective_nat 𝒟P'
  obtain ⟨eQ, heQ⟩ := exists_surjective_nat 𝒟Q'
  let D : ℕ → Set P := fun m ↦ (eP m).val
  let E : ℕ → Set Q := fun m ↦ (eQ m).val
  have hDmem : ∀ m, D m ∈ 𝒟P' := fun m ↦ (eP m).property
  have hEmem : ∀ m, E m ∈ 𝒟Q' := fun m ↦ (eQ m).property
  -- Step 2: Recursively construct sequences `(pₙ)` and `(qₙ)` with all cross-pairs in `W`.
  let build : (n : ℕ) → {f : ℕ → P × Q // ScottTestGood a b W D E n f} := fun n ↦
    Nat.rec ⟨fun _ ↦ (a, b), ⟨rfl, fun i hi j hj ↦ by
      obtain rfl := Nat.le_zero.mp hi
      obtain rfl := Nat.le_zero.mp hj
      exact habW, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩⟩
      (fun m prev ↦
        let next := scottTestStep hW hWup hP' hQ' hDmem hEmem m prev
        ⟨next.val, next.property.1⟩) n
  have hbuild_agree : ∀ {k n : ℕ}, k ≤ n → (build n).val k = (build k).val k := by
    intro k n hkn
    induction hkn with
    | refl => rfl
    | @step m hm ih =>
      exact ((scottTestStep hW hWup hP' hQ' hDmem hEmem m (build m)).property.2 k hm).trans ih
  let seq : ℕ → P × Q := fun n ↦ (build n).val n
  let p : ℕ → P := fun n ↦ (seq n).1
  let q : ℕ → Q := fun n ↦ (seq n).2
  have hp0 : p 0 = a := by simp [p, seq, build]
  have hq0 : q 0 = b := by simp [q, seq, build]
  have hpqW : ∀ i j : ℕ, (p i, q j) ∈ W := by
    intro i j
    let n := max i j
    have hin : i ≤ n := le_max_left i j
    have hjn : j ≤ n := le_max_right i j
    simpa [p, q, hbuild_agree hin, hbuild_agree hjn] using (build n).property.2.1 i hin j hjn
  have hstep_test : ∀ k : ℕ,
      ((∃ u : P, IsLUB (D (Nat.unpair k).2) u ∧ p (Nat.unpair k).1 ≤ u) →
        p (k + 1) ∈ D (Nat.unpair k).2) ∧
      ((∃ v : Q, IsLUB (E (Nat.unpair k).2) v ∧ q (Nat.unpair k).1 ≤ v) →
        q (k + 1) ∈ E (Nat.unpair k).2) := fun k ↦ by
    have hik : (Nat.unpair k).1 ≤ k + 1 := (Nat.unpair_left_le k).trans (Nat.le_succ k)
    simpa [p, q, seq, hbuild_agree hik] using (build (k + 1)).property.2.2 k (Nat.lt_succ_self k)
  -- Step 3: Form the upper sets `U = ⋃ i, ↑(p i)` and `V = ⋃ j, ↑(q j)` and verify Scott openness.
  let U : Set P := ⋃ i : ℕ, Ici (p i)
  let V : Set Q := ⋃ j : ℕ, Ici (q j)
  have hUup : IsUpperSet U := isUpperSet_iUnion fun _ ↦ IsUpperSet.Ici _
  have hVup : IsUpperSet V := isUpperSet_iUnion fun _ ↦ IsUpperSet.Ici _
  have hUopen : IsOpen[scott P univ] U := by
    refine (hP'.isOpen_iff_of_isUpperSet hUup).mpr fun S hS u hu huU ↦ ?_
    obtain ⟨m, hm⟩ := heP ⟨S, hS⟩
    have hDm : D m = S := congrArg Subtype.val hm
    obtain ⟨i, hpiu⟩ := mem_iUnion.mp huU
    have hk_test := (hstep_test (Nat.pair i m)).1
    rw [Nat.unpair_pair] at hk_test
    exact ⟨p (Nat.pair i m + 1), hDm ▸ hk_test ⟨u, hDm ▸ hu, hpiu⟩,
      mem_iUnion.mpr ⟨Nat.pair i m + 1, le_rfl⟩⟩
  have hVopen : IsOpen[scott Q univ] V := by
    refine (hQ'.isOpen_iff_of_isUpperSet hVup).mpr fun T hT v hv hvV ↦ ?_
    obtain ⟨m, hm⟩ := heQ ⟨T, hT⟩
    have hEm : E m = T := congrArg Subtype.val hm
    obtain ⟨j, hqjv⟩ := mem_iUnion.mp hvV
    have hk_test := (hstep_test (Nat.pair j m)).2
    rw [Nat.unpair_pair] at hk_test
    exact ⟨q (Nat.pair j m + 1), hEm ▸ hk_test ⟨v, hEm ▸ hv, hqjv⟩,
      mem_iUnion.mpr ⟨Nat.pair j m + 1, le_rfl⟩⟩
  refine ⟨U ×ˢ V, ?_, @IsOpen.prod P Q (scott P univ) (scott Q univ) U V hUopen hVopen,
    ⟨mem_iUnion.mpr ⟨0, hp0.le⟩, mem_iUnion.mpr ⟨0, hq0.le⟩⟩⟩
  rintro ⟨x, y⟩ ⟨hxU, hyV⟩
  obtain ⟨i, hpix⟩ := mem_iUnion.mp hxU
  obtain ⟨j, hqjy⟩ := mem_iUnion.mp hyV
  exact hWup (Prod.mk_le_mk.mpr ⟨hpix, hqjy⟩) (hpqW i j)

end IsScott

end Topology
