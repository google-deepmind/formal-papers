/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.OrderComplexNerve
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere

import PaperLib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Crosscut Complexes, Quillen's Order Homomorphism Lemma, and Björner's Crosscut Theorem

This module develops the topological theory of crosscut complexes for finite bounded lattices and
proves Quillen's Order Homomorphism Lemma together with Björner's Crosscut Theorem in Lean with
standard axioms:

1. **Atoms and crosscut complexes** (`Order.atomsFinset'`, `Order.crosscutComplex`,
   `Order.IsCrosscutSimplicial`): the finite set of atoms of a finite partial order with bottom,
   the abstract simplicial complex `Order.crosscutComplex L` on proper atoms
   `{a : L // ⊥ ⋖ a ∧ a ≠ ⊤}` whose faces are nonempty subsets with join strictly below `⊤`, and
   the interval-wise crosscut-simplicial property `Order.IsCrosscutSimplicial`.
2. **Cone contractions and Quillen's Order Homomorphism Lemma**:
   - Every preordered type with a bottom element has a contractible order complex
     (`Order.contractible_realization_orderComplex`), explicitly contracted onto `⊥` via
     `Order.orderComplexContraction`.
   - Pointwise comparable monotone maps `f ≤ g` between partially ordered types induce homotopic
     continuous maps between the geometric realizations of their order complexes
     (`Order.homotopic_realizationMap_orderComplexMap`).
3. **Rota's and Björner's Crosscut Theorems**:
   - For any finite bounded lattice `L`, the realization of `orderComplex (Set.Ioo (⊥ : L) ⊤)` is
     homotopy equivalent to the realization of `crosscutComplex L`
     (`Order.orderComplexIooHomotopyEquivCrosscut`).
   - If `L` is crosscut simplicial, then the realization of `orderComplex (Set.Ioo u v)` for
     every interval `u ≤ v` (and in particular for `(⊥, ⊤)`) is either contractible or homotopy
     equivalent to a sphere
     (`Order.IsCrosscutSimplicial.orderComplex_contractible_or_homotopyEquiv_sphere`,
     `Order.IsCrosscutSimplicial.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere`).
4. **Concrete lattice examples**:
   - `Fin 3` is crosscut simplicial with contractible proper open interval `(⊥, ⊤)`.
   - `Bool × Bool` is crosscut simplicial with non-contractible `(⊥, ⊤)` homotopy equivalent to
     `S⁰`.
   - `Order.NonCrosscutSix` is a 6-element bounded lattice that is not crosscut simplicial.

## Main declarations

- `Order.atomsFinset'`, `Order.atomsFinset_def'`, `Order.mem_atomsFinset'`,
  `Order.mem_atomsFinset_iff_isAtom`
- `Order.crosscutComplex`, `Order.crosscutComplex_def`, `Order.mem_crosscutComplex`,
  `Order.properAtomEquivAtom`
- `Order.IsCrosscutSimplicial`, `Order.isCrosscutSimplicial_def`, `Order.isCrosscutSimplicial_iff`,
  `Order.isCrosscutSimplicial_iff_atoms`, `Order.IsCrosscutSimplicial.Icc`,
  `Order.IsCrosscutSimplicial.atoms_sup_ne_top`
- `Order.isCone_orderComplex_bot`, `Order.orderComplexContraction`,
  `Order.contractible_realization_orderComplex`
- `Order.orderIsoOrderComplexHomeomorph`, `Order.orderIsoOrderComplexHomeomorph_apply`,
  `Order.homotopic_realizationMap_orderComplexMap`
- `Order.orderComplexIooHomotopyEquivCrosscut`
- `Order.IsCrosscutSimplicial.contractible_of_sup_ne_top`,
  `Order.IsCrosscutSimplicial.homotopyEquiv_sphere_of_sup_eq_top`,
  `Order.IsCrosscutSimplicial.homeomorph_sphere_zero_of_isEmpty`,
  `Order.IsCrosscutSimplicial.orderComplex_dichotomy`,
  `Order.IsCrosscutSimplicial.orderComplex_contractible_or_homotopyEquiv_sphere`,
  `Order.IsCrosscutSimplicial.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere`
- `Order.isCrosscutSimplicial_fin_three`, `Order.contractible_orderComplex_Ioo_fin_three`,
  `Order.isCrosscutSimplicial_bool_prod_bool`,
  `Order.not_contractible_and_homotopyEquiv_sphere_bool_prod_bool`,
  `Order.NonCrosscutSix`, `Order.not_isCrosscutSimplicial_nonCrosscutSix`

## Source correspondence

- G.-C. Rota, *On the foundations of combinatorial theory I: Theory of Möbius functions*,
  Z. Wahrsch. Verw. Gebiete 2 (1964), 340–368 (Crosscut Theorem).
- D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*,
  Adv. Math. 28 (1978), 101–128 (Order Homomorphism Lemma, Proposition 1.3).
- A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc.
  260 (1980), 159–183; and *Topological methods*, Handbook of Combinatorics, Vol. 2 (1995),
  Theorem 10.8 (Crosscut Theorem).
- T. McConville, *Crosscut-simplicial lattices*, Order 34 (2017), 465–477.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

universe u v

namespace Order

/-! ### 1. Atoms and the Crosscut Complex -/

section CrosscutComplex

/-- The finite set of atoms of a finite partial order with bottom, i.e., elements covering `⊥`. -/
noncomputable def atomsFinset' (L : Type*) [PartialOrder L] [OrderBot L] [Finite L] : Finset L :=
  let _ : Fintype L := Fintype.ofFinite L
  let _ : DecidablePred (fun a : L ↦ ⊥ ⋖ a) := Classical.decPred _
  Finset.univ.filter (fun a : L ↦ ⊥ ⋖ a)

/-- Unfolding lemma for `Order.atomsFinset'`. -/
theorem atomsFinset_def' (L : Type*) [PartialOrder L] [OrderBot L] [Finite L] :
    atomsFinset' L =
      let _ : Fintype L := Fintype.ofFinite L
      let _ : DecidablePred (fun a : L ↦ ⊥ ⋖ a) := Classical.decPred _
      Finset.univ.filter (fun a : L ↦ ⊥ ⋖ a) := rfl

/-- An element `a : L` belongs to `atomsFinset' L` if and only if `⊥ ⋖ a`. -/
@[simp, grind =]
theorem mem_atomsFinset' {L : Type*} [PartialOrder L] [OrderBot L] [Finite L] {a : L} :
    a ∈ atomsFinset' L ↔ ⊥ ⋖ a := by
  rw [atomsFinset_def']
  simp

/-- Membership in `atomsFinset' L` is equivalent to `IsAtom a`. -/
theorem mem_atomsFinset_iff_isAtom {L : Type*} [PartialOrder L] [OrderBot L] [Finite L] {a : L} :
    a ∈ atomsFinset' L ↔ IsAtom a :=
  mem_atomsFinset'.trans bot_covBy_iff

/-- The crosscut complex of a bounded lattice `L`: its vertices are proper atoms
`{a : L // ⊥ ⋖ a ∧ a ≠ ⊤}`, and its faces are the nonempty finite sets of proper atoms whose
join in `L` is strictly below `⊤`. -/
noncomputable def crosscutComplex (L : Type*) [Lattice L] [BoundedOrder L] :
    AbstractSimplicialComplex {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} where
  faces := {s | s.Nonempty ∧ s.sup (fun a ↦ (a : L)) ≠ ⊤}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht ↦ ⟨ht, ?_⟩⟩
    have hle : t.sup (fun a ↦ (a : L)) ≤ s.sup (fun a ↦ (a : L)) := Finset.sup_mono hts
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hs.2)).ne
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simpa using v.property.2⟩

/-- Unfolding lemma for `Order.crosscutComplex`. -/
theorem crosscutComplex_def (L : Type*) [Lattice L] [BoundedOrder L] :
    (crosscutComplex L).faces =
      {s : Finset {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} | s.Nonempty ∧ s.sup (fun a ↦ (a : L)) ≠ ⊤} :=
  rfl

/-- A finite set of proper atoms is a face of `crosscutComplex L` if and only if it is nonempty and
its join in `L` is not `⊤`. -/
@[simp, grind =]
theorem mem_crosscutComplex {L : Type*} [Lattice L] [BoundedOrder L]
    {s : Finset {a : L // ⊥ ⋖ a ∧ a ≠ ⊤}} :
    s ∈ crosscutComplex L ↔ s.Nonempty ∧ s.sup (fun a ↦ (a : L)) ≠ ⊤ :=
  Iff.rfl

/-- When `¬ (⊥ ⋖ (⊤ : L))`, every atom of `L` is proper (`a ≠ ⊤`), giving a canonical bijection
between `{a : L // ⊥ ⋖ a ∧ a ≠ ⊤}` and `{a : L // ⊥ ⋖ a}`. -/
def properAtomEquivAtom {L : Type*} [PartialOrder L] [BoundedOrder L] (h : ¬ ⊥ ⋖ (⊤ : L)) :
    {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} ≃ {a : L // ⊥ ⋖ a} where
  toFun a := ⟨a.val, a.property.1⟩
  invFun a := ⟨a.val, a.property, fun htop ↦ h (htop ▸ a.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite lattice `L` is **crosscut simplicial** if for every closed interval
`[u, v]` (`u ≤ v`), every nonempty proper subset of the proper atoms of `[u, v]` belongs to
`crosscutComplex (Set.Icc u v)`. -/
def IsCrosscutSimplicial (L : Type*) [Lattice L] [Finite L] : Prop :=
  ∀ (u v : L) [Fact (u ≤ v)] (s : Finset {a : Set.Icc u v // ⊥ ⋖ a ∧ a ≠ ⊤}),
    s.Nonempty → s ≠ @Finset.univ _ (Fintype.ofFinite _) → s ∈ crosscutComplex (Set.Icc u v)

/-- Unfolding lemma for `Order.IsCrosscutSimplicial`. -/
theorem isCrosscutSimplicial_def (L : Type*) [Lattice L] [Finite L] :
    IsCrosscutSimplicial L ↔
      ∀ (u v : L) [Fact (u ≤ v)] (s : Finset {a : Set.Icc u v // ⊥ ⋖ a ∧ a ≠ ⊤}),
        s.Nonempty → s ≠ @Finset.univ _ (Fintype.ofFinite _) → s ∈ crosscutComplex (Set.Icc u v) :=
  Iff.rfl

private lemma eq_top_of_covBy_top {M : Type*} [PartialOrder M] [BoundedOrder M]
    (hcov : (⊥ : M) ⋖ ⊤) {a : M} (ha : ⊥ ⋖ a) : a = ⊤ := by
  by_contra hne
  exact hcov.2 ha.lt (lt_top_iff_ne_top.mpr hne)

/-- Instance-free characterization of `IsCrosscutSimplicial L` in terms of all atoms `⊥ ⋖ a` of
closed intervals `[u, v]`: every nonempty proper subset of atoms has join strictly below `⊤`. -/
theorem isCrosscutSimplicial_iff (L : Type*) [Lattice L] [Finite L] :
    IsCrosscutSimplicial L ↔
      ∀ (u v : L) [Fact (u ≤ v)] (s : Finset {a : Set.Icc u v // ⊥ ⋖ a}),
        s.Nonempty →
        (∃ a : Set.Icc u v, ⊥ ⋖ a ∧ ∀ b ∈ s, (b : Set.Icc u v) ≠ a) →
        s.sup (fun a ↦ (a : Set.Icc u v)) ≠ ⊤ := by
  classical
  rw [isCrosscutSimplicial_def]
  refine forall₃_congr fun u v _ ↦ ?_
  by_cases hcov : (⊥ : Set.Icc u v) ⋖ ⊤
  · constructor
    · intro _ s hs ⟨a, ha, hnot⟩
      obtain ⟨b, hb⟩ := hs
      exact absurd ((eq_top_of_covBy_top hcov b.property).trans (eq_top_of_covBy_top hcov ha).symm)
        (hnot b hb)
    · intro _ s hs _
      obtain ⟨a, ha⟩ := hs
      exact absurd (eq_top_of_covBy_top hcov a.property.1) a.property.2
  · let e := properAtomEquivAtom hcov
    constructor
    · intro h s hs ⟨a, ha, hnot⟩
      let _ : Fintype {x : Set.Icc u v // ⊥ ⋖ x ∧ x ≠ ⊤} := Fintype.ofFinite _
      let s' : Finset {x : Set.Icc u v // ⊥ ⋖ x ∧ x ≠ ⊤} := s.map e.symm.toEmbedding
      have hs'ne : s'.Nonempty := hs.map
      have hs'univ : s' ≠ Finset.univ := by
        intro huniv
        have hmem : e.symm ⟨a, ha⟩ ∈ s' := huniv.symm ▸ Finset.mem_univ _
        obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hmem
        exact hnot b hb (congrArg Subtype.val (e.symm.injective hba))
      have hmem := (mem_crosscutComplex.mp (h s' hs'ne hs'univ)).2
      have hsup : s'.sup (fun x ↦ (x : Set.Icc u v)) = s.sup (fun x ↦ (x : Set.Icc u v)) := by
        rw [Finset.sup_map]
        exact Finset.sup_congr rfl fun _ _ ↦ rfl
      exact hsup ▸ hmem
    · intro h s hs huniv
      rw [mem_crosscutComplex]
      refine ⟨hs, ?_⟩
      rw [ne_eq, @Finset.eq_univ_iff_forall _ (Fintype.ofFinite _), not_forall] at huniv
      obtain ⟨a, ha⟩ := huniv
      let s' : Finset {x : Set.Icc u v // ⊥ ⋖ x} := s.map e.toEmbedding
      have hmem := h s' hs.map ⟨a.val, a.property.1, fun b hb hba ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
        have hx_eq : x = a := Subtype.ext hba
        exact ha (hx_eq ▸ hx)⟩
      have hsup : s'.sup (fun x ↦ (x : Set.Icc u v)) = s.sup (fun x ↦ (x : Set.Icc u v)) := by
        rw [Finset.sup_map]
        exact Finset.sup_congr rfl fun _ _ ↦ rfl
      exact hsup ▸ hmem

/-- Characterization of `IsCrosscutSimplicial L` in terms of `s ≠ Finset.univ` over all atoms
`{a : Set.Icc u v // ⊥ ⋖ a}` of closed intervals `[u, v]`. -/
theorem isCrosscutSimplicial_iff_atoms (L : Type*) [Lattice L] [Finite L] :
    IsCrosscutSimplicial L ↔
      ∀ (u v : L) [Fact (u ≤ v)] (s : Finset {a : Set.Icc u v // ⊥ ⋖ a}),
        s.Nonempty → s ≠ @Finset.univ _ (Fintype.ofFinite _) →
        s.sup (fun a ↦ (a : Set.Icc u v)) ≠ ⊤ := by
  rw [isCrosscutSimplicial_iff]
  refine forall₃_congr fun u v _ ↦ forall₂_congr fun s _ ↦ imp_congr_left ?_
  rw [ne_eq, @Finset.eq_univ_iff_forall _ (Fintype.ofFinite _), not_forall]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hnot⟩
    exact ⟨⟨a, ha⟩, fun hmem ↦ hnot ⟨a, ha⟩ hmem rfl⟩
  · rintro ⟨⟨a, ha⟩, hnot⟩
    exact ⟨a, ha, fun b hb hba ↦ by
      have hb_eq : b = ⟨a, ha⟩ := Subtype.ext hba
      exact hnot (hb_eq ▸ hb)⟩

end CrosscutComplex

/-! ### 2. Cone Contractions and Quillen's Order Homomorphism Lemma -/

section QuillenHomotopy

/-- For any preordered type `L` with a bottom element `⊥`, `orderComplex L` is a cone with apex
`⊥`. -/
theorem isCone_orderComplex_bot (L : Type*) [Preorder L] [OrderBot L] [DecidableEq L] :
    PreAbstractSimplicialComplex.IsCone (orderComplex L).toPreAbstractSimplicialComplex ⊥ where
  apex_mem := (orderComplex L).singleton_mem ⊥
  insert_mem σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff] at hσ ⊢
    refine ⟨Finset.insert_nonempty ⊥ σ, ?_⟩
    rw [Finset.coe_insert]
    exact hσ.2.insert fun x _ _ ↦ Or.inl bot_le

/-- Explicit straight-line homotopy contracting `Realization (orderComplex L)` onto `vertex _ ⊥`
relative to `{vertex _ ⊥}` for any preordered type `L` with a bottom element `⊥`. -/
noncomputable def orderComplexContraction (L : Type*) [Preorder L] [OrderBot L]
    [DecidableEq L] :
    (ContinuousMap.id (Realization (orderComplex L))).HomotopyRel
      (ContinuousMap.const _ (vertex (orderComplex L) ⊥))
      {vertex (orderComplex L) ⊥} :=
  coneContraction (isCone_orderComplex_bot L)

/-- For any preordered type `L` with a bottom element `⊥`, the geometric realization of
`orderComplex L` is contractible. -/
theorem contractible_realization_orderComplex (L : Type*) [Preorder L] [OrderBot L] :
    ContractibleSpace (Realization (orderComplex L)) := by
  classical
  exact contractibleSpace_realization_of_isCone (isCone_orderComplex_bot L)

/-- An order isomorphism `e : P ≃o Q` induces a canonical homeomorphism between the geometric
realizations of `orderComplex P` and `orderComplex Q`. -/
noncomputable def orderIsoOrderComplexHomeomorph {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q] (e : P ≃o Q) :
    Realization (orderComplex P) ≃ₜ Realization (orderComplex Q) :=
  (orderComplexMap (⟨e, e.monotone⟩ : P →o Q)).realizationHomeomorph
    (orderComplexMap (⟨e.symm, e.symm.monotone⟩ : Q →o P))
    (by
      rw [← orderComplexMap_comp, ← orderComplexMap_id]
      congr 1
      ext x
      exact e.symm_apply_apply x)
    (by
      rw [← orderComplexMap_comp, ← orderComplexMap_id]
      congr 1
      ext x
      exact e.apply_symm_apply x)

/-- Evaluation of `orderIsoOrderComplexHomeomorph` agrees with `orderComplexMap`. -/
@[simp]
theorem orderIsoOrderComplexHomeomorph_apply {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q] (e : P ≃o Q)
    (x : Realization (orderComplex P)) :
    orderIsoOrderComplexHomeomorph e x =
      (orderComplexMap (⟨e, e.monotone⟩ : P →o Q)).realizationMap x :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply _ _ _ _ x

private lemma homotopic_realizationMap_orderComplexMap_same
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {f g : P →o Q} (hfg : ∀ x, f x ≤ g x) :
    ContinuousMap.Homotopic
      (orderComplexMap f).realizationMap
      (orderComplexMap g).realizationMap := by
  have hnerve : ContinuousMap.Homotopic
      (SSet.toTop.map (CategoryTheory.nerveMap f.monotone.functor)).hom
      (SSet.toTop.map (CategoryTheory.nerveMap g.monotone.functor)).hom :=
    ⟨(CategoryTheory.nerve.homotopyOfLE hfg).toTop⟩
  let eP := CategoryTheory.nerve.toTopOrderComplexHomeomorph P
  let eQ := CategoryTheory.nerve.toTopOrderComplexHomeomorph Q
  have hfEq : (orderComplexMap f).realizationMap =
      (ContinuousMap.ofClass eQ).comp
        ((SSet.toTop.map (CategoryTheory.nerveMap f.monotone.functor)).hom.comp
          (ContinuousMap.ofClass eP.symm)) := by
    ext1 z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
    rw [CategoryTheory.nerve.toTopOrderComplexHomeomorph_naturality f, eP.apply_symm_apply]
  have hgEq : (orderComplexMap g).realizationMap =
      (ContinuousMap.ofClass eQ).comp
        ((SSet.toTop.map (CategoryTheory.nerveMap g.monotone.functor)).hom.comp
          (ContinuousMap.ofClass eP.symm)) := by
    ext1 z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
    rw [CategoryTheory.nerve.toTopOrderComplexHomeomorph_naturality g, eP.apply_symm_apply]
  rw [hfEq, hgEq]
  exact (ContinuousMap.Homotopic.refl _).comp (hnerve.comp (ContinuousMap.Homotopic.refl _))

/-- **Quillen's Order Homomorphism Lemma**: if two monotone maps `f g : P →o Q` between partially
ordered types satisfy `∀ x, f x ≤ g x`, then the induced continuous maps between the geometric
realizations of their order complexes are homotopic. -/
theorem homotopic_realizationMap_orderComplexMap
    {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {f g : P →o Q} (hfg : ∀ x, f x ≤ g x) :
    ContinuousMap.Homotopic
      (orderComplexMap f).realizationMap
      (orderComplexMap g).realizationMap := by
  classical
  let eP : ULift.{v} P ≃o P :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let eQ : ULift.{u} Q ≃o Q :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let f' : ULift.{v} P →o ULift.{u} Q :=
    ((⟨eQ.symm, eQ.symm.monotone⟩ : Q →o ULift.{u} Q).comp f).comp
      (⟨eP, eP.monotone⟩ : ULift.{v} P →o P)
  let g' : ULift.{v} P →o ULift.{u} Q :=
    ((⟨eQ.symm, eQ.symm.monotone⟩ : Q →o ULift.{u} Q).comp g).comp
      (⟨eP, eP.monotone⟩ : ULift.{v} P →o P)
  have hsame := homotopic_realizationMap_orderComplexMap_same
    (P := ULift.{v} P) (Q := ULift.{u} Q) (f := f') (g := g')
    fun x ↦ eQ.symm.monotone (hfg (eP x))
  let hP := orderIsoOrderComplexHomeomorph eP
  let hQ := orderIsoOrderComplexHomeomorph eQ
  have hfEq : (orderComplexMap f).realizationMap =
      (ContinuousMap.ofClass hQ).comp
        ((orderComplexMap f').realizationMap.comp (ContinuousMap.ofClass hP.symm)) := by
    ext1 z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, hQ, hP,
      orderIsoOrderComplexHomeomorph,
      PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_symm_apply]
    simp only [← ContinuousMap.comp_apply,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
    congr 2
  have hgEq : (orderComplexMap g).realizationMap =
      (ContinuousMap.ofClass hQ).comp
        ((orderComplexMap g').realizationMap.comp (ContinuousMap.ofClass hP.symm)) := by
    ext1 z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, hQ, hP,
      orderIsoOrderComplexHomeomorph,
      PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_symm_apply]
    simp only [← ContinuousMap.comp_apply,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
    congr 2
  rw [hfEq, hgEq]
  exact (ContinuousMap.Homotopic.refl _).comp (hsame.comp (ContinuousMap.Homotopic.refl _))

end QuillenHomotopy

/-! ### 3. Rota's Crosscut Homotopy Equivalence -/

section RotaCrosscut

private noncomputable def IooAtomFilter (L : Type*) [Lattice L] [BoundedOrder L] [Finite L]
    (x : L) : Finset {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} := by
  classical
  let _ : Fintype {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} := Fintype.ofFinite _
  exact Finset.univ.filter (fun a : {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} ↦ (a : L) ≤ x)

private lemma mem_IooAtomFilter_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {x : L} {a : {a : L // ⊥ ⋖ a ∧ a ≠ ⊤}} :
    a ∈ IooAtomFilter L x ↔ (a : L) ≤ x := by
  classical
  simp [IooAtomFilter]

private noncomputable def IooToCrosscutFace (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] :
    Set.Ioo (⊥ : L) ⊤ →o Face (crosscutComplex L) where
  toFun x :=
    ⟨IooAtomFilter L x.val, by
      rw [mem_crosscutComplex]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha, hax⟩ :=
          (IsAtomic.eq_bot_or_exists_atom_le x.val).resolve_left (ne_of_gt x.property.1)
        exact ⟨⟨a, ha.bot_covBy, ne_of_lt (lt_of_le_of_lt hax x.property.2)⟩,
          mem_IooAtomFilter_iff.mpr hax⟩
      · have hle : (IooAtomFilter L x.val).sup (fun a ↦ (a : L)) ≤ x.val :=
          Finset.sup_le fun a ha ↦ mem_IooAtomFilter_iff.mp ha
        exact (lt_of_le_of_lt hle x.property.2).ne⟩
  monotone' _ _ hxy a ha :=
    mem_IooAtomFilter_iff.mpr ((mem_IooAtomFilter_iff.mp ha).trans hxy)

private noncomputable def crosscutFaceToIoo (L : Type*) [Lattice L] [BoundedOrder L] :
    Face (crosscutComplex L) →o Set.Ioo (⊥ : L) ⊤ where
  toFun σ :=
    ⟨σ.val.sup (fun a ↦ (a : L)), by
      obtain ⟨a, ha⟩ := (mem_crosscutComplex.mp σ.property).1
      exact ⟨lt_of_lt_of_le a.property.1.lt (Finset.le_sup ha),
        lt_top_iff_ne_top.mpr (mem_crosscutComplex.mp σ.property).2⟩⟩
  monotone' _ _ hστ := Finset.sup_mono hστ

private lemma crosscutFaceToIoo_IooToCrosscutFace_le
    (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] (x : Set.Ioo (⊥ : L) ⊤) :
    crosscutFaceToIoo L (IooToCrosscutFace L x) ≤ x :=
  Finset.sup_le fun _ ha ↦ mem_IooAtomFilter_iff.mp ha

private lemma le_IooToCrosscutFace_crosscutFaceToIoo
    (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] (σ : Face (crosscutComplex L)) :
    σ ≤ IooToCrosscutFace L (crosscutFaceToIoo L σ) :=
  fun _ ha ↦ mem_IooAtomFilter_iff.mpr (Finset.le_sup ha)

/-- **Rota's Crosscut Theorem**: for any finite bounded lattice `L`, the geometric realization of
the order complex of the open interval `(⊥, ⊤)` is homotopy equivalent to the geometric
realization of the crosscut complex `Order.crosscutComplex L`. -/
@[no_expose]
noncomputable def orderComplexIooHomotopyEquivCrosscut
    (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] :
    Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₕ Realization (crosscutComplex L) := by
  classical
  let f := IooToCrosscutFace L
  let g := crosscutFaceToIoo L
  let F := (orderComplexMap f).realizationMap
  let G := (orderComplexMap g).realizationMap
  have hGF : ContinuousMap.Homotopic (G.comp F) (ContinuousMap.id _) := by
    have hcomp : G.comp F = (orderComplexMap (g.comp f)).realizationMap := by
      rw [orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
    have hid : (ContinuousMap.id (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)))) =
        (orderComplexMap OrderHom.id).realizationMap := by
      rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
    rw [hcomp, hid]
    exact homotopic_realizationMap_orderComplexMap (crosscutFaceToIoo_IooToCrosscutFace_le L)
  have hFG : ContinuousMap.Homotopic (F.comp G) (ContinuousMap.id _) := by
    have hcomp : F.comp G = (orderComplexMap (f.comp g)).realizationMap := by
      rw [orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
    have hid : (ContinuousMap.id (Realization (orderComplex (Face (crosscutComplex L))))) =
        (orderComplexMap OrderHom.id).realizationMap := by
      rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
    rw [hcomp, hid]
    exact (homotopic_realizationMap_orderComplexMap
      (le_IooToCrosscutFace_crosscutFaceToIoo L)).symm
  exact ContinuousMap.HomotopyEquiv.trans
    ⟨F, G, hGF, hFG⟩
    (barycentricSubdivisionRealizationHomeomorph (crosscutComplex L)).toHomotopyEquiv

end RotaCrosscut

/-! ### 4. Björner's Crosscut Theorem -/

section BjornerCrosscut

private def IccIccOrderIso {L : Type*} [Preorder L] {u v : L} (x y : Set.Icc u v) :
    Set.Icc x y ≃o Set.Icc x.val y.val where
  toFun z := ⟨z.val.val, z.property.1, z.property.2⟩
  invFun z := ⟨⟨z.val, x.property.1.trans z.property.1, z.property.2.trans y.property.2⟩,
      z.property.1, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def IccBotTopOrderIso (L : Type*) [Preorder L] [BoundedOrder L] :
    Set.Icc (⊥ : L) ⊤ ≃o L where
  toFun x := x.val
  invFun x := ⟨x, bot_le, le_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def IooOrderIsoIooIcc {L : Type*} [PartialOrder L] {u v : L} [Fact (u ≤ v)] :
    Set.Ioo u v ≃o Set.Ioo (⊥ : Set.Icc u v) ⊤ where
  toFun z := ⟨⟨z.val, z.property.1.le, z.property.2.le⟩, z.property.1, z.property.2⟩
  invFun w := ⟨w.val.val, w.property.1, w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma orderIso_finset_sup {A B ι : Type*} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] (e : A ≃o B) (s : Finset ι) (f : ι → A) :
    e (s.sup f) = s.sup (fun i ↦ e (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e.map_bot]
  | insert i s _ ih => simp [e.map_sup, ih]

private lemma orderIso_covBy {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) {x y : A} (hxy : x ⋖ y) : e x ⋖ e y := by
  refine ⟨e.lt_iff_lt.mpr hxy.lt, fun z h1 h2 ↦ ?_⟩
  rw [← e.apply_symm_apply z] at h1 h2
  exact hxy.2 (e.lt_iff_lt.mp h1) (e.lt_iff_lt.mp h2)

private lemma orderIso_atoms_crosscut {A B : Type*} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] (e : A ≃o B)
    (hB : ∀ s : Finset {b : B // ⊥ ⋖ b}, s.Nonempty →
      (∃ b : B, ⊥ ⋖ b ∧ ∀ y ∈ s, (y : B) ≠ b) → s.sup (fun b ↦ (b : B)) ≠ ⊤) :
    ∀ s : Finset {a : A // ⊥ ⋖ a}, s.Nonempty →
      (∃ a : A, ⊥ ⋖ a ∧ ∀ x ∈ s, (x : A) ≠ a) → s.sup (fun a ↦ (a : A)) ≠ ⊤ := by
  classical
  intro s hs ⟨a, ha, hnot⟩
  let f : {a : A // ⊥ ⋖ a} ↪ {b : B // ⊥ ⋖ b} :=
    { toFun := fun x ↦ ⟨e x.val, e.map_bot ▸ orderIso_covBy e x.property⟩
      inj' := fun _ _ hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)) }
  have hmem := hB (s.map f) hs.map ⟨e a, e.map_bot ▸ orderIso_covBy e ha, by
    intro y hy heq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hnot x hx (e.injective heq)⟩
  intro htop
  apply hmem
  have hsup : (s.map f).sup (fun b ↦ (b : B)) = e (s.sup (fun a ↦ (a : A))) := by
    rw [orderIso_finset_sup e s (fun a ↦ (a : A)), Finset.sup_map]
    exact Finset.sup_congr rfl fun _ _ ↦ rfl
  rw [hsup, htop, e.map_top]

/-- Every closed interval `[u, v]` in a finite crosscut-simplicial lattice is
itself crosscut simplicial. -/
theorem IsCrosscutSimplicial.Icc {L : Type*} [Lattice L] [Finite L]
    (hL : IsCrosscutSimplicial L) {u v : L} :
    IsCrosscutSimplicial (Set.Icc u v) := by
  rw [isCrosscutSimplicial_iff] at hL ⊢
  intro x y hxy
  exact orderIso_atoms_crosscut (IccIccOrderIso x y) (@hL x.val y.val ⟨hxy.out⟩)

/-- If the join of all proper atoms of a finite bounded lattice `L` is strictly below `⊤` (and
at least one proper atom exists), then `Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))` is
contractible. -/
theorem IsCrosscutSimplicial.contractible_of_sup_ne_top
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hne : Nonempty {a : L // ⊥ ⋖ a ∧ a ≠ ⊤})
    (hsup : (@Finset.univ {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} (Fintype.ofFinite _)).sup
      (fun a ↦ (a : L)) ≠ ⊤) :
    ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))) := by
  classical
  obtain ⟨v₀⟩ := hne
  have hcone : PreAbstractSimplicialComplex.IsCone
      (crosscutComplex L).toPreAbstractSimplicialComplex v₀ := by
    refine ⟨(crosscutComplex L).singleton_mem v₀, fun σ hσ ↦ ?_⟩
    rw [mem_toPreAbstractSimplicialComplex, mem_crosscutComplex] at hσ ⊢
    refine ⟨Finset.insert_nonempty v₀ σ, ?_⟩
    have hle : (insert v₀ σ).sup (fun a ↦ (a : L)) ≤
        (@Finset.univ {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} (Fintype.ofFinite _)).sup (fun a ↦ (a : L)) :=
      Finset.sup_mono (fun x _ ↦ @Finset.mem_univ _ (Fintype.ofFinite _) x)
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsup)).ne
  have hc : ContractibleSpace (Realization (crosscutComplex L)) :=
    contractibleSpace_realization_of_isCone hcone
  exact (orderComplexIooHomotopyEquivCrosscut L).contractibleSpace

/-- When a finite bounded lattice `L` has no proper atoms (i.e., `⊥ = ⊤` or `⊥ ⋖ ⊤`), the
realization of `orderComplex (Set.Ioo (⊥ : L) ⊤)` is homeomorphic to the empty `(-1)`-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`. -/
theorem IsCrosscutSimplicial.homeomorph_sphere_zero_of_isEmpty
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hemp : IsEmpty {a : L // ⊥ ⋖ a ∧ a ≠ ⊤}) :
    Nonempty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  have hIoo : IsEmpty (Set.Ioo (⊥ : L) ⊤) := ⟨fun x ↦ by
    obtain ⟨a, ha, hax⟩ :=
        (IsAtomic.eq_bot_or_exists_atom_le x.val).resolve_left (ne_of_gt x.property.1)
    exact hemp.false ⟨a, ha.bot_covBy, ne_of_lt (lt_of_le_of_lt hax x.property.2)⟩⟩
  have hReal : IsEmpty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))) := ⟨fun x ↦ by
    have hmem := x.property
    rw [mem_realization_iff] at hmem
    obtain ⟨σ, hσ, _⟩ := hmem
    obtain ⟨v, _⟩ := ((orderComplex (Set.Ioo (⊥ : L) ⊤)).isRelLowerSet_faces hσ).1
    exact hIoo.false v⟩
  have hSph : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun p ↦ by
    have hp : dist p.val (0 : EuclideanSpace ℝ (Fin 0)) = 1 := Metric.mem_sphere.mp p.property
    have hp0 : p.val = 0 := by ext i; exact Fin.elim0 i
    rw [hp0, dist_self] at hp
    exact zero_ne_one hp⟩
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩

/-- In any finite crosscut-simplicial bounded lattice `L`, every nonempty proper subset of atoms
`{a : L // ⊥ ⋖ a}` has join strictly below `⊤`. -/
theorem IsCrosscutSimplicial.atoms_sup_ne_top
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (hL : IsCrosscutSimplicial L)
    (s : Finset {a : L // ⊥ ⋖ a}) (hs : s.Nonempty)
    (ha : ∃ a : L, ⊥ ⋖ a ∧ ∀ b ∈ s, (b : L) ≠ a) :
    s.sup (fun a ↦ (a : L)) ≠ ⊤ := by
  let _ : Fact ((⊥ : L) ≤ ⊤) := ⟨bot_le⟩
  exact orderIso_atoms_crosscut (IccBotTopOrderIso L).symm
    ((isCrosscutSimplicial_iff L).mp hL ⊥ ⊤) s hs ha

private lemma crosscutComplex_iff_of_isCrosscutSimplicial
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsCrosscutSimplicial L)
    (hsup : (@Finset.univ {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} (Fintype.ofFinite _)).sup
      (fun a ↦ (a : L)) = ⊤) :
    ∀ s : Finset {a : L // ⊥ ⋖ a ∧ a ≠ ⊤},
      s ∈ crosscutComplex L ↔ s.Nonempty ∧ s ⊂ @Finset.univ _ (Fintype.ofFinite _) := by
  classical
  let _ : Fintype {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} := Fintype.ofFinite _
  intro s
  rw [mem_crosscutComplex, Finset.ssubset_univ_iff]
  refine and_congr_right fun hs ↦ ⟨fun hne huniv ↦ hne (huniv ▸ hsup), fun huniv ↦ ?_⟩
  rw [ne_eq, Finset.eq_univ_iff_forall, not_forall] at huniv
  obtain ⟨a, ha⟩ := huniv
  let f : {x : L // ⊥ ⋖ x ∧ x ≠ ⊤} ↪ {x : L // ⊥ ⋖ x} :=
    { toFun := fun x ↦ ⟨x.val, x.property.1⟩
      inj' := fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : {x : L // ⊥ ⋖ x} ↦ (z : L)) hxy) }
  have hmem := hL.atoms_sup_ne_top (s.map f) hs.map ⟨a.val, a.property.1, fun b hb hba ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
    have hx_eq : x = a := Subtype.ext hba
    exact ha (hx_eq ▸ hx)⟩
  have hsup_eq : (s.map f).sup (fun x ↦ (x : L)) = s.sup (fun x ↦ (x : L)) := by
    rw [Finset.sup_map]
    exact Finset.sup_congr rfl fun _ _ ↦ rfl
  exact hsup_eq ▸ hmem

/-- When `L` is crosscut simplicial and the join of its proper atoms equals `⊤`, there exists
`d : ℕ` such that `L` has `d + 2` proper atoms and `Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))`
is homotopy equivalent to `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`. -/
theorem IsCrosscutSimplicial.homotopyEquiv_sphere_of_sup_eq_top
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (hL : IsCrosscutSimplicial L)
    (hne : Nonempty {a : L // ⊥ ⋖ a ∧ a ≠ ⊤})
    (hsup : (@Finset.univ {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} (Fintype.ofFinite _)).sup
      (fun a ↦ (a : L)) = ⊤) :
    ∃ d : ℕ,
      @Fintype.card {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} (Fintype.ofFinite _) = d + 2 ∧
      Nonempty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  let V := {a : L // ⊥ ⋖ a ∧ a ≠ ⊤}
  let instF : Fintype V := Fintype.ofFinite V
  have hcard2 : 2 ≤ @Fintype.card V instF := by
    by_contra hlt
    have hle1 : @Fintype.card V instF ≤ 1 := by omega
    have hsub : Subsingleton V := @Fintype.card_le_one_iff_subsingleton V instF |>.mp hle1
    obtain ⟨a₀⟩ := hne
    have huniv : (@Finset.univ V instF) = {a₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨@Finset.mem_univ V instF a₀, fun x _ ↦ Subsingleton.elim x a₀⟩
    have ha₀top : (a₀ : L) = ⊤ := by
      calc
        (a₀ : L) = ({a₀} : Finset V).sup (fun a ↦ (a : L)) := (Finset.sup_singleton).symm
        _ = (@Finset.univ V instF).sup (fun a ↦ (a : L)) := by rw [huniv]
        _ = ⊤ := hsup
    exact a₀.property.2 ha₀top
  let d : ℕ := @Fintype.card V instF - 2
  have hcard : @Fintype.card V instF = d + 2 := by omega
  let e : V ≃ Fin (d + 2) := @Fintype.equivFinOfCardEq V instF (d + 2) hcard
  have hfaces := crosscutComplex_iff_of_isCrosscutSimplicial hL hsup
  let φ : PreAbstractSimplicialComplex.SimplicialMap
      (crosscutComplex L).toPreAbstractSimplicialComplex
      (standardSuccSimplexBoundary d).toPreAbstractSimplicialComplex :=
    { toFun := e
      map_face' := by
        intro s hs
        rw [mem_toPreAbstractSimplicialComplex, mem_crosscutComplex] at hs
        rw [mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff,
          Finset.ssubset_univ_iff]
        refine ⟨hs.1.image e, fun huniv ↦ hs.2 ?_⟩
        have hsuniv : s = @Finset.univ V instF := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          have hmem : e v ∈ s.image e := huniv.symm ▸ Finset.mem_univ (e v)
          obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hmem
          exact e.injective hwe ▸ hw
        exact hsuniv ▸ hsup }
  let ψ : PreAbstractSimplicialComplex.SimplicialMap
      (standardSuccSimplexBoundary d).toPreAbstractSimplicialComplex
      (crosscutComplex L).toPreAbstractSimplicialComplex :=
    { toFun := e.symm
      map_face' := by
        intro s hs
        rw [mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff,
          Finset.ssubset_univ_iff] at hs
        rw [mem_toPreAbstractSimplicialComplex, hfaces, Finset.ssubset_univ_iff]
        refine ⟨hs.1.image e.symm, fun huniv ↦ hs.2 ?_⟩
        ext i
        simp only [Finset.mem_univ, iff_true]
        have hmem : e.symm i ∈ s.image e.symm :=
          huniv.symm ▸ @Finset.mem_univ V instF (e.symm i)
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
        exact e.symm.injective hji ▸ hj }
  have hHomeo : Realization (crosscutComplex L) ≃ₜ Realization (standardSuccSimplexBoundary d) :=
    φ.realizationHomeomorph ψ
      (by
        apply DFunLike.coe_injective
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
          PreAbstractSimplicialComplex.SimplicialMap.coe_id]
        funext v
        exact e.symm_apply_apply v)
      (by
        apply DFunLike.coe_injective
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
          PreAbstractSimplicialComplex.SimplicialMap.coe_id]
        funext i
        exact e.apply_symm_apply i)
  exact ⟨d, hcard, ⟨(orderComplexIooHomotopyEquivCrosscut L).trans
    (hHomeo.trans (realizationStandardSuccSimplexBoundaryHomeomorphSphere d)).toHomotopyEquiv⟩⟩

/-- **Björner's Crosscut Theorem (Refined Dichotomy)**: for any finite crosscut-simplicial
bounded lattice `L`, `Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))` is either:
1. contractible (when proper atoms exist and their join is strictly below `⊤`),
2. homeomorphic to `S⁻¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅` (when `⊥ = ⊤` or
   `⊥ ⋖ ⊤`), or
3. homotopy equivalent to `S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` (when `L` has
   `d + 2` proper atoms joining to `⊤`). -/
theorem IsCrosscutSimplicial.orderComplex_dichotomy
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (hL : IsCrosscutSimplicial L) :
    ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))) ∨
      Nonempty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) ∨
      ∃ d : ℕ, Nonempty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  by_cases hne : Nonempty {a : L // ⊥ ⋖ a ∧ a ≠ ⊤}
  · by_cases hsup :
        (@Finset.univ {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} (Fintype.ofFinite _)).sup (fun a ↦ (a : L)) = ⊤
    · obtain ⟨d, _, hd⟩ := hL.homotopyEquiv_sphere_of_sup_eq_top hne hsup
      exact Or.inr (Or.inr ⟨d, hd⟩)
    · exact Or.inl (IsCrosscutSimplicial.contractible_of_sup_ne_top hne hsup)
  · have hemp : IsEmpty {a : L // ⊥ ⋖ a ∧ a ≠ ⊤} := not_nonempty_iff.mp hne
    exact Or.inr (Or.inl (IsCrosscutSimplicial.homeomorph_sphere_zero_of_isEmpty hemp))

/-- **Björner's Crosscut Theorem**: for any finite crosscut-simplicial bounded lattice `L`, the
geometric realization of `orderComplex (Set.Ioo (⊥ : L) ⊤)` is either contractible or homotopy
equivalent to a sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` for some `d : ℕ`. -/
theorem IsCrosscutSimplicial.orderComplex_contractible_or_homotopyEquiv_sphere
    {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (hL : IsCrosscutSimplicial L) :
    ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))) ∨
      ∃ d : ℕ, Nonempty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases hL.orderComplex_dichotomy with hc | h0 | ⟨d, ⟨hd⟩⟩
  · exact Or.inl hc
  · obtain ⟨h0⟩ := h0
    exact Or.inr ⟨0, ⟨h0.toHomotopyEquiv⟩⟩
  · exact Or.inr ⟨d + 1, ⟨hd⟩⟩

/-- **Björner's Crosscut Theorem (Interval Form)**: for any closed interval `u ≤ v` in a finite
crosscut-simplicial lattice `L`, the geometric realization of `orderComplex (Set.Ioo u v)`
is either contractible or homotopy equivalent to a sphere. -/
theorem IsCrosscutSimplicial.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere
    {L : Type*} [Lattice L] [Finite L] (hL : IsCrosscutSimplicial L)
    {u v : L} (huv : u ≤ v) :
    ContractibleSpace (Realization (orderComplex (Set.Ioo u v))) ∨
      ∃ d : ℕ, Nonempty (Realization (orderComplex (Set.Ioo u v)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  let _ : Fact (u ≤ v) := ⟨huv⟩
  let hHomeo := orderIsoOrderComplexHomeomorph (IooOrderIsoIooIcc (L := L) (u := u) (v := v))
  rcases (hL.Icc (u := u) (v := v)).orderComplex_contractible_or_homotopyEquiv_sphere with
    hc | ⟨d, ⟨hd⟩⟩
  · exact Or.inl hHomeo.contractibleSpace
  · exact Or.inr ⟨d, ⟨hHomeo.toHomotopyEquiv.trans hd⟩⟩

end BjornerCrosscut

/-! ### 5. Concrete Lattice Examples -/

section Examples

/-- The 3-element chain `Fin 3` is a finite crosscut-simplicial bounded lattice. -/
theorem isCrosscutSimplicial_fin_three : IsCrosscutSimplicial (Fin 3) := by
  rw [isCrosscutSimplicial_iff]
  intro u v _ s hs ⟨a, ha, hnot⟩
  obtain ⟨b, hb⟩ := hs
  exfalso
  have hu : u.val < 3 := u.isLt
  have hv : v.val < 3 := v.isLt
  have ha_lt : a.val.val < 3 := a.val.isLt
  have hb_lt : b.val.val.val < 3 := b.val.val.isLt
  have h1 : u.val < a.val.val := Fin.lt_def.mp ha.lt
  have h2 : a.val.val ≤ v.val := Fin.le_def.mp a.property.2
  have h3 : u.val < b.val.val.val := Fin.lt_def.mp b.property.lt
  have h4 : b.val.val.val ≤ v.val := Fin.le_def.mp b.val.property.2
  have hne : a.val.val ≠ b.val.val.val := fun h ↦ hnot b hb (Subtype.ext (Fin.ext h.symm))
  rcases (by omega : (u.val = 0 ∧ v.val = 2 ∧ a.val.val = 2) ∨
      (u.val = 0 ∧ v.val = 2 ∧ b.val.val.val = 2)) with ⟨hu0, hv2, ha2⟩ | ⟨hu0, hv2, hb2⟩
  · refine ha.2 (c := ⟨1, by omega, by omega⟩) ?_ ?_
    · change u < (1 : Fin 3); rw [Fin.lt_def]; omega
    · change (1 : Fin 3) < a.val; rw [Fin.lt_def]; omega
  · refine b.property.2 (c := ⟨1, by omega, by omega⟩) ?_ ?_
    · change u < (1 : Fin 3); rw [Fin.lt_def]; omega
    · change (1 : Fin 3) < b.val.val; rw [Fin.lt_def]; omega

/-- On `Fin 3`, the open interval `(⊥, ⊤)` is a singleton and its order complex has a contractible
geometric realization. -/
theorem contractible_orderComplex_Ioo_fin_three :
    ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : Fin 3) ⊤))) := by
  classical
  let _ : Unique (Set.Ioo (⊥ : Fin 3) ⊤) :=
    { default := ⟨1, by decide, by decide⟩
      uniq := fun w ↦ by
        rcases w with ⟨⟨w, hw⟩, h1, h2⟩
        have h1' : (0 : ℕ) < w := h1
        have h2' : w < 2 := h2
        apply Subtype.ext
        apply Fin.ext
        change w = 1
        omega }
  let _ : Nonempty (Realization (orderComplex (Set.Ioo (⊥ : Fin 3) ⊤))) :=
    ⟨vertex _ default⟩
  let _ : Subsingleton (Realization (orderComplex (Set.Ioo (⊥ : Fin 3) ⊤))) := by
    refine ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun z ↦ ?_)⟩
    obtain rfl : z = default := Subsingleton.elim z default
    have hsumx : x.val default = 1 := by
      simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ x
    have hsumy : y.val default = 1 := by
      simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ y
    exact hsumx.trans hsumy.symm
  exact inferInstance

private def boolProdLe (x y : Bool × Bool) : Bool :=
  (!x.1 || y.1) && (!x.2 || y.2)

private lemma boolProd_le_iff (x y : Bool × Bool) : x ≤ y ↔ boolProdLe x y = true := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> decide

private lemma boolProd_lt_iff (x y : Bool × Bool) :
    x < y ↔ boolProdLe x y = true ∧ boolProdLe y x = false := by
  rw [lt_iff_le_not_ge, boolProd_le_iff, boolProd_le_iff]
  simp

private lemma boolProd_no_three_above (u v a b x : Bool × Bool)
    (h1 : u < a) (h2 : u < b) (h3 : u < x) (h4 : a < v) (h5 : b < v) (h6 : x < v) :
    a = b ∨ a = x ∨ b = x := by
  rw [boolProd_lt_iff] at h1 h2 h3 h4 h5 h6
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases x with ⟨_ | _, _ | _⟩ <;>
    (try exact absurd h1 (by decide)) <;>
    (try exact absurd h2 (by decide)) <;>
    (try exact absurd h3 (by decide)) <;>
    (try exact absurd h4 (by decide)) <;>
    (try exact absurd h5 (by decide)) <;>
    (try exact absurd h6 (by decide)) <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private lemma boolProd_lt_top_of_covBy (u v : Bool × Bool) [Fact (u ≤ v)]
    (a b : Set.Icc u v) (ha : ⊥ ⋖ a) (hb : ⊥ ⋖ b) (hne : a ≠ b) : a.val < v := by
  refine lt_of_le_of_ne a.property.2 fun heq ↦ ?_
  have htop : a = ⊤ := Subtype.ext heq
  have hb_ne : b ≠ ⊤ := fun hbtop ↦ hne (htop.trans hbtop.symm)
  have hba : b < a := htop ▸ lt_top_iff_ne_top.mpr hb_ne
  exact ha.2 hb.lt hba

private lemma mem_Ioo_bool_prod_bool_iff {z : Bool × Bool} :
    z ∈ Set.Ioo (⊥ : Bool × Bool) ⊤ ↔ z = (true, false) ∨ z = (false, true) := by
  rw [Set.mem_Ioo, boolProd_lt_iff, boolProd_lt_iff]
  rcases z with ⟨_ | _, _ | _⟩ <;> decide

/-- The Boolean diamond `Bool × Bool` is crosscut simplicial. -/
theorem isCrosscutSimplicial_bool_prod_bool : IsCrosscutSimplicial (Bool × Bool) := by
  rw [isCrosscutSimplicial_iff]
  intro u v _ s hs ⟨a, ha, hnot⟩
  obtain ⟨b, hb⟩ := hs
  have hne_ab : b.val ≠ a := fun h ↦ hnot b hb h
  have ha_top : a.val < v := boolProd_lt_top_of_covBy u v a b.val ha b.property hne_ab.symm
  have hb_top : b.val.val < v := boolProd_lt_top_of_covBy u v b.val a b.property ha hne_ab
  have hs_eq : s = {b} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx ↦ ?_⟩
    have hne_xa : x.val ≠ a := fun h ↦ hnot x hx h
    have hx_top : x.val.val < v := boolProd_lt_top_of_covBy u v x.val a x.property ha hne_xa
    rcases boolProd_no_three_above u v a.val b.val.val x.val.val ha.lt b.property.lt x.property.lt
        ha_top hb_top hx_top with hab | hax | hbx
    · exact False.elim (hne_ab (Subtype.ext hab.symm))
    · exact False.elim (hne_xa (Subtype.ext hax.symm))
    · exact Subtype.ext (Subtype.ext hbx.symm)
  rw [hs_eq, Finset.sup_singleton]
  intro htop
  have hbv : b.val.val = v := congrArg Subtype.val htop
  exact hb_top.ne hbv

private lemma bool_prod_bool_covBy_tf :
    (⊥ : Bool × Bool) ⋖ (true, false) := by
  refine ⟨(boolProd_lt_iff _ _).mpr (by decide), fun c h1 h2 ↦ ?_⟩
  rw [boolProd_lt_iff] at h1 h2
  rcases c with ⟨_ | _, _ | _⟩ <;> simp_all [boolProdLe]

private lemma bool_prod_bool_covBy_ft :
    (⊥ : Bool × Bool) ⋖ (false, true) := by
  refine ⟨(boolProd_lt_iff _ _).mpr (by decide), fun c h1 h2 ↦ ?_⟩
  rw [boolProd_lt_iff] at h1 h2
  rcases c with ⟨_ | _, _ | _⟩ <;> simp_all [boolProdLe]

/-- On `Bool × Bool`, the geometric realization of `orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤)` is
not contractible and is homotopy equivalent to the zero-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
theorem not_contractible_and_homotopyEquiv_sphere_bool_prod_bool :
    ¬ ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤))) ∧
      Nonempty (Realization (orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  classical
  have hbot : orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro σ hσ
    change σ ∈ orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤) at hσ
    rw [AbstractSimplicialComplex.mem_orderComplex_iff] at hσ
    obtain ⟨x, hx⟩ := hσ.1
    change σ ∈ (⊥ : AbstractSimplicialComplex (Set.Ioo (⊥ : Bool × Bool) ⊤))
    rw [TauCeti.AbstractSimplicialComplex.mem_bot]
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ ?_⟩⟩
    rcases hσ.2.total hx hy with hxy | hyx
    · rcases x with ⟨x, hxIoo⟩; rcases y with ⟨y, hyIoo⟩
      rw [mem_Ioo_bool_prod_bool_iff] at hxIoo hyIoo
      have hxy' : x ≤ y := hxy
      rw [boolProd_le_iff] at hxy'
      rcases hxIoo with rfl | rfl <;> rcases hyIoo with rfl | rfl <;>
        first | rfl | exact absurd hxy' (by decide)
    · rcases x with ⟨x, hxIoo⟩; rcases y with ⟨y, hyIoo⟩
      rw [mem_Ioo_bool_prod_bool_iff] at hxIoo hyIoo
      have hyx' : y ≤ x := hyx
      rw [boolProd_le_iff] at hyx'
      rcases hxIoo with rfl | rfl <;> rcases hyIoo with rfl | rfl <;>
        first | rfl | exact absurd hyx' (by decide)
  have hnc : ¬ ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤))) := by
    intro hc
    have hpc : PreconnectedSpace (Realization (orderComplex (Set.Ioo (⊥ : Bool × Bool) ⊤))) :=
      inferInstance
    rw [hbot] at hpc
    let := hpc
    let eBot := realizationBotHomeomorph (ι := Set.Ioo (⊥ : Bool × Bool) ⊤)
    let g : Set.Ioo (⊥ : Bool × Bool) ⊤ → Bool := fun y ↦ y.val.1
    have hf : Continuous (g ∘ eBot) := continuous_of_discreteTopology.comp eBot.continuous
    let x₀ := eBot.symm ⟨(true, false), mem_Ioo_bool_prod_bool_iff.mpr (Or.inl rfl)⟩
    let x₁ := eBot.symm ⟨(false, true), mem_Ioo_bool_prod_bool_iff.mpr (Or.inr rfl)⟩
    have h01 : (g ∘ eBot) x₀ = (g ∘ eBot) x₁ := hf.isConst_of_preconnectedSpace x₀ x₁
    simp [g, x₀, x₁] at h01
  refine ⟨hnc, ?_⟩
  let V := {a : Bool × Bool // ⊥ ⋖ a ∧ a ≠ ⊤}
  let instF : Fintype V := Fintype.ofFinite V
  let vtf : V := ⟨(true, false), bool_prod_bool_covBy_tf, by decide⟩
  let vft : V := ⟨(false, true), bool_prod_bool_covBy_ft, by decide⟩
  have hne : Nonempty V := ⟨vtf⟩
  have hsup : (@Finset.univ V (Fintype.ofFinite _)).sup (fun a ↦ (a : Bool × Bool)) = ⊤ := by
    apply le_antisymm le_top
    exact sup_le
      (Finset.le_sup (f := fun a : V ↦ (a : Bool × Bool))
        (@Finset.mem_univ V (Fintype.ofFinite _) vtf))
      (Finset.le_sup (f := fun a : V ↦ (a : Bool × Bool))
        (@Finset.mem_univ V (Fintype.ofFinite _) vft))
  obtain ⟨d, hcard, ⟨hSph⟩⟩ :=
    isCrosscutSimplicial_bool_prod_bool.homotopyEquiv_sphere_of_sup_eq_top hne hsup
  have hcard_eq : @Fintype.card V (Fintype.ofFinite _) = @Fintype.card V instF :=
    Fintype.card_congr (Equiv.refl V)
  rw [hcard_eq] at hcard
  have hcard2 : @Fintype.card V instF = 2 := by
    refine (@Fintype.card_eq V (Fin 2) instF inferInstance).mpr ⟨{
      toFun := fun x ↦ if x.val.1 then 0 else 1
      invFun := fun i ↦ if i = 0 then vtf else vft
      left_inv := fun x ↦ by
        rcases x with ⟨⟨b₁, b₂⟩, h1, h2⟩
        cases b₁ <;> cases b₂
        · exact False.elim (h1.ne rfl)
        · rfl
        · rfl
        · exact False.elim (h2 rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl }⟩
  have hd0 : d = 0 := by omega
  subst hd0
  exact ⟨hSph⟩

/-- A 6-element bounded lattice `{bot, a, b, c, x, top}` with three atoms `a, b, c` such that
`b ⊔ c = x < top` while `a ⊔ b = top` and `a ⊔ c = top`. -/
inductive NonCrosscutSix : Type
  | bot | a | b | c | x | top
  deriving DecidableEq, Repr

namespace NonCrosscutSix

/-- Canonical enumeration `NonCrosscutSix → Fin 6`. -/
def toFin : NonCrosscutSix → Fin 6
  | bot => 0
  | a => 1
  | b => 2
  | c => 3
  | x => 4
  | top => 5

/-- Inverse enumeration `Fin 6 → NonCrosscutSix`. -/
def ofFin : Fin 6 → NonCrosscutSix
  | 0 => bot
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => x
  | 5 => top

instance : Fintype NonCrosscutSix :=
  Fintype.ofEquiv (Fin 6)
    { toFun := ofFin
      invFun := toFin
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }

/-- Boolean order predicate on `NonCrosscutSix`. -/
def leBool : NonCrosscutSix → NonCrosscutSix → Bool
  | bot, _ => true
  | _, top => true
  | a, a => true
  | b, b => true
  | b, x => true
  | c, c => true
  | c, x => true
  | x, x => true
  | _, _ => false

/-- Join operation on `NonCrosscutSix`. -/
def supOp : NonCrosscutSix → NonCrosscutSix → NonCrosscutSix
  | bot, v => v
  | u, bot => u
  | top, _ => top
  | _, top => top
  | a, a => a
  | a, _ => top
  | _, a => top
  | b, b => b
  | b, c => x
  | c, b => x
  | b, x => x
  | x, b => x
  | c, c => c
  | c, x => x
  | x, c => x
  | x, x => x

/-- Meet operation on `NonCrosscutSix`. -/
def infOp : NonCrosscutSix → NonCrosscutSix → NonCrosscutSix
  | top, v => v
  | u, top => u
  | bot, _ => bot
  | _, bot => bot
  | a, a => a
  | a, _ => bot
  | _, a => bot
  | x, v => v
  | u, x => u
  | b, b => b
  | c, c => c
  | b, c => bot
  | c, b => bot

instance : Lattice NonCrosscutSix where
  le u v := leBool u v = true
  sup := supOp
  inf := infOp
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : DecidableRel ((· ≤ ·) : NonCrosscutSix → NonCrosscutSix → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (leBool u v = true))

instance : DecidableRel ((· < ·) : NonCrosscutSix → NonCrosscutSix → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (leBool u v = true ∧ ¬ leBool v u = true))

instance : BoundedOrder NonCrosscutSix where
  top := top
  bot := bot
  le_top := by decide
  bot_le := by decide

private lemma covBy_bot (y : NonCrosscutSix)
    (hlt : bot < y) (hno : ∀ z : NonCrosscutSix, ¬ (bot < z ∧ z < y)) :
    bot ⋖ y :=
  ⟨hlt, fun z h1 h2 ↦ hno z ⟨h1, h2⟩⟩

end NonCrosscutSix

/-- `Order.NonCrosscutSix` is a finite bounded lattice that is not crosscut simplicial, since
`{a, b}` is a proper subset of the atoms `{a, b, c}` with join `top`. -/
theorem not_isCrosscutSimplicial_nonCrosscutSix : ¬ IsCrosscutSimplicial NonCrosscutSix := by
  intro hL
  let va : {y : NonCrosscutSix // ⊥ ⋖ y} :=
    ⟨NonCrosscutSix.a, NonCrosscutSix.covBy_bot NonCrosscutSix.a (by decide) (by decide)⟩
  let vb : {y : NonCrosscutSix // ⊥ ⋖ y} :=
    ⟨NonCrosscutSix.b, NonCrosscutSix.covBy_bot NonCrosscutSix.b (by decide) (by decide)⟩
  have hvc : (⊥ : NonCrosscutSix) ⋖ NonCrosscutSix.c :=
    NonCrosscutSix.covBy_bot NonCrosscutSix.c (by decide) (by decide)
  have hne := hL.atoms_sup_ne_top {va, vb} (by simp) ⟨NonCrosscutSix.c, hvc, fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> decide⟩
  exact hne (by decide)

end Examples

end Order
