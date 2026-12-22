module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.LabeledTree.Cayley
import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel

/-!
# Unrooted Cladograms, Leaf-Fixing Rigidity, and Leaf-Edge Surgery

Unrooted leaf-labelled binary trees (`Cladogram L`) over an arbitrary finite leaf set
`L : Finset α`, represented as leaf-fixing isomorphism classes of concrete degree-`(1, 3)` trees on
`CladogramVert L := {a : α // a ∈ L} ⊕ Fin (#L - 2)`.

## Main declarations

- `CladogramVert`, `cladogramVertCast`, `card_cladogramVert`, `IsCladogramGraph`,
  `isCladogramGraph_def`, `isCladogramGraph_iff`, `IsCladogramGraph.card_verts`,
  `IsCladogramGraph.card_edgeFinset`, `IsCladogramGraph.natCard_edgeSet`,
  `IsCladogramGraph.existsUnique_adj_inl`, `IsCladogramGraph.not_adj_inl_inl`,
  `IsCladogramGraph.existsUnique_adj_inl_inr`, `IsCladogramGraph.isTree_induce_range_inr`.
- `LeafFixingIso`, `LeafFixingIso.mapEdge`, `LeafFixingIso.eq_refl`, `LeafFixingIso.subsingleton`,
  `SameCladogram`, `sameCladogramSetoid`, `Cladogram`, `Cladogram.mk`, `Cladogram.reprGraph`,
  `Cladogram.cast`, `Cladogram.Edge`, `Cladogram.edgeEquivOfMk`, `Cladogram.card_edge`,
  `Cladogram.castEdge`.
- `insertLeafOldVert`, `insertLeafNewLeaf`, `insertLeafNewInternal`, `insertLeafVertEquiv`,
  `insertLeafGraph`, `isCladogramGraph_insertLeafGraph`, `removeLeafVertEmb`,
  `removeLeafVertEquiv`, `removeLeafGraph`, `removedEdgeGraph`, `isCladogramGraph_removeLeafGraph`,
  `Cladogram.removeLeaf`, `Cladogram.removedEdge`, `Cladogram.insertLeaf`,
  `Cladogram.reinsertLeaf`, `Cladogram.equivSigmaEdge`.
- `Cladogram.isEmpty_of_card_lt_two`, `Cladogram.nonempty_of_two_le_card`,
  `Cladogram.subsingleton_of_card_le_three`, `Cladogram.unique_of_card_eq_two`,
  `Cladogram.unique_of_card_eq_three`, `Cladogram.card_eq_doubleFactorial`,
  `Cladogram.card_eq_two_mul_sub_five_doubleFactorial`, `Cladogram.card_icc_one_three`,
  `Cladogram.card_icc_one_four`, `Cladogram.instNontrivialIccOneFour`.

## References

* Valentin Féray, Lucas Teyssier, *The Aldous chain on cladograms mixes in order $n^2$ steps*,
  arXiv:2609.16955 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Nat
open SimpleGraph

namespace PhylogeneticTree

/-! ### 1. Concrete Cladogram Graph Carrier -/

section Carrier
variable {α : Type*}

/-- Vertex type for an unrooted cladogram on `L`: labelled leaves `{a : α // a ∈ L}` and `#L - 2`
unlabelled degree-`3` internal vertices. -/
abbrev CladogramVert (L : Finset α) : Type _ := {a : α // a ∈ L} ⊕ Fin (#L - 2)
/-- Canonical vertex equivalence induced by equality of leaf finsets `L₁ = L₂`. -/
def cladogramVertCast {L₁ L₂ : Finset α} (h : L₁ = L₂) : CladogramVert L₁ ≃ CladogramVert L₂ where
  toFun | .inl x => .inl ⟨x.val, h ▸ x.property⟩ | .inr i => .inr ⟨i.val, h ▸ i.isLt⟩
  invFun | .inl x => .inl ⟨x.val, h.symm ▸ x.property⟩ | .inr i => .inr ⟨i.val, h.symm ▸ i.isLt⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
@[simp, grind =] theorem cladogramVertCast_inl {L₁ L₂ : Finset α} (h : L₁ = L₂)
    (x : {a : α // a ∈ L₁}) : cladogramVertCast h (.inl x) = .inl ⟨x.val, h ▸ x.property⟩ := rfl
@[simp, grind =] theorem cladogramVertCast_inr {L₁ L₂ : Finset α} (h : L₁ = L₂)
    (i : Fin (#L₁ - 2)) : cladogramVertCast h (.inr i) = .inr ⟨i.val, h ▸ i.isLt⟩ := rfl
/-- When `2 ≤ #L`, `CladogramVert L` has `2 * #L - 2` vertices. -/
theorem card_cladogramVert {L : Finset α} (hL : 2 ≤ #L) :
    Fintype.card (CladogramVert L) = 2 * #L - 2 := by
  change Fintype.card ({a : α // a ∈ L} ⊕ Fin (#L - 2)) = 2 * #L - 2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
/-- A simple graph `G` on `CladogramVert L` is a *cladogram graph* if `2 ≤ #L`, `G` is a tree,
every leaf `.inl x` has degree `1`, and every internal vertex `.inr i` has degree `3`. -/
def IsCladogramGraph (L : Finset α) (G : SimpleGraph (CladogramVert L)) : Prop :=
  2 ≤ #L ∧ G.IsTree ∧ (∀ x : {a : α // a ∈ L}, (G.neighborSet (.inl x)).ncard = 1) ∧
    (∀ i : Fin (#L - 2), (G.neighborSet (.inr i)).ncard = 3)
/-- Definitional unfolding of `IsCladogramGraph`. -/
theorem isCladogramGraph_def (L : Finset α) (G : SimpleGraph (CladogramVert L)) :
    IsCladogramGraph L G ↔ 2 ≤ #L ∧ G.IsTree ∧
      (∀ x : {a : α // a ∈ L}, (G.neighborSet (.inl x)).ncard = 1) ∧
      (∀ i : Fin (#L - 2), (G.neighborSet (.inr i)).ncard = 3) := Iff.rfl
@[simp, grind =] theorem isCladogramGraph_iff {L : Finset α} {G : SimpleGraph (CladogramVert L)} :
    IsCladogramGraph L G ↔ 2 ≤ #L ∧ G.IsTree ∧
      (∀ x : {a : α // a ∈ L}, (G.neighborSet (.inl x)).ncard = 1) ∧
      (∀ i : Fin (#L - 2), (G.neighborSet (.inr i)).ncard = 3) := Iff.rfl
private lemma eq_endpoints_of_mem_isPath_of_subsingleton_adj {V : Type*} {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support)
    (hdeg : ∀ y₁ y₂, G.Adj w y₁ → G.Adj w y₂ → y₁ = y₂) : w = u ∨ w = v := by
  classical
  by_contra! hne
  let q₁ := p.takeUntil w hw; let q₂ := p.dropUntil w hw
  have hp_eq : q₁.append q₂ = p := Walk.take_spec p hw
  obtain ⟨z₁, hadj₁, r₁, hq₁⟩ :
      ∃ (z₁ : V) (hadj₁ : G.Adj w z₁) (r₁ : G.Walk z₁ u), q₁.reverse = Walk.cons hadj₁ r₁ := by
    generalize q₁.reverse = r
    cases r with | nil => exact (hne.1 rfl).elim | cons h r₁ => exact ⟨_, h, r₁, rfl⟩
  obtain ⟨z₂, hadj₂, r₂, hq₂⟩ :
      ∃ (z₂ : V) (hadj₂ : G.Adj w z₂) (r₂ : G.Walk z₂ v), q₂ = Walk.cons hadj₂ r₂ := by
    generalize q₂ = r
    cases r with | nil => exact (hne.2 rfl).elim | cons h r₂ => exact ⟨_, h, r₂, rfl⟩
  have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
    rw [← Walk.support_append, hp_eq]; exact hp.support_nodup
  have hz₁ : z₁ ∈ q₁.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse, hq₁, Walk.support_cons]
    exact List.mem_cons_of_mem _ r₁.start_mem_support
  have hz₂ : z₁ ∈ q₂.support.tail := by
    rw [hq₂, Walk.support_cons, List.tail_cons, hdeg z₁ z₂ hadj₁ hadj₂]; exact r₂.start_mem_support
  exact List.disjoint_of_nodup_append hnodup hz₁ hz₂
private lemma ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  have heq : H.neighborSet (φ v) = φ '' G.neighborSet v := by
    ext y; exact ⟨fun hy ↦ ⟨φ.symm y, by simpa using φ.symm.apply_mem_neighborSet_iff.mpr hy,
      φ.apply_symm_apply y⟩, fun ⟨z, hz, hzy⟩ ↦ hzy ▸ φ.apply_mem_neighborSet_iff.mpr hz⟩
  rw [heq, Set.ncard_image_of_injective _ φ.injective]
/-- Any connected simple graph on `CladogramVert L` (`2 ≤ #L`) with leaf degree `1` and internal
degree `3` is a tree and satisfies `IsCladogramGraph L G`. -/
theorem isCladogramGraph_of_connected_of_ncard_neighborSet {L : Finset α}
    {G : SimpleGraph (CladogramVert L)} (hL : 2 ≤ #L) (hconn : G.Connected)
    (hinl : ∀ x : {a : α // a ∈ L}, (G.neighborSet (.inl x)).ncard = 1)
    (hinr : ∀ i : Fin (#L - 2), (G.neighborSet (.inr i)).ncard = 3) : IsCladogramGraph L G := by
  classical
  refine ⟨hL, isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩, hinl, hinr⟩
  have hdeg_sum := G.sum_degrees_eq_twice_card_edges
  have hsum_eval : ∑ v : CladogramVert L, G.degree v = #L + 3 * (#L - 2) := by
    change ∑ v : {a : α // a ∈ L} ⊕ Fin (#L - 2), G.degree v = #L + 3 * (#L - 2)
    rw [Fintype.sum_sum_type]
    have h1 : ∀ x : {a : α // a ∈ L}, G.degree (.inl x) = 1 :=
      fun x ↦ by rw [← G.ncard_neighborSet, hinl x]
    have h2 : ∀ i : Fin (#L - 2), G.degree (.inr i) = 3 :=
      fun i ↦ by rw [← G.ncard_neighborSet, hinr i]
    simp [h1, h2, mul_comm]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card,
    card_cladogramVert hL]; omega

end Carrier

namespace IsCladogramGraph

variable {α : Type*} {L : Finset α} {G : SimpleGraph (CladogramVert L)}

/-- A cladogram graph has at least two leaves (`2 ≤ #L`). -/
theorem two_le_card (hG : IsCladogramGraph L G) : 2 ≤ #L := hG.1
/-- Every cladogram graph is a tree. -/
theorem isTree (hG : IsCladogramGraph L G) : G.IsTree := hG.2.1
/-- Every leaf `.inl x` in a cladogram graph has neighborhood cardinality `1`. -/
theorem ncard_neighborSet_inl (hG : IsCladogramGraph L G) (x : {a : α // a ∈ L}) :
    (G.neighborSet (.inl x)).ncard = 1 := hG.2.2.1 x
/-- Every internal vertex `.inr i` in a cladogram graph has neighborhood cardinality `3`. -/
theorem ncard_neighborSet_inr (hG : IsCladogramGraph L G) (i : Fin (#L - 2)) :
    (G.neighborSet (.inr i)).ncard = 3 := hG.2.2.2 i
/-- A cladogram graph on `L` has `2 * #L - 2` vertices. -/
theorem card_verts (hG : IsCladogramGraph L G) :
    Fintype.card (CladogramVert L) = 2 * #L - 2 := card_cladogramVert hG.two_le_card
/-- A cladogram graph on `L` has `2 * #L - 3` edges (`Finset.card`). -/
theorem card_edgeFinset [Fintype G.edgeSet] (hG : IsCladogramGraph L G) :
    #G.edgeFinset = 2 * #L - 3 := by
  have := hG.isTree.card_edgeFinset; have := hG.card_verts; have := hG.two_le_card; omega
/-- A cladogram graph on `L` has `2 * #L - 3` edges (`Nat.card`). -/
theorem natCard_edgeSet (hG : IsCladogramGraph L G) : Nat.card G.edgeSet = 2 * #L - 3 := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]; exact hG.card_edgeFinset
/-- Every leaf `.inl x` in a cladogram graph has a unique adjacent vertex. -/
theorem existsUnique_adj_inl (hG : IsCladogramGraph L G) (x : {a : α // a ∈ L}) :
    ∃! u : CladogramVert L, G.Adj (.inl x) u := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hG.ncard_neighborSet_inl x)
  exact ⟨u, show u ∈ G.neighborSet (.inl x) from hu ▸ Set.mem_singleton u,
    fun y (hy : y ∈ G.neighborSet (.inl x)) ↦ Set.mem_singleton_iff.mp (hu ▸ hy)⟩
/-- When `3 ≤ #L`, no two leaves of a cladogram graph are adjacent. -/
theorem not_adj_inl_inl (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    (x y : {a : α // a ∈ L}) : ¬ G.Adj (.inl x) (.inl y) := fun hadj ↦ by
  have hV : 3 ≤ Nat.card (CladogramVert L) := by rw [Nat.card_eq_fintype_card, hG.card_verts]; omega
  have hge := hG.isTree.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one
    hV (hG.ncard_neighborSet_inl x) hadj
  rw [hG.ncard_neighborSet_inl y] at hge; omega
/-- When `3 ≤ #L`, the unique neighbor of every leaf `.inl x` is an internal vertex `.inr i`. -/
theorem existsUnique_adj_inl_inr (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    (x : {a : α // a ∈ L}) : ∃! i : Fin (#L - 2), G.Adj (.inl x) (.inr i) := by
  obtain ⟨y | i, hu_adj, hu_uniq⟩ := hG.existsUnique_adj_inl x
  · exact (hG.not_adj_inl_inl hL x y hu_adj).elim
  · exact ⟨i, hu_adj, fun j hj ↦ Sum.inr.inj (hu_uniq (.inr j) hj)⟩
/-- When `3 ≤ #L`, the index in `Fin (#L - 2)` of the unique internal neighbor of leaf `.inl x`. -/
noncomputable def leafInternalNeighbor (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    (x : {a : α // a ∈ L}) : Fin (#L - 2) := (hG.existsUnique_adj_inl_inr hL x).choose
@[simp] theorem adj_leafInternalNeighbor (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    (x : {a : α // a ∈ L}) : G.Adj (.inl x) (.inr (hG.leafInternalNeighbor hL x)) :=
  (hG.existsUnique_adj_inl_inr hL x).choose_spec.1
theorem eq_leafInternalNeighbor_of_adj (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    {x : {a : α // a ∈ L}} {i : Fin (#L - 2)} (hadj : G.Adj (.inl x) (.inr i)) :
    i = hG.leafInternalNeighbor hL x := (hG.existsUnique_adj_inl_inr hL x).choose_spec.2 i hadj
theorem adj_inl_iff (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (x : {a : α // a ∈ L})
    (u : CladogramVert L) : G.Adj (.inl x) u ↔ u = .inr (hG.leafInternalNeighbor hL x) :=
  ⟨fun h ↦ (hG.existsUnique_adj_inl x).unique h (hG.adj_leafInternalNeighbor hL x),
   fun h ↦ h ▸ hG.adj_leafInternalNeighbor hL x⟩
/-- When `3 ≤ #L`, the internal vertices `Set.range Sum.inr` induce a connected subtree of `G`. -/
theorem isTree_induce_range_inr (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) :
    (G.induce (Set.range (Sum.inr : Fin (#L - 2) → CladogramVert L))).IsTree := by
  refine hG.isTree.isTree_induce_of_mem_uniquePath ⟨.inr ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩ ?_
  rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩ (x | k) hw
  · rcases eq_endpoints_of_mem_isPath_of_subsingleton_adj
      (hG.isTree.uniquePath_isPath (.inr i) (.inr j)) hw
      (fun _ _ h₁ h₂ ↦ (hG.existsUnique_adj_inl x).unique h₁ h₂) with h | h <;> cases h
  · exact ⟨k, rfl⟩
/-- Transporting a cladogram graph across `cladogramVertCast` preserves `IsCladogramGraph`. -/
theorem map_cladogramVertCast {L₁ L₂ : Finset α} (h : L₁ = L₂)
    {G : SimpleGraph (CladogramVert L₁)} (hG : IsCladogramGraph L₁ G) :
    IsCladogramGraph L₂ (G.map (cladogramVertCast h).toEmbedding) := by
  subst h; let iso := Iso.map (cladogramVertCast rfl) G
  exact ⟨hG.two_le_card, iso.isTree_iff.mp hG.isTree,
    fun x ↦ (ncard_neighborSet_iso iso (.inl x)).trans (hG.ncard_neighborSet_inl x),
    fun i ↦ (ncard_neighborSet_iso iso (.inr i)).trans (hG.ncard_neighborSet_inr i)⟩

end IsCladogramGraph

/-! ### 2. Leaf-Fixing Isomorphisms, Rigidity, and `Cladogram L` -/

/-- A graph isomorphism between two simple graphs on `CladogramVert L` fixing every leaf
`.inl x`. -/
def LeafFixingIso {α : Type*} {L : Finset α} (G₁ G₂ : SimpleGraph (CladogramVert L)) : Type _ :=
  {φ : G₁ ≃g G₂ // ∀ x : {a : α // a ∈ L}, φ (.inl x) = .inl x}
/-- Definitional unfolding of `LeafFixingIso`. -/
theorem leafFixingIso_def {α : Type*} {L : Finset α} (G₁ G₂ : SimpleGraph (CladogramVert L)) :
    LeafFixingIso G₁ G₂ = {φ : G₁ ≃g G₂ // ∀ x : {a : α // a ∈ L}, φ (.inl x) = .inl x} := rfl

namespace LeafFixingIso

section Basic

variable {α : Type*} {L : Finset α} {G G₁ G₂ G₃ : SimpleGraph (CladogramVert L)}

/-- Coercion of a `LeafFixingIso` to a function on `CladogramVert L`. -/
instance instFunLike : FunLike (LeafFixingIso G₁ G₂) (CladogramVert L) (CladogramVert L) where
  coe φ := φ.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)
@[simp] theorem coe_val (φ : LeafFixingIso G₁ G₂) (v : CladogramVert L) : φ.val v = φ v := rfl
@[ext] theorem ext {φ₁ φ₂ : LeafFixingIso G₁ G₂} (h : ∀ v, φ₁ v = φ₂ v) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h
@[simp, grind =]
theorem map_inl (φ : LeafFixingIso G₁ G₂) (x : {a : α // a ∈ L}) :
    φ (.inl x) = .inl x := φ.property x
@[simp] theorem map_adj_iff (φ : LeafFixingIso G₁ G₂) (u v : CladogramVert L) :
    G₂.Adj (φ u) (φ v) ↔ G₁.Adj u v := φ.val.map_adj_iff
/-- Every leaf-fixing isomorphism is injective on vertices. -/
theorem injective (φ : LeafFixingIso G₁ G₂) : Function.Injective φ := φ.val.injective
/-- The identity leaf-fixing isomorphism on `G`. -/
def refl (G : SimpleGraph (CladogramVert L)) : LeafFixingIso G G := ⟨Iso.refl, fun _ ↦ rfl⟩
@[simp] theorem refl_apply (v : CladogramVert L) : refl G v = v := rfl
/-- The inverse of a leaf-fixing isomorphism. -/
def symm (φ : LeafFixingIso G₁ G₂) : LeafFixingIso G₂ G₁ :=
  ⟨φ.val.symm, fun x ↦ φ.val.symm_apply_eq.mpr (φ.property x).symm⟩
@[simp, grind =] theorem symm_apply_apply (φ : LeafFixingIso G₁ G₂) (v : CladogramVert L) :
    φ.symm (φ v) = v := φ.val.symm_apply_apply v
@[simp, grind =] theorem apply_symm_apply (φ : LeafFixingIso G₁ G₂) (v : CladogramVert L) :
    φ (φ.symm v) = v := φ.val.apply_symm_apply v
/-- Composition of leaf-fixing isomorphisms. -/
def trans (φ : LeafFixingIso G₁ G₂) (ψ : LeafFixingIso G₂ G₃) : LeafFixingIso G₁ G₃ :=
  ⟨φ.val.trans ψ.val, fun x ↦ by change ψ (φ (.inl x)) = .inl x; rw [φ.map_inl, ψ.map_inl]⟩
@[simp] theorem trans_apply (φ : LeafFixingIso G₁ G₂) (ψ : LeafFixingIso G₂ G₃)
    (v : CladogramVert L) : (φ.trans ψ) v = ψ (φ v) := rfl
/-- Every leaf-fixing isomorphism maps internal vertices to internal vertices. -/
theorem exists_inr_eq (φ : LeafFixingIso G₁ G₂) (i : Fin (#L - 2)) :
    ∃ j : Fin (#L - 2), φ (.inr i) = .inr j := by
  cases h : φ (.inr i) with
  | inr j => exact ⟨j, rfl⟩
  | inl x => have h1 := congrArg φ.symm h; rw [φ.symm_apply_apply, φ.symm.map_inl] at h1; cases h1
/-- Equivalence of edge sets induced by a leaf-fixing isomorphism. -/
def mapEdge (φ : LeafFixingIso G₁ G₂) : G₁.edgeSet ≃ G₂.edgeSet := φ.val.mapEdgeSet
@[simp, grind =] theorem coe_mapEdge_apply (φ : LeafFixingIso G₁ G₂) (e : G₁.edgeSet) :
    (φ.mapEdge e : Sym2 (CladogramVert L)) = Sym2.map φ e.val := rfl
@[simp] theorem mapEdge_refl : (refl G).mapEdge = Equiv.refl G.edgeSet := by ext; simp
@[simp] theorem mapEdge_symm (φ : LeafFixingIso G₁ G₂) : φ.symm.mapEdge = φ.mapEdge.symm := rfl
@[simp] theorem mapEdge_trans (φ : LeafFixingIso G₁ G₂) (ψ : LeafFixingIso G₂ G₃) :
    (φ.trans ψ).mapEdge = φ.mapEdge.trans ψ.mapEdge := by ext; simp [Sym2.map_map]

end Basic

section Rigidity

variable {α : Type*} {L : Finset α}

private lemma exists_leaf_mem_subtreeVerts {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) {r w : CladogramVert L} (hrw : G.Adj r w) :
    ∃ x : {a : α // a ∈ L}, .inl x ∈ subtreeVerts G hG.isTree r w := by
  classical
  let hT := hG.isTree
  let S : Finset (CladogramVert L) := (subtreeVerts G hT r w).toFinite.toFinset
  have hwS : w ∈ S := (Set.Finite.mem_toFinset _).mpr (self_mem_subtreeVerts hT r w)
  obtain ⟨v, hvS, hv_max⟩ := Finset.exists_max_image S (fun u ↦ G.dist r u) ⟨w, hwS⟩
  have hv_mem : v ∈ subtreeVerts G hT r w := (Set.Finite.mem_toFinset _).mp hvS
  have hv_ne_r : v ≠ r := fun hvr ↦ by
    have hmax := hv_max w hwS; rw [hvr, G.dist_self, dist_eq_one_iff_adj.mpr hrw] at hmax; omega
  obtain ⟨p, hp_child, hp_uniq⟩ := hT.existsUnique_parent r hv_ne_r
  have hneigh : G.neighborSet v = {p} := by
    ext z; rw [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hvz ↦ ?_, fun hzp ↦ hzp ▸ hp_child.adj.symm⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hvz with hvz_c | hzv_c
    · have hzS : z ∈ S := (Set.Finite.mem_toFinset _).mpr
        (hT.isAncestor_trans hv_mem hvz_c.isAncestor)
      have := hv_max z hzS; have := (hT.isChild_iff_adj_and_dist_eq.mp hvz_c).2; omega
    · exact hp_uniq z hzv_c
  have hncard : (G.neighborSet v).ncard = 1 := by rw [hneigh, Set.ncard_singleton]
  cases v with
  | inl x => exact ⟨x, hv_mem⟩
  | inr j => rw [hG.ncard_neighborSet_inr j] at hncard; omega
private lemma mem_uniquePath_of_mem_subtreeVerts_ne {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {r w₁ w₂ u₁ u₂ : V} (hrw₁ : G.Adj r w₁) (hrw₂ : G.Adj r w₂)
    (hw₁₂ : w₁ ≠ w₂) (hu₁ : u₁ ∈ subtreeVerts G hT r w₁) (hu₂ : u₂ ∈ subtreeVerts G hT r w₂) :
    r ∈ (hT.uniquePath u₁ u₂).support := by
  have hsub : ∀ {w u z : V}, G.Adj r w → u ∈ subtreeVerts G hT r w →
      z ∈ (hT.uniquePath r u).support → z ≠ r → z ∈ hT.sector r w := fun {w u z} hrw hu hz hzr ↦ by
    have hrw_path : hT.uniquePath r w = Walk.cons hrw .nil :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.nil.cons (by simp [hrw.ne]))).symm
    rw [← hT.uniquePath_append_of_mem_support hu, hrw_path, Walk.cons_append, Walk.nil_append,
      Walk.support_cons, List.mem_cons] at hz
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hu
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support (hz.resolve_left hzr)
    have := hT.connected.dist_triangle (u := r) (v := w) (w := z)
    have := hT.connected.dist_triangle (u := r) (v := z) (w := u)
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  let p : G.Walk u₁ u₂ := (hT.uniquePath u₁ r).append (hT.uniquePath r u₂)
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath u₁ r).support_nodup,
      (hT.uniquePath_isPath r u₂).support_nodup.tail, ?_⟩
    rintro z hz₁ _ hz₂ rfl
    have hp₂_nodup := (hT.uniquePath_isPath r u₂).support_nodup
    have hzr : z ≠ r := fun h ↦ by
      subst h
      have hhead : (hT.uniquePath z u₂).support = z :: (hT.uniquePath z u₂).support.tail := by
        cases hT.uniquePath z u₂ <;> rfl
      rw [hhead, List.nodup_cons] at hp₂_nodup; exact hp₂_nodup.1 hz₂
    have hz₁_r : z ∈ (hT.uniquePath r u₁).support := by
      rwa [← hT.uniquePath_reverse u₁ r, Walk.support_reverse, List.mem_reverse]
    exact Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne (hT.isChild_root_iff_mem_neighborSet.mpr hrw₁)
        (hT.isChild_root_iff_mem_neighborSet.mpr hrw₂) hw₁₂)
      (hsub hrw₁ hu₁ hz₁_r hzr) (hsub hrw₂ hu₂ (List.mem_of_mem_tail hz₂) hzr)
  rw [← hT.uniquePath_eq_of_isPath hp]
  exact (Walk.mem_support_append_iff _ _).mpr (.inl (hT.uniquePath u₁ r).end_mem_support)
/-- **Leaf-fixing automorphism rigidity**: every leaf-fixing automorphism of a cladogram graph
fixes every vertex. -/
theorem apply_self {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G)
    (φ : LeafFixingIso G G) (v : CladogramVert L) : φ v = v := by
  cases v with
  | inl x => exact φ.map_inl x
  | inr i =>
    have hgt : 1 < (G.neighborSet (.inr i)).ncard := by rw [hG.ncard_neighborSet_inr i]; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ :=
      (Set.one_lt_ncard (Set.toFinite (G.neighborSet (.inr i)))).mp hgt
    obtain ⟨x₁, hx₁⟩ := exists_leaf_mem_subtreeVerts hG hw₁
    obtain ⟨x₂, hx₂⟩ := exists_leaf_mem_subtreeVerts hG hw₂
    exact (hG.isTree.walk_fixed_of_endpoints_fixed (f := φ.val)
      (φ.map_inl x₁) (φ.map_inl x₂)).1 (.inr i)
      (mem_uniquePath_of_mem_subtreeVerts_ne hG.isTree hw₁ hw₂ hw₁₂ hx₁ hx₂)
/-- Every leaf-fixing automorphism of a cladogram graph equals `LeafFixingIso.refl G`. -/
theorem eq_refl {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G)
    (φ : LeafFixingIso G G) : φ = refl G := ext (apply_self hG φ)
/-- **Rigidity of leaf-fixing cladogram isomorphisms**: between any two cladogram graphs `G₁` and
`G₂` on `CladogramVert L`, there is at most one leaf-fixing isomorphism. -/
theorem subsingleton {G₁ G₂ : SimpleGraph (CladogramVert L)}
    (hG₁ : IsCladogramGraph L G₁) (_hG₂ : IsCladogramGraph L G₂) :
    Subsingleton (LeafFixingIso G₁ G₂) :=
  ⟨fun φ₁ φ₂ ↦ ext fun v ↦ φ₂.symm.injective (by simpa using apply_self hG₁ (φ₁.trans φ₂.symm) v)⟩
/-- `Subsingleton` instance for leaf-fixing isomorphisms between cladogram-graph subtypes. -/
instance instSubsingletonSubtype
    (g₁ g₂ : {G : SimpleGraph (CladogramVert L) // IsCladogramGraph L G}) :
    Subsingleton (LeafFixingIso g₁.val g₂.val) := subsingleton g₁.property g₂.property

end Rigidity

end LeafFixingIso

/-- Equivalence relation on cladogram graphs on `L` given by existence of a leaf-fixing graph
isomorphism. -/
def SameCladogram {α : Type*} {L : Finset α}
    (g₁ g₂ : {G : SimpleGraph (CladogramVert L) // IsCladogramGraph L G}) : Prop :=
  Nonempty (LeafFixingIso g₁.val g₂.val)
/-- Definitional unfolding of `SameCladogram`. -/
theorem sameCladogram_def {α : Type*} {L : Finset α}
    (g₁ g₂ : {G : SimpleGraph (CladogramVert L) // IsCladogramGraph L G}) :
    SameCladogram g₁ g₂ ↔ Nonempty (LeafFixingIso g₁.val g₂.val) := Iff.rfl
@[simp, grind =] theorem sameCladogram_iff {α : Type*} {L : Finset α}
    {g₁ g₂ : {G : SimpleGraph (CladogramVert L) // IsCladogramGraph L G}} :
    SameCladogram g₁ g₂ ↔ Nonempty (LeafFixingIso g₁.val g₂.val) := Iff.rfl
/-- Setoid of cladogram graphs on `L` modulo leaf-fixing graph isomorphism. -/
def sameCladogramSetoid {α : Type*} (L : Finset α) :
    Setoid {G : SimpleGraph (CladogramVert L) // IsCladogramGraph L G} where
  r := SameCladogram
  iseqv := ⟨fun g ↦ ⟨.refl g.val⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩
/-- An unrooted leaf-labelled binary tree (*cladogram*) on leaf set `L : Finset α`, defined as the
quotient of cladogram graphs on `CladogramVert L` modulo leaf-fixing graph isomorphism. -/
def Cladogram {α : Type*} (L : Finset α) : Type _ := Quotient (sameCladogramSetoid L)

namespace Cladogram

section QuotientAPI

variable {α : Type*}

/-- Construct the cladogram represented by a cladogram graph `(G, hG)`. -/
def mk {L : Finset α} (G : SimpleGraph (CladogramVert L)) (hG : IsCladogramGraph L G) :
    Cladogram L := Quotient.mk (sameCladogramSetoid L) ⟨G, hG⟩
@[simp, grind =] theorem mk_eq_mk_iff {L : Finset α} {G₁ G₂ : SimpleGraph (CladogramVert L)}
    {hG₁ : IsCladogramGraph L G₁} {hG₂ : IsCladogramGraph L G₂} :
    mk G₁ hG₁ = mk G₂ hG₂ ↔ Nonempty (LeafFixingIso G₁ G₂) :=
  Quotient.eq (r := sameCladogramSetoid L)
/-- Quotient induction principle for `Cladogram L`. -/
theorem ind {L : Finset α} {motive : Cladogram L → Prop}
    (h : ∀ G hG, motive (mk G hG)) (X : Cladogram L) : motive X :=
  Quotient.ind (fun g ↦ h g.val g.property) X
/-- A chosen representative cladogram graph on `CladogramVert L` for `X : Cladogram L`. -/
noncomputable def reprGraph {L : Finset α} (X : Cladogram L) :
    SimpleGraph (CladogramVert L) := (Quotient.out X).val
/-- The chosen representative `X.reprGraph` satisfies `IsCladogramGraph L`. -/
theorem isCladogramGraph_reprGraph {L : Finset α} (X : Cladogram L) :
    IsCladogramGraph L X.reprGraph := (Quotient.out X).property
@[simp] theorem mk_reprGraph {L : Finset α} (X : Cladogram L) :
    mk X.reprGraph X.isCladogramGraph_reprGraph = X := Quotient.out_eq X
/-- Existence of any cladogram on `L` implies `2 ≤ #L`. -/
theorem two_le_card {L : Finset α} (X : Cladogram L) : 2 ≤ #L :=
  X.isCladogramGraph_reprGraph.two_le_card
/-- `Cladogram L` is finite for every `L : Finset α`. -/
instance instFinite (L : Finset α) : Finite (Cladogram L) := by unfold Cladogram; infer_instance
/-- Classical `Fintype` instance on `Cladogram L`. -/
noncomputable instance instFintype (L : Finset α) : Fintype (Cladogram L) :=
  Fintype.ofFinite (Cladogram L)
/-- Classical `DecidableEq` instance on `Cladogram L`. -/
noncomputable instance instDecidableEq (L : Finset α) : DecidableEq (Cladogram L) :=
  Classical.decEq (Cladogram L)
/-- Equivalence `Cladogram L₁ ≃ Cladogram L₂` induced by leaf-set equality `L₁ = L₂`. -/
def cast {L₁ L₂ : Finset α} (h : L₁ = L₂) : Cladogram L₁ ≃ Cladogram L₂ where
  toFun X := by subst h; exact X
  invFun X := by subst h; exact X
  left_inv X := by subst h; rfl
  right_inv X := by subst h; rfl
@[simp] theorem cast_rfl {L : Finset α} : cast (rfl : L = L) = Equiv.refl (Cladogram L) := rfl
@[simp] theorem cast_refl_apply {L : Finset α} (X : Cladogram L) : X.cast rfl = X := rfl
@[simp] theorem cast_symm {L₁ L₂ : Finset α} (h : L₁ = L₂) : (cast h).symm = cast h.symm := by
  subst h; rfl
@[simp] theorem cast_trans {L₁ L₂ L₃ : Finset α} (h₁₂ : L₁ = L₂) (h₂₃ : L₂ = L₃) :
    (cast h₁₂).trans (cast h₂₃) = cast (h₁₂.trans h₂₃) := by subst h₁₂; subst h₂₃; rfl
@[simp] theorem cast_cast {L₁ L₂ L₃ : Finset α} (h₁₂ : L₁ = L₂) (h₂₃ : L₂ = L₃)
    (X : Cladogram L₁) : (X.cast h₁₂).cast h₂₃ = X.cast (h₁₂.trans h₂₃) := by
  subst h₁₂; subst h₂₃; rfl
/-- Graph-level description of `Cladogram.cast` on `Cladogram.mk`. -/
theorem cast_mk {L₁ L₂ : Finset α} (h : L₁ = L₂)
    (G : SimpleGraph (CladogramVert L₁)) (hG : IsCladogramGraph L₁ G) : (mk G hG).cast h =
      mk (G.map (cladogramVertCast h).toEmbedding) (hG.map_cladogramVertCast h) := by
  subst h; exact mk_eq_mk_iff.mpr ⟨⟨Iso.map (cladogramVertCast rfl) G, fun _ ↦ rfl⟩⟩

end QuotientAPI

/-! ### 3. Canonical Edges `X.Edge` -/

section CanonicalEdges

variable {α : Type*}

/-- Raw edge witness over a fixed cladogram `X : Cladogram L`. -/
abbrev EdgeRep {L : Finset α} (X : Cladogram L) : Type _ :=
  {ge : Σ g : {G : SimpleGraph (CladogramVert L) // IsCladogramGraph L G}, g.val.edgeSet //
    mk ge.1.val ge.1.property = X}
/-- Setoid identifying edges of cladogram representatives of `X` along leaf-fixing isomorphisms. -/
def edgeRepSetoid {L : Finset α} (X : Cladogram L) : Setoid (EdgeRep X) where
  r p₁ p₂ := ∃ φ : LeafFixingIso p₁.val.1.val p₂.val.1.val, φ.mapEdge p₁.val.2 = p₂.val.2
  iseqv :=
    { refl := fun p ↦ ⟨.refl p.val.1.val, by simp⟩
      symm := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by rw [← hφ]; simp⟩
      trans := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ.trans ψ, by simp [hφ, hψ]⟩ }
/-- Canonical representative-independent type of edges of a cladogram `X : Cladogram L`. -/
def Edge {L : Finset α} (X : Cladogram L) : Type _ := Quotient (edgeRepSetoid X)
/-- Canonical equivalence between `G.edgeSet` and `X.Edge` whenever `Cladogram.mk G hG = X`. -/
noncomputable def edgeEquivOfMk {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    {hG : IsCladogramGraph L G} {X : Cladogram L} (h : mk G hG = X) : G.edgeSet ≃ X.Edge where
  toFun e := Quotient.mk (edgeRepSetoid X) ⟨⟨⟨G, hG⟩, e⟩, h⟩
  invFun := Quotient.lift
    (fun p ↦ (Classical.choice (mk_eq_mk_iff.mp (p.property.trans h.symm))).mapEdge p.val.2)
    (fun p₁ p₂ ⟨ψ, hψ⟩ ↦ by
      let φ₁ : LeafFixingIso p₁.val.1.val G :=
        Classical.choice (mk_eq_mk_iff.mp (p₁.property.trans h.symm))
      let φ₂ : LeafFixingIso p₂.val.1.val G :=
        Classical.choice (mk_eq_mk_iff.mp (p₂.property.trans h.symm))
      have hsub : ψ.trans φ₂ = φ₁ := (LeafFixingIso.subsingleton p₁.val.1.property hG).elim _ _
      change φ₁.mapEdge p₁.val.2 = φ₂.mapEdge p₂.val.2; rw [← hψ, ← hsub]; simp)
  left_inv e := by
    let φ : LeafFixingIso G G := Classical.choice (mk_eq_mk_iff.mp (h.trans h.symm))
    change φ.mapEdge e = e; rw [LeafFixingIso.eq_refl hG φ]; simp
  right_inv := Quotient.ind fun p ↦ by
    let φ : LeafFixingIso p.val.1.val G :=
      Classical.choice (mk_eq_mk_iff.mp (p.property.trans h.symm))
    refine Quotient.sound ⟨φ.symm, ?_⟩
    change φ.symm.mapEdge (φ.mapEdge p.val.2) = p.val.2; simp
/-- Coherence of `Cladogram.edgeEquivOfMk` under any leaf-fixing isomorphism `φ`. -/
@[grind =] theorem edgeEquivOfMk_comp_mapEdge {L : Finset α}
    {G₁ G₂ : SimpleGraph (CladogramVert L)}
    {hG₁ : IsCladogramGraph L G₁} {hG₂ : IsCladogramGraph L G₂}
    {X : Cladogram L} (h₁ : mk G₁ hG₁ = X) (h₂ : mk G₂ hG₂ = X)
    (φ : LeafFixingIso G₁ G₂) (e : G₁.edgeSet) :
    edgeEquivOfMk h₂ (φ.mapEdge e) = edgeEquivOfMk h₁ e := Quotient.sound ⟨φ.symm, by simp⟩
private lemma edgeEquivOfMk_heq_of_graph_eq {L : Finset α} {G₁ G₂ : SimpleGraph (CladogramVert L)}
    {hG₁ : IsCladogramGraph L G₁} {hG₂ : IsCladogramGraph L G₂}
    {X₁ X₂ : Cladogram L} (h₁ : mk G₁ hG₁ = X₁) (h₂ : mk G₂ hG₂ = X₂)
    {e₁ : G₁.edgeSet} {e₂ : G₂.edgeSet} (hG : G₁ = G₂) (he : e₁.val = e₂.val) :
    HEq (edgeEquivOfMk h₁ e₁) (edgeEquivOfMk h₂ e₂) := by
  subst hG; subst h₁; subst h₂
  have hhG : hG₁ = hG₂ := Subsingleton.elim _ _; subst hhG
  exact heq_of_eq (congrArg (edgeEquivOfMk rfl) (Subtype.ext he))
/-- Edge equivalence with `X.reprGraph.edgeSet`. -/
noncomputable def reprEdgeEquiv {L : Finset α} (X : Cladogram L) :
    X.reprGraph.edgeSet ≃ X.Edge := edgeEquivOfMk X.mk_reprGraph
/-- `X.Edge` is finite for every `X : Cladogram L`. -/
instance instFiniteEdge {L : Finset α} (X : Cladogram L) : Finite X.Edge :=
  Finite.of_equiv X.reprGraph.edgeSet X.reprEdgeEquiv
/-- Classical `Fintype` instance on `X.Edge`. -/
noncomputable instance instFintypeEdge {L : Finset α} (X : Cladogram L) : Fintype X.Edge :=
  Fintype.ofFinite X.Edge
/-- Classical `DecidableEq` instance on `X.Edge`. -/
noncomputable instance instDecidableEqEdge {L : Finset α} (X : Cladogram L) :
    DecidableEq X.Edge := Classical.decEq X.Edge
/-- Every cladogram `X : Cladogram L` has `2 * #L - 3` canonical edges. -/
theorem card_edge {L : Finset α} (X : Cladogram L) : Fintype.card X.Edge = 2 * #L - 3 := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr X.reprEdgeEquiv,
    X.isCladogramGraph_reprGraph.natCard_edgeSet]
/-- Canonical edge equivalence `X.Edge ≃ (X.cast h).Edge` induced by `L₁ = L₂`. -/
def castEdge {L₁ L₂ : Finset α} (h : L₁ = L₂) (X : Cladogram L₁) :
    X.Edge ≃ (X.cast h).Edge := by subst h; exact Equiv.refl X.Edge
@[simp] theorem castEdge_rfl {L : Finset α} (X : Cladogram L) :
    castEdge rfl X = Equiv.refl X.Edge := rfl
/-- Graph-level compatibility of `castEdge` with `edgeEquivOfMk` and `cladogramVertCast`. -/
theorem castEdge_edgeEquivOfMk {L₁ L₂ : Finset α} (h : L₁ = L₂)
    {G : SimpleGraph (CladogramVert L₁)} {hG : IsCladogramGraph L₁ G}
    {X : Cladogram L₁} (hmk : mk G hG = X) (e : G.edgeSet) : castEdge h X (edgeEquivOfMk hmk e) =
      edgeEquivOfMk (G := G.map (cladogramVertCast h).toEmbedding)
        (hG := hG.map_cladogramVertCast h)
        ((cast_mk h G hG).symm.trans (congrArg (cast h) hmk))
        ((Iso.map (cladogramVertCast h) G).mapEdgeSet e) := by
  subst h
  exact (edgeEquivOfMk_comp_mapEdge hmk ((cast_mk rfl G hG).symm.trans (congrArg _ hmk))
    ⟨Iso.map (cladogramVertCast rfl) G, fun _ ↦ rfl⟩ e).symm

end CanonicalEdges

end Cladogram

/-! ### 4. Leaf-Edge Surgery and Sigma Equivalence -/

/-- Auxiliary graph on `V ⊕ Bool` subdividing edge `e` by `.inr false` and attaching pendant leaf
`.inr true` to `.inr false`. -/
def insertLeafAux {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet) : SimpleGraph (V ⊕ Bool) where
  Adj w₁ w₂ := w₁.casesOn
    (fun u ↦ w₂.casesOn (fun v ↦ G'.Adj u v ∧ s(u, v) ≠ e.val) (fun b ↦ b = false ∧ u ∈ e.val))
    (fun b₁ ↦ w₂.casesOn (fun v ↦ b₁ = false ∧ v ∈ e.val) (fun b₂ ↦ b₁ ≠ b₂))
  symm := ⟨fun w₁ w₂ ↦ by
    cases w₁ <;> cases w₂ <;>
      exact fun h ↦ by dsimp only at h ⊢; simp_all [adj_comm, Sym2.eq_swap, ne_comm]⟩
  loopless := ⟨fun w ↦ by cases w <;> exact fun h ↦ by dsimp only at h; simp_all⟩
@[simp] private lemma insertLeafAux_adj_inl_inl {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet)
    (u v : V) : (insertLeafAux G' e).Adj (.inl u) (.inl v) ↔ G'.Adj u v ∧ s(u, v) ≠ e.val := Iff.rfl
@[simp] private lemma insertLeafAux_adj_inl_inr {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet)
    (u : V) (b : Bool) :
    (insertLeafAux G' e).Adj (.inl u) (.inr b) ↔ b = false ∧ u ∈ e.val := Iff.rfl
@[simp] private lemma insertLeafAux_adj_inr_inl {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet)
    (b : Bool) (v : V) :
    (insertLeafAux G' e).Adj (.inr b) (.inl v) ↔ b = false ∧ v ∈ e.val := Iff.rfl
@[simp] private lemma insertLeafAux_adj_inr_inr {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet)
    (b₁ b₂ : Bool) : (insertLeafAux G' e).Adj (.inr b₁) (.inr b₂) ↔ b₁ ≠ b₂ := Iff.rfl

private lemma insertLeafAux_inj {V : Type*} {G₁ G₂ : SimpleGraph V} {e₁ : G₁.edgeSet}
    {e₂ : G₂.edgeSet} (h : insertLeafAux G₁ e₁ = insertLeafAux G₂ e₂) :
    G₁ = G₂ ∧ e₁.val = e₂.val := by
  have he : e₁.val = e₂.val := Sym2.ext fun u ↦ by
    simpa using congrArg (fun H : SimpleGraph (V ⊕ Bool) ↦ H.Adj (.inl u) (.inr false)) h
  refine ⟨SimpleGraph.ext <| funext₂ fun u v ↦ propext ?_, he⟩
  by_cases huv : s(u, v) = e₁.val
  · have h1 : G₁.Adj u v := G₁.mem_edgeSet.mp (huv ▸ e₁.property)
    have h2 : G₂.Adj u v := G₂.mem_edgeSet.mp ((huv.trans he) ▸ e₂.property)
    exact iff_of_true h1 h2
  · have hadj : (insertLeafAux G₁ e₁).Adj (.inl u) (.inl v) ↔
        (insertLeafAux G₂ e₂).Adj (.inl u) (.inl v) := by rw [h]
    have huv2 : s(u, v) ≠ e₂.val := he ▸ huv
    simpa [huv, huv2] using hadj

private lemma insertLeafAux_connected {V : Type*} {G' : SimpleGraph V} (hconn : G'.Connected)
    (e : G'.edgeSet) : (insertLeafAux G' e).Connected := by
  rcases e with ⟨e₀, he₀⟩; induction e₀ with | mk a b =>
  have hstep : ∀ {u v : V}, G'.Adj u v →
      (insertLeafAux G' ⟨s(a, b), he₀⟩).Reachable (.inl u) (.inl v) := fun {u v} huv ↦ by
    by_cases hne : s(u, v) = s(a, b)
    · have hu : (insertLeafAux G' ⟨s(a, b), he₀⟩).Adj (.inl u) (.inr false) :=
        ⟨rfl, show u ∈ s(a, b) from hne ▸ Sym2.mem_mk_left u v⟩
      have hv : (insertLeafAux G' ⟨s(a, b), he₀⟩).Adj (.inr false) (.inl v) :=
        ⟨rfl, show v ∈ s(a, b) from hne ▸ Sym2.mem_mk_right u v⟩
      exact hu.reachable.trans hv.reachable
    · exact Adj.reachable (G := insertLeafAux G' ⟨s(a, b), he₀⟩) ⟨huv, hne⟩
  have hwalk : ∀ {u v : V}, G'.Walk u v →
      (insertLeafAux G' ⟨s(a, b), he₀⟩).Reachable (.inl u) (.inl v) := by
    intro u v p; induction p with | nil => exact .refl _ | cons h _ ih => exact (hstep h).trans ih
  have _ : Nonempty (V ⊕ Bool) := ⟨.inl a⟩
  have h0 : ∀ w, (insertLeafAux G' ⟨s(a, b), he₀⟩).Reachable (.inl a) w := by
    have ha : (insertLeafAux G' ⟨s(a, b), he₀⟩).Adj (.inl a) (.inr false) :=
      ⟨rfl, Sym2.mem_mk_left a b⟩
    have hft : (insertLeafAux G' ⟨s(a, b), he₀⟩).Adj (.inr false) (.inr true) := Bool.false_ne_true
    rintro (u | (_ | _))
    exacts [hwalk (hconn a u).some, ha.reachable, ha.reachable.trans hft.reachable]
  exact ⟨fun w₁ w₂ ↦ (h0 w₁).symm.trans (h0 w₂)⟩

private lemma connected_of_insertLeafAux_connected {V : Type*} {G' : SimpleGraph V}
    (e : G'.edgeSet) (hconn : (insertLeafAux G' e).Connected) : G'.Connected := by
  rcases e with ⟨e₀, he₀⟩; induction e₀ with | mk a b =>
  let proj : V ⊕ Bool → V | .inl x => x | .inr _ => a
  have hadj : ∀ {w₁ w₂ : V ⊕ Bool},
      (insertLeafAux G' ⟨s(a, b), he₀⟩).Adj w₁ w₂ → G'.Reachable (proj w₁) (proj w₂) := by
    rintro (x | b₁) (y | b₂) h
    exacts [h.1.reachable, (Sym2.mem_iff.mp h.2).elim (fun hx ↦ hx ▸ .refl a)
      (fun hx ↦ hx ▸ he₀.symm.reachable), (Sym2.mem_iff.mp h.2).elim (fun hy ↦ hy ▸ .refl a)
      (fun hy ↦ hy ▸ he₀.reachable), .refl a]
  have hwalk : ∀ {w₁ w₂ : V ⊕ Bool},
      (insertLeafAux G' ⟨s(a, b), he₀⟩).Walk w₁ w₂ → G'.Reachable (proj w₁) (proj w₂) := by
    intro w₁ w₂ p; induction p with | nil => exact .refl _ | cons h _ ih => exact (hadj h).trans ih
  have _ : Nonempty V := ⟨a⟩; exact ⟨fun u v ↦ hwalk (hconn (.inl u) (.inl v)).some⟩

private lemma ncard_neighborSet_insertLeafAux {V : Type*} [Finite V] {G' : SimpleGraph V}
    (e : G'.edgeSet) : ((insertLeafAux G' e).neighborSet (.inr true)).ncard = 1 ∧
      ((insertLeafAux G' e).neighborSet (.inr false)).ncard = 3 ∧
      ∀ u : V, ((insertLeafAux G' e).neighborSet (.inl u)).ncard = (G'.neighborSet u).ncard := by
  classical
  rcases e with ⟨e₀, he₀⟩; induction e₀ with | mk a b =>
  let H := insertLeafAux G' ⟨s(a, b), he₀⟩
  have htrue : H.neighborSet (.inr true) = {.inr false} := by
    ext (x | (_ | _)) <;> simp [H]
  have hfalse : H.neighborSet (.inr false) = {.inl a, .inl b, .inr true} := by
    ext (x | (_ | _)) <;> simp [H, Sym2.mem_iff]
  refine ⟨by rw [htrue, Set.ncard_singleton], ?_, fun u ↦ ?_⟩
  · rw [hfalse, Set.ncard_insert_of_notMem (by simp [G'.ne_of_adj he₀]),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  · by_cases hu : u ∈ s(a, b)
    · obtain ⟨c, huc_eq, huc_adj⟩ : ∃ c : V, s(u, c) = s(a, b) ∧ G'.Adj u c :=
        (Sym2.mem_iff.mp hu).elim (fun h ↦ ⟨b, h ▸ rfl, h ▸ he₀⟩)
          fun h ↦ ⟨a, h ▸ Sym2.eq_swap, h ▸ he₀.symm⟩
      have hset : H.neighborSet (.inl u) =
          insert (.inr false) (Sum.inl '' (G'.neighborSet u \ {c})) := by
        ext (y | d)
        · simp only [H, mem_neighborSet, insertLeafAux_adj_inl_inl, Set.mem_insert_iff,
            reduceCtorEq, false_or, Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_sdiff,
            Set.mem_singleton_iff, ← huc_eq, ne_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hyc ↦ h2 (hyc ▸ rfl)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ ?_⟩⟩
          rcases Sym2.eq_iff.mp h with ⟨_, hyc⟩ | ⟨huy, hcu⟩
          · exact h2 hyc
          · rw [← huy, ← hcu] at huc_adj; exact G'.loopless.irrefl y huc_adj
        · cases d <;> simp [H, hu]
      rw [hset, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_sdiff_singleton_of_mem huc_adj]
      have : 1 ≤ (G'.neighborSet u).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, huc_adj⟩
      omega
    · have hset : H.neighborSet (.inl u) = Sum.inl '' G'.neighborSet u := by
        ext (y | d)
        · simp only [H, mem_neighborSet, insertLeafAux_adj_inl_inl, Set.mem_image, Sum.inl.injEq,
            exists_eq_right]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ hu (heq ▸ Sym2.mem_mk_left u y)⟩⟩
        · cases d <;> simp [H, hu]
      rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Any simple graph on `CladogramVert L'` possessing an edge satisfies `2 ≤ #L'`. -/
theorem two_le_card_of_mem_edgeSet {α : Type*} {L' : Finset α}
    {G' : SimpleGraph (CladogramVert L')} (e : G'.edgeSet) : 2 ≤ #L' := by
  rcases e with ⟨e₀, he₀⟩; induction e₀ with | mk u v =>
  have hcard : 2 ≤ Fintype.card (CladogramVert L') :=
    Fintype.one_lt_card_iff.mpr ⟨u, v, G'.ne_of_adj he₀⟩
  change 2 ≤ Fintype.card ({a : α // a ∈ L'} ⊕ Fin (#L' - 2)) at hcard
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hcard; omega

section SurgeryGraphs
variable {α : Type*} [DecidableEq α]

/-- Embedding of old cladogram vertices `CladogramVert L'` into `CladogramVert (insert ℓ L')`. -/
def insertLeafOldVert {L' : Finset α} {ℓ : α} (hℓ : ℓ ∉ L') :
    CladogramVert L' ↪ CladogramVert (insert ℓ L') where
  toFun
    | .inl x => .inl ⟨x.val, Finset.mem_insert_of_mem x.property⟩
    | .inr i => .inr ⟨i.val, by rw [Finset.card_insert_of_notMem hℓ]; omega⟩
  inj' := by
    rintro (x | i) (y | j) h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact congrArg Sum.inr (Fin.ext h)
@[simp, grind =] theorem insertLeafOldVert_inl {L' : Finset α} {ℓ : α} (hℓ : ℓ ∉ L')
    (x : {a : α // a ∈ L'}) :
    insertLeafOldVert hℓ (.inl x) = .inl ⟨x.val, Finset.mem_insert_of_mem x.property⟩ := rfl
@[simp, grind =] theorem insertLeafOldVert_inr {L' : Finset α} {ℓ : α} (hℓ : ℓ ∉ L')
    (i : Fin (#L' - 2)) :
    insertLeafOldVert hℓ (.inr i) =
      .inr ⟨i.val, by rw [Finset.card_insert_of_notMem hℓ]; omega⟩ := rfl
/-- The newly inserted leaf vertex `.inl ⟨ℓ, ...⟩` in `CladogramVert (insert ℓ L')`. -/
def insertLeafNewLeaf (L' : Finset α) (ℓ : α) : CladogramVert (insert ℓ L') :=
  .inl ⟨ℓ, Finset.mem_insert_self ℓ L'⟩
/-- The newly created internal vertex `.inr ⟨#L' - 2, ...⟩` in `CladogramVert (insert ℓ L')`. -/
def insertLeafNewInternal {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α} (hℓ : ℓ ∉ L') :
    CladogramVert (insert ℓ L') := .inr ⟨#L' - 2, by rw [Finset.card_insert_of_notMem hℓ]; omega⟩

/-- Three-piece equivalence decomposing `CladogramVert (insert ℓ L')` into old vertices
(`.inl u`), the new internal vertex (`.inr false`), and the new leaf (`.inr true`). -/
noncomputable def insertLeafVertEquiv {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α} (hℓ : ℓ ∉ L') :
    CladogramVert L' ⊕ Bool ≃ CladogramVert (insert ℓ L') :=
  let fn : CladogramVert L' ⊕ Bool → CladogramVert (insert ℓ L')
    | .inl u => insertLeafOldVert hℓ u | .inr false => insertLeafNewInternal hL' hℓ
    | .inr true => insertLeafNewLeaf L' ℓ
  have h1 : ∀ u, fn (.inl u) ≠ fn (.inr false) := by
    rintro (_ | _) h <;> [cases h; (simp only [fn, insertLeafOldVert, Function.Embedding.coeFn_mk,
      insertLeafNewInternal, Sum.inr.injEq, Fin.mk.injEq] at h; omega)]
  have h2 : ∀ u, fn (.inl u) ≠ fn (.inr true) := by
    rintro (⟨_, ha⟩ | _) h <;> [exact hℓ ((Subtype.mk.inj (Sum.inl.inj h)) ▸ ha); cases h]
  Equiv.ofBijective fn <| (Fintype.bijective_iff_injective_and_card fn).mpr ⟨by
    rintro (u | (_ | _)) (v | (_ | _)) h <;> first
    | exact congrArg Sum.inl ((insertLeafOldVert hℓ).injective h)
    | exact (h1 _ h).elim | exact (h1 _ h.symm).elim | exact (h2 _ h).elim
    | exact (h2 _ h.symm).elim | (cases h; done) | rfl, by
    rw [Fintype.card_sum, Fintype.card_bool, card_cladogramVert hL',
      card_cladogramVert (by rw [Finset.card_insert_of_notMem hℓ]; omega),
      Finset.card_insert_of_notMem hℓ]; omega⟩

@[simp, grind =] theorem insertLeafVertEquiv_inl {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α}
    (hℓ : ℓ ∉ L') (u : CladogramVert L') :
    insertLeafVertEquiv hL' hℓ (.inl u) = insertLeafOldVert hℓ u := rfl
@[simp, grind =] theorem insertLeafVertEquiv_inr_false {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α}
    (hℓ : ℓ ∉ L') : insertLeafVertEquiv hL' hℓ (.inr false) = insertLeafNewInternal hL' hℓ := rfl
@[simp, grind =] theorem insertLeafVertEquiv_inr_true {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α}
    (hℓ : ℓ ∉ L') : insertLeafVertEquiv hL' hℓ (.inr true) = insertLeafNewLeaf L' ℓ := rfl

@[simp] private lemma insertLeafVertEquiv_symm_old {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α}
    (hℓ : ℓ ∉ L') (u : CladogramVert L') :
    (insertLeafVertEquiv hL' hℓ).symm (insertLeafOldVert hℓ u) = .inl u :=
  (insertLeafVertEquiv hL' hℓ).symm_apply_eq.mpr rfl
@[simp] private lemma insertLeafVertEquiv_symm_newInternal {L' : Finset α} (hL'₁ hL'₂ : 2 ≤ #L')
    {ℓ : α} (hℓ : ℓ ∉ L') :
    (insertLeafVertEquiv hL'₁ hℓ).symm (insertLeafNewInternal hL'₂ hℓ) = .inr false :=
  (insertLeafVertEquiv hL'₁ hℓ).symm_apply_eq.mpr rfl
@[simp] private lemma insertLeafVertEquiv_symm_newLeaf {L' : Finset α} (hL' : 2 ≤ #L') {ℓ : α}
    (hℓ : ℓ ∉ L') : (insertLeafVertEquiv hL' hℓ).symm (insertLeafNewLeaf L' ℓ) = .inr true :=
  (insertLeafVertEquiv hL' hℓ).symm_apply_eq.mpr rfl

/-- Graph-level leaf insertion: subdivide edge `e` of `G'` by `insertLeafNewInternal` and attach
`insertLeafNewLeaf L' ℓ` to that subdivision vertex. -/
noncomputable def insertLeafGraph {L' : Finset α} (G' : SimpleGraph (CladogramVert L')) {ℓ : α}
    (hℓ : ℓ ∉ L') (e : G'.edgeSet) : SimpleGraph (CladogramVert (insert ℓ L')) :=
  (insertLeafAux G' e).comap (insertLeafVertEquiv (two_le_card_of_mem_edgeSet e) hℓ).symm

/-- Definitional characterization of `insertLeafGraph`. -/
theorem insertLeafGraph_def {L' : Finset α} (G' : SimpleGraph (CladogramVert L')) {ℓ : α}
    (hℓ : ℓ ∉ L') (e : G'.edgeSet) : insertLeafGraph G' hℓ e =
      (insertLeafAux G' e).comap (insertLeafVertEquiv (two_le_card_of_mem_edgeSet e) hℓ).symm := rfl

@[simp, grind =] theorem insertLeafGraph_adj_old_old {L' : Finset α}
    (G' : SimpleGraph (CladogramVert L')) {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet)
    (u v : CladogramVert L') :
    (insertLeafGraph G' hℓ e).Adj (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v) ↔
      G'.Adj u v ∧ s(u, v) ≠ e.val := by simp [insertLeafGraph_def]

@[simp, grind =] theorem insertLeafGraph_adj_old_newInternal {L' : Finset α} (hL' : 2 ≤ #L')
    (G' : SimpleGraph (CladogramVert L')) {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet)
    (u : CladogramVert L') :
    (insertLeafGraph G' hℓ e).Adj (insertLeafOldVert hℓ u) (insertLeafNewInternal hL' hℓ) ↔
      u ∈ e.val := by simp [insertLeafGraph_def]

@[simp, grind =] theorem insertLeafGraph_adj_newInternal_old {L' : Finset α} (hL' : 2 ≤ #L')
    (G' : SimpleGraph (CladogramVert L')) {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet)
    (u : CladogramVert L') :
    (insertLeafGraph G' hℓ e).Adj (insertLeafNewInternal hL' hℓ) (insertLeafOldVert hℓ u) ↔
      u ∈ e.val := by simp [insertLeafGraph_def]

@[simp, grind =] theorem insertLeafGraph_adj_newLeaf_right {L' : Finset α} (hL' : 2 ≤ #L')
    (G' : SimpleGraph (CladogramVert L')) {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet)
    (y : CladogramVert (insert ℓ L')) : (insertLeafGraph G' hℓ e).Adj (insertLeafNewLeaf L' ℓ) y ↔
      y = insertLeafNewInternal hL' hℓ := by
  let hL0 := two_le_card_of_mem_edgeSet e
  have heq : insertLeafNewInternal hL' hℓ = insertLeafVertEquiv hL0 hℓ (.inr false) := rfl
  obtain ⟨u | b, rfl⟩ := (insertLeafVertEquiv hL0 hℓ).surjective y
  · rw [heq, (insertLeafVertEquiv hL0 hℓ).injective.eq_iff]
    simp [insertLeafGraph_def]
  · rw [heq, (insertLeafVertEquiv hL0 hℓ).injective.eq_iff]
    cases b <;> simp [insertLeafGraph_def]

@[simp, grind =] theorem insertLeafGraph_adj_newLeaf_left {L' : Finset α} (hL' : 2 ≤ #L')
    (G' : SimpleGraph (CladogramVert L')) {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet)
    (x : CladogramVert (insert ℓ L')) : (insertLeafGraph G' hℓ e).Adj x (insertLeafNewLeaf L' ℓ) ↔
      x = insertLeafNewInternal hL' hℓ := by rw [adj_comm, insertLeafGraph_adj_newLeaf_right]

/-- Subdividing any edge `e` of a cladogram graph `G'` and attaching a fresh leaf `ℓ ∉ L'` yields
a cladogram graph on `insert ℓ L'`. -/
theorem isCladogramGraph_insertLeafGraph {L' : Finset α} {G' : SimpleGraph (CladogramVert L')}
    (hG' : IsCladogramGraph L' G') {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet) :
    IsCladogramGraph (insert ℓ L') (insertLeafGraph G' hℓ e) := by
  let hL' := two_le_card_of_mem_edgeSet e
  let iso : insertLeafAux G' e ≃g insertLeafGraph G' hℓ e :=
    (Iso.comap (insertLeafVertEquiv hL' hℓ).symm (insertLeafAux G' e)).symm
  obtain ⟨htrue, hfalse, hold⟩ := ncard_neighborSet_insertLeafAux e
  refine isCladogramGraph_of_connected_of_ncard_neighborSet
    (by rw [Finset.card_insert_of_notMem hℓ]; have := hG'.two_le_card; omega)
    (iso.connected_iff.mp (insertLeafAux_connected hG'.isTree.connected e))
    (fun ⟨a, ha⟩ ↦ ?_) (fun ⟨k, hk⟩ ↦ ?_)
  · by_cases haℓ : a = ℓ
    · subst haℓ; exact (ncard_neighborSet_iso iso (.inr true)).trans htrue
    · exact (ncard_neighborSet_iso iso
        (.inl (.inl ⟨a, (Finset.mem_insert.mp ha).resolve_left haℓ⟩))).trans
        ((hold _).trans (hG'.ncard_neighborSet_inl _))
  · by_cases hk' : k < #L' - 2
    · exact (ncard_neighborSet_iso iso (.inl (.inr ⟨k, hk'⟩))).trans
        ((hold _).trans (hG'.ncard_neighborSet_inr _))
    · have hkeq : k = #L' - 2 := by rw [Finset.card_insert_of_notMem hℓ] at hk; omega
      have heq : (.inr ⟨k, hk⟩ : CladogramVert (insert ℓ L')) = iso (.inr false) := by
        change (.inr ⟨k, hk⟩ : CladogramVert (insert ℓ L')) = insertLeafNewInternal hL' hℓ
        simp [insertLeafNewInternal, hkeq]
      rw [heq, ncard_neighborSet_iso iso, hfalse]

/-- Order-preserving embedding of `CladogramVert (L.erase ℓ.1)` into `CladogramVert L` skipping
leaf `.inl ℓ` and internal vertex `.inr i₀`. -/
def removeLeafVertEmb {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (i₀ : Fin (#L - 2)) : CladogramVert (L.erase ℓ.val) ↪ CladogramVert L where
  toFun
    | .inl a => .inl ⟨a.val, Finset.mem_of_mem_erase a.property⟩
    | .inr j => .inr ⟨if j.val < i₀.val then j.val else j.val + 1, by
        have hce : #(L.erase ℓ.val) = #L - 1 := Finset.card_erase_of_mem ℓ.property
        have hj : j.val < #L - 3 := by have := j.isLt; omega
        split_ifs <;> omega⟩
  inj' := by
    rintro (a | ⟨j₁, hj₁⟩) (b | ⟨j₂, hj₂⟩) h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · refine congrArg Sum.inr (Fin.ext ?_)
      change (if j₁ < i₀.val then j₁ else j₁ + 1) = (if j₂ < i₀.val then j₂ else j₂ + 1) at h
      change j₁ = j₂; split_ifs at h <;> omega

@[simp, grind =] theorem removeLeafVertEmb_inl {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (i₀ : Fin (#L - 2)) (a : {x : α // x ∈ L.erase ℓ.val}) :
    removeLeafVertEmb hL ℓ i₀ (.inl a) = .inl ⟨a.val, Finset.mem_of_mem_erase a.property⟩ := rfl
theorem removeLeafVertEmb_inr_val {L : Finset α} (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (i₀ : Fin (#L - 2)) (j : Fin (#(L.erase ℓ.val) - 2)) :
    ∃ k, removeLeafVertEmb hL ℓ i₀ (.inr j) = .inr k ∧
      k.val = if j.val < i₀.val then j.val else j.val + 1 := ⟨_, rfl, rfl⟩

/-- Three-piece equivalence decomposing `CladogramVert L` into `removeLeafVertEmb` (`.inl u`),
`.inr i₀` (`.inr false`), and `.inl ℓ` (`.inr true`). -/
noncomputable def removeLeafVertEquiv {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (i₀ : Fin (#L - 2)) : CladogramVert (L.erase ℓ.val) ⊕ Bool ≃ CladogramVert L :=
  let fn : CladogramVert (L.erase ℓ.val) ⊕ Bool → CladogramVert L
    | .inl u => removeLeafVertEmb hL ℓ i₀ u | .inr false => .inr i₀ | .inr true => .inl ℓ
  have h1 : ∀ u, fn (.inl u) ≠ fn (.inr false) := by
    rintro (_ | j) h; · cases h
    obtain ⟨k, hk, hkv⟩ := removeLeafVertEmb_inr_val hL ℓ i₀ j
    have heq := congrArg Fin.val (Sum.inr.inj (hk.symm.trans h)); rw [hkv] at heq
    split_ifs at heq <;> omega
  have h2 : ∀ u, fn (.inl u) ≠ fn (.inr true) := by
    rintro (⟨_, ha⟩ | _) h <;>
      [exact Finset.ne_of_mem_erase ha (congrArg Subtype.val (Sum.inl.inj h)); cases h]
  Equiv.ofBijective fn <| (Fintype.bijective_iff_injective_and_card fn).mpr ⟨by
    rintro (u | (_ | _)) (v | (_ | _)) h <;> first
    | exact congrArg Sum.inl ((removeLeafVertEmb hL ℓ i₀).injective h)
    | exact (h1 _ h).elim | exact (h1 _ h.symm).elim | exact (h2 _ h).elim
    | exact (h2 _ h.symm).elim | (cases h; done) | rfl, by
    have hcard : #(L.erase ℓ.val) = #L - 1 := Finset.card_erase_of_mem ℓ.property
    rw [Fintype.card_sum, Fintype.card_bool, card_cladogramVert (by omega),
      card_cladogramVert (by omega), hcard]; omega⟩

@[simp, grind =] theorem removeLeafVertEquiv_inl {L : Finset α} (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (i₀ : Fin (#L - 2)) (u : CladogramVert (L.erase ℓ.val)) :
    removeLeafVertEquiv hL ℓ i₀ (.inl u) = removeLeafVertEmb hL ℓ i₀ u := rfl
@[simp, grind =] theorem removeLeafVertEquiv_inr_false {L : Finset α} (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (i₀ : Fin (#L - 2)) :
    removeLeafVertEquiv hL ℓ i₀ (.inr false) = .inr i₀ := rfl
@[simp, grind =] theorem removeLeafVertEquiv_inr_true {L : Finset α} (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (i₀ : Fin (#L - 2)) :
    removeLeafVertEquiv hL ℓ i₀ (.inr true) = .inl ℓ := rfl

/-- The range of `removeLeafVertEmb hL ℓ i₀` is `{.inl ℓ, .inr i₀}ᶜ`. -/
theorem range_removeLeafVertEmb {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (i₀ : Fin (#L - 2)) :
    Set.range (removeLeafVertEmb hL ℓ i₀) = ({.inl ℓ, .inr i₀}ᶜ : Set (CladogramVert L)) := by
  have hne : ∀ (u : CladogramVert (L.erase ℓ.val)) (b : Bool),
      removeLeafVertEmb hL ℓ i₀ u ≠ removeLeafVertEquiv hL ℓ i₀ (.inr b) := fun u b h ↦ by
    have h' : removeLeafVertEquiv hL ℓ i₀ (.inl u) = removeLeafVertEquiv hL ℓ i₀ (.inr b) := h
    exact absurd ((removeLeafVertEquiv hL ℓ i₀).injective h') (by simp)
  ext w; obtain ⟨u | (_ | _), rfl⟩ := (removeLeafVertEquiv hL ℓ i₀).surjective w
  · exact iff_of_true ⟨u, rfl⟩ (by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne u true, hne u false⟩)
  · exact iff_of_false (fun ⟨u, hu⟩ ↦ hne u false hu) (by simp)
  · exact iff_of_false (fun ⟨u, hu⟩ ↦ hne u true hu) (by simp)

/-- Graph-level leaf removal: delete leaf `.inl ℓ` and suppress its unique internal neighbor
`i₀ := hG.leafInternalNeighbor hL ℓ` by connecting the other two neighbors of `.inr i₀`. -/
noncomputable def removeLeafGraph {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    SimpleGraph (CladogramVert (L.erase ℓ.val)) where
  Adj u v :=
    let i₀ := hG.leafInternalNeighbor hL ℓ; let emb := removeLeafVertEmb hL ℓ i₀
    G.Adj (emb u) (emb v) ∨ (u ≠ v ∧ G.Adj (.inr i₀) (emb u) ∧ G.Adj (.inr i₀) (emb v))
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inl h1.symm) fun ⟨hne, h1, h2⟩ ↦ .inr ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem removeLeafGraph_adj {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (u v : CladogramVert (L.erase ℓ.val)) : (removeLeafGraph hG hL ℓ).Adj u v ↔
      G.Adj (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) u)
          (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) v) ∨ (u ≠ v ∧
          G.Adj (.inr (hG.leafInternalNeighbor hL ℓ))
            (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) u) ∧
          G.Adj (.inr (hG.leafInternalNeighbor hL ℓ))
            (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) v)) := Iff.rfl

/-- Uniqueness of the suppressed edge in `removeLeafGraph hG hL ℓ`. -/
theorem existsUnique_removedEdgeGraph {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    ∃! e : (removeLeafGraph hG hL ℓ).edgeSet, ∀ u : CladogramVert (L.erase ℓ.val),
      u ∈ e.val ↔ G.Adj (.inr (hG.leafInternalNeighbor hL ℓ))
        (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) u) := by
  let i₀ := hG.leafInternalNeighbor hL ℓ; let emb := removeLeafVertEmb hL ℓ i₀
  let T₀ : Set (CladogramVert (L.erase ℓ.val)) := {u | G.Adj (.inr i₀) (emb u)}
  have himg : emb '' T₀ = G.neighborSet (.inr i₀) \ {.inl ℓ} := by
    ext w; simp only [Set.mem_image, T₀, Set.mem_ofPred_eq, mem_neighborSet, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hadj, hwu⟩ ↦ ⟨hwu ▸ hadj, fun h ↦ ?_⟩, fun ⟨hadj, hneℓ⟩ ↦ ?_⟩
    · have := (removeLeafVertEquiv hL ℓ i₀).injective
        (by simpa using hwu.trans h : removeLeafVertEquiv hL ℓ i₀ (.inl u) =
          removeLeafVertEquiv hL ℓ i₀ (.inr true)); cases this
    · obtain ⟨u, rfl⟩ : w ∈ Set.range emb := by rw [range_removeLeafVertEmb]; simp [hneℓ, hadj.ne']
      exact ⟨u, hadj, rfl⟩
  have hncard : T₀.ncard = 2 := by
    have h1 := congrArg Set.ncard himg
    rwa [Set.ncard_image_of_injective _ emb.injective,
      Set.ncard_sdiff_singleton_of_mem (hG.adj_leafInternalNeighbor hL ℓ).symm,
      hG.ncard_neighborSet_inr i₀] at h1
  obtain ⟨a, b, hab, hT₀⟩ := Set.ncard_eq_two.mp hncard
  have ha : G.Adj (.inr i₀) (emb a) := show a ∈ T₀ from hT₀ ▸ Set.mem_insert a {b}
  have hb : G.Adj (.inr i₀) (emb b) :=
    show b ∈ T₀ from hT₀ ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  refine ⟨⟨s(a, b), .inr ⟨hab, ha, hb⟩⟩, fun u ↦ ?_, fun e he ↦ Subtype.ext (Sym2.ext fun u ↦ ?_)⟩
  · change u ∈ s(a, b) ↔ u ∈ T₀; rw [hT₀, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  · rw [he u]; change u ∈ T₀ ↔ u ∈ s(a, b)
    rw [hT₀, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The distinguished edge in `removeLeafGraph hG hL ℓ` created by suppressing the internal
neighbor of `.inl ℓ`. -/
noncomputable def removedEdgeGraph {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    (removeLeafGraph hG hL ℓ).edgeSet := (existsUnique_removedEdgeGraph hG hL ℓ).choose

@[simp, grind =] theorem mem_removedEdgeGraph_iff {L : Finset α}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (u : CladogramVert (L.erase ℓ.val)) :
    u ∈ (removedEdgeGraph hG hL ℓ).val ↔
      G.Adj (.inr (hG.leafInternalNeighbor hL ℓ))
        (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) u) :=
  (existsUnique_removedEdgeGraph hG hL ℓ).choose_spec.1 u
private lemma mk_eq_removedEdgeGraph_iff {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (u v : CladogramVert (L.erase ℓ.val)) : s(u, v) = (removedEdgeGraph hG hL ℓ).val ↔
      u ≠ v ∧ G.Adj (.inr (hG.leafInternalNeighbor hL ℓ))
          (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) u) ∧
        G.Adj (.inr (hG.leafInternalNeighbor hL ℓ))
          (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) v) := by
  constructor
  · intro heq
    have hmem : s(u, v) ∈ (removeLeafGraph hG hL ℓ).edgeSet := by
      rw [heq]; exact (removedEdgeGraph hG hL ℓ).property
    refine ⟨(removeLeafGraph hG hL ℓ).ne_of_adj hmem, ?_, ?_⟩
    · rw [← mem_removedEdgeGraph_iff, ← heq]; exact Sym2.mem_mk_left u v
    · rw [← mem_removedEdgeGraph_iff, ← heq]; exact Sym2.mem_mk_right u v
  · rintro ⟨hne, hu, hv⟩
    rcases he : (removedEdgeGraph hG hL ℓ).val with ⟨a, b⟩
    have hu' : u ∈ s(a, b) := by
      have h := (mem_removedEdgeGraph_iff hG hL ℓ u).mpr hu; rwa [he] at h
    have hv' : v ∈ s(a, b) := by
      have h := (mem_removedEdgeGraph_iff hG hL ℓ v).mpr hv; rwa [he] at h
    rw [Sym2.mem_iff] at hu' hv'; rw [Sym2.eq_iff]
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all

private lemma comap_removeLeafVertEquiv_eq_insertLeafAux {L : Finset α}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) : G.comap (removeLeafVertEquiv hL ℓ (hG.leafInternalNeighbor hL ℓ)) =
      insertLeafAux (removeLeafGraph hG hL ℓ) (removedEdgeGraph hG hL ℓ) := by
  let i₀ := hG.leafInternalNeighbor hL ℓ
  have hnot_inl : ∀ u, ¬ G.Adj (.inl ℓ) (removeLeafVertEmb hL ℓ i₀ u) := fun u h ↦ by
    rw [hG.adj_inl_iff hL ℓ] at h
    have h' : removeLeafVertEquiv hL ℓ i₀ (.inl u) = removeLeafVertEquiv hL ℓ i₀ (.inr false) := h
    have := (removeLeafVertEquiv hL ℓ i₀).injective h'; cases this
  ext (u | b₁) (v | b₂)
  · simp only [comap_adj, removeLeafVertEquiv_inl, insertLeafAux_adj_inl_inl, removeLeafGraph_adj]
    refine ⟨fun hadj ↦ ⟨.inl hadj, fun heq ↦ ?_⟩, fun ⟨h, hnot⟩ ↦
      h.elim id fun h2 ↦ (hnot ((mk_eq_removedEdgeGraph_iff hG hL ℓ u v).mpr h2)).elim⟩
    obtain ⟨_, h1, h2⟩ := (mk_eq_removedEdgeGraph_iff hG hL ℓ u v).mp heq
    have hp1 : (Walk.cons hadj .nil).IsPath := Walk.IsPath.nil.cons (by simp [hadj.ne])
    have hp2 : (Walk.cons h1.symm (Walk.cons h2 .nil)).IsPath :=
      (Walk.IsPath.nil.cons (by simp [h2.ne])).cons (by simp [hadj.ne, h1.ne'])
    have hlen := congrArg Walk.length ((hG.isTree.uniquePath_eq_of_isPath hp1).trans
      (hG.isTree.uniquePath_eq_of_isPath hp2).symm)
    simp at hlen
  · cases b₂
    · simp only [comap_adj, removeLeafVertEquiv_inl, removeLeafVertEquiv_inr_false,
        insertLeafAux_adj_inl_inr, true_and, mem_removedEdgeGraph_iff]; exact adj_comm G _ _
    · simp only [comap_adj, removeLeafVertEquiv_inl, removeLeafVertEquiv_inr_true,
        insertLeafAux_adj_inl_inr, Bool.true_eq_false, false_and, iff_false]
      exact fun h ↦ hnot_inl u h.symm
  · cases b₁
    · simp only [comap_adj, removeLeafVertEquiv_inr_false, removeLeafVertEquiv_inl,
        insertLeafAux_adj_inr_inl, true_and, mem_removedEdgeGraph_iff]
    · simp only [comap_adj, removeLeafVertEquiv_inr_true, removeLeafVertEquiv_inl,
        insertLeafAux_adj_inr_inl, Bool.true_eq_false, false_and, iff_false]; exact hnot_inl v
  · cases b₁ <;> cases b₂ <;> simp [comap_adj, adj_comm, hG.adj_leafInternalNeighbor hL ℓ]

/-- Removing leaf `ℓ` from any cladogram graph `G` (`3 ≤ #L`) yields a cladogram graph on
`L.erase ℓ.1`. -/
theorem isCladogramGraph_removeLeafGraph {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    IsCladogramGraph (L.erase ℓ.val) (removeLeafGraph hG hL ℓ) := by
  let eqv := removeLeafVertEquiv hL ℓ (hG.leafInternalNeighbor hL ℓ)
  let G' := removeLeafGraph hG hL ℓ; let e₀ := removedEdgeGraph hG hL ℓ
  let iso : insertLeafAux G' e₀ ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ eq_iff_iff.mp
        (congrArg (fun H ↦ H.Adj a b) (comap_removeLeafVertEquiv_eq_insertLeafAux hG hL ℓ)) }
  obtain ⟨_, _, hold⟩ := ncard_neighborSet_insertLeafAux e₀
  refine isCladogramGraph_of_connected_of_ncard_neighborSet
    (by rw [Finset.card_erase_of_mem ℓ.property]; omega)
    (connected_of_insertLeafAux_connected e₀ (iso.connected_iff.mpr hG.isTree.connected))
    (fun x ↦ ?_) (fun j ↦ ?_)
  · rw [← hold (.inl x), ← ncard_neighborSet_iso iso (.inl (.inl x))]
    exact hG.ncard_neighborSet_inl ⟨x.val, Finset.mem_of_mem_erase x.property⟩
  · rw [← hold (.inr j), ← ncard_neighborSet_iso iso (.inl (.inr j))]
    obtain ⟨k, hk, _⟩ := removeLeafVertEmb_inr_val hL ℓ (hG.leafInternalNeighbor hL ℓ) j
    change (G.neighborSet
      (removeLeafVertEmb hL ℓ (hG.leafInternalNeighbor hL ℓ) (.inr j))).ncard = 3
    rw [hk]; exact hG.ncard_neighborSet_inr k

/-- Functoriality of `removeLeafGraph` and `removedEdgeGraph` under leaf-fixing isomorphisms. -/
theorem exists_leafFixingIso_removeLeafGraph {L : Finset α} {G₁ G₂ : SimpleGraph (CladogramVert L)}
    (hG₁ : IsCladogramGraph L G₁) (hG₂ : IsCladogramGraph L G₂) (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (φ : LeafFixingIso G₁ G₂) :
    ∃ φ' : LeafFixingIso (removeLeafGraph hG₁ hL ℓ) (removeLeafGraph hG₂ hL ℓ),
      φ'.mapEdge (removedEdgeGraph hG₁ hL ℓ) = removedEdgeGraph hG₂ hL ℓ := by
  let i₁ := hG₁.leafInternalNeighbor hL ℓ; let i₂ := hG₂.leafInternalNeighbor hL ℓ
  have hi₁₂ : φ (.inr i₁) = .inr i₂ := by
    obtain ⟨j, hj⟩ := φ.exists_inr_eq i₁
    have hadj : G₂.Adj (.inl ℓ) (.inr j) := by
      rw [← φ.map_inl ℓ, ← hj, φ.map_adj_iff]; exact hG₁.adj_leafInternalNeighbor hL ℓ
    rw [hj, hG₂.eq_leafInternalNeighbor_of_adj hL hadj]
  let emb₁ := removeLeafVertEmb hL ℓ i₁; let emb₂ := removeLeafVertEmb hL ℓ i₂
  have hmem : ∀ u, φ (emb₁ u) ∈ Set.range emb₂ := fun u ↦ by
    have hu : emb₁ u ∈ Set.range emb₁ := ⟨u, rfl⟩
    rw [range_removeLeafVertEmb, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu ⊢
    rwa [← φ.map_inl ℓ, ← hi₁₂, φ.injective.eq_iff, φ.injective.eq_iff]
  let f₀ : CladogramVert (L.erase ℓ.val) → CladogramVert (L.erase ℓ.val) := fun u ↦ (hmem u).choose
  have hf_comm : ∀ u, emb₂ (f₀ u) = φ (emb₁ u) := fun u ↦ (hmem u).choose_spec
  have hf_inj : Function.Injective f₀ := fun u v huv ↦
    emb₁.injective (φ.injective (by rw [← hf_comm u, ← hf_comm v, huv]))
  let f := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf_inj)
  let φ' : LeafFixingIso (removeLeafGraph hG₁ hL ℓ) (removeLeafGraph hG₂ hL ℓ) :=
    ⟨{ toEquiv := f
       map_rel_iff' := fun {u v} ↦ by
         simp only [removeLeafGraph_adj]
         change G₂.Adj (emb₂ (f₀ u)) (emb₂ (f₀ v)) ∨
             (f₀ u ≠ f₀ v ∧ G₂.Adj (.inr i₂) (emb₂ (f₀ u)) ∧ G₂.Adj (.inr i₂) (emb₂ (f₀ v))) ↔
           G₁.Adj (emb₁ u) (emb₁ v) ∨
             (u ≠ v ∧ G₁.Adj (.inr i₁) (emb₁ u) ∧ G₁.Adj (.inr i₁) (emb₁ v))
         rw [hf_comm u, hf_comm v, ← hi₁₂, φ.map_adj_iff, φ.map_adj_iff, φ.map_adj_iff,
           hf_inj.ne_iff] },
     fun x ↦ emb₂.injective (by
       change emb₂ (f₀ (.inl x)) = emb₂ (.inl x)
       rw [hf_comm]; simp [emb₁, emb₂])⟩
  refine ⟨φ', Subtype.ext (Sym2.ext fun v ↦ ?_)⟩
  obtain ⟨u, rfl⟩ := f.surjective v
  change φ' u ∈ Sym2.map φ' (removedEdgeGraph hG₁ hL ℓ).val ↔ f₀ u ∈ (removedEdgeGraph hG₂ hL ℓ).val
  rw [Sym2.mem_map]
  exact ⟨fun ⟨z, hz, hzu⟩ ↦ by
      obtain rfl := φ'.injective hzu; rw [mem_removedEdgeGraph_iff] at hz ⊢
      change G₂.Adj (.inr i₂) (emb₂ (f₀ z)); rwa [hf_comm, ← hi₁₂, φ.map_adj_iff],
    fun hv ↦ ⟨u, by
      rw [mem_removedEdgeGraph_iff] at hv ⊢; rwa [← φ.map_adj_iff, hi₁₂, ← hf_comm u], rfl⟩⟩

/-- Functoriality of `insertLeafGraph` under leaf-fixing isomorphisms. -/
theorem nonempty_leafFixingIso_insertLeafGraph {L' : Finset α}
    {G₁' G₂' : SimpleGraph (CladogramVert L')} {ℓ : α} (hℓ : ℓ ∉ L')
    {e₁ : G₁'.edgeSet} {e₂ : G₂'.edgeSet} (φ : LeafFixingIso G₁' G₂') (he : φ.mapEdge e₁ = e₂) :
    Nonempty (LeafFixingIso (insertLeafGraph G₁' hℓ e₁) (insertLeafGraph G₂' hℓ e₂)) := by
  let eqv₁ := insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₁) hℓ
  let eqv₂ := insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₂) hℓ
  let f := (eqv₁.symm.trans (Equiv.sumCongr φ.val.toEquiv (Equiv.refl Bool))).trans eqv₂
  have he_val : Sym2.map φ e₁.val = e₂.val := congrArg Subtype.val he
  have hmem : ∀ z, φ z ∈ e₂.val ↔ z ∈ e₁.val := fun z ↦ by
    rw [← he_val, Sym2.mem_map]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ φ.injective hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  refine ⟨⟨{ toEquiv := f, map_rel_iff' := fun {x y} ↦ ?_ }, fun ⟨a, ha⟩ ↦ ?_⟩⟩
  · obtain ⟨w₁, rfl⟩ := eqv₁.surjective x; obtain ⟨w₂, rfl⟩ := eqv₁.surjective y
    change (insertLeafAux G₂' e₂).Adj (eqv₂.symm (f (eqv₁ w₁))) (eqv₂.symm (f (eqv₁ w₂))) ↔
      (insertLeafAux G₁' e₁).Adj (eqv₁.symm (eqv₁ w₁)) (eqv₁.symm (eqv₁ w₂))
    simp only [f, Equiv.trans_apply, eqv₁.symm_apply_apply, eqv₂.symm_apply_apply]
    rcases w₁ with u | b₁ <;> rcases w₂ with v | b₂
    · simp [φ.map_adj_iff, ← he_val, ← Sym2.map_mk, (Sym2.map.injective φ.injective).ne_iff]
    · simp [hmem]
    · simp [hmem]
    · simp
  · by_cases haℓ : a = ℓ
    · subst haℓ
      change eqv₂ (Equiv.sumCongr φ.val.toEquiv (Equiv.refl Bool)
        (eqv₁.symm (insertLeafNewLeaf L' a))) = insertLeafNewLeaf L' a
      rw [insertLeafVertEquiv_symm_newLeaf]; rfl
    · have ha' : a ∈ L' := (Finset.mem_insert.mp ha).resolve_left haℓ
      change eqv₂ (Equiv.sumCongr φ.val.toEquiv (Equiv.refl Bool)
        (eqv₁.symm (insertLeafOldVert hℓ (.inl ⟨a, ha'⟩)))) = insertLeafOldVert hℓ (.inl ⟨a, ha'⟩)
      rw [insertLeafVertEquiv_symm_old, Equiv.sumCongr_apply, Sum.map_inl]
      change eqv₂ (.inl (φ (.inl ⟨a, ha'⟩))) = insertLeafOldVert hℓ (.inl ⟨a, ha'⟩)
      rw [φ.map_inl]; rfl

private lemma removeLeafGraph_and_edge_insertLeafGraph {L' : Finset α}
    {G' : SimpleGraph (CladogramVert L')} (hG' : IsCladogramGraph L' G')
    {ℓ : α} (hℓ : ℓ ∉ L') (e₀ : G'.edgeSet) (hL : 3 ≤ #(insert ℓ L')) :
    removeLeafGraph (isCladogramGraph_insertLeafGraph hG' hℓ e₀) hL
        ⟨ℓ, Finset.mem_insert_self ℓ L'⟩ =
      G'.map (cladogramVertCast (Finset.erase_insert hℓ).symm).toEmbedding ∧
    (removedEdgeGraph (isCladogramGraph_insertLeafGraph hG' hℓ e₀) hL
        ⟨ℓ, Finset.mem_insert_self ℓ L'⟩).val =
      Sym2.map (cladogramVertCast (Finset.erase_insert hℓ).symm) e₀.val := by
  let hG := isCladogramGraph_insertLeafGraph hG' hℓ e₀
  let ℓ₀ : {a : α // a ∈ insert ℓ L'} := ⟨ℓ, Finset.mem_insert_self ℓ L'⟩
  let hcast := (Finset.erase_insert hℓ).symm
  have hi₀ : hG.leafInternalNeighbor hL ℓ₀ =
      ⟨#L' - 2, by have := hG'.two_le_card; rw [Finset.card_insert_of_notMem hℓ]; omega⟩ := by
    symm; refine hG.eq_leafInternalNeighbor_of_adj hL ?_
    change (insertLeafGraph G' hℓ e₀).Adj (insertLeafNewLeaf L' ℓ)
      (insertLeafNewInternal hG'.two_le_card hℓ)
    rw [insertLeafGraph_adj_newLeaf_right]
  have heqv : ∀ w, removeLeafVertEquiv hL ℓ₀ (hG.leafInternalNeighbor hL ℓ₀) w =
      insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₀) hℓ
        (Equiv.sumCongr (cladogramVertCast hcast.symm) (Equiv.refl Bool) w) := by
    rintro ((⟨a, ha⟩ | ⟨j, hj⟩) | (_ | _))
    · simp [removeLeafVertEquiv_inl, removeLeafVertEmb_inl, insertLeafOldVert]
    · have hj' : j < #L' - 2 := by rw [Finset.erase_insert hℓ] at hj; exact hj
      have hlt : j < (hG.leafInternalNeighbor hL ℓ₀).val := by rw [hi₀]; exact hj'
      obtain ⟨k, hk, hkv⟩ := removeLeafVertEmb_inr_val hL ℓ₀ (hG.leafInternalNeighbor hL ℓ₀) ⟨j, hj⟩
      have h2 : insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₀) hℓ
          (Equiv.sumCongr (cladogramVertCast hcast.symm) (Equiv.refl Bool) (.inl (.inr ⟨j, hj⟩))) =
          .inr ⟨j, by rw [Finset.card_insert_of_notMem hℓ]; omega⟩ := by simp [insertLeafOldVert]
      rw [removeLeafVertEquiv_inl, hk, h2]; congr 1; ext; rw [hkv, ite_eq_left_iff]
      exact fun h ↦ (h hlt).elim
    · rw [removeLeafVertEquiv_inr_false, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        insertLeafVertEquiv_inr_false]
      exact congrArg Sum.inr (Fin.ext (by simp [hi₀]))
    · rw [removeLeafVertEquiv_inr_true, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        insertLeafVertEquiv_inr_true]; rfl
  refine insertLeafAux_inj (e₂ := (Iso.map (cladogramVertCast hcast) G').mapEdgeSet e₀) ?_
  rw [← comap_removeLeafVertEquiv_eq_insertLeafAux hG hL ℓ₀]; ext w₁ w₂
  change (insertLeafAux G' e₀).Adj ((insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₀) hℓ).symm
        (removeLeafVertEquiv hL ℓ₀ (hG.leafInternalNeighbor hL ℓ₀) w₁))
      ((insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₀) hℓ).symm
        (removeLeafVertEquiv hL ℓ₀ (hG.leafInternalNeighbor hL ℓ₀) w₂)) ↔ _
  rw [heqv w₁, heqv w₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hmem : ∀ u, u ∈ e₀.val ↔ cladogramVertCast hcast u ∈
      (Sym2.map (cladogramVertCast hcast) e₀.val : Sym2 _) := fun u ↦
    ⟨fun h ↦ Sym2.mem_map.mpr ⟨u, h, rfl⟩, fun h ↦ by
      obtain ⟨z, hz, hzu⟩ := Sym2.mem_map.mp h; exact (cladogramVertCast hcast).injective hzu ▸ hz⟩
  rcases w₁ with x | b₁ <;> rcases w₂ with y | b₂
  · obtain ⟨u, rfl⟩ := (cladogramVertCast hcast).surjective x
    obtain ⟨v, rfl⟩ := (cladogramVertCast hcast).surjective y
    have hu : cladogramVertCast hcast.symm (cladogramVertCast hcast u) = u :=
      (cladogramVertCast hcast).symm_apply_apply u
    have hv : cladogramVertCast hcast.symm (cladogramVertCast hcast v) = v :=
      (cladogramVertCast hcast).symm_apply_apply v
    simp only [Equiv.sumCongr_apply, Sum.map_inl, hu, hv, insertLeafAux_adj_inl_inl]
    have hadj : G'.Adj u v ↔ (G'.map (cladogramVertCast hcast).toEmbedding).Adj
        (cladogramVertCast hcast u) (cladogramVertCast hcast v) := by
      rw [map_adj]; simp [(cladogramVertCast hcast).injective.eq_iff]
    refine and_congr hadj (not_congr ?_)
    change s(u, v) = e₀.val ↔ s(cladogramVertCast hcast u, cladogramVertCast hcast v) =
      Sym2.map (cladogramVertCast hcast) e₀.val
    rw [← Sym2.map_mk, (Sym2.map.injective (cladogramVertCast hcast).injective).eq_iff]
  · obtain ⟨u, rfl⟩ := (cladogramVertCast hcast).surjective x
    have hu : cladogramVertCast hcast.symm (cladogramVertCast hcast u) = u :=
      (cladogramVertCast hcast).symm_apply_apply u
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, hu,
      insertLeafAux_adj_inl_inr]
    exact and_congr_right fun _ ↦ hmem u
  · obtain ⟨v, rfl⟩ := (cladogramVertCast hcast).surjective y
    have hv : cladogramVertCast hcast.symm (cladogramVertCast hcast v) = v :=
      (cladogramVertCast hcast).symm_apply_apply v
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, hv,
      insertLeafAux_adj_inr_inl]
    exact and_congr_right fun _ ↦ hmem v
  · simp

/-- Graph-level identity: removing the freshly inserted leaf `ℓ` from `insertLeafGraph G' hℓ e₀`
yields `G'.map (cladogramVertCast (Finset.erase_insert hℓ).symm).toEmbedding`. -/
theorem removeLeafGraph_insertLeafGraph {L' : Finset α}
    {G' : SimpleGraph (CladogramVert L')} (hG' : IsCladogramGraph L' G')
    {ℓ : α} (hℓ : ℓ ∉ L') (e₀ : G'.edgeSet) (hL : 3 ≤ #(insert ℓ L')) :
    removeLeafGraph (isCladogramGraph_insertLeafGraph hG' hℓ e₀) hL
        ⟨ℓ, Finset.mem_insert_self ℓ L'⟩ =
      G'.map (cladogramVertCast (Finset.erase_insert hℓ).symm).toEmbedding :=
  (removeLeafGraph_and_edge_insertLeafGraph hG' hℓ e₀ hL).1

/-- Graph-level edge identity: `removedEdgeGraph` after inserting leaf `ℓ` onto `e₀` equals
`Sym2.map (cladogramVertCast (Finset.erase_insert hℓ).symm) e₀.1`. -/
theorem val_removedEdgeGraph_insertLeafGraph {L' : Finset α}
    {G' : SimpleGraph (CladogramVert L')} (hG' : IsCladogramGraph L' G')
    {ℓ : α} (hℓ : ℓ ∉ L') (e₀ : G'.edgeSet) (hL : 3 ≤ #(insert ℓ L')) :
    (removedEdgeGraph (isCladogramGraph_insertLeafGraph hG' hℓ e₀) hL
        ⟨ℓ, Finset.mem_insert_self ℓ L'⟩).val =
      Sym2.map (cladogramVertCast (Finset.erase_insert hℓ).symm) e₀.val :=
  (removeLeafGraph_and_edge_insertLeafGraph hG' hℓ e₀ hL).2
end SurgeryGraphs

namespace Cladogram

section Surgery
variable {α : Type*} [DecidableEq α]

/-- Remove leaf `ℓ` from a cladogram `X : Cladogram L` (`3 ≤ #L`), producing a cladogram on
`L.erase ℓ.1`. -/
noncomputable def removeLeaf {L : Finset α} (X : Cladogram L) (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) : Cladogram (L.erase ℓ.val) := Quotient.lift (s := sameCladogramSetoid L)
    (fun g ↦ mk (removeLeafGraph g.property hL ℓ)
      (isCladogramGraph_removeLeafGraph g.property hL ℓ))
    (fun _ _ ⟨φ⟩ ↦ let ⟨φ', _⟩ := exists_leafFixingIso_removeLeafGraph _ _ hL ℓ φ
      mk_eq_mk_iff.mpr ⟨φ'⟩) X

@[simp] theorem removeLeaf_mk {L : Finset α} (G : SimpleGraph (CladogramVert L))
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) : (mk G hG).removeLeaf hL ℓ =
      mk (removeLeafGraph hG hL ℓ) (isCladogramGraph_removeLeafGraph hG hL ℓ) := rfl

/-- Compatibility of `Cladogram.removeLeaf` with `Cladogram.cast`. -/
theorem removeLeaf_cast {L₁ L₂ : Finset α} (h : L₁ = L₂) (X : Cladogram L₁)
    (hL₁ : 3 ≤ #L₁) (hL₂ : 3 ≤ #L₂) (ℓ₁ : {a : α // a ∈ L₁}) (ℓ₂ : {a : α // a ∈ L₂})
    (hℓ : ℓ₁.val = ℓ₂.val) : (X.cast h).removeLeaf hL₂ ℓ₂ =
      (X.removeLeaf hL₁ ℓ₁).cast (by rw [hℓ, h]) := by subst h; cases Subtype.ext hℓ; rfl

/-- The canonical edge of `X.removeLeaf hL ℓ` onto which leaf `ℓ` was attached in `X`. -/
noncomputable def removedEdge {L : Finset α} (X : Cladogram L) (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) : (X.removeLeaf hL ℓ).Edge :=
  edgeEquivOfMk (G := removeLeafGraph X.isCladogramGraph_reprGraph hL ℓ)
    (hG := isCladogramGraph_removeLeafGraph X.isCladogramGraph_reprGraph hL ℓ)
    (by rw [← removeLeaf_mk, X.mk_reprGraph])
    (removedEdgeGraph X.isCladogramGraph_reprGraph hL ℓ)

/-- Representative-independent characterization of `X.removedEdge hL ℓ` for any `mk G hG = X`. -/
theorem removedEdge_eq_of_mk {L : Finset α} {G : SimpleGraph (CladogramVert L)}
    {hG : IsCladogramGraph L G} {X : Cladogram L} (h : mk G hG = X) (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) : X.removedEdge hL ℓ = edgeEquivOfMk (G := removeLeafGraph hG hL ℓ)
      (hG := isCladogramGraph_removeLeafGraph hG hL ℓ)
      (by rw [← removeLeaf_mk, h]) (removedEdgeGraph hG hL ℓ) := by
  obtain ⟨φ⟩ := mk_eq_mk_iff.mp (h.trans X.mk_reprGraph.symm)
  obtain ⟨φ', hφ'⟩ := exists_leafFixingIso_removeLeafGraph hG X.isCladogramGraph_reprGraph hL ℓ φ
  rw [removedEdge, ← hφ']
  exact edgeEquivOfMk_comp_mapEdge (h₁ := by rw [← removeLeaf_mk, h])
    (h₂ := by rw [← removeLeaf_mk, X.mk_reprGraph]) φ' (removedEdgeGraph hG hL ℓ)

@[simp] theorem removedEdge_mk {L : Finset α} (G : SimpleGraph (CladogramVert L))
    (hG : IsCladogramGraph L G) (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    (mk G hG).removedEdge hL ℓ = edgeEquivOfMk (G := removeLeafGraph hG hL ℓ)
      (hG := isCladogramGraph_removeLeafGraph hG hL ℓ)
      (removeLeaf_mk G hG hL ℓ).symm (removedEdgeGraph hG hL ℓ) := removedEdge_eq_of_mk rfl hL ℓ

/-- Compatibility of `Cladogram.removedEdge` with `Cladogram.cast`. -/
theorem removedEdge_cast {L₁ L₂ : Finset α} (h : L₁ = L₂) (X : Cladogram L₁)
    (hL₁ : 3 ≤ #L₁) (hL₂ : 3 ≤ #L₂) (ℓ₁ : {a : α // a ∈ L₁}) (ℓ₂ : {a : α // a ∈ L₂})
    (hℓ : ℓ₁.val = ℓ₂.val) : HEq ((X.cast h).removedEdge hL₂ ℓ₂) (X.removedEdge hL₁ ℓ₁) := by
  subst h; cases Subtype.ext hℓ; rfl

/-- Insert a fresh leaf `ℓ ∉ L'` into `X' : Cladogram L'` by subdividing canonical edge `e`. -/
noncomputable def insertLeaf {L' : Finset α} (X' : Cladogram L') {ℓ : α} (hℓ : ℓ ∉ L')
    (e : X'.Edge) : Cladogram (insert ℓ L') := Quotient.lift (s := edgeRepSetoid X')
    (fun p : EdgeRep X' ↦
      mk (insertLeafGraph p.val.1.val hℓ p.val.2)
        (isCladogramGraph_insertLeafGraph p.val.1.property hℓ p.val.2))
    (fun _ _ ⟨φ, hφ⟩ ↦ mk_eq_mk_iff.mpr (nonempty_leafFixingIso_insertLeafGraph hℓ φ hφ)) e

@[simp] theorem insertLeaf_edgeEquivOfMk {L' : Finset α} {G' : SimpleGraph (CladogramVert L')}
    {hG' : IsCladogramGraph L' G'} {X' : Cladogram L'} (h : mk G' hG' = X')
    {ℓ : α} (hℓ : ℓ ∉ L') (e : G'.edgeSet) : X'.insertLeaf hℓ (edgeEquivOfMk h e) =
      mk (insertLeafGraph G' hℓ e) (isCladogramGraph_insertLeafGraph hG' hℓ e) := rfl

/-- Reinsert a leaf `ℓ ∈ L` into `X' : Cladogram (L.erase ℓ)` along edge `e : X'.Edge`. -/
noncomputable def reinsertLeaf {L : Finset α} {ℓ : α} (hℓ : ℓ ∈ L) (X' : Cladogram (L.erase ℓ))
    (e : X'.Edge) : Cladogram L :=
  (X'.insertLeaf (Finset.notMem_erase ℓ L) e).cast (Finset.insert_erase hℓ)

/-- Definitional unfolding of `Cladogram.reinsertLeaf`. -/
theorem reinsertLeaf_def {L : Finset α} {ℓ : α} (hℓ : ℓ ∈ L) (X' : Cladogram (L.erase ℓ))
    (e : X'.Edge) : reinsertLeaf hℓ X' e =
      (X'.insertLeaf (Finset.notMem_erase ℓ L) e).cast (Finset.insert_erase hℓ) := rfl

/-- Removing leaf `ℓ` right after inserting `ℓ ∉ L'` onto edge `e` recovers `X'` up to
`Finset.erase_insert`. -/
theorem removeLeaf_insertLeaf {L' : Finset α} (X' : Cladogram L') {ℓ : α} (hℓ : ℓ ∉ L')
    (e : X'.Edge) (hL : 3 ≤ #(insert ℓ L')) :
    (X'.insertLeaf hℓ e).removeLeaf hL ⟨ℓ, Finset.mem_insert_self ℓ L'⟩ =
      X'.cast (Finset.erase_insert hℓ).symm := by
  induction X' using Cladogram.ind with | h G' hG' =>
  obtain ⟨e₀, rfl⟩ := (edgeEquivOfMk (rfl : mk G' hG' = mk G' hG')).surjective e
  rw [insertLeaf_edgeEquivOfMk, removeLeaf_mk, cast_mk]
  exact mk_eq_mk_iff.mpr ⟨removeLeafGraph_insertLeafGraph hG' hℓ e₀ hL ▸ LeafFixingIso.refl _⟩

/-- The `removedEdge` of `X'.insertLeaf hℓ e` corresponds to `e` across `castEdge`. -/
theorem removedEdge_insertLeaf {L' : Finset α} (X' : Cladogram L') {ℓ : α} (hℓ : ℓ ∉ L')
    (e : X'.Edge) (hL : 3 ≤ #(insert ℓ L')) :
    HEq ((X'.insertLeaf hℓ e).removedEdge hL ⟨ℓ, Finset.mem_insert_self ℓ L'⟩)
      (castEdge (Finset.erase_insert hℓ).symm X' e) := by
  induction X' using Cladogram.ind with | h G' hG' =>
  obtain ⟨e₀, rfl⟩ := (edgeEquivOfMk (rfl : mk G' hG' = mk G' hG')).surjective e
  rw [insertLeaf_edgeEquivOfMk, removedEdge_mk,
    castEdge_edgeEquivOfMk (Finset.erase_insert hℓ).symm rfl e₀]
  exact edgeEquivOfMk_heq_of_graph_eq _ _
    (removeLeafGraph_insertLeafGraph hG' hℓ e₀ hL)
    (val_removedEdgeGraph_insertLeafGraph hG' hℓ e₀ hL)

/-- Reinserting `ℓ` into `X.removeLeaf hL ℓ` at `X.removedEdge hL ℓ` recovers `X`. -/
@[simp] theorem reinsertLeaf_removeLeaf_removedEdge {L : Finset α} (X : Cladogram L)
    (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    reinsertLeaf ℓ.property (X.removeLeaf hL ℓ) (X.removedEdge hL ℓ) = X := by
  induction X using Cladogram.ind with | h G hG =>
  rw [reinsertLeaf_def, removedEdge_mk, insertLeaf_edgeEquivOfMk, cast_mk]
  let G' := removeLeafGraph hG hL ℓ; let e₀ := removedEdgeGraph hG hL ℓ
  let hnot := Finset.notMem_erase ℓ.val L; let hins := Finset.insert_erase ℓ.property
  let eqvIns := insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₀) hnot
  let eqvRem := removeLeafVertEquiv hL ℓ (hG.leafInternalNeighbor hL ℓ)
  let iso1 := (Iso.map (cladogramVertCast hins) (insertLeafGraph G' hnot e₀)).symm
  let iso2 := Iso.comap eqvIns.symm (insertLeafAux G' e₀)
  let iso3 : insertLeafAux G' e₀ ≃g G :=
    { toEquiv := eqvRem
      map_rel_iff' := fun {a b} ↦ eq_iff_iff.mp
        (congrArg (fun H ↦ H.Adj a b) (comap_removeLeafVertEquiv_eq_insertLeafAux hG hL ℓ)) }
  refine mk_eq_mk_iff.mpr ⟨⟨(iso1.trans iso2).trans iso3, fun ⟨a, ha⟩ ↦ ?_⟩⟩
  change eqvRem (eqvIns.symm ((cladogramVertCast hins).symm (.inl ⟨a, ha⟩))) = .inl ⟨a, ha⟩
  by_cases haℓ : a = ℓ.val
  · have ha_eq : (⟨a, ha⟩ : {x // x ∈ L}) = ℓ := Subtype.ext haℓ
    rw [ha_eq]
    have h1 : (cladogramVertCast hins).symm (.inl ℓ) = insertLeafNewLeaf (L.erase ℓ.val) ℓ.val :=
      congrArg Sum.inl (Subtype.ext rfl)
    rw [h1, insertLeafVertEquiv_symm_newLeaf, removeLeafVertEquiv_inr_true]
  · have ha' : a ∈ L.erase ℓ.val := Finset.mem_erase.mpr ⟨haℓ, ha⟩
    change eqvRem (eqvIns.symm (insertLeafOldVert hnot (.inl ⟨a, ha'⟩))) = .inl ⟨a, ha⟩
    rw [insertLeafVertEquiv_symm_old, removeLeafVertEquiv_inl, removeLeafVertEmb_inl]

/-- Removing leaf `ℓ` immediately after `reinsertLeaf ℓ.2 X' e` recovers `X'`. -/
@[simp] theorem removeLeaf_reinsertLeaf {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (X' : Cladogram (L.erase ℓ.val)) (e : X'.Edge) :
    (reinsertLeaf ℓ.property X' e).removeLeaf hL ℓ = X' := by
  have hins := Finset.insert_erase ℓ.property; have hnot := Finset.notMem_erase ℓ.val L
  have hL₁ : 3 ≤ #(insert ℓ.val (L.erase ℓ.val)) := by rw [hins]; exact hL
  rw [reinsertLeaf_def, removeLeaf_cast hins _ hL₁ hL ⟨ℓ.val, Finset.mem_insert_self _ _⟩ ℓ rfl,
    removeLeaf_insertLeaf X' hnot e hL₁, cast_cast, cast_refl_apply]

/-- The `removedEdge` of `reinsertLeaf ℓ.2 X' e` corresponds to `e`. -/
theorem removedEdge_reinsertLeaf {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (X' : Cladogram (L.erase ℓ.val)) (e : X'.Edge) :
    HEq ((reinsertLeaf ℓ.property X' e).removedEdge hL ℓ) e := by
  have hins := Finset.insert_erase ℓ.property; have hnot := Finset.notMem_erase ℓ.val L
  have hL₁ : 3 ≤ #(insert ℓ.val (L.erase ℓ.val)) := by rw [hins]; exact hL
  have h1 := removedEdge_cast hins (X'.insertLeaf hnot e) hL₁ hL
    ⟨ℓ.val, Finset.mem_insert_self _ _⟩ ℓ rfl
  have h2 := removedEdge_insertLeaf X' hnot e hL₁
  have h3 : HEq (castEdge (Finset.erase_insert hnot).symm X' e) e := by
    have : ∀ {S₁ S₂ : Finset α} (heq : S₁ = S₂) (Y : Cladogram S₁) (f : Y.Edge),
        HEq (castEdge heq Y f) f := fun heq _ _ ↦ by subst heq; rfl
    exact this (Finset.erase_insert hnot).symm X' e
  exact h1.trans (h2.trans h3)

/-- **Canonical sigma equivalence**: for `3 ≤ #L` and any leaf `ℓ ∈ L`, cladograms on `L` are in
canonical bijection with pairs `(X', e)` consisting of `X' : Cladogram (L.erase ℓ.1)` and
`e : X'.Edge`. -/
noncomputable def equivSigmaEdge {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L}) :
    Cladogram L ≃ Σ X' : Cladogram (L.erase ℓ.val), X'.Edge where
  toFun X := ⟨X.removeLeaf hL ℓ, X.removedEdge hL ℓ⟩
  invFun p := reinsertLeaf ℓ.property p.1 p.2
  left_inv X := reinsertLeaf_removeLeaf_removedEdge X hL ℓ
  right_inv p := Sigma.ext (removeLeaf_reinsertLeaf hL ℓ p.1 p.2)
    (removedEdge_reinsertLeaf hL ℓ p.1 p.2)

@[simp, grind =] theorem equivSigmaEdge_apply {L : Finset α} (hL : 3 ≤ #L) (ℓ : {a : α // a ∈ L})
    (X : Cladogram L) : equivSigmaEdge hL ℓ X = ⟨X.removeLeaf hL ℓ, X.removedEdge hL ℓ⟩ := rfl
@[simp, grind =] theorem equivSigmaEdge_symm_apply {L : Finset α} (hL : 3 ≤ #L)
    (ℓ : {a : α // a ∈ L}) (p : Σ X' : Cladogram (L.erase ℓ.val), X'.Edge) :
    (equivSigmaEdge hL ℓ).symm p = reinsertLeaf ℓ.property p.1 p.2 := rfl

end Surgery

/-! ### 5. Small-Leaf Classification, Odd Double-Factorial Enumeration, and Concrete Witnesses -/

section Enumeration

variable {α : Type*}

/-- There are no cladograms on a leaf set of cardinality `< 2`. -/
theorem isEmpty_of_card_lt_two {L : Finset α} (hL : #L < 2) : IsEmpty (Cladogram L) :=
  ⟨fun X ↦ by have := X.two_le_card; omega⟩

/-- On a `2`-element leaf set `L`, `⊤` on `CladogramVert L` is a cladogram graph. -/
theorem isCladogramGraph_top_of_card_eq_two {L : Finset α} (hL : #L = 2) :
    IsCladogramGraph L (⊤ : SimpleGraph (CladogramVert L)) := by
  classical
  have hcard : Fintype.card (CladogramVert L) = 2 := by rw [card_cladogramVert (by omega)]; omega
  have _ : Nontrivial (CladogramVert L) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine isCladogramGraph_of_connected_of_ncard_neighborSet (by omega) connected_top (fun x ↦ ?_)
    (fun i ↦ Fin.elim0 (Fin.cast (by omega) i))
  rw [(⊤ : SimpleGraph (CladogramVert L)).ncard_neighborSet, degree, neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, hcard]
private lemma subsingleton_of_card_eq_two {L : Finset α} (hL : #L = 2) :
    Subsingleton (Cladogram L) := ⟨fun X₁ X₂ ↦ by
    classical
    induction X₁ using Cladogram.ind with | h G₁ hG₁ =>
    induction X₂ using Cladogram.ind with | h G₂ hG₂ =>
    have htop : ∀ {G : SimpleGraph (CladogramVert L)}, IsCladogramGraph L G → G = ⊤ :=
      fun {G} hG ↦ by
        have hc1 : #G.edgeFinset = 1 := by rw [hG.card_edgeFinset, hL]
        have hc2 : #(⊤ : SimpleGraph (CladogramVert L)).edgeFinset = 1 := by
          rw [(isCladogramGraph_top_of_card_eq_two hL).card_edgeFinset, hL]
        exact edgeFinset_inj.mp
          (Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega))
    exact mk_eq_mk_iff.mpr ⟨((htop hG₁).trans (htop hG₂).symm) ▸ LeafFixingIso.refl G₁⟩⟩

/-- **Odd double-factorial enumeration of cladograms**: for every finite leaf set `L` with
`2 ≤ #L`, the number of unrooted cladograms on `L` is `(2 * (#L - 3) + 1)‼`. -/
theorem card_eq_doubleFactorial {L : Finset α} (hL : 2 ≤ #L) :
    Fintype.card (Cladogram L) = (2 * (#L - 3) + 1)‼ := by
  classical
  induction hn : #L using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    rcases eq_or_lt_of_le (hn ▸ hL) with rfl | hgt
    · have _ : Unique (Cladogram L) :=
        { default := mk ⊤ (isCladogramGraph_top_of_card_eq_two hn)
          uniq := fun X ↦ (subsingleton_of_card_eq_two hn).elim X _ }
      simp
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #L)
      have hcard_er : #(L.erase a) = n - 1 := by rw [Finset.card_erase_of_mem ha, hn]
      rw [Fintype.card_congr (equivSigmaEdge (by omega) ⟨a, ha⟩), Fintype.card_sigma]
      simp_rw [card_edge, hcard_er]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ih (n - 1) (by omega) (by omega) hcard_er]
      rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hgt3
      · simp
      · have heq1 : 2 * (n - 3) + 1 = (2 * (n - 1 - 3) + 1) + 2 := by omega
        have heq2 : 2 * (n - 1) - 3 = (2 * (n - 1 - 3) + 1) + 2 := by omega
        rw [heq1, heq2, Nat.doubleFactorial_add_two, mul_comm]

/-- For `3 ≤ #L`, the number of unrooted cladograms on `L` is `(2 * #L - 5)‼`. -/
theorem card_eq_two_mul_sub_five_doubleFactorial {L : Finset α} (hL : 3 ≤ #L) :
    Fintype.card (Cladogram L) = (2 * #L - 5)‼ := by
  rw [card_eq_doubleFactorial (by omega)]; congr 1; omega
/-- On every leaf set `L` with `2 ≤ #L`, there exists at least one cladogram. -/
theorem nonempty_of_two_le_card {L : Finset α} (hL : 2 ≤ #L) : Nonempty (Cladogram L) :=
  Fintype.card_pos_iff.mp (by rw [card_eq_doubleFactorial hL]; exact Nat.doubleFactorial_pos _)
/-- Every leaf set of cardinality at most `3` carries at most one cladogram. -/
theorem subsingleton_of_card_le_three {L : Finset α} (hL : #L ≤ 3) :
    Subsingleton (Cladogram L) := by
  by_cases h2 : 2 ≤ #L
  · refine Fintype.card_le_one_iff_subsingleton.mp ?_
    rw [card_eq_doubleFactorial h2, show #L - 3 = 0 by omega]; decide
  · have _ := isEmpty_of_card_lt_two (L := L) (by omega); infer_instance
/-- There is a unique cladogram on any `2`-element leaf set. -/
theorem unique_of_card_eq_two {L : Finset α} (hL : #L = 2) : Nonempty (Unique (Cladogram L)) := by
  have _ := subsingleton_of_card_le_three (L := L) (by omega)
  exact ⟨_root_.uniqueOfSubsingleton (nonempty_of_two_le_card (by omega)).some⟩
/-- There is a unique cladogram on any `3`-element leaf set. -/
theorem unique_of_card_eq_three {L : Finset α} (hL : #L = 3) : Nonempty (Unique (Cladogram L)) := by
  have _ := subsingleton_of_card_le_three (L := L) (by omega)
  exact ⟨_root_.uniqueOfSubsingleton (nonempty_of_two_le_card (by omega)).some⟩
/-- Concrete witness on `3` leaves: `Finset.Icc 1 3` carries exactly `1` cladogram. -/
theorem card_icc_one_three : Fintype.card (Cladogram (Finset.Icc 1 3)) = 1 := by
  rw [card_eq_two_mul_sub_five_doubleFactorial (by decide)]; decide
/-- Concrete witness on `4` leaves: `Finset.Icc 1 4` carries exactly `3` cladograms. -/
theorem card_icc_one_four : Fintype.card (Cladogram (Finset.Icc 1 4)) = 3 := by
  rw [card_eq_two_mul_sub_five_doubleFactorial (by decide)]; decide
/-- `Cladogram (Finset.Icc 1 4)` is nontrivial (having cardinality `3`). -/
instance instNontrivialIccOneFour : Nontrivial (Cladogram (Finset.Icc 1 4)) :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_icc_one_four]; omega)
end Enumeration
end Cladogram
end PhylogeneticTree
