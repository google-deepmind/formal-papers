/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Network.AugmentingPath
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.Network.Menger.Edge
import TauCeti.Combinatorics.Network.ShortestAugmentation
import TauCeti.RepresentationTheory.Quiver.Reflection.Acyclic

/-!
# Local Rooted Edge-Connectivity, Tight Sets, and Uncrossing on Arrow Families

This module develops local rooted edge-connectivity, tight vertex sets, extremal tight sets,
Lovász's uncrossing lemmas, arc-deletion and arc-insertion criteria, sink deletion, and acyclicity
for finite spanning arrow subsets `F : Finset (Σ u v, Q u v)` of an arbitrary ambient arrow family
`Q : V → V → Type*` (allowing parallel arcs, antiparallel arcs, and self-loops).

Every arrow subset `F` induces the restricted arrow family `TauCeti.ArrowSubgraph.restrictHom F`
on `V`, plugging directly into `TauCeti`'s directed Menger theorem, unit-capacity network flows,
augmenting-path criterion, submodular minimum-cut lattice (`TauCeti.TerminalCut`), and acyclic
quiver theory (`TauCeti.Quiver.IsAcyclic`, `TauCeti.Quiver.IsSink`).

## Main declarations

* `restrictHom`, `finite_restrictHom`, `arrowIncl`, `mapWalkOfSubset`: restricted arrow family and
  walk transport along arrow subset inclusion.
* `inArcs`, `outArcs`, `inDegree`, `outDegree`, `cutInArcs`, `cutInDegree`: incoming, outgoing,
  and entering-cut arc sets and degrees, with `cutInDegree_eq_arrowSum`,
  `cutInDegree_eq_arrowSum_int`, and `isSubmodular_cutInDegree`.
* `localEdgeConn`: local rooted edge-connectivity `λ_F(r, v)`, defined via
  `TauCeti.TerminalCut.pairMinimumValue (cutInDegree F) v r`, with Menger characterizations
  (`card_le_localEdgeConn_of_paths`, `exists_paths_eq_localEdgeConn`,
  `le_localEdgeConn_iff_exists_paths`) and unit-capacity flow characterizations
  (`val_le_localEdgeConn`, `exists_flow_val_eq_localEdgeConn`,
  `isMaximum_iff_val_eq_localEdgeConn`, `val_lt_localEdgeConn_iff_positiveReachable`).
* `IsTightSet`, `minTightSet`, `maxTightSet`: `v`-tight vertex sets and their unique smallest and
  largest members `T^F_v` and `M^F_v`, with Lovász's uncrossing lemmas
  (`IsTightSet.inter_of_mem`, `IsTightSet.union_of_mem`, `maxTightSet_subset_of_mem`,
  `minTightSet_subset_of_mem`).
* `notMem_cutInArcs_minTightSet_iff`, `mem_minTightSet_iff_forall_isTightSet_notMem_cutInArcs`,
  `localEdgeConn_erase_eq_iff_forall_isTightSet`,
  `mem_minTightSet_iff_forall_localEdgeConn_erase_eq`, `tfae_mem_minTightSet`,
  `localEdgeConn_insert_eq_add_one_iff`,
  `localEdgeConn_insert_eq_add_one_of_mem_maxTightSet`: arc-deletion and arc-insertion criteria.
* `deleteVertex`, `IsSink`, `IsAcyclic`, `IsSink.localEdgeConn_deleteVertex_eq`,
  `IsAcyclic.exists_isSink`, `IsAcyclic.exists_isSink_ne_or_isSink_root`,
  `IsAcyclic.exists_isSink_mem_or_isSink_root`: sink deletion and acyclicity.

## References

* Dávid Szeszlér, *On Some Algorithmic and Structural Results on Flames*, arXiv:2502.10052
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti.ArrowSubgraph

open Finset

universe u v

/-! ### 1. Restricted Arrow Families and Walk Transport -/

section RestrictHom

variable {V : Type u} {Q : V → V → Type v}

/-- The arrow family on `V` obtained by restricting an ambient arrow family `Q` to the arrows
belonging to a finite set `F : Finset (Σ u v, Q u v)`. Parallel arcs and loops retain their
individual identities. -/
abbrev restrictHom (F : Finset (Σ u v, Q u v)) (u v : V) : Type v :=
  {e : Q u v // (⟨u, v, e⟩ : Σ x y, Q x y) ∈ F}

/-- Every hom-type of `restrictHom F` is finite, without finiteness assumptions on `V` or `Q`. -/
theorem finite_restrictHom (F : Finset (Σ u v, Q u v)) (u v : V) :
    Finite (restrictHom F u v) := by
  refine Finite.of_injective (fun e : restrictHom F u v ↦ (⟨⟨u, v, e.val⟩, e.property⟩ : F)) ?_
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  cases h
  rfl

/-- Canonical embedding of the total arrow type of `restrictHom F` into `Σ u v, Q u v`. -/
def arrowIncl (F : Finset (Σ u v, Q u v)) :
    (Σ u v, restrictHom F u v) ↪ (Σ u v, Q u v) where
  toFun a := ⟨a.1, a.2.1, a.2.2.val⟩
  inj' := by rintro ⟨u₁, v₁, e₁, he₁⟩ ⟨u₂, v₂, e₂, he₂⟩ h; cases h; rfl

@[simp]
theorem arrowIncl_apply (F : Finset (Σ u v, Q u v)) (a : Σ u v, restrictHom F u v) :
    arrowIncl F a = ⟨a.1, a.2.1, a.2.2.val⟩ := rfl

theorem arrowIncl_mem (F : Finset (Σ u v, Q u v)) (a : Σ u v, restrictHom F u v) :
    arrowIncl F a ∈ F := a.2.2.property

/-- Inclusion of arrow sets induces an embedding on restricted hom-types. -/
def restrictHomEmbeddingOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (u v : V) :
    restrictHom F₁ u v ↪ restrictHom F₂ u v where
  toFun e := ⟨e.val, h e.property⟩
  inj' := by rintro ⟨e₁, _⟩ ⟨e₂, _⟩ hEq; cases hEq; rfl

@[simp]
theorem restrictHomEmbeddingOfSubset_apply {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂)
    {u v : V} (e : restrictHom F₁ u v) : (restrictHomEmbeddingOfSubset h u v e).val = e.val := rfl

/-- The inclusion prefunctor from `restrictHom F₁` to `restrictHom F₂` when `F₁ ⊆ F₂`. -/
def prefunctorOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) :
    @Prefunctor V ⟨restrictHom F₁⟩ V ⟨restrictHom F₂⟩ :=
  @Prefunctor.mk V ⟨restrictHom F₁⟩ V ⟨restrictHom F₂⟩ id fun e ↦ ⟨e.val, h e.property⟩

/-- Transport a directed walk along an inclusion of arrow subsets `F₁ ⊆ F₂`. -/
def mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {s t : V}
    (p : ArrowWalk (restrictHom F₁) s t) : ArrowWalk (restrictHom F₂) s t :=
  @Prefunctor.mapPath V ⟨restrictHom F₁⟩ V ⟨restrictHom F₂⟩ (prefunctorOfSubset h) s t p

@[simp]
theorem mapWalkOfSubset_nil {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (s : V) :
    mapWalkOfSubset h (ArrowWalk.nil s) = ArrowWalk.nil s := rfl

@[simp]
theorem mapWalkOfSubset_cons {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {s t x : V}
    (p : ArrowWalk (restrictHom F₁) s t) (e : restrictHom F₁ t x) :
    mapWalkOfSubset h (p.cons e) = (mapWalkOfSubset h p).cons ⟨e.val, h e.property⟩ := rfl

@[simp]
theorem vertices_mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {s t : V}
    (p : ArrowWalk (restrictHom F₁) s t) : (mapWalkOfSubset h p).vertices = p.vertices :=
  ArrowWalk.vertices_mapPath_of_obj_eq_id (prefunctorOfSubset h) rfl p

@[simp]
theorem length_mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {s t : V}
    (p : ArrowWalk (restrictHom F₁) s t) : (mapWalkOfSubset h p).length = p.length :=
  @Prefunctor.length_mapPath V V ⟨restrictHom F₁⟩ ⟨restrictHom F₂⟩ (prefunctorOfSubset h) s t p

theorem arrows_mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {s t : V}
    (p : ArrowWalk (restrictHom F₁) s t) :
    (mapWalkOfSubset h p).arrows =
      p.arrows.map (fun a ↦ ⟨a.1, a.2.1, ⟨a.2.2.val, h a.2.2.property⟩⟩) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

theorem isPath_mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {s t : V}
    {p : ArrowWalk (restrictHom F₁) s t} (hp : p.IsPath) : (mapWalkOfSubset h p).IsPath := by
  rw [ArrowWalk.isPath_def, vertices_mapWalkOfSubset]
  exact (ArrowWalk.isPath_def p).mp hp

theorem disjoint_arrows_mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂)
    {s₁ t₁ s₂ t₂ : V} {p₁ : ArrowWalk (restrictHom F₁) s₁ t₁}
    {p₂ : ArrowWalk (restrictHom F₁) s₂ t₂} (hdisj : p₁.arrows.Disjoint p₂.arrows) :
    (mapWalkOfSubset h p₁).arrows.Disjoint (mapWalkOfSubset h p₂).arrows := by
  intro a ha₁ ha₂
  rw [arrows_mapWalkOfSubset, List.mem_map] at ha₁ ha₂
  obtain ⟨⟨u₁, v₁, e₁, he₁⟩, hb₁, rfl⟩ := ha₁
  obtain ⟨⟨u₂, v₂, e₂, he₂⟩, hb₂, hEq⟩ := ha₂
  cases hEq
  exact hdisj hb₁ hb₂

end RestrictHom

/-! ### 2. Incoming, Outgoing, and Cut-Entering Arcs and Degrees -/

section Degrees

variable {V : Type u} {Q : V → V → Type v} [DecidableEq V]

/-- The finite set of arrows in `F` whose target (head) is `v`. -/
def inArcs (F : Finset (Σ u v, Q u v)) (v : V) : Finset (Σ u w, Q u w) :=
  F.filter fun a ↦ a.2.1 = v

/-- Definitional unfolding of `inArcs`. -/
theorem inArcs_def (F : Finset (Σ u v, Q u v)) (v : V) :
    inArcs F v = F.filter fun a ↦ a.2.1 = v := rfl

@[simp, grind =]
theorem mem_inArcs {F : Finset (Σ u v, Q u v)} {v : V} {a : Σ u w, Q u w} :
    a ∈ inArcs F v ↔ a ∈ F ∧ a.2.1 = v := mem_filter

@[simp]
theorem inArcs_empty (v : V) : inArcs (∅ : Finset (Σ u w, Q u w)) v = ∅ := by simp [inArcs_def]

theorem inArcs_subset (F : Finset (Σ u v, Q u v)) (v : V) : inArcs F v ⊆ F := filter_subset _ F

theorem inArcs_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (v : V) :
    inArcs F₁ v ⊆ inArcs F₂ v := filter_subset_filter _ h

theorem inArcs_insert [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (v : V) :
    inArcs (insert e F) v = if e.2.1 = v then insert e (inArcs F v) else inArcs F v := by
  simp [inArcs_def, filter_insert]

theorem inArcs_erase [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (v : V) : inArcs (F.erase e) v = (inArcs F v).erase e := by
  ext a; simp only [mem_inArcs, mem_erase]; tauto

theorem inArcs_union [∀ u v, DecidableEq (Q u v)] (F₁ F₂ : Finset (Σ u v, Q u v)) (v : V) :
    inArcs (F₁ ∪ F₂) v = inArcs F₁ v ∪ inArcs F₂ v := filter_union _ F₁ F₂

theorem inArcs_sdiff [∀ u v, DecidableEq (Q u v)] (F₁ F₂ : Finset (Σ u v, Q u v)) (v : V) :
    inArcs (F₁ \ F₂) v = inArcs F₁ v \ inArcs F₂ v := by
  ext a; simp only [mem_inArcs, mem_sdiff]; tauto

theorem inArcs_filter (F : Finset (Σ u v, Q u v)) (p : (Σ u w, Q u w) → Prop) [DecidablePred p]
    (v : V) : inArcs (F.filter p) v = (inArcs F v).filter p := by
  ext a; simp only [mem_inArcs, mem_filter]; tauto

theorem disjoint_inArcs (F : Finset (Σ u v, Q u v)) {v w : V} (h : v ≠ w) :
    Disjoint (inArcs F v) (inArcs F w) :=
  disjoint_left.mpr fun _ ha₁ ha₂ ↦ h ((mem_inArcs.mp ha₁).2.symm.trans (mem_inArcs.mp ha₂).2)

/-- The finite set of arrows in `F` whose source (tail) is `v`. -/
def outArcs (F : Finset (Σ u v, Q u v)) (v : V) : Finset (Σ u w, Q u w) :=
  F.filter fun a ↦ a.1 = v

/-- Definitional unfolding of `outArcs`. -/
theorem outArcs_def (F : Finset (Σ u v, Q u v)) (v : V) :
    outArcs F v = F.filter fun a ↦ a.1 = v := rfl

@[simp, grind =]
theorem mem_outArcs {F : Finset (Σ u v, Q u v)} {v : V} {a : Σ u w, Q u w} :
    a ∈ outArcs F v ↔ a ∈ F ∧ a.1 = v := mem_filter

@[simp]
theorem outArcs_empty (v : V) : outArcs (∅ : Finset (Σ u w, Q u w)) v = ∅ := by simp [outArcs_def]

theorem outArcs_subset (F : Finset (Σ u v, Q u v)) (v : V) : outArcs F v ⊆ F := filter_subset _ F

theorem outArcs_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (v : V) :
    outArcs F₁ v ⊆ outArcs F₂ v := filter_subset_filter _ h

theorem outArcs_insert [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (v : V) :
    outArcs (insert e F) v = if e.1 = v then insert e (outArcs F v) else outArcs F v := by
  simp [outArcs_def, filter_insert]

theorem outArcs_erase [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (v : V) : outArcs (F.erase e) v = (outArcs F v).erase e := by
  ext a; simp only [mem_outArcs, mem_erase]; tauto

theorem outArcs_union [∀ u v, DecidableEq (Q u v)] (F₁ F₂ : Finset (Σ u v, Q u v)) (v : V) :
    outArcs (F₁ ∪ F₂) v = outArcs F₁ v ∪ outArcs F₂ v := filter_union _ F₁ F₂

theorem outArcs_sdiff [∀ u v, DecidableEq (Q u v)] (F₁ F₂ : Finset (Σ u v, Q u v)) (v : V) :
    outArcs (F₁ \ F₂) v = outArcs F₁ v \ outArcs F₂ v := by
  ext a; simp only [mem_outArcs, mem_sdiff]; tauto

theorem outArcs_filter (F : Finset (Σ u v, Q u v)) (p : (Σ u w, Q u w) → Prop) [DecidablePred p]
    (v : V) : outArcs (F.filter p) v = (outArcs F v).filter p := by
  ext a; simp only [mem_outArcs, mem_filter]; tauto

theorem disjoint_outArcs (F : Finset (Σ u v, Q u v)) {v w : V} (h : v ≠ w) :
    Disjoint (outArcs F v) (outArcs F w) :=
  disjoint_left.mpr fun _ ha₁ ha₂ ↦ h ((mem_outArcs.mp ha₁).2.symm.trans (mem_outArcs.mp ha₂).2)

/-- The in-degree `ϱ_F(v)` of `v` in `F`, counting parallel arcs and loops with multiplicity. -/
def inDegree (F : Finset (Σ u v, Q u v)) (v : V) : ℕ := (inArcs F v).card

/-- Definitional unfolding of `inDegree`. -/
theorem inDegree_def (F : Finset (Σ u v, Q u v)) (v : V) : inDegree F v = (inArcs F v).card := rfl

@[simp]
theorem inDegree_empty (v : V) : inDegree (∅ : Finset (Σ u w, Q u w)) v = 0 := by
  simp [inDegree_def]

theorem inDegree_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (v : V) :
    inDegree F₁ v ≤ inDegree F₂ v := card_le_card (inArcs_mono h v)

theorem inDegree_eq_zero_iff {F : Finset (Σ u v, Q u v)} {v : V} :
    inDegree F v = 0 ↔ ∀ a ∈ F, a.2.1 ≠ v := by
  simp [inDegree_def, card_eq_zero, Finset.eq_empty_iff_forall_notMem]

theorem inDegree_insert [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {e : Σ u w, Q u w} (he : e ∉ F) (v : V) :
    inDegree (insert e F) v = inDegree F v + if e.2.1 = v then 1 else 0 := by
  rw [inDegree_def, inArcs_insert]
  split_ifs with hv
  · rw [card_insert_of_notMem fun h ↦ he (inArcs_subset F v h), inDegree_def]
  · simp [inDegree_def]

theorem inDegree_erase [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {e : Σ u w, Q u w} (he : e ∈ F) (v : V) :
    inDegree (F.erase e) v = inDegree F v - if e.2.1 = v then 1 else 0 := by
  rw [inDegree_def, inArcs_erase]
  split_ifs with hv
  · rw [card_erase_of_mem (mem_inArcs.mpr ⟨he, hv⟩), inDegree_def]
  · rw [erase_eq_of_notMem fun h ↦ hv (mem_inArcs.mp h).2, Nat.sub_zero, inDegree_def]

theorem inDegree_union_of_disjoint [∀ u v, DecidableEq (Q u v)]
    {F₁ F₂ : Finset (Σ u v, Q u v)} (h : Disjoint F₁ F₂) (v : V) :
    inDegree (F₁ ∪ F₂) v = inDegree F₁ v + inDegree F₂ v := by
  rw [inDegree_def, inArcs_union, card_union_of_disjoint
    (h.mono (inArcs_subset F₁ v) (inArcs_subset F₂ v)), inDegree_def, inDegree_def]

theorem inDegree_sdiff_of_subset [∀ u v, DecidableEq (Q u v)]
    {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₂ ⊆ F₁) (v : V) :
    inDegree (F₁ \ F₂) v = inDegree F₁ v - inDegree F₂ v := by
  rw [inDegree_def, inArcs_sdiff, card_sdiff, inter_eq_left.mpr (inArcs_mono h v),
    inDegree_def, inDegree_def]

/-- The out-degree `δ_F(v)` of `v` in `F`, counting parallel arcs and loops with multiplicity. -/
def outDegree (F : Finset (Σ u v, Q u v)) (v : V) : ℕ := (outArcs F v).card

/-- Definitional unfolding of `outDegree`. -/
theorem outDegree_def (F : Finset (Σ u v, Q u v)) (v : V) :
    outDegree F v = (outArcs F v).card := rfl

@[simp]
theorem outDegree_empty (v : V) : outDegree (∅ : Finset (Σ u w, Q u w)) v = 0 := by
  simp [outDegree_def]

theorem outDegree_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (v : V) :
    outDegree F₁ v ≤ outDegree F₂ v := card_le_card (outArcs_mono h v)

theorem outDegree_eq_zero_iff {F : Finset (Σ u v, Q u v)} {v : V} :
    outDegree F v = 0 ↔ ∀ a ∈ F, a.1 ≠ v := by
  simp [outDegree_def, card_eq_zero, Finset.eq_empty_iff_forall_notMem]

theorem outDegree_insert [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {e : Σ u w, Q u w} (he : e ∉ F) (v : V) :
    outDegree (insert e F) v = outDegree F v + if e.1 = v then 1 else 0 := by
  rw [outDegree_def, outArcs_insert]
  split_ifs with hv
  · rw [card_insert_of_notMem fun h ↦ he (outArcs_subset F v h), outDegree_def]
  · simp [outDegree_def]

theorem outDegree_erase [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {e : Σ u w, Q u w} (he : e ∈ F) (v : V) :
    outDegree (F.erase e) v = outDegree F v - if e.1 = v then 1 else 0 := by
  rw [outDegree_def, outArcs_erase]
  split_ifs with hv
  · rw [card_erase_of_mem (mem_outArcs.mpr ⟨he, hv⟩), outDegree_def]
  · rw [erase_eq_of_notMem fun h ↦ hv (mem_outArcs.mp h).2, Nat.sub_zero, outDegree_def]

/-- The finite set of arrows in `F` entering a vertex set `X` from outside `X`. -/
def cutInArcs (F : Finset (Σ u v, Q u v)) (X : Finset V) : Finset (Σ u w, Q u w) :=
  F.filter fun a ↦ a.1 ∉ X ∧ a.2.1 ∈ X

/-- Definitional unfolding of `cutInArcs`. -/
theorem cutInArcs_def (F : Finset (Σ u v, Q u v)) (X : Finset V) :
    cutInArcs F X = F.filter fun a ↦ a.1 ∉ X ∧ a.2.1 ∈ X := rfl

@[simp, grind =]
theorem mem_cutInArcs {F : Finset (Σ u v, Q u v)} {X : Finset V} {a : Σ u w, Q u w} :
    a ∈ cutInArcs F X ↔ a ∈ F ∧ a.1 ∉ X ∧ a.2.1 ∈ X := mem_filter

@[simp]
theorem cutInArcs_empty_left (X : Finset V) :
    cutInArcs (∅ : Finset (Σ u w, Q u w)) X = ∅ := by simp [cutInArcs_def]

@[simp]
theorem cutInArcs_empty_right (F : Finset (Σ u v, Q u v)) : cutInArcs F ∅ = ∅ := by
  simp [cutInArcs_def]

@[simp]
theorem cutInArcs_univ [Fintype V] (F : Finset (Σ u v, Q u v)) : cutInArcs F univ = ∅ := by
  simp [cutInArcs_def]

theorem cutInArcs_subset (F : Finset (Σ u v, Q u v)) (X : Finset V) : cutInArcs F X ⊆ F :=
  filter_subset _ F

theorem cutInArcs_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (X : Finset V) :
    cutInArcs F₁ X ⊆ cutInArcs F₂ X := filter_subset_filter _ h

theorem cutInArcs_singleton_subset_inArcs (F : Finset (Σ u v, Q u v)) (v : V) :
    cutInArcs F {v} ⊆ inArcs F v := fun _ ha ↦
  mem_inArcs.mpr ⟨(mem_cutInArcs.mp ha).1, mem_singleton.mp (mem_cutInArcs.mp ha).2.2⟩

theorem cutInArcs_insert [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (X : Finset V) :
    cutInArcs (insert e F) X =
      if e.1 ∉ X ∧ e.2.1 ∈ X then insert e (cutInArcs F X) else cutInArcs F X := by
  simp [cutInArcs_def, filter_insert]

theorem cutInArcs_erase [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (X : Finset V) : cutInArcs (F.erase e) X = (cutInArcs F X).erase e := by
  ext a; simp only [mem_cutInArcs, mem_erase]; tauto

theorem cutInArcs_union [∀ u v, DecidableEq (Q u v)] (F₁ F₂ : Finset (Σ u v, Q u v))
    (X : Finset V) : cutInArcs (F₁ ∪ F₂) X = cutInArcs F₁ X ∪ cutInArcs F₂ X := filter_union _ F₁ F₂

theorem cutInArcs_sdiff [∀ u v, DecidableEq (Q u v)] (F₁ F₂ : Finset (Σ u v, Q u v))
    (X : Finset V) : cutInArcs (F₁ \ F₂) X = cutInArcs F₁ X \ cutInArcs F₂ X := by
  ext a; simp only [mem_cutInArcs, mem_sdiff]; tauto

theorem cutInArcs_filter (F : Finset (Σ u v, Q u v)) (p : (Σ u w, Q u w) → Prop)
    [DecidablePred p] (X : Finset V) : cutInArcs (F.filter p) X = (cutInArcs F X).filter p := by
  ext a; simp only [mem_cutInArcs, mem_filter]; tauto

/-- The cut in-degree `ϱ_F(X)` of a vertex set `X`: the number of arrows in `F` with tail outside
`X` and head inside `X`. -/
def cutInDegree (F : Finset (Σ u v, Q u v)) (X : Finset V) : ℕ := (cutInArcs F X).card

/-- Definitional unfolding of `cutInDegree`. -/
theorem cutInDegree_def (F : Finset (Σ u v, Q u v)) (X : Finset V) :
    cutInDegree F X = (cutInArcs F X).card := rfl

@[simp]
theorem cutInDegree_empty_left (X : Finset V) :
    cutInDegree (∅ : Finset (Σ u w, Q u w)) X = 0 := by simp [cutInDegree_def]

@[simp]
theorem cutInDegree_empty_right (F : Finset (Σ u v, Q u v)) : cutInDegree F ∅ = 0 := by
  simp [cutInDegree_def]

@[simp]
theorem cutInDegree_univ [Fintype V] (F : Finset (Σ u v, Q u v)) : cutInDegree F univ = 0 := by
  simp [cutInDegree_def]

theorem cutInDegree_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (X : Finset V) :
    cutInDegree F₁ X ≤ cutInDegree F₂ X := card_le_card (cutInArcs_mono h X)

/-- The cut in-degree of `{v}` is at most `inDegree F v` (differing only by loops at `v`). -/
theorem cutInDegree_singleton_le_inDegree (F : Finset (Σ u v, Q u v)) (v : V) :
    cutInDegree F {v} ≤ inDegree F v := card_le_card (cutInArcs_singleton_subset_inArcs F v)

/-- When `F` has no self-loop at `v`, the cut in-degree of `{v}` equals `inDegree F v`. -/
theorem cutInDegree_singleton_of_no_loop {F : Finset (Σ u v, Q u v)} {v : V}
    (hloop : ∀ a ∈ F, a.1 = v → a.2.1 ≠ v) : cutInDegree F {v} = inDegree F v := by
  rw [cutInDegree_def, inDegree_def]
  congr 1; ext a
  simp only [mem_cutInArcs, mem_singleton, mem_inArcs]
  exact ⟨fun ⟨ha, _, hv⟩ ↦ ⟨ha, hv⟩, fun ⟨ha, hv⟩ ↦ ⟨ha, fun hu ↦ hloop a ha hu hv, hv⟩⟩

theorem cutInDegree_insert [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {e : Σ u w, Q u w} (he : e ∉ F) (X : Finset V) :
    cutInDegree (insert e F) X = cutInDegree F X + if e.1 ∉ X ∧ e.2.1 ∈ X then 1 else 0 := by
  rw [cutInDegree_def, cutInArcs_insert]
  split_ifs with hX
  · rw [card_insert_of_notMem fun h ↦ he (cutInArcs_subset F X h), cutInDegree_def]
  · simp [cutInDegree_def]

theorem cutInDegree_insert_le_add_one [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (X : Finset V) : cutInDegree (insert e F) X ≤ cutInDegree F X + 1 := by
  by_cases he : e ∈ F
  · rw [insert_eq_of_mem he]; exact Nat.le_succ _
  · rw [cutInDegree_insert he]; split_ifs <;> omega

theorem cutInDegree_erase [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {e : Σ u w, Q u w} (he : e ∈ F) (X : Finset V) :
    cutInDegree (F.erase e) X = cutInDegree F X - if e.1 ∉ X ∧ e.2.1 ∈ X then 1 else 0 := by
  rw [cutInDegree_def, cutInArcs_erase]
  split_ifs with hX
  · rw [card_erase_of_mem (mem_cutInArcs.mpr ⟨he, hX⟩), cutInDegree_def]
  · rw [erase_eq_of_notMem fun h ↦ hX (mem_cutInArcs.mp h).2, Nat.sub_zero, cutInDegree_def]

theorem cutInDegree_le_erase_add_one [∀ u v, DecidableEq (Q u v)] (F : Finset (Σ u v, Q u v))
    (e : Σ u w, Q u w) (X : Finset V) : cutInDegree F X ≤ cutInDegree (F.erase e) X + 1 := by
  by_cases he : e ∈ F
  · rw [cutInDegree_erase he]; split_ifs <;> omega
  · rw [erase_eq_of_notMem he]; exact Nat.le_succ _

theorem cutInDegree_union_of_disjoint [∀ u v, DecidableEq (Q u v)]
    {F₁ F₂ : Finset (Σ u v, Q u v)} (h : Disjoint F₁ F₂) (X : Finset V) :
    cutInDegree (F₁ ∪ F₂) X = cutInDegree F₁ X + cutInDegree F₂ X := by
  rw [cutInDegree_def, cutInArcs_union, card_union_of_disjoint
    (h.mono (cutInArcs_subset F₁ X) (cutInArcs_subset F₂ X)), cutInDegree_def, cutInDegree_def]

theorem cutInDegree_sdiff_of_subset [∀ u v, DecidableEq (Q u v)]
    {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₂ ⊆ F₁) (X : Finset V) :
    cutInDegree (F₁ \ F₂) X = cutInDegree F₁ X - cutInDegree F₂ X := by
  rw [cutInDegree_def, cutInArcs_sdiff, card_sdiff, inter_eq_left.mpr (cutInArcs_mono h X),
    cutInDegree_def, cutInDegree_def]

/-- If `F₂` has strictly larger cut in-degree into `X` than `F₁`, some arrow in `F₂ \ F₁` enters
`X`. -/
theorem exists_mem_sdiff_and_mem_inter_of_cutInDegree_lt [∀ u v, DecidableEq (Q u v)]
    {F₁ F₂ : Finset (Σ u v, Q u v)} {X : Finset V} (hlt : cutInDegree F₁ X < cutInDegree F₂ X) :
    ∃ e ∈ F₂ \ F₁, e ∈ cutInArcs F₂ X := by
  have hnot : ¬ cutInArcs F₂ X ⊆ cutInArcs F₁ X := fun hsub ↦ hlt.not_ge (card_le_card hsub)
  obtain ⟨e, he₂, he₁⟩ := not_subset.mp hnot
  exact ⟨e, mem_sdiff.mpr ⟨(mem_cutInArcs.mp he₂).1,
    fun hF₁ ↦ he₁ (mem_cutInArcs.mpr ⟨hF₁, (mem_cutInArcs.mp he₂).2⟩)⟩, he₂⟩

/-- **Submodularity of cut in-degree.** For every finite arrow subset `F`, the cut in-degree
`X ↦ ϱ_F(X)` is submodular on `Finset V`. -/
theorem isSubmodular_cutInDegree (F : Finset (Σ u v, Q u v)) : IsSubmodular (cutInDegree F) := by
  rw [isSubmodular_def]
  intro X Y
  simp only [cutInDegree_def, cutInArcs_def, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases huX : a.1 ∈ X <;> by_cases huY : a.1 ∈ Y <;>
    by_cases hvX : a.2.1 ∈ X <;> by_cases hvY : a.2.1 ∈ Y <;>
    simp [huX, huY, hvX, hvY]

end Degrees

section FintypeDegrees

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- **In-degree handshaking identity.** The sum of in-degrees over all vertices equals `F.card`. -/
theorem sum_inDegree_eq_card (F : Finset (Σ u v, Q u v)) :
    ∑ v : V, inDegree F v = F.card := by
  classical
  have hpart : univ.biUnion (inArcs F) = F := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_inArcs]
    exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨a.2.1, ha, rfl⟩⟩
  calc ∑ v : V, inDegree F v = (univ.biUnion (inArcs F)).card :=
        (card_biUnion fun v _ w _ hvw ↦ disjoint_inArcs F hvw).symm
    _ = F.card := congrArg card hpart

/-- The sum of in-degrees over all non-root vertices is at most `F.card`. -/
theorem sum_erase_inDegree_le_card (F : Finset (Σ u v, Q u v)) (r : V) :
    ∑ v ∈ univ.erase r, inDegree F v ≤ F.card :=
  (sum_le_sum_of_subset (erase_subset r univ)).trans_eq (sum_inDegree_eq_card F)

/-- The sum of in-degrees over non-root vertices equals `F.card` iff no arrow enters `r`. -/
theorem sum_erase_inDegree_eq_card_iff (F : Finset (Σ u v, Q u v)) (r : V) :
    ∑ v ∈ univ.erase r, inDegree F v = F.card ↔ inDegree F r = 0 := by
  have hsplit := add_sum_erase univ (inDegree F) (mem_univ r)
  rw [sum_inDegree_eq_card F] at hsplit; omega

/-- **Out-degree handshaking identity.** The sum of out-degrees over all vertices equals `F.card`.
-/
theorem sum_outDegree_eq_card (F : Finset (Σ u v, Q u v)) :
    ∑ v : V, outDegree F v = F.card := by
  classical
  have hpart : univ.biUnion (outArcs F) = F := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_outArcs]
    exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨a.1, ha, rfl⟩⟩
  calc ∑ v : V, outDegree F v = (univ.biUnion (outArcs F)).card :=
        (card_biUnion fun v _ w _ hvw ↦ disjoint_outArcs F hvw).symm
    _ = F.card := congrArg card hpart

/-- The sum of out-degrees equals the sum of in-degrees. -/
theorem sum_outDegree_eq_sum_inDegree (F : Finset (Σ u v, Q u v)) :
    ∑ v : V, outDegree F v = ∑ v : V, inDegree F v :=
  (sum_outDegree_eq_card F).trans (sum_inDegree_eq_card F).symm

/-- Bridge from `cutInDegree F X` to `TauCeti.arrowSum` on `restrictHom F` with unit capacity `1`.
-/
theorem cutInDegree_eq_arrowSum (F : Finset (Σ u v, Q u v))
    [∀ u v, Fintype (restrictHom F u v)] (X : Finset V) :
    cutInDegree F X = arrowSum (Q := restrictHom F) (1 : Assignment (restrictHom F) ℕ) Xᶜ X := by
  classical
  rw [arrowSum_one, cutInDegree_def, Nat.cast_id]
  refine (card_bij (fun (a : Σ u v, restrictHom F u v) _ ↦ arrowIncl F a) ?_ ?_ ?_).symm
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, mem_compl] at ha
    exact mem_cutInArcs.mpr ⟨arrowIncl_mem F a, ha⟩
  · intro a₁ _ a₂ _ h; exact (arrowIncl F).injective h
  · intro a ha
    obtain ⟨haF, hu, hv⟩ := mem_cutInArcs.mp ha
    exact ⟨⟨a.1, a.2.1, ⟨a.2.2, haF⟩⟩, by simp [hu, hv], rfl⟩

/-- Integer-valued bridge from `cutInDegree F X` to `TauCeti.arrowSum` on `restrictHom F`. -/
theorem cutInDegree_eq_arrowSum_int (F : Finset (Σ u v, Q u v))
    [∀ u v, Fintype (restrictHom F u v)] (X : Finset V) :
    (cutInDegree F X : ℤ) =
      arrowSum (Q := restrictHom F) (1 : Assignment (restrictHom F) ℤ) Xᶜ X := by
  rw [cutInDegree_eq_arrowSum F X, arrowSum_one, arrowSum_one, Nat.cast_id]

end FintypeDegrees

/-! ### 3. Local Rooted Edge-Connectivity, Menger's Theorem, and Unit-Capacity Flows -/

section LocalEdgeConn

variable {V : Type u} {Q : V → V → Type v} [Finite V] [DecidableEq V]

/-- The local rooted edge-connectivity `λ_F(r, v)` from root `r` to vertex `v` in `F`: the minimum
of `cutInDegree F X` over all vertex sets `X` with `v ∈ X` and `r ∉ X` when `v ≠ r`, and `0` when
`v = r`. Defined directly via `TauCeti.TerminalCut.pairMinimumValue`. -/
noncomputable def localEdgeConn (F : Finset (Σ u v, Q u v)) (r v : V) : ℕ :=
  TerminalCut.pairMinimumValue (cutInDegree F) v r

/-- Definitional unfolding of `localEdgeConn`. -/
theorem localEdgeConn_def (F : Finset (Σ u v, Q u v)) (r v : V) :
    localEdgeConn F r v = TerminalCut.pairMinimumValue (cutInDegree F) v r := rfl

@[simp]
theorem localEdgeConn_self (F : Finset (Σ u v, Q u v)) (r : V) : localEdgeConn F r r = 0 :=
  TerminalCut.pairMinimumValue_self (cutInDegree F) r

/-- `λ_F(r, v) ≤ ϱ_F(X)` for every vertex set `X` containing `v` and avoiding `r`. -/
theorem localEdgeConn_le_cutInDegree (F : Finset (Σ u v, Q u v)) {r v : V} {X : Finset V}
    (hv : v ∈ X) (hr : r ∉ X) : localEdgeConn F r v ≤ cutInDegree F X :=
  TerminalCut.pairMinimumValue_le (cutInDegree F) hv hr

/-- `λ_F(r, v) ≤ ϱ_F(v)` for every vertex `v`. -/
theorem localEdgeConn_le_inDegree (F : Finset (Σ u v, Q u v)) (r v : V) :
    localEdgeConn F r v ≤ inDegree F v := by
  by_cases hvr : v = r
  · subst hvr; simp
  · exact (localEdgeConn_le_cutInDegree F (X := {v}) (mem_singleton_self v)
      (by simpa [eq_comm] using hvr)).trans (cutInDegree_singleton_le_inDegree F v)

@[simp]
theorem localEdgeConn_empty (r v : V) :
    localEdgeConn (∅ : Finset (Σ u w, Q u w)) r v = 0 :=
  Nat.eq_zero_of_le_zero <| (localEdgeConn_le_inDegree ∅ r v).trans (by simp)

/-- Local rooted edge-connectivity is monotone under inclusion of arrow subsets. -/
theorem localEdgeConn_mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (r v : V) :
    localEdgeConn F₁ r v ≤ localEdgeConn F₂ r v := by
  by_cases hvr : v = r
  · subst hvr; simp
  · obtain ⟨X, hX⟩ := TerminalCut.exists_minimum (cutInDegree F₂) (disjoint_singleton.mpr hvr)
    obtain ⟨hvX, hrX⟩ := TerminalCut.isAdmissible_singleton.mp hX.admissible
    calc localEdgeConn F₁ r v ≤ cutInDegree F₁ X := localEdgeConn_le_cutInDegree F₁ hvX hrX
      _ ≤ cutInDegree F₂ X := cutInDegree_mono h X
      _ = localEdgeConn F₂ r v := hX.pairMinimumValue_eq.symm

/-- Adding a single arrow increases `λ_F(r, v)` by at most `1`. -/
theorem localEdgeConn_insert_le_add_one [∀ u v, DecidableEq (Q u v)]
    (F : Finset (Σ u v, Q u v)) (e : Σ u w, Q u w) (r v : V) :
    localEdgeConn (insert e F) r v ≤ localEdgeConn F r v + 1 := by
  by_cases hvr : v = r
  · subst hvr; simp
  · obtain ⟨X, hX⟩ := TerminalCut.exists_minimum (cutInDegree F) (disjoint_singleton.mpr hvr)
    obtain ⟨hvX, hrX⟩ := TerminalCut.isAdmissible_singleton.mp hX.admissible
    calc localEdgeConn (insert e F) r v ≤ cutInDegree (insert e F) X :=
          localEdgeConn_le_cutInDegree _ hvX hrX
      _ ≤ cutInDegree F X + 1 := cutInDegree_insert_le_add_one F e X
      _ = localEdgeConn F r v + 1 := by rw [← hX.pairMinimumValue_eq, localEdgeConn_def]

/-- Deleting a single arrow decreases `λ_F(r, v)` by at most `1`. -/
theorem localEdgeConn_le_erase_add_one [∀ u v, DecidableEq (Q u v)]
    (F : Finset (Σ u v, Q u v)) (e : Σ u w, Q u w) (r v : V) :
    localEdgeConn F r v ≤ localEdgeConn (F.erase e) r v + 1 := by
  by_cases he : e ∈ F
  · simpa [insert_erase he] using localEdgeConn_insert_le_add_one (F.erase e) e r v
  · rw [erase_eq_of_notMem he]; exact Nat.le_succ _

/-- **Weak duality for arrow-disjoint walks.** Every family of pairwise arrow-disjoint `r`--`v`
walks in `restrictHom F` has size at most `λ_F(r, v)`. -/
theorem card_le_localEdgeConn_of_paths {ι : Type*} [Fintype ι] {F : Finset (Σ u v, Q u v)}
    {r v : V} (hv : v ≠ r) {P : ι → ArrowWalk (restrictHom F) r v}
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Fintype.card ι ≤ localEdgeConn F r v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ (x y : V) : Fintype (restrictHom F x y) := @Fintype.ofFinite _ (finite_restrictHom F x y)
  obtain ⟨X, hX⟩ := TerminalCut.exists_minimum (cutInDegree F) (disjoint_singleton.mpr hv)
  obtain ⟨hvX, hrX⟩ := TerminalCut.isAdmissible_singleton.mp hX.admissible
  let A : Finset (Σ x y, restrictHom F x y) := univ.filter fun a ↦ a.1 ∈ Xᶜ ∧ a.2.1 ∈ X
  have hsep : ¬ ReachableWithout (A : Set (Σ x y, restrictHom F x y)) r v := by
    have hadm : TerminalCut.IsAdmissible {r} {v} Xᶜ :=
      TerminalCut.isAdmissible_singleton.mpr ⟨mem_compl.mpr hrX, by simpa using hvX⟩
    exact hadm.not_reachableWithout_of_cut_subset
      (fun x y e hx hy ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hx, by simpa using hy⟩))
      r (mem_singleton_self r) v (mem_singleton_self v)
  have hcard : A.card = cutInDegree F X := by
    rw [cutInDegree_eq_arrowSum F X, arrowSum_one, Nat.cast_id]
  calc Fintype.card ι ≤ A.card := by
        simpa [Nat.card_eq_fintype_card] using natCard_le_card_of_not_reachableWithout hP hsep
    _ = cutInDegree F X := hcard
    _ = localEdgeConn F r v := hX.pairMinimumValue_eq.symm

/-- **Menger's theorem for `localEdgeConn`, attainment form.** For `v ≠ r`, there exist
`λ_F(r, v)` pairwise arrow-disjoint directed paths from `r` to `v` in `restrictHom F`. -/
theorem exists_paths_eq_localEdgeConn (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    ∃ P : Fin (localEdgeConn F r v) → ArrowWalk (restrictHom F) r v,
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ (x y : V) : Fintype (restrictHom F x y) := @Fintype.ofFinite _ (finite_restrictHom F x y)
  obtain ⟨k, P, A, hP, hdisj, hsep, hAk⟩ :=
    exists_paths_arrowSeparator_card_eq (Q := restrictHom F) hv.symm
  have hkle : k ≤ localEdgeConn F r v := by simpa using card_le_localEdgeConn_of_paths hv hdisj
  let S : Finset V := univ.filter (ReachableWithout (A : Set (Σ x y, restrictHom F x y)) r)
  have hrS : r ∈ S := mem_filter.mpr ⟨mem_univ r, .refl _ r⟩
  have hvS : v ∉ S := fun h ↦ hsep (mem_filter.mp h).2
  have hsub : (univ.filter fun a : Σ x y, restrictHom F x y ↦ a.1 ∈ Sᶜᶜ ∧ a.2.1 ∈ Sᶜ) ⊆ A := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and, compl_compl, mem_compl] at ha
    by_contra haA
    exact ha.2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha.1).2.tail a.2.2 haA⟩)
  have hle : localEdgeConn F r v ≤ k := by
    calc localEdgeConn F r v ≤ cutInDegree F Sᶜ :=
          localEdgeConn_le_cutInDegree F (mem_compl.mpr hvS) (by simpa using hrS)
      _ = (univ.filter fun a : Σ x y, restrictHom F x y ↦ a.1 ∈ Sᶜᶜ ∧ a.2.1 ∈ Sᶜ).card := by
          rw [cutInDegree_eq_arrowSum F Sᶜ, arrowSum_one, Nat.cast_id]
      _ ≤ A.card := card_le_card hsub
      _ = k := hAk
  have hk_eq : k = localEdgeConn F r v := le_antisymm hkle hle
  exact hk_eq ▸ ⟨P, hP, hdisj⟩

/-- **Menger's theorem for `localEdgeConn`, threshold form.** For `v ≠ r` and `k : ℕ`,
`k ≤ λ_F(r, v)` iff there exist `k` pairwise arrow-disjoint directed `r`--`v` paths in `F`. -/
theorem le_localEdgeConn_iff_exists_paths (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r)
    (k : ℕ) :
    k ≤ localEdgeConn F r v ↔
      ∃ P : Fin k → ArrowWalk (restrictHom F) r v,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  refine ⟨fun hk ↦ ?_, fun ⟨P, _, hdisj⟩ ↦ by simpa using card_le_localEdgeConn_of_paths hv hdisj⟩
  obtain ⟨P, hP, hdisj⟩ := exists_paths_eq_localEdgeConn F hv
  exact ⟨fun i ↦ P (Fin.castLE hk i), fun i ↦ hP _,
    hdisj.comp_of_injective (Fin.castLE_injective hk)⟩

end LocalEdgeConn

section UnitFlows

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- **Weak duality for unit-capacity flows.** Every integer unit-capacity `r`--`v` flow in
`restrictHom F` has value at most `λ_F(r, v)`. -/
theorem val_le_localEdgeConn (F : Finset (Σ u v, Q u v)) [∀ u v, Fintype (restrictHom F u v)]
    {r v : V} (f : Flow (1 : Assignment (restrictHom F) ℤ) r v) :
    f.val ≤ (localEdgeConn F r v : ℤ) := by
  by_cases hvr : v = r
  · subst hvr
    rw [f.toBoundedFlow.val_eq_zero_of_eq rfl, localEdgeConn_self, Nat.cast_zero]
  · obtain ⟨X, hX⟩ := TerminalCut.exists_minimum (cutInDegree F) (disjoint_singleton.mpr hvr)
    obtain ⟨hvX, hrX⟩ := TerminalCut.isAdmissible_singleton.mp hX.admissible
    have hle := f.val_le_arrowSum (S := Xᶜ) (mem_compl.mpr hrX) (by simpa using hvX)
    rw [compl_compl, ← cutInDegree_eq_arrowSum_int F X, ← hX.pairMinimumValue_eq] at hle
    exact hle

/-- **Max-flow/min-cut attainment for unit-capacity flows.** There exists an integer unit-capacity
`r`--`v` flow in `restrictHom F` whose value equals `λ_F(r, v)`. -/
theorem exists_flow_val_eq_localEdgeConn (F : Finset (Σ u v, Q u v))
    [∀ u v, Fintype (restrictHom F u v)] (r v : V) :
    ∃ f : Flow (1 : Assignment (restrictHom F) ℤ) r v, f.val = (localEdgeConn F r v : ℤ) := by
  by_cases hvr : v = r
  · subst hvr; exact ⟨Flow.zero fun _ _ _ ↦ zero_le_one, by simp⟩
  · obtain ⟨f, S, hrS, hvS, hval⟩ :=
      Flow.exists_val_eq_arrowSum (Q := restrictHom F) (cap := (1 : Assignment (restrictHom F) ℤ))
        (Ne.symm hvr) (fun _ _ _ ↦ zero_le_one)
    refine ⟨f, le_antisymm (val_le_localEdgeConn F f) ?_⟩
    have hcut : (localEdgeConn F r v : ℤ) ≤ (cutInDegree F Sᶜ : ℤ) :=
      Nat.cast_le.mpr (localEdgeConn_le_cutInDegree F (mem_compl.mpr hvS) (by simpa using hrS))
    rw [cutInDegree_eq_arrowSum_int F Sᶜ, compl_compl] at hcut
    exact hcut.trans hval.symm.le

/-- An integer unit-capacity `r`--`v` flow in `restrictHom F` is maximum iff its value equals
`λ_F(r, v)`. -/
theorem isMaximum_iff_val_eq_localEdgeConn (F : Finset (Σ u v, Q u v))
    [∀ u v, Fintype (restrictHom F u v)] {r v : V}
    (f : Flow (1 : Assignment (restrictHom F) ℤ) r v) :
    f.IsMaximum ↔ f.val = (localEdgeConn F r v : ℤ) := by
  refine ⟨fun hf ↦ ?_, fun hval ↦ Flow.isMaximum_iff.mpr fun g ↦ hval ▸ val_le_localEdgeConn F g⟩
  obtain ⟨g, hg⟩ := exists_flow_val_eq_localEdgeConn F r v
  exact le_antisymm (val_le_localEdgeConn F f) (hg ▸ Flow.isMaximum_iff.mp hf g)

/-- **Augmenting-path criterion for `localEdgeConn`.** For `v ≠ r`, an integer unit-capacity
`r`--`v` flow `f` in `restrictHom F` has value strictly less than `λ_F(r, v)` iff `v` is positively
reachable from `r` in the residual network of `f`. -/
theorem val_lt_localEdgeConn_iff_positiveReachable (F : Finset (Σ u v, Q u v))
    [∀ u v, Fintype (restrictHom F u v)] {r v : V} (hv : v ≠ r)
    (f : Flow (1 : Assignment (restrictHom F) ℤ) r v) :
    f.val < (localEdgeConn F r v : ℤ) ↔
      PositiveReachable (residualCapacity 0 (1 : Assignment (restrictHom F) ℤ) f.toFun) r v := by
  have hle := val_le_localEdgeConn F f
  rw [← not_iff_not, not_lt]
  have hge_iff : (localEdgeConn F r v : ℤ) ≤ f.val ↔ f.val = (localEdgeConn F r v : ℤ) :=
    ⟨fun h ↦ le_antisymm hle h, le_of_eq ∘ Eq.symm⟩
  rw [hge_iff, ← isMaximum_iff_val_eq_localEdgeConn F f,
    Flow.isMaximum_iff_not_positiveReachable hv.symm f]

end UnitFlows

/-! ### 4. Tight Sets, Extremal Tight Sets, and Lovász's Uncrossing Lemmas -/

section TightSets

variable {V : Type u} {Q : V → V → Type v} [Finite V] [DecidableEq V]

/-- A vertex set `X : Finset V` is `v`-tight in `F` with respect to root `r` if `v ∈ X`, `r ∉ X`,
and `cutInDegree F X = localEdgeConn F r v`. -/
def IsTightSet (F : Finset (Σ u v, Q u v)) (r v : V) (X : Finset V) : Prop :=
  v ∈ X ∧ r ∉ X ∧ cutInDegree F X = localEdgeConn F r v

/-- Definitional unfolding of `IsTightSet`. -/
theorem isTightSet_def (F : Finset (Σ u v, Q u v)) (r v : V) (X : Finset V) :
    IsTightSet F r v X = (v ∈ X ∧ r ∉ X ∧ cutInDegree F X = localEdgeConn F r v) := rfl

@[grind =]
theorem isTightSet_iff {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V} :
    IsTightSet F r v X ↔ v ∈ X ∧ r ∉ X ∧ cutInDegree F X = localEdgeConn F r v := Iff.rfl

theorem IsTightSet.mem {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V}
    (hX : IsTightSet F r v X) : v ∈ X := hX.1

theorem IsTightSet.root_notMem {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V}
    (hX : IsTightSet F r v X) : r ∉ X := hX.2.1

theorem IsTightSet.cutInDegree_eq {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V}
    (hX : IsTightSet F r v X) : cutInDegree F X = localEdgeConn F r v := hX.2.2

theorem IsTightSet.ne_root {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V}
    (hX : IsTightSet F r v X) : v ≠ r := fun h ↦ hX.root_notMem (h ▸ hX.mem)

/-- `IsTightSet F r v X` is equivalent to `TerminalCut.IsMinimum (cutInDegree F) {v} {r} X`. -/
theorem isTightSet_iff_isMinimum {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V} :
    IsTightSet F r v X ↔ TerminalCut.IsMinimum (cutInDegree F) {v} {r} X :=
  (TerminalCut.isMinimum_singleton_iff_pairMinimumValue_eq (cutInDegree F)).symm

/-- Every `v ≠ r` admits at least one `v`-tight set. -/
theorem exists_isTightSet (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    ∃ X : Finset V, IsTightSet F r v X := by
  obtain ⟨X, hX⟩ := TerminalCut.exists_minimum (cutInDegree F) (disjoint_singleton.mpr hv)
  exact ⟨X, isTightSet_iff_isMinimum.mpr hX⟩

private theorem isTightSet_inter_and_union_of_mem {F : Finset (Σ u v, Q u v)} {r u v : V}
    {X Y : Finset V} (hX : IsTightSet F r u X) (hY : IsTightSet F r v Y) (hu : u ∈ Y) :
    IsTightSet F r u (X ∩ Y) ∧ IsTightSet F r v (X ∪ Y) := by
  have huXY : u ∈ X ∩ Y := mem_inter.mpr ⟨hX.mem, hu⟩
  have hvXY : v ∈ X ∪ Y := mem_union_right X hY.mem
  have hrI : r ∉ X ∩ Y := fun h ↦ hX.root_notMem (mem_inter.mp h).1
  have hrU : r ∉ X ∪ Y := fun h ↦ (mem_union.mp h).elim hX.root_notMem hY.root_notMem
  have hsub := (isSubmodular_cutInDegree F).apply X Y
  have hleU := localEdgeConn_le_cutInDegree F hvXY hrU
  have hleI := localEdgeConn_le_cutInDegree F huXY hrI
  have hXeq := hX.cutInDegree_eq
  have hYeq := hY.cutInDegree_eq
  exact ⟨⟨huXY, hrI, by omega⟩, ⟨hvXY, hrU, by omega⟩⟩

/-- **Uncrossing of tight sets (intersection).** If `X` is `u`-tight, `Y` is `v`-tight, and
`u ∈ Y`, then `X ∩ Y` is `u`-tight. -/
theorem IsTightSet.inter_of_mem {F : Finset (Σ u v, Q u v)} {r u v : V} {X Y : Finset V}
    (hX : IsTightSet F r u X) (hY : IsTightSet F r v Y) (hu : u ∈ Y) :
    IsTightSet F r u (X ∩ Y) := (isTightSet_inter_and_union_of_mem hX hY hu).1

/-- **Uncrossing of tight sets (union).** If `X` is `u`-tight, `Y` is `v`-tight, and `u ∈ Y`, then
`X ∪ Y` is `v`-tight. -/
theorem IsTightSet.union_of_mem {F : Finset (Σ u v, Q u v)} {r u v : V} {X Y : Finset V}
    (hX : IsTightSet F r u X) (hY : IsTightSet F r v Y) (hu : u ∈ Y) :
    IsTightSet F r v (X ∪ Y) := (isTightSet_inter_and_union_of_mem hX hY hu).2

/-- The intersection of two `v`-tight sets is `v`-tight. -/
theorem IsTightSet.inter {F : Finset (Σ u v, Q u v)} {r v : V} {X Y : Finset V}
    (hX : IsTightSet F r v X) (hY : IsTightSet F r v Y) : IsTightSet F r v (X ∩ Y) :=
  hX.inter_of_mem hY hY.mem

/-- The union of two `v`-tight sets is `v`-tight. -/
theorem IsTightSet.union {F : Finset (Σ u v, Q u v)} {r v : V} {X Y : Finset V}
    (hX : IsTightSet F r v X) (hY : IsTightSet F r v Y) : IsTightSet F r v (X ∪ Y) :=
  hX.union_of_mem hY hY.mem

/-- The unique smallest `v`-tight set `T^F_v` (for `v ≠ r`), defined via
`TauCeti.TerminalCut.smallest (isSubmodular_cutInDegree F)`, and `∅` when `v = r`. -/
noncomputable def minTightSet (F : Finset (Σ u v, Q u v)) (r v : V) : Finset V :=
  if h : v = r then ∅
  else TerminalCut.smallest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr h)

/-- Definitional unfolding of `minTightSet`. -/
theorem minTightSet_def (F : Finset (Σ u v, Q u v)) (r v : V) :
    minTightSet F r v =
      if h : v = r then ∅
      else TerminalCut.smallest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr h) := rfl

@[simp]
theorem minTightSet_self (F : Finset (Σ u v, Q u v)) (r : V) : minTightSet F r r = ∅ := by
  simp [minTightSet_def]

theorem minTightSet_of_ne (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    minTightSet F r v =
      TerminalCut.smallest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr hv) := by
  simp [minTightSet_def, hv]

/-- The unique largest `v`-tight set `M^F_v` (for `v ≠ r`), defined via
`TauCeti.TerminalCut.largest (isSubmodular_cutInDegree F)`, and `∅` when `v = r`. -/
noncomputable def maxTightSet (F : Finset (Σ u v, Q u v)) (r v : V) : Finset V :=
  if h : v = r then ∅
  else TerminalCut.largest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr h)

/-- Definitional unfolding of `maxTightSet`. -/
theorem maxTightSet_def (F : Finset (Σ u v, Q u v)) (r v : V) :
    maxTightSet F r v =
      if h : v = r then ∅
      else TerminalCut.largest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr h) := rfl

@[simp]
theorem maxTightSet_self (F : Finset (Σ u v, Q u v)) (r : V) : maxTightSet F r r = ∅ := by
  simp [maxTightSet_def]

theorem maxTightSet_of_ne (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    maxTightSet F r v =
      TerminalCut.largest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr hv) := by
  simp [maxTightSet_def, hv]

/-- For `v ≠ r`, `minTightSet F r v` is `v`-tight. -/
theorem isTightSet_minTightSet (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    IsTightSet F r v (minTightSet F r v) := by
  rw [minTightSet_of_ne F hv, isTightSet_iff_isMinimum]
  exact (TerminalCut.isLeast_smallest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr hv)).1

/-- For `v ≠ r`, `minTightSet F r v` is contained in every `v`-tight set. -/
theorem minTightSet_subset_of_isTightSet {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V}
    (hX : IsTightSet F r v X) : minTightSet F r v ⊆ X := by
  rw [minTightSet_of_ne F hX.ne_root]
  exact (TerminalCut.isLeast_smallest (isSubmodular_cutInDegree F)
    (disjoint_singleton.mpr hX.ne_root)).2 (isTightSet_iff_isMinimum.mp hX)

/-- For `v ≠ r`, `v ∈ minTightSet F r v`. -/
theorem mem_minTightSet_self (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    v ∈ minTightSet F r v := (isTightSet_minTightSet F hv).mem

/-- For every `v`, `r ∉ minTightSet F r v`. -/
theorem root_notMem_minTightSet (F : Finset (Σ u v, Q u v)) (r v : V) :
    r ∉ minTightSet F r v := by
  by_cases hv : v = r
  · subst hv; simp
  · exact (isTightSet_minTightSet F hv).root_notMem

/-- For `v ≠ r`, `u ∈ T^F_v` iff `u` belongs to every `v`-tight set. -/
theorem mem_minTightSet_iff (F : Finset (Σ u v, Q u v)) {r v u : V} (hv : v ≠ r) :
    u ∈ minTightSet F r v ↔ ∀ X : Finset V, IsTightSet F r v X → u ∈ X := by
  rw [minTightSet_of_ne F hv, TerminalCut.mem_smallest_iff]
  exact forall_congr' fun _ ↦ imp_congr_left isTightSet_iff_isMinimum.symm

/-- For `v ≠ r`, `maxTightSet F r v` is `v`-tight. -/
theorem isTightSet_maxTightSet (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    IsTightSet F r v (maxTightSet F r v) := by
  rw [maxTightSet_of_ne F hv, isTightSet_iff_isMinimum]
  exact (TerminalCut.isGreatest_largest (isSubmodular_cutInDegree F) (disjoint_singleton.mpr hv)).1

/-- For `v ≠ r`, every `v`-tight set is contained in `maxTightSet F r v`. -/
theorem subset_maxTightSet_of_isTightSet {F : Finset (Σ u v, Q u v)} {r v : V} {X : Finset V}
    (hX : IsTightSet F r v X) : X ⊆ maxTightSet F r v := by
  rw [maxTightSet_of_ne F hX.ne_root]
  exact (TerminalCut.isGreatest_largest (isSubmodular_cutInDegree F)
    (disjoint_singleton.mpr hX.ne_root)).2 (isTightSet_iff_isMinimum.mp hX)

/-- For `v ≠ r`, `v ∈ maxTightSet F r v`. -/
theorem mem_maxTightSet_self (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    v ∈ maxTightSet F r v := (isTightSet_maxTightSet F hv).mem

/-- For every `v`, `r ∉ maxTightSet F r v`. -/
theorem root_notMem_maxTightSet (F : Finset (Σ u v, Q u v)) (r v : V) :
    r ∉ maxTightSet F r v := by
  by_cases hv : v = r
  · subst hv; simp
  · exact (isTightSet_maxTightSet F hv).root_notMem

/-- For `v ≠ r`, `u ∈ M^F_v` iff `u` belongs to some `v`-tight set. -/
theorem mem_maxTightSet_iff (F : Finset (Σ u v, Q u v)) {r v u : V} (hv : v ≠ r) :
    u ∈ maxTightSet F r v ↔ ∃ X : Finset V, IsTightSet F r v X ∧ u ∈ X := by
  rw [maxTightSet_of_ne F hv, TerminalCut.mem_largest_iff]
  exact exists_congr fun _ ↦ and_congr_left' isTightSet_iff_isMinimum.symm

/-- `minTightSet F r v ⊆ maxTightSet F r v` for every vertex `v`. -/
theorem minTightSet_subset_maxTightSet (F : Finset (Σ u v, Q u v)) (r v : V) :
    minTightSet F r v ⊆ maxTightSet F r v := by
  by_cases hv : v = r
  · subst hv; simp
  · exact minTightSet_subset_of_isTightSet (isTightSet_maxTightSet F hv)

/-- **Monotonicity of largest tight sets.** If `u ∈ M^F_v`, then `M^F_u ⊆ M^F_v`. -/
theorem maxTightSet_subset_of_mem {F : Finset (Σ u v, Q u v)} {r u v : V}
    (hu : u ∈ maxTightSet F r v) : maxTightSet F r u ⊆ maxTightSet F r v := by
  have hv : v ≠ r := by rintro rfl; simp at hu
  have hur : u ≠ r := fun h ↦ root_notMem_maxTightSet F r v (h ▸ hu)
  exact subset_union_left.trans (subset_maxTightSet_of_isTightSet
    ((isTightSet_maxTightSet F hur).union_of_mem (isTightSet_maxTightSet F hv) hu))

/-- **Monotonicity of smallest tight sets.** If `u ∈ T^F_v`, then `T^F_u ⊆ T^F_v`. -/
theorem minTightSet_subset_of_mem {F : Finset (Σ u v, Q u v)} {r u v : V}
    (hu : u ∈ minTightSet F r v) : minTightSet F r u ⊆ minTightSet F r v := by
  have hv : v ≠ r := by rintro rfl; simp at hu
  have hur : u ≠ r := fun h ↦ root_notMem_minTightSet F r v (h ▸ hu)
  exact (minTightSet_subset_of_isTightSet
    ((isTightSet_minTightSet F hur).inter_of_mem (isTightSet_minTightSet F hv) hu)).trans
    inter_subset_right

end TightSets

/-! ### 5. Arc-Deletion and Arc-Insertion Criteria via Extremal Tight Sets -/

section ArcDeletionInsertion

variable {V : Type u} {Q : V → V → Type v} [Finite V] [DecidableEq V]

/-- For an arrow `e ∈ F` with head `e.2.1 ≠ r`, `e` does not enter `T^F_{e.2.1}` iff
`e.1 ∈ T^F_{e.2.1}`. -/
theorem notMem_cutInArcs_minTightSet_iff {F : Finset (Σ u v, Q u v)} {r : V}
    {e : Σ u v, Q u v} (he : e ∈ F) (hv : e.2.1 ≠ r) :
    e ∉ cutInArcs F (minTightSet F r e.2.1) ↔ e.1 ∈ minTightSet F r e.2.1 := by
  simp [mem_cutInArcs, he, mem_minTightSet_self F hv]

/-- **Lovász's deletion lemma (tight-set form).** For an arrow `e ∈ F` with head `e.2.1 ≠ r`,
`e.1 ∈ T^F_{e.2.1}` iff `e` enters no `w`-tight set for any `w ≠ r`. -/
theorem mem_minTightSet_iff_forall_isTightSet_notMem_cutInArcs {F : Finset (Σ u v, Q u v)} {r : V}
    {e : Σ u v, Q u v} (he : e ∈ F) (hv : e.2.1 ≠ r) :
    e.1 ∈ minTightSet F r e.2.1 ↔
      ∀ w ≠ r, ∀ Y : Finset V, IsTightSet F r w Y → e ∉ cutInArcs F Y := by
  refine ⟨fun hu w _ Y hY heY ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨-, he₁, he₂⟩ := mem_cutInArcs.mp heY
    have hinter := (isTightSet_minTightSet F hv).inter_of_mem hY he₂
    exact he₁ (mem_inter.mp (minTightSet_subset_of_isTightSet hinter hu)).2
  · exact (notMem_cutInArcs_minTightSet_iff he hv).mp
      (hall e.2.1 hv _ (isTightSet_minTightSet F hv))

/-- Deleting an arrow `e ∈ F` preserves `λ(r, w)` (for `w ≠ r`) iff `e` enters no `w`-tight set
in `F`. -/
theorem localEdgeConn_erase_eq_iff_forall_isTightSet [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r w : V} {e : Σ u v, Q u v} (he : e ∈ F) (hw : w ≠ r) :
    localEdgeConn (F.erase e) r w = localEdgeConn F r w ↔
      ∀ Y : Finset V, IsTightSet F r w Y → e ∉ cutInArcs F Y := by
  refine ⟨fun heq Y hY heY ↦ ?_, fun hall ↦ ?_⟩
  · have hcut : cutInDegree (F.erase e) Y = cutInDegree F Y - 1 := by
      have hmem := (mem_cutInArcs.mp heY).2
      simp [cutInDegree_erase he Y, hmem]
    have hpos : 0 < cutInDegree F Y := card_pos.mpr ⟨e, heY⟩
    have hle := localEdgeConn_le_cutInDegree (F.erase e) hY.mem hY.root_notMem
    rw [heq, hcut, hY.cutInDegree_eq] at hle
    rw [hY.cutInDegree_eq] at hpos
    omega
  · refine le_antisymm (localEdgeConn_mono (erase_subset e F) r w) ?_
    obtain ⟨Y, hY⟩ := exists_isTightSet (F.erase e) hw
    have hle_F := localEdgeConn_le_cutInDegree F hY.mem hY.root_notMem
    rw [← hY.cutInDegree_eq, cutInDegree_erase he Y]
    split_ifs with heY
    · by_cases hlt : localEdgeConn F r w < cutInDegree F Y
      · omega
      · exfalso
        have hY_tight : IsTightSet F r w Y :=
          ⟨hY.mem, hY.root_notMem, le_antisymm (not_lt.mp hlt) hle_F⟩
        exact hall Y hY_tight (mem_cutInArcs.mpr ⟨he, heY⟩)
    · rw [Nat.sub_zero]
      exact hle_F

/-- **Lovász's deletion lemma (connectivity form).** For an arrow `e ∈ F` with head `e.2.1 ≠ r`,
`e.1 ∈ T^F_{e.2.1}` iff deleting `e` preserves `λ(r, w)` for every `w ≠ r`. -/
theorem mem_minTightSet_iff_forall_localEdgeConn_erase_eq [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r : V} {e : Σ u v, Q u v} (he : e ∈ F) (hv : e.2.1 ≠ r) :
    e.1 ∈ minTightSet F r e.2.1 ↔
      ∀ w ≠ r, localEdgeConn (F.erase e) r w = localEdgeConn F r w := by
  rw [mem_minTightSet_iff_forall_isTightSet_notMem_cutInArcs he hv]
  exact forall₂_congr fun w hw ↦ (localEdgeConn_erase_eq_iff_forall_isTightSet he hw).symm

/-- Four-way equivalence (`List.TFAE`) for Lovász's arc-deletion lemma on `e ∈ F` with
`e.2.1 ≠ r`. -/
theorem tfae_mem_minTightSet [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)} {r : V}
    {e : Σ u v, Q u v} (he : e ∈ F) (hv : e.2.1 ≠ r) :
    List.TFAE [
      e.1 ∈ minTightSet F r e.2.1,
      e ∉ cutInArcs F (minTightSet F r e.2.1),
      ∀ w ≠ r, ∀ Y : Finset V, IsTightSet F r w Y → e ∉ cutInArcs F Y,
      ∀ w ≠ r, localEdgeConn (F.erase e) r w = localEdgeConn F r w
    ] := by
  tfae_have 1 ↔ 2 := (notMem_cutInArcs_minTightSet_iff he hv).symm
  tfae_have 1 ↔ 3 := mem_minTightSet_iff_forall_isTightSet_notMem_cutInArcs he hv
  tfae_have 1 ↔ 4 := mem_minTightSet_iff_forall_localEdgeConn_erase_eq he hv
  tfae_finish

/-- Adding an arrow `e ∉ F` increases `λ(r, w)` (for `w ≠ r`) by `1` iff `e` enters every
`w`-tight set in `F`. -/
theorem localEdgeConn_insert_eq_add_one_iff [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r w : V} {e : Σ u v, Q u v} (he : e ∉ F) (hw : w ≠ r) :
    localEdgeConn (insert e F) r w = localEdgeConn F r w + 1 ↔
      ∀ Y : Finset V, IsTightSet F r w Y → e.1 ∉ Y ∧ e.2.1 ∈ Y := by
  refine ⟨fun heq Y hY ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnot
    have hle := localEdgeConn_le_cutInDegree (insert e F) hY.mem hY.root_notMem
    rw [heq, cutInDegree_insert he Y, hY.cutInDegree_eq] at hle
    simp only [hnot, ↓reduceIte, add_zero] at hle
    omega
  · refine le_antisymm (localEdgeConn_insert_le_add_one F e r w) ?_
    obtain ⟨Y, hY⟩ := exists_isTightSet (insert e F) hw
    have hle_F := localEdgeConn_le_cutInDegree F hY.mem hY.root_notMem
    rw [← hY.cutInDegree_eq, cutInDegree_insert he Y]
    by_cases hlt : localEdgeConn F r w < cutInDegree F Y
    · split_ifs <;> omega
    · have hY_tight : IsTightSet F r w Y :=
        ⟨hY.mem, hY.root_notMem, le_antisymm (not_lt.mp hlt) hle_F⟩
      simp [hall Y hY_tight, hY_tight.cutInDegree_eq]

/-- If `e ∉ F` enters `M^F_v`, then adding `e` increases `λ(r, e.2.1)` by `1`. -/
theorem localEdgeConn_insert_eq_add_one_of_mem_maxTightSet [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r v : V} {e : Σ u v, Q u v} (he : e ∉ F)
    (hu : e.1 ∉ maxTightSet F r v) (hw : e.2.1 ∈ maxTightSet F r v) :
    localEdgeConn (insert e F) r e.2.1 = localEdgeConn F r e.2.1 + 1 := by
  have hwr : e.2.1 ≠ r := fun h ↦ root_notMem_maxTightSet F r v (h ▸ hw)
  rw [localEdgeConn_insert_eq_add_one_iff he hwr]
  intro Y hY
  have hYsub := (subset_maxTightSet_of_isTightSet hY).trans (maxTightSet_subset_of_mem hw)
  exact ⟨fun h1 ↦ hu (hYsub h1), hY.mem⟩

end ArcDeletionInsertion

/-! ### 6. Vertex Deletion, Sinks, and Acyclicity -/

section SinkAndAcyclic

variable {V : Type u} {Q : V → V → Type v}

/-- Delete all arrows incident to a vertex `t` (both incoming and outgoing) from `F`. -/
def deleteVertex [DecidableEq V] (F : Finset (Σ u v, Q u v)) (t : V) :
    Finset (Σ u v, Q u v) :=
  F.filter fun a ↦ a.1 ≠ t ∧ a.2.1 ≠ t

/-- Definitional unfolding of `deleteVertex`. -/
theorem deleteVertex_def [DecidableEq V] (F : Finset (Σ u v, Q u v)) (t : V) :
    deleteVertex F t = F.filter fun a ↦ a.1 ≠ t ∧ a.2.1 ≠ t := rfl

@[simp, grind =]
theorem mem_deleteVertex [DecidableEq V] {F : Finset (Σ u v, Q u v)} {t : V}
    {a : Σ u v, Q u v} : a ∈ deleteVertex F t ↔ a ∈ F ∧ a.1 ≠ t ∧ a.2.1 ≠ t := mem_filter

theorem deleteVertex_subset [DecidableEq V] (F : Finset (Σ u v, Q u v)) (t : V) :
    deleteVertex F t ⊆ F := filter_subset _ F

theorem deleteVertex_mono [DecidableEq V] {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (t : V) :
    deleteVertex F₁ t ⊆ deleteVertex F₂ t := filter_subset_filter _ h

@[simp]
theorem deleteVertex_empty [DecidableEq V] (t : V) :
    deleteVertex (∅ : Finset (Σ u v, Q u v)) t = ∅ := by simp [deleteVertex_def]

/-- A vertex `t` is a sink of `F` if no arrow in `F` leaves `t`. -/
def IsSink (F : Finset (Σ u v, Q u v)) (t : V) : Prop := ∀ a ∈ F, a.1 ≠ t

/-- Definitional unfolding of `IsSink`. -/
theorem isSink_def (F : Finset (Σ u v, Q u v)) (t : V) : IsSink F t = ∀ a ∈ F, a.1 ≠ t := rfl

@[grind =]
theorem isSink_iff {F : Finset (Σ u v, Q u v)} {t : V} : IsSink F t ↔ ∀ a ∈ F, a.1 ≠ t := Iff.rfl

theorem isSink_iff_outDegree_eq_zero [DecidableEq V] {F : Finset (Σ u v, Q u v)} {t : V} :
    IsSink F t ↔ outDegree F t = 0 := outDegree_eq_zero_iff.symm

/-- `IsSink F t` agrees with `TauCeti.Quiver.IsSink` on the restricted quiver `restrictHom F`. -/
theorem isSink_iff_quiverIsSink {F : Finset (Σ u v, Q u v)} {t : V} :
    IsSink F t ↔ @TauCeti.Quiver.IsSink V ⟨restrictHom F⟩ t := by
  rw [isSink_iff, @TauCeti.Quiver.isSink_iff V ⟨restrictHom F⟩ t]
  refine ⟨fun h b ↦ ⟨fun e ↦ h ⟨t, b, e.val⟩ e.property rfl⟩, fun h ⟨u, v, e⟩ he hu ↦ ?_⟩
  subst hu
  exact (h v).elim ⟨e, he⟩

theorem IsSink.anti {F₁ F₂ : Finset (Σ u v, Q u v)} {t : V} (h : F₁ ⊆ F₂) (hs : IsSink F₂ t) :
    IsSink F₁ t := fun a ha ↦ hs a (h ha)

/-- For a sink `t`, `deleteVertex F t` equals `F \ inArcs F t`. -/
theorem IsSink.deleteVertex_eq_sdiff_inArcs [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {t : V} (ht : IsSink F t) :
    deleteVertex F t = F \ inArcs F t := by
  ext a
  simp only [mem_deleteVertex, mem_sdiff, mem_inArcs, not_and]
  exact ⟨fun ⟨ha, _, h2⟩ ↦ ⟨ha, fun _ ↦ h2⟩, fun ⟨ha, h2⟩ ↦ ⟨ha, ht a ha, h2 ha⟩⟩

/-- Deleting a sink `t` leaves the in-degree of every vertex `v ≠ t` unchanged. -/
theorem IsSink.inDegree_deleteVertex_eq [DecidableEq V] {F : Finset (Σ u v, Q u v)} {t v : V}
    (ht : IsSink F t) (hvt : v ≠ t) : inDegree (deleteVertex F t) v = inDegree F v := by
  rw [inDegree_def, inDegree_def]
  congr 1; ext a
  simp only [mem_inArcs, mem_deleteVertex]
  exact ⟨fun ⟨⟨ha, _, _⟩, hv⟩ ↦ ⟨ha, hv⟩, fun ⟨ha, hv⟩ ↦ ⟨⟨ha, ht a ha, hv.symm ▸ hvt⟩, hv⟩⟩

/-- If the root `r` is a sink of `F`, then `λ_F(r, v) = 0` for every vertex `v`. -/
theorem IsSink.localEdgeConn_eq_zero_of_eq_root [Finite V] [DecidableEq V]
    {F : Finset (Σ u v, Q u v)} {r : V} (hr : IsSink F r) (v : V) :
    localEdgeConn F r v = 0 := by
  by_cases hv : v = r
  · subst hv; simp
  · let _ : Fintype V := Fintype.ofFinite V
    refine Nat.eq_zero_of_le_zero ?_
    calc localEdgeConn F r v ≤ cutInDegree F ({r}ᶜ) :=
          localEdgeConn_le_cutInDegree F (mem_compl.mpr (by simpa using hv)) (by simp)
      _ = 0 := by
          rw [cutInDegree_def, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro a ha
          exact hr a (mem_cutInArcs.mp ha).1 (by simpa using (mem_cutInArcs.mp ha).2.1)

/-- **Sink deletion preserves local rooted edge-connectivity.** If `t` is a sink of `F` and
`v ≠ t`, then `localEdgeConn (deleteVertex F t) r v = localEdgeConn F r v`. -/
theorem IsSink.localEdgeConn_deleteVertex_eq [Finite V] [DecidableEq V]
    {F : Finset (Σ u v, Q u v)} {t r v : V} (ht : IsSink F t) (hvt : v ≠ t) :
    localEdgeConn (deleteVertex F t) r v = localEdgeConn F r v := by
  by_cases hvr : v = r
  · subst hvr; simp
  · refine le_antisymm (localEdgeConn_mono (deleteVertex_subset F t) r v) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet (deleteVertex F t) hvr
    have hle : localEdgeConn F r v ≤ cutInDegree F (X.erase t) :=
      localEdgeConn_le_cutInDegree F (mem_erase.mpr ⟨hvt, hX.mem⟩)
        (fun h ↦ hX.root_notMem (mem_erase.mp h).2)
    have hsub : cutInArcs F (X.erase t) ⊆ cutInArcs (deleteVertex F t) X := by
      intro a ha
      obtain ⟨haF, ha1, ha2⟩ := mem_cutInArcs.mp ha
      obtain ⟨hat2, ha2X⟩ := mem_erase.mp ha2
      have hat1 : a.1 ≠ t := ht a haF
      exact mem_cutInArcs.mpr
        ⟨mem_deleteVertex.mpr ⟨haF, hat1, hat2⟩, fun h ↦ ha1 (mem_erase.mpr ⟨hat1, h⟩), ha2X⟩
    calc localEdgeConn F r v ≤ cutInDegree F (X.erase t) := hle
      _ ≤ cutInDegree (deleteVertex F t) X := card_le_card hsub
      _ = localEdgeConn (deleteVertex F t) r v := hX.cutInDegree_eq

/-- An arrow subset `F` is acyclic if its restricted quiver `restrictHom F` is acyclic in
`TauCeti.Quiver.IsAcyclic`'s sense (every closed directed walk is trivial). -/
def IsAcyclic (F : Finset (Σ u v, Q u v)) : Prop :=
  @TauCeti.Quiver.IsAcyclic V ⟨restrictHom F⟩

/-- Definitional unfolding of `IsAcyclic`. -/
theorem isAcyclic_def (F : Finset (Σ u v, Q u v)) :
    IsAcyclic F = @TauCeti.Quiver.IsAcyclic V ⟨restrictHom F⟩ := rfl

theorem isAcyclic_iff {F : Finset (Σ u v, Q u v)} :
    IsAcyclic F ↔ @TauCeti.Quiver.IsAcyclic V ⟨restrictHom F⟩ := Iff.rfl

@[simp]
theorem isAcyclic_empty : IsAcyclic (∅ : Finset (Σ u v, Q u v)) := by
  rw [isAcyclic_iff]
  have _ (u v : V) : IsEmpty (restrictHom (∅ : Finset (Σ x y, Q x y)) u v) :=
    ⟨fun e ↦ notMem_empty _ e.property⟩
  exact @TauCeti.Quiver.IsAcyclic.of_isEmpty_hom V ⟨restrictHom ∅⟩ _

/-- Acyclicity is downward closed under arrow subset inclusion. -/
theorem IsAcyclic.anti {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) (hacyc : IsAcyclic F₂) :
    IsAcyclic F₁ :=
  @Prefunctor.isAcyclic_of_codomain V ⟨restrictHom F₁⟩ V ⟨restrictHom F₂⟩
    (prefunctorOfSubset h) hacyc

/-- Acyclicity is preserved by vertex deletion. -/
theorem IsAcyclic.deleteVertex [DecidableEq V] {F : Finset (Σ u v, Q u v)} (h : IsAcyclic F)
    (t : V) : IsAcyclic (deleteVertex F t) := h.anti (deleteVertex_subset F t)

/-- An acyclic arrow subset contains no self-loops. -/
theorem IsAcyclic.ne_of_mem {F : Finset (Σ u v, Q u v)} (h : IsAcyclic F) {a : Σ u v, Q u v}
    (ha : a ∈ F) : a.1 ≠ a.2.1 := by
  intro heq
  rcases a with ⟨u, v, e⟩; dsimp at heq; subst heq
  exact (@TauCeti.Quiver.IsAcyclic.isEmpty_hom_self V ⟨restrictHom F⟩ h u).elim ⟨e, ha⟩

/-- Every acyclic arrow subset on a finite nonempty vertex type has a sink. -/
theorem IsAcyclic.exists_isSink [Finite V] [Nonempty V] {F : Finset (Σ u v, Q u v)}
    (h : IsAcyclic F) : ∃ t : V, IsSink F t := by
  obtain ⟨t, ht⟩ := @TauCeti.Quiver.IsAcyclic.exists_isSink V ⟨restrictHom F⟩ _ _ h
  exact ⟨t, isSink_iff_quiverIsSink.mpr ht⟩

/-- In an acyclic arrow subset `F` on a finite vertex type with root `r`, either there exists a
non-root sink `t ≠ r` or the root `r` itself is a sink. -/
theorem IsAcyclic.exists_isSink_ne_or_isSink_root [Finite V] {F : Finset (Σ u v, Q u v)}
    (h : IsAcyclic F) (r : V) : (∃ t : V, t ≠ r ∧ IsSink F t) ∨ IsSink F r := by
  have : Nonempty V := ⟨r⟩
  obtain ⟨t, ht⟩ := h.exists_isSink
  by_cases htr : t = r
  · exact .inr (htr ▸ ht)
  · exact .inl ⟨t, htr, ht⟩

/-- In an acyclic arrow subset `F`, every nonempty finite vertex subset `S` contains a vertex
`t ∈ S` with no outgoing arrow in `F` to any vertex in `S`. -/
theorem IsAcyclic.exists_mem_forall_notMem_of_nonempty {F : Finset (Σ u v, Q u v)}
    (h : IsAcyclic F) {S : Finset V} (hS : S.Nonempty) :
    ∃ t ∈ S, ∀ a ∈ F, a.1 = t → a.2.1 ∉ S := by
  let Q' : {v // v ∈ S} → {v // v ∈ S} → Type v := fun u v ↦ restrictHom F u.val v.val
  let φ : @Prefunctor {v // v ∈ S} ⟨Q'⟩ V ⟨restrictHom F⟩ :=
    @Prefunctor.mk {v // v ∈ S} ⟨Q'⟩ V ⟨restrictHom F⟩ Subtype.val fun e ↦ e
  have hacyc' : @TauCeti.Quiver.IsAcyclic {v // v ∈ S} ⟨Q'⟩ :=
    @Prefunctor.isAcyclic_of_codomain {v // v ∈ S} ⟨Q'⟩ V ⟨restrictHom F⟩ φ h
  have : Nonempty {v // v ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨t, ht⟩ := @TauCeti.Quiver.IsAcyclic.exists_isSink {v // v ∈ S} ⟨Q'⟩ _ _ hacyc'
  refine ⟨t.val, t.property, fun ⟨u, w, e⟩ he hu hw ↦ ?_⟩
  subst hu
  exact (@TauCeti.Quiver.IsSink.isEmpty_hom {v // v ∈ S} ⟨Q'⟩ t ht ⟨w, hw⟩).elim ⟨e, he⟩

/-- If an acyclic arrow subset `F` has `S` nonempty and closed under outgoing arrows, then either
some `t ∈ S` with `t ≠ r` is a sink of `F`, or `r` itself is a sink of `F`. -/
theorem IsAcyclic.exists_isSink_mem_or_isSink_root {F : Finset (Σ u v, Q u v)}
    (h : IsAcyclic F) {S : Finset V} (hS : S.Nonempty)
    (hclosed : ∀ a ∈ F, a.1 ∈ S → a.2.1 ∈ S) (r : V) :
    (∃ t ∈ S, t ≠ r ∧ IsSink F t) ∨ IsSink F r := by
  obtain ⟨t, htS, ht⟩ := h.exists_mem_forall_notMem_of_nonempty hS
  have htsink : IsSink F t := fun a ha ha1 ↦ ht a ha ha1 (hclosed a ha (ha1 ▸ htS))
  by_cases htr : t = r
  · exact .inr (htr ▸ htsink)
  · exact .inl ⟨t, htS, htr, htsink⟩

end SinkAndAcyclic

/-! ### 7. Non-Vacuity Witnesses (Parallel Arcs, Distinct Extremal Tight Sets, Cycles) -/

section Examples

/-- Two-vertex ambient arrow family with two distinct parallel arrows from `0` to `1`. -/
inductive ParallelTwoHom : Fin 2 → Fin 2 → Type
  | e0 : ParallelTwoHom 0 1
  | e1 : ParallelTwoHom 0 1
  deriving DecidableEq

/-- The two parallel arrows `0 → 1` in `ParallelTwoHom`. -/
def parallelTwoArcs : Finset (Σ u v : Fin 2, ParallelTwoHom u v) :=
  {⟨0, 1, .e0⟩, ⟨0, 1, .e1⟩}

/-- On `Fin 2` with two parallel arrows `0 → 1`, `cutInDegree = 2`, `localEdgeConn = 2`, and
`minTightSet = maxTightSet = {1}` (confirming parallel arcs are counted with multiplicity). -/
theorem localEdgeConn_parallelTwoArcs :
    cutInDegree parallelTwoArcs ({1} : Finset (Fin 2)) = 2 ∧
      localEdgeConn parallelTwoArcs (0 : Fin 2) 1 = 2 ∧
      minTightSet parallelTwoArcs (0 : Fin 2) 1 = {1} ∧
      maxTightSet parallelTwoArcs (0 : Fin 2) 1 = {1} := by
  have hcut : cutInDegree parallelTwoArcs ({1} : Finset (Fin 2)) = 2 := by decide
  have huniq : ∀ X : Finset (Fin 2), (1 : Fin 2) ∈ X → (0 : Fin 2) ∉ X → X = {1} := by
    intro X h1 h0; ext x; fin_cases x <;> simp_all
  have hconn : localEdgeConn parallelTwoArcs (0 : Fin 2) 1 = 2 := by
    refine le_antisymm
      ((localEdgeConn_le_cutInDegree parallelTwoArcs (X := {1}) (by decide) (by decide)).trans_eq
        hcut) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet parallelTwoArcs (by decide : (1 : Fin 2) ≠ 0)
    rw [← hX.cutInDegree_eq, huniq X hX.mem hX.root_notMem, hcut]
  have hmin := isTightSet_minTightSet parallelTwoArcs (by decide : (1 : Fin 2) ≠ 0)
  have hmax := isTightSet_maxTightSet parallelTwoArcs (by decide : (1 : Fin 2) ≠ 0)
  exact ⟨hcut, hconn, huniq _ hmin.mem hmin.root_notMem, huniq _ hmax.mem hmax.root_notMem⟩

/-- Directed path `0 → 1 → 2` on `Fin 3` in the complete unit arrow family. -/
def chainThreeArcs : Finset (Σ _ _ : Fin 3, Unit) := {⟨0, 1, ()⟩, ⟨1, 2, ()⟩}

/-- On the directed path `0 → 1 → 2`, `localEdgeConn = 1`, `minTightSet = {2}`, and
`maxTightSet = {1, 2}`, witnessing strict separation `T_2 ≠ M_2` and negative `IsTightSet`. -/
theorem chainThreeArcs_tight_sets :
    localEdgeConn chainThreeArcs (0 : Fin 3) 2 = 1 ∧
      minTightSet chainThreeArcs (0 : Fin 3) 2 = {2} ∧
      maxTightSet chainThreeArcs (0 : Fin 3) 2 = {1, 2} ∧
      ¬ IsTightSet chainThreeArcs (0 : Fin 3) 2 {0, 2} := by
  have hcut2 : cutInDegree chainThreeArcs ({2} : Finset (Fin 3)) = 1 := by decide
  have hcut12 : cutInDegree chainThreeArcs ({1, 2} : Finset (Fin 3)) = 1 := by decide
  have hconn : localEdgeConn chainThreeArcs (0 : Fin 3) 2 = 1 := by
    refine le_antisymm
      ((localEdgeConn_le_cutInDegree chainThreeArcs (X := {2}) (by decide) (by decide)).trans_eq
        hcut2) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet chainThreeArcs (by decide : (2 : Fin 3) ≠ 0)
    have hXcases : X = {2} ∨ X = {1, 2} := by
      by_cases h1 : (1 : Fin 3) ∈ X
      · right; ext x; have h2 := hX.mem; have h0 := hX.root_notMem; fin_cases x <;> simp_all
      · left; ext x; have h2 := hX.mem; have h0 := hX.root_notMem; fin_cases x <;> simp_all
    rw [← hX.cutInDegree_eq]
    rcases hXcases with rfl | rfl <;> omega
  have ht2 : IsTightSet chainThreeArcs (0 : Fin 3) 2 {2} :=
    ⟨by decide, by decide, hcut2.trans hconn.symm⟩
  have ht12 : IsTightSet chainThreeArcs (0 : Fin 3) 2 {1, 2} :=
    ⟨by decide, by decide, hcut12.trans hconn.symm⟩
  have hmin : minTightSet chainThreeArcs (0 : Fin 3) 2 = {2} :=
    Subset.antisymm (minTightSet_subset_of_isTightSet ht2)
      (singleton_subset_iff.mpr (mem_minTightSet_self chainThreeArcs (by decide)))
  have hmax : maxTightSet chainThreeArcs (0 : Fin 3) 2 = {1, 2} := by
    refine Subset.antisymm ?_ (subset_maxTightSet_of_isTightSet ht12)
    intro x hx
    have h0 := root_notMem_maxTightSet chainThreeArcs (0 : Fin 3) 2
    fin_cases x <;> simp_all
  exact ⟨hconn, hmin, hmax, fun h ↦ h.root_notMem (by decide)⟩

/-- Positive and negative witnesses for `IsSink` and `IsAcyclic` on `Fin 3`: `chainThreeArcs` is
acyclic with sink `2` and non-sink `0`, while adding the back-arc `2 → 0` breaks acyclicity. -/
theorem isSink_and_isAcyclic_witnesses :
    IsSink chainThreeArcs (2 : Fin 3) ∧
      ¬ IsSink chainThreeArcs (0 : Fin 3) ∧
      IsAcyclic chainThreeArcs ∧
      ¬ IsAcyclic (insert (⟨2, 0, ()⟩ : Σ _ _ : Fin 3, Unit) chainThreeArcs) := by
  have hs2 : IsSink chainThreeArcs (2 : Fin 3) := by rw [isSink_iff_outDegree_eq_zero]; decide
  have hns0 : ¬ IsSink chainThreeArcs (0 : Fin 3) := fun h ↦ h ⟨0, 1, ()⟩ (by decide) rfl
  have hacyc : IsAcyclic chainThreeArcs := by
    rw [isAcyclic_iff, @TauCeti.Quiver.isAcyclic_def (Fin 3) ⟨restrictHom chainThreeArcs⟩]
    intro a p
    have hstep : ∀ {x y : Fin 3} (q : @Quiver.Path (Fin 3) ⟨restrictHom chainThreeArcs⟩ x y),
        x.val + @Quiver.Path.length (Fin 3) ⟨restrictHom chainThreeArcs⟩ x y q = y.val := by
      intro x y q
      induction q with
      | nil => rfl
      | @cons u w q e ih =>
        have he : (⟨u, w, e.val⟩ : Σ _ _ : Fin 3, Unit) ∈ chainThreeArcs := e.property
        have huw : u.val + 1 = w.val := by
          simp only [chainThreeArcs, mem_insert, mem_singleton] at he
          rcases he with he | he <;> cases he <;> decide
        change x.val + (@Quiver.Path.length (Fin 3) ⟨restrictHom chainThreeArcs⟩ x u q + 1) = w.val
        omega
    have hlen : @Quiver.Path.length (Fin 3) ⟨restrictHom chainThreeArcs⟩ a a p = 0 := by
      have := hstep p
      omega
    exact @Quiver.Path.eq_nil_of_length_zero (Fin 3) ⟨restrictHom chainThreeArcs⟩ a p hlen
  have hnot_acyc : ¬ IsAcyclic (insert (⟨2, 0, ()⟩ : Σ _ _ : Fin 3, Unit) chainThreeArcs) := by
    intro h
    let F' := insert (⟨2, 0, ()⟩ : Σ _ _ : Fin 3, Unit) chainThreeArcs
    let c : ArrowWalk (restrictHom F') (0 : Fin 3) 0 :=
      (((ArrowWalk.nil (0 : Fin 3)).cons (x := 1) ⟨(), by decide⟩).cons
        (x := 2) ⟨(), by decide⟩).cons (x := 0) ⟨(), by decide⟩
    have hzero := @TauCeti.Quiver.IsAcyclic.length_eq_zero (Fin 3) ⟨restrictHom F'⟩ h 0 c
    simp [c] at hzero
  exact ⟨hs2, hns0, hacyc, hnot_acyc⟩

end Examples

end TauCeti.ArrowSubgraph
