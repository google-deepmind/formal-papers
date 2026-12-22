/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Multigraph Spanning Trees, Deletion--Contraction, and Kirchhoff's Matrix--Tree Theorem

Self-contained multigraph spanning-tree, single-edge contraction, deletion--contraction,
Kirchhoff matrix--tree theorem, and non-loop non-bridge lower bound on Mathlib's `Graph α β`
under standard Lean axioms. Corresponds to `MultigraphMatrixTree.tex` (`def:mmt_basic`,
`prop:mmt_basic`, `thm:mmt_dc`, `thm:mmt_kirchhoff`, `thm:mmt_lower_bound`). Note: upstream
`ElectricalNetwork.SpanningTrees` and `MatrixTree.Multigraph` both transitively import
`Combinatorics.Graph.Degree`, which fails to compile on `v4.36.0`, so this add-only module stays
self-contained.
-/

public section

namespace KnotTheory.AlternatingKauffmanAlex

open Set Matrix
open scoped Graph

/-! ### 1. Symmetric-Pair Multigraphs, Self-Loops, and Spanning-Tree Counts -/

section BasicSpanningTrees

/-- Construct a multigraph on `α` with edge set `Set.univ : Set β` from `ends : β → Sym2 α`. -/
def mkGraphOfSym2 {α β : Type*} (ends : β → Sym2 α) : Graph α β where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ends e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    induction h : ends e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem mkGraphOfSym2_vertexSet {α β : Type*} (ends : β → Sym2 α) :
    V(mkGraphOfSym2 ends) = Set.univ := by rfl

@[simp] theorem mkGraphOfSym2_edgeSet {α β : Type*} (ends : β → Sym2 α) :
    E(mkGraphOfSym2 ends) = Set.univ := by rfl

@[simp] theorem mkGraphOfSym2_isLink_iff {α β : Type*} (ends : β → Sym2 α) (e : β) (x y : α) :
    (mkGraphOfSym2 ends).IsLink e x y ↔ ends e = s(x, y) := by rfl

/-- Construct a multigraph isomorphism between two `mkGraphOfSym2` graphs. -/
def mkGraphIsoOfSym2 {α₁ α₂ β₁ β₂ : Type*} {ends₁ : β₁ → Sym2 α₁} {ends₂ : β₂ → Sym2 α₂}
    (vEq : α₁ ≃ α₂) (eEq : β₁ ≃ β₂) (hmap : ∀ e : β₁, Sym2.map vEq (ends₁ e) = ends₂ (eEq e)) :
    Graph.Iso (mkGraphOfSym2 ends₁) (mkGraphOfSym2 ends₂) where
  vertexEquiv := (Equiv.Set.univ α₁).trans (vEq.trans (Equiv.Set.univ α₂).symm)
  edgeEquiv := (Equiv.Set.univ β₁).trans (eEq.trans (Equiv.Set.univ β₂).symm)
  map_isLink_iff e x y := by
    change ends₂ (eEq e.val) = s(vEq x.val, vEq y.val) ↔ ends₁ e.val = s(x.val, y.val)
    rw [← hmap e.val, ← Sym2.map_mk]; exact (Sym2.map.injective vEq.injective).eq_iff

@[simp] theorem mkGraphIsoOfSym2_vertexEquiv_apply {α₁ α₂ β₁ β₂ : Type*}
    {ends₁ : β₁ → Sym2 α₁} {ends₂ : β₂ → Sym2 α₂} (vEq : α₁ ≃ α₂) (eEq : β₁ ≃ β₂)
    (hmap : ∀ e : β₁, Sym2.map vEq (ends₁ e) = ends₂ (eEq e)) (x : V(mkGraphOfSym2 ends₁)) :
    ((mkGraphIsoOfSym2 vEq eEq hmap).vertexEquiv x).val = vEq x.val := by rfl

@[simp] theorem mkGraphIsoOfSym2_edgeEquiv_apply {α₁ α₂ β₁ β₂ : Type*}
    {ends₁ : β₁ → Sym2 α₁} {ends₂ : β₂ → Sym2 α₂} (vEq : α₁ ≃ α₂) (eEq : β₁ ≃ β₂)
    (hmap : ∀ e : β₁, Sym2.map vEq (ends₁ e) = ends₂ (eEq e)) (e : E(mkGraphOfSym2 ends₁)) :
    ((mkGraphIsoOfSym2 vEq eEq hmap).edgeEquiv e).val = eEq e.val := by rfl

/-- An edge `e` of `G` is a **self-loop** if it links some vertex `x` to itself. -/
def IsLoop {α β : Type*} (G : Graph α β) (e : β) : Prop := ∃ x : α, G.IsLoopAt e x

theorem isLoop_def {α β : Type*} (G : Graph α β) (e : β) :
    IsLoop G e = ∃ x : α, G.IsLoopAt e x := by rfl

@[simp, grind =] theorem isLoop_iff {α β : Type*} (G : Graph α β) (e : β) :
    IsLoop G e ↔ ∃ x : α, G.IsLoopAt e x := by rfl

/-- The set of **spanning-tree edge sets** `T ⊆ E(G)` of a multigraph `G`. -/
def spanningTreeSets {α β : Type*} (G : Graph α β) : Set (Set β) :=
  {T : Set β | T ⊆ E(G) ∧ (G.restrict T).Connected ∧ T.Finite ∧ V(G).Finite ∧
    T.ncard + 1 = V(G).ncard}

theorem spanningTreeSets_def {α β : Type*} (G : Graph α β) :
    spanningTreeSets G =
      {T : Set β | T ⊆ E(G) ∧ (G.restrict T).Connected ∧ T.Finite ∧ V(G).Finite ∧
        T.ncard + 1 = V(G).ncard} := by rfl

@[simp, grind =] theorem mem_spanningTreeSets_iff {α β : Type*} {G : Graph α β} {T : Set β} :
    T ∈ spanningTreeSets G ↔
      T ⊆ E(G) ∧ (G.restrict T).Connected ∧ T.Finite ∧ V(G).Finite ∧
        T.ncard + 1 = V(G).ncard := by rfl

/-- Characterization of spanning-tree edge sets of a finite multigraph by connectedness and edge
count. -/
theorem mem_spanningTreeSets_iff_connected_and_ncard {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {T : Set β} :
    T ∈ spanningTreeSets G ↔
      T ⊆ E(G) ∧ (G.restrict T).Connected ∧ T.ncard + 1 = V(G).ncard :=
  ⟨fun ⟨hTE, hConn, _, _, hcard⟩ ↦ ⟨hTE, hConn, hcard⟩,
   fun ⟨hTE, hConn, hcard⟩ ↦ ⟨hTE, hConn, (Set.toFinite E(G)).subset hTE, Set.toFinite V(G), hcard⟩⟩

/-- Concrete negative sharpness witness: on the infinite bouquet of `ℕ`-many self-loops on `Unit`,
`Set.univ : Set ℕ` is connected and has `ncard + 1 = V(G).ncard` via `Set.Infinite.ncard = 0`,
yet is excluded from `spanningTreeSets` by `T.Finite`. -/
theorem not_mem_spanningTreeSets_infinite_loops :
    (Set.univ : Set ℕ) ∉ spanningTreeSets (mkGraphOfSym2 (fun _ : ℕ ↦ s((), ()))) :=
  fun hmem ↦ Set.infinite_univ hmem.2.2.1

/-- The **spanning-tree count** `τ(G)` of a multigraph `G`. -/
noncomputable def spanningTreeCount {α β : Type*} (G : Graph α β) : ℕ :=
  (spanningTreeSets G).ncard

theorem spanningTreeCount_def {α β : Type*} (G : Graph α β) :
    spanningTreeCount G = (spanningTreeSets G).ncard := by rfl

/-- The spanning-tree edge sets of a multigraph with finitely many edges form a finite set. -/
theorem finite_spanningTreeSets {α β : Type*} (G : Graph α β) [Finite E(G)] :
    (spanningTreeSets G).Finite :=
  (Set.toFinite E(G)).powerset.subset fun _ h ↦ h.1

/-- A disconnected multigraph has no spanning trees. -/
theorem spanningTreeSets_eq_empty_of_not_connected {α β : Type*} {G : Graph α β}
    (h : ¬ G.Connected) : spanningTreeSets G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun T hT ↦ h ?_
  obtain ⟨⟨v, hv⟩, hr⟩ := Graph.connected_iff_forall_reachable.mp hT.2.1
  exact Graph.connected_iff_forall_reachable.mpr ⟨⟨v, by simpa using hv⟩, fun x y hx hy ↦
    (hr (by simpa using hx) (by simpa using hy)).mono Graph.restrict_le⟩

/-- In a finite connected multigraph, `e` is a bridge iff deleting `e` disconnects `G`. -/
theorem isBridge_iff_not_connected_deleteEdges {α β : Type*} {G : Graph α β}
    [Finite V(G)] (hConn : G.Connected) (e : β) :
    G.IsBridge e ↔ ¬ (G.deleteEdges {e}).Connected := by
  have h1 : G.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr hConn
  constructor
  · intro hb hdel
    have h2 := hb.componentCount_deleteEdges
    rw [Graph.componentCount_eq_one_iff.mpr hdel, h1] at h2; omega
  · intro hndel; by_contra hnb
    have h2 := Graph.componentCount_deleteEdges_of_not_isBridge hnb
    rw [h1] at h2; exact hndel (Graph.componentCount_eq_one_iff.mp h2)

private lemma exists_mem_spanningTreeSets_aux :
    ∀ (k : ℕ) {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard ≤ k → G.Connected → (spanningTreeSets G).Nonempty := by
  intro k; induction k with
  | zero =>
    intro α β G _ _ hcard hConn
    have hE : E(G) = ∅ := (Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hcard)
    have hsub : Subsingleton V(G) := ⟨fun x y ↦ by
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hConn.reachable x.property y.property)
      have hwalk : ∀ {a b : α}, G.Walk a b → a = b := fun w ↦ by
        cases w with
        | nil => rfl
        | cons a ha _ => have hm : a ∈ (∅ : Set β) := hE ▸ ha.edge_mem; exact hm.elim
      exact Subtype.ext (hwalk p)⟩
    have hV1 : V(G).ncard = 1 := by
      obtain ⟨x, hx⟩ := hConn.nonempty
      have hVeq : V(G) = {x} := Set.ext fun y ↦
        ⟨fun hy ↦ congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨x, hx⟩), fun h ↦ h ▸ hx⟩
      rw [hVeq, Set.ncard_singleton]
    have hres : G.restrict ∅ = G := Graph.ext rfl fun e x y ↦ by
      simp only [Graph.restrict_isLink, Set.mem_empty_iff_false, false_and, false_iff]
      intro h; have hm : e ∈ (∅ : Set β) := hE ▸ h.edge_mem; exact hm
    exact ⟨∅, Set.empty_subset _, hres.symm ▸ hConn, Set.finite_empty, Set.toFinite V(G),
      by simp [hV1]⟩
  | succ k ih =>
    intro α β G _ _ hcard hConn
    by_cases hex : ∃ e ∈ E(G), ¬ G.IsBridge e
    · obtain ⟨e, heE, hnb⟩ := hex
      have hdelConn : (G.deleteEdges {e}).Connected :=
        not_not.mp ((isBridge_iff_not_connected_deleteEdges hConn e).not.mp hnb)
      have hV' : Finite V(G.deleteEdges {e}) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
      have hE' : Finite E(G.deleteEdges {e}) := by
        rw [Graph.edgeSet_deleteEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
      have hle : E(G.deleteEdges {e}).ncard ≤ k := by
        rw [Graph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem heE]; omega
      obtain ⟨T, hTE, hTconn, hTfin, _, hTcard⟩ :=
        @ih α β (G.deleteEdges {e}) hV' hE' hle hdelConn
      have hTE' : T ⊆ E(G) := hTE.trans (by rw [Graph.edgeSet_deleteEdges]; exact Set.sdiff_subset)
      have heT : e ∉ T := fun h ↦ by
        have hm := hTE h; rw [Graph.edgeSet_deleteEdges] at hm; exact hm.2 rfl
      have hreq : (G.deleteEdges {e}).restrict T = G.restrict T :=
        Graph.ext rfl fun a x y ↦ by
          simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun h ↦ heT (h ▸ h1)⟩⟩
      exact ⟨T, hTE', hreq ▸ hTconn, hTfin, Set.toFinite V(G), by simpa using hTcard⟩
    · push Not at hex
      have hbset : G.bridgeSet = E(G) :=
        Set.Subset.antisymm G.bridgeSet_subset_edgeSet fun e he ↦ Graph.mem_bridgeSet.mpr (hex e he)
      have hcnt := G.componentCount_deleteEdges_bridgeSet
      rw [hbset, Graph.componentCount_eq_one_iff.mpr hConn] at hcnt
      have hdel_noEdge : G.deleteEdges E(G) = Graph.noEdge V(G) β :=
        Graph.ext (by simp) fun e x y ↦ by
          simp only [Graph.deleteEdges_isLink, Graph.noEdge_isLink, iff_false, not_and, not_not]
          exact Graph.IsLink.edge_mem
      have hnoEdge_cnt : (Graph.noEdge V(G) β).componentCount = V(G).ncard := by
        let H := Graph.noEdge V(G) β
        have hbij : Function.Bijective (fun x : V(H) ↦ H.toSimpleGraph.connectedComponentMk x) :=
          ⟨fun x y hxy ↦ by
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hxy
            have hwalk : ∀ {a b : V(H)}, H.toSimpleGraph.Walk a b → a = b := fun w ↦ by
              cases w with
              | nil => rfl
              | cons hadj _ => obtain ⟨_, ⟨e, he⟩⟩ := hadj; simp [H] at he
            exact hwalk p, fun c ↦ c.exists_rep⟩
        have hcard1 : Nat.card H.ConnectedComponent = Nat.card V(H) := by
          rw [Nat.card_congr (Graph.connectedComponentEquiv H)]
          exact (Nat.card_eq_of_bijective _ hbij).symm
        rw [Graph.componentCount_def, hcard1, Graph.vertexSet_noEdge, Nat.card_coe_set_eq]
      rw [hdel_noEdge, hnoEdge_cnt] at hcnt
      have hres : G.restrict E(G) = G := Graph.ext rfl fun e x y ↦ by
        simp only [Graph.restrict_isLink, and_iff_right_iff_imp]; exact Graph.IsLink.edge_mem
      exact ⟨E(G), Set.Subset.rfl, hres.symm ▸ hConn, Set.toFinite E(G), Set.toFinite V(G),
        by omega⟩

/-- Every finite connected multigraph has at least one spanning tree. -/
theorem spanningTreeCount_pos_of_connected {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hConn : G.Connected) : 0 < spanningTreeCount G :=
  (Set.ncard_pos (finite_spanningTreeSets G)).mpr
    (exists_mem_spanningTreeSets_aux E(G).ncard G le_rfl hConn)

/-- Multigraph isomorphisms preserve spanning-tree counts. -/
theorem spanningTreeCount_eq_of_iso {α₁ α₂ β₁ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (f : Graph.Iso G₁ G₂) :
    spanningTreeCount G₁ = spanningTreeCount G₂ := by
  have hsets : spanningTreeSets G₂ = f.mapEdgeSet '' spanningTreeSets G₁ := by
    have hVcard : V(G₁).ncard = V(G₂).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr f.vertexEquiv
    have hVfin : V(G₁).Finite ↔ V(G₂).Finite := by
      rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]; exact Equiv.finite_iff f.vertexEquiv
    have hiso : ∀ T : Set β₁, T ⊆ E(G₁) →
        Nonempty (Graph.Iso (G₁.restrict T) (G₂.restrict (f.mapEdgeSet T))) := fun T hT ↦ by
      have hE1 : ∀ e, e ∈ E(G₁.restrict T) ↔ e ∈ T := fun e ↦ by
        rw [Graph.edgeSet_restrict]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT h, h⟩⟩
      have hE2 : ∀ e, e ∈ E(G₂.restrict (f.mapEdgeSet T)) ↔ e ∈ f.mapEdgeSet T := fun e ↦ by
        rw [Graph.edgeSet_restrict]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨f.mapEdgeSet_subset_edgeSet T h, h⟩⟩
      refine ⟨{
        vertexEquiv := f.vertexEquiv
        edgeEquiv :=
          { toFun := fun e ↦ ⟨(f.edgeEquiv ⟨e.val, hT ((hE1 e.val).mp e.property)⟩).val, (hE2 _).mpr
              ((f.mem_mapEdgeSet_iff T _).mpr (by simpa using (hE1 e.val).mp e.property))⟩
            invFun := fun e ↦
              ⟨(f.edgeEquiv.symm ⟨e.val,
                f.mapEdgeSet_subset_edgeSet T ((hE2 e.val).mp e.property)⟩).val,
                (hE1 _).mpr ((f.mem_mapEdgeSet_iff T
                  ⟨e.val, f.mapEdgeSet_subset_edgeSet T ((hE2 e.val).mp e.property)⟩).mp
                  ((hE2 e.val).mp e.property))⟩
            left_inv := fun e ↦ Subtype.ext (by simp)
            right_inv := fun e ↦ Subtype.ext (by simp) }
        map_isLink_iff := fun e x y ↦ by
          have he1 : e.val ∈ T := (hE1 e.val).mp e.property
          have he2 : (f.edgeEquiv ⟨e.val, hT he1⟩).val ∈ f.mapEdgeSet T :=
            (f.mem_mapEdgeSet_iff T _).mpr (by simpa using he1)
          change ((f.edgeEquiv ⟨e.val, hT he1⟩).val ∈ f.mapEdgeSet T ∧
            G₂.IsLink (f.edgeEquiv ⟨e.val,
              hT he1⟩).val (f.vertexEquiv x).val (f.vertexEquiv y).val) ↔
            (e.val ∈ T ∧ G₁.IsLink e.val x.val y.val)
          simp only [he1, he2, true_and]; exact f.map_isLink_iff ⟨e.val, hT he1⟩ x y }⟩
    have hTfin_iff : ∀ {T : Set β₁}, T ⊆ E(G₁) → (T.Finite ↔ (f.mapEdgeSet T).Finite) :=
      fun {T} hT ↦ by
        obtain ⟨iso⟩ := hiso T hT
        have h1 : E(G₁.restrict T) = T := by rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr hT]
        have h2 : E(G₂.restrict (f.mapEdgeSet T)) = f.mapEdgeSet T := by
          rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr (f.mapEdgeSet_subset_edgeSet T)]
        have hfin := Equiv.finite_iff iso.edgeEquiv
        rwa [h1, h2, Set.finite_coe_iff, Set.finite_coe_iff] at hfin
    ext S; simp only [Set.mem_image]
    constructor
    · intro hS
      have hback : f.mapEdgeSet (f.symm.mapEdgeSet S) = S := by
        simpa using f.symm.symm_mapEdgeSet_mapEdgeSet hS.1
      refine ⟨f.symm.mapEdgeSet S, ?_, hback⟩
      have hsub := f.symm.mapEdgeSet_subset_edgeSet S
      obtain ⟨iso⟩ := hiso (f.symm.mapEdgeSet S) hsub
      exact ⟨hsub, iso.connected_iff.mp (hback.symm ▸ hS.2.1),
        (hTfin_iff hsub).mpr (hback.symm ▸ hS.2.2.1), hVfin.mpr hS.2.2.2.1,
        by rw [f.symm.ncard_mapEdgeSet hS.1, hVcard]; exact hS.2.2.2.2⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨iso⟩ := hiso T hT.1
      exact ⟨f.mapEdgeSet_subset_edgeSet T, iso.connected_iff.mpr hT.2.1,
        (hTfin_iff hT.1).mp hT.2.2.1, hVfin.mp hT.2.2.2.1,
        by rw [f.ncard_mapEdgeSet hT.1, ← hVcard]; exact hT.2.2.2.2⟩
  rw [spanningTreeCount_def, spanningTreeCount_def, hsets]
  have hinj : Set.InjOn f.mapEdgeSet (spanningTreeSets G₁) := fun T₁ hT₁ T₂ hT₂ hEq ↦ by
    rw [← f.symm_mapEdgeSet_mapEdgeSet hT₁.1, ← f.symm_mapEdgeSet_mapEdgeSet hT₂.1, hEq]
  exact hinj.ncard_image.symm

end BasicSpanningTrees

/-! ### 2. Single-Edge Contraction, Deletion--Contraction, and Bridge/Loop Criteria -/

section DeletionContraction

/-- Equivalence relation identifying the two endpoints of a single edge `e` in `G`. -/
def contractSingleSetoid {α β : Type*} (G : Graph α β) (e : β) : Setoid α where
  r x y := x = y ∨ G.IsLink e x y
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.imp Eq.symm Graph.IsLink.symm, fun h₁ h₂ ↦ by
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · rcases h₁.eq_and_eq_or_eq_and_eq h₂.symm with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl⟩

@[simp] theorem contractSingleSetoid_r_iff {α β : Type*} (G : Graph α β) (e : β) (x y : α) :
    (contractSingleSetoid G e).r x y ↔ x = y ∨ G.IsLink e x y := by rfl

/-- Quotient projection onto the vertex type of `contractSingle G e`. -/
def contractProj {α β : Type*} (G : Graph α β) (e : β) (x : α) :
    Quotient (contractSingleSetoid G e) := Quotient.mk (contractSingleSetoid G e) x

theorem contractProj_def {α β : Type*} (G : Graph α β) (e : β) (x : α) :
    contractProj G e x = Quotient.mk (contractSingleSetoid G e) x := by rfl

theorem contractProj_surjective {α β : Type*} (G : Graph α β) (e : β) :
    Function.Surjective (contractProj G e) := by exact Quotient.mk_surjective

theorem contractProj_eq_iff {α β : Type*} (G : Graph α β) (e : β) (x y : α) :
    contractProj G e x = contractProj G e y ↔ x = y ∨ G.IsLink e x y := by exact Quotient.eq

/-- Single-edge contraction `G / e`: identifies the endpoints of `e` and deletes `e`. -/
def contractSingle {α β : Type*} (G : Graph α β) (e : β) :
    Graph (Quotient (contractSingleSetoid G e)) β where
  vertexSet := contractProj G e '' V(G)
  edgeSet := E(G) \ {e}
  IsLink f a b := f ≠ e ∧ ∃ x y, G.IsLink f x y ∧ contractProj G e x = a ∧ contractProj G e y = b
  isLink_symm _ _ := ⟨fun _ _ ⟨hfe, x, y, hlk, hx, hy⟩ ↦ ⟨hfe, y, x, hlk.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    obtain ⟨_, x₁, y₁, hlk₁, rfl, rfl⟩ := h₁; obtain ⟨_, x₂, y₂, hlk₂, rfl, rfl⟩ := h₂
    rcases hlk₁.eq_and_eq_or_eq_and_eq hlk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink f :=
    ⟨fun ⟨hfE, hfe⟩ ↦ by
      obtain ⟨x, y, hlk⟩ := (G.edge_mem_iff_exists_isLink f).mp hfE
      exact ⟨contractProj G e x, contractProj G e y, hfe, x, y, hlk, rfl, rfl⟩,
     fun ⟨_, _, hfe, _, _, hlk, _, _⟩ ↦ ⟨hlk.edge_mem, hfe⟩⟩
  left_mem_of_isLink _ _ _ h := by
    rcases h with ⟨_, x, _, hlk, rfl, -⟩; exact ⟨x, hlk.left_mem, rfl⟩

@[simp] theorem contractSingle_vertexSet {α β : Type*} (G : Graph α β) (e : β) :
    V(contractSingle G e) = contractProj G e '' V(G) := by rfl

@[simp] theorem contractSingle_edgeSet {α β : Type*} (G : Graph α β) (e : β) :
    E(contractSingle G e) = E(G) \ {e} := by rfl

theorem contractSingle_isLink_iff {α β : Type*} (G : Graph α β) (e f : β)
    (a b : Quotient (contractSingleSetoid G e)) :
    (contractSingle G e).IsLink f a b ↔
      f ≠ e ∧ ∃ x y, G.IsLink f x y ∧ contractProj G e x = a ∧ contractProj G e y = b := by rfl

private lemma contractSingle_restrict_connected_iff {α β : Type*} (G : Graph α β) (e : β)
    (S : Set β) :
    ((contractSingle G e).restrict S).Connected ↔ (G.restrict (insert e S)).Connected := by
  have hproj : ∀ {x y : α} (p : (G.restrict (insert e S)).Walk x y), x ∈ V(G) →
      ((contractSingle G e).restrict S).Reachable (contractProj G e x) (contractProj G e y) := by
    intro x y p; induction p with
    | nil => intro hx; exact Graph.Reachable.refl ⟨_, hx, rfl⟩
    | @cons a c b f hf _ ih =>
      intro _; by_cases hfe : f = e
      · subst hfe; rw [(contractProj_eq_iff G f a c).mpr (Or.inr hf.2)]; exact ih hf.2.right_mem
      · have hfS : f ∈ S := hf.1.resolve_left hfe
        exact (show ((contractSingle G e).restrict S).IsLink f (contractProj G e a)
          (contractProj G e c) from ⟨hfS, hfe, a, c, hf.2, rfl, rfl⟩).reachable.trans
          (ih hf.2.right_mem)
  have hlift : ∀ {a b : Quotient (contractSingleSetoid G e)}
      (p : ((contractSingle G e).restrict S).Walk a b) (x y : α),
      x ∈ V(G) → y ∈ V(G) → contractProj G e x = a → contractProj G e y = b →
      (G.restrict (insert e S)).Reachable x y := by
    intro a b p; induction p with
    | nil =>
      intro x y hx _ hx' hy'
      rcases (contractProj_eq_iff G e x y).mp (hx'.trans hy'.symm) with rfl | hlk
      · exact Graph.Reachable.refl (by simpa using hx)
      · exact (show (G.restrict (insert e S)).IsLink e x y from ⟨Set.mem_insert e S, hlk⟩).reachable
    | @cons a c b f hf _ ih =>
      intro x y hx hy hx' hy'; obtain ⟨hfS, _, x₁, y₁, hlk, hx₁, hy₁⟩ := hf
      have hxx₁ : (G.restrict (insert e S)).Reachable x x₁ := by
        rcases (contractProj_eq_iff G e x x₁).mp (hx'.trans hx₁.symm) with rfl | hlk'
        · exact Graph.Reachable.refl (by simpa using hx)
        · exact (show (G.restrict (insert e S)).IsLink e x x₁ from
            ⟨Set.mem_insert e S, hlk'⟩).reachable
      have hstep : (G.restrict (insert e S)).IsLink f x₁ y₁ := ⟨Set.mem_insert_of_mem e hfS, hlk⟩
      exact (hxx₁.trans hstep.reachable).trans (ih y₁ y hlk.right_mem hy hy₁ hy')
  rw [Graph.connected_iff_forall_reachable, Graph.connected_iff_forall_reachable]
  constructor
  · rintro ⟨⟨_, ⟨x₀, hx₀, rfl⟩⟩, hall⟩
    refine ⟨⟨x₀, by simpa using hx₀⟩, fun x y hx hy ↦ ?_⟩
    have hx' : x ∈ V(G) := by simpa using hx
    have hy' : y ∈ V(G) := by simpa using hy
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hall ⟨x, hx', rfl⟩ ⟨y, hy', rfl⟩)
    exact hlift p x y hx' hy' rfl rfl
  · rintro ⟨⟨x₀, hx₀⟩, hall⟩
    have hx₀' : x₀ ∈ V(G) := by simpa using hx₀
    refine ⟨⟨contractProj G e x₀, ⟨x₀, hx₀', rfl⟩⟩, fun a b ha hb ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hall (by simpa using hx) (by simpa using hy))
    exact hproj p hx

/-- Contracting a single edge preserves and reflects connectedness. -/
theorem contractSingle_connected_iff {α β : Type*} (G : Graph α β) (e : β) :
    (contractSingle G e).Connected ↔ G.Connected := by
  have h1 : (contractSingle G e).restrict (E(G) \ {e}) = contractSingle G e :=
    Graph.ext rfl fun f a b ↦ by
      simp only [Graph.restrict_isLink, contractSingle_isLink_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.2.choose_spec.choose_spec.1.edge_mem, h.1⟩, h⟩⟩
  have h2 : G.restrict (insert e (E(G) \ {e})) = G :=
    Graph.ext rfl fun f x y ↦ by
      simp only [Graph.restrict_isLink, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(em (f = e)).imp id fun hfe ↦ ⟨h.edge_mem, hfe⟩, h⟩⟩
  simpa only [h1, h2] using contractSingle_restrict_connected_iff G e (E(G) \ {e})

/-- Contracting a non-loop edge reduces the vertex count by exactly `1`. -/
theorem ncard_vertexSet_contractSingle {α β : Type*} {G : Graph α β} [Finite V(G)]
    {e : β} (he : e ∈ E(G)) (hnl : ¬ IsLoop G e) :
    V(contractSingle G e).ncard + 1 = V(G).ncard := by
  obtain ⟨u, v, helk⟩ := (G.edge_mem_iff_exists_isLink e).mp he
  have huv : u ≠ v := fun h ↦ hnl ⟨u, h ▸ helk⟩
  have himg : contractProj G e '' (V(G) \ {v}) = V(contractSingle G e) := by
    ext q; simp only [contractSingle_vertexSet, Set.mem_image]
    constructor
    · rintro ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · subst hxv
        exact ⟨u, ⟨helk.left_mem, huv⟩, (contractProj_eq_iff G e u x).mpr (Or.inr helk)⟩
      · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
  have hinj : Set.InjOn (contractProj G e) (V(G) \ {v}) := by
    intro x hx y hy hxy
    rcases (contractProj_eq_iff G e x y).mp hxy with rfl | hlk
    · rfl
    · rcases helk.eq_and_eq_or_eq_and_eq hlk with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · exact (hy.2 (hEq ▸ Set.mem_singleton v)).elim
      · exact (hx.2 (hEq ▸ Set.mem_singleton v)).elim
  rw [← himg, hinj.ncard_image, Set.ncard_sdiff_singleton_of_mem helk.right_mem]
  have hpos : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr ⟨v, helk.right_mem⟩
  omega

/-- Deleting a single edge `f` restricts spanning trees to those avoiding `f`. -/
theorem spanningTreeSets_deleteEdges_singleton {α β : Type*} (G : Graph α β) (f : β) :
    spanningTreeSets (G.deleteEdges {f}) = {T ∈ spanningTreeSets G | f ∉ T} := by
  ext T
  simp only [mem_spanningTreeSets_iff, Set.mem_ofPred_eq, Graph.vertexSet_deleteEdges,
    Graph.edgeSet_deleteEdges]
  have hreq : ∀ (hfT : f ∉ T), (G.deleteEdges {f}).restrict T = G.restrict T := fun hfT ↦
    Graph.ext rfl fun a x y ↦ by
      simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun h ↦ hfT (h ▸ h1)⟩⟩
  constructor
  · rintro ⟨hTE, hConn, hTfin, hVfin, hcard⟩
    have hfT : f ∉ T := fun hf ↦ (hTE hf).2 rfl
    exact ⟨⟨hTE.trans Set.sdiff_subset, hreq hfT ▸ hConn, hTfin, hVfin, hcard⟩, hfT⟩
  · rintro ⟨⟨hTE, hConn, hTfin, hVfin, hcard⟩, hfT⟩
    exact ⟨fun e he ↦ ⟨hTE he, fun h ↦ hfT (h ▸ he)⟩, (hreq hfT).symm ▸ hConn, hTfin, hVfin, hcard⟩

/-- Contracting a non-loop edge `f` bijects spanning trees of `G / f` with those of `G`
containing `f`. -/
theorem mem_spanningTreeSets_contractSingle_iff {α β : Type*} {G : Graph α β} [Finite V(G)]
    {f : β} (hf : f ∈ E(G)) (hnl : ¬ IsLoop G f) {S : Set β} :
    S ∈ spanningTreeSets (contractSingle G f) ↔ f ∉ S ∧ insert f S ∈ spanningTreeSets G := by
  have hVcard := ncard_vertexSet_contractSingle hf hnl
  have hVconFin : V(contractSingle G f).Finite := (Set.toFinite V(G)).image (contractProj G f)
  constructor
  · rintro ⟨hSE, hConn, hSfin, _, hcard⟩
    have hfS : f ∉ S := fun h ↦ (hSE h).2 rfl
    refine ⟨hfS, Set.insert_subset hf (hSE.trans Set.sdiff_subset),
      (contractSingle_restrict_connected_iff G f S).mp hConn, hSfin.insert f, Set.toFinite V(G), ?_⟩
    rw [Set.ncard_insert_of_notMem hfS hSfin]; omega
  · rintro ⟨hfS, hSE, hConn, hSfin', _, hcard⟩
    have hSfin : S.Finite := hSfin'.subset (Set.subset_insert f S)
    rw [Set.ncard_insert_of_notMem hfS hSfin] at hcard
    exact ⟨fun e he ↦ ⟨hSE (Set.mem_insert_of_mem f he), fun h ↦ hfS (h ▸ he)⟩,
      (contractSingle_restrict_connected_iff G f S).mpr hConn, hSfin, hVconFin, by omega⟩

/-- The spanning-tree count of `contractSingle G f` equals
`{T ∈ spanningTreeSets G | f ∈ T}.ncard`. -/
theorem spanningTreeCount_contractSingle {α β : Type*} {G : Graph α β} [Finite V(G)]
    {f : β} (hf : f ∈ E(G)) (hnl : ¬ IsLoop G f) :
    spanningTreeCount (contractSingle G f) = {T ∈ spanningTreeSets G | f ∈ T}.ncard := by
  have himg : {T ∈ spanningTreeSets G | f ∈ T} =
      insert f '' spanningTreeSets (contractSingle G f) := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hT, hfT⟩
      refine ⟨T \ {f}, (mem_spanningTreeSets_contractSingle_iff hf hnl).mpr
        ⟨fun h ↦ h.2 rfl, by rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hfT]⟩,
        by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hfT]⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨((mem_spanningTreeSets_contractSingle_iff hf hnl).mp hS).2, Set.mem_insert f S⟩
  have hinj : Set.InjOn (insert f) (spanningTreeSets (contractSingle G f)) :=
    fun S₁ hS₁ S₂ hS₂ hEq ↦ by
      have h1 := ((mem_spanningTreeSets_contractSingle_iff hf hnl).mp hS₁).1
      have h2 := ((mem_spanningTreeSets_contractSingle_iff hf hnl).mp hS₂).1
      have := congrArg (fun X ↦ X \ {f}) hEq
      simpa [Set.insert_sdiff_self_of_notMem h1, Set.insert_sdiff_self_of_notMem h2] using this
  rw [spanningTreeCount_def, himg, hinj.ncard_image]

/-- **Deletion--contraction recurrence** for spanning-tree counts on any non-loop edge `f`. -/
theorem spanningTreeCount_eq_delete_add_contract {α β : Type*} {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {f : β} (hf : f ∈ E(G)) (hnl : ¬ IsLoop G f) :
    spanningTreeCount G =
      spanningTreeCount (G.deleteEdges {f}) + spanningTreeCount (contractSingle G f) := by
  rw [spanningTreeCount_def, spanningTreeCount_def, spanningTreeSets_deleteEdges_singleton,
    spanningTreeCount_contractSingle hf hnl]
  have hfin := finite_spanningTreeSets G
  have hunion : {T ∈ spanningTreeSets G | f ∉ T} ∪ {T ∈ spanningTreeSets G | f ∈ T} =
      spanningTreeSets G := by ext T; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint {T ∈ spanningTreeSets G | f ∉ T} {T ∈ spanningTreeSets G | f ∈ T} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1), hunion]

/-- In a finite connected multigraph, `e` is a bridge iff it lies in every spanning tree. -/
theorem isBridge_iff_forall_mem_spanningTreeSets {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hConn : G.Connected) {e : β} :
    G.IsBridge e ↔ ∀ T ∈ spanningTreeSets G, e ∈ T := by
  rw [isBridge_iff_not_connected_deleteEdges hConn e]
  have hdel := spanningTreeSets_deleteEdges_singleton G e
  constructor
  · intro hnc T hT; by_contra heT
    have hmem : T ∈ spanningTreeSets (G.deleteEdges {e}) := by rw [hdel]; exact ⟨hT, heT⟩
    rw [spanningTreeSets_eq_empty_of_not_connected hnc] at hmem; exact hmem
  · intro hall hdc
    have hV' : Finite V(G.deleteEdges {e}) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
    have hE' : Finite E(G.deleteEdges {e}) := by
      rw [Graph.edgeSet_deleteEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
    have hpos := @spanningTreeCount_pos_of_connected α β (G.deleteEdges {e}) hV' hE' hdc
    rw [spanningTreeCount_def, hdel] at hpos
    have hemp : {T ∈ spanningTreeSets G | e ∉ T} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun T hT ↦ hT.2 (hall T hT.1)
    rw [hemp, Set.ncard_empty] at hpos; omega

/-- A self-loop belongs to no spanning tree of a finite multigraph. -/
theorem notMem_of_isLoopAt_of_mem_spanningTreeSets {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} {x : α} (hloop : G.IsLoopAt e x)
    {T : Set β} (hT : T ∈ spanningTreeSets G) : e ∉ T := by
  intro heT
  have hconn_del : (G.restrict (T \ {e})).Connected := by
    have hres : (G.restrict T).deleteEdges {e} = G.restrict (T \ {e}) :=
      Graph.ext rfl fun a u v ↦ by
        simp only [Graph.deleteEdges_isLink, Graph.restrict_isLink, Set.mem_sdiff,
          Set.mem_singleton_iff]; tauto
    rw [← hres]
    have hnb : ¬ (G.restrict T).IsBridge e :=
      (show (G.restrict T).IsLoopAt e x from ⟨heT, hloop⟩).not_isBridge
    have hV' : Finite V(G.restrict T) := by rw [Graph.vertexSet_restrict]; infer_instance
    exact not_not.mp ((isBridge_iff_not_connected_deleteEdges hT.2.1 e).not.mp hnb)
  have hV' : Finite V(G.restrict (T \ {e})) := by rw [Graph.vertexSet_restrict]; infer_instance
  have hE' : Finite E(G.restrict (T \ {e})) := by
    rw [Graph.edgeSet_restrict]; exact ((Set.toFinite E(G)).inter_of_left _).to_subtype
  obtain ⟨S, hS⟩ := (Set.ncard_pos (finite_spanningTreeSets (G.restrict (T \ {e})))).mp
    (@spanningTreeCount_pos_of_connected α β _ hV' hE' hconn_del)
  have hTfin : T.Finite := hT.2.2.1
  have hTpos : 0 < T.ncard := (Set.ncard_pos hTfin).mpr ⟨e, heT⟩
  have hST : S ⊆ T \ {e} :=
    hS.1.trans (by rw [Graph.edgeSet_restrict]; exact Set.inter_subset_right)
  have hle := Set.ncard_le_ncard hST (hTfin.subset Set.sdiff_subset)
  rw [Set.ncard_sdiff_singleton_of_mem heT] at hle
  have hSc := hS.2.2.2.2; rw [Graph.vertexSet_restrict] at hSc
  have hTc := hT.2.2.2.2; omega

/-- In a finite connected multigraph, `e ∈ E(G)` is a self-loop iff it lies in no spanning tree. -/
theorem isLoop_iff_forall_notMem_spanningTreeSets {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hConn : G.Connected) {e : β} (he : e ∈ E(G)) :
    IsLoop G e ↔ ∀ T ∈ spanningTreeSets G, e ∉ T := by
  constructor
  · rintro ⟨x, hx⟩ T hT; exact notMem_of_isLoopAt_of_mem_spanningTreeSets hx hT
  · intro hnone; by_contra hnl
    have hcConn : (contractSingle G e).Connected := (contractSingle_connected_iff G e).mpr hConn
    have hV' : Finite V(contractSingle G e) :=
      ((Set.toFinite V(G)).image (contractProj G e)).to_subtype
    have hE' : Finite E(contractSingle G e) := by
      rw [contractSingle_edgeSet]; exact (Set.toFinite E(G)).sdiff.to_subtype
    have hpos := @spanningTreeCount_pos_of_connected _ β (contractSingle G e) hV' hE' hcConn
    rw [spanningTreeCount_contractSingle he hnl] at hpos
    have hemp : {T ∈ spanningTreeSets G | e ∈ T} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun T hT ↦ hnone T hT.1 hT.2
    rw [hemp, Set.ncard_empty] at hpos; omega

end DeletionContraction

/-! ### 3. Weighted Laplacian and Kirchhoff's Matrix--Tree Theorem via Cauchy--Binet -/

section KirchhoffMatrixTree

/-- The weighted multigraph Laplacian `L(G, c)` on `V(G)` over any commutative ring `R`. -/
noncomputable def weightedLaplacian {α β R : Type*} [CommRing R] (G : Graph α β) (c : β → R) :
    Matrix V(G) V(G) R :=
  let _ := Classical.decEq α
  Matrix.of fun x y ↦
    if x = y then
      ∑ᶠ e ∈ E(G), @ite R (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0
    else
      -(∑ᶠ e ∈ E(G), @ite R (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0)

theorem weightedLaplacian_apply_self {α β R : Type*} [CommRing R] (G : Graph α β) (c : β → R)
    (x : V(G)) :
    weightedLaplacian G c x x =
      ∑ᶠ e ∈ E(G), @ite R (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0 := by
  classical simp [weightedLaplacian]

theorem weightedLaplacian_apply_of_ne {α β R : Type*} [CommRing R] (G : Graph α β) (c : β → R)
    {x y : V(G)} (hxy : x ≠ y) :
    weightedLaplacian G c x y =
      -(∑ᶠ e ∈ E(G), @ite R (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0) := by
  classical simp [weightedLaplacian, hxy]

/-- The reduced weighted Laplacian obtained by deleting row and column `v₀ : V(G)`. -/
noncomputable def reducedLaplacian {α β R : Type*} [CommRing R] (G : Graph α β) (c : β → R)
    (v₀ : V(G)) : Matrix {x : V(G) // x ≠ v₀} {x : V(G) // x ≠ v₀} R :=
  (weightedLaplacian G c).submatrix Subtype.val Subtype.val

theorem reducedLaplacian_def {α β R : Type*} [CommRing R] (G : Graph α β) (c : β → R)
    (v₀ : V(G)) :
    reducedLaplacian G c v₀ = (weightedLaplacian G c).submatrix Subtype.val Subtype.val := by rfl

@[simp] theorem reducedLaplacian_apply {α β R : Type*} [CommRing R] (G : Graph α β) (c : β → R)
    (v₀ : V(G)) (x y : {x : V(G) // x ≠ v₀}) :
    reducedLaplacian G c v₀ x y = weightedLaplacian G c x.val y.val := by rfl

private def incMat {α β : Type*} [DecidableEq α] (u v : β → α) (v₀ : α) :
    Matrix β {x : α // x ≠ v₀} ℤ :=
  Matrix.of fun e x ↦ (if x.val = u e then (1 : ℤ) else 0) - (if x.val = v e then 1 else 0)

private lemma natAbs_det_submatrix_equiv {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (A : Matrix α β ℤ)
    (e₁ : γ ≃ α) (e₂ : γ ≃ β) (f₁ : δ ≃ α) (f₂ : δ ≃ β) :
    (A.submatrix f₁ f₂).det.natAbs = (A.submatrix e₁ e₂).det.natAbs := by
  let g₁ : δ ≃ γ := f₁.trans e₁.symm; let g₂ : δ ≃ γ := f₂.trans e₂.symm
  let B : Matrix γ γ ℤ := A.submatrix e₁ e₂
  have h1 : A.submatrix f₁ f₂ = (B.submatrix (g₂.symm.trans g₁) id).submatrix g₂ g₂ := by
    ext i j; simp [B, g₁, g₂]
  rw [h1, Matrix.det_submatrix_equiv_self g₂, Matrix.det_permute, Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (g₂.symm.trans g₁)) with hs | hs <;> simp [hs, B]

private lemma det_weighted_cauchy_binet {ι β R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] (C : Matrix β ι R) (w : β → R)
    (chooseEquiv : ∀ S : Finset β, S.card = Fintype.card ι → ι ≃ S) :
    (Cᵀ * (Matrix.diagonal w * C)).det =
      ∑ S ∈ (Finset.univ : Finset β).powersetCard (Fintype.card ι),
        if hS : S.card = Fintype.card ι then
          (∏ e ∈ S, w e) * (C.submatrix (fun i ↦ (chooseEquiv S hS i).val) id).det ^ 2
        else 0 := by
  classical
  let D : Matrix β ι R := Matrix.diagonal w * C
  rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix Cᵀ D]
  have hnot_inj : ∀ f : ι → β, ¬ Function.Injective f → (D.submatrix f id).det = 0 := fun f hni ↦ by
    have hex : ∃ i j : ι, f i = f j ∧ i ≠ j := by
      by_contra hall; apply hni; intro i j hij; by_contra hne; exact hall ⟨i, j, hij, hne⟩
    obtain ⟨i, j, hij, hne⟩ := hex
    exact Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hij])
  rw [← Finset.sum_filter_of_ne (p := fun f : ι → β ↦ Function.Injective f) fun f _ hf ↦ by
    by_contra hni; exact hf (by rw [hnot_inj f hni, mul_zero])]
  let img : (ι → β) → Finset β := fun f ↦ Finset.univ.image f
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : ι → β ↦ Function.Injective f),
      img f ∈ (Finset.univ : Finset β).powersetCard (Fintype.card ι) := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSc : S.card = Fintype.card ι := (Finset.mem_powersetCard.mp hS).2
  simp only [hSc, ↓reduceDIte]
  let eS : ι ≃ S := chooseEquiv S hSc
  let M : Matrix ι ι R := C.submatrix (fun i ↦ (eS i).val) id
  have hdetD : ∀ σ : Equiv.Perm ι, (D.submatrix (fun i ↦ (eS (σ i)).val) id).det =
      (∏ e ∈ S, w e) * (((Equiv.Perm.sign σ : ℤ) : R) * M.det) := fun σ ↦ by
    have hEq : D.submatrix (fun i ↦ (eS (σ i)).val) id =
        Matrix.diagonal (fun i ↦ w (eS (σ i)).val) * M.submatrix σ id := by
      ext i j; simp [D, M, Matrix.diagonal_mul]
    have hprod : (∏ i : ι, w (eS (σ i)).val) = ∏ e ∈ S, w e := by
      rw [Fintype.prod_equiv (σ.trans eS) (fun i ↦ w (eS (σ i)).val) (fun e : S ↦ w e.val)
        (fun _ ↦ rfl), Finset.prod_coe_sort]
    rw [hEq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, hprod]
  have hbij : ∑ f ∈ (Finset.univ.filter (fun f : ι → β ↦ Function.Injective f)).filter
      (fun f ↦ img f = S), (∏ i, Cᵀ i (f i)) * (D.submatrix f id).det =
      ∑ σ : Equiv.Perm ι,
        (∏ i, M (σ i) i) * ((∏ e ∈ S, w e) * (((Equiv.Perm.sign σ : ℤ) : R) * M.det)) := by
    refine (Finset.sum_bij (fun (σ : Equiv.Perm ι) _ ↦ fun i ↦ (eS (σ i)).val) ?_ ?_ ?_ ?_).symm
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, img]
      refine ⟨fun i j hij ↦ σ.injective (eS.injective (Subtype.ext hij)), ?_⟩
      ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eS (σ i)).property,
        fun hb ↦ ⟨σ.symm (eS.symm ⟨b, hb⟩), by simp⟩⟩
    · intro σ₁ _ σ₂ _ h; ext i; exact eS.injective (Subtype.ext (congrFun h i))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, img] at hf
      have hmem : ∀ i, f i ∈ S := fun i ↦ hf.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : ι → ι := fun i ↦ eS.symm ⟨f i, hmem i⟩
      have hg_inj : Function.Injective g := fun i j hij ↦
        hf.1 (congrArg Subtype.val (eS.symm.injective hij))
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), Finset.mem_univ _,
        funext fun i ↦ by change (eS (eS.symm ⟨f i, hmem i⟩)).val = f i; simp⟩
    · intro σ _; rw [hdetD σ]; rfl
  rw [hbij, sq]; change _ = (∏ e ∈ S, w e) * (M.det * M.det)
  rw [Matrix.det_apply M, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; simp only [Units.smul_def, zsmul_eq_mul]; ring

private lemma det_incMat_submatrix_eq_zero_of_not_connected {α β : Type*} [Fintype α]
    [DecidableEq α] (u v : β → α) (v₀ : α) (S : Finset β) (eS : {x : α // x ≠ v₀} ≃ S)
    (hnc : ¬ ((mkGraphOfSym2 (fun e : β ↦ s(u e, v e))).restrict (S : Set β)).Connected) :
    ((incMat u v v₀).submatrix (fun i ↦ (eS i).val) id).det = 0 := by
  classical
  let H := (mkGraphOfSym2 (fun e : β ↦ s(u e, v e))).restrict (S : Set β)
  have hVH : ∀ a : α, a ∈ V(H) := fun a ↦ Set.mem_univ a
  have hex : ∃ w : α, ¬ H.Reachable v₀ w := by
    by_contra hall; push Not at hall
    apply hnc; rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨v₀, hVH v₀⟩, fun x y _ _ ↦ (hall x).symm.trans (hall y)⟩
  obtain ⟨w, hw⟩ := hex
  have hwne : w ≠ v₀ := fun h ↦ hw (h ▸ Graph.Reachable.refl (hVH v₀))
  let φ := Int.castRingHom ℚ
  let M : Matrix {x : α // x ≠ v₀} {x : α // x ≠ v₀} ℤ :=
    (incMat u v v₀).submatrix (fun i ↦ (eS i).val) id
  let vec : {x : α // x ≠ v₀} → ℚ := fun x ↦ if H.Reachable v₀ x.val then 0 else 1
  have hvec_ne : vec ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨w, hwne⟩; simp [vec, hw] at this
  have hMvec : (M.map φ) *ᵥ vec = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, incMat, Matrix.submatrix_apply,
      Matrix.of_apply, id_eq, map_sub, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
    have hval : ∀ a : α, (∑ x : {x : α // x ≠ v₀}, φ (if x.val = a then (1 : ℤ) else 0) * vec x) =
        if H.Reachable v₀ a then 0 else 1 := fun a ↦ by
      by_cases ha : a = v₀
      · subst ha
        have hr0 : H.Reachable a a := Graph.Reachable.refl (hVH a)
        simp only [hr0, ↓reduceIte]; exact Finset.sum_eq_zero fun x _ ↦ by simp [x.property]
      · rw [Fintype.sum_eq_single (⟨a, ha⟩ : {x : α // x ≠ v₀}) fun x hx ↦ by
          simp [show x.val ≠ a from fun h ↦ hx (Subtype.ext h)]]; simp [vec]
    rw [hval (u (eS i).val), hval (v (eS i).val)]
    have hlink : H.IsLink (eS i).val (u (eS i).val) (v (eS i).val) := ⟨(eS i).property, rfl⟩
    have hiff : H.Reachable v₀ (u (eS i).val) ↔ H.Reachable v₀ (v (eS i).val) :=
      ⟨fun hr ↦ hr.trans hlink.reachable, fun hr ↦ hr.trans hlink.symm.reachable⟩
    simp [hiff]
  have hdetQ : (M.map φ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨vec, hvec_ne, hMvec⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdetQ; exact Int.cast_eq_zero.mp hdetQ

private lemma det_natAbs_incMat_submatrix_eq_one_of_connected :
    ∀ (k : ℕ) {α β : Type*} [Fintype α] [DecidableEq α]
      (u v : β → α) (v₀ : α) (S : Finset β) (eS : {x : α // x ≠ v₀} ≃ S),
      Fintype.card α = k →
      ((mkGraphOfSym2 (fun e : β ↦ s(u e, v e))).restrict (S : Set β)).Connected →
      ((incMat u v v₀).submatrix (fun i ↦ (eS i).val) id).det.natAbs = 1 := by
  intro k; induction k with
  | zero => intro α _ _ _ _ _ v₀ _ _ h0 _; exact absurd (Fintype.card_pos_iff.mpr ⟨v₀⟩) (by omega)
  | succ k ih =>
    intro α β _ _ u v v₀ S eS hcard hConn; classical
    cases k with
    | zero =>
      have : IsEmpty {x : α // x ≠ v₀} := ⟨fun x ↦ x.property
        ((Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim x.val v₀)⟩
      rw [Matrix.det_isEmpty]; rfl
    | succ m =>
      let H := (mkGraphOfSym2 (fun e : β ↦ s(u e, v e))).restrict (S : Set β)
      let deg : α → ℕ := fun x ↦ ∑ e ∈ S, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0))
      have hScard : S.card = m + 1 := by
        have h1 := (Fintype.card_congr eS).trans (Fintype.card_coe S)
        have h2 : Fintype.card {x : α // x ≠ v₀} + 1 = Fintype.card α := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
        omega
      have hsum_deg : ∑ x : α, deg x = 2 * (m + 1) := by
        simp only [deg]; rw [Finset.sum_comm]
        have heach : ∀ e ∈ S,
            ∑ x : α, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0)) = 2 :=
          fun _ _ ↦ by rw [Finset.sum_add_distrib]; simp
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hScard]; omega
      have hdeg_pos : ∀ x : α, 1 ≤ deg x := fun x ↦ by
        have hex_ne : ∃ y : α, y ≠ x := by
          by_contra hall; push Not at hall
          have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
          omega
        obtain ⟨y, hyx⟩ := hex_ne
        obtain ⟨-, ⟨p⟩⟩ :=
          Graph.reachable_def.mp (hConn.reachable (Set.mem_univ x) (Set.mem_univ y))
        cases p with
        | nil => exact (hyx rfl).elim
        | cons e he _ =>
          have hmem : 1 ≤ (if u e = x then 1 else 0) + (if v e = x then 1 else 0) := by
            rcases Sym2.eq_iff.mp he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact le_trans hmem (Finset.single_le_sum (f := fun e ↦
            (if u e = x then 1 else 0) + (if v e = x then 1 else 0)) (fun _ _ ↦ Nat.zero_le _) he.1)
      have hex_leaf : ∃ x₀ : α, x₀ ≠ v₀ ∧ deg x₀ = 1 := by
        by_contra hall; push Not at hall
        have hge2 : ∀ x : α, x ≠ v₀ → 2 ≤ deg x := fun x hx ↦ by
          have := hdeg_pos x; have := hall x hx; omega
        have hge : 1 + 2 * (m + 1) ≤ ∑ x : α, deg x := by
          rw [← Finset.add_sum_erase Finset.univ deg (Finset.mem_univ v₀)]
          have h1 := hdeg_pos v₀
          have h2 : ∑ x ∈ Finset.univ.erase v₀, 2 ≤ ∑ x ∈ Finset.univ.erase v₀, deg x :=
            Finset.sum_le_sum fun x hx ↦ hge2 x (Finset.mem_erase.mp hx).1
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
            Finset.card_univ, hcard, smul_eq_mul] at h2; omega
        omega
      obtain ⟨x₀, hx₀, hdeg1⟩ := hex_leaf
      let fdeg : β → ℕ := fun e ↦ (if u e = x₀ then 1 else 0) + (if v e = x₀ then 1 else 0)
      have hdeg1' : ∑ e ∈ S, fdeg e = 1 := hdeg1
      have hex_e₀ : ∃ e₀ ∈ S, (u e₀ = x₀ ∨ v e₀ = x₀) ∧ u e₀ ≠ v e₀ ∧
          ∀ e ∈ S, e ≠ e₀ → u e ≠ x₀ ∧ v e ≠ x₀ := by
        have hne0 : ∃ e₀ ∈ S, fdeg e₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : ∑ e ∈ S, fdeg e = 0 := Finset.sum_eq_zero hall; omega
        obtain ⟨e₀, he₀S, he₀pos⟩ := hne0
        have hsplit := Finset.add_sum_erase S fdeg he₀S
        have hterm1 : fdeg e₀ = 1 := by omega
        have hrest0 : ∑ e ∈ S.erase e₀, fdeg e = 0 := by omega
        refine ⟨e₀, he₀S, ?_, ?_, fun e heS hee₀ ↦ ?_⟩
        · simp only [fdeg] at hterm1
          by_cases hu : u e₀ = x₀
          · exact Or.inl hu
          · by_cases hv : v e₀ = x₀
            · exact Or.inr hv
            · simp [hu, hv] at hterm1
        · intro huv; simp only [fdeg, huv] at hterm1
          by_cases hv : v e₀ = x₀ <;> simp [hv] at hterm1
        · have h0 := Finset.sum_eq_zero_iff.mp hrest0 e (Finset.mem_erase.mpr ⟨hee₀, heS⟩)
          simp only [fdeg] at h0; exact ⟨fun hu ↦ by simp [hu] at h0, fun hv ↦ by simp [hv] at h0⟩
      obtain ⟨e₀, he₀S, he₀inc, he₀ne, he₀uniq⟩ := hex_e₀
      let α' := {x : α // x ≠ x₀}; let v₀' : α' := ⟨v₀, hx₀.symm⟩; let S' : Finset β := S.erase e₀
      let u' : β → α' := fun e ↦ if h : u e = x₀ then v₀' else ⟨u e, h⟩
      let v' : β → α' := fun e ↦ if h : v e = x₀ then v₀' else ⟨v e, h⟩
      have hcard' : Fintype.card α' = m + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      let eS' : {x : α' // x ≠ v₀'} ≃ S' := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Finset.card_erase_of_mem he₀S, hScard, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, hcard'])
      have hConn' : ((mkGraphOfSym2 (fun e : β ↦ s(u' e, v' e))).restrict (S' : Set β)).Connected :=
        by
        rw [Graph.connected_iff_forall_reachable]
        refine ⟨⟨v₀', Set.mem_univ _⟩, fun a b _ _ ↦ ?_⟩
        obtain ⟨p, hp⟩ := (hConn.reachable (Set.mem_univ a.val) (Set.mem_univ b.val)).exists_isPath
        have hlift : ∀ {x y : α} (q : H.Walk x y), q.IsPath → (hxx : x ≠ x₀) → (hyy : y ≠ x₀) →
            ((mkGraphOfSym2 (fun e : β ↦ s(u' e, v' e))).restrict (S' : Set β)).Reachable
              ⟨x, hxx⟩ ⟨y, hyy⟩ := by
          intro x y q; induction q with
          | nil => intro _ _ _; exact Graph.Reachable.refl (Set.mem_univ _)
          | @cons x z y e he q' ihq =>
            intro hq hxx hyy
            obtain ⟨hq', hx_not⟩ := (Graph.Walk.isPath_cons e he q').mp hq
            have hne_z : z ≠ x₀ := by
              intro hzx; subst hzx
              cases q' with
              | nil => exact hyy rfl
              | @cons _ w _ f hf _ =>
                have he_eq : e = e₀ := by
                  by_contra hne; have ⟨hu, hv⟩ := he₀uniq e he.1 hne
                  rcases Sym2.eq_iff.mp he.2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hv h2; exact hu h1]
                have hf_eq : f = e₀ := by
                  by_contra hne; have ⟨hu, hv⟩ := he₀uniq f hf.1 hne
                  rcases Sym2.eq_iff.mp hf.2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hu h1; exact hv h2]
                have hxw : x = w := by
                  rw [he_eq] at he; rw [hf_eq] at hf
                  rcases Sym2.eq_iff.mp he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    rcases Sym2.eq_iff.mp hf.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
                subst hxw; exact hx_not (by simp)
            have hee₀ : e ≠ e₀ := by
              intro hEq; subst hEq
              rcases Sym2.eq_iff.mp he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                rcases he₀inc with h3 | h3 <;> simp_all
            have ⟨hu_ne, hv_ne⟩ := he₀uniq e he.1 hee₀
            have hlk' : ((mkGraphOfSym2 (fun e : β ↦ s(u' e, v' e))).restrict (S' : Set β)).IsLink
                e ⟨x, hxx⟩ ⟨z, hne_z⟩ := by
              refine ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hee₀, he.1⟩), ?_⟩
              change s(u' e, v' e) = s(⟨x, hxx⟩, ⟨z, hne_z⟩)
              simp only [u', v', hu_ne, hv_ne, ↓reduceDIte]
              rcases Sym2.eq_iff.mp he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1) (Subtype.ext h2)
              · rw [Sym2.eq_swap]; exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h2)
                  (Subtype.ext h1)
            exact hlk'.reachable.trans (ihq hq' hne_z hyy)
        exact hlift p hp a.property b.property
      have hIH := ih u' v' v₀' S' eS' hcard' hConn'
      let fSub : Fin m ≃ {x : α' // x ≠ v₀'} := (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard']; omega)).symm
      let eCol : Fin (m + 1) ≃ {x : α // x ≠ v₀} :=
        Equiv.ofBijective (Fin.cases ⟨x₀, hx₀⟩ fun j ↦ ⟨(fSub j).val.val,
          fun h ↦ (fSub j).property (Subtype.ext h)⟩)
          ⟨fun a b hab ↦ by
            cases a using Fin.cases with
            | zero => cases b using Fin.cases with
              | zero => rfl
              | succ j =>
                simp only [Fin.cases_zero, Fin.cases_succ] at hab
                exact ((fSub j).val.property (congrArg Subtype.val hab).symm).elim
            | succ i => cases b using Fin.cases with
              | zero =>
                simp only [Fin.cases_zero, Fin.cases_succ] at hab
                exact ((fSub i).val.property (congrArg Subtype.val hab)).elim
              | succ j =>
                simp only [Fin.cases_succ] at hab
                have hv : (fSub i).val.val = (fSub j).val.val :=
                  congrArg (fun z : {x : α // x ≠ v₀} ↦ z.val)
                  hab
                exact congrArg Fin.succ (fSub.injective (Subtype.ext (Subtype.ext hv))),
          fun y ↦ if hy : y.val = x₀ then ⟨0, by simp [Subtype.ext_iff, hy]⟩
            else ⟨(fSub.symm ⟨⟨y.val, hy⟩, fun h ↦ y.property (congrArg Subtype.val h)⟩).succ,
              Subtype.ext (by simp)⟩⟩
      let eRow : Fin (m + 1) ≃ S :=
        Equiv.ofBijective (Fin.cases ⟨e₀, he₀S⟩ fun j ↦ ⟨(eS' (fSub j)).val,
          Finset.mem_of_mem_erase (eS' (fSub j)).property⟩)
          ⟨fun a b hab ↦ by
            cases a using Fin.cases with
            | zero => cases b using Fin.cases with
              | zero => rfl
              | succ j =>
                simp only [Fin.cases_zero, Fin.cases_succ] at hab
                exact ((Finset.mem_erase.mp (eS' (fSub j)).property).1
                  (congrArg Subtype.val hab).symm).elim
            | succ i => cases b using Fin.cases with
              | zero =>
                simp only [Fin.cases_zero, Fin.cases_succ] at hab
                exact ((Finset.mem_erase.mp (eS' (fSub i)).property).1
                  (congrArg Subtype.val hab)).elim
              | succ j =>
                simp only [Fin.cases_succ] at hab
                have hv : (eS' (fSub i)).val = (eS' (fSub j)).val :=
                  congrArg (fun z : S ↦ z.val) hab
                exact congrArg Fin.succ (fSub.injective (eS'.injective (Subtype.ext hv))),
          fun y ↦ if hy : y.val = e₀ then ⟨0, by simp [Subtype.ext_iff, hy]⟩
            else ⟨(fSub.symm (eS'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩)).succ,
              Subtype.ext (by simp)⟩⟩
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        (incMat u v v₀).submatrix (fun i ↦ (eRow i).val) eCol
      have hB_eq : ((incMat u v v₀).submatrix (fun i ↦ (eS i).val) id).det.natAbs = B.det.natAbs :=
        (natAbs_det_submatrix_equiv ((incMat u v v₀).submatrix Subtype.val id)
          eS (Equiv.refl _) eRow eCol).symm
      rw [hB_eq, Matrix.det_succ_column_zero B]
      have hcol0 : ∀ i : Fin (m + 1), i ≠ 0 → B i 0 = 0 := fun i hi ↦ by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        have hmem := Finset.mem_erase.mp (eS' (fSub j)).property
        have ⟨hu_ne, hv_ne⟩ := he₀uniq _ hmem.2 hmem.1
        change (if x₀ = u (eS' (fSub j)).val then (1 : ℤ) else 0) -
          (if x₀ = v (eS' (fSub j)).val then 1 else 0) = 0
        simp [Ne.symm hu_ne, Ne.symm hv_ne]
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hcol0 i hi]) (by simp)]
      simp only [Fin.val_zero, pow_zero, one_mul, Int.natAbs_mul]
      have hB00 : (B 0 0).natAbs = 1 := by
        change ((if x₀ = u e₀ then (1 : ℤ) else 0) - (if x₀ = v e₀ then 1 else 0)).natAbs = 1
        rcases he₀inc with hu | hv
        · simp [hu, hu ▸ he₀ne]
        · simp [hv, (hv ▸ he₀ne).symm]
      rw [hB00, one_mul]
      have hsub_eq : B.submatrix (Fin.succAbove 0) Fin.succ =
          ((incMat u' v' v₀').submatrix (fun i ↦ (eS' i).val) id).submatrix fSub fSub := by
        ext i j
        have hmem := Finset.mem_erase.mp (eS' (fSub i)).property
        have ⟨hu_ne, hv_ne⟩ := he₀uniq _ hmem.2 hmem.1
        change (if (fSub j).val.val = u (eS' (fSub i)).val then (1 : ℤ) else 0) -
            (if (fSub j).val.val = v (eS' (fSub i)).val then 1 else 0) =
          (if (fSub j).val = u' (eS' (fSub i)).val then (1 : ℤ) else 0) -
            (if (fSub j).val = v' (eS' (fSub i)).val then 1 else 0)
        simp only [u', v', hu_ne, hv_ne, ↓reduceDIte]
        congr 1 <;> exact if_congr (by rw [Subtype.ext_iff]) rfl rfl
      rw [hsub_eq, Matrix.det_submatrix_equiv_self fSub]; exact hIH

/-- **Kirchhoff's weighted matrix--tree theorem** over any commutative ring `R`. -/
theorem det_reducedLaplacian_eq_finsum_finprod {α β R : Type*} [CommRing R] [DecidableEq α]
    (G : Graph α β) [Fintype V(G)] [Finite E(G)] (c : β → R) (v₀ : V(G)) :
    (reducedLaplacian G c v₀).det = ∑ᶠ T ∈ spanningTreeSets G, ∏ᶠ e ∈ T, c e := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  let u : E(G) → V(G) := fun e ↦
    ⟨Classical.choose ((G.edge_mem_iff_exists_isLink e.val).mp e.property),
      (Classical.choose_spec
        (Classical.choose_spec ((G.edge_mem_iff_exists_isLink e.val).mp e.property))).left_mem⟩
  let v : E(G) → V(G) := fun e ↦
    ⟨Classical.choose (Classical.choose_spec ((G.edge_mem_iff_exists_isLink e.val).mp e.property)),
      (Classical.choose_spec
        (Classical.choose_spec ((G.edge_mem_iff_exists_isLink e.val).mp e.property))).right_mem⟩
  have huv_lk : ∀ e : E(G), G.IsLink e.val (u e).val (v e).val := fun e ↦
    Classical.choose_spec (Classical.choose_spec
      ((G.edge_mem_iff_exists_isLink e.val).mp e.property))
  let A : Matrix E(G) {x : V(G) // x ≠ v₀} ℤ := incMat u v v₀
  let A_R : Matrix E(G) {x : V(G) // x ≠ v₀} R := A.map (Int.castRingHom R)
  have hL : reducedLaplacian G c v₀ = A_Rᵀ * (Matrix.diagonal (fun e : E(G) ↦ c e.val) * A_R) := by
    let eFin : E(G) ≃ (Set.toFinite E(G)).toFinset :=
      Equiv.subtypeEquivRight fun _ ↦ (Set.toFinite E(G)).mem_toFinset.symm
    ext x y
    rw [reducedLaplacian_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul, A_R, A, incMat, Matrix.map_apply,
      Matrix.of_apply, map_sub]
    by_cases hxy : x = y
    · subst hxy
      rw [weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
        ← Finset.sum_coe_sort (Set.toFinite E(G)).toFinset]
      refine (Fintype.sum_equiv eFin _ _ fun e ↦ ?_).symm
      have hnl : G.IsNonloopAt e.val x.val.val ↔ (x.val = u e ∨ x.val = v e) ∧ u e ≠ v e := by
        constructor
        · rintro ⟨z, hxz, hlk⟩
          rcases (huv_lk e).eq_and_eq_or_eq_and_eq hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl (Subtype.ext h1.symm),
              fun h ↦ hxz (h1.symm.trans ((congrArg Subtype.val h).trans h2)).symm⟩
          · exact ⟨Or.inr (Subtype.ext h2.symm),
              fun h ↦ hxz (h2.symm.trans ((congrArg Subtype.val h).symm.trans h1)).symm⟩
        · rintro ⟨h | h, huv⟩
          · rw [h]; exact ⟨(v e).val, fun hEq ↦ huv (Subtype.ext hEq.symm), huv_lk e⟩
          · rw [h]; exact ⟨(u e).val, fun hEq ↦ huv (Subtype.ext hEq), (huv_lk e).symm⟩
      simp only [eFin, Equiv.subtypeEquivRight_apply_coe, hnl]
      by_cases h1 : x.val = u e <;> by_cases h2 : x.val = v e
      · have huv : u e = v e := h1.symm.trans h2; simp [h1, huv]
      · have huv : u e ≠ v e := fun h ↦ h2 (h1.trans h); simp [h1, huv]
      · have huv : v e ≠ u e := fun h ↦ h1 (h2.trans h); simp [h2, huv, huv.symm]
      · simp [h1, h2]
    · have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      rw [weightedLaplacian_apply_of_ne _ _ hne,
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)), ← Finset.sum_neg_distrib,
        ← Finset.sum_coe_sort (Set.toFinite E(G)).toFinset]
      refine (Fintype.sum_equiv eFin _ _ fun e ↦ ?_).symm
      have hlk : G.IsLink e.val x.val.val y.val.val ↔
        (x.val = u e ∧ y.val = v e) ∨ (x.val = v e ∧ y.val = u e) :=
        ⟨fun h ↦ by
          rcases (huv_lk e).eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩,
         fun h ↦ by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact huv_lk e
          · rw [h1, h2]; exact (huv_lk e).symm⟩
      simp only [eFin, Equiv.subtypeEquivRight_apply_coe, hlk]
      by_cases huv : u e = v e
      · have hno : ¬ ((x.val = u e ∧ y.val = v e) ∨ (x.val = v e ∧ y.val = u e)) := by
          rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · exact hne (hx.trans (huv.trans hy.symm))
          · exact hne (hx.trans (huv.symm.trans hy.symm))
        rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]; simp [huv]
      · by_cases h1 : x.val = u e <;> by_cases h2 : x.val = v e <;>
          by_cases h3 : y.val = u e <;> by_cases h4 : y.val = v e
        all_goals
          try exact (huv (h1.symm.trans h2)).elim
          try exact (huv (h3.symm.trans h4)).elim
          try exact (hne (h1.trans h3.symm)).elim
          try exact (hne (h2.trans h4.symm)).elim
        all_goals simp [h1, h2, h3, h4, huv, Ne.symm huv]
  let ι := {x : V(G) // x ≠ v₀}
  let chooseEquiv : ∀ S : Finset E(G), S.card = Fintype.card ι → ι ≃ S :=
    fun S hS ↦ Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS])
  rw [hL, det_weighted_cauchy_binet A_R (fun e : E(G) ↦ c e.val) chooseEquiv]
  have hiso_sub : ∀ S : Finset E(G),
      ((mkGraphOfSym2 (fun e : E(G) ↦ s(u e, v e))).restrict (S : Set E(G))).Connected ↔
        (G.restrict (Subtype.val '' (S : Set E(G)))).Connected := fun S ↦ by
    have hE1 : ∀ e : E(G), e ∈ E((mkGraphOfSym2 (fun e : E(G) ↦ s(u e,
      v e))).restrict (S : Set E(G))) ↔
        e ∈ (S : Set E(G)) := fun e ↦ by simp [Graph.edgeSet_restrict]
    let iso : Graph.Iso ((mkGraphOfSym2 (fun e : E(G) ↦ s(u e, v e))).restrict (S : Set E(G)))
        (G.restrict (Subtype.val '' (S : Set E(G)))) :=
      { vertexEquiv := Equiv.Set.univ V(G)
        edgeEquiv :=
          { toFun := fun e ↦ ⟨e.val.val, ⟨e.val.property, ⟨e.val, (hE1 e.val).mp e.property, rfl⟩⟩⟩
            invFun := fun e ↦ ⟨⟨e.val, e.property.1⟩, (hE1 _).mpr (by
              obtain ⟨a, ha, hEq⟩ :=
                e.property.2; exact (Subtype.ext hEq : a = ⟨e.val, e.property.1⟩) ▸ ha)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        map_isLink_iff := fun e x y ↦ by
          have heS : e.val ∈ (S : Set E(G)) := (hE1 e.val).mp e.property
          have hmem : e.val.val ∈ Subtype.val '' (S : Set E(G)) := ⟨e.val, heS, rfl⟩
          change (e.val.val ∈ Subtype.val '' (S : Set E(G)) ∧
            G.IsLink e.val.val x.val.val y.val.val) ↔
            (e.val ∈ (S : Set E(G)) ∧ s(u e.val, v e.val) = s(x.val, y.val))
          simp only [hmem, heS, true_and]
          constructor
          · intro h
            rcases (huv_lk e.val).eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1) (Subtype.ext h2)
            · rw [Sym2.eq_swap]; exact congrArg₂ (fun p q ↦ s(p,
              q)) (Subtype.ext h2) (Subtype.ext h1)
          · intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]; exact huv_lk e.val
            · rw [← h1, ← h2]; exact (huv_lk e.val).symm }
    exact iso.connected_iff.symm
  have hcard_ne : Fintype.card ι + 1 = V(G).ncard := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
    have : 0 < Fintype.card V(G) := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega
  have hterm : ∀ S ∈ (Finset.univ : Finset E(G)).powersetCard (Fintype.card ι),
      (if hS : S.card = Fintype.card ι then
        (∏ e ∈ S, c e.val) * (A_R.submatrix (fun i ↦ (chooseEquiv S hS i).val) id).det ^ 2 else 0) =
      if (Subtype.val '' (S : Set E(G))) ∈ spanningTreeSets G then ∏ e ∈ S, c e.val else 0 := by
    intro S hS
    have hSc : S.card = Fintype.card ι := (Finset.mem_powersetCard.mp hS).2
    simp only [hSc, ↓reduceDIte]
    have hdet_cast : (A_R.submatrix (fun i ↦ (chooseEquiv S hSc i).val) id).det =
        ((A.submatrix (fun i ↦ (chooseEquiv S hSc i).val) id).det : R) := by
      have hsub : A_R.submatrix (fun i ↦ (chooseEquiv S hSc i).val) id =
          (A.submatrix (fun i ↦ (chooseEquiv S hSc i).val) id).map (Int.castRingHom R) := rfl
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [hdet_cast, ← Int.cast_pow]
    by_cases hConn : ((mkGraphOfSym2 (fun e : E(G) ↦ s(u e,
      v e))).restrict (S : Set E(G))).Connected
    · have hmem : Subtype.val '' (S : Set E(G)) ∈ spanningTreeSets G := by
        refine ⟨by rintro _ ⟨e, _, rfl⟩; exact e.property, (hiso_sub S).mp hConn,
          (Set.toFinite (S : Set E(G))).image Subtype.val, Set.toFinite V(G), ?_⟩
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]; omega
      simp only [hmem, ↓reduceIte]
      have h1 := det_natAbs_incMat_submatrix_eq_one_of_connected (Fintype.card V(G)) u v v₀ S
        (chooseEquiv S hSc) rfl hConn
      have hsq : (A.submatrix (fun i ↦ (chooseEquiv S hSc i).val) id).det ^ 2 = 1 := by
        rw [← Int.natAbs_sq, h1]; norm_num
      rw [hsq, Int.cast_one, mul_one]
    · have hnot : Subtype.val '' (S : Set E(G)) ∉ spanningTreeSets G :=
        fun h ↦ hConn ((hiso_sub S).mpr h.2.1)
      have h0 : (A.submatrix (fun i ↦ (chooseEquiv S hSc i).val) id).det = 0 :=
        det_incMat_submatrix_eq_zero_of_not_connected u v v₀ S (chooseEquiv S hSc) hConn
      rw [h0]; simp [hnot]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    finsum_mem_eq_finite_toFinset_sum _ (finite_spanningTreeSets G)]
  refine Finset.sum_bij (fun S _ ↦ Subtype.val '' (S : Set E(G)))
    (fun S hS ↦ (finite_spanningTreeSets G).mem_toFinset.mpr (Finset.mem_filter.mp hS).2)
    (fun _ _ _ _ hEq ↦ Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hEq))
    (fun T hT ↦ by
      have hTm := (finite_spanningTreeSets G).mem_toFinset.mp hT
      let S : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ e.val ∈ T
      have himg : Subtype.val '' (S : Set E(G)) = T := by
        ext b; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, S]
        exact ⟨fun ⟨e, he, hEq⟩ ↦ hEq ▸ he, fun hb ↦ ⟨⟨b, hTm.1 hb⟩, hb, rfl⟩⟩
      have hScard : S.card = Fintype.card ι := by
        have h1 : (Subtype.val '' (S : Set E(G))).ncard = T.ncard := by rw [himg]
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at h1
        have := hTm.2.2.2.2; omega
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
        himg.symm ▸ hTm⟩, himg⟩)
    (fun S _ ↦ by
      rw [finprod_mem_eq_finite_toFinset_prod _ ((Set.toFinite (S : Set E(G))).image Subtype.val)]
      refine Finset.prod_bij (fun e _ ↦ e.val)
        (fun e he ↦ ((Set.toFinite (S : Set E(G))).image Subtype.val).mem_toFinset.mpr ⟨e, he, rfl⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ by
          obtain ⟨e, he, rfl⟩ :=
            ((Set.toFinite (S : Set E(G))).image Subtype.val).mem_toFinset.mp hb
          exact ⟨e, he, rfl⟩) (fun _ _ ↦ rfl))

/-- **Kirchhoff's unweighted matrix--tree theorem** over any commutative ring `R`. -/
theorem det_reducedLaplacian_one {α β R : Type*} [CommRing R] [DecidableEq α]
    (G : Graph α β) [Fintype V(G)] [Finite E(G)] (v₀ : V(G)) :
    (reducedLaplacian G (fun _ ↦ (1 : R)) v₀).det = (spanningTreeCount G : R) := by
  rw [det_reducedLaplacian_eq_finsum_finprod,
    finsum_mem_eq_finite_toFinset_sum _ (finite_spanningTreeSets G)]
  have hone : ∀ T ∈ (finite_spanningTreeSets G).toFinset, (∏ᶠ _ ∈ T, (1 : R)) = 1 :=
    fun _ _ ↦ finprod_mem_one _
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one, spanningTreeCount_def,
    Set.ncard_eq_toFinset_card _ (finite_spanningTreeSets G)]

end KirchhoffMatrixTree

/-! ### 4. Crossing-Number Lower Bound via Deletion--Contraction -/

section NonLoopNonBridgeBound

/-- The set of edges of `G` that are neither self-loops nor bridges. -/
def nonLoopNonBridgeEdges {α β : Type*} (G : Graph α β) : Set β :=
  {e ∈ E(G) | ¬ IsLoop G e ∧ ¬ G.IsBridge e}

theorem nonLoopNonBridgeEdges_def {α β : Type*} (G : Graph α β) :
    nonLoopNonBridgeEdges G = {e ∈ E(G) | ¬ IsLoop G e ∧ ¬ G.IsBridge e} := by rfl

@[simp, grind =] theorem mem_nonLoopNonBridgeEdges_iff {α β : Type*} {G : Graph α β} {e : β} :
    e ∈ nonLoopNonBridgeEdges G ↔ e ∈ E(G) ∧ ¬ IsLoop G e ∧ ¬ G.IsBridge e := by rfl

private lemma not_isBridge_contractSingle_of_not_isBridge {α β : Type*} {G : Graph α β}
    {e g : β} (hg : ¬ G.IsBridge g) : ¬ (contractSingle G e).IsBridge g := by
  intro hgb
  rw [Graph.isBridge_iff_exists_not_reachable_deleteEdges] at hgb
  obtain ⟨_, _, ⟨_, x, y, hlk, rfl, rfl⟩, hnreach⟩ := hgb
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
    (not_not.mp ((hlk.isBridge_iff_not_reachable_deleteEdges).not.mp hg))
  have hproj : ∀ {a b : α} (w : (G.deleteEdges {g}).Walk a b), a ∈ V(G) →
      ((contractSingle G e).deleteEdges {g}).Reachable (contractProj G e a) (contractProj G e b) :=
    by
    intro a b w; induction w with
    | nil => intro ha; exact Graph.Reachable.refl ⟨_, ha, rfl⟩
    | @cons a c b f hf _ ih =>
      intro _; by_cases hfe : f = e
      · subst hfe; rw [(contractProj_eq_iff G f a c).mpr (Or.inr hf.1)]; exact ih hf.1.right_mem
      · exact (show ((contractSingle G e).deleteEdges {g}).IsLink f (contractProj G e a)
          (contractProj G e c) from ⟨⟨hfe, a, c, hf.1, rfl, rfl⟩, hf.2⟩).reachable.trans
          (ih hf.1.right_mem)
  exact hnreach (hproj p hlk.left_mem)

private lemma not_isLoop_contractSingle_of_not_parallel {α β : Type*} {G : Graph α β}
    {e g : β} {u v : α} (he : G.IsLink e u v) (hgnl : ¬ IsLoop G g) (hnp : ¬ G.IsLink g u v) :
    ¬ IsLoop (contractSingle G e) g := by
  rintro ⟨_, -, x, y, hglk, hxz, hyz⟩
  rcases (contractProj_eq_iff G e x y).mp (hxz.trans hyz.symm) with rfl | hlk
  · exact hgnl ⟨x, hglk⟩
  · rcases he.eq_and_eq_or_eq_and_eq hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnp hglk
    · exact hnp hglk.symm

private lemma not_isBridge_deleteEdges_of_parallel {α β : Type*} {G : Graph α β}
    {e f g : β} {u v : α} (he : G.IsLink e u v) (hf : G.IsLink f u v)
    (hfe : f ≠ e) (hfg : f ≠ g) (hg : ¬ G.IsBridge g) :
    ¬ (G.deleteEdges {e}).IsBridge g := by
  intro hgb; rw [Graph.isBridge_iff_exists_not_reachable_deleteEdges] at hgb
  obtain ⟨x, y, hglk, hnreach⟩ := hgb
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
    (not_not.mp ((hglk.1.isBridge_iff_not_reachable_deleteEdges).not.mp hg))
  have hflk' : ((G.deleteEdges {e}).deleteEdges {g}).IsLink f u v := ⟨⟨hf, hfe⟩, hfg⟩
  have hrep : ∀ {a b : α} (w : (G.deleteEdges {g}).Walk a b), a ∈ V(G) →
      ((G.deleteEdges {e}).deleteEdges {g}).Reachable a b := by
    intro a b w; induction w with
    | nil => intro ha; exact Graph.Reachable.refl (by simpa using ha)
    | @cons a c b h hh _ ih =>
      intro _; by_cases hhe : h = e
      · subst hhe; rcases he.eq_and_eq_or_eq_and_eq hh.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hflk'.reachable.trans (ih hh.1.right_mem)
        · exact hflk'.symm.reachable.trans (ih hh.1.right_mem)
      · exact (show ((G.deleteEdges {e}).deleteEdges {g}).IsLink h a c from
          ⟨⟨hh.1, hhe⟩, hh.2⟩).reachable.trans (ih hh.1.right_mem)
  exact hnreach (hrep p hglk.1.left_mem)

private lemma path_notMem_edges_of_notMem_support {α β : Type*} {H : Graph α β}
    {x y y' : α} {f : β} (hf : H.Inc f x) (q : H.Walk y y') (hxs : x ∉ q.support) :
    f ∉ q.edges := by
  induction q with
  | nil => simp
  | @cons a c b e he q' ih =>
    intro hmem; rw [Graph.Walk.edges_cons] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rcases hf.eq_or_eq_of_isLink he with rfl | rfl
      · exact hxs (by simp)
      · exact hxs (by simp [Graph.Walk.start_mem_support])
    · exact ih (fun hx ↦ hxs (by simp [hx])) hmem'

private lemma path_edges_nonLoopNonBridge {α β : Type*} {G : Graph α β}
    {g₀ : β} {a b : α} (hg₀ : G.IsLink g₀ a b) {H : Graph α β}
    (hV : V(H) ⊆ V(G)) (hL : ∀ ⦃e x y⦄, H.IsLink e x y → G.IsLink e x y) (hg₀H : g₀ ∉ E(H))
    {p : H.Walk a b} (hp : p.IsPath) {h : β} (hh : h ∈ p.edges) :
    h ∈ nonLoopNonBridgeEdges G ∧ h ≠ g₀ ∧ h ∈ E(H) := by
  have hlift_del : ∀ {x y : α} (q : H.Walk x y), x ∈ V(H) → h ∉ q.edges →
      (G.deleteEdges {h}).Reachable x y := by
    intro x y q; induction q with
    | nil => intro hx _; exact Graph.Reachable.refl (by simpa using hV hx)
    | @cons u v _ e' he' _ ihq =>
      intro _ hnf; rw [Graph.Walk.edges_cons] at hnf
      exact (show (G.deleteEdges {h}).IsLink e' u v from
        ⟨hL he', fun hEq ↦ hnf (hEq ▸ List.mem_cons_self)⟩).reachable.trans
        (ihq he'.right_mem fun hm ↦ hnf (List.mem_cons_of_mem e' hm))
  have hsplit : ∀ {x y : α} (w : H.Walk x y), w.IsPath → h ∈ w.edges →
      ∃ c d : α, H.IsLink h c d ∧ c ≠ d ∧
        (G.deleteEdges {h}).Reachable x c ∧ (G.deleteEdges {h}).Reachable d y := by
    intro x y w; induction w with
    | nil => simp
    | @cons x z y f hf w' ih =>
      intro hw hmem; rw [Graph.Walk.edges_cons] at hmem
      obtain ⟨hw', hxs⟩ := (Graph.Walk.isPath_cons f hf w').mp hw
      have hfnot : f ∉ w'.edges := path_notMem_edges_of_notMem_support hf.inc_left w' hxs
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨x, z, hf, fun hEq ↦ hxs (hEq ▸ Graph.Walk.start_mem_support w'),
          Graph.Reachable.refl (by simpa using hV hf.left_mem), hlift_del w' hf.right_mem hfnot⟩
      · obtain ⟨c, d, hlk, hcd, hrc, hrd⟩ := ih hw' hmem'
        exact ⟨c, d, hlk, hcd, (show (G.deleteEdges {h}).IsLink f x z from
          ⟨hL hf, fun hEq ↦ hfnot (hEq ▸ hmem')⟩).reachable.trans hrc, hrd⟩
  obtain ⟨c, d, hlkH, hcd, hrc, hrd⟩ := hsplit p hp hh
  have hlkG : G.IsLink h c d := hL hlkH
  have hhg₀ : h ≠ g₀ := fun hEq ↦ hg₀H (hEq ▸ hlkH.edge_mem)
  have hnl : ¬ IsLoop G h := by
    rintro ⟨z, hz⟩
    rcases hlkG.eq_and_eq_or_eq_and_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hcd rfl
  have hnb : ¬ G.IsBridge h := by
    rw [hlkG.isBridge_iff_not_reachable_deleteEdges, not_not]
    exact hrc.symm.trans
      ((show (G.deleteEdges {h}).IsLink g₀ a b from ⟨hg₀, hhg₀.symm⟩).reachable.trans hrd.symm)
  exact ⟨⟨hlkG.edge_mem, hnl, hnb⟩, hhg₀, hlkH.edge_mem⟩

private lemma ncard_nonLoopNonBridgeEdges_le_aux :
    ∀ (k : ℕ) {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard ≤ k → G.Connected → (nonLoopNonBridgeEdges G).ncard ≤ spanningTreeCount G := by
  intro k; induction k with
  | zero =>
    intro α β G _ _ hcard _
    have hE : E(G) = ∅ := (Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hcard)
    have hsub : nonLoopNonBridgeEdges G = ∅ := Set.eq_empty_of_subset_empty (fun _ h ↦ hE ▸ h.1)
    rw [hsub, Set.ncard_empty]; exact Nat.zero_le _
  | succ k ih =>
    intro α β G _ _ hcard hConn
    have hfinE : E(G).Finite := Set.toFinite E(G)
    have hfinM : (nonLoopNonBridgeEdges G).Finite := hfinE.subset fun _ h ↦ h.1
    by_cases hempty : nonLoopNonBridgeEdges G = ∅
    · rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
    · obtain ⟨e, heM⟩ := Set.ne_empty_iff_nonempty.mp hempty
      have ⟨heE, henl, henb⟩ := heM
      obtain ⟨u, v, helk⟩ := (G.edge_mem_iff_exists_isLink e).mp heE
      have huv : u ≠ v := fun hEq ↦ henl ⟨u, hEq ▸ helk⟩
      have hdelConn : (G.deleteEdges {e}).Connected :=
        not_not.mp ((isBridge_iff_not_connected_deleteEdges hConn e).not.mp henb)
      have hconConn : (contractSingle G e).Connected := (contractSingle_connected_iff G e).mpr hConn
      have hVdel : Finite V(G.deleteEdges {e}) := by
        rw [Graph.vertexSet_deleteEdges]; infer_instance
      have hEdel : Finite E(G.deleteEdges {e}) := by
        rw [Graph.edgeSet_deleteEdges]; exact hfinE.sdiff.to_subtype
      have hVcon : Finite V(contractSingle G e) :=
        ((Set.toFinite V(G)).image (contractProj G e)).to_subtype
      have hEcon : Finite E(contractSingle G e) := by
        rw [contractSingle_edgeSet]; exact hfinE.sdiff.to_subtype
      have hcard_del : E(G.deleteEdges {e}).ncard ≤ k := by
        rw [Graph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem heE]; omega
      have hcard_con : E(contractSingle G e).ncard ≤ k := by
        rw [contractSingle_edgeSet, Set.ncard_sdiff_singleton_of_mem heE]; omega
      have hIH_del := @ih α β (G.deleteEdges {e}) hVdel hEdel hcard_del hdelConn
      have hIH_con := @ih _ β (contractSingle G e) hVcon hEcon hcard_con hconConn
      have hpos_del := @spanningTreeCount_pos_of_connected α β (G.deleteEdges {e}) hVdel hEdel
        hdelConn
      have hpos_con := @spanningTreeCount_pos_of_connected _ β (contractSingle G e) hVcon hEcon
        hconConn
      have hrec := spanningTreeCount_eq_delete_add_contract heE henl
      let P : Set β := {f ∈ E(G) | f ≠ e ∧ G.IsLink f u v}
      by_cases hP0 : P = ∅
      · have hsub : nonLoopNonBridgeEdges G \ {e} ⊆ nonLoopNonBridgeEdges (contractSingle G e) := by
          rintro g ⟨⟨hgE, hgnl, hgnb⟩, hge⟩
          have hge' : g ≠ e := Set.notMem_singleton_iff.mp hge
          have hnp : ¬ G.IsLink g u v := fun hglk ↦ by
            have : g ∈ P := ⟨hgE, hge', hglk⟩; rw [hP0] at this; exact this
          exact ⟨⟨hgE, hge'⟩, not_isLoop_contractSingle_of_not_parallel helk hgnl hnp,
            not_isBridge_contractSingle_of_not_isBridge hgnb⟩
        have hle := Set.ncard_le_ncard hsub
          ((Set.toFinite E(contractSingle G e)).subset fun _ h ↦ h.1)
        rw [Set.ncard_sdiff_singleton_of_mem heM] at hle; omega
      · obtain ⟨f, hfE, hfe, hflk⟩ := Set.ne_empty_iff_nonempty.mp hP0
        by_cases hP2 : ∃ f₂ ∈ P, f₂ ≠ f
        · obtain ⟨f₂, ⟨_, hf₂e, hf₂lk⟩, hf₂f⟩ := hP2
          have hsub : nonLoopNonBridgeEdges G \ {e} ⊆
              nonLoopNonBridgeEdges (G.deleteEdges {e}) := by
            rintro g ⟨⟨hgE, hgnl, hgnb⟩, hge⟩; have hge' : g ≠ e := Set.notMem_singleton_iff.mp hge
            refine ⟨by rw [Graph.edgeSet_deleteEdges]; exact ⟨hgE, hge'⟩,
              fun ⟨x, hx⟩ ↦ hgnl ⟨x, hx.1⟩, ?_⟩
            by_cases hfg : f = g
            · exact not_isBridge_deleteEdges_of_parallel helk hf₂lk hf₂e (hfg ▸ hf₂f) hgnb
            · exact not_isBridge_deleteEdges_of_parallel helk hflk hfe hfg hgnb
          have hle := Set.ncard_le_ncard hsub
            ((Set.toFinite E(G.deleteEdges {e})).subset fun _ h ↦ h.1)
          rw [Set.ncard_sdiff_singleton_of_mem heM] at hle; omega
        · push Not at hP2
          have hfM : f ∈ nonLoopNonBridgeEdges G :=
            ⟨hfE, fun ⟨x, hx⟩ ↦ huv (by
              rcases hflk.eq_and_eq_or_eq_and_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
              hflk.not_isBridge_of_isLink_of_ne helk hfe.symm⟩
          have hsub_del : nonLoopNonBridgeEdges G \ {e, f} ⊆
              nonLoopNonBridgeEdges (G.deleteEdges {e}) := by
            rintro g ⟨⟨hgE, hgnl, hgnb⟩, hgef⟩
            exact ⟨by rw [Graph.edgeSet_deleteEdges]; exact ⟨hgE, fun h ↦ hgef (Or.inl h)⟩,
              fun ⟨x, hx⟩ ↦ hgnl ⟨x, hx.1⟩,
              not_isBridge_deleteEdges_of_parallel helk hflk hfe
                (fun h ↦ hgef (Or.inr h.symm)) hgnb⟩
          have hsub_con : nonLoopNonBridgeEdges G \ {e, f} ⊆
              nonLoopNonBridgeEdges (contractSingle G e) := by
            rintro g ⟨⟨hgE, hgnl, hgnb⟩, hgef⟩
            have hge : g ≠ e := fun h ↦ hgef (Or.inl h)
            have hgf : g ≠ f := fun h ↦ hgef (Or.inr h)
            exact ⟨⟨hgE, hge⟩,
              not_isLoop_contractSingle_of_not_parallel helk hgnl
                (fun hglk ↦ hgf (hP2 g ⟨hgE, hge, hglk⟩)),
              not_isBridge_contractSingle_of_not_isBridge hgnb⟩
          have hle_del := Set.ncard_le_ncard hsub_del
            ((Set.toFinite E(G.deleteEdges {e})).subset fun _ h ↦ h.1)
          have hle_con := Set.ncard_le_ncard hsub_con
            ((Set.toFinite E(contractSingle G e)).subset fun _ h ↦ h.1)
          have hdiff_card : (nonLoopNonBridgeEdges G \ {e, f}).ncard + 2 =
              (nonLoopNonBridgeEdges G).ncard := by
            have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (nonLoopNonBridgeEdges G) {e, f}
              hfinM
            rw [Set.inter_eq_right.mpr (Set.pair_subset heM hfM), Set.ncard_pair hfe.symm] at h1
            omega
          by_cases hR0 : nonLoopNonBridgeEdges G \ {e, f} = ∅
          · rw [hR0, Set.ncard_empty] at hdiff_card; omega
          · obtain ⟨g₀, hg₀R⟩ := Set.ne_empty_iff_nonempty.mp hR0
            have hg₀_del := hsub_del hg₀R
            have hg₀_ne_e : g₀ ≠ e := fun h ↦ hg₀R.2 (Or.inl h)
            have hg₀_ne_f : g₀ ≠ f := fun h ↦ hg₀R.2 (Or.inr h)
            obtain ⟨a, b, hg₀lk⟩ := (G.edge_mem_iff_exists_isLink g₀).mp hg₀R.1.1
            have hab : a ≠ b := fun hEq ↦ hg₀R.1.2.1 ⟨a, hEq ▸ hg₀lk⟩
            have hg₀lk_del : (G.deleteEdges {e}).IsLink g₀ a b := ⟨hg₀lk, hg₀_ne_e⟩
            obtain ⟨p, hp⟩ := (not_not.mp
              ((hg₀lk_del.isBridge_iff_not_reachable_deleteEdges).not.mp hg₀_del.2.2)).exists_isPath
            have hex_g₁ : ∃ g₁ ∈ nonLoopNonBridgeEdges G \ {e, f}, g₁ ≠ g₀ := by
              by_contra hnone; push Not at hnone
              have hall_f : ∀ h ∈ p.edges, h = f := fun h hh ↦ by
                obtain ⟨hM, hne_g₀, hmemH⟩ := path_edges_nonLoopNonBridge
                  (H := (G.deleteEdges {e}).deleteEdges {g₀}) hg₀lk (by simp)
                  (fun _ _ _ hlk ↦ hlk.1.1) (by rw [Graph.edgeSet_deleteEdges]; simp) hp hh
                have hhe : h ≠ e := by
                  rw [Graph.edgeSet_deleteEdges,
                    Graph.edgeSet_deleteEdges] at hmemH; exact hmemH.1.2
                by_contra hhf; exact hne_g₀ (hnone h ⟨hM, fun hor ↦ hor.elim hhe hhf⟩)
              cases p with
              | nil => exact hab rfl
              | @cons _ _ _ h₁ hh₁ q =>
                have hh₁_eq : h₁ = f := hall_f h₁ (by rw [Graph.Walk.edges_cons]; simp)
                subst h₁
                cases q with
                | nil =>
                  have hg₀_uv : G.IsLink g₀ u v := by
                    rcases hflk.eq_and_eq_or_eq_and_eq hh₁.1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      [exact hg₀lk; exact hg₀lk.symm]
                  exact hg₀_ne_f (hP2 g₀ ⟨hg₀R.1.1, hg₀_ne_e, hg₀_uv⟩)
                | @cons _ _ _ h₂ hh₂ q' =>
                  have hh₂_eq : h₂ = f := hall_f h₂ (by
                    rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons]; simp)
                  have hfnot := path_notMem_edges_of_notMem_support hh₁.inc_left _
                    ((Graph.Walk.isPath_cons _ hh₁ _).mp hp).2
                  exact hfnot (by rw [Graph.Walk.edges_cons, hh₂_eq]; simp)
            obtain ⟨g₁, hg₁R, hg₁g₀⟩ := hex_g₁
            have h2le : 2 ≤ (nonLoopNonBridgeEdges G \ {e, f}).ncard := by
              have hle2 := Set.ncard_le_ncard (Set.pair_subset hg₀R hg₁R)
                (hfinM.subset Set.sdiff_subset)
              rwa [Set.ncard_pair hg₁g₀.symm] at hle2
            omega

/-- For every finite connected multigraph `G`, the number of non-loop non-bridge edges is at most
`spanningTreeCount G`. -/
theorem ncard_nonLoopNonBridgeEdges_le_spanningTreeCount {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hConn : G.Connected) :
    (nonLoopNonBridgeEdges G).ncard ≤ spanningTreeCount G :=
  ncard_nonLoopNonBridgeEdges_le_aux E(G).ncard G le_rfl hConn

end NonLoopNonBridgeBound

end KnotTheory.AlternatingKauffmanAlex
