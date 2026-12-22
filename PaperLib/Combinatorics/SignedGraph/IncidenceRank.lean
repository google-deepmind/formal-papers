/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Switching
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Signed Incidence Matrices and Zaslavsky's Rank Formula

This module extends `PaperLib.Combinatorics.SignedGraph.Switching` with signed (bidirected)
incidence matrices of signed multigraphs `SignedGraph α β`, Harary's field-valued vertex
switching potential characterization on connected components, and Zaslavsky's matrix-rank theorem
for both loopless signed multigraphs and signed multigraphs with half-edges over any field `K` of
characteristic zero.

## Main declarations

* **Signed incidence matrices**:
  `SignedGraph.IsSignedIncidence`, `SignedGraph.isSignedIncidence_def`,
  `SignedGraph.IsSignedIncidence.of_isLink`,
  `SignedGraph.incidenceMatrix`, `SignedGraph.incidenceMatrix_def`,
  `SignedGraph.incidenceMatrix_apply`, `SignedGraph.incidenceMatrix_apply_of_mem`,
  `SignedGraph.incidenceMatrix_apply_of_notMem`,
  `SignedGraph.isSignedIncidence_incidenceMatrix`,
  `SignedGraph.exists_isSignedIncidence`.
* **Balanced connected components and switching potentials**:
  `SignedGraph.IsBalancedComponent`, `SignedGraph.isBalancedComponent_def`,
  `SignedGraph.balancedComponentCount`, `SignedGraph.balancedComponentCount_def`,
  `SignedGraph.balancedComponentCount_eq_fintype_card`,
  `SignedGraph.isBalanced_iff_forall_isBalancedComponent`,
  `SignedGraph.isBalancedComponent_iff_exists_potential`,
  `SignedGraph.isBalanced_iff_exists_potential`,
  `SignedGraph.balancedComponentCount_le_componentCount`,
  `SignedGraph.balancedComponentCount_eq_componentCount_of_isBalanced`.
* **Zaslavsky's rank theorem for signed multigraphs**:
  `SignedGraph.rank_eq_ncard_vertexSet_sub_balancedComponentCount`,
  `SignedGraph.rank_eq_card_sub_balancedComponentCount`,
  `SignedGraph.rank_incidenceMatrix_eq_ncard_vertexSet_sub_balancedComponentCount`,
  `SignedGraph.rank_incidenceMatrix_eq_card_sub_balancedComponentCount`,
  `SignedGraph.rank_eq_ncard_vertexSet_sub_componentCount_of_isBalanced`,
  `SignedGraph.rank_eq_card_sub_componentCount_of_isBalanced`.
* **Signed multigraphs with half-edges**:
  `SignedGraph.IsHalfEdgeIncidence`, `SignedGraph.isHalfEdgeIncidence_def`,
  `SignedGraph.IsSignedHalfIncidence`, `SignedGraph.isSignedHalfIncidence_def`,
  `SignedGraph.isSignedHalfIncidence_fromCols_iff`,
  `SignedGraph.halfEdgeMatrix`, `SignedGraph.halfEdgeMatrix_def`,
  `SignedGraph.halfEdgeMatrix_apply`, `SignedGraph.isHalfEdgeIncidence_halfEdgeMatrix`,
  `SignedGraph.IsBalancedHalfFreeComponent`, `SignedGraph.isBalancedHalfFreeComponent_def`,
  `SignedGraph.balancedHalfFreeComponentCount`, `SignedGraph.balancedHalfFreeComponentCount_def`,
  `SignedGraph.balancedHalfFreeComponentCount_eq_fintype_card`,
  `SignedGraph.rank_eq_ncard_union_sub_balancedHalfFreeComponentCount`,
  `SignedGraph.rank_eq_ncard_vertexSet_sub_balancedHalfFreeComponentCount`,
  `SignedGraph.rank_eq_card_sub_balancedHalfFreeComponentCount`,
  `SignedGraph.rank_fromCols_eq_ncard_union_sub_balancedHalfFreeComponentCount`,
  `SignedGraph.rank_fromCols_eq_card_sub_balancedHalfFreeComponentCount`.
* **Concrete witnesses**:
  `SignedGraph.triangleTail`, `SignedGraph.triangleHead`,
  `SignedGraph.balancedTriangleIncidence`, `SignedGraph.weaklyNegTriangleIncidence`,
  `SignedGraph.rank_balancedTriangleIncidence`, `SignedGraph.rank_weaklyNegTriangleIncidence`,
  `SignedGraph.balancedTriangleHalfIncidence`, `SignedGraph.rank_balancedTriangleHalfIncidence`.

## References

* Selman Ipek, Cihan Okay, *The degenerate vertices of the $2$-qubit $\Lambda$-polytope and
  their update rules*, arXiv:2312.10734 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Matrix
open scoped Graph

universe u v w

namespace SignedGraph

/-! ### Signed Incidence Matrices -/

section IncidenceMatrix

variable {α : Type u} {β : Type v} {K : Type*}

/-- A matrix `B : Matrix α β K` is a signed (bidirected) incidence matrix of `Sg` if non-edges
have zero columns and every actual edge `e ∈ E(Sg.graph)` links two distinct vertices `u ≠ v`
outside which column `e` vanishes, with `B u e, B v e ∈ {1, -1}` (`B u e ^ 2 = 1`, `B v e ^ 2 = 1`)
and opposite signs (`B u e + B v e = 0`) if and only if `Sg.sign e = .pos`. -/
def IsSignedIncidence [Ring K] (Sg : SignedGraph α β) (B : Matrix α β K) : Prop :=
  (∀ e ∉ E(Sg.graph), ∀ u, B u e = 0) ∧
    (∀ e ∈ E(Sg.graph), ∃ u v, u ≠ v ∧ Sg.graph.IsLink e u v ∧
      (∀ w, w ≠ u → w ≠ v → B w e = 0) ∧
      B u e ^ 2 = 1 ∧ B v e ^ 2 = 1 ∧
      (Sg.sign e = .pos ↔ B u e + B v e = 0))

/-- Definitional unfolding of `SignedGraph.IsSignedIncidence`. -/
theorem isSignedIncidence_def [Ring K] (Sg : SignedGraph α β) (B : Matrix α β K) :
    Sg.IsSignedIncidence B ↔
      (∀ e ∉ E(Sg.graph), ∀ u, B u e = 0) ∧
        (∀ e ∈ E(Sg.graph), ∃ u v, u ≠ v ∧ Sg.graph.IsLink e u v ∧
          (∀ w, w ≠ u → w ≠ v → B w e = 0) ∧
          B u e ^ 2 = 1 ∧ B v e ^ 2 = 1 ∧
          (Sg.sign e = .pos ↔ B u e + B v e = 0)) :=
  Iff.rfl

/-- Symmetry-invariant link form of `SignedGraph.IsSignedIncidence` at any linked pair `x, y`. -/
theorem IsSignedIncidence.of_isLink [Ring K] {Sg : SignedGraph α β} {B : Matrix α β K}
    (hB : Sg.IsSignedIncidence B) {e : β} {x y : α} (hxy : Sg.graph.IsLink e x y) :
    x ≠ y ∧ (∀ w, w ≠ x → w ≠ y → B w e = 0) ∧
      B x e ^ 2 = 1 ∧ B y e ^ 2 = 1 ∧ (Sg.sign e = .pos ↔ B x e + B y e = 0) := by
  obtain ⟨u, v, huv_ne, huv, hzero, hu2, hv2, hsign⟩ := hB.2 e hxy.edge_mem
  rcases hxy.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨huv_ne, hzero, hu2, hv2, hsign⟩
  · exact ⟨huv_ne.symm, fun w hwv hwu ↦ hzero w hwu hwv, hv2, hu2,
      hsign.trans (by rw [add_comm])⟩

/-- Canonical signed incidence matrix `B ∈ K^{α × β}` of `Sg` with respect to an edge orientation
`tail head : β → α`, assigning `-1` at `tail e`, `+1` (if `Sg.sign e = .pos`) or `-1` (if
`Sg.sign e = .neg`) at `head e` for actual edges `e ∈ E(Sg.graph)`, and `0` elsewhere. -/
noncomputable def incidenceMatrix (Sg : SignedGraph α β) (K : Type*) [Ring K]
    [DecidableEq α] (tail head : β → α) : Matrix α β K :=
  Matrix.of fun u e ↦
    E(Sg.graph).indicator (fun e ↦
      (if u = head e then (if Sg.sign e = .pos then 1 else -1) else 0) -
        (if u = tail e then 1 else 0)) e

/-- Definitional unfolding of `SignedGraph.incidenceMatrix`. -/
theorem incidenceMatrix_def (Sg : SignedGraph α β) (K : Type*) [Ring K]
    [DecidableEq α] (tail head : β → α) :
    Sg.incidenceMatrix K tail head =
      Matrix.of fun u e ↦
        E(Sg.graph).indicator (fun e ↦
          (if u = head e then (if Sg.sign e = .pos then 1 else -1) else 0) -
            (if u = tail e then 1 else 0)) e :=
  rfl

/-- Entrywise evaluation of `SignedGraph.incidenceMatrix`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (Sg : SignedGraph α β) (K : Type*) [Ring K]
    [DecidableEq α] (tail head : β → α) (u : α) (e : β) :
    Sg.incidenceMatrix K tail head u e =
      E(Sg.graph).indicator (fun e ↦
        (if u = head e then (if Sg.sign e = .pos then 1 else -1) else 0) -
          (if u = tail e then 1 else 0)) e :=
  rfl

/-- Entrywise evaluation of `SignedGraph.incidenceMatrix` on an actual edge `e ∈ E(Sg.graph)`. -/
theorem incidenceMatrix_apply_of_mem (Sg : SignedGraph α β) (K : Type*) [Ring K]
    [DecidableEq α] (tail head : β → α) (u : α) {e : β} (he : e ∈ E(Sg.graph)) :
    Sg.incidenceMatrix K tail head u e =
      (if u = head e then (if Sg.sign e = .pos then 1 else -1) else 0) -
        (if u = tail e then 1 else 0) := by
  simp [incidenceMatrix_apply, he]

/-- Entrywise evaluation of `SignedGraph.incidenceMatrix` on a non-edge `e ∉ E(Sg.graph)`. -/
theorem incidenceMatrix_apply_of_notMem (Sg : SignedGraph α β) (K : Type*) [Ring K]
    [DecidableEq α] (tail head : β → α) (u : α) {e : β} (he : e ∉ E(Sg.graph)) :
    Sg.incidenceMatrix K tail head u e = 0 := by
  simp [incidenceMatrix_apply, he]

/-- For a loopless signed multigraph `Sg` and any valid edge orientation `tail, head`,
`Sg.incidenceMatrix K tail head` is a signed incidence matrix of `Sg` over any characteristic-zero
ring `K`. -/
theorem isSignedIncidence_incidenceMatrix (Sg : SignedGraph α β) (K : Type*) [Ring K]
    [CharZero K] [DecidableEq α] [Sg.graph.Loopless] {tail head : β → α}
    (hlink : ∀ e ∈ E(Sg.graph), Sg.graph.IsLink e (tail e) (head e)) :
    Sg.IsSignedIncidence (Sg.incidenceMatrix K tail head) := by
  refine ⟨fun e he u ↦ Sg.incidenceMatrix_apply_of_notMem K tail head u he, fun e he ↦ ?_⟩
  have hte : Sg.graph.IsLink e (tail e) (head e) := hlink e he
  have hne : tail e ≠ head e := hte.ne
  refine ⟨tail e, head e, hne, hte, fun w hwt hwh ↦ ?_, ?_, ?_, ?_⟩
  · simp [incidenceMatrix_apply, he, hwt, hwh]
  · simp [incidenceMatrix_apply, he, hne]
  · simp only [incidenceMatrix_apply_of_mem Sg K tail head (head e) he, ↓reduceIte, hne.symm,
      sub_zero]
    cases Sg.sign e <;> norm_num
  · simp only [incidenceMatrix_apply_of_mem Sg K tail head (tail e) he, hne, ↓reduceIte,
      zero_sub, incidenceMatrix_apply_of_mem Sg K tail head (head e) he, hne.symm, sub_zero]
    cases hs : Sg.sign e
    · simp
    · simp only [Graph.Sign.neg_ne_pos, ↓reduceIte, false_iff]
      intro hzero
      have htwo : (2 : K) = 0 := by
        calc
          (2 : K) = -(-1 + -1) := by norm_num
          _ = -0 := by rw [hzero]
          _ = 0 := neg_zero
      exact two_ne_zero htwo

/-- Every loopless signed multigraph admits a signed incidence matrix over any field `K` of
characteristic zero. -/
theorem exists_isSignedIncidence (Sg : SignedGraph α β) (K : Type*) [Field K] [CharZero K]
    [Sg.graph.Loopless] : ∃ B : Matrix α β K, Sg.IsSignedIncidence B := by
  classical
  by_cases hα : Nonempty α
  · obtain ⟨u₀⟩ := hα
    let tail : β → α := fun e ↦
      if he : e ∈ E(Sg.graph) then (Sg.graph.exists_isLink_of_mem_edgeSet he).choose else u₀
    let head : β → α := fun e ↦
      if he : e ∈ E(Sg.graph) then (Sg.graph.exists_isLink_of_mem_edgeSet he).choose_spec.choose
      else u₀
    refine ⟨Sg.incidenceMatrix K tail head, Sg.isSignedIncidence_incidenceMatrix K ?_⟩
    intro e he
    simp only [tail, head]
    split_ifs
    exact (Sg.graph.exists_isLink_of_mem_edgeSet he).choose_spec.choose_spec
  · refine ⟨0, fun _ _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨u, _, huv⟩ := Sg.graph.exists_isLink_of_mem_edgeSet he
    exact (hα ⟨u⟩).elim

end IncidenceMatrix

/-! ### Balance, Balanced Connected Components, and Switching Potentials -/

section Balance

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {C : Set β}

/-- A connected component `c` of `Sg.graph` is balanced if every circle `C` of `Sg.graph` whose
vertices lie in `V(c.1)` contains an even number of negative edges. -/
def IsBalancedComponent (Sg : SignedGraph α β) (c : Sg.graph.ConnectedComponent) : Prop :=
  ∀ C, Sg.graph.IsCircle C → Sg.graph.circleVertexSet C ⊆ V(c.val) →
    Even (C ∩ Sg.negEdgeSet).ncard

/-- Definitional unfolding of `SignedGraph.IsBalancedComponent`. -/
theorem isBalancedComponent_def (Sg : SignedGraph α β) (c : Sg.graph.ConnectedComponent) :
    Sg.IsBalancedComponent c ↔
      ∀ C, Sg.graph.IsCircle C → Sg.graph.circleVertexSet C ⊆ V(c.val) →
        Even (C ∩ Sg.negEdgeSet).ncard :=
  Iff.rfl

/-- The number of balanced connected components of `Sg`. -/
noncomputable def balancedComponentCount (Sg : SignedGraph α β) : ℕ :=
  Nat.card {c : Sg.graph.ConnectedComponent // Sg.IsBalancedComponent c}

/-- Definitional unfolding of `SignedGraph.balancedComponentCount`. -/
theorem balancedComponentCount_def (Sg : SignedGraph α β) :
    Sg.balancedComponentCount =
      Nat.card {c : Sg.graph.ConnectedComponent // Sg.IsBalancedComponent c} :=
  rfl

/-- When the subtype of balanced components carries a `Fintype` instance,
`Sg.balancedComponentCount` equals `Fintype.card`. -/
theorem balancedComponentCount_eq_fintype_card (Sg : SignedGraph α β)
    [Fintype {c : Sg.graph.ConnectedComponent // Sg.IsBalancedComponent c}] :
    Sg.balancedComponentCount =
      Fintype.card {c : Sg.graph.ConnectedComponent // Sg.IsBalancedComponent c} :=
  Nat.card_eq_fintype_card

private theorem circleVertexSet_subset_component_of_mem_circle {C : Set β}
    (hC : Sg.graph.IsCircle C) {u : α} (hu : u ∈ Sg.graph.circleVertexSet C) :
    Sg.graph.circleVertexSet C ⊆
      V((Sg.graph.connectedComponentOf u
          (Sg.graph.circleVertexSet_subset_vertexSet C hu)).val) := by
  obtain ⟨w, _, c, hc, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
  have hsup : Sg.graph.circleVertexSet {f | f ∈ c.edges} = {x | x ∈ c.support} :=
    Graph.circleVertexSet_eq_support_of_isCycle hc rfl
  have huc : u ∈ c.support := by simpa [hsup] using hu
  have hwV : w ∈ V(Sg.graph) := by
    have hpos : 0 < c.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
    exact c.support_subset_vertexSet_of_pos hpos w c.start_mem_support
  have hwu : Sg.graph.Reachable w u :=
    (c.reachable_walkGraph_of_mem_support c.start_mem_support huc).mono (c.walkGraph_le hwV)
  intro x hx
  have hxc : x ∈ c.support := by simpa [hsup] using hx
  have hwx : Sg.graph.Reachable w x :=
    (c.reachable_walkGraph_of_mem_support c.start_mem_support hxc).mono (c.walkGraph_le hwV)
  exact (Graph.mem_vertexSet_connectedComponentOf_iff _).mpr (hwu.symm.trans hwx)

/-- A signed multigraph is balanced if and only if every connected component of `Sg.graph` is
balanced. -/
theorem isBalanced_iff_forall_isBalancedComponent (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔ ∀ c : Sg.graph.ConnectedComponent, Sg.IsBalancedComponent c := by
  refine ⟨fun hbal _ C hC _ ↦ (hbal C hC).2, fun hall C hC ↦ ?_⟩
  obtain ⟨e, heC⟩ := hC.nonempty
  obtain ⟨u, _, huv⟩ := Sg.graph.exists_isLink_of_mem_edgeSet (hC.subset_edgeSet heC)
  have hu : u ∈ Sg.graph.circleVertexSet C := ⟨e, heC, huv.inc_left⟩
  exact ⟨hC, hall (Sg.graph.connectedComponentOf u huv.left_mem) C hC
    (circleVertexSet_subset_component_of_mem_circle hC hu)⟩

private def componentSignedGraph (Sg : SignedGraph α β) (c : Sg.graph.ConnectedComponent) :
    SignedGraph α β :=
  ⟨c.val, Sg.sign⟩

private theorem isBalancedComponent_iff_componentSignedGraph_isBalanced
    (Sg : SignedGraph α β) (c : Sg.graph.ConnectedComponent) :
    Sg.IsBalancedComponent c ↔ (Sg.componentSignedGraph c).IsBalanced := by
  constructor
  · intro hc C hcC
    have hC : Sg.graph.IsCircle C := hcC.mono c.property.le
    have hsubV : Sg.graph.circleVertexSet C ⊆ V(c.val) := by
      rintro x ⟨e, heC, y, hxy⟩
      obtain ⟨u, v, huv⟩ := c.val.exists_isLink_of_mem_edgeSet (hcC.subset_edgeSet heC)
      rcases Sg.graph.eq_or_eq_of_isLink_of_isLink hxy (huv.mono c.property.le) with rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
    have hneg_eq : C ∩ (Sg.componentSignedGraph c).negEdgeSet = C ∩ Sg.negEdgeSet := by
      ext e
      simp only [componentSignedGraph, mem_inter_iff, mem_negEdgeSet_iff]
      exact ⟨fun ⟨heC, _, hs⟩ ↦ ⟨heC, hC.subset_edgeSet heC, hs⟩,
        fun ⟨heC, _, hs⟩ ↦ ⟨heC, hcC.subset_edgeSet heC, hs⟩⟩
    exact ⟨hcC, by rw [hneg_eq]; exact hc C hC hsubV⟩
  · intro hbal C hC hsubV
    have hsubE : C ⊆ E(c.val) := by
      intro e heC
      obtain ⟨x, y, hxy⟩ := Sg.graph.exists_isLink_of_mem_edgeSet (hC.subset_edgeSet heC)
      have hxV : x ∈ V(c.val) := hsubV ⟨e, heC, hxy.inc_left⟩
      exact c.property.isClosedSubgraph.closed hxy.inc_left hxV
    have hcC : c.val.IsCircle C := hC.of_subset_edgeSet c.property.le hsubE
    have hneg_eq : C ∩ (Sg.componentSignedGraph c).negEdgeSet = C ∩ Sg.negEdgeSet := by
      ext e
      simp only [componentSignedGraph, mem_inter_iff, mem_negEdgeSet_iff]
      exact ⟨fun ⟨heC, _, hs⟩ ↦ ⟨heC, hC.subset_edgeSet heC, hs⟩,
        fun ⟨heC, _, hs⟩ ↦ ⟨heC, hsubE heC, hs⟩⟩
    rw [← hneg_eq]
    exact (hbal C hcC).2

private def signIsNeg : Graph.Sign → Bool
  | .pos => false
  | .neg => true

private theorem bne_assoc (a b c : Bool) : bne (bne a b) c = bne a (bne b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bne_comm (a b : Bool) : bne a b = bne b a := by
  cases a <;> cases b <;> rfl

private theorem bne_self (a : Bool) : bne a a = false := by
  cases a <;> rfl

private theorem false_bne (a : Bool) : bne false a = a := by
  cases a <;> rfl

private theorem bne_false (a : Bool) : bne a false = a := by
  cases a <;> rfl

private theorem bne_eq_false_iff (a b : Bool) : bne a b = false ↔ a = b := by
  cases a <;> cases b <;> simp

private def walkParity (Sg : SignedGraph α β) : ∀ {u v : α}, Sg.graph.Walk u v → Bool
  | _, _, .nil => false
  | _, _, .cons e _ p => bne (signIsNeg (Sg.sign e)) (walkParity Sg p)

private theorem walkParity_append (Sg : SignedGraph α β) {u v w : α}
    (p : Sg.graph.Walk u v) (q : Sg.graph.Walk v w) :
    walkParity Sg (p.append q) = bne (walkParity Sg p) (walkParity Sg q) := by
  induction p with
  | nil => simp [walkParity]
  | cons e h p ih => simp [walkParity, ih]

private theorem walkParity_toWalk (Sg : SignedGraph α β) {x y : α} {e : β}
    (h : Sg.graph.IsLink e x y) :
    walkParity Sg h.toWalk = signIsNeg (Sg.sign e) := by
  rw [Graph.IsLink.toWalk_eq_cons, walkParity, walkParity, bne_false]

private theorem walkParity_reverse (Sg : SignedGraph α β) {x y : α} (p : Sg.graph.Walk x y) :
    walkParity Sg p.reverse = walkParity Sg p := by
  induction p with
  | nil => simp [walkParity]
  | cons e h p ih =>
    rw [Graph.Walk.reverse_cons, walkParity_append, ih, walkParity_toWalk, walkParity, bne_comm]

private theorem walkParity_eq_false_iff_even_of_isTrail (Sg : SignedGraph α β)
    {u v : α} {p : Sg.graph.Walk u v} (hp : p.IsTrail) :
    walkParity Sg p = false ↔ Even ({e | e ∈ p.edges} ∩ Sg.negEdgeSet).ncard := by
  induction p with
  | @nil u =>
    have hempty : ({e | e ∈ (Graph.Walk.nil : Sg.graph.Walk u u).edges} ∩ Sg.negEdgeSet) = ∅ := by
      ext e; simp
    rw [hempty]
    simp [walkParity]
  | @cons x y z e h q ih =>
    obtain ⟨hq, heq⟩ := (Graph.Walk.isTrail_cons e h q).mp hp
    cases hs : Sg.sign e
    · have hset : {f | f ∈ (Graph.Walk.cons e h q).edges} ∩ Sg.negEdgeSet =
          {f | f ∈ q.edges} ∩ Sg.negEdgeSet := by
        ext f
        simp only [Graph.Walk.edges_cons, List.mem_cons, mem_inter_iff, mem_ofPred_eq,
          mem_negEdgeSet_iff]
        refine ⟨?_, fun hf ↦ ⟨Or.inr hf.1, hf.2⟩⟩
        rintro ⟨rfl | hfq, hfE, hfn⟩
        · exact absurd (hs.symm.trans hfn) Graph.Sign.pos_ne_neg
        · exact ⟨hfq, hfE, hfn⟩
      rw [hset, ← ih hq]
      simp [walkParity, hs, signIsNeg]
    · have hset : {f | f ∈ (Graph.Walk.cons e h q).edges} ∩ Sg.negEdgeSet =
          insert e ({f | f ∈ q.edges} ∩ Sg.negEdgeSet) := by
        ext f
        simp only [Graph.Walk.edges_cons, List.mem_cons, mem_inter_iff, mem_ofPred_eq,
          mem_negEdgeSet_iff, mem_insert_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | hfq, hfE, hfn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hfq, hfE, hfn⟩
        · rintro (rfl | ⟨hfq, hfE, hfn⟩)
          · exact ⟨Or.inl rfl, h.edge_mem, hs⟩
          · exact ⟨Or.inr hfq, hfE, hfn⟩
      have hfin : ({f | f ∈ q.edges} ∩ Sg.negEdgeSet).Finite :=
        q.edges.finite_toSet.inter_of_left _
      have he_not : e ∉ {f | f ∈ q.edges} ∩ Sg.negEdgeSet := fun hm ↦ heq hm.1
      rw [hset, Set.ncard_insert_of_notMem he_not hfin, Nat.even_add_one, ← ih hq]
      simp only [walkParity, hs, signIsNeg]
      cases walkParity Sg q <;> simp

private theorem walkParity_closed_eq_false_of_isBalanced {Sg : SignedGraph α β}
    (hbal : Sg.IsBalanced) :
    ∀ {n : ℕ} {u : α} (w : Sg.graph.Walk u u), w.length = n → walkParity Sg w = false := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen
    cases w with
    | nil => rfl
    | @cons _ v _ e h p =>
      have hp_lt : p.length < n := by simp only [Graph.Walk.length_cons] at hlen; omega
      have hbypass : ∀ {a b : α} (r : Sg.graph.Walk a b),
          r.length ≤ p.length → walkParity Sg r.bypass = walkParity Sg r := by
        intro a b r hr
        induction r with
        | nil => simp
        | @cons a₁ b₁ c₁ e₁ h₁ r₁ ih₁ =>
          have hr₁ : r₁.length ≤ p.length := by
            simp only [Graph.Walk.length_cons] at hr; omega
          rw [Graph.Walk.bypass_cons]
          split_ifs with ha₁
          · let q := r₁.bypass
            let cyc : Sg.graph.Walk a₁ a₁ := Graph.Walk.cons e₁ h₁ (q.takeUntil a₁ ha₁)
            have hcyc_len : cyc.length < n := by
              have h1 : (q.takeUntil a₁ ha₁).length ≤ q.length :=
                q.length_takeUntil_le_length ha₁
              have h2 : q.length ≤ r₁.length := r₁.length_bypass_le_length
              have h3 : cyc.length = (q.takeUntil a₁ ha₁).length + 1 :=
                Graph.Walk.length_cons e₁ h₁ (q.takeUntil a₁ ha₁)
              have h4 : (Graph.Walk.cons e₁ h₁ r₁).length = r₁.length + 1 :=
                Graph.Walk.length_cons e₁ h₁ r₁
              omega
            have hcyc_par : walkParity Sg cyc = false := ih cyc.length hcyc_len cyc rfl
            have hq_eq : q = (q.takeUntil a₁ ha₁).append (q.dropUntil a₁ ha₁) :=
              (q.takeUntil_append_dropUntil ha₁).symm
            have hq_par : walkParity Sg q =
                bne (walkParity Sg (q.takeUntil a₁ ha₁)) (walkParity Sg (q.dropUntil a₁ ha₁)) := by
              conv_lhs => rw [hq_eq]
              exact walkParity_append Sg _ _
            have hcyc_def : walkParity Sg cyc =
                bne (signIsNeg (Sg.sign e₁)) (walkParity Sg (q.takeUntil a₁ ha₁)) := rfl
            simp only [walkParity]
            rw [← ih₁ hr₁]
            symm
            change bne (signIsNeg (Sg.sign e₁)) (walkParity Sg q) =
              walkParity Sg (q.dropUntil a₁ ha₁)
            rw [hq_par, ← bne_assoc, ← hcyc_def, hcyc_par, false_bne]
          · simp only [walkParity, ih₁ hr₁]
      let p' : Sg.graph.Walk v u := p.bypass
      have hp'_par : walkParity Sg p' = walkParity Sg p := hbypass p le_rfl
      have hw_par : walkParity Sg (Graph.Walk.cons e h p) =
          bne (signIsNeg (Sg.sign e)) (walkParity Sg p') := by
        simp [walkParity, hp'_par]
      rw [hw_par]
      by_cases hep' : e ∈ p'.edges
      · have hp'_eq : p' = h.symm.toWalk :=
          p.bypass_isPath.eq_toWalk_of_isLink_mem_edges h.symm hep'
        rw [hp'_eq, walkParity_toWalk, bne_self]
      · let c : Sg.graph.Walk u u := Graph.Walk.cons e h p'
        have hc : c.IsCycle := (Graph.Walk.cons_isCycle_iff e h p').mpr ⟨p.bypass_isPath, hep'⟩
        have hC : Sg.graph.IsCircle {f | f ∈ c.edges} :=
          Graph.isCircle_iff_exists_isCycle.mpr ⟨u, h.left_mem, c, hc, rfl⟩
        have heven : Even ({f | f ∈ c.edges} ∩ Sg.negEdgeSet).ncard := (hbal _ hC).2
        exact (walkParity_eq_false_iff_even_of_isTrail Sg hc.isTrail).mpr heven

private theorem walk_apply_eq_of_step {K : Type*} [Ring K]
    (Sg : SignedGraph α β) (H : Graph α β) (f : α → K)
    (hstep : ∀ e x y, H.IsLink e x y → if Sg.sign e = .pos then f y = f x else f y = -f x)
    {u v : α} (p : H.Walk u v) :
    f v = (if walkParity ⟨H, Sg.sign⟩ p = false then 1 else -1) * f u := by
  induction p with
  | nil => simp [walkParity]
  | @cons x y z e h q ih =>
    have hxy := hstep e x y h
    rw [ih]
    cases hs : Sg.sign e
    · simp only [hs, ↓reduceIte] at hxy
      simp [walkParity, hs, signIsNeg, hxy]
    · simp only [hs, Graph.Sign.neg_ne_pos, ↓reduceIte] at hxy
      simp only [walkParity, hs, signIsNeg, hxy, mul_neg]
      cases walkParity ⟨H, Sg.sign⟩ q <;> simp

private theorem exists_potential_of_connected_isBalanced {K : Type*} [Field K] [CharZero K]
    {Sg : SignedGraph α β} (hconn : Sg.graph.Connected) (hbal : Sg.IsBalanced) :
    ∃ τ : α → K, (∀ u, τ u ^ 2 = 1) ∧
      ∀ e u v, Sg.graph.IsLink e u v → (Sg.sign e = .pos ↔ τ u = τ v) := by
  classical
  obtain ⟨r, hr⟩ := hconn.nonempty
  let walkTo : ∀ u ∈ V(Sg.graph), Sg.graph.Walk r u :=
    fun u hu ↦ Classical.choice (Graph.reachable_def.mp (hconn.reachable hr hu)).2
  let τ : α → K := fun u ↦
    if hu : u ∈ V(Sg.graph) then
      if walkParity Sg (walkTo u hu) = false then 1 else -1
    else 1
  have hτ_walk : ∀ {u : α} (hu : u ∈ V(Sg.graph)) (q : Sg.graph.Walk r u),
      τ u = if walkParity Sg q = false then 1 else -1 := by
    intro u hu q
    have hτu : τ u = if walkParity Sg (walkTo u hu) = false then 1 else -1 := by
      simp [τ, hu]
    rw [hτu]
    have hclosed : walkParity Sg ((walkTo u hu).append q.reverse) = false :=
      walkParity_closed_eq_false_of_isBalanced hbal _ rfl
    rw [walkParity_append, walkParity_reverse, bne_eq_false_iff] at hclosed
    rw [hclosed]
  refine ⟨τ, fun u ↦ ?_, fun e u v huv ↦ ?_⟩
  · simp only [τ]
    split_ifs <;> norm_num
  · have hu : u ∈ V(Sg.graph) := huv.left_mem
    have hv : v ∈ V(Sg.graph) := huv.right_mem
    let p : Sg.graph.Walk r u := walkTo u hu
    rw [hτ_walk hu p, hτ_walk hv (p.append huv.toWalk), walkParity_append, walkParity_toWalk]
    cases hs : Sg.sign e
    · simp [signIsNeg]
    · simp only [signIsNeg, Graph.Sign.neg_ne_pos, false_iff]
      cases walkParity Sg p <;> simp <;> norm_num

/-- **Harary's component balance theorem**: a connected component `c` of `Sg.graph` is balanced
if and only if there exists a `±1`-valued vertex switching potential `τ : α → K` on `V(c.1)`
whose endpoint values agree on positive edges and disagree on negative edges. -/
theorem isBalancedComponent_iff_exists_potential {K : Type*} [Field K] [CharZero K]
    (Sg : SignedGraph α β) (c : Sg.graph.ConnectedComponent) :
    Sg.IsBalancedComponent c ↔
      ∃ τ : α → K, (∀ u ∈ V(c.val), τ u ^ 2 = 1) ∧
        ∀ e u v, Sg.graph.IsLink e u v → u ∈ V(c.val) → (Sg.sign e = .pos ↔ τ u = τ v) := by
  constructor
  · intro hc
    have hbal_c : (Sg.componentSignedGraph c).IsBalanced :=
      (Sg.isBalancedComponent_iff_componentSignedGraph_isBalanced c).mp hc
    obtain ⟨τ, hτ2, hτlink⟩ :=
      exists_potential_of_connected_isBalanced (K := K) c.property.connected hbal_c
    refine ⟨τ, fun u _ ↦ hτ2 u, fun e u v huv hu ↦ ?_⟩
    exact hτlink e u v ((c.property.isClosedSubgraph.isLink_congr hu).mpr huv)
  · rintro ⟨τ, hτ2, hτlink⟩
    rw [Sg.isBalancedComponent_iff_componentSignedGraph_isBalanced c]
    intro C hcC
    obtain ⟨w, hw, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hcC
    have hstep : ∀ e x y, c.val.IsLink e x y →
        if (Sg.componentSignedGraph c).sign e = .pos then τ y = τ x else τ y = -τ x := by
      intro e x y hxy
      have hxyG : Sg.graph.IsLink e x y := hxy.mono c.property.le
      have hx : x ∈ V(c.val) := hxy.left_mem
      have hy : y ∈ V(c.val) := hxy.right_mem
      have hiff := hτlink e x y hxyG hx
      cases hs : Sg.sign e
      · simp only [componentSignedGraph, hs, ↓reduceIte]
        exact (hiff.mp hs).symm
      · simp only [componentSignedGraph, hs, Graph.Sign.neg_ne_pos, ↓reduceIte]
        have hne : τ x ≠ τ y := fun heq ↦ Graph.Sign.neg_ne_pos (hs.symm.trans (hiff.mpr heq))
        have hdiff : (τ y - τ x) * (τ y + τ x) = 0 := by
          calc
            (τ y - τ x) * (τ y + τ x) = τ y ^ 2 - τ x ^ 2 := by ring
            _ = 1 - 1 := by rw [hτ2 y hy, hτ2 x hx]
            _ = 0 := sub_self 1
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · exact (hne (sub_eq_zero.mp h1).symm).elim
        · exact eq_neg_of_add_eq_zero_left h2
    have hp_val : τ w =
        (if walkParity (Sg.componentSignedGraph c) p = false then 1 else -1) * τ w :=
      walk_apply_eq_of_step (Sg.componentSignedGraph c) c.val τ hstep p
    have hpar : walkParity (Sg.componentSignedGraph c) p = false := by
      by_contra htrue
      have hpar_t : walkParity (Sg.componentSignedGraph c) p = true := by
        cases hq : walkParity (Sg.componentSignedGraph c) p <;> simp_all
      rw [hpar_t] at hp_val
      simp only [Bool.true_eq_false, ↓reduceIte, neg_mul, one_mul] at hp_val
      have htwo : (2 : K) * τ w = 0 := by
        calc
          (2 : K) * τ w = τ w + τ w := two_mul (τ w)
          _ = -τ w + τ w := by rw [← hp_val]
          _ = 0 := neg_add_cancel (τ w)
      rcases mul_eq_zero.mp htwo with h2 | hw0
      · exact two_ne_zero h2
      · have hw1 := hτ2 w hw
        rw [hw0] at hw1
        norm_num at hw1
    exact ⟨hcC,
      (walkParity_eq_false_iff_even_of_isTrail (Sg.componentSignedGraph c) hp.isTrail).mp hpar⟩

/-- **Harary's global balance theorem**: a signed multigraph `Sg` is balanced if and only if
there exists a `±1`-valued vertex switching potential `τ : α → K` whose endpoint values agree on
positive edges and disagree on negative edges. -/
theorem isBalanced_iff_exists_potential {K : Type*} [Field K] [CharZero K]
    (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔
      ∃ τ : α → K, (∀ u, τ u ^ 2 = 1) ∧
        ∀ e u v, Sg.graph.IsLink e u v → (Sg.sign e = .pos ↔ τ u = τ v) := by
  classical
  constructor
  · intro hbal
    have hall : ∀ c : Sg.graph.ConnectedComponent,
        ∃ τ : α → K, (∀ u ∈ V(c.val), τ u ^ 2 = 1) ∧
          ∀ e u v, Sg.graph.IsLink e u v → u ∈ V(c.val) → (Sg.sign e = .pos ↔ τ u = τ v) :=
      fun c ↦ (Sg.isBalancedComponent_iff_exists_potential c).mp
        ((Sg.isBalanced_iff_forall_isBalancedComponent).mp hbal c)
    let τ : α → K := fun u ↦
      if hu : u ∈ V(Sg.graph) then
        (hall (Sg.graph.connectedComponentOf u hu)).choose u
      else 1
    refine ⟨τ, fun u ↦ ?_, fun e u v huv ↦ ?_⟩
    · simp only [τ]
      split_ifs with hu
      · exact (hall (Sg.graph.connectedComponentOf u hu)).choose_spec.1 u
          (Graph.mem_vertexSet_connectedComponentOf_self hu)
      · norm_num
    · have hu : u ∈ V(Sg.graph) := huv.left_mem
      have hv : v ∈ V(Sg.graph) := huv.right_mem
      let c := Sg.graph.connectedComponentOf u hu
      have hcv : Sg.graph.connectedComponentOf v hv = c :=
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff hv hu).mpr huv.reachable.symm
      have hτu : τ u = (hall c).choose u := by simp [τ, hu, c]
      have hτv' : τ v = (hall (Sg.graph.connectedComponentOf v hv)).choose v := by simp [τ, hv]
      have hchoose : (hall (Sg.graph.connectedComponentOf v hv)).choose = (hall c).choose := by
        rw [hcv]
      rw [hτu, hτv', hchoose]
      exact (hall c).choose_spec.2 e u v huv (Graph.mem_vertexSet_connectedComponentOf_self hu)
  · rintro ⟨τ, hτ2, hτlink⟩
    rw [Sg.isBalanced_iff_forall_isBalancedComponent]
    intro c
    exact (Sg.isBalancedComponent_iff_exists_potential c).mpr
      ⟨τ, fun u _ ↦ hτ2 u, fun e u v huv _ ↦ hτlink e u v huv⟩

/-- When `V(Sg.graph)` is finite, the number of balanced connected components is at most the
total number of connected components of `Sg.graph`. -/
theorem balancedComponentCount_le_componentCount (Sg : SignedGraph α β) [Finite V(Sg.graph)] :
    Sg.balancedComponentCount ≤ Sg.graph.componentCount := by
  rw [balancedComponentCount_def, Graph.componentCount_def]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- When `Sg` is balanced, `Sg.balancedComponentCount` equals `Sg.graph.componentCount`. -/
theorem balancedComponentCount_eq_componentCount_of_isBalanced
    (hbal : Sg.IsBalanced) :
    Sg.balancedComponentCount = Sg.graph.componentCount := by
  rw [balancedComponentCount_def, Graph.componentCount_def]
  exact Nat.card_congr
    (Equiv.subtypeUnivEquiv ((Sg.isBalanced_iff_forall_isBalancedComponent).mp hbal))

end Balance

/-! ### Half-Edge Incidence and Half-Edge-Free Balanced Components -/

section HalfEdgeDefs

variable {α : Type u} {β : Type v} {γ : Type w} {K : Type*}

/-- A matrix `B_right : Matrix α γ K` represents half-edges attached via `attach : γ → α` if
every column `h : γ` is nonzero at `attach h` and vanishes at all other vertices. -/
def IsHalfEdgeIncidence [Ring K] (attach : γ → α) (B_right : Matrix α γ K) : Prop :=
  ∀ h : γ, B_right (attach h) h ≠ 0 ∧ ∀ w : α, w ≠ attach h → B_right w h = 0

/-- Definitional unfolding of `SignedGraph.IsHalfEdgeIncidence`. -/
theorem isHalfEdgeIncidence_def [Ring K] (attach : γ → α) (B_right : Matrix α γ K) :
    IsHalfEdgeIncidence attach B_right ↔
      ∀ h : γ, B_right (attach h) h ≠ 0 ∧ ∀ w : α, w ≠ attach h → B_right w h = 0 :=
  Iff.rfl

/-- A matrix `B : Matrix α (β ⊕ γ) K` is a signed half-edge incidence matrix of `Sg` with
attachment map `attach : γ → α` if its left columns form a signed incidence matrix of `Sg` and
its right columns satisfy `SignedGraph.IsHalfEdgeIncidence attach`. -/
def IsSignedHalfIncidence [Ring K] (Sg : SignedGraph α β) (attach : γ → α)
    (B : Matrix α (β ⊕ γ) K) : Prop :=
  Sg.IsSignedIncidence B.toCols₁ ∧ IsHalfEdgeIncidence attach B.toCols₂

/-- Definitional unfolding of `SignedGraph.IsSignedHalfIncidence`. -/
theorem isSignedHalfIncidence_def [Ring K] (Sg : SignedGraph α β) (attach : γ → α)
    (B : Matrix α (β ⊕ γ) K) :
    Sg.IsSignedHalfIncidence attach B ↔
      Sg.IsSignedIncidence B.toCols₁ ∧ IsHalfEdgeIncidence attach B.toCols₂ :=
  Iff.rfl

/-- Column-block characterization of `SignedGraph.IsSignedHalfIncidence` for
`Matrix.fromCols B_left B_right`. -/
theorem isSignedHalfIncidence_fromCols_iff [Ring K] (Sg : SignedGraph α β) (attach : γ → α)
    (B_left : Matrix α β K) (B_right : Matrix α γ K) :
    Sg.IsSignedHalfIncidence attach (Matrix.fromCols B_left B_right) ↔
      Sg.IsSignedIncidence B_left ∧ IsHalfEdgeIncidence attach B_right :=
  Iff.rfl

/-- Canonical half-edge incidence matrix `B_right ∈ K^{α × γ}` with entry `1` at `(attach h, h)`
and `0` elsewhere. -/
def halfEdgeMatrix (K : Type*) [Zero K] [One K] [DecidableEq α] (attach : γ → α) :
    Matrix α γ K :=
  Matrix.of fun u h ↦ if u = attach h then 1 else 0

/-- Definitional unfolding of `SignedGraph.halfEdgeMatrix`. -/
theorem halfEdgeMatrix_def (K : Type*) [Zero K] [One K] [DecidableEq α] (attach : γ → α) :
    halfEdgeMatrix K attach = Matrix.of fun u h ↦ if u = attach h then 1 else 0 := rfl

/-- Entrywise evaluation of `SignedGraph.halfEdgeMatrix`. -/
@[simp, grind =]
theorem halfEdgeMatrix_apply (K : Type*) [Zero K] [One K] [DecidableEq α] (attach : γ → α)
    (u : α) (h : γ) :
    halfEdgeMatrix K attach u h = if u = attach h then 1 else 0 := rfl

/-- Over any nontrivial ring `K`, `halfEdgeMatrix K attach` satisfies `IsHalfEdgeIncidence`. -/
theorem isHalfEdgeIncidence_halfEdgeMatrix (K : Type*) [Ring K] [Nontrivial K]
    [DecidableEq α] (attach : γ → α) :
    IsHalfEdgeIncidence attach (halfEdgeMatrix K attach) := by
  intro h
  refine ⟨?_, fun w hw ↦ ?_⟩
  · simp
  · simp [hw]

/-- A connected component `c` of `Sg.graph` is balanced and half-edge-free with respect to
`attach : γ → α` if `c` is balanced and contains no attached vertex `attach h`. -/
def IsBalancedHalfFreeComponent (Sg : SignedGraph α β) (attach : γ → α)
    (c : Sg.graph.ConnectedComponent) : Prop :=
  Sg.IsBalancedComponent c ∧ ∀ h : γ, attach h ∉ V(c.val)

/-- Definitional unfolding of `SignedGraph.IsBalancedHalfFreeComponent`. -/
theorem isBalancedHalfFreeComponent_def (Sg : SignedGraph α β) (attach : γ → α)
    (c : Sg.graph.ConnectedComponent) :
    Sg.IsBalancedHalfFreeComponent attach c ↔
      Sg.IsBalancedComponent c ∧ ∀ h : γ, attach h ∉ V(c.val) :=
  Iff.rfl

/-- The number of balanced, half-edge-free connected components of `Sg`. -/
noncomputable def balancedHalfFreeComponentCount (Sg : SignedGraph α β) (attach : γ → α) : ℕ :=
  Nat.card {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c}

/-- Definitional unfolding of `SignedGraph.balancedHalfFreeComponentCount`. -/
theorem balancedHalfFreeComponentCount_def (Sg : SignedGraph α β) (attach : γ → α) :
    Sg.balancedHalfFreeComponentCount attach =
      Nat.card {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} :=
  rfl

/-- When the subtype of balanced half-edge-free components carries a `Fintype` instance,
`Sg.balancedHalfFreeComponentCount attach` equals `Fintype.card`. -/
theorem balancedHalfFreeComponentCount_eq_fintype_card (Sg : SignedGraph α β) (attach : γ → α)
    [Fintype {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c}] :
    Sg.balancedHalfFreeComponentCount attach =
      Fintype.card {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} :=
  Nat.card_eq_fintype_card

end HalfEdgeDefs

/-! ### Zaslavsky's Rank Theorem (Half-Edge and Ordinary Signed Multigraphs) -/

section RankTheorems

variable {α : Type u} {β : Type v} {γ : Type w} {K : Type*}

private theorem mulVec_transpose_eq_zero_iff_of_isSignedIncidence [Fintype α]
    [Field K] [CharZero K] {Sg : SignedGraph α β} {B : Matrix α β K}
    (hB : Sg.IsSignedIncidence B) (x : α → K) :
    Bᵀ *ᵥ x = 0 ↔
      ∀ e u v, Sg.graph.IsLink e u v → if Sg.sign e = .pos then x v = x u else x v = -x u := by
  classical
  constructor
  · intro hx e u v huv
    obtain ⟨huv_ne, hzero, hu2, hv2, hsign⟩ := hB.of_isLink huv
    have he0 : ∑ w : α, B w e * x w = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hx e
    have hsum : ∑ w : α, B w e * x w = B u e * x u + B v e * x v := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset α))]
      · exact Finset.sum_pair huv_ne
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hzero w hw.1 hw.2, zero_mul]
    rw [hsum] at he0
    have hbu_ne : B u e ≠ 0 := by
      intro h0
      rw [h0] at hu2
      norm_num at hu2
    have hsq : (B u e - B v e) * (B u e + B v e) = 0 := by
      calc
        (B u e - B v e) * (B u e + B v e) = B u e ^ 2 - B v e ^ 2 := by ring
        _ = 1 - 1 := by rw [hu2, hv2]
        _ = 0 := sub_self 1
    cases hs : Sg.sign e
    · simp only [↓reduceIte]
      have hadd : B u e + B v e = 0 := hsign.mp hs
      have hbv : B v e = -B u e := eq_neg_of_add_eq_zero_right hadd
      rw [hbv] at he0
      have hmul : B u e * (x u - x v) = 0 := by
        calc
          B u e * (x u - x v) = B u e * x u + -B u e * x v := by ring
          _ = 0 := he0
      rcases mul_eq_zero.mp hmul with h0 | hdiff
      · exact (hbu_ne h0).elim
      · exact (sub_eq_zero.mp hdiff).symm
    · simp only [Graph.Sign.neg_ne_pos, ↓reduceIte]
      have hadd_ne : B u e + B v e ≠ 0 :=
        fun hadd ↦ Graph.Sign.neg_ne_pos (hs.symm.trans (hsign.mpr hadd))
      have hbv : B v e = B u e :=
        ((mul_eq_zero.mp hsq).resolve_right hadd_ne |> sub_eq_zero.mp).symm
      rw [hbv] at he0
      have hmul : B u e * (x u + x v) = 0 := by
        calc
          B u e * (x u + x v) = B u e * x u + B u e * x v := by ring
          _ = 0 := he0
      rcases mul_eq_zero.mp hmul with h0 | hsum'
      · exact (hbu_ne h0).elim
      · exact eq_neg_of_add_eq_zero_right hsum'
  · intro hall
    ext e
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases he : e ∈ E(Sg.graph)
    · obtain ⟨u, v, huv⟩ := Sg.graph.exists_isLink_of_mem_edgeSet he
      obtain ⟨huv_ne, hzero, hu2, hv2, hsign⟩ := hB.of_isLink huv
      have hsum : ∑ w : α, B w e * x w = B u e * x u + B v e * x v := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset α))]
        · exact Finset.sum_pair huv_ne
        · intro w _ hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [hzero w hw.1 hw.2, zero_mul]
      rw [hsum]
      have hlink_x := hall e u v huv
      have hsq : (B u e - B v e) * (B u e + B v e) = 0 := by
        calc
          (B u e - B v e) * (B u e + B v e) = B u e ^ 2 - B v e ^ 2 := by ring
          _ = 1 - 1 := by rw [hu2, hv2]
          _ = 0 := sub_self 1
      cases hs : Sg.sign e
      · simp only [hs, ↓reduceIte] at hlink_x
        have hbv : B v e = -B u e := eq_neg_of_add_eq_zero_right (hsign.mp hs)
        rw [hbv, hlink_x]
        ring
      · simp only [hs, Graph.Sign.neg_ne_pos, ↓reduceIte] at hlink_x
        have hadd_ne : B u e + B v e ≠ 0 :=
          fun hadd ↦ Graph.Sign.neg_ne_pos (hs.symm.trans (hsign.mpr hadd))
        have hbv : B v e = B u e :=
          ((mul_eq_zero.mp hsq).resolve_right hadd_ne |> sub_eq_zero.mp).symm
        rw [hbv, hlink_x]
        ring
    · exact Finset.sum_eq_zero fun w _ ↦ by rw [hB.1 e he w, zero_mul]

private theorem mulVec_transpose_eq_zero_iff_of_isSignedHalfIncidence [Fintype α]
    [Field K] [CharZero K] {Sg : SignedGraph α β} {attach : γ → α}
    {B : Matrix α (β ⊕ γ) K} (hB : Sg.IsSignedHalfIncidence attach B) (x : α → K) :
    Bᵀ *ᵥ x = 0 ↔
      (∀ e u v, Sg.graph.IsLink e u v → if Sg.sign e = .pos then x v = x u else x v = -x u) ∧
        (∀ h : γ, x (attach h) = 0) := by
  have hcol : B = Matrix.fromCols B.toCols₁ B.toCols₂ := (Matrix.fromCols_toCols B).symm
  rw [hcol, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hleft : B.toCols₁ᵀ *ᵥ x = 0 := by
      ext e
      simpa using congrFun h (Sum.inl e)
    have hright : B.toCols₂ᵀ *ᵥ x = 0 := by
      ext g
      simpa using congrFun h (Sum.inr g)
    refine ⟨(mulVec_transpose_eq_zero_iff_of_isSignedIncidence hB.1 x).mp hleft, fun g ↦ ?_⟩
    have hg0 : ∑ w : α, B.toCols₂ w g * x w = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hright g
    rw [Finset.sum_eq_single (attach g) (fun w _ hw ↦ by rw [(hB.2 g).2 w hw, zero_mul])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at hg0
    exact (mul_eq_zero.mp hg0).resolve_left (hB.2 g).1
  · ext (e | g)
    · simp only [Sum.elim_inl, Pi.zero_apply]
      exact congrFun ((mulVec_transpose_eq_zero_iff_of_isSignedIncidence hB.1 x).mpr h1) e
    · simp only [Sum.elim_inr, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (attach g) (fun w _ hw ↦ by rw [(hB.2 g).2 w hw, zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim), h2 g, mul_zero]

private theorem eq_zero_on_component_of_not_isBalanced [Field K] [CharZero K]
    {Sg : SignedGraph α β} {c : Sg.graph.ConnectedComponent} {x : α → K}
    (hx : ∀ e u v, Sg.graph.IsLink e u v → if Sg.sign e = .pos then x v = x u else x v = -x u)
    (hnb : ¬ Sg.IsBalancedComponent c) {u : α} (hu : u ∈ V(c.val)) :
    x u = 0 := by
  by_contra hxu
  have hstep : ∀ e a b, c.val.IsLink e a b →
      if (Sg.componentSignedGraph c).sign e = .pos then x b = x a else x b = -x a :=
    fun e a b hab ↦ hx e a b (hab.mono c.property.le)
  have hbal : Sg.IsBalancedComponent c := by
    rw [Sg.isBalancedComponent_iff_exists_potential (K := K) c]
    refine ⟨fun v ↦ x v * (x u)⁻¹, fun v hv ↦ ?_, fun e a b hab ha ↦ ?_⟩
    · dsimp only
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (c.property.connected.reachable hu hv)
      have hxv := walk_apply_eq_of_step (Sg.componentSignedGraph c) c.val x hstep p
      rw [hxv, mul_assoc, mul_inv_cancel₀ hxu, mul_one]
      split_ifs <;> norm_num
    · dsimp only
      have hb : b ∈ V(c.val) := (c.property.isClosedSubgraph.mem_iff_of_isLink hab).mp ha
      obtain ⟨_, ⟨pa⟩⟩ := Graph.reachable_def.mp (c.property.connected.reachable hu ha)
      have hxa := walk_apply_eq_of_step (Sg.componentSignedGraph c) c.val x hstep pa
      have hxa_ne : x a ≠ 0 := by
        rw [hxa]
        refine mul_ne_zero ?_ hxu
        split_ifs <;> norm_num
      have hab_x := hx e a b hab
      cases hs : Sg.sign e
      · simp only [hs, ↓reduceIte] at hab_x
        simp [hab_x]
      · simp only [hs, Graph.Sign.neg_ne_pos, ↓reduceIte] at hab_x
        simp only [Graph.Sign.neg_ne_pos, false_iff]
        intro heq
        have hxa_eq : x a = x b := by
          have h1 := congrArg (· * x u) heq
          simpa [mul_assoc, inv_mul_cancel₀ hxu] using h1
        rw [hab_x] at hxa_eq
        have htwo : (2 : K) * x a = 0 := by
          calc
            (2 : K) * x a = x a + x a := two_mul (x a)
            _ = -x a + x a := by rw [← hxa_eq]
            _ = 0 := neg_add_cancel (x a)
        exact (mul_eq_zero.mp htwo).elim two_ne_zero hxa_ne
  exact hnb hbal

private noncomputable def kerTransposeEquiv [Fintype α] [Field K] [CharZero K]
    (Sg : SignedGraph α β) (attach : γ → α) {B : Matrix α (β ⊕ γ) K}
    (hB : Sg.IsSignedHalfIncidence attach B) :
    ↥(LinearMap.ker Bᵀ.mulVecLin) ≃ₗ[K]
      ({c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} → K) ×
        (↥((V(Sg.graph) ∪ Set.range attach)ᶜ) → K) := by
  classical
  let root : {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} → α :=
    fun c ↦ Classical.choose c.val.property.nonempty
  have hroot : ∀ c, root c ∈ V(c.val.val) := fun c ↦ Classical.choose_spec c.val.property.nonempty
  have hpot : ∀ c : {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c},
      ∃ τ : α → K, τ (root c) = 1 ∧ (∀ u ∈ V(c.val.val), τ u ^ 2 = 1) ∧
        ∀ e u v, Sg.graph.IsLink e u v → u ∈ V(c.val.val) → (Sg.sign e = .pos ↔ τ u = τ v) := by
    intro c
    obtain ⟨τ, hτ2, hτlink⟩ :=
      (Sg.isBalancedComponent_iff_exists_potential (K := K) c.val).mp c.property.1
    refine ⟨fun u ↦ τ u * τ (root c), ?_, fun u hu ↦ ?_, fun e u v huv hu ↦ ?_⟩
    · dsimp only
      rw [← sq, hτ2 (root c) (hroot c)]
    · dsimp only
      rw [mul_pow, hτ2 u hu, hτ2 (root c) (hroot c), one_mul]
    · dsimp only
      have hr_ne : τ (root c) ≠ 0 := by
        intro h0
        have h1 := hτ2 (root c) (hroot c)
        rw [h0] at h1
        norm_num at h1
      exact (hτlink e u v huv hu).trans ⟨fun h ↦ by rw [h], fun h ↦ mul_right_cancel₀ hr_ne h⟩
  let τ : {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} → α → K :=
    fun c ↦ (hpot c).choose
  have hτ_root : ∀ c, τ c (root c) = 1 := fun c ↦ (hpot c).choose_spec.1
  have hτ2 : ∀ c, ∀ u ∈ V(c.val.val), τ c u ^ 2 = 1 := fun c ↦ (hpot c).choose_spec.2.1
  have hτlink : ∀ c, ∀ e u v,
      Sg.graph.IsLink e u v → u ∈ V(c.val.val) → (Sg.sign e = .pos ↔ τ c u = τ c v) :=
    fun c ↦ (hpot c).choose_spec.2.2
  have hker_iff : ∀ x : α → K, x ∈ LinearMap.ker Bᵀ.mulVecLin ↔
      (∀ e u v, Sg.graph.IsLink e u v → if Sg.sign e = .pos then x v = x u else x v = -x u) ∧
        (∀ h : γ, x (attach h) = 0) := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact mulVec_transpose_eq_zero_iff_of_isSignedHalfIncidence hB x
  let evalComp :
      ({c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} → K) →
        Sg.graph.ConnectedComponent → K :=
    fun f c ↦ if hc : Sg.IsBalancedHalfFreeComponent attach c then f ⟨c, hc⟩ else 0
  let evalPot : Sg.graph.ConnectedComponent → α → K :=
    fun c u ↦ if hc : Sg.IsBalancedHalfFreeComponent attach c then τ ⟨c, hc⟩ u else 0
  let invFun :
      ({c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} → K) ×
        (↥((V(Sg.graph) ∪ Set.range attach)ᶜ) → K) → α → K :=
    fun p u ↦
      if hu : u ∈ V(Sg.graph) then
        let c := Sg.graph.connectedComponentOf u hu
        evalComp p.1 c * evalPot c u
      else if hr : u ∈ Set.range attach then 0 else p.2 ⟨u, by simp [hu, hr]⟩
  have hinv_mem : ∀ p, invFun p ∈ LinearMap.ker Bᵀ.mulVecLin := by
    intro p
    rw [hker_iff]
    refine ⟨fun e u v huv ↦ ?_, fun g ↦ ?_⟩
    · have hu : u ∈ V(Sg.graph) := huv.left_mem
      have hv : v ∈ V(Sg.graph) := huv.right_mem
      let c := Sg.graph.connectedComponentOf u hu
      have hcv : Sg.graph.connectedComponentOf v hv = c :=
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff hv hu).mpr huv.reachable.symm
      have hu_c : u ∈ V(c.val) := Graph.mem_vertexSet_connectedComponentOf_self hu
      have hv_c : v ∈ V(c.val) := by
        rw [← hcv]; exact Graph.mem_vertexSet_connectedComponentOf_self hv
      have hval_u : invFun p u = evalComp p.1 c * evalPot c u := by simp [invFun, hu, c]
      have hval_v : invFun p v = evalComp p.1 c * evalPot c v := by simp [invFun, hv, hcv]
      rw [hval_u, hval_v]
      by_cases hc : Sg.IsBalancedHalfFreeComponent attach c
      · have hpot_u : evalPot c u = τ ⟨c, hc⟩ u := by simp [evalPot, hc]
        have hpot_v : evalPot c v = τ ⟨c, hc⟩ v := by simp [evalPot, hc]
        rw [hpot_u, hpot_v]
        have hiff := hτlink ⟨c, hc⟩ e u v huv hu_c
        cases hs : Sg.sign e
        · simp only [↓reduceIte]
          rw [hiff.mp hs]
        · simp only [Graph.Sign.neg_ne_pos, ↓reduceIte]
          have hne : τ ⟨c, hc⟩ u ≠ τ ⟨c, hc⟩ v :=
            fun heq ↦ Graph.Sign.neg_ne_pos (hs.symm.trans (hiff.mpr heq))
          have hdiff : (τ ⟨c, hc⟩ v - τ ⟨c, hc⟩ u) * (τ ⟨c, hc⟩ v + τ ⟨c, hc⟩ u) = 0 := by
            calc
              (τ ⟨c, hc⟩ v - τ ⟨c, hc⟩ u) * (τ ⟨c, hc⟩ v + τ ⟨c, hc⟩ u) =
                  τ ⟨c, hc⟩ v ^ 2 - τ ⟨c, hc⟩ u ^ 2 := by ring
              _ = 1 - 1 := by rw [hτ2 ⟨c, hc⟩ v hv_c, hτ2 ⟨c, hc⟩ u hu_c]
              _ = 0 := sub_self 1
          rcases mul_eq_zero.mp hdiff with h1 | h2
          · exact (hne (sub_eq_zero.mp h1).symm).elim
          · rw [eq_neg_of_add_eq_zero_left h2, mul_neg]
      · have hcomp0 : evalComp p.1 c = 0 := by simp [evalComp, hc]
        rw [hcomp0, zero_mul, zero_mul]
        cases Sg.sign e <;> simp
    · simp only [invFun]
      split_ifs with hu hr
      · have hnc : ¬ Sg.IsBalancedHalfFreeComponent attach
            (Sg.graph.connectedComponentOf (attach g) hu) :=
          fun hc ↦ hc.2 g (Graph.mem_vertexSet_connectedComponentOf_self hu)
        have hcomp0 : evalComp p.1 (Sg.graph.connectedComponentOf (attach g) hu) = 0 := by
          simp [evalComp, hnc]
        rw [hcomp0, zero_mul]
      · rfl
      · exact (hr ⟨g, rfl⟩).elim
  refine
    { toFun := fun x ↦ (fun c ↦ x.val (root c), fun w ↦ x.val w.val)
      map_add' := fun x y ↦ by ext <;> rfl
      map_smul' := fun r x ↦ by ext <;> rfl
      invFun := fun p ↦ ⟨invFun p, hinv_mem p⟩
      left_inv := fun ⟨x, hx⟩ ↦ ?_
      right_inv := fun p ↦ ?_ }
  · obtain ⟨hx_link, hx_att⟩ := (hker_iff x).mp hx
    ext u
    simp only [invFun]
    split_ifs with hu hr
    · let c₀ := Sg.graph.connectedComponentOf u hu
      have hu_c : u ∈ V(c₀.val) := Graph.mem_vertexSet_connectedComponentOf_self hu
      by_cases hc : Sg.IsBalancedHalfFreeComponent attach c₀
      · let c : {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c} :=
          ⟨c₀, hc⟩
        obtain ⟨_, ⟨walk⟩⟩ :=
            Graph.reachable_def.mp (c.val.property.connected.reachable (hroot c) hu_c)
        have hstep_x : ∀ e a b, c.val.val.IsLink e a b →
            if (Sg.componentSignedGraph c.val).sign e = .pos then x b = x a else x b = -x a :=
          fun e a b hab ↦ hx_link e a b (hab.mono c.val.property.le)
        have hstep_τ : ∀ e a b, c.val.val.IsLink e a b →
            if (Sg.componentSignedGraph c.val).sign e = .pos then
              τ c b = τ c a
            else τ c b = -τ c a := by
          intro e a b hab
          have hiff := hτlink c e a b (hab.mono c.val.property.le) hab.left_mem
          cases hs : Sg.sign e
          · simp [componentSignedGraph, hs, (hiff.mp hs).symm]
          · simp only [componentSignedGraph, hs, Graph.Sign.neg_ne_pos, ↓reduceIte]
            have hne : τ c a ≠ τ c b :=
              fun heq ↦ Graph.Sign.neg_ne_pos (hs.symm.trans (hiff.mpr heq))
            have hdiff : (τ c b - τ c a) * (τ c b + τ c a) = 0 := by
              calc
                (τ c b - τ c a) * (τ c b + τ c a) = τ c b ^ 2 - τ c a ^ 2 := by ring
                _ = 1 - 1 := by rw [hτ2 c b hab.right_mem, hτ2 c a hab.left_mem]
                _ = 0 := sub_self 1
            rcases mul_eq_zero.mp hdiff with h1 | h2
            · exact (hne (sub_eq_zero.mp h1).symm).elim
            · exact eq_neg_of_add_eq_zero_left h2
        have hxp := walk_apply_eq_of_step (Sg.componentSignedGraph c.val) c.val.val x hstep_x walk
        have hτp := walk_apply_eq_of_step (Sg.componentSignedGraph c.val) c.val.val
            (τ c) hstep_τ walk
        rw [hτ_root c, mul_one] at hτp
        have heval_c : evalComp (fun c' ↦ x (root c')) c₀ = x (root c) := by
          simp [evalComp, hc, c]
        have heval_τ : evalPot c₀ u = τ c u := by simp [evalPot, hc, c]
        rw [heval_c, heval_τ, hτp, mul_comm, ← hxp]
      · have hcomp0 : evalComp (fun c' ↦ x (root c')) c₀ = 0 := by simp [evalComp, hc]
        rw [hcomp0, zero_mul]
        by_cases hbal_c : Sg.IsBalancedComponent c₀
        · have hex : ∃ g : γ, attach g ∈ V(c₀.val) := by
            by_contra hall
            push Not at hall
            exact hc ⟨hbal_c, hall⟩
          obtain ⟨g, hg⟩ := hex
          obtain ⟨_, ⟨walk⟩⟩ := Graph.reachable_def.mp (c₀.property.connected.reachable hg hu_c)
          have hstep_x : ∀ e a b, c₀.val.IsLink e a b →
              if (Sg.componentSignedGraph c₀).sign e = .pos then x b = x a else x b = -x a :=
            fun e a b hab ↦ hx_link e a b (hab.mono c₀.property.le)
          have hxp := walk_apply_eq_of_step (Sg.componentSignedGraph c₀) c₀.val x hstep_x walk
          rw [hx_att g, mul_zero] at hxp
          exact hxp.symm
        · exact (eq_zero_on_component_of_not_isBalanced hx_link hbal_c hu_c).symm
    · obtain ⟨g, rfl⟩ := hr
      exact (hx_att g).symm
    · rfl
  · refine Prod.ext (funext fun c ↦ ?_) (funext fun w ↦ ?_)
    · dsimp only
      have hrV : root c ∈ V(Sg.graph) := c.val.property.le.vertexSet_mono (hroot c)
      have hc_eq : Sg.graph.connectedComponentOf (root c) hrV = c.val :=
        (c.val.eq_connectedComponentOf (hroot c)).symm
      have hval : invFun p (root c) = evalComp p.1 c.val * evalPot c.val (root c) := by
        simp [invFun, hrV, hc_eq]
      have heval_c : evalComp p.1 c.val = p.1 c := by simp [evalComp, c.property]
      have heval_τ : evalPot c.val (root c) = τ c (root c) := by simp [evalPot, c.property]
      rw [hval, heval_c, heval_τ, hτ_root c, mul_one]
    · dsimp only [invFun]
      have hw : w.val ∈ (V(Sg.graph) ∪ Set.range attach)ᶜ := w.property
      simp only [mem_compl_iff, mem_union, not_or] at hw
      split_ifs with hu hr
      · exact (hw.1 hu).elim
      · exact (hw.2 hr).elim
      · rfl

/-- **Zaslavsky's Half-Edge Rank Theorem (general vertex set)**: for any signed half-edge
incidence matrix `B : Matrix α (β ⊕ γ) K` of a signed multigraph `Sg` over a field `K`
of characteristic zero, the matrix rank of `B` equals `|V(Sg.graph) ∪ range(attach)|` minus the
number of balanced, half-edge-free connected components of `Sg`. -/
theorem rank_eq_ncard_union_sub_balancedHalfFreeComponentCount [Finite α] [Finite β]
    [Finite γ] {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    {attach : γ → α} {B : Matrix α (β ⊕ γ) K} (hB : Sg.IsSignedHalfIncidence attach B) :
    B.rank = (V(Sg.graph) ∪ Set.range attach).ncard - Sg.balancedHalfFreeComponentCount attach := by
  classical
  cases nonempty_fintype α
  have hfinV : Finite V(Sg.graph) := Subtype.finite
  cases nonempty_fintype
    {c : Sg.graph.ConnectedComponent // Sg.IsBalancedHalfFreeComponent attach c}
  cases nonempty_fintype ↥((V(Sg.graph) ∪ Set.range attach)ᶜ)
  have hrank_ker : B.rank + Module.finrank K ↥(LinearMap.ker Bᵀ.mulVecLin) = Fintype.card α := by
    rw [← Matrix.rank_transpose B, ← Matrix.finrank_range_mulVecLin Bᵀ,
      LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin, Module.finrank_pi]
  have hcard_out : Fintype.card ↥((V(Sg.graph) ∪ Set.range attach)ᶜ) =
      (V(Sg.graph) ∪ Set.range attach)ᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hker_dim : Module.finrank K ↥(LinearMap.ker Bᵀ.mulVecLin) =
      Sg.balancedHalfFreeComponentCount attach + (V(Sg.graph) ∪ Set.range attach)ᶜ.ncard := by
    rw [LinearEquiv.finrank_eq (kerTransposeEquiv Sg attach hB), Module.finrank_prod,
      Module.finrank_pi, Module.finrank_pi, balancedHalfFreeComponentCount_eq_fintype_card,
      hcard_out]
  have hcompl : (V(Sg.graph) ∪ Set.range attach).ncard +
      (V(Sg.graph) ∪ Set.range attach)ᶜ.ncard = Fintype.card α := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  omega

/-- **Zaslavsky's Half-Edge Rank Theorem (attached vertices in `V(Sg.graph)`)**: when all
half-edges attach to vertices of `Sg.graph`, `B.rank` equals `V(Sg.graph).ncard` minus
`Sg.balancedHalfFreeComponentCount attach`. -/
theorem rank_eq_ncard_vertexSet_sub_balancedHalfFreeComponentCount [Finite α] [Finite β]
    [Finite γ] {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    {attach : γ → α} (hatt : ∀ h : γ, attach h ∈ V(Sg.graph))
    {B : Matrix α (β ⊕ γ) K} (hB : Sg.IsSignedHalfIncidence attach B) :
    B.rank = V(Sg.graph).ncard - Sg.balancedHalfFreeComponentCount attach := by
  have hunion : V(Sg.graph) ∪ Set.range attach = V(Sg.graph) := by
    ext u
    simp only [mem_union, mem_range, or_iff_left_iff_imp]
    rintro ⟨h, rfl⟩
    exact hatt h
  rw [rank_eq_ncard_union_sub_balancedHalfFreeComponentCount hB, hunion]

/-- **Zaslavsky's Half-Edge Rank Theorem (spanning vertex set)**: when `V(Sg.graph) = Set.univ`,
`B.rank = Fintype.card α - Sg.balancedHalfFreeComponentCount attach`. -/
theorem rank_eq_card_sub_balancedHalfFreeComponentCount [Fintype α] [Finite β]
    [Finite γ] {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    (hV : V(Sg.graph) = Set.univ) {attach : γ → α}
    {B : Matrix α (β ⊕ γ) K} (hB : Sg.IsSignedHalfIncidence attach B) :
    B.rank = Fintype.card α - Sg.balancedHalfFreeComponentCount attach := by
  rw [rank_eq_ncard_union_sub_balancedHalfFreeComponentCount hB, hV, Set.univ_union,
    Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Zaslavsky's Half-Edge Rank Theorem (`Matrix.fromCols` form, general vertex set)**:
for `B = Matrix.fromCols B_left B_right` with `IsSignedIncidence Sg B_left` and
`IsHalfEdgeIncidence attach B_right`, the rank equals
`(V(Sg.graph) ∪ Set.range attach).ncard - Sg.balancedHalfFreeComponentCount attach`. -/
theorem rank_fromCols_eq_ncard_union_sub_balancedHalfFreeComponentCount [Finite α] [Finite β]
    [Finite γ] {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    {attach : γ → α} {B_left : Matrix α β K} {B_right : Matrix α γ K}
    (hleft : Sg.IsSignedIncidence B_left) (hright : IsHalfEdgeIncidence attach B_right) :
    (Matrix.fromCols B_left B_right).rank =
      (V(Sg.graph) ∪ Set.range attach).ncard - Sg.balancedHalfFreeComponentCount attach :=
  rank_eq_ncard_union_sub_balancedHalfFreeComponentCount ⟨hleft, hright⟩

/-- **Zaslavsky's Half-Edge Rank Theorem (`Matrix.fromCols` form, spanning vertex set)**:
when `V(Sg.graph) = Set.univ`, `(Matrix.fromCols B_left B_right).rank` equals
`Fintype.card α - Sg.balancedHalfFreeComponentCount attach`. -/
theorem rank_fromCols_eq_card_sub_balancedHalfFreeComponentCount [Fintype α] [Finite β]
    [Finite γ] {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    (hV : V(Sg.graph) = Set.univ) {attach : γ → α} {B_left : Matrix α β K}
    {B_right : Matrix α γ K} (hleft : Sg.IsSignedIncidence B_left)
    (hright : IsHalfEdgeIncidence attach B_right) :
    (Matrix.fromCols B_left B_right).rank =
      Fintype.card α - Sg.balancedHalfFreeComponentCount attach :=
  rank_eq_card_sub_balancedHalfFreeComponentCount hV ⟨hleft, hright⟩

/-- **Zaslavsky's Signed-Multigraph Rank Theorem (general vertex set)**: for any signed incidence
matrix `B : Matrix α β K` of a signed multigraph `Sg` over a field `K` of characteristic
zero, `B.rank = V(Sg.graph).ncard - Sg.balancedComponentCount`. -/
theorem rank_eq_ncard_vertexSet_sub_balancedComponentCount [Finite α] [Finite β]
    {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    {B : Matrix α β K} (hB : Sg.IsSignedIncidence B) :
    B.rank = V(Sg.graph).ncard - Sg.balancedComponentCount := by
  let B_ext : Matrix α (β ⊕ Empty) K := Matrix.fromCols B 0
  have hB_ext : Sg.IsSignedHalfIncidence Empty.elim B_ext :=
    ⟨hB, fun h ↦ h.elim⟩
  have hrank : (B_ext.submatrix (Equiv.refl α) (Equiv.sumEmpty β Empty).symm).rank = B.rank := by
    have hsub : B_ext.submatrix (Equiv.refl α) (Equiv.sumEmpty β Empty).symm = B := by
      ext u e; rfl
    rw [hsub]
  rw [Matrix.rank_submatrix] at hrank
  have hunion : V(Sg.graph) ∪ Set.range (Empty.elim : Empty → α) = V(Sg.graph) := by
    ext u; simp
  have hcount : Sg.balancedHalfFreeComponentCount Empty.elim = Sg.balancedComponentCount := by
    rw [balancedHalfFreeComponentCount_def, balancedComponentCount_def]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun c ↦ ?_)
    simp [IsBalancedHalfFreeComponent]
  rw [← hrank, rank_eq_ncard_union_sub_balancedHalfFreeComponentCount hB_ext, hunion, hcount]

/-- **Zaslavsky's Signed-Multigraph Rank Theorem (spanning vertex set)**: when
`V(Sg.graph) = Set.univ`, `B.rank = Fintype.card α - Sg.balancedComponentCount`. -/
theorem rank_eq_card_sub_balancedComponentCount [Fintype α] [Finite β]
    {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    (hV : V(Sg.graph) = Set.univ) {B : Matrix α β K} (hB : Sg.IsSignedIncidence B) :
    B.rank = Fintype.card α - Sg.balancedComponentCount := by
  rw [rank_eq_ncard_vertexSet_sub_balancedComponentCount hB, hV, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Specialization of Zaslavsky's rank theorem to the canonical signed incidence matrix
`Sg.incidenceMatrix K tail head`. -/
theorem rank_incidenceMatrix_eq_ncard_vertexSet_sub_balancedComponentCount [Finite α] [Finite β]
    [DecidableEq α] {K : Type*} [Field K] [CharZero K] (Sg : SignedGraph α β) [Sg.graph.Loopless]
    {tail head : β → α} (hlink : ∀ e ∈ E(Sg.graph), Sg.graph.IsLink e (tail e) (head e)) :
    (Sg.incidenceMatrix K tail head).rank = V(Sg.graph).ncard - Sg.balancedComponentCount :=
  rank_eq_ncard_vertexSet_sub_balancedComponentCount (Sg.isSignedIncidence_incidenceMatrix K hlink)

/-- Specialization of Zaslavsky's rank theorem to `Sg.incidenceMatrix K tail head` when
`V(Sg.graph) = Set.univ`. -/
theorem rank_incidenceMatrix_eq_card_sub_balancedComponentCount [Fintype α] [Finite β]
    [DecidableEq α] {K : Type*} [Field K] [CharZero K] (Sg : SignedGraph α β) [Sg.graph.Loopless]
    (hV : V(Sg.graph) = Set.univ) {tail head : β → α}
    (hlink : ∀ e ∈ E(Sg.graph), Sg.graph.IsLink e (tail e) (head e)) :
    (Sg.incidenceMatrix K tail head).rank = Fintype.card α - Sg.balancedComponentCount :=
  rank_eq_card_sub_balancedComponentCount hV (Sg.isSignedIncidence_incidenceMatrix K hlink)

/-- For a balanced signed multigraph `Sg`, any signed incidence matrix `B` has rank
`V(Sg.graph).ncard - Sg.graph.componentCount`. -/
theorem rank_eq_ncard_vertexSet_sub_componentCount_of_isBalanced [Finite α] [Finite β]
    {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    (hbal : Sg.IsBalanced) {B : Matrix α β K} (hB : Sg.IsSignedIncidence B) :
    B.rank = V(Sg.graph).ncard - Sg.graph.componentCount := by
  have : Finite V(Sg.graph) := Subtype.finite
  rw [rank_eq_ncard_vertexSet_sub_balancedComponentCount hB,
    balancedComponentCount_eq_componentCount_of_isBalanced hbal]

/-- For a balanced signed multigraph `Sg` with `V(Sg.graph) = Set.univ`, any signed
incidence matrix `B` has rank `Fintype.card α - Sg.graph.componentCount`. -/
theorem rank_eq_card_sub_componentCount_of_isBalanced [Fintype α] [Finite β]
    {K : Type*} [Field K] [CharZero K] {Sg : SignedGraph α β}
    (hV : V(Sg.graph) = Set.univ) (hbal : Sg.IsBalanced) {B : Matrix α β K}
    (hB : Sg.IsSignedIncidence B) :
    B.rank = Fintype.card α - Sg.graph.componentCount := by
  rw [rank_eq_ncard_vertexSet_sub_componentCount_of_isBalanced hbal hB, hV, Set.ncard_univ,
    Nat.card_eq_fintype_card]

end RankTheorems

/-! ### Concrete Signed-Incidence Rank Witnesses on `K₃` -/

section ConcreteWitnesses

/-- Canonical tail vertex on `Sym2 (Fin 3)`, returning the smaller endpoint under `Fin.val`. -/
def triangleTail (e : Sym2 (Fin 3)) : Fin 3 :=
  Sym2.lift ⟨fun a b ↦ if a ≤ b then a else b, fun a b ↦ by
    simp only [Fin.le_iff_val_le_val]
    split_ifs <;> first | rfl | exact Fin.ext (by omega)⟩ e

/-- Canonical head vertex on `Sym2 (Fin 3)`, returning the larger endpoint under `Fin.val`. -/
def triangleHead (e : Sym2 (Fin 3)) : Fin 3 :=
  Sym2.lift ⟨fun a b ↦ if a ≤ b then b else a, fun a b ↦ by
    simp only [Fin.le_iff_val_le_val]
    split_ifs <;> first | rfl | exact Fin.ext (by omega)⟩ e

private theorem k3_loopless :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff] at hx
  simp only [Graph.ofSimpleGraph_isLink] at hx
  exact (by simpa [hx.1] using hx.2 : x ≠ x) rfl

private theorem k3_connected :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp⟩, fun u v _ _ ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ Graph.Reachable.refl (by simp)
  · exact Graph.IsLink.reachable (e := s(u, v)) (by simp [huv])

private theorem k3_isLink_triangleTail_triangleHead (e : Sym2 (Fin 3))
    (he : e ∈ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))) :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).IsLink e
      (triangleTail e) (triangleHead e) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet,
      SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj] at he
    simp only [Graph.ofSimpleGraph_isLink, SimpleGraph.completeGraph_eq_top,
      triangleTail, triangleHead, Sym2.lift_mk]
    split_ifs with hab
    · exact ⟨rfl, by simp [he]⟩
    · exact ⟨Sym2.eq_swap, by simp [he]⟩

/-- Canonical signed incidence matrix of `SignedGraph.balancedTriangle` over `K`. -/
noncomputable def balancedTriangleIncidence (K : Type*) [Ring K] :
    Matrix (Fin 3) (Sym2 (Fin 3)) K :=
  balancedTriangle.incidenceMatrix K triangleTail triangleHead

/-- Canonical signed incidence matrix of `SignedGraph.weaklyNegTriangle` over `K`. -/
noncomputable def weaklyNegTriangleIncidence (K : Type*) [Ring K] :
    Matrix (Fin 3) (Sym2 (Fin 3)) K :=
  weaklyNegTriangle.incidenceMatrix K triangleTail triangleHead

/-- Canonical signed half-edge incidence matrix of `SignedGraph.balancedTriangle` with one
half-edge attached at vertex `0`. -/
noncomputable def balancedTriangleHalfIncidence (K : Type*) [Ring K] :
    Matrix (Fin 3) (Sym2 (Fin 3) ⊕ Unit) K :=
  Matrix.fromCols (balancedTriangleIncidence K) (halfEdgeMatrix K (fun _ : Unit ↦ (0 : Fin 3)))

/-- On `SignedGraph.balancedTriangle`, any signed incidence matrix has rank `3 - 1 = 2` (and in
particular `(balancedTriangleIncidence K).rank = 2`). -/
theorem rank_balancedTriangleIncidence (K : Type*) [Field K] [CharZero K] :
    (balancedTriangleIncidence K).rank = 2 := by
  have : balancedTriangle.graph.Loopless := k3_loopless
  have : Finite V(balancedTriangle.graph) := Subtype.finite
  have hcomp : balancedTriangle.graph.componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr k3_connected
  have hbal_cnt : balancedTriangle.balancedComponentCount = 1 := by
    rw [balancedComponentCount_eq_componentCount_of_isBalanced isBalanced_balancedTriangle, hcomp]
  have hV : V(balancedTriangle.graph) = Set.univ := rfl
  have hrank := rank_incidenceMatrix_eq_card_sub_balancedComponentCount (K := K)
    balancedTriangle hV (fun e he ↦ k3_isLink_triangleTail_triangleHead e he)
  rw [balancedTriangleIncidence]
  simpa [hbal_cnt] using hrank

/-- On `SignedGraph.weaklyNegTriangle`, the signed incidence matrix has rank `3 - 0 = 3`. -/
theorem rank_weaklyNegTriangleIncidence (K : Type*) [Field K] [CharZero K] :
    (weaklyNegTriangleIncidence K).rank = 3 := by
  classical
  have : weaklyNegTriangle.graph.Loopless := k3_loopless
  have : Finite V(weaklyNegTriangle.graph) := Subtype.finite
  cases nonempty_fintype {c : weaklyNegTriangle.graph.ConnectedComponent //
    weaklyNegTriangle.IsBalancedComponent c}
  have hnb : ¬ weaklyNegTriangle.IsBalanced :=
    fun h ↦ not_isClusterable_weaklyNegTriangle h.isClusterable
  have hemp : IsEmpty {c : weaklyNegTriangle.graph.ConnectedComponent //
      weaklyNegTriangle.IsBalancedComponent c} := by
    refine ⟨fun ⟨c, hc⟩ ↦ hnb ?_⟩
    rw [weaklyNegTriangle.isBalanced_iff_forall_isBalancedComponent]
    intro d
    have hcd : d = c := by
      have hd_eq : d.val = weaklyNegTriangle.graph :=
        k3_connected.ext_of_isClosedSubgraph d.property.isClosedSubgraph d.property.nonempty
      have hc_eq : c.val = weaklyNegTriangle.graph :=
        k3_connected.ext_of_isClosedSubgraph c.property.isClosedSubgraph c.property.nonempty
      exact Subtype.ext (hd_eq.trans hc_eq.symm)
    rwa [hcd]
  have hbal_cnt : weaklyNegTriangle.balancedComponentCount = 0 := by
    rw [balancedComponentCount_eq_fintype_card, Fintype.card_eq_zero]
  have hV : V(weaklyNegTriangle.graph) = Set.univ := rfl
  have hrank := rank_incidenceMatrix_eq_card_sub_balancedComponentCount (K := K)
    weaklyNegTriangle hV (fun e he ↦ k3_isLink_triangleTail_triangleHead e he)
  rw [weaklyNegTriangleIncidence]
  simpa [hbal_cnt] using hrank

/-- Adding one half-edge at vertex `0` to `SignedGraph.balancedTriangle` increases the incidence
rank from `2` to `3 - 0 = 3`. -/
theorem rank_balancedTriangleHalfIncidence (K : Type*) [Field K] [CharZero K] :
    (balancedTriangleHalfIncidence K).rank = 3 := by
  classical
  have : balancedTriangle.graph.Loopless := k3_loopless
  have : Finite V(balancedTriangle.graph) := Subtype.finite
  let attach : Unit → Fin 3 := fun _ ↦ 0
  cases nonempty_fintype {c : balancedTriangle.graph.ConnectedComponent //
    balancedTriangle.IsBalancedHalfFreeComponent attach c}
  have hV : V(balancedTriangle.graph) = Set.univ := rfl
  have hemp : IsEmpty {c : balancedTriangle.graph.ConnectedComponent //
      balancedTriangle.IsBalancedHalfFreeComponent attach c} := by
    refine ⟨fun ⟨c, hc⟩ ↦ hc.2 () ?_⟩
    have hc_eq : c.val = balancedTriangle.graph :=
      k3_connected.ext_of_isClosedSubgraph c.property.isClosedSubgraph c.property.nonempty
    rw [hc_eq, hV]
    exact Set.mem_univ _
  have hcnt : balancedTriangle.balancedHalfFreeComponentCount attach = 0 := by
    rw [balancedHalfFreeComponentCount_eq_fintype_card, Fintype.card_eq_zero]
  have hrank := rank_fromCols_eq_card_sub_balancedHalfFreeComponentCount (K := K)
    (Sg := balancedTriangle) hV
    (balancedTriangle.isSignedIncidence_incidenceMatrix K
      (fun e he ↦ k3_isLink_triangleTail_triangleHead e he))
    (isHalfEdgeIncidence_halfEdgeMatrix K attach)
  rw [balancedTriangleHalfIncidence, balancedTriangleIncidence]
  simpa [attach, hcnt] using hrank

end ConcreteWitnesses

end SignedGraph
