/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Reliability.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Graph.Simple

/-!
# Loop Invariance, Evaluations, Positivity, Simple Graphs, and Base Formulas

This module develops loop invariance, endpoint evaluations at `q = 0` and `q = 1`, strict
positivity on `[0, 1)` (for `Graph.reliability`) and `(0, 1)` (for `Graph.splitReliability`),
the `SimpleGraph` API (`SimpleGraph.reliabilityPoly`, `SimpleGraph.reliability`,
`SimpleGraph.splitReliabilityPoly`, `SimpleGraph.splitReliability`), and closed-form
reliability polynomials for isolated vertices, parallel bundles `K₂^{‖n}`, `K₂`, `P₃`, and finite
trees (building on definitions and isomorphism invariance in
`PaperLib.Combinatorics.Reliability.Defs`).

## Main declarations

* `Graph.Reliability.connected_deleteEdges_iff_of_subset_loops`,
  `Graph.reliabilityPoly_deleteEdges_of_subset_loops`,
  `Graph.reliabilityPoly_deleteEdges_singleton_of_isLoopAt`,
  `Graph.splitReliabilityPoly_deleteEdges_of_subset_loops`,
  `Graph.splitReliabilityPoly_deleteEdges_singleton_of_isLoopAt`: loop invariance of all-terminal
  and split reliability polynomials.
* `Graph.Connected.eval_zero_reliabilityPoly`, `Graph.Connected.reliability_zero`,
  `Graph.eval_one_reliabilityPoly_eq_zero`,
  `Graph.Connected.eval_one_reliabilityPoly_eq_one_of_subsingleton`,
  `Graph.eval_zero_splitReliabilityPoly_of_isSplitEdgeSet`,
  `Graph.eval_zero_splitReliabilityPoly_of_not_isSplitEdgeSet`,
  `Graph.Connected.eval_zero_splitReliabilityPoly`, `Graph.Connected.splitReliability_zero`,
  `Graph.eval_one_splitReliabilityPoly_eq_one_of_ncard_eq_two`,
  `Graph.eval_one_splitReliabilityPoly_eq_zero_of_three_le_ncard`,
  `Graph.Connected.reliability_pos_of_mem_Ico`, `Graph.reliability_nonneg_of_mem_Icc`,
  `Graph.Connected.splitReliability_pos_of_mem_Ioo`,
  `Graph.splitReliability_nonneg_of_mem_Icc`: endpoint evaluations and positivity on `[0, 1]`.
* `SimpleGraph.reliabilityPoly`, `SimpleGraph.reliability`, `SimpleGraph.splitReliabilityPoly`,
  `SimpleGraph.splitReliability`, `SimpleGraph.reliabilityPoly_eq_sum`, and `SimpleGraph.Iso`
  invariance lemmas.
* `Graph.reliabilityPoly_noEdge_singleton`, `Graph.reliabilityPoly_banana`,
  `Graph.splitReliabilityPoly_banana`, `Graph.IsTree.reliabilityPoly`,
  `Graph.IsTree.reliabilityPoly_eq_one_sub_pow_ncard_vertexSet`, `Graph.IsTree.reliability`,
  `SimpleGraph.reliabilityPoly_completeGraph_two`,
  `SimpleGraph.splitReliabilityPoly_completeGraph_two`,
  `SimpleGraph.reliabilityPoly_pathGraph_three`, `SimpleGraph.splitReliabilityPoly_pathGraph_three`,
  `SimpleGraph.IsTree.reliabilityPoly`,
  `SimpleGraph.IsTree.reliabilityPoly_eq_one_sub_pow_ncard_edgeSet`,
  `SimpleGraph.IsTree.reliability`: closed-form benchmark computations.

## References

* Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*, arXiv:2604.07541
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set
open scoped Graph Graph.Reliability

universe u v

namespace Graph

section LoopInvarianceAndEvaluations

variable {α : Type u} {β : Type v}

private theorem toSimpleGraph_deleteEdges_of_subset_loops {G : Graph α β} {L : Set β}
    (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x}) :
    (G.deleteEdges L).toSimpleGraph = G.toSimpleGraph := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [toSimpleGraph_adj, Graph.Adj, deleteEdges_isLink, ne_eq]
  constructor
  · rintro ⟨huv, e, he, -⟩
    exact ⟨fun h ↦ huv (Subtype.ext (congrArg Subtype.val h)), e, he⟩
  · rintro ⟨huv, e, he⟩
    refine ⟨fun h ↦ huv (Subtype.ext (congrArg Subtype.val h)), e, he,
      fun heL ↦ huv (Subtype.ext ?_)⟩
    obtain ⟨-, x, hloop⟩ := hL heL
    have hx₁ : u = x := (hloop.eq_of_inc he.inc_left).symm
    have hx₂ : v = x := (hloop.eq_of_inc he.inc_right).symm
    exact hx₁.trans hx₂.symm

namespace Reliability

/-- Deleting a subset of loops leaves the underlying simple graph unchanged, hence preserves and
reflects connectedness. -/
theorem connected_deleteEdges_iff_of_subset_loops {G : Graph α β} {L : Set β}
    (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x}) :
    G.Connected ↔ (G.deleteEdges L).Connected := by
  rw [connected_iff_toSimpleGraph_connected, connected_iff_toSimpleGraph_connected,
    toSimpleGraph_deleteEdges_of_subset_loops hL]
  exact Iff.rfl

end Reliability

private theorem restrict_deleteEdges_eq_deleteEdges_restrict {G : Graph α β} (L S : Set β) :
    (G.restrict S).deleteEdges (S ∩ L) = (G.deleteEdges L).restrict (S \ L) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [deleteEdges_isLink, restrict_isLink, mem_inter_iff, mem_sdiff, not_and]
  constructor
  · rintro ⟨⟨heS, he⟩, hnot⟩
    exact ⟨⟨heS, fun heL ↦ hnot heS heL⟩, he, fun heL ↦ hnot heS heL⟩
  · rintro ⟨⟨heS, heL⟩, he, -⟩
    exact ⟨⟨heS, he⟩, fun _ ↦ heL⟩

private theorem componentCount_deleteEdges_of_subset_loops {G : Graph α β} {L : Set β}
    (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x}) :
    (G.deleteEdges L).componentCount = G.componentCount := by
  have hsimp := toSimpleGraph_deleteEdges_of_subset_loops hL
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  exact congrArg (fun K : SimpleGraph ↑V(G) ↦ Nat.card K.ConnectedComponent) hsimp

private theorem reachable_deleteEdges_iff_of_subset_loops {G : Graph α β} {L : Set β}
    (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x}) {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    (G.deleteEdges L).Reachable u v ↔ G.Reachable u v := by
  have hu' : u ∈ V(G.deleteEdges L) := by simpa using hu
  have hv' : v ∈ V(G.deleteEdges L) := by simpa using hv
  have hsimp := toSimpleGraph_deleteEdges_of_subset_loops hL
  rw [← (G.deleteEdges L).toSimpleGraph_reachable_iff (u := ⟨u, hu'⟩) (v := ⟨v, hv'⟩),
    ← G.toSimpleGraph_reachable_iff (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)]
  exact ⟨fun ⟨p⟩ ↦ ⟨by rw [← hsimp]; exact p⟩, fun ⟨p⟩ ↦ ⟨by rw [hsimp]; exact p⟩⟩

private theorem restrict_connected_iff_of_subset_loops {G : Graph α β} {L S : Set β}
    (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x}) :
    (G.restrict S).Connected ↔ ((G.deleteEdges L).restrict (S \ L)).Connected := by
  have hloops : S ∩ L ⊆ {e ∈ E(G.restrict S) | ∃ x, (G.restrict S).IsLoopAt e x} := by
    intro e ⟨heS, heL⟩
    obtain ⟨heG, x, hx⟩ := hL heL
    exact ⟨⟨heG, heS⟩, x, restrict_isLoopAt.mpr ⟨hx, heS⟩⟩
  rw [← restrict_deleteEdges_eq_deleteEdges_restrict,
    Reliability.connected_deleteEdges_iff_of_subset_loops hloops]

private theorem restrict_isSplitEdgeSet_iff_of_subset_loops {H : Graph α β} {u v : α}
    {L S : Set β} (hL : L ⊆ {e ∈ E(H) | ∃ x, H.IsLoopAt e x}) (hSE : S ⊆ E(H)) :
    H.IsSplitEdgeSet u v S ↔ (H.deleteEdges L).IsSplitEdgeSet u v (S \ L) := by
  have hloops : S ∩ L ⊆ {e ∈ E(H.restrict S) | ∃ x, (H.restrict S).IsLoopAt e x} := by
    intro e ⟨heS, heL⟩
    obtain ⟨heH, x, hx⟩ := hL heL
    exact ⟨⟨heH, heS⟩, x, restrict_isLoopAt.mpr ⟨hx, heS⟩⟩
  have hcomp : ((H.deleteEdges L).restrict (S \ L)).componentCount =
      (H.restrict S).componentCount := by
    rw [← restrict_deleteEdges_eq_deleteEdges_restrict]
    exact componentCount_deleteEdges_of_subset_loops hloops
  have hsub : S \ L ⊆ E(H.deleteEdges L) := by
    rw [edgeSet_deleteEdges]
    exact Set.sdiff_subset_sdiff_left hSE
  simp only [isSplitEdgeSet_def, vertexSet_deleteEdges, hSE, true_and, hsub, hcomp]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ not_congr ?_
  rw [← restrict_deleteEdges_eq_deleteEdges_restrict]
  exact (reachable_deleteEdges_iff_of_subset_loops hloops (by simpa using hu)
    (by simpa using hv)).symm

private theorem sum_pow_mul_deleteEdges_of_subset_loops {G : Graph α β} [Finite E(G)]
    {L : Set β} (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x})
    [Finite E(G.deleteEdges L)] (P Q : Set β → Prop)
    (hPQ : ∀ S ⊆ E(G), (P S ↔ Q (S \ L))) :
    (let _ : DecidablePred (fun S : Finset β ↦ P (S : Set β)) := Classical.decPred _
     ∑ S ∈ (Set.toFinite E(G)).toFinset.powerset.filter (fun S : Finset β ↦ P (S : Set β)),
       (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
         (Polynomial.X : Polynomial ℤ) ^ ((Set.toFinite E(G)).toFinset.card - S.card)) =
    (let _ : DecidablePred (fun S₁ : Finset β ↦ Q (S₁ : Set β)) := Classical.decPred _
     ∑ S₁ ∈ (Set.toFinite E(G.deleteEdges L)).toFinset.powerset.filter
         (fun S₁ : Finset β ↦ Q (S₁ : Set β)),
       (1 - (Polynomial.X : Polynomial ℤ)) ^ S₁.card *
         (Polynomial.X : Polynomial ℤ) ^
           ((Set.toFinite E(G.deleteEdges L)).toFinset.card - S₁.card)) := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  let L₀ : Finset β := E₀.filter (· ∈ L)
  let E₁ : Finset β := E₀ \ L₀
  have hL₀_coe : (L₀ : Set β) = L := by
    ext e
    simp only [L₀, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, heL⟩ ↦ heL, fun heL ↦ ⟨?_, heL⟩⟩
    rw [← Finset.mem_coe, hE₀]
    exact (hL heL).1
  have hE₁_coe : (E₁ : Set β) = E(G.deleteEdges L) := by
    ext e
    simp only [E₁, Finset.coe_sdiff, Set.mem_sdiff, hE₀, hL₀_coe, edgeSet_deleteEdges]
  have hEqE₁ : (Set.toFinite E(G.deleteEdges L)).toFinset = E₁ := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hE₁_coe]
  have hL₀_sub : L₀ ⊆ E₀ := Finset.filter_subset _ _
  have hdisj : Disjoint E₁ L₀ := disjoint_sdiff_self_left
  have hE₀_eq : E₀ = E₁ ∪ L₀ := (Finset.sdiff_union_of_subset hL₀_sub).symm
  have hE₀_card : E₀.card = E₁.card + L₀.card := by
    rw [hE₀_eq, Finset.card_union_of_disjoint hdisj]
  dsimp only
  rw [hEqE₁]
  let φ : Finset β → Finset β × Finset β := fun S ↦ (S \ L₀, S ∩ L₀)
  let φ_inv : Finset β × Finset β → Finset β := fun p ↦ p.1 ∪ p.2
  have hbij :
      (∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ P (S : Set β)),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card)) =
      ∑ p ∈ (E₁.powerset.filter fun S₁ : Finset β ↦ Q (S₁ : Set β)) ×ˢ L₀.powerset,
        ((1 - (Polynomial.X : Polynomial ℤ)) ^ p.1.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₁.card - p.1.card)) *
          ((1 - (Polynomial.X : Polynomial ℤ)) ^ p.2.card *
            (Polynomial.X : Polynomial ℤ) ^ (L₀.card - p.2.card)) := by
    refine Finset.sum_nbij' φ φ_inv (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S _ ↦ ?_)
      (fun p hp ↦ ?_) (fun S hS ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
      have hS_sub : (S : Set β) ⊆ E(G) := hE₀ ▸ Finset.coe_subset.mpr hS.1
      have hSL : ((S \ L₀ : Finset β) : Set β) = (S : Set β) \ L := by
        rw [Finset.coe_sdiff, hL₀_coe]
      exact ⟨⟨Finset.sdiff_subset_sdiff hS.1 Subset.rfl,
        hSL ▸ (hPQ (S : Set β) hS_sub).mp hS.2⟩, Finset.inter_subset_right⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hsub : p.1 ∪ p.2 ⊆ E₀ :=
        Finset.union_subset (hp.1.1.trans Finset.sdiff_subset) (hp.2.trans hL₀_sub)
      have hsub' : ((p.1 ∪ p.2 : Finset β) : Set β) ⊆ E(G) :=
        hE₀ ▸ Finset.coe_subset.mpr hsub
      refine ⟨hsub, ?_⟩
      have hdiff : ((p.1 ∪ p.2 : Finset β) : Set β) \ L = (p.1 : Set β) := by
        rw [← hL₀_coe, ← Finset.coe_sdiff]
        congr 1
        have hd : Disjoint p.1 L₀ := Finset.disjoint_of_subset_left hp.1.1 hdisj
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hd,
          Finset.sdiff_eq_empty_iff_subset.mpr hp.2, Finset.union_empty]
      exact (hPQ ((p.1 ∪ p.2 : Finset β) : Set β) hsub').mpr (hdiff ▸ hp.1.2)
    · dsimp [φ, φ_inv]
      exact Finset.sdiff_union_inter S L₀
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
      dsimp [φ, φ_inv]
      have hd1 : Disjoint p.1 L₀ := Finset.disjoint_of_subset_left hp.1.1 hdisj
      ext x
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxL⟩
          · exact hx
          · exact False.elim (hxL (hp.2 hx))
        · intro hx
          exact ⟨Or.inl hx, Finset.disjoint_left.mp hd1 hx⟩
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxL⟩
          · exact False.elim (Finset.disjoint_left.mp hd1 hx hxL)
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, hp.2 hx⟩
    · rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hdisj_φ : Disjoint (S \ L₀) (S ∩ L₀) := Finset.disjoint_sdiff_inter S L₀
      have hcardS : S.card = (S \ L₀).card + (S ∩ L₀).card := by
        rw [← Finset.card_union_of_disjoint hdisj_φ, Finset.sdiff_union_inter]
      have hle₁ : (S \ L₀).card ≤ E₁.card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff hS.1 Subset.rfl)
      have hle₂ : (S ∩ L₀).card ≤ L₀.card := Finset.card_le_card Finset.inter_subset_right
      have hsub : E₀.card - S.card = (E₁.card - (S \ L₀).card) + (L₀.card - (S ∩ L₀).card) := by
        omega
      dsimp [φ]
      rw [hsub, hcardS, pow_add, pow_add]
      ring
  have hprod :
      (∑ p ∈ (E₁.powerset.filter fun S₁ : Finset β ↦ Q (S₁ : Set β)) ×ˢ L₀.powerset,
        ((1 - (Polynomial.X : Polynomial ℤ)) ^ p.1.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₁.card - p.1.card)) *
          ((1 - (Polynomial.X : Polynomial ℤ)) ^ p.2.card *
            (Polynomial.X : Polynomial ℤ) ^ (L₀.card - p.2.card))) =
      (∑ S₁ ∈ E₁.powerset.filter fun S₁ : Finset β ↦ Q (S₁ : Set β),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S₁.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₁.card - S₁.card)) *
      (∑ S₂ ∈ L₀.powerset,
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S₂.card *
          (Polynomial.X : Polynomial ℤ) ^ (L₀.card - S₂.card)) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]
  rw [hbij, hprod, Finset.sum_pow_mul_eq_add_pow (1 - (Polynomial.X : Polynomial ℤ))
    Polynomial.X L₀, sub_add_cancel, one_pow, mul_one]

/-- Deleting any subset of loops from a finite-edge multigraph leaves its all-terminal reliability
polynomial unchanged. -/
theorem reliabilityPoly_deleteEdges_of_subset_loops {G : Graph α β} [Finite E(G)] {L : Set β}
    (hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x})
    [Finite E(G.deleteEdges L)] :
    (G.deleteEdges L).reliabilityPoly = G.reliabilityPoly := by
  rw [reliabilityPoly_def, reliabilityPoly_def]
  exact (sum_pow_mul_deleteEdges_of_subset_loops hL
    (fun S ↦ (G.restrict S).Connected) (fun S₁ ↦ ((G.deleteEdges L).restrict S₁).Connected)
    fun S _ ↦ restrict_connected_iff_of_subset_loops hL).symm

/-- Deleting a single loop edge leaves the all-terminal reliability polynomial unchanged. -/
theorem reliabilityPoly_deleteEdges_singleton_of_isLoopAt {G : Graph α β} [Finite E(G)] {e : β}
    {x : α} (he : G.IsLoopAt e x) [Finite E(G.deleteEdges {e})] :
    (G.deleteEdges {e}).reliabilityPoly = G.reliabilityPoly := by
  refine G.reliabilityPoly_deleteEdges_of_subset_loops ?_
  intro f hf
  rw [mem_singleton_iff] at hf
  subst hf
  exact ⟨he.edge_mem, x, he⟩

/-- Deleting any subset of loops from a finite-edge multigraph leaves its split reliability
polynomial unchanged. -/
theorem splitReliabilityPoly_deleteEdges_of_subset_loops {H : Graph α β} [Finite E(H)]
    {u v : α} {L : Set β} (hL : L ⊆ {e ∈ E(H) | ∃ x, H.IsLoopAt e x})
    [Finite E(H.deleteEdges L)] :
    (H.deleteEdges L).splitReliabilityPoly u v = H.splitReliabilityPoly u v := by
  rw [splitReliabilityPoly_def, splitReliabilityPoly_def]
  exact (sum_pow_mul_deleteEdges_of_subset_loops hL
    (fun S ↦ H.IsSplitEdgeSet u v S) (fun S₁ ↦ (H.deleteEdges L).IsSplitEdgeSet u v S₁)
    fun _ hS ↦ restrict_isSplitEdgeSet_iff_of_subset_loops hL hS).symm

/-- Deleting a single loop edge leaves the split reliability polynomial unchanged. -/
theorem splitReliabilityPoly_deleteEdges_singleton_of_isLoopAt {H : Graph α β} [Finite E(H)]
    {u v : α} {e : β} {x : α} (he : H.IsLoopAt e x) [Finite E(H.deleteEdges {e})] :
    (H.deleteEdges {e}).splitReliabilityPoly u v = H.splitReliabilityPoly u v := by
  refine H.splitReliabilityPoly_deleteEdges_of_subset_loops ?_
  intro f hf
  rw [mem_singleton_iff] at hf
  subst hf
  exact ⟨he.edge_mem, x, he⟩

/-- For any connected finite-edge multigraph `G`, `G.reliabilityPoly.eval 0 = 1`. -/
theorem Connected.eval_zero_reliabilityPoly {G : Graph α β} [Finite E(G)] (hG : G.Connected) :
    G.reliabilityPoly.eval 0 = 1 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  rw [G.reliabilityPoly_eq_sum hE₀, Polynomial.eval_finsetSum]
  have hmem : E₀ ∈ E₀.powerset.filter
      (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Subset.rfl, ?_⟩
    rwa [hE₀, G.restrict_self]
  rw [Finset.sum_eq_single E₀]
  · simp
  · intro S hS hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hlt : S.card < E₀.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS.1, hne⟩)
    have hpos : E₀.card - S.card ≠ 0 := by omega
    simp [hpos]
  · intro hnot
    exact False.elim (hnot hmem)

/-- For any connected finite-edge multigraph `G` and any commutative ring `R`,
`G.reliability 0 = 1`. -/
theorem Connected.reliability_zero {G : Graph α β} [Finite E(G)] (hG : G.Connected)
    {R : Type*} [CommRing R] :
    G.reliability (0 : R) = 1 := by
  have h := G.reliability_intCast (R := R) 0
  rw [Int.cast_zero, hG.eval_zero_reliabilityPoly, Int.cast_one] at h
  exact h

/-- For a loopless finite-edge multigraph `G` with at least one edge,
`G.reliabilityPoly.eval 1 = 0`. -/
theorem eval_one_reliabilityPoly_eq_zero {G : Graph α β} [Finite E(G)]
    [G.Loopless] (hE : E(G).Nonempty) :
    G.reliabilityPoly.eval 1 = 0 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  rw [G.reliabilityPoly_eq_sum hE₀, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hSne : S ≠ ∅ := by
    rintro rfl
    have hconn := hS.2
    have hno : G.restrict ((∅ : Finset β) : Set β) = Graph.noEdge V(G) β := by
      ext <;> simp
    rw [hno] at hconn
    obtain ⟨u, hu, v, hv, huv⟩ := G.vertexSet_nontrivial_of_edgeSet_nonempty_of_loopless hE
    obtain ⟨-, ⟨p⟩⟩ :=
      reachable_def.mp (hconn.reachable (by simpa using hu) (by simpa using hv))
    cases p with
    | nil => exact huv rfl
    | cons _ h _ => exact h
  have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hSne)
  simp [hpos]

/-- For a connected finite-edge multigraph `G` on at most one vertex,
`G.reliabilityPoly.eval 1 = 1`. -/
theorem Connected.eval_one_reliabilityPoly_eq_one_of_subsingleton {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) (hV : V(G).Subsingleton) :
    G.reliabilityPoly.eval 1 = 1 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  rw [G.reliabilityPoly_eq_sum hE₀, Polynomial.eval_finsetSum]
  have hmem :
      ∅ ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset E₀, ?_⟩
    obtain ⟨x, hx⟩ := hG.nonempty
    exact connected_of_vertexSet_eq_singleton
      (by simpa [vertexSet_restrict] using hV.eq_singleton_of_mem hx)
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hSne
    have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hSne)
    simp [hpos]
  · intro hnot
    exact False.elim (hnot hmem)

/-- If `E(H)` itself is a split edge set for `(u, v)`, then
`(H.splitReliabilityPoly u v).eval 0 = 1`. -/
theorem eval_zero_splitReliabilityPoly_of_isSplitEdgeSet {H : Graph α β} [Finite E(H)]
    {u v : α} (hsplit : H.IsSplitEdgeSet u v E(H)) :
    (H.splitReliabilityPoly u v).eval 0 = 1 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliabilityPoly_eq_sum u v hE₀, Polynomial.eval_finsetSum]
  have hmem : E₀ ∈ E₀.powerset.filter (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Subset.rfl, hE₀.symm ▸ hsplit⟩
  rw [Finset.sum_eq_single E₀]
  · simp
  · intro S hS hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hlt : S.card < E₀.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS.1, hne⟩)
    have hpos : E₀.card - S.card ≠ 0 := by omega
    simp [hpos]
  · intro hnot
    exact False.elim (hnot hmem)

/-- If `E(H)` is not a split edge set for `(u, v)`, then `(H.splitReliabilityPoly u v).eval 0 = 0`.
-/
theorem eval_zero_splitReliabilityPoly_of_not_isSplitEdgeSet {H : Graph α β} [Finite E(H)]
    {u v : α} (hnot : ¬ H.IsSplitEdgeSet u v E(H)) :
    (H.splitReliabilityPoly u v).eval 0 = 0 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliabilityPoly_eq_sum u v hE₀, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hne : S ≠ E₀ := by
    rintro rfl
    exact hnot (hE₀ ▸ hS.2)
  have hlt : S.card < E₀.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS.1, hne⟩)
  have hpos : E₀.card - S.card ≠ 0 := by omega
  simp [hpos]

/-- For any connected finite-edge multigraph `H`, `(H.splitReliabilityPoly u v).eval 0 = 0`. -/
theorem Connected.eval_zero_splitReliabilityPoly {H : Graph α β} [Finite E(H)] (hH : H.Connected)
    (u v : α) :
    (H.splitReliabilityPoly u v).eval 0 = 0 := by
  refine H.eval_zero_splitReliabilityPoly_of_not_isSplitEdgeSet ?_
  intro hsp
  rw [isSplitEdgeSet_def] at hsp
  have hcnt := hsp.2.2.2.1
  rw [H.restrict_self, componentCount_eq_one_iff.mpr hH] at hcnt
  omega

/-- For any connected finite-edge multigraph `H` and any commutative ring `R`,
`H.splitReliability u v 0 = 0`. -/
theorem Connected.splitReliability_zero {H : Graph α β} [Finite E(H)] (hH : H.Connected)
    (u v : α) {R : Type*} [CommRing R] :
    H.splitReliability u v (0 : R) = 0 := by
  have h := H.splitReliability_intCast u v (R := R) 0
  rw [Int.cast_zero, hH.eval_zero_splitReliabilityPoly u v, Int.cast_zero] at h
  exact h

private theorem isSplitEdgeSet_empty_iff {H : Graph α β} {u v : α} :
    H.IsSplitEdgeSet u v ∅ ↔ u ≠ v ∧ u ∈ V(H) ∧ v ∈ V(H) ∧ V(H) = {u, v} := by
  rw [isSplitEdgeSet_def]
  constructor
  · rintro ⟨hu, hv, -, hcnt, hnr⟩
    have huv : u ≠ v := fun heq ↦ hnr (heq ▸ Reachable.refl (by simpa using hu))
    refine ⟨huv, hu, hv, Set.ext fun w ↦ ?_⟩
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hall := ((H.isSplitEdgeSet_iff_forall_reachable_or hu hv).mp
        ((H.isSplitEdgeSet_def u v ∅).mpr ⟨hu, hv, empty_subset E(H), hcnt, hnr⟩)).2.2 w hw
      rcases hall with hr | hr <;> obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr <;> cases p with
      | nil => simp
      | cons _ h _ => exact False.elim (by simpa using h.1)
    · rcases hw with rfl | rfl <;> assumption
  · rintro ⟨huv, hu, hv, hV⟩
    refine ⟨hu, hv, empty_subset E(H), ?_, ?_⟩
    · have hno : H.restrict (∅ : Set β) = Graph.noEdge {u, v} β := by
        refine Graph.ext (by simpa using hV) fun e x y ↦ ?_
        simp
      rw [hno, componentCount_noEdge, Set.ncard_pair huv]
    · intro hr
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
      cases p with
      | nil => exact huv rfl
      | cons _ h _ => exact False.elim (by simpa using h.1)

/-- If `u ≠ v` and `V(H) = {u, v}`, then `(H.splitReliabilityPoly u v).eval 1 = 1`. -/
theorem eval_one_splitReliabilityPoly_eq_one_of_vertexSet_eq {H : Graph α β} [Finite E(H)]
    {u v : α} (huv : u ≠ v) (hV : V(H) = {u, v}) :
    (H.splitReliabilityPoly u v).eval 1 = 1 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliabilityPoly_eq_sum u v hE₀, Polynomial.eval_finsetSum]
  have hmem : ∅ ∈ E₀.powerset.filter (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset E₀, ?_⟩
    rw [Finset.coe_empty]
    exact isSplitEdgeSet_empty_iff.mpr ⟨huv, hV ▸ mem_insert u {v}, hV ▸ mem_insert_of_mem u rfl,
      hV⟩
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hSne
    have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hSne)
    simp [hpos]
  · intro hnot
    exact False.elim (hnot hmem)

/-- If `V(H)` is finite of cardinality `2` and `u ≠ v ∈ V(H)`, then
`(H.splitReliabilityPoly u v).eval 1 = 1`. -/
theorem eval_one_splitReliabilityPoly_eq_one_of_ncard_eq_two {H : Graph α β} [Finite V(H)]
    [Finite E(H)] {u v : α} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (hcard : V(H).ncard = 2) :
    (H.splitReliabilityPoly u v).eval 1 = 1 := by
  refine H.eval_one_splitReliabilityPoly_eq_one_of_vertexSet_eq huv ?_
  refine (Set.eq_of_subset_of_ncard_le (s := {u, v}) (t := V(H)) ?_
    (by rw [hcard, Set.ncard_pair huv]) (Set.toFinite V(H))).symm
  rintro x (rfl | rfl) <;> assumption

/-- If `H` has a vertex outside `{u, v}`, then `(H.splitReliabilityPoly u v).eval 1 = 0`. -/
theorem eval_one_splitReliabilityPoly_eq_zero_of_exists_ne {H : Graph α β} [Finite E(H)]
    {u v : α} (hw : ∃ w ∈ V(H), w ≠ u ∧ w ≠ v) :
    (H.splitReliabilityPoly u v).eval 1 = 0 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliabilityPoly_eq_sum u v hE₀, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hSne : S ≠ ∅ := by
    rintro rfl
    rw [Finset.coe_empty, isSplitEdgeSet_empty_iff] at hS
    obtain ⟨w, hwV, hwu, hwv⟩ := hw
    rw [hS.2.2.2.2] at hwV
    exact hwV.elim hwu hwv
  have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hSne)
  simp [hpos]

/-- If `3 ≤ V(H).ncard`, then `(H.splitReliabilityPoly u v).eval 1 = 0`. -/
theorem eval_one_splitReliabilityPoly_eq_zero_of_three_le_ncard {H : Graph α β} [Finite E(H)]
    {u v : α} (hcard : 3 ≤ V(H).ncard) :
    (H.splitReliabilityPoly u v).eval 1 = 0 := by
  classical
  refine H.eval_one_splitReliabilityPoly_eq_zero_of_exists_ne ?_
  by_contra hnot
  push Not at hnot
  have hsub : V(H) ⊆ {u, v} := fun w hw ↦ by
    by_cases hwu : w = u
    · exact Or.inl hwu
    · exact Or.inr (hnot w hw hwu)
  have hle : V(H).ncard ≤ ({u, v} : Set α).ncard := Set.ncard_le_ncard hsub (Set.toFinite {u, v})
  have hpair : ({u, v} : Set α).ncard ≤ 2 := by
    rw [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
    exact Finset.card_le_two
  omega

/-- For any connected finite-edge multigraph `G` and `q ∈ [0, 1)`, `0 < G.reliability q`. -/
theorem Connected.reliability_pos_of_mem_Ico {G : Graph α β} [Finite E(G)] (hG : G.Connected)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < G.reliability q := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  rw [G.reliability_eq_sum q hE₀]
  have hmem :
      E₀ ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Subset.rfl, ?_⟩
    rwa [hE₀, G.restrict_self]
  refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨E₀, hmem, ?_⟩
  · have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
    positivity
  · have h1q : 0 < 1 - q := sub_pos.mpr hq1
    simp only [Nat.sub_self, pow_zero, mul_one]
    positivity

/-- For any finite-edge multigraph `G` and `q ∈ [0, 1]`, `0 ≤ G.reliability q`. -/
theorem reliability_nonneg_of_mem_Icc {G : Graph α β} [Finite E(G)]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ G.reliability q := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  rw [G.reliability_eq_sum q hE₀]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  positivity

/-- For any finite-edge multigraph `H`, terminals `u, v`, and `q ∈ [0, 1]`,
`0 ≤ H.splitReliability u v q`. -/
theorem splitReliability_nonneg_of_mem_Icc {H : Graph α β} [Finite E(H)] (u v : α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ H.splitReliability u v q := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliability_eq_sum u v q hE₀]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  positivity

/-- For any connected finite-edge multigraph `H`, distinct terminals `u ≠ v ∈ V(H)`, and
`q ∈ (0, 1)`, `0 < H.splitReliability u v q`. -/
theorem Connected.splitReliability_pos_of_mem_Ioo {H : Graph α β} [Finite E(H)]
    (hH : H.Connected) {u v : α} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < H.splitReliability u v q := by
  classical
  obtain ⟨T, hT⟩ := hH.exists_isSpanningTree
  obtain ⟨p, hp⟩ := (hT.isTree.connected.reachable
    (hT.vertexSet_eq.symm ▸ hu) (hT.vertexSet_eq.symm ▸ hv)).exists_isPath
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ z _ e h p' =>
    have heT : e ∈ E(T) := h.edge_mem
    have hEfin : E(T).Finite := (Set.toFinite E(H)).subset hT.le.edgeSet_mono
    let S₀ : Finset β := hEfin.toFinset.erase e
    let E₀ : Finset β := (Set.toFinite E(H)).toFinset
    have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
    have hS₀_coe : (S₀ : Set β) = E(T) \ {e} := by
      rw [Finset.coe_erase, Set.Finite.coe_toFinset]
    have hrestrict_eq : H.restrict (S₀ : Set β) = T.deleteEdges {e} := by
      refine Graph.ext (by simp [hT.vertexSet_eq]) fun f x y ↦ ?_
      rw [restrict_isLink, deleteEdges_isLink, hS₀_coe, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨hfT, hfe⟩, hfH⟩ ↦ ?_,
        fun ⟨hfT, hfe⟩ ↦ ⟨⟨hfT.edge_mem, hfe⟩, hfT.mono hT.le⟩⟩
      obtain ⟨a, b, hab⟩ := T.exists_isLink_of_mem_edgeSet hfT
      rcases (hab.mono hT.le).eq_and_eq_or_eq_and_eq hfH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, hfe⟩
      · exact ⟨hab.symm, hfe⟩
    have hbridge : T.IsBridge e := hT.isTree.isForest.isBridge heT
    have hcompT : Finite T.ConnectedComponent :=
      Nat.finite_of_card_ne_zero
        (by rw [← componentCount_def, componentCount_eq_one_iff.mpr hT.isTree.connected]; omega)
    have hcnt2 : (T.deleteEdges {e}).componentCount = 2 := by
      rw [hbridge.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hT.isTree.connected]
    have he_not_p' : e ∉ p'.edges := by
      have hnd := (Walk.isTrail_def _).mp hp.isTrail
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hp'_del : ((T.deleteEdges {e}).Walk z v) := by
      refine p'.transfer deleteEdges_le fun f hf ↦ ?_
      refine ⟨p'.edges_subset_edgeSet hf, ?_⟩
      intro hfe
      exact he_not_p' (hfe ▸ hf)
    have hrzv : (T.deleteEdges {e}).Reachable z v :=
      hp'_del.reachable (by simpa using h.right_mem)
    have hnuz : ¬ (T.deleteEdges {e}).Reachable u z :=
      h.isBridge_iff_not_reachable_deleteEdges.mp hbridge
    have hnuv : ¬ (T.deleteEdges {e}).Reachable u v := fun huvr ↦
      hnuz (huvr.trans hrzv.symm)
    have hS₀_sub : S₀ ⊆ E₀ := by
      intro f hf
      rw [← Finset.mem_coe, hE₀]
      have hfS : f ∈ (S₀ : Set β) := hf
      rw [hS₀_coe] at hfS
      exact hT.le.edgeSet_mono hfS.1
    have hsplit : H.IsSplitEdgeSet u v (S₀ : Set β) := by
      rw [isSplitEdgeSet_def]
      refine ⟨hu, hv, ?_, ?_, ?_⟩
      · rw [← hE₀]
        exact Finset.coe_subset.mpr hS₀_sub
      · rwa [hrestrict_eq]
      · rwa [hrestrict_eq]
    rw [H.splitReliability_eq_sum u v q hE₀]
    refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨S₀, ?_, ?_⟩
    · have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
      positivity
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀_sub, hsplit⟩
    · have h1q : 0 < 1 - q := sub_pos.mpr hq1
      positivity

end LoopInvarianceAndEvaluations

end Graph

namespace SimpleGraph

section SimpleGraphReliability

variable {V : Type*}

/-- The **all-terminal reliability polynomial** `R(G; q) ∈ ℤ[X]` of a simple graph `G` on a
finite vertex type `V`, defined via `Graph.ofSimpleGraph G`. -/
noncomputable def reliabilityPoly (G : SimpleGraph V) [Finite V] : Polynomial ℤ :=
  (Graph.ofSimpleGraph G).reliabilityPoly

/-- Definitional characterization of `SimpleGraph.reliabilityPoly`. -/
theorem reliabilityPoly_def (G : SimpleGraph V) [Finite V] :
    G.reliabilityPoly = (Graph.ofSimpleGraph G).reliabilityPoly := by
  rw [reliabilityPoly]

/-- Evaluation of `G.reliabilityPoly` at `q : R` in any commutative ring `R`. -/
noncomputable def reliability (G : SimpleGraph V) [Finite V] {R : Type*} [CommRing R] (q : R) : R :=
  (Graph.ofSimpleGraph G).reliability q

/-- Definitional characterization of `SimpleGraph.reliability`. -/
theorem reliability_def (G : SimpleGraph V) [Finite V] {R : Type*} [CommRing R] (q : R) :
    G.reliability q = (Graph.ofSimpleGraph G).reliability q := by
  rw [reliability]

/-- The **split reliability polynomial** `S(H; u, v; q) ∈ ℤ[X]` of a simple graph `H` on a finite
vertex type `V` for terminals `u, v : V`. -/
noncomputable def splitReliabilityPoly (H : SimpleGraph V) [Finite V] (u v : V) : Polynomial ℤ :=
  (Graph.ofSimpleGraph H).splitReliabilityPoly u v

/-- Definitional characterization of `SimpleGraph.splitReliabilityPoly`. -/
theorem splitReliabilityPoly_def (H : SimpleGraph V) [Finite V] (u v : V) :
    H.splitReliabilityPoly u v = (Graph.ofSimpleGraph H).splitReliabilityPoly u v := by
  rw [splitReliabilityPoly]

/-- Evaluation of `H.splitReliabilityPoly u v` at `q : R` in any commutative ring `R`. -/
noncomputable def splitReliability (H : SimpleGraph V) [Finite V] (u v : V) {R : Type*}
    [CommRing R] (q : R) : R :=
  (Graph.ofSimpleGraph H).splitReliability u v q

/-- Definitional characterization of `SimpleGraph.splitReliability`. -/
theorem splitReliability_def (H : SimpleGraph V) [Finite V] (u v : V) {R : Type*}
    [CommRing R] (q : R) :
    H.splitReliability u v q = (Graph.ofSimpleGraph H).splitReliability u v q := by
  rw [splitReliability]

private theorem ofSimpleGraph_restrict_connected_iff {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) :
    ((Graph.ofSimpleGraph G).restrict S).Connected ↔ (fromEdgeSet S).Connected := by
  have hdel : G.deleteEdges (G.edgeSet \ S) = fromEdgeSet S := by
    ext x y
    simp only [deleteEdges_adj, fromEdgeSet_adj, mem_sdiff, mem_edgeSet, not_and, not_not]
    constructor
    · rintro ⟨hadj, hmem⟩
      refine ⟨hmem hadj, hadj.ne⟩
    · rintro ⟨hxy, _⟩
      exact ⟨G.mem_edgeSet.mp (hS hxy), fun _ ↦ hxy⟩
  have hgr : (Graph.ofSimpleGraph G).restrict S = Graph.ofSimpleGraph (fromEdgeSet S) := by
    rw [Graph.restrict_eq_deleteEdges, Graph.edgeSet_ofSimpleGraph, Graph.ofSimpleGraph_deleteEdges,
      hdel]
  rw [hgr, ← Graph.componentCount_eq_one_iff, Graph.componentCount_ofSimpleGraph,
    SimpleGraph.card_connectedComponent_eq_one_iff]

/-- Expansion of `SimpleGraph.reliabilityPoly` as a sum over `S ∈ G.edgeFinset.powerset` whose
spanning edge-induced subgraph `fromEdgeSet (S : Set (Sym2 V))` is connected. -/
theorem reliabilityPoly_eq_sum (G : SimpleGraph V) [Finite V] [Fintype G.edgeSet]
    [inst : DecidablePred fun S : Finset (Sym2 V) ↦ (fromEdgeSet (S : Set (Sym2 V))).Connected] :
    G.reliabilityPoly =
      ∑ S ∈ G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
          (fromEdgeSet (S : Set (Sym2 V))).Connected),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (G.edgeFinset.card - S.card) := by
  classical
  have hE : (G.edgeFinset : Set (Sym2 V)) = E(Graph.ofSimpleGraph G) := by
    rw [coe_edgeFinset, Graph.edgeSet_ofSimpleGraph]
  rw [reliabilityPoly_def, (Graph.ofSimpleGraph G).reliabilityPoly_eq_sum hE]
  have hfilt :
      (G.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
          ((Graph.ofSimpleGraph G).restrict (S : Set (Sym2 V))).Connected) =
        G.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
          (fromEdgeSet (S : Set (Sym2 V))).Connected := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, and_congr_right_iff]
    intro hS
    have hSE : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [← coe_edgeFinset]
      exact Finset.coe_subset.mpr hS
    exact ofSimpleGraph_restrict_connected_iff hSE
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  convert hfilt

/-- Lift a simple-graph isomorphism `G ≃g H` to a multigraph isomorphism
`Graph.ofSimpleGraph G ≃ Graph.ofSimpleGraph H`. -/
private def Iso.toGraphIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    Graph.Iso (Graph.ofSimpleGraph G) (Graph.ofSimpleGraph H) where
  vertexEquiv :=
    (Equiv.Set.univ V).trans f.toEquiv |>.trans (Equiv.Set.univ W).symm
  edgeEquiv :=
    (Graph.ofSimpleGraphEdgeSetEquiv G).trans
      { toFun := f.toHom.mapEdgeSet
        invFun := f.symm.toHom.mapEdgeSet
        left_inv := fun e ↦ Subtype.ext <| by
          simp only [Hom.mapEdgeSet_coe]
          change Sym2.map f.symm (Sym2.map f (e : Sym2 V)) = (e : Sym2 V)
          rw [Sym2.map_map]
          have hid : (⇑f.symm ∘ ⇑f : V → V) = id := funext fun x ↦ f.left_inv x
          rw [hid, Sym2.map_id, id]
        right_inv := fun e ↦ Subtype.ext <| by
          simp only [Hom.mapEdgeSet_coe]
          change Sym2.map f (Sym2.map f.symm (e : Sym2 W)) = (e : Sym2 W)
          rw [Sym2.map_map]
          have hid : (⇑f ∘ ⇑f.symm : W → W) = id := funext fun y ↦ f.right_inv y
          rw [hid, Sym2.map_id, id] } |>.trans
      (Graph.ofSimpleGraphEdgeSetEquiv H).symm
  map_isLink_iff e x y := by
    simp only [Equiv.trans_apply, Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply,
      Graph.ofSimpleGraph_isLink, Equiv.coe_fn_mk, Hom.mapEdgeSet_coe,
      Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]
    change Sym2.map f (e : Sym2 V) = s(f (x : V), f (y : V)) ∧ _ ↔
      (e : Sym2 V) = s((x : V), (y : V)) ∧ (e : Sym2 V) ∈ G.edgeSet
    have hmap : Sym2.map f (e : Sym2 V) = s(f (x : V), f (y : V)) ↔
        (e : Sym2 V) = s((x : V), (y : V)) := by
      rw [← Sym2.map_mk f (x : V) (y : V)]
      exact (Sym2.map.injective f.injective).eq_iff
    refine ⟨fun ⟨h1, _⟩ ↦ ⟨hmap.mp h1, e.property⟩, fun ⟨h1, _⟩ ↦ ⟨hmap.mpr h1, ?_⟩⟩
    exact f.toHom.map_mem_edgeSet e.property

/-- Simple-graph isomorphisms preserve `SimpleGraph.reliabilityPoly`. -/
theorem Iso.reliabilityPoly_eq {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.reliabilityPoly = H.reliabilityPoly :=
  f.toGraphIso.reliabilityPoly_eq

/-- Simple-graph isomorphisms preserve `SimpleGraph.reliability`. -/
theorem Iso.reliability_eq {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {R : Type*} [CommRing R] (q : R) :
    G.reliability q = H.reliability q :=
  f.toGraphIso.reliability_eq q

/-- Simple-graph isomorphisms preserve `SimpleGraph.splitReliabilityPoly`. -/
theorem Iso.splitReliabilityPoly_eq {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u v : V) :
    G.splitReliabilityPoly u v = H.splitReliabilityPoly (f u) (f v) :=
  f.toGraphIso.splitReliabilityPoly_eq ⟨u, trivial⟩ ⟨v, trivial⟩

/-- Simple-graph isomorphisms preserve `SimpleGraph.splitReliability`. -/
theorem Iso.splitReliability_eq {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u v : V)
    {R : Type*} [CommRing R] (q : R) :
    G.splitReliability u v q = H.splitReliability (f u) (f v) q :=
  f.toGraphIso.splitReliability_eq ⟨u, trivial⟩ ⟨v, trivial⟩ q

end SimpleGraphReliability

end SimpleGraph

namespace Graph

section BaseGraphFormulas

variable {α : Type u} {β : Type v}

/-- An isolated vertex has all-terminal reliability polynomial `1`. -/
@[simp]
theorem reliabilityPoly_noEdge_singleton (x : α) (β : Type*)
    [Finite E(Graph.noEdge {x} β)] :
    (Graph.noEdge {x} β).reliabilityPoly = 1 := by
  classical
  have hE : ((∅ : Finset β) : Set β) = E(Graph.noEdge {x} β) := by simp
  rw [(Graph.noEdge {x} β).reliabilityPoly_eq_sum hE]
  have hfilt :
      (∅ : Finset β).powerset.filter
        (fun S : Finset β ↦ ((Graph.noEdge {x} β).restrict (S : Set β)).Connected) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
    subst h
    exact connected_of_vertexSet_eq_singleton (x := x) (by simp)
  rw [hfilt, Finset.sum_singleton]
  simp

private theorem restrict_banana {u v : α} (F S : Set β) :
    (Graph.banana u v F).restrict S = Graph.banana u v (F ∩ S) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [restrict_isLink, banana_isLink, mem_inter_iff]
  tauto

/-- The all-terminal reliability polynomial of the banana multigraph `Graph.banana u v F` on two
distinct vertices `u ≠ v` with finite edge set `F` is `1 - X ^ F.ncard`. -/
theorem reliabilityPoly_banana {u v : α} (huv : u ≠ v) {F : Set β} [Finite F]
    [Finite E(Graph.banana u v F)] :
    (Graph.banana u v F).reliabilityPoly = 1 - (Polynomial.X : Polynomial ℤ) ^ F.ncard := by
  classical
  let F₀ : Finset β := (Set.toFinite F).toFinset
  have hF₀ : (F₀ : Set β) = F := Set.Finite.coe_toFinset _
  have hE : (F₀ : Set β) = E(Graph.banana u v F) := by simpa using hF₀
  have hncard : F₀.card = F.ncard := by
    rw [← Set.ncard_coe_finset, hF₀]
  rw [(Graph.banana u v F).reliabilityPoly_eq_sum hE]
  have hfilt :
      (F₀.powerset.filter
        fun S : Finset β ↦ ((Graph.banana u v F).restrict (S : Set β)).Connected) =
        F₀.powerset.erase ∅ := by
    ext S
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
    refine ⟨fun ⟨hSF, hconn⟩ ↦ ⟨?_, hSF⟩, fun ⟨hSne, hSF⟩ ↦ ⟨hSF, ?_⟩⟩
    · rintro rfl
      rw [Finset.coe_empty, restrict_banana, inter_empty, banana_empty] at hconn
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hconn.reachable (x := u) (y := v) (by simp) (by simp))
      cases p with
      | nil => exact huv rfl
      | cons _ h _ => exact h
    · have hS_sub : (S : Set β) ⊆ F := hF₀ ▸ Finset.coe_subset.mpr hSF
      rw [restrict_banana, inter_eq_self_of_subset_right hS_sub, ← componentCount_eq_one_iff]
      exact componentCount_banana (Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp hSne))
  rw [hfilt]
  have hsum := Finset.sum_pow_mul_eq_add_pow (1 - (Polynomial.X : Polynomial ℤ)) Polynomial.X F₀
  have hadd_erase := Finset.add_sum_erase F₀.powerset
    (fun S : Finset β ↦ (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
      (Polynomial.X : Polynomial ℤ) ^ (F₀.card - S.card))
    (Finset.empty_mem_powerset F₀)
  simp only [sub_add_cancel, one_pow] at hsum
  simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_mul] at hadd_erase
  rw [← hncard]
  exact eq_sub_of_add_eq' (hadd_erase.trans hsum)

/-- The split reliability polynomial of the banana multigraph `Graph.banana u v F` for distinct
terminals `u ≠ v` with finite edge set `F` is `X ^ F.ncard`. -/
theorem splitReliabilityPoly_banana {u v : α} (huv : u ≠ v) {F : Set β} [Finite F]
    [Finite E(Graph.banana u v F)] :
    (Graph.banana u v F).splitReliabilityPoly u v = (Polynomial.X : Polynomial ℤ) ^ F.ncard := by
  classical
  let F₀ : Finset β := (Set.toFinite F).toFinset
  have hF₀ : (F₀ : Set β) = F := Set.Finite.coe_toFinset _
  have hE : (F₀ : Set β) = E(Graph.banana u v F) := by simpa using hF₀
  have hncard : F₀.card = F.ncard := by
    rw [← Set.ncard_coe_finset, hF₀]
  rw [(Graph.banana u v F).splitReliabilityPoly_eq_sum u v hE]
  have hfilt :
      (F₀.powerset.filter fun S : Finset β ↦ (Graph.banana u v F).IsSplitEdgeSet u v (S : Set β)) =
        {∅} := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hSF, hsplit⟩ ↦ ?_, fun hS ↦ ?_⟩
    · by_contra hSne
      have hS_sub : (S : Set β) ⊆ F := hF₀ ▸ Finset.coe_subset.mpr hSF
      have hSne' : (S : Set β).Nonempty :=
        Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp hSne)
      have hcnt : ((Graph.banana u v F).restrict (S : Set β)).componentCount = 1 := by
        rw [restrict_banana, inter_eq_self_of_subset_right hS_sub]
        exact componentCount_banana hSne'
      have h2 : ((Graph.banana u v F).restrict (S : Set β)).componentCount = 2 := by
        rw [isSplitEdgeSet_def] at hsplit
        exact hsplit.2.2.2.1
      omega
    · subst hS
      refine ⟨Finset.empty_subset F₀, ?_⟩
      rw [isSplitEdgeSet_def]
      refine ⟨by simp, by simp, by simp, ?_, ?_⟩
      · rw [Finset.coe_empty, restrict_banana, inter_empty, banana_empty, componentCount_noEdge,
          Set.ncard_pair huv]
      · intro hr
        rw [Finset.coe_empty, restrict_banana, inter_empty, banana_empty] at hr
        obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
        cases p with
        | nil => exact huv rfl
        | cons _ h _ => exact h
  rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero, Nat.sub_zero, one_mul, hncard]

/-- The all-terminal reliability polynomial of a finite-edge multigraph tree `T` is
`(1 - X) ^ E(T).ncard`. -/
theorem IsTree.reliabilityPoly {T : Graph α β} [Finite E(T)] (hT : T.IsTree) :
    T.reliabilityPoly = (1 - (Polynomial.X : Polynomial ℤ)) ^ E(T).ncard := by
  classical
  let E₀ : Finset β := (Set.toFinite E(T)).toFinset
  have hE₀ : (E₀ : Set β) = E(T) := Set.Finite.coe_toFinset _
  have hncard : E₀.card = E(T).ncard := by rw [← Set.ncard_coe_finset, hE₀]
  rw [T.reliabilityPoly_eq_sum hE₀]
  have hfilt :
      (E₀.powerset.filter fun S : Finset β ↦ (T.restrict (S : Set β)).Connected) = {E₀} := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hSE, hconn⟩ ↦ ?_, fun hS ↦ ?_⟩
    · by_contra hne
      have hss : S ⊂ E₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hSE, hne⟩
      obtain ⟨e, heE₀, heS⟩ := Finset.exists_of_ssubset hss
      have hle : T.restrict (S : Set β) ≤ T.deleteEdges {e} := by
        refine ⟨by simp, fun f x y hf ↦ ?_⟩
        rw [restrict_isLink] at hf
        rw [deleteEdges_isLink, Set.mem_singleton_iff]
        exact ⟨hf.2, fun hfe ↦ heS (hfe ▸ hf.1)⟩
      have hdel_conn : (T.deleteEdges {e}).Connected := by
        rw [connected_iff_forall_reachable]
        refine ⟨by simpa using hT.nonempty, fun x y hx hy ↦ ?_⟩
        rw [vertexSet_deleteEdges] at hx hy
        exact (hconn.reachable (by simpa using hx) (by simpa using hy)).mono hle
      exact hT.not_connected_deleteEdges (hE₀ ▸ heE₀) hdel_conn
    · subst hS
      refine ⟨Subset.rfl, ?_⟩
      rw [hE₀, T.restrict_self]
      exact hT.connected
  rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, hncard]

/-- For a finite multigraph tree `T`, `T.reliabilityPoly = (1 - X) ^ (V(T).ncard - 1)`. -/
theorem IsTree.reliabilityPoly_eq_one_sub_pow_ncard_vertexSet {T : Graph α β}
    [Finite V(T)] [Finite E(T)] (hT : T.IsTree) :
    T.reliabilityPoly = (1 - (Polynomial.X : Polynomial ℤ)) ^ (V(T).ncard - 1) := by
  rw [hT.reliabilityPoly, hT.ncard_vertexSet_eq_ncard_edgeSet_add_one, Nat.add_sub_cancel]

/-- For a finite-edge multigraph tree `T` and ring element `q : R`,
`T.reliability q = (1 - q) ^ E(T).ncard`. -/
theorem IsTree.reliability {T : Graph α β} [Finite E(T)] (hT : T.IsTree)
    {R : Type*} [CommRing R] (q : R) :
    T.reliability q = (1 - q) ^ E(T).ncard := by
  rw [Graph.reliability_def, hT.reliabilityPoly]
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]

end BaseGraphFormulas

end Graph

namespace SimpleGraph

private def completeGraphTwoIsoBanana :
    Graph.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
      (Graph.banana (0 : Fin 2) 1 {s((0 : Fin 2), 1)}) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.val, by obtain ⟨a, _⟩ := x; fin_cases a <;> simp⟩
      invFun := fun x ↦ ⟨x.val, trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  edgeEquiv :=
    { toFun := fun _ ↦ ⟨s((0 : Fin 2), 1), Set.mem_singleton _⟩
      invFun := fun _ ↦ ⟨s((0 : Fin 2), 1), by simp⟩
      left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
        induction e with | mk a b =>
          simp only [Graph.edgeSet_ofSimpleGraph, mem_edgeSet, top_adj] at he
          fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by simp at he; exact he.symm) }
  map_isLink_iff e x y := by
    obtain ⟨e, he⟩ := e
    obtain ⟨x, _⟩ := x
    obtain ⟨y, _⟩ := y
    induction e with | mk a b =>
      simp only [Graph.edgeSet_ofSimpleGraph, mem_edgeSet, top_adj] at he
      simp only [Graph.banana_isLink, Set.mem_singleton_iff, true_and,
        Graph.ofSimpleGraph_isLink, Equiv.coe_fn_mk]
      fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

/-- The all-terminal reliability polynomial of `K₂` (`⊤ : SimpleGraph (Fin 2)`) is `1 - X`. -/
theorem reliabilityPoly_completeGraph_two :
    (⊤ : SimpleGraph (Fin 2)).reliabilityPoly = 1 - Polynomial.X := by
  have : Finite E(Graph.banana (0 : Fin 2) 1 {s((0 : Fin 2), 1)}) := by
    rw [Graph.edgeSet_banana]; infer_instance
  have hiso := completeGraphTwoIsoBanana.reliabilityPoly_eq
  rw [← SimpleGraph.reliabilityPoly_def,
    Graph.reliabilityPoly_banana (by decide : (0 : Fin 2) ≠ 1),
    Set.ncard_singleton, pow_one] at hiso
  exact hiso

/-- The split reliability polynomial of `K₂` (`⊤ : SimpleGraph (Fin 2)`) for terminals `0, 1` is
`X`. -/
theorem splitReliabilityPoly_completeGraph_two :
    (⊤ : SimpleGraph (Fin 2)).splitReliabilityPoly 0 1 = Polynomial.X := by
  have : Finite E(Graph.banana (0 : Fin 2) 1 {s((0 : Fin 2), 1)}) := by
    rw [Graph.edgeSet_banana]; infer_instance
  have hiso := completeGraphTwoIsoBanana.splitReliabilityPoly_eq ⟨0, trivial⟩ ⟨1, trivial⟩
  rw [← SimpleGraph.splitReliabilityPoly_def] at hiso
  change (⊤ : SimpleGraph (Fin 2)).splitReliabilityPoly 0 1 =
      (Graph.banana (0 : Fin 2) 1 {s((0 : Fin 2), 1)}).splitReliabilityPoly 0 1 at hiso
  rw [Graph.splitReliabilityPoly_banana (by decide : (0 : Fin 2) ≠ 1),
    Set.ncard_singleton, pow_one] at hiso
  exact hiso

private lemma pathGraph_three_edgeSet :
    E(Graph.ofSimpleGraph (pathGraph 3)) =
      (({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) := by
  ext e
  induction e with | mk a b =>
    simp only [Graph.edgeSet_ofSimpleGraph, mem_edgeSet, pathGraph_adj, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases a <;> fin_cases b <;> decide

private lemma pathGraph_three_e1_ne_e2 : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide

private lemma pathGraph_three_restrict_not_reachable_of_notMem_e1
    {S : Set (Sym2 (Fin 3))} (hS : s((0 : Fin 3), 1) ∉ S) (hSsub : S ⊆ {s(0, 1), s(1, 2)})
    {y : Fin 3} (hy : y ≠ 0) :
    ¬ ((Graph.ofSimpleGraph (pathGraph 3)).restrict S).Reachable 0 y := by
  intro hr
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  cases p with
  | nil => exact hy rfl
  | @cons _ z _ e he _ =>
    have heS : e ∈ S := he.1
    have heL : (Graph.ofSimpleGraph (pathGraph 3)).IsLink e 0 z := he.2
    rw [Graph.ofSimpleGraph_isLink] at heL
    rcases hSsub heS with rfl | rfl
    · exact hS heS
    · have hz : s((0 : Fin 3), z) = s((1 : Fin 3), 2) := heL.1.symm
      fin_cases z <;> simp at hz

private lemma pathGraph_three_restrict_not_reachable_of_notMem_e2
    {S : Set (Sym2 (Fin 3))} (hS : s((1 : Fin 3), 2) ∉ S) (hSsub : S ⊆ {s(0, 1), s(1, 2)})
    {y : Fin 3} (hy : y ≠ 2) :
    ¬ ((Graph.ofSimpleGraph (pathGraph 3)).restrict S).Reachable 2 y := by
  intro hr
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  cases p with
  | nil => exact hy rfl
  | @cons _ z _ e he _ =>
    have heS : e ∈ S := he.1
    have heL : (Graph.ofSimpleGraph (pathGraph 3)).IsLink e 2 z := he.2
    rw [Graph.ofSimpleGraph_isLink] at heL
    rcases hSsub heS with rfl | rfl
    · have hz : s((2 : Fin 3), z) = s((0 : Fin 3), 1) := heL.1.symm
      fin_cases z <;> simp at hz
    · exact hS heS

/-- The all-terminal reliability polynomial of the path graph `P₃` (`pathGraph 3`) is `(1 - X) ^ 2`.
-/
theorem reliabilityPoly_pathGraph_three :
    (pathGraph 3).reliabilityPoly = (1 - Polynomial.X) ^ 2 := by
  classical
  let e₁ : Sym2 (Fin 3) := s(0, 1)
  let e₂ : Sym2 (Fin 3) := s(1, 2)
  let E₀ : Finset (Sym2 (Fin 3)) := {e₁, e₂}
  have hE₀ : (E₀ : Set (Sym2 (Fin 3))) = E(Graph.ofSimpleGraph (pathGraph 3)) :=
    pathGraph_three_edgeSet.symm
  rw [reliabilityPoly_def, (Graph.ofSimpleGraph (pathGraph 3)).reliabilityPoly_eq_sum hE₀]
  have hconnE₀ :
      ((Graph.ofSimpleGraph (pathGraph 3)).restrict (E₀ : Set (Sym2 (Fin 3)))).Connected := by
    rw [hE₀, Graph.restrict_self, ← Graph.componentCount_eq_one_iff,
      Graph.componentCount_ofSimpleGraph, SimpleGraph.card_connectedComponent_eq_one_iff]
    exact connected_pathGraph_add_one 2
  have hfilt :
      (E₀.powerset.filter fun S : Finset (Sym2 (Fin 3)) ↦
        ((Graph.ofSimpleGraph (pathGraph 3)).restrict (S : Set (Sym2 (Fin 3)))).Connected) =
      {E₀} := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hSE, hconn⟩ ↦ ?_, fun hS ↦ ?_⟩
    · have hSsub : (S : Set (Sym2 (Fin 3))) ⊆ {e₁, e₂} := by
        simpa [E₀] using Finset.coe_subset.mpr hSE
      by_cases h1 : e₁ ∈ S
      · by_cases h2 : e₂ ∈ S
        · exact Finset.Subset.antisymm hSE fun e he ↦ by
            simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
        · exact False.elim (pathGraph_three_restrict_not_reachable_of_notMem_e2 h2 hSsub
            (by decide : (0 : Fin 3) ≠ 2) (hconn.reachable (by simp) (by simp)))
      · exact False.elim (pathGraph_three_restrict_not_reachable_of_notMem_e1 h1 hSsub
          (by decide : (1 : Fin 3) ≠ 0) (hconn.reachable (by simp) (by simp)))
    · subst hS
      exact ⟨Subset.rfl, hconnE₀⟩
  rw [hfilt, Finset.sum_singleton]
  have hcard : E₀.card = 2 := Finset.card_pair pathGraph_three_e1_ne_e2
  rw [hcard, Nat.sub_self, pow_zero, mul_one]

/-- The split reliability polynomial of the path graph `P₃` (`pathGraph 3`) for its endpoint
terminals `0, 2` is `2 * X * (1 - X)`. -/
theorem splitReliabilityPoly_pathGraph_three :
    (pathGraph 3).splitReliabilityPoly 0 2 = 2 * Polynomial.X * (1 - Polynomial.X) := by
  classical
  let e₁ : Sym2 (Fin 3) := s(0, 1)
  let e₂ : Sym2 (Fin 3) := s(1, 2)
  let E₀ : Finset (Sym2 (Fin 3)) := {e₁, e₂}
  have hE₀ : (E₀ : Set (Sym2 (Fin 3))) = E(Graph.ofSimpleGraph (pathGraph 3)) :=
    pathGraph_three_edgeSet.symm
  rw [splitReliabilityPoly_def,
    (Graph.ofSimpleGraph (pathGraph 3)).splitReliabilityPoly_eq_sum 0 2 hE₀]
  have he1_link : (Graph.ofSimpleGraph (pathGraph 3)).IsLink e₁ 0 1 := by
    simp [Graph.ofSimpleGraph_isLink, e₁, pathGraph_adj]
  have he2_link : (Graph.ofSimpleGraph (pathGraph 3)).IsLink e₂ 1 2 := by
    simp [Graph.ofSimpleGraph_isLink, e₂, pathGraph_adj]
  have hsplit_iff : ∀ S ∈ E₀.powerset,
      (Graph.ofSimpleGraph (pathGraph 3)).IsSplitEdgeSet 0 2 (S : Set (Sym2 (Fin 3))) ↔
        S = {e₁} ∨ S = {e₂} := by
    intro S hSE
    rw [Finset.mem_powerset] at hSE
    have hSsub : (S : Set (Sym2 (Fin 3))) ⊆ {e₁, e₂} := by
      simpa [E₀] using Finset.coe_subset.mpr hSE
    rw [Graph.isSplitEdgeSet_iff_forall_reachable_or (by simp) (by simp)]
    constructor
    · rintro ⟨-, hnr02, hall⟩
      by_cases h1 : e₁ ∈ S
      · by_cases h2 : e₂ ∈ S
        · exfalso
          have hr01 :
              ((Graph.ofSimpleGraph (pathGraph 3)).restrict (S : Set (Sym2 (Fin 3)))).Reachable
                0 1 := Graph.IsLink.reachable ⟨h1, he1_link⟩
          have hr12 :
              ((Graph.ofSimpleGraph (pathGraph 3)).restrict (S : Set (Sym2 (Fin 3)))).Reachable
                1 2 := Graph.IsLink.reachable ⟨h2, he2_link⟩
          exact hnr02 (hr01.trans hr12)
        · left
          ext e
          simp only [Finset.mem_singleton]
          exact ⟨fun he ↦ by
              rcases hSsub he with rfl | rfl
              · exact rfl
              · exact False.elim (h2 he),
            fun he ↦ he ▸ h1⟩
      · by_cases h2 : e₂ ∈ S
        · right
          ext e
          simp only [Finset.mem_singleton]
          exact ⟨fun he ↦ by
              rcases hSsub he with rfl | rfl
              · exact False.elim (h1 he)
              · exact rfl,
            fun he ↦ he ▸ h2⟩
        · exfalso
          rcases hall 1 (by simp) with hr01 | hr21
          · exact pathGraph_three_restrict_not_reachable_of_notMem_e1 h1 hSsub
              (by decide : (1 : Fin 3) ≠ 0) hr01
          · exact pathGraph_three_restrict_not_reachable_of_notMem_e2 h2 hSsub
              (by decide : (1 : Fin 3) ≠ 2) hr21
    · rintro (rfl | rfl)
      · refine ⟨hE₀ ▸ Finset.coe_subset.mpr hSE, ?_, fun w _ ↦ ?_⟩
        · exact fun h02 ↦ pathGraph_three_restrict_not_reachable_of_notMem_e2
            (by simp [e₁]) hSsub (by decide : (0 : Fin 3) ≠ 2) h02.symm
        · fin_cases w
          · exact Or.inl (Graph.Reachable.refl (by simp))
          · exact Or.inl (Graph.IsLink.reachable ⟨Finset.mem_singleton_self _, he1_link⟩)
          · exact Or.inr (Graph.Reachable.refl (by simp))
      · refine ⟨hE₀ ▸ Finset.coe_subset.mpr hSE, ?_, fun w _ ↦ ?_⟩
        · exact fun h02 ↦ pathGraph_three_restrict_not_reachable_of_notMem_e1
            (by simp [e₂]) hSsub (by decide : (2 : Fin 3) ≠ 0) h02
        · fin_cases w
          · exact Or.inl (Graph.Reachable.refl (by simp))
          · exact Or.inr (Graph.IsLink.reachable ⟨Finset.mem_singleton_self _, he2_link.symm⟩)
          · exact Or.inr (Graph.Reachable.refl (by simp))
  have hfilt :
      (E₀.powerset.filter fun S : Finset (Sym2 (Fin 3)) ↦
        (Graph.ofSimpleGraph (pathGraph 3)).IsSplitEdgeSet 0 2 (S : Set (Sym2 (Fin 3)))) =
      {{e₁}, {e₂}} := by
    ext S
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hSE, hsp⟩ ↦ (hsplit_iff S hSE).mp hsp, fun hor ↦ ?_⟩
    have hSE : S ∈ E₀.powerset := by
      rw [Finset.mem_powerset]
      rcases hor with rfl | rfl
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · exact Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact ⟨hSE, (hsplit_iff S hSE).mpr hor⟩
  have hne_sgl : ({e₁} : Finset (Sym2 (Fin 3))) ≠ {e₂} := by
    intro h
    exact pathGraph_three_e1_ne_e2 (Finset.singleton_injective h)
  have hcard : E₀.card = 2 := Finset.card_pair pathGraph_three_e1_ne_e2
  rw [hfilt, Finset.sum_pair hne_sgl, Finset.card_singleton, Finset.card_singleton, hcard]
  ring

/-- The all-terminal reliability polynomial of a finite simple-graph tree `T` is
`(1 - X) ^ T.edgeSet.ncard`. -/
theorem IsTree.reliabilityPoly_eq_one_sub_pow_ncard_edgeSet {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.reliabilityPoly = (1 - (Polynomial.X : Polynomial ℤ)) ^ T.edgeSet.ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : DecidableRel T.Adj := Classical.decRel _
  rw [T.reliabilityPoly_eq_sum]
  have hfilt :
      (T.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
        (fromEdgeSet (S : Set (Sym2 V))).Connected) = {T.edgeFinset} := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hST, hconn⟩ ↦ ?_, fun hS ↦ ?_⟩
    · by_contra hne
      obtain ⟨e, heT, heS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩)
      induction e with | mk u v =>
        have huv : T.Adj u v := T.mem_edgeFinset.mp heT
        have hSsub : (S : Set (Sym2 V)) ⊆ T.edgeSet := by
          rw [← coe_edgeFinset]
          exact Finset.coe_subset.mpr hST
        obtain ⟨p, hp⟩ := (hconn u v).exists_isPath
        have hle : fromEdgeSet (S : Set (Sym2 V)) ≤ T := by
          intro a b hab
          rw [fromEdgeSet_adj] at hab
          exact hSsub hab.1
        let q : T.Walk u v := p.mapLe hle
        have hq : q.IsPath := hp.mapLe hle
        have hqeq : q = huv.toWalk :=
          (hT.existsUnique_path u v).unique hq (SimpleGraph.Adj.isPath_toWalk huv)
        have heq_edges : s(u, v) ∈ q.edges := by
          rw [hqeq]
          simp
        rw [Walk.edges_mapLe_eq_edges] at heq_edges
        have heS' := p.edges_subset_edgeSet heq_edges
        rw [mem_edgeSet, fromEdgeSet_adj] at heS'
        exact heS (Finset.mem_coe.mp heS'.1)
    · subst hS
      refine ⟨Subset.rfl, ?_⟩
      simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using hT.connected
  rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, ← coe_edgeFinset,
    Set.ncard_coe_finset]

/-- The all-terminal reliability polynomial of a finite simple-graph tree `T` on `V` is
`(1 - X) ^ (Nat.card V - 1)`. -/
theorem IsTree.reliabilityPoly {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.reliabilityPoly = (1 - (Polynomial.X : Polynomial ℤ)) ^ (Nat.card V - 1) := by
  rw [hT.reliabilityPoly_eq_one_sub_pow_ncard_edgeSet, ← hT.ncard_edgeSet_add_one,
    Nat.add_sub_cancel]

/-- For a finite simple-graph tree `T` on `V` and ring element `q : R`,
`T.reliability q = (1 - q) ^ (Nat.card V - 1)`. -/
theorem IsTree.reliability {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {R : Type*} [CommRing R] (q : R) :
    T.reliability q = (1 - q) ^ (Nat.card V - 1) := by
  rw [SimpleGraph.reliability_def, Graph.reliability_def, ← SimpleGraph.reliabilityPoly_def,
    hT.reliabilityPoly]
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]

end SimpleGraph

end
