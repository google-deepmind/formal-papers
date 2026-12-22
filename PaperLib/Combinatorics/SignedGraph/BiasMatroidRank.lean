/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.MatroidRank
public import Mathlib.Combinatorics.Matroid.Closure

import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Tactic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Spanning Sets, Rank Formula, Incidence Matrix Rank, and Coloops of Bias Matroids

This module establishes Zaslavsky's spanning-set, rank, incidence-matrix rank, and coloop
theorems for the bias matroid `Γ.biasMatroid τ` and signed graphic matroid `Γ.signedMatroid`
of a loopless-links `SignedBidirectedGraph V E` under standard Lean axioms:

1. **Spanning sets**: `signedMatroid_spanning_iff_isSignedSpanning` and
   `biasMatroid_spanning_iff_isSignedSpanning` characterize spanning sets of `Γ.signedMatroid`
   and `Γ.biasMatroid τ` via `Γ.IsSignedSpanning` without finiteness assumptions.
2. **Matroid and incidence-matrix rank**: `instRankFiniteSignedMatroid`,
   `instRankFiniteBiasMatroid`, `signedMatroid_rank_eq`,
   `rank_incidenceMatrix_rat_eq_card_sub_balancedCompCount`,
   `rank_incidenceMatrix_eq_card_sub_balancedCompCount`,
   `rank_incidenceMatrix_eq_card_sub_one_of_isBalanced`, and `rank_incidenceMatrix_eq_card_iff`
   establish `rank M(Γ) = rank B(Γ, τ) = |V| - b(Γ)` over both `ℚ` and `ℝ`.
3. **Coloops**: `signedMatroid_coloop_iff_balancedCompCount`, `signedMatroid_coloop_iff`, and
   `biasMatroid_coloop_iff` characterize coloops of `Γ.signedMatroid` and `Γ.biasMatroid τ` via
   balanced-component increase and graph-theoretic bridge/balance conditions.

## References

* Eleon Bach, Matthias Beck, Sophie Rehberg, *Acyclotopes and Tocyclotopes*, arXiv:2409.15227
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function Finset
open scoped Graph Matrix BigOperators

namespace SignedGraph

namespace SignedBidirectedGraph

/-! ### 1. Graph Morphisms, Component Embeddings, and Basis Structure Helpers -/

section Helpers

private def mapEdgeSpec {V₁ V₂ : Type*} (fV : V₁ → V₂) : SignedEdgeSpec V₁ → SignedEdgeSpec V₂
  | .posLink u v => .posLink (fV u) (fV v)
  | .negLink u v => .negLink (fV u) (fV v)
  | .negLoop v => .negLoop (fV v)
  | .halfedge v => .halfedge (fV v)

private lemma mapEdgeSpec_comp {V₁ V₂ V₃ : Type*} (f : V₂ → V₃) (g : V₁ → V₂)
    (s : SignedEdgeSpec V₁) : mapEdgeSpec f (mapEdgeSpec g s) = mapEdgeSpec (f ∘ g) s := by
  cases s <;> rfl

private lemma mapEdgeSpec_inj {V₁ V₂ : Type*} {fV : V₁ → V₂} (hfV : Injective fV) :
    Injective (mapEdgeSpec fV) := fun a b h ↦ by
  cases a <;> cases b <;> simp [mapEdgeSpec, hfV.eq_iff] at h <;> simp [h]

private lemma mapEdgeSpec_flags {V₁ V₂ : Type*} (fV : V₁ → V₂) (s : SignedEdgeSpec V₁) :
    (mapEdgeSpec fV s).isPosLink = s.isPosLink ∧ (mapEdgeSpec fV s).isNegLink = s.isNegLink ∧
      (mapEdgeSpec fV s).isLink = s.isLink ∧ (mapEdgeSpec fV s).isNegLoop = s.isNegLoop ∧
      (mapEdgeSpec fV s).isHalfedge = s.isHalfedge := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma induceComponent_mapEdgeSpec {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) :
    mapEdgeSpec Subtype.val ((Γ.induceComponent K).edge e) = Γ.edge e.val := by
  have hed : (Γ.induceComponent K).edge e =
      match h : Γ.edge e.val with
      | .posLink u v => .posLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
      | .negLink u v => .negLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
      | .negLoop v => .negLoop ⟨v, e.property v (by rw [h]; rfl)⟩
      | .halfedge v => .halfedge ⟨v, e.property v (by rw [h]; rfl)⟩ := rfl
  split at hed <;> rename_i h <;> rw [hed] <;> exact h.symm

private lemma induceComponent_restrictEdges_mapEdgeSpec {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (F : Set E)
    (K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent)
    (e : (Γ.restrictEdges F).compEdges K) :
    mapEdgeSpec Subtype.val (((Γ.restrictEdges F).induceComponent K).edge e) = Γ.edge e.val.val :=
  (induceComponent_mapEdgeSpec _ K e).trans (restrictEdges_edge Γ F e.val)

private lemma switchVertices_edge_eq {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (A : Set V) (e : E) :
    (Γ.switchVertices A).edge e =
      match Γ.edge e with
      | .posLink u v =>
        @ite (SignedEdgeSpec V) (u ∈ A ↔ v ∉ A) (Classical.propDecidable _)
          (.negLink u v) (.posLink u v)
      | .negLink u v =>
        @ite (SignedEdgeSpec V) (u ∈ A ↔ v ∉ A) (Classical.propDecidable _)
          (.posLink u v) (.negLink u v)
      | .negLoop v => .negLoop v
      | .halfedge v => .halfedge v := rfl

private lemma isLink_switchVertices {V E : Type*} (Γ : SignedBidirectedGraph V E) (A : Set V)
    (e : E) : ((Γ.switchVertices A).edge e).isLink = (Γ.edge e).isLink := by
  classical
  rw [switchVertices_edge_eq]; cases h : Γ.edge e <;> simp <;> split_ifs <;> rfl

private lemma mapEdgeSpec_switchVertices {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {e₁ : E₁} {e₂ : E₂} (hedge : mapEdgeSpec fV (Γ₁.edge e₁) = Γ₂.edge e₂)
    (A₁ : Set V₁) (A₂ : Set V₂) (hA : ∀ x, x ∈ A₁ ↔ fV x ∈ A₂) :
    mapEdgeSpec fV ((Γ₁.switchVertices A₁).edge e₁) = (Γ₂.switchVertices A₂).edge e₂ := by
  classical
  rw [switchVertices_edge_eq, switchVertices_edge_eq]
  cases h1 : Γ₁.edge e₁ with
  | posLink u v | negLink u v =>
    rw [h1, mapEdgeSpec] at hedge; rw [← hedge]; dsimp only
    have hiff := iff_congr (hA u) (not_congr (hA v))
    split_ifs with h1' h2' h2'
    exacts [rfl, absurd (hiff.mp h1') h2', absurd (hiff.mpr h2') h1', rfl]
  | negLoop _ | halfedge _ =>
    rw [h1, mapEdgeSpec] at hedge; rw [← hedge]; rfl

private lemma incVertex_mem_of_toLinkGraph_isLink {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {e : E} {x y : V} (h : Γ.toLinkGraph.IsLink e x y) :
    (Γ.edge e).incVertex = x ∨ (Γ.edge e).incVertex = y := by
  rw [toLinkGraph_isLink] at h
  cases hs : Γ.edge e with
  | posLink u v | negLink u v =>
    rw [hs] at h
    rcases h with (h | h) | (h | h) <;> cases h <;> [exact .inl rfl; exact .inr rfl]
  | negLoop v | halfedge v =>
    rw [hs] at h; rcases h with (h | h) | (h | h) <;> cases h

private lemma isLink_of_mem_edgeSet_toLinkGraph {V E : Type*} {Γ : SignedBidirectedGraph V E}
    {e : E} (he : e ∈ E(Γ.toLinkGraph)) : (Γ.edge e).isLink = true := by
  rwa [edgeSet_toLinkGraph, Set.mem_ofPred_eq] at he

private lemma incVertex_eq_of_isIncident_of_not_isLink {V E : Type*}
    {Γ : SignedBidirectedGraph V E} {e : E} (hnl : (Γ.edge e).isLink = false)
    {x : V} (hx : (Γ.edge e).IsIncident x) : x = (Γ.edge e).incVertex := by
  cases hs : Γ.edge e <;> rw [hs] at hnl hx
  exacts [Bool.noConfusion hnl, Bool.noConfusion hnl, hx, hx]

private lemma mapEdgeSpec_isLink_imp {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {e : E₁} {x y : V₁} (h : Γ₁.toLinkGraph.IsLink e x y) :
    Γ₂.toLinkGraph.IsLink (fE e) (fV x) (fV y) := by
  rw [toLinkGraph_isLink] at h ⊢; have h1 := hedge e
  cases hs : Γ₁.edge e <;> rw [hs] at h h1 <;> simp only [mapEdgeSpec] at h1 <;>
    rw [← h1] <;> rcases h with (h | h) | (h | h) <;> cases h <;> tauto

private lemma induceComponent_restrictEdges_isLink_iff {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (F : Set E)
    (K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent)
    (e : (Γ.restrictEdges F).compEdges K) (x y : V(K.val)) :
    ((Γ.restrictEdges F).induceComponent K).toLinkGraph.IsLink e x y ↔
      Γ.toLinkGraph.IsLink e.val.val x.val y.val := by
  rw [← Γ.toLinkGraph_restrictEdges_isLink F e.val x.val y.val, toLinkGraph_isLink,
    toLinkGraph_isLink]
  have hed := induceComponent_mapEdgeSpec (Γ.restrictEdges F) K e
  cases hs : ((Γ.restrictEdges F).induceComponent K).edge e <;> rw [hs] at hed <;>
    rw [← hed] <;> simp [mapEdgeSpec, Subtype.ext_iff]

private def mapWalk {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂} (fV : V₁ → V₂)
    (fE : E₁ → E₂) (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁}, G₁.Walk a b → G₂.Walk (fV a) (fV b)
  | _, _, .nil => .nil
  | _, _, .cons e h w => .cons (fE e) (hl e _ _ h) (mapWalk fV fE hl w)

private lemma mapWalk_edges_support {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁} (p : G₁.Walk a b), (mapWalk fV fE hl p).edges = p.edges.map fE ∧
      (mapWalk fV fE hl p).support = p.support.map fV
  | _, _, .nil => by simp [mapWalk]
  | _, _, .cons _ _ w => by simp [mapWalk, mapWalk_edges_support fV fE hl w]

private lemma mapEdgeSpec_isCircle {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {C : Set E₁} (hC : Γ₁.toLinkGraph.IsCircle C) : Γ₂.toLinkGraph.IsCircle (fE '' C) := by
  obtain ⟨u, _, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
  let hl : ∀ e x y, Γ₁.toLinkGraph.IsLink e x y →
      Γ₂.toLinkGraph.IsLink (fE e) (fV x) (fV y) := fun _ _ _ h ↦ mapEdgeSpec_isLink_imp hedge h
  have hnil : mapWalk fV fE hl p = .nil ↔ p = .nil := by cases p <;> simp [mapWalk]
  rw [Graph.Walk.isCycle_def] at hp; have hws := mapWalk_edges_support fV fE hl p
  exact Graph.isCircle_iff_exists_isCycle.mpr ⟨fV u, Set.mem_univ _, mapWalk fV fE hl p,
    (Graph.Walk.isCycle_def _).mpr ⟨by simp [hnil, hp.1], by simpa [hws.1] using hp.2.1.map hfE,
      by simpa [hws.2, ← List.map_tail] using hp.2.2.map hfV⟩, by ext e; simp [hws.1]⟩

private lemma mapEdgeSpec_ncard_negLink {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e)) (C : Set E₁) :
    {e ∈ fE '' C | (Γ₂.edge e).isNegLink = true}.ncard =
      {e ∈ C | (Γ₁.edge e).isNegLink = true}.ncard := by
  have hfl : ∀ a, (Γ₂.edge (fE a)).isNegLink = (Γ₁.edge a).isNegLink := fun a ↦
    hedge a ▸ (mapEdgeSpec_flags fV (Γ₁.edge a)).2.1
  rw [show {e ∈ fE '' C | (Γ₂.edge e).isNegLink = true} =
      fE '' {e ∈ C | (Γ₁.edge e).isNegLink = true} by
    ext e; simp only [Set.mem_sep_iff, Set.mem_image]
    exact ⟨fun ⟨⟨a, ha, h⟩, he⟩ ↦ ⟨a, ⟨ha, (hfl a).symm.trans (h ▸ he)⟩, h⟩,
      fun ⟨a, ⟨ha, h⟩, he⟩ ↦ ⟨⟨a, ha, he⟩, he ▸ (hfl a).trans h⟩⟩,
    Set.ncard_image_of_injective _ hfE]

private lemma mapEdgeSpec_isBalanced {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e)) (hbal : Γ₂.IsBalanced) :
    Γ₁.IsBalanced := by
  rw [isBalanced_def] at hbal ⊢
  exact ⟨fun ⟨e, he⟩ ↦ hbal.1 ⟨fE e, (hedge e ▸ (mapEdgeSpec_flags fV _).2.2.2.2).trans he⟩,
    fun ⟨e, he⟩ ↦ hbal.2.1 ⟨fE e, (hedge e ▸ (mapEdgeSpec_flags fV _).2.2.2.1).trans he⟩,
    fun C hC ↦ ⟨hC, (mapEdgeSpec_ncard_negLink hfE hedge C) ▸
      (hbal.2.2 _ (mapEdgeSpec_isCircle hfV hfE hedge hC)).2⟩⟩

private lemma mapEdgeSpec_equiv_isBalanced {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (hedge : ∀ e, mapEdgeSpec eV (Γ₁.edge e) = Γ₂.edge (eE e)) :
    Γ₁.IsBalanced ↔ Γ₂.IsBalanced :=
  ⟨mapEdgeSpec_isBalanced eV.symm.injective eE.symm.injective fun e ↦
      mapEdgeSpec_inj eV.injective <| by
    rw [mapEdgeSpec_comp, show ∀ s : SignedEdgeSpec V₂, mapEdgeSpec (eV ∘ eV.symm) s = s from
        fun s ↦ by cases s <;> simp [mapEdgeSpec], hedge (eE.symm e), eE.apply_symm_apply],
   mapEdgeSpec_isBalanced eV.injective eE.injective hedge⟩

private lemma isBalanced_iff_isSignedTree_of_pseudoTreeCases {V E : Type*}
    {Γ : SignedBidirectedGraph V E}
    (hc : Γ.IsSignedTree ∨ Γ.IsHalfedgeTree ∨ Γ.IsLoopTree ∨ Γ.IsSignedPseudoTree) :
    Γ.IsBalanced ↔ Γ.IsSignedTree := by
  refine ⟨fun hbal ↦ ?_, fun hT ↦ ⟨hT.2.2.1, hT.2.2.2, fun C hC ↦
    let ⟨_, _, p, hp, _⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
    absurd hp (Graph.isForest_def.mp hT.2.1 p)⟩⟩
  rcases hc with hT | hH | hL | hP
  · exact hT
  · exact let ⟨e, he, _⟩ := hH.2.2.1; absurd ⟨e, he⟩ hbal.1
  · exact let ⟨e, he, _⟩ := hL.2.2.2; absurd ⟨e, he⟩ hbal.2.1
  · exact let ⟨C, hC, _⟩ := hP.2.2.2.1; absurd (hbal.2.2 C hC)
      ((isUnbalancedCircle_iff_not_isBalancedCircle Γ C).mp (hP.2.2.2.2 C hC)).2

private lemma subV_inj {V : Type*} {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    Injective (fun x : S₁ ↦ (⟨x.val, hS x.property⟩ : S₂)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S₂ → V) h)

private lemma mem_restrict_comp_iff {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (F : Set E) (u x : V) :
    x ∈ V(((Γ.restrictEdges F).toLinkGraph.connectedComponentOf u (Set.mem_univ _)).val) ↔
      (Γ.toLinkGraph.restrict F).Reachable u x := by
  rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _),
    Γ.toLinkGraph_restrictEdges_reachable_iff F u x]

private lemma restrict_comp_subset_of_subset {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {F₁ F₂ : Set E} (hF : F₁ ⊆ F₂) (u : V) :
    V(((Γ.restrictEdges F₁).toLinkGraph.connectedComponentOf u (Set.mem_univ _)).val) ⊆
      V(((Γ.restrictEdges F₂).toLinkGraph.connectedComponentOf u (Set.mem_univ _)).val) :=
  fun _ hx ↦ (mem_restrict_comp_iff ..).mpr
    (((mem_restrict_comp_iff ..).mp hx).mono (Γ.toLinkGraph.restrict_mono_right hF))

private lemma restrict_comp_subset_univ {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (F : Set E) (u : V) :
    V(((Γ.restrictEdges F).toLinkGraph.connectedComponentOf u (Set.mem_univ _)).val) ⊆
      V((Γ.toLinkGraph.connectedComponentOf u (Set.mem_univ _)).val) := fun _ hx ↦
  (Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr
    (((mem_restrict_comp_iff ..).mp hx).mono Graph.restrict_le)

private lemma restrictEdges_univ_reachable_iff {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (u v : V) :
    (Γ.restrictEdges Set.univ).toLinkGraph.Reachable u v ↔ Γ.toLinkGraph.Reachable u v := by
  rw [Γ.toLinkGraph_restrictEdges_reachable_iff,
    show Γ.toLinkGraph.restrict (Set.univ : Set E) = Γ.toLinkGraph by ext <;> simp]

private lemma comp_vertexSet_eq_of_reachable_iff {V E₁ E₂ : Type*}
    {G₁ : Graph V E₁} {G₂ : Graph V E₂} (hV₁ : V(G₁) = Set.univ) (hV₂ : V(G₂) = Set.univ)
    (hr : ∀ x y, G₁.Reachable x y ↔ G₂.Reachable x y)
    (K₁ : G₁.ConnectedComponent) {v : V} (hv : v ∈ V(K₁.val)) :
    V(K₁.val) = V((G₂.connectedComponentOf v (hV₂ ▸ Set.mem_univ _)).val) := by
  ext x; rw [K₁.eq_connectedComponentOf hv,
    Graph.mem_vertexSet_connectedComponentOf_iff (hV₁ ▸ Set.mem_univ _),
    Graph.mem_vertexSet_connectedComponentOf_iff (hV₂ ▸ Set.mem_univ _), hr]

private def subCompE {V E : Type*} {Γ : SignedBidirectedGraph V E} {F₁ F₂ : Set E}
    (hF : F₁ ⊆ F₂) {K₁ : (Γ.restrictEdges F₁).toLinkGraph.ConnectedComponent}
    {K₂ : (Γ.restrictEdges F₂).toLinkGraph.ConnectedComponent} (hV : V(K₁.val) ⊆ V(K₂.val)) :
    (Γ.restrictEdges F₁).compEdges K₁ → (Γ.restrictEdges F₂).compEdges K₂ := fun g ↦
  ⟨⟨g.val.val, hF g.val.property⟩,
    ((Γ.restrictEdges F₂).mem_compEdges_iff_incVertex_mem K₂ _).mpr <| by
      have hm := ((Γ.restrictEdges F₁).mem_compEdges_iff_incVertex_mem K₁ g.val).mp g.property
      rw [restrictEdges_edge] at hm ⊢; exact hV hm⟩

private lemma subComp_hedge {V E : Type*} {Γ : SignedBidirectedGraph V E} {F₁ F₂ : Set E}
    (hF : F₁ ⊆ F₂) {K₁ : (Γ.restrictEdges F₁).toLinkGraph.ConnectedComponent}
    {K₂ : (Γ.restrictEdges F₂).toLinkGraph.ConnectedComponent} (hV : V(K₁.val) ⊆ V(K₂.val))
    (g : (Γ.restrictEdges F₁).compEdges K₁) :
    mapEdgeSpec (fun x : V(K₁.val) ↦ (⟨x.val, hV x.property⟩ : V(K₂.val)))
      (((Γ.restrictEdges F₁).induceComponent K₁).edge g) =
      ((Γ.restrictEdges F₂).induceComponent K₂).edge (subCompE hF hV g) :=
  mapEdgeSpec_inj Subtype.val_injective <| (mapEdgeSpec_comp ..).trans <|
    (induceComponent_restrictEdges_mapEdgeSpec Γ F₁ K₁ g).trans
      (induceComponent_restrictEdges_mapEdgeSpec Γ F₂ K₂ (subCompE hF hV g)).symm

private def univCompE {V E : Type*} {Γ : SignedBidirectedGraph V E} {F : Set E}
    {K' : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent}
    {K : Γ.toLinkGraph.ConnectedComponent} (hV : V(K'.val) ⊆ V(K.val)) :
    (Γ.restrictEdges F).compEdges K' → Γ.compEdges K :=
  fun g ↦ ⟨g.val.val, (Γ.mem_compEdges_iff_incVertex_mem K _).mpr <| by
    have hm := ((Γ.restrictEdges F).mem_compEdges_iff_incVertex_mem K' g.val).mp g.property
    rw [restrictEdges_edge] at hm; exact hV hm⟩

private lemma isBalanced_induceComponent_of_subset {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {F₁ F₂ : Set E} (hF : F₁ ⊆ F₂) {K₁ : (Γ.restrictEdges F₁).toLinkGraph.ConnectedComponent}
    {K₂ : (Γ.restrictEdges F₂).toLinkGraph.ConnectedComponent} (hV : V(K₁.val) ⊆ V(K₂.val))
    (hbal : ((Γ.restrictEdges F₂).induceComponent K₂).IsBalanced) :
    ((Γ.restrictEdges F₁).induceComponent K₁).IsBalanced :=
  mapEdgeSpec_isBalanced (subV_inj hV)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (·.val.val) h))) (subComp_hedge hF hV) hbal

private lemma isBalanced_induceComponent_of_le {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {F : Set E} {K' : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent}
    {K : Γ.toLinkGraph.ConnectedComponent} (hV : V(K'.val) ⊆ V(K.val))
    (hbal : (Γ.induceComponent K).IsBalanced) :
    ((Γ.restrictEdges F).induceComponent K').IsBalanced :=
  mapEdgeSpec_isBalanced (subV_inj hV) (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (·.val) h)))
    (fun g ↦ mapEdgeSpec_inj Subtype.val_injective <| (mapEdgeSpec_comp ..).trans <|
      (induceComponent_restrictEdges_mapEdgeSpec Γ F K' g).trans
        (induceComponent_mapEdgeSpec Γ K (univCompE hV g)).symm) hbal

private lemma isBalanced_induceComponent_restrict_iff {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {F : Set E}
    (K' : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent)
    (K : Γ.toLinkGraph.ConnectedComponent) (hV : V(K'.val) = V(K.val))
    (hE : ∀ g : Γ.compEdges K, g.val ∈ F) :
    ((Γ.restrictEdges F).induceComponent K').IsBalanced ↔ (Γ.induceComponent K).IsBalanced :=
  mapEdgeSpec_equiv_isBalanced
    ⟨fun x ↦ ⟨x.val, hV ▸ x.property⟩, fun y ↦ ⟨y.val, hV.symm ▸ y.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨univCompE hV.subset, fun g ↦ ⟨⟨g.val, hE g⟩,
      ((Γ.restrictEdges F).mem_compEdges_iff_incVertex_mem K' _).mpr <| by
        rw [restrictEdges_edge]
        exact hV.symm ▸ (Γ.mem_compEdges_iff_incVertex_mem K g.val).mp g.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    fun g ↦ mapEdgeSpec_inj Subtype.val_injective <| (mapEdgeSpec_comp ..).trans <|
      (induceComponent_restrictEdges_mapEdgeSpec Γ F K' g).trans
        (induceComponent_mapEdgeSpec Γ K (univCompE hV.subset g)).symm

private def liftSubWalk {V E : Type*} (Γ : SignedBidirectedGraph V E) {F : Set E}
    (K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent) :
    ∀ {a b : V} (w : Γ.toLinkGraph.Walk a b) (ha : a ∈ V(K.val)), (∀ g ∈ w.edges, g ∈ F) →
    PSigma fun hb : b ∈ V(K.val) ↦
      ((Γ.restrictEdges F).induceComponent K).toLinkGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, ha, _ => ⟨ha, .nil⟩
  | a, _, .cons (y := c) g hg w, ha, hw =>
    let hgF : g ∈ F := hw g (by simp)
    let hcK : c ∈ V(K.val) := K.property.isClosedSubgraph.mem_vertexSet_of_reachable ha
      ((Γ.toLinkGraph_restrictEdges_isLink F ⟨g, hgF⟩ a c).mpr hg).reachable
    let hgK : (⟨g, hgF⟩ : F) ∈ (Γ.restrictEdges F).compEdges K :=
      ((Γ.restrictEdges F).mem_compEdges_iff_incVertex_mem K _).mpr <| by
        rw [restrictEdges_edge]
        rcases incVertex_mem_of_toLinkGraph_isLink Γ hg with h | h <;> rw [h]; exacts [ha, hcK]
    let r := liftSubWalk Γ K w hcK fun f hf ↦ hw f (by simp [hf])
    ⟨r.1, .cons ⟨⟨g, hgF⟩, hgK⟩
      ((induceComponent_restrictEdges_isLink_iff Γ F K _ ⟨a, ha⟩ ⟨c, hcK⟩).mpr hg) r.2⟩

private lemma liftSubWalk_edges_support {V E : Type*} (Γ : SignedBidirectedGraph V E) {F : Set E}
    (K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent) :
    ∀ {a b : V} (w : Γ.toLinkGraph.Walk a b) (ha : a ∈ V(K.val)) (hw : ∀ g ∈ w.edges, g ∈ F),
      (liftSubWalk Γ K w ha hw).2.edges.map (fun g ↦ g.val.val) = w.edges ∧
        (liftSubWalk Γ K w ha hw).2.support.map Subtype.val = w.support
  | _, _, .nil, _, _ => by simp [liftSubWalk]
  | _, _, .cons _ _ w, ha, hw => by simp [liftSubWalk, liftSubWalk_edges_support Γ K w _ _]

private lemma reachable_restrict_of_walk {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {F : Set E} : ∀ {a b : V} (w : Γ.toLinkGraph.Walk a b), (∀ g ∈ w.edges, g ∈ F) →
      (Γ.restrictEdges F).toLinkGraph.Reachable a b
  | _, _, .nil, _ => Graph.Reachable.refl (Set.mem_univ _)
  | _, _, .cons g hg w, hw =>
    ((Γ.toLinkGraph_restrictEdges_isLink F ⟨g, hw g (by simp)⟩ _ _).mpr hg).reachable.trans
      (reachable_restrict_of_walk Γ w fun f hf ↦ hw f (by simp [hf]))

private lemma reachable_endpoints_of_circle_sdiff {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {C F : Set E} {e : E} {u v : V} (hC : Γ.toLinkGraph.IsCircle C) (he : e ∈ C)
    (huv : Γ.toLinkGraph.IsLink e u v) (hsub : C \ {e} ⊆ F) :
    (Γ.restrictEdges F).toLinkGraph.Reachable u v ∧
      ∀ z ∈ Γ.figureVertexSet C, (Γ.restrictEdges F).toLinkGraph.Reachable u z := by
  classical
  obtain ⟨p, -, _, hp_edges, hp_supp⟩ := hC.exists_isPath_split_of_mem he huv
  have hpF : ∀ g ∈ p.edges, g ∈ F := fun g hg ↦ hsub (hp_edges ▸ hg)
  refine ⟨reachable_restrict_of_walk Γ p hpF, fun z ⟨f, hfC, hfz⟩ ↦ ?_⟩
  have hz_supp : z ∈ p.support := by
    have hz_c : z ∈ Γ.toLinkGraph.circleVertexSet C := by
      rw [Graph.mem_circleVertexSet_iff]
      have hl := isLink_of_mem_edgeSet_toLinkGraph (hC.subset_edgeSet hfC)
      cases hs : Γ.edge f <;> rw [hs] at hfz hl <;>
        first | exact Bool.noConfusion hl | rcases hfz with rfl | rfl <;>
          exact ⟨f, hfC, _, by rw [toLinkGraph_isLink, hs]; tauto⟩
    simpa [← hp_supp] using hz_c
  exact reachable_restrict_of_walk Γ (p.takeUntil z hz_supp) fun g hg ↦
    hpF g (p.edges_takeUntil_subset_edges hz_supp hg)

private lemma no_unbalancedFigure_in_isSignedTree_comp {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {F : Set E}
    (K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent)
    (hKT : ((Γ.restrictEdges F).induceComponent K).IsSignedTree)
    {U : Set E} (hUF : U ⊆ F) (hU : Γ.IsUnbalancedFigure U)
    {x : V} (hxU : x ∈ Γ.figureVertexSet U) (hxK : x ∈ V(K.val)) : False := by
  classical
  have nonlink_absurd : ∀ e₀ v₀, U = {e₀} →
      (Γ.edge e₀ = .halfedge v₀ ∨ Γ.edge e₀ = .negLoop v₀) → False := by
    rintro e₀ v₀ rfl he₀; obtain ⟨f, hf, hfx⟩ := hxU; rw [Set.mem_singleton_iff.mp hf] at hfx
    let e' : (Γ.restrictEdges F).compEdges K := ⟨⟨e₀, hUF rfl⟩,
      ((Γ.restrictEdges F).mem_compEdges_iff_incVertex_mem K _).mpr <| by
        rw [restrictEdges_edge]; rcases he₀ with h | h <;> rw [h] at hfx ⊢ <;>
          exact (hfx : x = v₀) ▸ hxK⟩
    have hfl := mapEdgeSpec_flags Subtype.val (((Γ.restrictEdges F).induceComponent K).edge e')
    rw [induceComponent_restrictEdges_mapEdgeSpec] at hfl
    rcases he₀ with h | h <;> rw [h] at hfl
    exacts [hKT.2.2.1 ⟨e', hfl.2.2.2.2.symm⟩, hKT.2.2.2 ⟨e', hfl.2.2.2.1.symm⟩]
  rcases hU with hC | ⟨e₀, v₀, rfl, he₀⟩ | ⟨e₀, v₀, rfl, he₀⟩
  · obtain ⟨y, _, p, hp, hpe⟩ := Graph.isCircle_iff_exists_isCycle.mp hC.1
    obtain ⟨f, hfU, hfx⟩ := hxU
    obtain ⟨a, b, hab, _, _, hpeq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp (hpe ▸ hfU)
    have ha_supp : a ∈ p.support := by rw [hpeq, Graph.Walk.support_append]; simp
    have hyaF := reachable_restrict_of_walk Γ (p.takeUntil a ha_supp)
      fun g hg ↦ hUF (hpe ▸ p.edges_takeUntil_subset_edges ha_supp hg)
    have hyxF : (Γ.restrictEdges F).toLinkGraph.Reachable y x := by
      rcases (by rcases (toLinkGraph_isLink Γ f a b).mp hab with (h | h) | (h | h) <;>
        rw [h] at hfx <;> cases hfx <;> tauto : x = a ∨ x = b) with rfl | rfl
      exacts [hyaF, hyaF.trans
        ((Γ.toLinkGraph_restrictEdges_isLink F ⟨f, hUF hfU⟩ _ _).mpr hab).reachable]
    have hy_in_K := K.property.isClosedSubgraph.mem_vertexSet_of_reachable hxK hyxF.symm
    let hw : ∀ g ∈ p.edges, g ∈ F := fun g hg ↦ hUF (hpe ▸ hg)
    have hnil : (liftSubWalk Γ K p hy_in_K hw).2 ≠ .nil := by
      cases p with | nil => exact absurd rfl hp.ne_nil | cons _ _ _ => simp [liftSubWalk]
    have hed := (Graph.Walk.isTrail_def p).mp hp.isTrail; have hsp := hp.support_tail_nodup
    rw [← (liftSubWalk_edges_support Γ K p hy_in_K hw).1] at hed
    rw [← (liftSubWalk_edges_support Γ K p hy_in_K hw).2, ← List.map_tail] at hsp
    exact Graph.isForest_def.mp hKT.2.1 (liftSubWalk Γ K p hy_in_K hw).2
      ((Graph.Walk.isCycle_def _).mpr ⟨hnil, hed.of_map _, hsp.of_map _⟩)
  · exact nonlink_absurd e₀ v₀ rfl (.inl he₀)
  · exact nonlink_absurd e₀ v₀ rfl (.inr he₀)

private lemma not_isHandcuff_subset_insert_of_isSignedTree {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {I : Set E}
    (K : (Γ.restrictEdges I).toLinkGraph.ConnectedComponent)
    (hKT : ((Γ.restrictEdges I).induceComponent K).IsSignedTree)
    {e : E} {D : Set E} (hDI : D ⊆ insert e I) (heD : e ∈ D) (hD : Γ.IsHandcuff D)
    (hinc : ((Γ.edge e).isLink = false ∧ (Γ.edge e).incVertex ∈ V(K.val)) ∨
      (∃ a b : V, Γ.toLinkGraph.IsLink e a b ∧ a ∈ V(K.val))) : False := by
  obtain ⟨F₁, F₂, u, v, p, hF₁, hF₂, hdj, hu, hv, _, hp, hdjp, _, rfl⟩ := hD
  have handle_fig : ∀ {G₁ G₂ : Set E} {a b : V} (q : Γ.toLinkGraph.Walk a b),
      Γ.IsUnbalancedFigure G₁ → Γ.IsUnbalancedFigure G₂ → Disjoint G₁ G₂ →
      Disjoint {f | f ∈ q.edges} (G₁ ∪ G₂) → G₁ ∪ G₂ ∪ {f | f ∈ q.edges} ⊆ insert e I →
      a ∈ Γ.figureVertexSet G₁ → b ∈ Γ.figureVertexSet G₂ → e ∈ G₁ → False := by
    intro G₁ G₂ a b q hG₁ hG₂ hdj₁₂ hdjq hsub ha hb heG₁
    have haK : a ∈ V(K.val) := by
      rcases hinc with ⟨hnl, hincK⟩ | ⟨x, y, hxy, hxK⟩
      · rcases hG₁ with hC | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
        · exact absurd (isLink_of_mem_edgeSet_toLinkGraph (hC.1.subset_edgeSet heG₁))
            (by simp [hnl])
        all_goals
          obtain ⟨_, hf, hfa⟩ := ha
          have hfa' : (Γ.edge e).IsIncident a :=
            (Set.mem_singleton_iff.mp heG₁).symm ▸ (Set.mem_singleton_iff.mp hf) ▸ hfa
          exact (incVertex_eq_of_isIncident_of_not_isLink hnl hfa').symm ▸ hincK
      · rcases hG₁ with hC | ⟨_, _, rfl, he0⟩ | ⟨_, _, rfl, he0⟩
        · exact K.property.isClosedSubgraph.mem_vertexSet_of_reachable hxK
            ((reachable_endpoints_of_circle_sdiff Γ hC.1 heG₁ hxy
              fun f ⟨hfG, hfe⟩ ↦ (hsub (.inl (.inl hfG))).resolve_left hfe).2 a ha)
        all_goals
          have hl := isLink_of_mem_edgeSet_toLinkGraph hxy.edge_mem
          rw [Set.mem_singleton_iff.mp heG₁, he0] at hl; cases hl
    exact no_unbalancedFigure_in_isSignedTree_comp Γ K hKT
      (fun f hf ↦ (hsub (.inl (.inr hf))).resolve_left fun hfe ↦
        Set.disjoint_left.mp hdj₁₂ heG₁ (hfe ▸ hf))
      hG₂ hb (K.property.isClosedSubgraph.mem_vertexSet_of_reachable haK <|
        reachable_restrict_of_walk Γ q fun f hf ↦ (hsub (.inr hf)).resolve_left fun hfe ↦
          Set.disjoint_left.mp hdjq hf (.inl (hfe ▸ heG₁)))
  rcases heD with (he₁ | he₂) | hep
  · exact handle_fig p hF₁ hF₂ hdj hdjp hDI hu hv he₁
  · exact handle_fig p.reverse hF₂ hF₁ hdj.symm (by simpa [Set.union_comm] using hdjp)
      (by simpa [Set.union_comm, Set.union_assoc] using hDI) hv hu he₂
  · rcases hinc with ⟨hnl, _⟩ | ⟨a, b, hxy, haK⟩
    · obtain ⟨_, _, hxy, _⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hep
      have hl := isLink_of_mem_edgeSet_toLinkGraph hxy.edge_mem; rw [hnl] at hl; cases hl
    · obtain ⟨_, _, hxy', q₁, q₂, hpeq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hep
      have hnd := (Graph.Walk.isTrail_def p).mp hp.isTrail
      rw [hpeq, Graph.Walk.edges_append, Graph.Walk.edges_cons, List.nodup_append,
        List.nodup_cons] at hnd
      have heF := Set.disjoint_left.mp hdjp hep
      rcases hxy.eq_and_eq_or_eq_and_eq hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine no_unbalancedFigure_in_isSignedTree_comp Γ K hKT
          (fun f hf ↦ (hDI (.inl (.inl hf))).resolve_left fun h ↦ heF (.inl (h ▸ hf))) hF₁ hu
          (K.property.isClosedSubgraph.mem_vertexSet_of_reachable haK
            (reachable_restrict_of_walk Γ q₁.reverse ?_))
        simpa using fun f hf ↦
          (hDI (.inr (by rw [hpeq, Graph.Walk.edges_append]; simp [hf]))).resolve_left
            fun h ↦ hnd.2.2 f hf e (by simp) h
      · refine no_unbalancedFigure_in_isSignedTree_comp Γ K hKT
          (fun f hf ↦ (hDI (.inl (.inr hf))).resolve_left fun h ↦ heF (.inr (h ▸ hf))) hF₂ hv
          (K.property.isClosedSubgraph.mem_vertexSet_of_reachable haK
            (reachable_restrict_of_walk Γ q₂ fun f hf ↦ ?_))
        exact (hDI (.inr (by rw [hpeq, Graph.Walk.edges_append,
          Graph.Walk.edges_cons]; simp [hf]))).resolve_left fun h ↦ hnd.2.1.1 (h ▸ hf)

private lemma exists_isSignedCircuit_mem_insert {V E : Type*} (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] {F : Set E} (hPF : (Γ.restrictEdges F).IsSignedPseudoForest) {e : E}
    (hnot : ¬ (Γ.restrictEdges (insert e F)).IsSignedPseudoForest) :
    ∃ D ⊆ insert e F, e ∈ D ∧ (Γ.IsBalancedCircle D ∨ Γ.IsHandcuff D) := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨D, hDF, hDC⟩ := (Γ.signedMatroid_dep_iff_exists_isSignedCircuit _).mp
    ((Γ.signedMatroid_dep_iff _).mpr hnot)
  have heD : e ∈ D := by_contra fun he' ↦
    (((Γ.signedMatroid_indep_iff F).mpr hPF).subset
      fun x hx ↦ (hDF hx).resolve_left fun h ↦ he' (h ▸ hx)).not_dep
      ((Γ.signedMatroid_dep_iff D).mpr ((isSignedCircuit_def Γ D).mp hDC).1)
  exact ⟨D, hDF, heD, (Γ.isSignedCircuit_iff_isBalancedCircle_or_isHandcuff D).mp hDC⟩

private lemma isBalanced_induceComponent_of_isSignedTree_isBasis {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] {I S : Set E}
    (hI : Γ.signedMatroid.IsBasis I S) (K : (Γ.restrictEdges I).toLinkGraph.ConnectedComponent)
    (hKT : ((Γ.restrictEdges I).induceComponent K).IsSignedTree) :
    ∃ K_S : (Γ.restrictEdges S).toLinkGraph.ConnectedComponent,
      V(K.val) = V(K_S.val) ∧ ((Γ.restrictEdges S).induceComponent K_S).IsBalanced := by
  classical
  let ΓI := Γ.restrictEdges I; let ΓS := Γ.restrictEdges S
  have hPF : ΓI.IsSignedPseudoForest := (Γ.signedMatroid_indep_iff I).mp hI.indep
  have hmax : ∀ e ∈ S \ I, ¬ (Γ.restrictEdges (insert e I)).IsSignedPseudoForest :=
    fun e he hPF' ↦ (hI.insert_dep he).not_indep ((Γ.signedMatroid_indep_iff _).mpr hPF')
  obtain ⟨v₀, hv₀⟩ := K.property.nonempty
  let K_S := ΓS.toLinkGraph.connectedComponentOf v₀ (Set.mem_univ _)
  have hno_cross : ∀ e ∈ S, ∀ u v : V, Γ.toLinkGraph.IsLink e u v →
      u ∈ V(K.val) → v ∈ V(K.val) := fun e heS u v huv huK ↦ by_contra fun hvK ↦ by
    have heI : e ∉ I := fun heI ↦ hvK (K.property.isClosedSubgraph.mem_vertexSet_of_reachable huK
      ((Γ.toLinkGraph_restrictEdges_isLink I ⟨e, heI⟩ u v).mpr huv).reachable)
    refine hmax e ⟨heS, heI⟩ (by_contra fun hnot ↦ ?_)
    obtain ⟨D, hDF, heD, hB | hH⟩ := exists_isSignedCircuit_mem_insert Γ hPF hnot
    · exact hvK <| K.eq_connectedComponentOf huK ▸ (Graph.mem_vertexSet_connectedComponentOf_iff
        (Set.mem_univ _)).mpr (reachable_endpoints_of_circle_sdiff Γ hB.1 heD huv
          fun f ⟨hfD, hfe⟩ ↦ (hDF hfD).resolve_left hfe).1
    · exact not_isHandcuff_subset_insert_of_isSignedTree Γ _ (K.eq_connectedComponentOf huK ▸ hKT)
        hDF heD hH (.inr ⟨u, v, huv, Graph.mem_vertexSet_connectedComponentOf_self _⟩)
  have hV_eq : V(K.val) = V(K_S.val) := subset_antisymm
    (K.eq_connectedComponentOf hv₀ ▸ restrict_comp_subset_of_subset Γ hI.subset v₀) fun x hx ↦ by
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp ((mem_restrict_comp_iff Γ S v₀ x).mp hx)
      have h : ∀ {a b : V}, (Γ.toLinkGraph.restrict S).Walk a b → a ∈ V(K.val) → b ∈ V(K.val) := by
        intro a b w ha; induction w with
        | nil => exact ha | @cons _ _ _ f hf _ ih => exact ih (hno_cross f hf.1 _ _ hf.2 ha)
      exact h p hv₀
  obtain ⟨A, hA⟩ := (isBalanced_iff_exists_switchVertices_isPosLink (ΓI.induceComponent K)).mp
    ((isBalanced_iff_isSignedTree_of_pseudoTreeCases (hPF K)).mpr hKT)
  let A' : Set V := {v : V | ∃ hv : v ∈ V(K.val), ⟨v, hv⟩ ∈ A}
  have hI_pos : ∀ f : ΓI.compEdges K, ((Γ.switchVertices A').edge f.val.val).isPosLink = true :=
    fun f ↦ by
      have hf := (mapEdgeSpec_flags
        Subtype.val (((ΓI.induceComponent K).switchVertices A).edge f)).1
      rw [mapEdgeSpec_switchVertices (induceComponent_restrictEdges_mapEdgeSpec Γ I K f) A A'
        fun ⟨x, hx⟩ ↦ ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩] at hf
      exact hf.trans (hA f)
  let A_S : Set V(K_S.val) := {x : V(K_S.val) | x.val ∈ A'}
  refine ⟨K_S, hV_eq, (isBalanced_iff_exists_switchVertices_isPosLink
    (ΓS.induceComponent K_S)).mpr ⟨A_S, fun e ↦ ?_⟩⟩
  have hf := (mapEdgeSpec_flags
    Subtype.val (((ΓS.induceComponent K_S).switchVertices A_S).edge e)).1
  rw [mapEdgeSpec_switchVertices (induceComponent_restrictEdges_mapEdgeSpec Γ S K_S e)
    A_S A' (fun _ ↦ Iff.rfl)] at hf
  rw [← hf]
  have hm := (ΓS.mem_compEdges_iff_incVertex_mem K_S e.val).mp e.property
  rw [restrictEdges_edge] at hm
  by_cases heI : e.val.val ∈ I
  · exact hI_pos ⟨⟨e.val.val, heI⟩,
      (ΓI.mem_compEdges_iff_incVertex_mem K _).mpr (by rw [restrictEdges_edge]; exact hV_eq ▸ hm)⟩
  · obtain ⟨D, hDI, heD, hB | hH⟩ :=
      exists_isSignedCircuit_mem_insert Γ hPF (hmax e.val.val ⟨e.val.property, heI⟩)
    · have hel := isLink_of_mem_edgeSet_toLinkGraph (hB.1.subset_edgeSet heD)
      have hfl := (mapEdgeSpec_flags Subtype.val ((ΓS.induceComponent K_S).edge e)).2.2.1
      rw [induceComponent_restrictEdges_mapEdgeSpec, hel] at hfl
      cases hs : (ΓS.induceComponent K_S).edge e with
      | negLoop _ | halfedge _ => rw [hs] at hfl; cases hfl
      | posLink u₀ v₀ | negLink u₀ v₀ =>
        have hlink_e : Γ.toLinkGraph.IsLink e.val.val u₀.val v₀.val :=
          (induceComponent_restrictEdges_isLink_iff Γ S K_S e u₀ v₀).mp
            (by rw [toLinkGraph_isLink, hs]; tauto)
        have hBsw := (isBalancedCircle_switchVertices Γ A' D).mpr hB
        obtain ⟨q, _, _, hq_edges, _⟩ := hB.1.exists_isPath_split_of_mem heD hlink_e
        have hneg_sub : {f ∈ D | ((Γ.switchVertices A').edge f).isNegLink = true} ⊆ {e.val.val} :=
          fun f ⟨hfD, hfn⟩ ↦ by_contra fun hne ↦ by
            have hfI : f ∈ I := (hDI hfD).resolve_left hne
            obtain ⟨x, y, hxy, q₁, _, hqeq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp
              (show f ∈ q.edges from show f ∈ {g | g ∈ q.edges} from hq_edges ▸ ⟨hfD, hne⟩)
            have hq₁I : ∀ g ∈ q₁.edges, g ∈ I := fun g hg ↦
              have hgD : g ∈ D \ {e.val.val} :=
                hq_edges ▸ (show g ∈ q.edges by rw [hqeq, Graph.Walk.edges_append]; simp [hg])
              (hDI hgD.1).resolve_left hgD.2
            have hxK := K.property.isClosedSubgraph.mem_vertexSet_of_reachable
              (hV_eq.symm ▸ u₀.property) (reachable_restrict_of_walk Γ q₁ hq₁I)
            have hyK := K.property.isClosedSubgraph.mem_vertexSet_of_reachable hxK
              ((Γ.toLinkGraph_restrictEdges_isLink I ⟨f, hfI⟩ x y).mpr hxy).reachable
            have hfpos := hI_pos ⟨⟨f, hfI⟩, (ΓI.mem_compEdges_iff_incVertex_mem K _).mpr <| by
              rw [restrictEdges_edge]
              rcases incVertex_mem_of_toLinkGraph_isLink Γ hxy with h | h <;>
                rw [h]; exacts [hxK, hyK]⟩
            cases hs' : (Γ.switchVertices A').edge f <;> rw [hs'] at hfn hfpos <;>
              first | exact Bool.noConfusion hfn | exact Bool.noConfusion hfpos
        have hnot_neg : ((Γ.switchVertices A').edge e.val.val).isNegLink = false :=
          Bool.eq_false_iff.mpr fun hne ↦ absurd ((subset_antisymm hneg_sub
            (Set.singleton_subset_iff.mpr ⟨heD, hne⟩) ▸ hBsw.2 : Even ({e.val.val} : Set E).ncard))
            (by simp)
        have hsw_link := (isLink_switchVertices Γ A' e.val.val).trans hel
        cases hs' : (Γ.switchVertices A').edge e.val.val with
        | posLink _ _ => rfl | negLink _ _ => rw [hs'] at hnot_neg; cases hnot_neg
        | negLoop _ | halfedge _ => rw [hs'] at hsw_link; cases hsw_link
    · refine False.elim <| not_isHandcuff_subset_insert_of_isSignedTree Γ _
        (K.eq_connectedComponentOf (hV_eq ▸ hm) ▸ hKT) hDI heD hH ?_
      cases hel : (Γ.edge e.val.val).isLink with
      | false => exact .inl ⟨rfl, Graph.mem_vertexSet_connectedComponentOf_self _⟩
      | true =>
        obtain ⟨u₀, v₀, hlink_e⟩ := Γ.toLinkGraph.exists_isLink_of_mem_edgeSet
          ((Γ.edgeSet_toLinkGraph ▸ Set.mem_ofPred_eq.mpr hel : e.val.val ∈ E(Γ.toLinkGraph)))
        rcases incVertex_mem_of_toLinkGraph_isLink Γ hlink_e with h | h
        exacts [.inr ⟨u₀, v₀, hlink_e, h ▸ Graph.mem_vertexSet_connectedComponentOf_self _⟩,
          .inr ⟨v₀, u₀, hlink_e.symm, h ▸ Graph.mem_vertexSet_connectedComponentOf_self _⟩]

private lemma pseudoTree_atMostOne_unbal {V E : Type*} {Γ : SignedBidirectedGraph V E}
    (hc : Γ.IsSignedTree ∨ Γ.IsHalfedgeTree ∨ Γ.IsLoopTree ∨ Γ.IsSignedPseudoTree) :
    (∀ e₁ e₂, (Γ.edge e₁).isLink = false → (Γ.edge e₂).isLink = false → e₁ = e₂) ∧
    (∀ e C, (Γ.edge e).isLink = false → Γ.toLinkGraph.IsCircle C → False) ∧
    (∀ C₁ C₂, Γ.toLinkGraph.IsCircle C₁ → Γ.toLinkGraph.IsCircle C₂ → C₁ = C₂) ∧
    (∀ C, ¬ Γ.IsBalancedCircle C) := by
  have of_for : Γ.toLinkGraph.IsForest →
      (∀ e C, (Γ.edge e).isLink = false → Γ.toLinkGraph.IsCircle C → False) ∧
      (∀ C₁ C₂, Γ.toLinkGraph.IsCircle C₁ → Γ.toLinkGraph.IsCircle C₂ → C₁ = C₂) ∧
      (∀ C, ¬ Γ.IsBalancedCircle C) := fun hfor ↦
    have noC : ∀ C, ¬ Γ.toLinkGraph.IsCircle C := fun C hC ↦
      let ⟨_, _, p, hp, _⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
      Graph.isForest_def.mp hfor p hp
    ⟨fun _ C _ hC ↦ noC C hC, fun C₁ _ hC₁ _ ↦ absurd hC₁ (noC C₁), fun C hC ↦ noC C hC.1⟩
  rcases hc with hT | hH | hL | hP
  · refine ⟨fun e₁ _ h1 _ ↦ ?_, of_for hT.2.1⟩
    cases hs : Γ.edge e₁ <;> rw [hs] at h1; exacts [Bool.noConfusion h1, Bool.noConfusion h1,
      absurd ⟨e₁, by rw [hs]; rfl⟩ hT.2.2.2, absurd ⟨e₁, by rw [hs]; rfl⟩ hT.2.2.1]
  · obtain ⟨_, _, hu⟩ := hH.2.2.1
    have hh : ∀ e, (Γ.edge e).isLink = false → (Γ.edge e).isHalfedge = true := fun e he ↦ by
      cases hs : Γ.edge e <;> rw [hs] at he
      exacts [Bool.noConfusion he, Bool.noConfusion he, absurd ⟨e, by rw [hs]; rfl⟩ hH.2.2.2, rfl]
    exact ⟨fun e₁ e₂ h1 h2 ↦ (hu e₁ (hh e₁ h1)).trans (hu e₂ (hh e₂ h2)).symm, of_for hH.2.1⟩
  · obtain ⟨_, _, hu⟩ := hL.2.2.2
    have hl : ∀ e, (Γ.edge e).isLink = false → (Γ.edge e).isNegLoop = true := fun e he ↦ by
      cases hs : Γ.edge e <;> rw [hs] at he
      exacts [Bool.noConfusion he, Bool.noConfusion he, rfl, absurd ⟨e, by rw [hs]; rfl⟩ hL.2.2.1]
    exact ⟨fun e₁ e₂ h1 h2 ↦ (hu e₁ (hl e₁ h1)).trans (hu e₂ (hl e₂ h2)).symm, of_for hL.2.1⟩
  · obtain ⟨_, _, hu⟩ := hP.2.2.2.1
    have noNL : ∀ e, (Γ.edge e).isLink = false → False := fun e he ↦ by
      cases hs : Γ.edge e <;> rw [hs] at he
      exacts [Bool.noConfusion he, Bool.noConfusion he,
        hP.2.2.1 ⟨e, by rw [hs]; rfl⟩, hP.2.1 ⟨e, by rw [hs]; rfl⟩]
    exact ⟨fun e₁ _ h1 _ ↦ absurd h1 (noNL e₁), fun e _ h1 _ ↦ noNL e h1,
      fun C₁ C₂ hC₁ hC₂ ↦ (hu C₁ hC₁).trans (hu C₂ hC₂).symm,
      fun C hC ↦ ((isUnbalancedCircle_iff_not_isBalancedCircle Γ C).mp (hP.2.2.2.2 C hC.1)).2 hC⟩

private lemma exists_nonlink_or_isCircle_of_not_isBalanced {V E : Type*}
    {Γ : SignedBidirectedGraph V E} (hnb : ¬ Γ.IsBalanced) :
    (∃ e : E, (Γ.edge e).isLink = false) ∨ (∃ C : Set E, Γ.toLinkGraph.IsCircle C) := by
  rw [isBalanced_def, not_and_or, not_and_or, not_not, not_not] at hnb
  rcases hnb with ⟨e, he⟩ | ⟨e, he⟩ | hC
  · exact .inl ⟨e, by cases hs : Γ.edge e <;> rw [hs] at he <;> first | rfl | cases he⟩
  · exact .inl ⟨e, by cases hs : Γ.edge e <;> rw [hs] at he <;> first | rfl | cases he⟩
  · push Not at hC; obtain ⟨C, hC, _⟩ := hC; exact .inr ⟨C, hC⟩

private lemma not_isSignedPseudoForest_insert_of_isSignedSpanning {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {I : Set E}
    (hsp : Γ.IsSignedSpanning I) {e : E} (heI : e ∉ I) :
    ¬ (Γ.restrictEdges (insert e I)).IsSignedPseudoForest := by
  classical
  intro hPF'; let ΓI := Γ.restrictEdges I; let Γ' := Γ.restrictEdges (insert e I)
  have emb_comp : ∀ (K₁ : ΓI.toLinkGraph.ConnectedComponent)
      (K₂ : Γ'.toLinkGraph.ConnectedComponent) (hV : V(K₁.val) ⊆ V(K₂.val)),
      ((∃ f : ΓI.compEdges K₁, ((ΓI.induceComponent K₁).edge f).isLink = false) ∨
        (∃ C : Set (ΓI.compEdges K₁), (ΓI.induceComponent K₁).toLinkGraph.IsCircle C)) →
      (∃ g : Γ'.compEdges K₂, ((Γ'.induceComponent K₂).edge g).isLink = false ∧ g.val.val ∈ I ∧
          (Γ.edge g.val.val).incVertex ∈ V(K₁.val)) ∨
        (∃ C : Set (Γ'.compEdges K₂), (Γ'.induceComponent K₂).toLinkGraph.IsCircle C ∧
          ∀ g ∈ C, g.val.val ∈ I ∧ (Γ.edge g.val.val).incVertex ∈ V(K₁.val)) := by
    intro K₁ K₂ hV h
    let fE := subCompE (Set.subset_insert e I) hV
    have hedge := subComp_hedge (Set.subset_insert e I) hV (K₁ := K₁) (K₂ := K₂)
    have hmem : ∀ f : ΓI.compEdges K₁,
        f.val.val ∈ I ∧ (Γ.edge f.val.val).incVertex ∈ V(K₁.val) := fun f ↦
      ⟨f.val.property, by
        have hm := (ΓI.mem_compEdges_iff_incVertex_mem K₁ f.val).mp f.property
        rwa [restrictEdges_edge] at hm⟩
    rcases h with ⟨f, hf⟩ | ⟨C, hC⟩
    · have hfl := (mapEdgeSpec_flags (fun x : V(K₁.val) ↦ (⟨x.val, hV x.property⟩ : V(K₂.val)))
        ((ΓI.induceComponent K₁).edge f)).2.2.1
      rw [hedge f] at hfl; exact .inl ⟨fE f, hfl.trans hf, hmem f⟩
    · exact .inr ⟨fE '' C, mapEdgeSpec_isCircle (subV_inj hV)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (·.val.val) h))) hedge hC,
        by rintro _ ⟨f, _, rfl⟩; exact hmem f⟩
  cases hlink : (Γ.edge e).isLink with
  | false =>
    let v := (Γ.edge e).incVertex; let K_I := ΓI.toLinkGraph.connectedComponentOf v (Set.mem_univ _)
    let K_Γ := Γ.toLinkGraph.connectedComponentOf v (Set.mem_univ _)
    let K' := Γ'.toLinkGraph.connectedComponentOf v (Set.mem_univ _)
    have hK_Γ_nb : ¬ (Γ.induceComponent K_Γ).IsBalanced := fun hbal ↦ by
      let eΓ : Γ.compEdges K_Γ := ⟨e, (Γ.mem_compEdges_iff_incVertex_mem K_Γ e).mpr
        (Graph.mem_vertexSet_connectedComponentOf_self _)⟩
      have hf := (mapEdgeSpec_flags Subtype.val ((Γ.induceComponent K_Γ).edge eΓ)).2.2.1
      rw [induceComponent_mapEdgeSpec, hlink] at hf
      cases hs : (Γ.induceComponent K_Γ).edge eΓ <;> rw [hs] at hf
      exacts [Bool.noConfusion hf, Bool.noConfusion hf,
        hbal.2.1 ⟨eΓ, by rw [hs]; rfl⟩, hbal.1 ⟨eΓ, by rw [hs]; rfl⟩]
    let e' : Γ'.compEdges K' := ⟨⟨e, .inl rfl⟩, (Γ'.mem_compEdges_iff_incVertex_mem K' _).mpr
      (by rw [restrictEdges_edge]; exact Graph.mem_vertexSet_connectedComponentOf_self _)⟩
    have he'_nl : ((Γ'.induceComponent K').edge e').isLink = false := by
      rw [← (mapEdgeSpec_flags Subtype.val ((Γ'.induceComponent K').edge e')).2.2.1,
        induceComponent_restrictEdges_mapEdgeSpec, hlink]
    have hobs := pseudoTree_atMostOne_unbal (hPF' K')
    rcases emb_comp K_I K' (restrict_comp_subset_of_subset Γ (Set.subset_insert e I) v)
        (exists_nonlink_or_isCircle_of_not_isBalanced
          (hsp.2 K_Γ hK_Γ_nb K_I (restrict_comp_subset_univ Γ I v))) with
      ⟨g, hg_nl, hgI, _⟩ | ⟨C, hC, _⟩
    · exact heI ((congrArg (·.val.val) (hobs.1 e' g he'_nl hg_nl) : e = g.val.val) ▸ hgI)
    · exact hobs.2.1 e' C he'_nl hC
  | true =>
    obtain ⟨u, v, huv⟩ := Γ.toLinkGraph.exists_isLink_of_mem_edgeSet
      ((Γ.edgeSet_toLinkGraph ▸ Set.mem_ofPred_eq.mpr hlink : e ∈ E(Γ.toLinkGraph)))
    let K_u := ΓI.toLinkGraph.connectedComponentOf u (Set.mem_univ _)
    let K_v := ΓI.toLinkGraph.connectedComponentOf v (Set.mem_univ _)
    let K_Γ := Γ.toLinkGraph.connectedComponentOf u (Set.mem_univ _)
    let K' := Γ'.toLinkGraph.connectedComponentOf u (Set.mem_univ _)
    have hu_K' : u ∈ V(K'.val) := Graph.mem_vertexSet_connectedComponentOf_self _
    have hv_K' : v ∈ V(K'.val) :=
      (Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr
        ((Γ.toLinkGraph_restrictEdges_isLink (insert e I) ⟨e, .inl rfl⟩ u v).mpr huv).reachable
    have hVu_K' : V(K_u.val) ⊆ V(K'.val) :=
      restrict_comp_subset_of_subset Γ (Set.subset_insert e I) u
    have hVv_K' : V(K_v.val) ⊆ V(K'.val) := fun x hx ↦ K'.eq_connectedComponentOf hv_K' ▸
      restrict_comp_subset_of_subset Γ (Set.subset_insert e I) v hx
    let e' : Γ'.compEdges K' := ⟨⟨e, .inl rfl⟩,
      (Γ'.mem_compEdges_iff_incVertex_mem K' _).mpr <| by
        rw [restrictEdges_edge]; rcases incVertex_mem_of_toLinkGraph_isLink Γ huv with h | h <;>
          rw [h]; exacts [hu_K', hv_K']⟩
    have mk_circ_with_e : ∀ hvKu : v ∈ V(K_u.val), ∃ C' : Set (Γ'.compEdges K'),
        (Γ'.induceComponent K').toLinkGraph.IsCircle C' ∧ e' ∈ C' := fun hvKu ↦ by
      obtain ⟨p₀, hp₀⟩ := ((ΓI.induceComponent_toLinkGraph_connected K_u).reachable
        (Set.mem_univ ⟨v, hvKu⟩) (Set.mem_univ
          ⟨u, Graph.mem_vertexSet_connectedComponentOf_self _⟩)).exists_isPath
      let fV : V(K_u.val) → V(K'.val) := fun x ↦ ⟨x.val, hVu_K' x.property⟩
      let fE := subCompE (Set.subset_insert e I) hVu_K'
      let hl' : ∀ (g : ΓI.compEdges K_u) (x y : V(K_u.val)),
          (ΓI.induceComponent K_u).toLinkGraph.IsLink g x y →
            (Γ'.induceComponent K').toLinkGraph.IsLink (fE g) (fV x) (fV y) := fun g x y h ↦
        (induceComponent_restrictEdges_isLink_iff Γ _ K' (fE g) (fV x) (fV y)).mpr
          ((induceComponent_restrictEdges_isLink_iff Γ I K_u g x y).mp h)
      let p₁ := mapWalk fV fE hl' p₀
      have he'_in : (Γ'.induceComponent K').toLinkGraph.IsLink e' ⟨u, hu_K'⟩ ⟨v, hVu_K' hvKu⟩ :=
        (induceComponent_restrictEdges_isLink_iff Γ _ K' e' _ _).mpr huv
      exact ⟨insert e' {g | g ∈ p₁.edges}, Graph.isCircle_iff_exists_isCycle.mpr ⟨⟨u, hu_K'⟩,
        Set.mem_univ _, .cons e' he'_in p₁, (Graph.Walk.cons_isCycle_iff e' he'_in p₁).mpr
          ⟨by rw [Graph.Walk.isPath_def, (mapWalk_edges_support fV fE hl' p₀).2]
              exact ((Graph.Walk.isPath_def _).mp hp₀).map (subV_inj hVu_K'),
           fun hm ↦ by
             rw [(mapWalk_edges_support fV fE hl' p₀).1, List.mem_map] at hm
             obtain ⟨g, _, hge⟩ := hm
             exact heI ((congrArg (·.val.val) hge : g.val.val = e) ▸ g.val.property)⟩,
        by ext; simp⟩, Set.mem_insert e' _⟩
    have hobs := pseudoTree_atMostOne_unbal (hPF' K')
    by_cases hbal_u : (ΓI.induceComponent K_u).IsBalanced
    · obtain ⟨K'', hV_Ku_K''⟩ := hsp.1 K_u hbal_u
      have hK'' : K'' = K_Γ := Graph.ConnectedComponent.eq_of_mem_of_mem
        (hV_Ku_K'' ▸ Graph.mem_vertexSet_connectedComponentOf_self _)
        (Graph.mem_vertexSet_connectedComponentOf_self _)
      rw [hK''] at hV_Ku_K''
      have hKΓ_bal : (Γ.induceComponent K_Γ).IsBalanced := by_contra fun hnb ↦
        hsp.2 K_Γ hnb K_u hV_Ku_K''.subset hbal_u
      obtain ⟨C', hC', _⟩ := mk_circ_with_e <| by
        rw [hV_Ku_K'', Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
        exact huv.reachable
      exact hobs.2.2.2 C' ((isBalanced_induceComponent_of_le Γ
        (restrict_comp_subset_univ Γ (insert e I) u) hKΓ_bal).2.2 C' hC')
    · by_cases huv_reach : ΓI.toLinkGraph.Reachable u v
      · obtain ⟨C_new, hC_new, he'_C⟩ := mk_circ_with_e
          ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr huv_reach)
        rcases emb_comp K_u K' hVu_K' (exists_nonlink_or_isCircle_of_not_isBalanced hbal_u) with
          ⟨g, hg_nl, _, _⟩ | ⟨C₀, hC₀, hC₀_I⟩
        · exact hobs.2.1 g C_new hg_nl hC_new
        · exact heI (hC₀_I _ ((hobs.2.2.1 C_new C₀ hC_new hC₀) ▸ he'_C)).1
      · have hbal_v : ¬ (ΓI.induceComponent K_v).IsBalanced := fun hbal ↦ by
          obtain ⟨K'', hV_Kv_K''⟩ := hsp.1 K_v hbal
          have hK'' : K'' = K_Γ := Graph.ConnectedComponent.eq_of_mem_of_mem
            (hV_Kv_K'' ▸ Graph.mem_vertexSet_connectedComponentOf_self _)
            ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr huv.reachable)
          have hmem : u ∈ V(K_v.val) := by
            rw [hV_Kv_K'', hK'', Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
            exact Graph.Reachable.refl (Set.mem_univ _)
          exact huv_reach ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mp
            hmem).symm
        have hdisj_uv : Disjoint V(K_u.val) V(K_v.val) := Set.disjoint_left.mpr fun z hzu hzv ↦ by
          rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)] at hzu hzv
          exact huv_reach (hzu.trans hzv.symm)
        rcases emb_comp K_u K' hVu_K' (exists_nonlink_or_isCircle_of_not_isBalanced hbal_u) with
          ⟨g₁, hg₁_nl, _, hg₁_V⟩ | ⟨C₁, hC₁, hC₁_V⟩ <;>
        rcases emb_comp K_v K' hVv_K' (exists_nonlink_or_isCircle_of_not_isBalanced hbal_v) with
          ⟨g₂, hg₂_nl, _, hg₂_V⟩ | ⟨C₂, hC₂, hC₂_V⟩
        · exact Set.disjoint_left.mp hdisj_uv hg₁_V (hobs.1 g₁ g₂ hg₁_nl hg₂_nl ▸ hg₂_V)
        · exact hobs.2.1 g₁ C₂ hg₁_nl hC₂
        · exact hobs.2.1 g₂ C₁ hg₂_nl hC₁
        · obtain ⟨g, hgC₁⟩ := hC₁.nonempty
          exact Set.disjoint_left.mp hdisj_uv (hC₁_V g hgC₁).2
            (hC₂_V g ((hobs.2.2.1 C₁ C₂ hC₁ hC₂) ▸ hgC₁)).2

private noncomputable def treeCompEquivBalancedCompOfIsBasis {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] {I S : Set E}
    (hI : Γ.signedMatroid.IsBasis I S) :
    {K : (Γ.restrictEdges I).toLinkGraph.ConnectedComponent //
        ((Γ.restrictEdges I).induceComponent K).IsSignedTree} ≃
      {K_S : (Γ.restrictEdges S).toLinkGraph.ConnectedComponent //
        ((Γ.restrictEdges S).induceComponent K_S).IsBalanced} := by
  classical
  let ΓI := Γ.restrictEdges I
  have hPF : ΓI.IsSignedPseudoForest := (Γ.signedMatroid_indep_iff I).mp hI.indep
  let ex := isBalanced_induceComponent_of_isSignedTree_isBasis Γ hI
  let bwd (K_S : (Γ.restrictEdges S).toLinkGraph.ConnectedComponent)
      (hbal : ((Γ.restrictEdges S).induceComponent K_S).IsBalanced) :
      {K : ΓI.toLinkGraph.ConnectedComponent // (ΓI.induceComponent K).IsSignedTree} :=
    ⟨_, (isBalanced_iff_isSignedTree_of_pseudoTreeCases (hPF _)).mp
      (isBalanced_induceComponent_of_subset Γ hI.subset (K_S.eq_connectedComponentOf
        (Classical.choose_spec K_S.property.nonempty) ▸
          restrict_comp_subset_of_subset Γ hI.subset _) hbal)⟩
  refine ⟨fun ⟨K, hKT⟩ ↦ ⟨(ex K hKT).choose, (ex K hKT).choose_spec.2⟩,
    fun ⟨K_S, hbal⟩ ↦ bwd K_S hbal, fun ⟨K, hKT⟩ ↦ Subtype.ext ?_,
    fun ⟨K_S, hbal⟩ ↦ Subtype.ext ?_⟩
  · exact Graph.ConnectedComponent.eq_of_mem_of_mem
      (Graph.mem_vertexSet_connectedComponentOf_self _)
      ((ex K hKT).choose_spec.1.symm.subset (Classical.choose_spec _))
  · let p := bwd K_S hbal
    exact Graph.ConnectedComponent.eq_of_mem_of_mem
      ((ex p.val p.property).choose_spec.1.subset (Graph.mem_vertexSet_connectedComponentOf_self _))
      (Classical.choose_spec K_S.property.nonempty)

private lemma treeCompCount_eq_balancedCompCount_of_isBasis {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] {I S : Set E}
    (hI : Γ.signedMatroid.IsBasis I S) :
    (Γ.restrictEdges I).treeCompCount = (Γ.restrictEdges S).balancedCompCount := by
  change Set.ncard {K : (Γ.restrictEdges I).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges I).induceComponent K).IsSignedTree} =
    Set.ncard {K_S : (Γ.restrictEdges S).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges S).induceComponent K_S).IsBalanced}
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (treeCompEquivBalancedCompOfIsBasis Γ hI)

private lemma balancedCompCount_restrictEdges_univ {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    (Γ.restrictEdges Set.univ).balancedCompCount = Γ.balancedCompCount := by
  classical
  change Set.ncard {K : (Γ.restrictEdges Set.univ).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges Set.univ).induceComponent K).IsBalanced} =
    Set.ncard {K' : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K').IsBalanced}
  rw [Set.ncard_def, Set.ncard_def]
  let Γu := Γ.restrictEdges Set.univ
  have hr := restrictEdges_univ_reachable_iff Γ
  have hV₁ : ∀ K : Γu.toLinkGraph.ConnectedComponent,
      V(K.val) = V((Γ.toLinkGraph.connectedComponentOf
        (Classical.choose K.property.nonempty) (Set.mem_univ _)).val) := fun K ↦
    comp_vertexSet_eq_of_reachable_iff rfl rfl hr K (Classical.choose_spec K.property.nonempty)
  have hV₂ : ∀ K' : Γ.toLinkGraph.ConnectedComponent,
      V((Γu.toLinkGraph.connectedComponentOf
        (Classical.choose K'.property.nonempty) (Set.mem_univ _)).val) = V(K'.val) := fun K' ↦
    (comp_vertexSet_eq_of_reachable_iff rfl rfl (fun x y ↦ (hr x y).symm) K'
      (Classical.choose_spec K'.property.nonempty)).symm
  refine Nat.card_congr
    ⟨fun ⟨K, h⟩ ↦ ⟨_, (isBalanced_induceComponent_restrict_iff Γ K _ (hV₁ K)
       fun _ ↦ Set.mem_univ _).mp h⟩,
     fun ⟨K', h⟩ ↦ ⟨_, (isBalanced_induceComponent_restrict_iff Γ _ K' (hV₂ K')
       fun _ ↦ Set.mem_univ _).mpr h⟩,
     fun ⟨K, _⟩ ↦ Subtype.ext <| Graph.ConnectedComponent.eq_of_mem_of_mem
       (Graph.mem_vertexSet_connectedComponentOf_self _)
       ((hV₁ K).symm.subset (Classical.choose_spec _)),
     fun ⟨K', _⟩ ↦ Subtype.ext <| Graph.ConnectedComponent.eq_of_mem_of_mem
       (Graph.mem_vertexSet_connectedComponentOf_self _)
       ((hV₂ K').subset (Classical.choose_spec _))⟩

private lemma balancedCompCount_le_card {V E : Type*} [Fintype V]
    (Γ : SignedBidirectedGraph V E) : Γ.balancedCompCount ≤ Fintype.card V := by
  classical
  have hinj : Injective (fun K : Γ.toLinkGraph.ConnectedComponent ↦
      Classical.choose K.property.nonempty) := fun K₁ K₂ h ↦ by
    have h12 : Classical.choose K₁.property.nonempty = Classical.choose K₂.property.nonempty := h
    exact Graph.ConnectedComponent.eq_of_mem_of_mem (Classical.choose_spec K₁.property.nonempty)
      (h12 ▸ Classical.choose_spec K₂.property.nonempty)
  let _ : Fintype Γ.toLinkGraph.ConnectedComponent := Fintype.ofInjective _ hinj
  exact ((Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])).trans
    (Fintype.card_le_of_injective _ hinj)

private lemma connected_comp_isBalanced_iff {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (hconn : Γ.toLinkGraph.Connected) :
    ∃ K₀ : Γ.toLinkGraph.ConnectedComponent,
      (∀ K, K = K₀) ∧ ((Γ.induceComponent K₀).IsBalanced ↔ Γ.IsBalanced) := by
  obtain ⟨v₀⟩ := hconn.nonempty; let K₀ := Γ.toLinkGraph.connectedComponentOf v₀ (Set.mem_univ _)
  have hV : V(K₀.val) = Set.univ := by
    ext x; rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
    exact iff_of_true (hconn.reachable (Set.mem_univ v₀) (Set.mem_univ x)) (Set.mem_univ x)
  refine ⟨K₀, fun K ↦ let ⟨w, hw⟩ := K.property.nonempty
    Graph.ConnectedComponent.eq_of_mem_of_mem hw
      ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr
        (hconn.reachable (Set.mem_univ v₀) (Set.mem_univ w))), mapEdgeSpec_equiv_isBalanced
    ⟨Subtype.val, fun x ↦ ⟨x, hV ▸ Set.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨Subtype.val, fun e ↦ ⟨e, (Γ.mem_compEdges_iff_incVertex_mem K₀ e).mpr
      (hV ▸ Set.mem_univ _)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ (induceComponent_mapEdgeSpec Γ K₀)⟩

private lemma balancedCompCount_eq_one_of_connected {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (hconn : Γ.toLinkGraph.Connected) (hΓ : Γ.IsBalanced) : Γ.balancedCompCount = 1 := by
  obtain ⟨K₀, huniq, hbal⟩ := connected_comp_isBalanced_iff Γ hconn
  have hset : {K | (Γ.induceComponent K).IsBalanced} = {K₀} := by
    ext K; simp [huniq K, hbal.mpr hΓ]
  change Set.ncard {K | (Γ.induceComponent K).IsBalanced} = 1
  rw [hset, Set.ncard_singleton]

private lemma balancedCompCount_eq_zero_of_connected {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (hconn : Γ.toLinkGraph.Connected) (hΓ : ¬ Γ.IsBalanced) : Γ.balancedCompCount = 0 := by
  obtain ⟨K₀, huniq, hbal⟩ := connected_comp_isBalanced_iff Γ hconn
  have hset : {K | (Γ.induceComponent K).IsBalanced} = ∅ := by
    ext K; simp [huniq K, hbal, hΓ]
  change Set.ncard {K | (Γ.induceComponent K).IsBalanced} = 0
  rw [hset, Set.ncard_empty]

private lemma signedMatroid_ground {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] : Γ.signedMatroid.E = Set.univ := by
  ext e; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  have hne : (fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) e v : ℚ)) ≠ 0 := fun h ↦ by
    have hv := congrFun h (Γ.edge e).incVertex
    cases hs : Γ.edge e with
    | posLink u v =>
      have := Γ.ne_of_posLink hs
      have hinc : (Γ.edge e).incVertex = u := by rw [hs]; rfl
      rw [hinc, incidenceCol_posLink _ _ hs] at hv; simp [this] at hv
    | negLink u v =>
      have := Γ.ne_of_negLink hs
      have hinc : (Γ.edge e).incVertex = u := by rw [hs]; rfl
      rw [hinc, incidenceCol_negLink _ _ hs] at hv; simp [this] at hv
    | negLoop v =>
      have hinc : (Γ.edge e).incVertex = v := by rw [hs]; rfl
      rw [hinc, incidenceCol_negLoop _ _ hs] at hv; simp at hv
    | halfedge v =>
      have hinc : (Γ.edge e).incVertex = v := by rw [hs]; rfl
      rw [hinc, incidenceCol_halfedge _ _ hs] at hv; simp at hv
  exact ((Γ.signedMatroid_indep_iff {e}).mpr
    ((Γ.linearIndependent_incidenceCol_rat_iff (fun _ ↦ true) {e}).mp
      (linearIndependent_unique_iff.mpr hne))).subset_ground rfl

private lemma biasMatroid_eq_vectorMatroid {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    Γ.biasMatroid τ =
      Matroid.vectorMatroid ℚ (fun e v ↦ (Γ.incidenceCol τ e v : ℚ)) Set.univ := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [biasMatroid_eq_signedMatroid, Γ.signedMatroid_ground, Matroid.vectorMatroid_ground]
  · rw [Γ.biasMatroid_indep_iff τ I, Matroid.vectorMatroid_indep_iff,
      Γ.linearIndependent_incidenceCol_rat_iff τ I]
    exact (and_iff_right (Set.subset_univ I)).symm

private lemma deleteElem_signedMatroid_rank_eq {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (e : E) :
    (Γ.signedMatroid.delete {e}).rank = (Γ.restrictEdges ({e}ᶜ : Set E)).signedMatroid.rank := by
  let Γ' := Γ.restrictEdges ({e}ᶜ : Set E)
  have hE₁ : (Γ.signedMatroid.delete {e}).E = ({e}ᶜ : Set E) := by
    ext x; simp [Matroid.delete_ground, Γ.signedMatroid_ground]
  let f : ↥(Γ.signedMatroid.delete {e}).E ≃ ↥Γ'.signedMatroid.E :=
    ⟨fun x ↦ ⟨⟨x.val, hE₁ ▸ x.property⟩, Γ'.signedMatroid_ground ▸ Set.mem_univ _⟩,
      fun y ↦ ⟨y.val.val, hE₁.symm ▸ y.val.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (Matroid.Iso.ofForallIndep f fun I ↦ ?_).rank_eq
  let J : Set E := Subtype.val '' I; let J' : Set ({e}ᶜ : Set E) := Subtype.val '' (f '' I)
  have hJ_sub : J ⊆ ({e}ᶜ : Set E) := by rintro _ ⟨x, _, rfl⟩; exact hE₁ ▸ x.property
  let g : J' ≃ J :=
    ⟨fun y ↦ ⟨y.val.val, by
        obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := y.property; exact ⟨x, hx, congrArg (·.val) hy⟩⟩,
      fun x ↦ ⟨⟨x.val, hJ_sub x.property⟩, by
        obtain ⟨y, hy, hyx⟩ := x.property; exact ⟨f y, ⟨y, hy, rfl⟩, Subtype.ext hyx⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hinc : ∀ (y : ({e}ᶜ : Set E)) (v : V),
      Γ'.incidenceCol (fun _ ↦ true) y v = Γ.incidenceCol (fun _ ↦ true) y.val v := fun y v ↦ by
    have hy := restrictEdges_edge Γ {e}ᶜ y; cases h : Γ.edge y.val
    exacts [by rw [incidenceCol_posLink _ _ h, incidenceCol_posLink _ _ (hy.trans h)],
      by rw [incidenceCol_negLink _ _ h, incidenceCol_negLink _ _ (hy.trans h)],
      by rw [incidenceCol_negLoop _ _ h, incidenceCol_negLoop _ _ (hy.trans h)],
      by rw [incidenceCol_halfedge _ _ h, incidenceCol_halfedge _ _ (hy.trans h)]]
  rw [Matroid.deleteElem_indep_iff, Γ.signedMatroid_indep_iff,
    ← Γ.linearIndependent_incidenceCol_rat_iff (fun _ ↦ true) J, Γ'.signedMatroid_indep_iff,
    ← Γ'.linearIndependent_incidenceCol_rat_iff (fun _ ↦ true) J',
    and_iff_left (fun heJ ↦ hJ_sub heJ rfl)]
  exact (linearIndependent_equiv' g (by ext y v; exact congrArg Int.cast (hinc y.val v))).symm

private lemma not_isSignedSpanning_compl_singleton_iff {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (e : E) :
    ¬ Γ.IsSignedSpanning ({e}ᶜ : Set E) ↔
      (¬ Γ.toLinkGraph.IsBridge e ∧
        ¬ (Γ.induceComponent (Γ.toLinkGraph.connectedComponentOf
            (Γ.edge e).incVertex (Set.mem_univ _))).IsBalanced ∧
        ((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            (Γ.edge e).incVertex (Set.mem_univ _))).IsBalanced) ∨
      (∃ u v : V, Γ.toLinkGraph.IsLink e u v ∧ Γ.toLinkGraph.IsBridge e ∧
        (((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            u (Set.mem_univ _))).IsBalanced ∨
         ((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            v (Set.mem_univ _))).IsBalanced)) := by
  let Γ' := Γ.restrictEdges ({e}ᶜ : Set E); let v_e := (Γ.edge e).incVertex
  let K_e := Γ.toLinkGraph.connectedComponentOf v_e (Set.mem_univ _)
  let K'_of (x : V) := Γ'.toLinkGraph.connectedComponentOf x (Set.mem_univ _)
  have hreach_del : ∀ x y : V,
      Γ'.toLinkGraph.Reachable x y ↔ (Γ.toLinkGraph.deleteEdges {e}).Reachable x y := fun x y ↦ by
    rw [Γ.toLinkGraph_restrictEdges_reachable_iff,
      show Γ.toLinkGraph.restrict ({e}ᶜ : Set E) = Γ.toLinkGraph.deleteEdges {e} by
        ext <;> simp [and_comm]]
  have hsub_K : ∀ (K' : Γ'.toLinkGraph.ConnectedComponent) (K : Γ.toLinkGraph.ConnectedComponent),
      (∃ z, z ∈ V(K'.val) ∧ z ∈ V(K.val)) → V(K'.val) ⊆ V(K.val) := by
    rintro K' K ⟨z, hz', hz⟩ x hx; rw [K'.eq_connectedComponentOf hz', mem_restrict_comp_iff] at hx
    exact K.property.isClosedSubgraph.mem_vertexSet_of_reachable hz (hx.mono Graph.restrict_le)
  have hout_eq : ∀ {K : Γ.toLinkGraph.ConnectedComponent}, K ≠ K_e → ∀ x₀ ∈ V(K.val),
      V((K'_of x₀).val) = V(K.val) ∧
        ((Γ'.induceComponent (K'_of x₀)).IsBalanced ↔ (Γ.induceComponent K).IsBalanced) := by
    intro K hne x₀ hx₀
    have hve_not : v_e ∉ V(K.val) := fun hmem ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem hmem
      (Graph.mem_vertexSet_connectedComponentOf_self _))
    have hV : V((K'_of x₀).val) = V(K.val) := subset_antisymm
      (hsub_K (K'_of x₀) K ⟨x₀, Graph.mem_vertexSet_connectedComponentOf_self _, hx₀⟩) fun y hy ↦
        (Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr <| by
          obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (K.property.connected.reachable hx₀ hy)
          have h : ∀ {a b : V}, K.val.Walk a b → a ∈ V(K.val) → Γ'.toLinkGraph.Reachable a b := by
            intro a b q ha; induction q with
            | nil => exact Graph.Reachable.refl (Set.mem_univ _)
            | @cons a c _ g hg _ ih =>
              have hgl := (K.property.isClosedSubgraph.isLink_congr ha).mp hg
              have hcK := K.property.isClosedSubgraph.mem_vertexSet_of_reachable ha hgl.reachable
              have hge : g ∈ ({e}ᶜ : Set E) := fun hge ↦ hve_not <| by
                rcases incVertex_mem_of_toLinkGraph_isLink Γ hgl with h | h <;>
                  dsimp [v_e] <;> rw [← show g = e from hge, h]; exacts [ha, hcK]
              exact ((Γ.toLinkGraph_restrictEdges_isLink {e}ᶜ ⟨g, hge⟩ a c).mpr
                hgl).reachable.trans (ih hcK)
          exact h p hx₀
    refine ⟨hV, isBalanced_induceComponent_restrict_iff Γ (K'_of x₀) K hV fun g hge ↦ hve_not <|
      by dsimp [v_e]; rw [← show g.val = e from hge]; exact
        (Γ.mem_compEdges_iff_incVertex_mem K g.val).mp g.property⟩
  have hmem_Ke : ∀ {a b : V}, Γ.toLinkGraph.IsLink e a b → a ∈ V(K_e.val) := fun {a b} hab ↦ by
    rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
    rcases incVertex_mem_of_toLinkGraph_isLink Γ hab with h | h <;> dsimp [v_e] <;> rw [h]
    exacts [Graph.Reachable.refl (Set.mem_univ _), hab.symm.reachable]
  by_cases hbr : Γ.toLinkGraph.IsBridge e
  · obtain ⟨u, v, huv⟩ := Γ.toLinkGraph.exists_isLink_of_mem_edgeSet hbr.mem_edgeSet
    have hK'_split : ∀ K' : Γ'.toLinkGraph.ConnectedComponent, V(K'.val) ⊆ V(K_e.val) →
        K' = K'_of u ∨ K' = K'_of v := fun K' hsub ↦ by
      obtain ⟨z, hz⟩ := K'.property.nonempty
      have mk_eq : ∀ {w : V}, (Γ.toLinkGraph.deleteEdges {e}).Reachable w z → K' = K'_of w :=
        fun h ↦ Graph.ConnectedComponent.eq_of_mem_of_mem hz
          ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr
            ((hreach_del _ z).mpr h))
      exact (huv.reachable_iff_reachable_deleteEdges_or.mp
        ((K_e.property.connected.reachable (hmem_Ke huv) (hsub hz)).mono K_e.property.le)).elim
        (fun h ↦ .inl (mk_eq h)) (fun h ↦ .inr (mk_eq h))
    refine ⟨fun hnot ↦ .inr ⟨u, v, huv, hbr, by_contra fun hnb ↦ hnot ⟨fun K' hbal ↦ ?_,
        fun K hnbK K' hsub ↦ ?_⟩⟩, ?_⟩
    · rw [not_or] at hnb; obtain ⟨z, hz⟩ := K'.property.nonempty
      let K := Γ.toLinkGraph.connectedComponentOf z (Set.mem_univ _)
      by_cases hKe : K = K_e
      · rcases hK'_split K'
            (hKe ▸ hsub_K K' K ⟨z, hz, Graph.mem_vertexSet_connectedComponentOf_self _⟩) with
          rfl | rfl; exacts [absurd hbal hnb.1, absurd hbal hnb.2]
      · exact ⟨K, K'.eq_connectedComponentOf hz ▸
          (hout_eq hKe z (Graph.mem_vertexSet_connectedComponentOf_self _)).1⟩
    · rw [not_or] at hnb; by_cases hKe : K = K_e
      · rcases hK'_split K' (hKe ▸ hsub) with rfl | rfl; exacts [hnb.1, hnb.2]
      · obtain ⟨z, hz⟩ := K'.property.nonempty
        rw [K'.eq_connectedComponentOf hz, (hout_eq hKe z (hsub hz)).2]; exact hnbK
    · rintro (⟨hnb, _⟩ | ⟨u₁, v₁, hu₁v₁, _, hbal⟩)
      · exact absurd hbr hnb
      · intro hsp
        have hK'_sp : ∀ a b, Γ.toLinkGraph.IsLink e a b →
            ¬ (Γ'.induceComponent (K'_of a)).IsBalanced := fun a b hab hbal_a ↦ by
          obtain ⟨K₁, hV₁⟩ := hsp.1 _ hbal_a; have haKe := hmem_Ke hab
          have hK₁ : K₁ = K_e := Graph.ConnectedComponent.eq_of_mem_of_mem
            (hV₁ ▸ Graph.mem_vertexSet_connectedComponentOf_self _) haKe
          have hb_a : b ∈ V((K'_of a).val) := hV₁ ▸ hK₁ ▸
            K_e.property.isClosedSubgraph.mem_vertexSet_of_reachable haKe hab.reachable
          rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _), hreach_del] at hb_a
          exact hbr.not_reachable_deleteEdges hab hb_a
        rcases hbal with h | h; exacts [hK'_sp u₁ v₁ hu₁v₁ h, hK'_sp v₁ u₁ hu₁v₁.symm h]
  · have hreach_eq : ∀ x y : V, Γ'.toLinkGraph.Reachable x y ↔ Γ.toLinkGraph.Reachable x y :=
      fun x y ↦ (hreach_del x y).trans (Graph.reachable_deleteEdges_iff_of_not_isBridge hbr)
    have hV_e : V((K'_of v_e).val) = V(K_e.val) := comp_vertexSet_eq_of_reachable_iff rfl rfl
      hreach_eq (K'_of v_e) (Graph.mem_vertexSet_connectedComponentOf_self _)
    refine ⟨fun hnot ↦ .inl ⟨hbr, by_contra fun hnb ↦ hnot ⟨fun K' _ ↦ ?_,
        fun K hnbK K' hsub ↦ ?_⟩⟩, ?_⟩
    · obtain ⟨z, hz⟩ := K'.property.nonempty
      exact ⟨Γ.toLinkGraph.connectedComponentOf z (Set.mem_univ _),
        comp_vertexSet_eq_of_reachable_iff rfl rfl hreach_eq K' hz⟩
    · obtain ⟨z, hz⟩ := K'.property.nonempty
      by_cases hKe : K = K_e
      · rw [Graph.ConnectedComponent.eq_of_mem_of_mem hz (hV_e ▸ hKe ▸ hsub hz)]
        dsimp only [K_e] at hKe hnb; rw [← hKe] at hnb; exact fun hbal' ↦ hnb ⟨hnbK, hbal'⟩
      · rw [K'.eq_connectedComponentOf hz, (hout_eq hKe z (hsub hz)).2]; exact hnbK
    · rintro (⟨_, hKe_nb, hK'e_b⟩ | ⟨_, _, _, hbr', _⟩)
      · exact fun hsp ↦ hsp.2 K_e hKe_nb (K'_of v_e) hV_e.subset hK'e_b
      · exact absurd hbr' hbr

end Helpers

/-! ### 2. Spanning Sets of Bias Matroids -/

section SpanningSets

variable {V E : Type*} [DecidableEq V]

/-- **Spanning-Set Theorem**: a subset `S : Set E` is spanning in `Γ.signedMatroid` if and only
if `S` is signed spanning (`Γ.IsSignedSpanning S`), without finiteness assumptions. -/
theorem signedMatroid_spanning_iff_isSignedSpanning (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (S : Set E) :
    Γ.signedMatroid.Spanning S ↔ Γ.IsSignedSpanning S := by
  classical
  have hS_sub : S ⊆ Γ.signedMatroid.E := Γ.signedMatroid_ground ▸ Set.subset_univ S
  obtain ⟨I, hI⟩ := Γ.signedMatroid.exists_isBasis S
  have hPF : (Γ.restrictEdges I).IsSignedPseudoForest := (Γ.signedMatroid_indep_iff I).mp hI.indep
  constructor
  · intro hsp
    have hB_un : Γ.signedMatroid.IsBasis I Set.univ :=
      Γ.signedMatroid_ground ▸ (hI.isBase_of_spanning hsp).isBasis_ground
    have h1 : ∀ K_S : (Γ.restrictEdges S).toLinkGraph.ConnectedComponent,
        ((Γ.restrictEdges S).induceComponent K_S).IsBalanced →
          ∃ K' : Γ.toLinkGraph.ConnectedComponent,
            V(K_S.val) = V(K'.val) ∧ (Γ.induceComponent K').IsBalanced := fun K_S hbal ↦ by
      obtain ⟨v₀, hv₀⟩ := K_S.property.nonempty
      let K := (Γ.restrictEdges I).toLinkGraph.connectedComponentOf v₀ (Set.mem_univ _)
      have hKT : ((Γ.restrictEdges I).induceComponent K).IsSignedTree :=
        (isBalanced_iff_isSignedTree_of_pseudoTreeCases (hPF K)).mp
          (isBalanced_induceComponent_of_subset Γ hI.subset (K_S.eq_connectedComponentOf hv₀ ▸
            restrict_comp_subset_of_subset Γ hI.subset v₀) hbal)
      obtain ⟨K_S', hV_K_S'⟩ := isBalanced_induceComponent_of_isSignedTree_isBasis Γ hI K hKT
      have hK_S' : K_S' = K_S := Graph.ConnectedComponent.eq_of_mem_of_mem
        (hV_K_S'.1 ▸ Graph.mem_vertexSet_connectedComponentOf_self _) hv₀
      obtain ⟨K_u, hV_K_u, hbal_Ku⟩ :=
        isBalanced_induceComponent_of_isSignedTree_isBasis Γ hB_un K hKT
      let K' := Γ.toLinkGraph.connectedComponentOf v₀ (Set.mem_univ _)
      have hV_Ku_K' : V(K_u.val) = V(K'.val) := comp_vertexSet_eq_of_reachable_iff rfl rfl
        (restrictEdges_univ_reachable_iff Γ) K_u
        (hV_K_u ▸ Graph.mem_vertexSet_connectedComponentOf_self _)
      exact ⟨K', hK_S' ▸ hV_K_S'.1.symm.trans (hV_K_u.trans hV_Ku_K'),
        (isBalanced_induceComponent_restrict_iff Γ K_u K' hV_Ku_K'
          fun _ ↦ Set.mem_univ _).mp hbal_Ku⟩
    refine ⟨fun K_S hbal ↦ let ⟨K', hV', _⟩ := h1 K_S hbal; ⟨K', hV'⟩,
      fun K' hnb K_S hsub hbal ↦ ?_⟩
    obtain ⟨_, hV'', hbal''⟩ := h1 K_S hbal; obtain ⟨v₀, hv₀⟩ := K_S.property.nonempty
    exact hnb (Graph.ConnectedComponent.eq_of_mem_of_mem (hV'' ▸ hv₀) (hsub hv₀) ▸ hbal'')
  · intro hsp
    have liftK : ∀ K : (Γ.restrictEdges I).toLinkGraph.ConnectedComponent,
        ((Γ.restrictEdges I).induceComponent K).IsBalanced →
        ∃ K_S : (Γ.restrictEdges S).toLinkGraph.ConnectedComponent,
          V(K.val) = V(K_S.val) ∧ ((Γ.restrictEdges S).induceComponent K_S).IsBalanced :=
      fun K hbal ↦ isBalanced_induceComponent_of_isSignedTree_isBasis Γ hI K
        ((isBalanced_iff_isSignedTree_of_pseudoTreeCases (hPF K)).mp hbal)
    have hspI : Γ.IsSignedSpanning I := ⟨fun K hbal ↦
      let ⟨K_S, hV_KS, hbal_S⟩ := liftK K hbal; let ⟨K', hV'⟩ := hsp.1 K_S hbal_S
      ⟨K', hV_KS.trans hV'⟩, fun K' hnb K hsub hbal ↦ by
        obtain ⟨K_S, hV_KS, hbal_S⟩ := liftK K hbal; obtain ⟨v₀, hv₀⟩ := K.property.nonempty
        obtain ⟨K'', hV''⟩ := hsp.1 K_S hbal_S
        exact hsp.2 K' hnb K_S (fun x hx ↦ (Graph.ConnectedComponent.eq_of_mem_of_mem
          (hV'' ▸ hV_KS ▸ hv₀) (hsub hv₀)) ▸ hV'' ▸ hx) hbal_S⟩
    rw [Matroid.spanning_iff_closure_eq hS_sub, ← hI.closure_eq_closure, Γ.signedMatroid_ground]
    ext e; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    by_cases heI : e ∈ I
    · exact Γ.signedMatroid.mem_closure_of_mem heI hI.indep.subset_ground
    · rw [hI.indep.mem_closure_iff_of_notMem heI, Γ.signedMatroid_dep_iff]
      exact not_isSignedPseudoForest_insert_of_isSignedSpanning Γ hspI heI

/-- Spanning-set characterization for `Γ.biasMatroid τ`. -/
theorem biasMatroid_spanning_iff_isSignedSpanning (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (S : Set E) :
    (Γ.biasMatroid τ).Spanning S ↔ Γ.IsSignedSpanning S := by
  rw [biasMatroid_eq_signedMatroid]; exact Γ.signedMatroid_spanning_iff_isSignedSpanning S

end SpanningSets

/-! ### 3. Matroid Rank and Incidence Matrix Rank -/

section RankFormula

variable {V E : Type*}

/-- Every signed graphic matroid on a finite vertex set has finite rank. -/
instance instRankFiniteSignedMatroid [Finite V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] :
    Γ.signedMatroid.RankFinite := by
  rw [← Γ.biasMatroid_eq_signedMatroid (fun _ ↦ true),
    Γ.biasMatroid_eq_vectorMatroid (fun _ ↦ true)]
  let _ := Fintype.ofFinite V
  have : Module.Finite ℚ
      ↥(Submodule.span ℚ ((fun e v ↦ (Γ.incidenceCol (fun _ ↦ true) e v : ℚ)) '' Set.univ)) :=
    Module.Finite.iff_fg.mpr (Submodule.FG.of_le_of_isNoetherian le_top)
  infer_instance

/-- Every bias matroid on a finite vertex set has finite rank. -/
instance instRankFiniteBiasMatroid [Finite V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    (Γ.biasMatroid τ).RankFinite := by
  rw [biasMatroid_eq_signedMatroid]; infer_instance

/-- **Zaslavsky's Rank Formula**: the matroid rank of `Γ.signedMatroid` equals `|V| - b(Γ)`,
where `b(Γ)` is the number of balanced connected components of `Γ.toLinkGraph`. -/
theorem signedMatroid_rank_eq [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] :
    Γ.signedMatroid.rank = Fintype.card V - Γ.balancedCompCount := by
  obtain ⟨B, hB⟩ := Γ.signedMatroid.exists_isBase
  have hcoe : (hB.finite.toFinset : Set E) = B := hB.finite.coe_toFinset
  have hPF : (Γ.restrictEdges (hB.finite.toFinset : Set E)).IsSignedPseudoForest := by
    rw [hcoe]; exact (Γ.signedMatroid_indep_iff B).mp hB.indep
  rw [← hB.ncard_eq_rank, ← hcoe, Set.ncard_coe_finset,
    Γ.card_eq_sub_treeCompCount hB.finite.toFinset hPF, hcoe,
    treeCompCount_eq_balancedCompCount_of_isBasis Γ (Γ.signedMatroid_ground ▸ hB.isBasis_ground),
    balancedCompCount_restrictEdges_univ]

/-- **Incidence Matrix Rank over `ℚ`**: the rank of `Γ.incidenceMatrix τ` over `ℚ` equals
`|V| - b(Γ)`. -/
theorem rank_incidenceMatrix_rat_eq_card_sub_balancedCompCount [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℚ)).rank =
      Fintype.card V - Γ.balancedCompCount := by
  rw [← Matrix.finrank_span_range_col]
  have hcol : Set.range ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℚ)).col =
      (fun e v ↦ (Γ.incidenceCol τ e v : ℚ)) '' Set.univ := by ext f; simp [Matrix.col_apply']
  have : Module.Finite ℚ
      ↥(Submodule.span ℚ ((fun e v ↦ (Γ.incidenceCol τ e v : ℚ)) '' Set.univ)) :=
    Module.Finite.iff_fg.mpr (Submodule.FG.of_le_of_isNoetherian le_top)
  rw [hcol, ← Matroid.vectorMatroid_rank_eq_finrank ℚ
      (fun e v ↦ (Γ.incidenceCol τ e v : ℚ)) Set.univ,
    ← Γ.biasMatroid_eq_vectorMatroid τ, Γ.biasMatroid_eq_signedMatroid τ, Γ.signedMatroid_rank_eq]

/-- **Incidence Matrix Rank over `ℝ`**: the rank of `Γ.incidenceMatrix τ` over `ℝ` equals
`|V| - b(Γ)`. -/
theorem rank_incidenceMatrix_eq_card_sub_balancedCompCount [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank =
      Fintype.card V - Γ.balancedCompCount := by
  rw [← Matrix.finrank_span_range_col]
  have hcol : Set.range ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).col =
      (fun e v ↦ (Γ.incidenceCol τ e v : ℝ)) '' Set.univ := by ext f; simp [Matrix.col_apply']
  have : Module.Finite ℝ
      ↥(Submodule.span ℝ ((fun e v ↦ (Γ.incidenceCol τ e v : ℝ)) '' Set.univ)) :=
    Module.Finite.iff_fg.mpr (Submodule.FG.of_le_of_isNoetherian le_top)
  have hM : Matroid.vectorMatroid ℝ (fun e v ↦ (Γ.incidenceCol τ e v : ℝ)) Set.univ =
      Γ.signedMatroid := by
    refine Matroid.ext_indep ?_ fun I _ ↦ ?_
    · rw [Matroid.vectorMatroid_ground, Γ.signedMatroid_ground]
    · rw [Matroid.vectorMatroid_indep_iff, Γ.linearIndependent_incidenceCol_real_iff τ I,
        Γ.signedMatroid_indep_iff I]
      exact and_iff_right (Set.subset_univ I)
  rw [hcol, ← Matroid.vectorMatroid_rank_eq_finrank ℝ
      (fun e v ↦ (Γ.incidenceCol τ e v : ℝ)) Set.univ, hM, Γ.signedMatroid_rank_eq]

/-- For a connected balanced signed bidirected graph, the real incidence matrix has rank
`|V| - 1`. -/
theorem rank_incidenceMatrix_eq_card_sub_one_of_isBalanced [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hconn : Γ.toLinkGraph.Connected) (hbal : Γ.IsBalanced) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V - 1 := by
  rw [Γ.rank_incidenceMatrix_eq_card_sub_balancedCompCount τ,
    balancedCompCount_eq_one_of_connected Γ hconn hbal]

/-- **Full-Rank Criterion**: for a connected loopless-links signed bidirected graph, the real
incidence matrix has full row rank `|V|` if and only if `Γ` is unbalanced. -/
theorem rank_incidenceMatrix_eq_card_iff [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hconn : Γ.toLinkGraph.Connected) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V ↔ ¬ Γ.IsBalanced := by
  rw [Γ.rank_incidenceMatrix_eq_card_sub_balancedCompCount τ]
  obtain ⟨v₀⟩ := hconn.nonempty; have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  by_cases hbal : Γ.IsBalanced
  · rw [balancedCompCount_eq_one_of_connected Γ hconn hbal]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd hbal h⟩
  · rw [balancedCompCount_eq_zero_of_connected Γ hconn hbal]; simp [hbal]

end RankFormula

/-! ### 4. Coloops of Bias Matroids -/

section Coloops

variable {V E : Type*} [DecidableEq V]

/-- **Coloop Counting Theorem**: on a finite vertex set, `e` is a coloop of `Γ.signedMatroid` if
and only if deleting `e` increases the number of balanced connected components by `1`. -/
theorem signedMatroid_coloop_iff_balancedCompCount [Finite V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (e : E) :
    Γ.signedMatroid.IsColoop e ↔
      (Γ.restrictEdges ({e}ᶜ : Set E)).balancedCompCount = Γ.balancedCompCount + 1 := by
  let _ := Fintype.ofFinite V
  have h1 := Γ.signedMatroid_rank_eq
  have h2 := (Γ.restrictEdges ({e}ᶜ : Set E)).signedMatroid_rank_eq
  have h3 := deleteElem_signedMatroid_rank_eq Γ e; have hb1 := balancedCompCount_le_card Γ
  have hb2 := balancedCompCount_le_card (Γ.restrictEdges ({e}ᶜ : Set E))
  refine ⟨fun hcol ↦ ?_, fun hinc ↦ by_contra fun hncol ↦ ?_⟩
  · have hr := hcol.deleteElem_rank_add_one_eq; rw [h3, h2, h1] at hr; omega
  · have hr := Matroid.deleteElem_rank_eq_of_not_isColoop hncol; rw [h3, h2, h1] at hr; omega

/-- **Zaslavsky's Coloop Characterization**: `e` is a coloop of `Γ.signedMatroid` if and only if
either `e` is not a link-bridge and deleting `e` turns its unbalanced component balanced, or `e`
is a link-bridge at least one of whose sides becomes balanced upon deleting `e`. -/
theorem signedMatroid_coloop_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (e : E) :
    Γ.signedMatroid.IsColoop e ↔
      (¬ Γ.toLinkGraph.IsBridge e ∧
        ¬ (Γ.induceComponent (Γ.toLinkGraph.connectedComponentOf
            (Γ.edge e).incVertex (Set.mem_univ _))).IsBalanced ∧
        ((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            (Γ.edge e).incVertex (Set.mem_univ _))).IsBalanced) ∨
      (∃ u v : V, Γ.toLinkGraph.IsLink e u v ∧ Γ.toLinkGraph.IsBridge e ∧
        (((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            u (Set.mem_univ _))).IsBalanced ∨
         ((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            v (Set.mem_univ _))).IsBalanced)) := by
  rw [Matroid.isColoop_iff_sdiff_not_spanning, Γ.signedMatroid_ground,
    show (Set.univ \ {e} : Set E) = ({e}ᶜ : Set E) by ext; simp,
    Γ.signedMatroid_spanning_iff_isSignedSpanning]
  exact not_isSignedSpanning_compl_singleton_iff Γ e

/-- Coloop characterization for `Γ.biasMatroid τ`. -/
theorem biasMatroid_coloop_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (e : E) :
    (Γ.biasMatroid τ).IsColoop e ↔
      (¬ Γ.toLinkGraph.IsBridge e ∧
        ¬ (Γ.induceComponent (Γ.toLinkGraph.connectedComponentOf
            (Γ.edge e).incVertex (Set.mem_univ _))).IsBalanced ∧
        ((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            (Γ.edge e).incVertex (Set.mem_univ _))).IsBalanced) ∨
      (∃ u v : V, Γ.toLinkGraph.IsLink e u v ∧ Γ.toLinkGraph.IsBridge e ∧
        (((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            u (Set.mem_univ _))).IsBalanced ∨
         ((Γ.restrictEdges ({e}ᶜ : Set E)).induceComponent
          ((Γ.restrictEdges ({e}ᶜ : Set E)).toLinkGraph.connectedComponentOf
            v (Set.mem_univ _))).IsBalanced)) := by
  rw [biasMatroid_eq_signedMatroid]; exact Γ.signedMatroid_coloop_iff e

end Coloops

end SignedBidirectedGraph

end SignedGraph
