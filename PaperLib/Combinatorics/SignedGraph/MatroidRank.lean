/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.PseudoForest
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Tactic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matroid Independence, Bases, Dependence, and Signed Circuits of Signed Bidirected Graphs

This module establishes Zaslavsky's matroidal characterization of independence, bases, dependence,
and circuits in the bias matroid `Γ.biasMatroid τ` and signed graphic matroid `Γ.signedMatroid`
of a loopless-links signed bidirected graph `SignedBidirectedGraph V E` under standard Lean axioms:

1. **Independence, bases, and dependence**: `signedMatroid_indep_iff`, `biasMatroid_indep_iff`,
   `linearIndependent_incidenceCol_rat_iff`, `linearIndependent_incidenceCol_real_iff`,
   `signedMatroid_isBase_iff`, `biasMatroid_isBase_iff`, `signedMatroid_dep_iff`, and
   `biasMatroid_dep_iff`.
2. **Signed circuits, balanced circles, and handcuffs**: `signedMatroid_isCircuit_iff`,
   `biasMatroid_isCircuit_iff`, `isSignedCircuit_iff_isBalancedCircle_or_isHandcuff`, and
   `signedMatroid_dep_iff_exists_isSignedCircuit`.

## References

* Eleon Bach, Matthias Beck, Sophie Rehberg, *Acyclotopes and Tocyclotopes*, arXiv:2409.15227
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function Finset
open scoped Graph Matrix BigOperators

namespace SignedGraph

namespace SignedBidirectedGraph

/-! ### 1. Graph Morphisms, Component Transfers, and Walk Utilities -/

section Helpers

private lemma isIncident_posLink {V : Type*} (u v x : V) :
    (SignedEdgeSpec.posLink u v).IsIncident x ↔ x = u ∨ x = v := Iff.rfl

private lemma isIncident_negLink {V : Type*} (u v x : V) :
    (SignedEdgeSpec.negLink u v).IsIncident x ↔ x = u ∨ x = v := Iff.rfl

private lemma isIncident_negLoop {V : Type*} (v x : V) :
    (SignedEdgeSpec.negLoop v).IsIncident x ↔ x = v := Iff.rfl

private lemma isIncident_halfedge {V : Type*} (v x : V) :
    (SignedEdgeSpec.halfedge v).IsIncident x ↔ x = v := Iff.rfl

private lemma mem_figureVertexSet_iff {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (F : Set E) (v : V) : v ∈ Γ.figureVertexSet F ↔ ∃ e ∈ F, (Γ.edge e).IsIncident v := Iff.rfl

private lemma biasMatroid_indep_eq {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (F : Set E) :
    (Γ.biasMatroid τ).Indep F ↔
      LinearIndependent ℚ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) :=
  (Matroid.vectorMatroid_indep_iff (K := ℚ) (v := fun e v ↦ (Γ.incidenceCol τ e v : ℚ))
    (E := Set.univ) (I := F)).trans (and_iff_right (Set.subset_univ F))

private lemma signedMatroid_indep_eq {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (F : Set E) :
    Γ.signedMatroid.Indep F ↔
      LinearIndependent ℚ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) e.val v : ℚ)) :=
  biasMatroid_indep_eq Γ (fun _ ↦ true) F

private def mapEdgeSpec {V₁ V₂ : Type*} (fV : V₁ → V₂) :
    SignedEdgeSpec V₁ → SignedEdgeSpec V₂
  | .posLink u v => .posLink (fV u) (fV v)
  | .negLink u v => .negLink (fV u) (fV v)
  | .negLoop v => .negLoop (fV v)
  | .halfedge v => .halfedge (fV v)

private lemma mapEdgeSpec_inj {V₁ V₂ : Type*} {fV : V₁ → V₂} (hfV : Injective fV) :
    Injective (mapEdgeSpec fV) := fun a b h ↦ by
  cases a <;> cases b <;> simp [mapEdgeSpec, hfV.eq_iff] at h <;> simp [h]

private lemma mapEdgeSpec_flags {V₁ V₂ : Type*} (fV : V₁ → V₂) (s : SignedEdgeSpec V₁) :
    (mapEdgeSpec fV s).isPosLink = s.isPosLink ∧ (mapEdgeSpec fV s).isNegLink = s.isNegLink ∧
      (mapEdgeSpec fV s).isLink = s.isLink ∧ (mapEdgeSpec fV s).isNegLoop = s.isNegLoop ∧
      (mapEdgeSpec fV s).isHalfedge = s.isHalfedge := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma mapEdgeSpec_isIncident_iff {V₁ V₂ : Type*} {fV : V₁ → V₂} (hfV : Injective fV)
    (s : SignedEdgeSpec V₁) (x : V₁) :
    (mapEdgeSpec fV s).IsIncident (fV x) ↔ s.IsIncident x := by
  cases s <;> simp [mapEdgeSpec, isIncident_posLink, isIncident_negLink,
    isIncident_negLoop, isIncident_halfedge, hfV.eq_iff]

private lemma induceComponent_mapEdgeSpec {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) :
    mapEdgeSpec Subtype.val ((Γ.induceComponent K).edge e) = Γ.edge e.val := by
  change mapEdgeSpec Subtype.val (match h : Γ.edge e.val with
    | .posLink u v => .posLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
        ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
    | .negLink u v => .negLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
        ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
    | .negLoop v => .negLoop ⟨v, e.property v (by rw [h]; rfl)⟩
    | .halfedge v => .halfedge ⟨v, e.property v (by rw [h]; rfl)⟩) = Γ.edge e.val
  split <;> rename_i h <;> simp [mapEdgeSpec, h]

private lemma restrictEdges_mapEdgeSpec {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (F : Set E) (e : F) : mapEdgeSpec id ((Γ.restrictEdges F).edge e) = Γ.edge e.val := by
  rw [restrictEdges_edge]; cases Γ.edge e.val <;> rfl

private lemma induceComponent_restrictEdges_mapEdgeSpec {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (F : Set E)
    (K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent) (e : (Γ.restrictEdges F).compEdges K) :
    mapEdgeSpec Subtype.val (((Γ.restrictEdges F).induceComponent K).edge e) = Γ.edge e.val.val :=
  (induceComponent_mapEdgeSpec _ K e).trans (restrictEdges_edge Γ F e.val)

private lemma isIncident_of_toLinkGraph_isLink {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {e : E} {x y : V} (h : Γ.toLinkGraph.IsLink e x y) :
    (Γ.edge e).IsIncident x ∧ (Γ.edge e).IsIncident y := by
  rw [toLinkGraph_isLink] at h
  cases hs : Γ.edge e <;> rw [hs] at h <;> rcases h with (h | h) | (h | h) <;> cases h <;>
    simp [isIncident_posLink, isIncident_negLink]

private lemma mapEdgeSpec_isLink_imp {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {e : E₁} {x y : V₁} (h : Γ₁.toLinkGraph.IsLink e x y) :
    Γ₂.toLinkGraph.IsLink (fE e) (fV x) (fV y) := by
  rw [toLinkGraph_isLink] at h ⊢; have h1 := hedge e
  cases hs : Γ₁.edge e <;> rw [hs] at h h1 <;> simp only [mapEdgeSpec] at h1 <;>
    rw [← h1] <;> rcases h with (h | h) | (h | h) <;> cases h <;> tauto

private def mapWalk {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁}, G₁.Walk a b → G₂.Walk (fV a) (fV b)
  | _, _, .nil => .nil
  | _, _, .cons e h w => .cons (fE e) (hl e _ _ h) (mapWalk fV fE hl w)

private lemma mapWalk_edges {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂) (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁} (p : G₁.Walk a b), (mapWalk fV fE hl p).edges = p.edges.map fE
  | _, _, .nil => by simp [mapWalk]
  | _, _, .cons _ _ w => by simp [mapWalk, mapWalk_edges fV fE hl w]

private lemma mapWalk_support {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂) (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁} (p : G₁.Walk a b), (mapWalk fV fE hl p).support = p.support.map fV
  | _, _, .nil => by simp [mapWalk]
  | _, _, .cons _ _ w => by simp [mapWalk, mapWalk_support fV fE hl w]

private lemma mapWalk_isPath {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV)
    (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) {a b : V₁} (p : G₁.Walk a b) :
    (mapWalk fV fE hl p).IsPath ↔ p.IsPath := by
  rw [Graph.Walk.isPath_def, Graph.Walk.isPath_def, mapWalk_support]
  exact ⟨fun h ↦ h.of_map fV, fun h ↦ h.map hfV⟩

private lemma mapWalk_isCycle {V₁ V₂ E₁ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hl : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) {u : V₁} (p : G₁.Walk u u) :
    (mapWalk fV fE hl p).IsCycle ↔ p.IsCycle := by
  have hnil : mapWalk fV fE hl p = .nil ↔ p = .nil := by cases p <;> simp [mapWalk]
  rw [Graph.Walk.isCycle_def, Graph.Walk.isCycle_def]
  simp only [ne_eq, hnil, mapWalk_edges, mapWalk_support, ← List.map_tail]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.of_map fE, h3.of_map fV⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.map hfE, h3.map hfV⟩⟩

private lemma mapEdgeSpec_isCircle {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {C : Set E₁} (hC : Γ₁.toLinkGraph.IsCircle C) : Γ₂.toLinkGraph.IsCircle (fE '' C) := by
  obtain ⟨u, _, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
  let hl := fun e x y (h : Γ₁.toLinkGraph.IsLink e x y) ↦ mapEdgeSpec_isLink_imp hedge h
  refine Graph.isCircle_iff_exists_isCycle.mpr ⟨fV u, Set.mem_univ _, mapWalk fV fE hl p,
    (mapWalk_isCycle hfV hfE hl p).mpr hp, by ext e; simp [mapWalk_edges]⟩

private lemma mapEdgeSpec_ncard_negLink {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e)) (C : Set E₁) :
    {e ∈ fE '' C | (Γ₂.edge e).isNegLink = true}.ncard =
      {e ∈ C | (Γ₁.edge e).isNegLink = true}.ncard := by
  have himg : {e ∈ fE '' C | (Γ₂.edge e).isNegLink = true} =
      fE '' {e ∈ C | (Γ₁.edge e).isNegLink = true} := by
    ext e; simp only [Set.mem_sep_iff, Set.mem_image]; constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      have hf := (mapEdgeSpec_flags fV (Γ₁.edge a)).2.1; rw [hedge a] at hf
      exact ⟨a, ⟨ha, hf.symm.trans h⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩
      have hf := (mapEdgeSpec_flags fV (Γ₁.edge a)).2.1; rw [hedge a] at hf
      exact ⟨⟨a, ha, rfl⟩, hf.trans h⟩
  rw [himg, Set.ncard_image_of_injective _ hfE]

private lemma mapEdgeSpec_isBalancedCircle {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {C : Set E₁} (hC : Γ₁.IsBalancedCircle C) : Γ₂.IsBalancedCircle (fE '' C) :=
  ⟨mapEdgeSpec_isCircle hfV hfE hedge hC.1, (mapEdgeSpec_ncard_negLink hfE hedge C).symm ▸ hC.2⟩

private lemma mapEdgeSpec_isBalanced {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    (hbal : Γ₂.IsBalanced) : Γ₁.IsBalanced := by
  rw [isBalanced_def] at hbal ⊢
  refine ⟨fun ⟨e, he⟩ ↦ hbal.1 ⟨fE e, ?_⟩, fun ⟨e, he⟩ ↦ hbal.2.1 ⟨fE e, ?_⟩,
    fun C hC ↦ ⟨hC, ?_⟩⟩
  · have hf := (mapEdgeSpec_flags fV (Γ₁.edge e)).2.2.2.2; rw [hedge e] at hf; exact hf.trans he
  · have hf := (mapEdgeSpec_flags fV (Γ₁.edge e)).2.2.2.1; rw [hedge e] at hf; exact hf.trans he
  · exact (mapEdgeSpec_ncard_negLink hfE hedge C) ▸
      (hbal.2.2 _ (mapEdgeSpec_isCircle hfV hfE hedge hC)).2

private lemma isBalanced_induceComponent_of_isBalanced {V E : Type*}
    {Γ : SignedBidirectedGraph V E} (hbal : Γ.IsBalanced)
    (K : Γ.toLinkGraph.ConnectedComponent) : (Γ.induceComponent K).IsBalanced :=
  mapEdgeSpec_isBalanced Subtype.val_injective Subtype.val_injective
    (induceComponent_mapEdgeSpec Γ K) hbal


private lemma mapEdgeSpec_isForest_of {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    (hfor : Γ₂.toLinkGraph.IsForest) : Γ₁.toLinkGraph.IsForest :=
  Graph.isForest_def.mpr fun _ p hp ↦ Graph.isForest_def.mp hfor _
    ((mapWalk_isCycle hfV hfE (fun _ _ _ h ↦ mapEdgeSpec_isLink_imp hedge h) p).mpr hp)

private lemma isLink_false_of_isHalfedge {V E : Type*} {Γ : SignedBidirectedGraph V E} {e : E}
    (h : (Γ.edge e).isHalfedge = true) : (Γ.edge e).isLink = false := by
  cases hs : Γ.edge e <;> rw [hs] at h <;> first | exact rfl | exact Bool.noConfusion h

private lemma isLink_false_of_isNegLoop {V E : Type*} {Γ : SignedBidirectedGraph V E} {e : E}
    (h : (Γ.edge e).isNegLoop = true) : (Γ.edge e).isLink = false := by
  cases hs : Γ.edge e <;> rw [hs] at h <;> first | exact rfl | exact Bool.noConfusion h

private lemma isUnbalancedFigure_singleton_of_isLink_false {V E : Type*}
    {Γ : SignedBidirectedGraph V E} {e : E} (h : (Γ.edge e).isLink = false) :
    Γ.IsUnbalancedFigure {e} := by
  cases hs : Γ.edge e <;> rw [hs] at h
  exacts [Bool.noConfusion h, Bool.noConfusion h,
    .inr (.inr ⟨e, _, rfl, hs⟩), .inr (.inl ⟨e, _, rfl, hs⟩)]

private lemma subsingleton_isLink_false_of_no {V E : Type*} {Γ : SignedBidirectedGraph V E}
    (hH : ∀ e₁, (Γ.edge e₁).isHalfedge = true → ∀ e₂, (Γ.edge e₂).isHalfedge = true → e₁ = e₂)
    (hL : ∀ e₁, (Γ.edge e₁).isNegLoop = true → ∀ e₂, (Γ.edge e₂).isNegLoop = true → e₁ = e₂)
    (hHL : ¬ (Γ.HasHalfedge ∧ Γ.HasNegLoop)) :
    {e | (Γ.edge e).isLink = false}.Subsingleton := fun e₁ he₁ e₂ he₂ ↦ by
  change (Γ.edge e₁).isLink = false at he₁; change (Γ.edge e₂).isLink = false at he₂
  cases hs₁ : Γ.edge e₁ <;> rw [hs₁] at he₁ <;> cases hs₂ : Γ.edge e₂ <;> rw [hs₂] at he₂
  all_goals first
    | exact Bool.noConfusion he₁ | exact Bool.noConfusion he₂
    | exact hH e₁ (by rw [hs₁]; rfl) e₂ (by rw [hs₂]; rfl)
    | exact hL e₁ (by rw [hs₁]; rfl) e₂ (by rw [hs₂]; rfl)
    | exact absurd ⟨⟨e₁, by rw [hs₁]; rfl⟩, ⟨e₂, by rw [hs₂]; rfl⟩⟩ hHL
    | exact absurd ⟨⟨e₂, by rw [hs₂]; rfl⟩, ⟨e₁, by rw [hs₁]; rfl⟩⟩ hHL

private lemma component_pseudoForest_of_cases {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent)
    (hc : ((Γ.induceComponent K).toLinkGraph.IsForest ∧
        {e : Γ.compEdges K | ((Γ.induceComponent K).edge e).isLink = false}.Subsingleton) ∨
      (¬ (Γ.induceComponent K).HasHalfedge ∧ ¬ (Γ.induceComponent K).HasNegLoop ∧
        ∃ C, (Γ.induceComponent K).IsUnbalancedCircle C ∧
          ∀ C', (Γ.induceComponent K).toLinkGraph.IsCircle C' → C' = C)) :
    (Γ.induceComponent K).IsSignedTree ∨ (Γ.induceComponent K).IsHalfedgeTree ∨
      (Γ.induceComponent K).IsLoopTree ∨ (Γ.induceComponent K).IsSignedPseudoTree := by
  have hconn := Γ.induceComponent_toLinkGraph_connected K
  rcases hc with ⟨hfor, hsub⟩ | ⟨hnoH, hnoL, C, hCu, huniq⟩
  · by_cases hh : (Γ.induceComponent K).HasHalfedge
    · obtain ⟨e₀, he₀⟩ := hh
      exact .inr (.inl ⟨hconn, hfor, ⟨e₀, he₀, fun _ h ↦
        hsub (isLink_false_of_isHalfedge h) (isLink_false_of_isHalfedge he₀)⟩, fun ⟨e₁, h⟩ ↦ by
        have := hsub (isLink_false_of_isHalfedge he₀) (isLink_false_of_isNegLoop h); subst this
        cases hs : (Γ.induceComponent K).edge e₀ <;> rw [hs] at he₀ h <;> cases he₀; cases h⟩)
    · by_cases hl : (Γ.induceComponent K).HasNegLoop
      · obtain ⟨e₀, he₀⟩ := hl
        exact .inr (.inr (.inl ⟨hconn, hfor, hh, ⟨e₀, he₀, fun _ h ↦
          hsub (isLink_false_of_isNegLoop h) (isLink_false_of_isNegLoop he₀)⟩⟩))
      · exact .inl ⟨hconn, hfor, hh, hl⟩
  · exact .inr (.inr (.inr
      ⟨hconn, hnoH, hnoL, ⟨C, hCu.1, huniq⟩, fun C' hC' ↦ huniq C' hC' ▸ hCu⟩))

private lemma isSignedPseudoForest_of_mapEdgeSpec {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    (hPF : Γ₂.IsSignedPseudoForest) : Γ₁.IsSignedPseudoForest := by
  rw [isSignedPseudoForest_def] at hPF ⊢; intro K₁; obtain ⟨v₀, hv₀⟩ := K₁.property.nonempty
  let K₂ := Γ₂.toLinkGraph.connectedComponentOf (fV v₀) (Set.mem_univ _)
  let hl := fun e x y (h : Γ₁.toLinkGraph.IsLink e x y) ↦ mapEdgeSpec_isLink_imp hedge h
  have hVmap : ∀ x ∈ V(K₁.val), fV x ∈ V(K₂.val) := fun x hx ↦ by
    rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (K₁.property.connected.reachable hv₀ hx)
    exact (mapWalk fV fE hl (p.mapLe K₁.property.le)).reachable (Set.mem_univ _)
  have hEmap : ∀ e ∈ Γ₁.compEdges K₁, fE e ∈ Γ₂.compEdges K₂ := fun e he ↦ by
    rw [mem_compEdges_iff_incVertex_mem] at he ⊢
    have hi : (mapEdgeSpec fV (Γ₁.edge e)).incVertex = fV (Γ₁.edge e).incVertex := by
      cases Γ₁.edge e <;> rfl
    rw [← hedge e, hi]; exact hVmap _ he
  let gV : V(K₁.val) → V(K₂.val) := fun x ↦ ⟨fV x.val, hVmap x.val x.property⟩
  let gE : Γ₁.compEdges K₁ → Γ₂.compEdges K₂ := fun e ↦ ⟨fE e.val, hEmap e.val e.property⟩
  have hgV : Injective gV := fun _ _ h ↦ Subtype.ext (hfV (congrArg Subtype.val h))
  have hgE : Injective gE := fun _ _ h ↦ Subtype.ext (hfE (congrArg Subtype.val h))
  have hg_edge : ∀ e, mapEdgeSpec gV ((Γ₁.induceComponent K₁).edge e) =
      (Γ₂.induceComponent K₂).edge (gE e) := fun e ↦ mapEdgeSpec_inj Subtype.val_injective (by
    have hm : ∀ s, mapEdgeSpec Subtype.val (mapEdgeSpec gV s) =
        mapEdgeSpec fV (mapEdgeSpec Subtype.val s) := fun s ↦ by cases s <;> rfl
    rw [hm, induceComponent_mapEdgeSpec, hedge e.val, ← induceComponent_mapEdgeSpec Γ₂ K₂ (gE e)])
  have hfor_nl : (Γ₂.induceComponent K₂).toLinkGraph.IsForest →
      {e | ((Γ₂.induceComponent K₂).edge e).isLink = false}.Subsingleton → _ :=
    fun hfor hsub ↦ component_pseudoForest_of_cases Γ₁ K₁ (.inl ⟨mapEdgeSpec_isForest_of hgV hgE
      hg_edge hfor, fun e₁ he₁ e₂ he₂ ↦ hgE (hsub
        (by have hf := (mapEdgeSpec_flags gV ((Γ₁.induceComponent K₁).edge e₁)).2.2.1
            rw [hg_edge] at hf; exact hf.trans he₁)
        (by have hf := (mapEdgeSpec_flags gV ((Γ₁.induceComponent K₁).edge e₂)).2.2.1
            rw [hg_edge] at hf; exact hf.trans he₂))⟩)
  rcases hPF K₂ with hT | hH | hL | hP
  · exact hfor_nl hT.2.1 (subsingleton_isLink_false_of_no (fun e he ↦ absurd ⟨e, he⟩ hT.2.2.1)
      (fun e he ↦ absurd ⟨e, he⟩ hT.2.2.2) (fun h ↦ hT.2.2.1 h.1))
  · obtain ⟨_, _, hu⟩ := hH.2.2.1; exact hfor_nl hH.2.1 (subsingleton_isLink_false_of_no
      (fun e₁ h₁ e₂ h₂ ↦ (hu e₁ h₁).trans (hu e₂ h₂).symm)
      (fun e he ↦ absurd ⟨e, he⟩ hH.2.2.2) (fun h ↦ hH.2.2.2 h.2))
  · obtain ⟨_, _, hu⟩ := hL.2.2.2; exact hfor_nl hL.2.1 (subsingleton_isLink_false_of_no
      (fun e he ↦ absurd ⟨e, he⟩ hL.2.2.1)
      (fun e₁ h₁ e₂ h₂ ↦ (hu e₁ h₁).trans (hu e₂ h₂).symm) (fun h ↦ hL.2.2.1 h.1))
  · have noH : ¬ (Γ₁.induceComponent K₁).HasHalfedge := fun ⟨e, he⟩ ↦ hP.2.1 ⟨gE e, by
      have hf := (mapEdgeSpec_flags gV ((Γ₁.induceComponent K₁).edge e)).2.2.2.2
      rw [hg_edge] at hf; exact hf.trans he⟩
    have noL : ¬ (Γ₁.induceComponent K₁).HasNegLoop := fun ⟨e, he⟩ ↦ hP.2.2.1 ⟨gE e, by
      have hf := (mapEdgeSpec_flags gV ((Γ₁.induceComponent K₁).edge e)).2.2.2.1
      rw [hg_edge] at hf; exact hf.trans he⟩
    by_cases hc : ∃ C, (Γ₁.induceComponent K₁).toLinkGraph.IsCircle C
    · obtain ⟨C₁, hC₁⟩ := hc; obtain ⟨_, _, hu₂⟩ := hP.2.2.2.1
      exact component_pseudoForest_of_cases Γ₁ K₁ (.inr ⟨noH, noL, C₁, ⟨hC₁,
        (mapEdgeSpec_ncard_negLink hgE hg_edge C₁) ▸
          (hP.2.2.2.2 _ (mapEdgeSpec_isCircle hgV hgE hg_edge hC₁)).2⟩, fun C' hC' ↦
        Set.image_injective.mpr hgE ((hu₂ _ (mapEdgeSpec_isCircle hgV hgE hg_edge hC')).trans
          (hu₂ _ (mapEdgeSpec_isCircle hgV hgE hg_edge hC₁)).symm)⟩)
    · push Not at hc
      exact component_pseudoForest_of_cases Γ₁ K₁ (.inl ⟨Graph.isForest_def.mpr fun u p hp ↦
        hc _ (Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ _, p, hp, rfl⟩),
        subsingleton_isLink_false_of_no (fun e he ↦ absurd ⟨e, he⟩ noH)
          (fun e he ↦ absurd ⟨e, he⟩ noL) (fun h ↦ noH h.1)⟩)

private lemma isSignedPseudoForest_restrictEdges_mono {V E : Type*}
    {Γ : SignedBidirectedGraph V E} {F₁ F₂ : Set E} (hsub : F₁ ⊆ F₂)
    (hPF : (Γ.restrictEdges F₂).IsSignedPseudoForest) :
    (Γ.restrictEdges F₁).IsSignedPseudoForest :=
  isSignedPseudoForest_of_mapEdgeSpec injective_id (Set.inclusion_injective hsub)
    (fun e ↦ by rw [restrictEdges_edge, restrictEdges_edge]; cases Γ.edge e.val <;> rfl) hPF

private lemma incidenceCol_eq_of_mapEdgeSpec {V₁ V₂ E₁ E₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} (hfV : Injective fV) {e₁ : E₁} {e₂ : E₂}
    (hedge : mapEdgeSpec fV (Γ₁.edge e₁) = Γ₂.edge e₂) {τ₁ : E₁ → Bool} {τ₂ : E₂ → Bool}
    (hτ : τ₁ e₁ = τ₂ e₂) (v : V₁) :
    Γ₁.incidenceCol τ₁ e₁ v = Γ₂.incidenceCol τ₂ e₂ (fV v) := by
  cases h : Γ₁.edge e₁ <;> rw [h, mapEdgeSpec] at hedge
  · rw [incidenceCol_posLink _ _ h, incidenceCol_posLink _ _ hedge.symm, hτ]; simp [hfV.eq_iff]
  · rw [incidenceCol_negLink _ _ h, incidenceCol_negLink _ _ hedge.symm, hτ]; simp [hfV.eq_iff]
  · rw [incidenceCol_negLoop _ _ h, incidenceCol_negLoop _ _ hedge.symm, hτ]; simp [hfV.eq_iff]
  · rw [incidenceCol_halfedge _ _ h, incidenceCol_halfedge _ _ hedge.symm, hτ]; simp [hfV.eq_iff]

private def edgeVerts {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E) (e : E) :
    Finset V :=
  match Γ.edge e with | .posLink u v | .negLink u v => {u, v} | .negLoop v | .halfedge v => {v}

private lemma isIncident_iff_mem_edgeVerts {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (e : E) (v : V) :
    (Γ.edge e).IsIncident v ↔ v ∈ edgeVerts Γ e := by
  cases h : Γ.edge e <;> simp [edgeVerts, h, isIncident_posLink, isIncident_negLink,
    isIncident_negLoop, isIncident_halfedge]

private lemma linearIndependent_of_isSignedPseudoForest_finset {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) (F₀ : Finset E)
    (hPF : (Γ.restrictEdges (F₀ : Set E)).IsSignedPseudoForest) :
    LinearIndependent ℚ (fun e : F₀ ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) ∧
      LinearIndependent ℝ (fun e : F₀ ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℝ)) := by
  classical
  let V₀ : Finset V := F₀.biUnion (edgeVerts Γ)
  have hv : ∀ (e : F₀) v, (Γ.edge e.val).IsIncident v → v ∈ V₀ := fun e v h ↦
    Finset.mem_biUnion.mpr ⟨e.val, e.property, (isIncident_iff_mem_edgeVerts Γ e.val v).mp h⟩
  let Γ₀ : SignedBidirectedGraph ↥(V₀ : Set V) ↥(F₀ : Set E) :=
    { edge := fun e ↦ match h : Γ.edge e.val with
        | .posLink u v => .posLink ⟨u, hv e u (by rw [h]; exact .inl rfl)⟩
            ⟨v, hv e v (by rw [h]; exact .inr rfl)⟩
        | .negLink u v => .negLink ⟨u, hv e u (by rw [h]; exact .inl rfl)⟩
            ⟨v, hv e v (by rw [h]; exact .inr rfl)⟩
        | .negLoop v => .negLoop ⟨v, hv e v (by rw [h]; rfl)⟩
        | .halfedge v => .halfedge ⟨v, hv e v (by rw [h]; rfl)⟩ }
  have hedge₀ : ∀ e : ↥(F₀ : Set E),
      mapEdgeSpec Subtype.val (Γ₀.edge e) = (Γ.restrictEdges (F₀ : Set E)).edge e := fun e ↦ by
    rw [restrictEdges_edge]; dsimp [Γ₀]; split <;> rename_i h <;> simp [mapEdgeSpec, h]
  have : IsLooplessLinks Γ₀ := ⟨fun e u v h heq ↦ by
    have hm := hedge₀ e
    rcases h with h | h <;> rw [h] at hm <;> simp only [mapEdgeSpec, restrictEdges_edge] at hm
    exacts [Γ.ne_of_posLink hm.symm (congrArg Subtype.val heq),
      Γ.ne_of_negLink hm.symm (congrArg Subtype.val heq)]⟩
  have hres := Γ₀.pseudoForest_minorGcd_natAbs Finset.univ
    (isSignedPseudoForest_of_mapEdgeSpec Subtype.val_injective Subtype.val_injective
      (fun e ↦ by rw [restrictEdges_edge]; exact hedge₀ e.val) hPF) (fun e ↦ τ e.val)
  have hcol : ∀ (e : ↥(F₀ : Set E)) (v : ↥(V₀ : Set V)),
      Γ₀.incidenceCol (fun x ↦ τ x.val) e v = Γ.incidenceCol τ e.val v.val := fun e v ↦
    incidenceCol_eq_of_mapEdgeSpec Subtype.val_injective
      ((hedge₀ e).trans (restrictEdges_edge Γ (F₀ : Set E) e)) rfl v
  let eU : ↥(F₀ : Set E) ≃ ↥((Finset.univ : Finset ↥(F₀ : Set E)) : Set ↥(F₀ : Set E)) :=
    ⟨fun x ↦ ⟨x, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨(show LinearIndependent ℚ (fun e : F₀ ↦ fun v : V₀ ↦ (Γ.incidenceCol τ e.val v.val : ℚ))
      from by convert hres.2.1.comp eU eU.injective using 1; ext e v
              exact congrArg Int.cast (hcol e v).symm).of_comp (LinearMap.funLeft ℚ ℚ Subtype.val),
    (show LinearIndependent ℝ (fun e : F₀ ↦ fun v : V₀ ↦ (Γ.incidenceCol τ e.val v.val : ℝ))
      from by convert hres.2.2.comp eU eU.injective using 1; ext e v
              exact congrArg Int.cast (hcol e v).symm).of_comp (LinearMap.funLeft ℝ ℝ Subtype.val)⟩

private lemma not_linearIndependent_of_support_card_lt {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (s : Finset E) (V₀ : Finset V)
    (hsupp : ∀ e ∈ s, ∀ v : V, (Γ.edge e).IsIncident v → v ∈ V₀) (hcard : V₀.card < s.card) :
    ¬ LinearIndependent ℚ (fun e : s ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) := by
  classical
  intro hli
  let f : (s → ℚ) →ₗ[ℚ] (V₀ → ℚ) :=
    { toFun := fun c v ↦ ∑ e : s, c e * (Γ.incidenceCol τ e.val v.val : ℚ)
      map_add' := fun _ _ ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext v; simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨c, hc_ne, hfc⟩ : ∃ c : s → ℚ, c ≠ 0 ∧ f c = 0 := by
    by_contra hn; push Not at hn
    have hlt : Module.finrank ℚ (V₀ → ℚ) < Module.finrank ℚ (s → ℚ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe]; exact hcard
    exact absurd (LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero f).mpr
      fun c hc ↦ by_contra fun hne ↦ hn c hne hc)) (not_le_of_gt hlt)
  have hsum : ∑ e ∈ s.attach, c e • (fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) = 0 := by
    ext v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hv : v ∈ V₀
    · simpa [f] using congrFun hfc ⟨v, hv⟩
    · exact Finset.sum_eq_zero fun e _ ↦ by
        simp [Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hi ↦ hv (hsupp e.val e.property v hi)]
  exact hc_ne (funext fun e ↦
    (linearIndependent_iff'.mp hli) Finset.univ c (by simpa using hsum) e (Finset.mem_univ e))

private lemma exists_trail_posFlow {V E : Type*} [DecidableEq V] [DecidableEq E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] :
    ∀ {a b : V} (q : Γ.toLinkGraph.Walk a b), q.IsTrail →
      (∀ e ∈ q.edges, (Γ.edge e).isPosLink = true) →
      ∃ c : E → ℚ, (∀ e ∈ q.edges, c e ≠ 0) ∧
        (∑ e ∈ q.edges.toFinset, c e • (fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) e v : ℚ))) =
          Pi.single a (1 : ℚ) - Pi.single b (1 : ℚ)
  | _, _, .nil, _, _ => ⟨0, by simp, by ext; simp⟩
  | x, _, .cons (y := z) e h q', htr, hq => by
    rw [Graph.Walk.isTrail_cons] at htr
    obtain ⟨c', hne', hsum'⟩ := exists_trail_posFlow Γ q' htr.1 fun f hf ↦ hq f (by simp [hf])
    let w : ℚ := if Γ.edge e = .posLink x z then 1 else -1
    refine ⟨Function.update c' e w, fun f hf ↦ ?_, ?_⟩
    · rcases (by simpa using hf : f = e ∨ f ∈ q'.edges) with rfl | hf
      · rw [Function.update_self]; dsimp [w]; split_ifs <;> norm_num
      · have hfe : f ≠ e := fun heq ↦ htr.2 (heq ▸ hf)
        rw [Function.update_of_ne hfe]; exact hne' f hf
    · have hstep : w • (fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) e v : ℚ)) =
          Pi.single x (1 : ℚ) - Pi.single z (1 : ℚ) := by
        have hl := (toLinkGraph_isLink Γ e x z).mp h; have hePos := hq e (by simp)
        cases hs : Γ.edge e with
        | posLink u v =>
          have huv := Γ.ne_of_posLink hs; rw [hs] at hl
          rcases hl with (h1 | h1) | (h1 | h1) <;> cases h1
          all_goals ext t; by_cases htx : t = x <;> by_cases htz : t = z <;>
            simp [w, hs, SignedEdgeSpec.posLink.injEq, incidenceCol_posLink _ _ hs,
              htx, htz, huv, huv.symm]
        | negLink _ _ | negLoop _ | halfedge _ => rw [hs] at hePos; cases hePos
      have hcongr : ∑ f ∈ q'.edges.toFinset, Function.update c' e w f •
            (fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) f v : ℚ)) =
          ∑ f ∈ q'.edges.toFinset, c' f •
            (fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) f v : ℚ)) :=
        Finset.sum_congr rfl fun f hf ↦ by
          have hfe : f ≠ e := fun hfe ↦ htr.2 (hfe ▸ List.mem_toFinset.mp hf)
          rw [Function.update_of_ne hfe]
      rw [Graph.Walk.edges_cons, List.toFinset_cons, Finset.sum_insert (by simp [htr.2]),
        Function.update_self, hcongr, hstep, hsum']; ext t; simp

private lemma not_linearIndependent_of_isBalancedCircle {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) {C : Set E}
    (hC : Γ.IsBalancedCircle C) :
    ¬ LinearIndependent ℚ (fun e : C ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) := by
  classical
  have hbal_C : (Γ.restrictEdges C).IsBalanced := by
    have hlink : ∀ e : C, (Γ.edge e.val).isLink = true := fun ⟨e, he⟩ ↦ by
      have hl := hC.1.subset_edgeSet he; rwa [edgeSet_toLinkGraph, Set.mem_ofPred_eq] at hl
    rw [isBalanced_def]
    refine ⟨fun ⟨e, hed⟩ ↦ Bool.noConfusion ((hlink e).symm.trans (isLink_false_of_isHalfedge hed)),
      fun ⟨e, hed⟩ ↦ Bool.noConfusion ((hlink e).symm.trans (isLink_false_of_isNegLoop hed)),
      fun B hB ↦ ⟨hB, ?_⟩⟩
    have heq := (mapEdgeSpec_isCircle injective_id Subtype.val_injective
      (restrictEdges_mapEdgeSpec Γ C) hB).eq_of_subset hC.1 (Subtype.coe_image_subset C B)
    exact (mapEdgeSpec_ncard_negLink Subtype.val_injective
      (restrictEdges_mapEdgeSpec Γ C) B) ▸ (by rwa [heq] : Γ.IsBalancedCircle _).2
  obtain ⟨S, hS⟩ := (isBalanced_iff_exists_switchVertices_isPosLink (Γ.restrictEdges C)).mp hbal_C
  let Γ' := Γ.switchVertices S
  obtain ⟨u, _, p, hp, hpeq⟩ := Graph.isCircle_iff_exists_isCycle.mp
    (show Γ'.toLinkGraph.IsCircle C by rw [toLinkGraph_switchVertices]; exact hC.1)
  obtain ⟨c, hc_ne, hsum⟩ := exists_trail_posFlow Γ' p hp.isTrail fun e he ↦ hS ⟨e, hpeq ▸ he⟩
  rw [sub_self] at hsum
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil p.edges (by simp [hp.not_nil])
  have hnot_indep' : ¬ (Γ'.biasMatroid (fun _ ↦ true)).Indep C := fun hind ↦ by
    rw [biasMatroid_indep_eq, linearIndependent_iff'] at hind
    have hsum' : ∑ e ∈ p.edges.toFinset.subtype (· ∈ C), c e.val •
        (fun v : V ↦ (Γ'.incidenceCol (fun _ ↦ true) e.val v : ℚ)) = 0 := by
      convert hsum using 1
      exact Finset.sum_bij (fun e _ ↦ e.val) (fun _ he ↦ by simpa using he)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hpeq ▸ by simpa using hb⟩,
          by simpa using hb, rfl⟩) (fun _ _ ↦ rfl)
    exact hc_ne e₀ he₀ (hind (p.edges.toFinset.subtype (· ∈ C)) (fun e ↦ c e.val) hsum'
      ⟨e₀, hpeq ▸ he₀⟩ (by simpa [hpeq] using he₀))
  rw [biasMatroid_switchVertices, biasMatroid_eq_signedMatroid,
    ← biasMatroid_eq_signedMatroid Γ τ] at hnot_indep'
  exact fun hindC ↦ hnot_indep' ((biasMatroid_indep_eq Γ τ C).mpr hindC)

private lemma exists_takeUntil_mem_set {V E : Type*} [DecidableEq V] {G : Graph V E}
    (S : Set V) : ∀ {x y : V} (p : G.Walk x y), (∃ a ∈ p.support, a ∈ S) →
      ∃ (u : V) (hu : u ∈ p.support), u ∈ S ∧ ∀ w ∈ (p.takeUntil u hu).support, w ≠ u → w ∉ S
  | x, _, .nil, ⟨a, ha, haS⟩ => by
    simp only [Graph.Walk.support_nil, List.mem_singleton] at ha; subst a
    exact ⟨x, Graph.Walk.start_mem_support _, haS, fun w hw hwx ↦
      absurd (by simpa [Graph.Walk.takeUntil_first] using hw) hwx⟩
  | x, _, .cons e h q, ⟨a, ha, haS⟩ => by
    by_cases hx : x ∈ S
    · exact ⟨x, Graph.Walk.start_mem_support _, hx, fun w hw hwx ↦
        absurd (by simpa [Graph.Walk.takeUntil_first] using hw) hwx⟩
    · simp only [Graph.Walk.support_cons, List.mem_cons] at ha
      obtain ⟨u, hu, huS, hinter⟩ := exists_takeUntil_mem_set S q
        (ha.elim (fun h ↦ absurd (h ▸ haS) hx) (fun h ↦ ⟨a, h, haS⟩))
      have hu' : u ∈ (Graph.Walk.cons e h q).support := by simp [hu]
      refine ⟨u, hu', huS, fun w hw hwu ↦ ?_⟩
      rw [Graph.Walk.takeUntil_cons_of_ne e h q (fun heq ↦ hx (heq ▸ huS)) hu',
        Graph.Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun h ↦ h ▸ hx) (fun h ↦ hinter w h hwu)

private lemma exists_isPath_between_sets {V E : Type*} {G : Graph V E} {S₁ S₂ : Set V}
    {a b : V} (ha : a ∈ S₁) (hb : b ∈ S₂) (hreach : G.Reachable a b) :
    ∃ (u v : V) (p : G.Walk u v), u ∈ S₁ ∧ v ∈ S₂ ∧ p.IsPath ∧
      (∀ w ∈ p.support, w ≠ u → w ∉ S₁) ∧ (∀ w ∈ p.support, w ≠ v → w ∉ S₂) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hreach.exists_isPath
  obtain ⟨v, hv, hvS₂, hv_first⟩ := exists_takeUntil_mem_set S₂ q₀ ⟨b, q₀.end_mem_support, hb⟩
  let q₁ := q₀.takeUntil v hv
  obtain ⟨u, hu, huS₁, hu_first⟩ := exists_takeUntil_mem_set S₁ q₁.reverse ⟨a, by simp, ha⟩
  exact ⟨u, v, (q₁.reverse.takeUntil u hu).reverse, huS₁, hvS₂,
    (Graph.Walk.isPath_reverse _).mpr (((Graph.Walk.isPath_reverse _).mpr
      (hq₀.takeUntil hv)).takeUntil hu),
    fun w hw hwu ↦ hu_first w (by simpa using hw) hwu,
    fun w hw hwv ↦ hv_first w
      (by simpa using q₁.reverse.support_takeUntil_subset_support hu (by simpa using hw)) hwv⟩

private lemma exists_isPath_chord_of_two_isCircle_nontrivial_inter {V E : Type*}
    {G : Graph V E} {C₁ C₂ : Set E} (hC₂ : G.IsCircle C₂)
    {e₂ : E} (he₂ : e₂ ∈ C₂) (he₂' : e₂ ∉ C₁)
    (hnt : (G.circleVertexSet C₁ ∩ G.circleVertexSet C₂).Nontrivial) :
    ∃ (u v : V) (p : G.Walk u v), u ∈ G.circleVertexSet C₁ ∧ v ∈ G.circleVertexSet C₁ ∧
      u ≠ v ∧ p.IsPath ∧ (∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ G.circleVertexSet C₁) ∧
      Disjoint {f | f ∈ p.edges} C₁ ∧ e₂ ∈ p.edges ∧ {f | f ∈ p.edges} ⊆ C₂ := by
  classical
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hC₂.subset_edgeSet he₂)
  obtain ⟨s, hs, _, hs_edges, hs_supp⟩ := hC₂.exists_isPath_split_of_mem he₂ hxy
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hnt
  have hz₁s : z₁ ∈ s.support := by simpa [← hs_supp] using hz₁.2
  have hz₂s : z₂ ∈ s.support := by simpa [← hs_supp] using hz₂.2
  obtain ⟨u, hu, huC₁, hu_first⟩ :=
    exists_takeUntil_mem_set (G.circleVertexSet C₁) s ⟨z₁, hz₁s, hz₁.1⟩
  let p₁ := s.takeUntil u hu; let r := s.dropUntil u hu
  have hp₁ : p₁.IsPath := hs.takeUntil hu; have hr : r.IsPath := hs.dropUntil hu
  have hsp : p₁.append r = s := s.takeUntil_append_dropUntil hu
  obtain ⟨z', hz'r, hz'C₁, hz'u⟩ : ∃ z' ∈ r.support, z' ∈ G.circleVertexSet C₁ ∧ z' ≠ u := by
    have ⟨z', hz's, hz'C₁, hz'u⟩ : ∃ z' ∈ s.support, z' ∈ G.circleVertexSet C₁ ∧ z' ≠ u :=
      if h1 : z₁ = u then ⟨z₂, hz₂s, hz₂.1, fun h2 ↦ hne (h1.trans h2.symm)⟩
      else ⟨z₁, hz₁s, hz₁.1, h1⟩
    rw [← hsp, Graph.Walk.support_append, List.mem_append] at hz's
    exact hz's.elim (fun h1 ↦ absurd hz'C₁ (hu_first z' h1 hz'u))
      (fun h2 ↦ ⟨z', List.mem_of_mem_tail h2, hz'C₁, hz'u⟩)
  obtain ⟨v, hv, hvC₁, hv_first⟩ := exists_takeUntil_mem_set (G.circleVertexSet C₁) r.reverse
    ⟨z', by simpa using hz'r, hz'C₁⟩
  let p₂ := r.reverse.takeUntil v hv; let q' := r.reverse.dropUntil v hv
  have hp₂ : p₂.IsPath := ((Graph.Walk.isPath_reverse _).mpr hr).takeUntil hv
  have hrev_app : p₂.append q' = r.reverse := r.reverse.takeUntil_append_dropUntil hv
  have huv : u ≠ v := fun heq ↦ by
    subst heq; have hq' : q' = .nil :=
      (Graph.Walk.isPath_iff_nil.mp (((Graph.Walk.isPath_reverse _).mpr hr).dropUntil hv)).eq_nil
    exact hv_first z' (show z' ∈ p₂.support from
      (by simpa [hq'] using hrev_app : p₂ = r.reverse).symm ▸ by simpa using hz'r) hz'u hz'C₁
  have hp₁_disj_p₂ : p₁.support.Disjoint p₂.support := by
    rw [List.disjoint_iff_ne]; rintro a ha b hb rfl
    have ha_r : a ∈ r.support := by simpa using r.reverse.support_takeUntil_subset_support hv hb
    have ha_tail : a ∈ r.support.tail := by
      rw [← r.cons_tail_support, List.mem_cons] at ha_r
      refine ha_r.resolve_left fun h ↦ by
        subst a; rcases hq' : q' with _ | ⟨_, _, _⟩
        · exact huv rfl
        · have hnd := hrev_app ▸ ((Graph.Walk.isPath_reverse _).mpr hr).support_nodup
          rw [Graph.Walk.support_append, List.nodup_append] at hnd
          exact hnd.2.2 u hb u (by simp [hq']) rfl
    have hnd := hsp ▸ hs.support_nodup; rw [Graph.Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 a ha a ha_tail rfl
  let p := p₁.reverse.append (.cons e₂ hxy p₂)
  have hpsupp : p.support = p₁.reverse.support ++ p₂.support := by
    simp [p, Graph.Walk.support_append]
  have hp_path : p.IsPath := (Graph.Walk.isPath_def _).mpr <| hpsupp ▸ List.Nodup.append
    ((Graph.Walk.isPath_reverse _).mpr hp₁).support_nodup hp₂.support_nodup
    (by simpa [Graph.Walk.support_reverse] using hp₁_disj_p₂)
  have hinter : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ G.circleVertexSet C₁ := fun w hw hwu hwv ↦
    (hpsupp ▸ hw |> List.mem_append.mp).elim
      (fun h1 ↦ hu_first w (by simpa using h1) hwu) (fun h2 ↦ hv_first w h2 hwv)
  have hpedges : {f | f ∈ p.edges} ⊆ C₂ := fun f hf ↦ by
    simp only [Set.mem_ofPred_eq, p, Graph.Walk.edges_append, Graph.Walk.edges_reverse,
      Graph.Walk.edges_cons, List.mem_append, List.mem_reverse, List.mem_cons] at hf
    have hs_sub : ∀ g ∈ s.edges, g ∈ C₂ := fun g hg ↦ (hs_edges ▸ hg : g ∈ C₂ \ {e₂}).1
    rcases hf with hf1 | rfl | hf2
    exacts [hs_sub f (s.edges_takeUntil_subset_edges hu hf1), he₂,
      hs_sub f (s.edges_dropUntil_subset_edges hu
        (by simpa using r.reverse.edges_takeUntil_subset_edges hv hf2))]
  refine ⟨u, v, p, huC₁, hvC₁, huv, hp_path, hinter, ?_, by simp [p, Graph.Walk.edges_append],
    hpedges⟩
  by_cases hlen : 2 ≤ p.length
  · exact hp_path.disjoint_edges_of_two_le_length hlen hinter
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ huv (Graph.Walk.eq_of_length_eq_zero h0)
    have hplen : p.length = p₁.length + p₂.length + 1 := by
      dsimp only [p]
      rw [Graph.Walk.length_append, Graph.Walk.length_reverse, Graph.Walk.length_cons]
      omega
    have hnil1 : p₁.edges = [] := Graph.Walk.edges_eq_nil.mpr (Graph.Walk.length_eq_zero_iff.mp
      (by omega))
    have hnil2 : p₂.edges = [] := Graph.Walk.edges_eq_nil.mpr (Graph.Walk.length_eq_zero_iff.mp
      (by omega))
    rw [Set.disjoint_left]; intro f hf hfC₁
    simp only [Set.mem_ofPred_eq, p, Graph.Walk.edges_append, Graph.Walk.edges_reverse,
      Graph.Walk.edges_cons, hnil1, hnil2, List.reverse_nil, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    exact he₂' (hf ▸ hfC₁)

private lemma ncard_sep_union_of_disjoint {E : Type*} (P : E → Prop) {A B : Set E}
    (hA : A.Finite) (hB : B.Finite) (hdisj : Disjoint A B) :
    {e ∈ A ∪ B | P e}.ncard = {e ∈ A | P e}.ncard + {e ∈ B | P e}.ncard := by
  have hsep : {e ∈ A ∪ B | P e} = {e ∈ A | P e} ∪ {e ∈ B | P e} := by
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact or_and_right
  rw [hsep]; exact Set.ncard_union_eq (hdisj.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    (hA.subset fun _ h ↦ h.1) (hB.subset fun _ h ↦ h.1)

private lemma exists_isBalancedCircle_of_two_isCircle_nontrivial_inter {V E : Type*}
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] {C₁ C₂ : Set E}
    (hC₁ : Γ.IsUnbalancedCircle C₁) (hC₂ : Γ.toLinkGraph.IsCircle C₂)
    {e₂ : E} (he₂ : e₂ ∈ C₂) (he₂' : e₂ ∉ C₁)
    (hnt : (Γ.toLinkGraph.circleVertexSet C₁ ∩ Γ.toLinkGraph.circleVertexSet C₂).Nontrivial) :
    ∃ B : Set E, e₂ ∈ B ∧ B ⊆ C₁ ∪ C₂ ∧ Γ.IsBalancedCircle B := by
  classical
  have := Γ.toLinkGraph_loopless
  obtain ⟨u, v, p, hu, hv, huv, hp, hinter, hdisj, he₂p, hpC₂⟩ :=
    exists_isPath_chord_of_two_isCircle_nontrivial_inter hC₂ he₂ he₂' hnt
  obtain ⟨q₁, q₂, _, _, hdisjq, hunionq, _, hD₁, hD₂⟩ :=
    hC₁.1.exists_theta_circles_of_chord hu hv huv hp hinter hdisj
  let Eq₁ : Set E := {f | f ∈ q₁.edges}; let Eq₂ : Set E := {f | f ∈ q₂.edges}
  let Ep : Set E := {f | f ∈ p.edges}; let neg : Set E → ℕ := fun S ↦
    {e ∈ S | (Γ.edge e).isNegLink = true}.ncard
  have hq₁f : Eq₁.Finite := hC₁.1.finite.subset (hunionq ▸ Set.subset_union_left)
  have hq₂f : Eq₂.Finite := hC₁.1.finite.subset (hunionq ▸ Set.subset_union_right)
  have hnegC : neg C₁ = neg Eq₁ + neg Eq₂ :=
    hunionq ▸ ncard_sep_union_of_disjoint _ hq₁f hq₂f hdisjq
  have hnegD₁ : neg (Eq₁ ∪ Ep) = neg Eq₁ + neg Ep := ncard_sep_union_of_disjoint _ hq₁f
    (by simp [Ep]) (hdisj.mono_right (hunionq ▸ Set.subset_union_left)).symm
  have hnegD₂ : neg (Eq₂ ∪ Ep) = neg Eq₂ + neg Ep := ncard_sep_union_of_disjoint _ hq₂f
    (by simp [Ep]) (hdisj.mono_right (hunionq ▸ Set.subset_union_right)).symm
  by_cases hev₁ : Even (neg (Eq₁ ∪ Ep))
  · exact ⟨Eq₁ ∪ Ep, .inr he₂p, Set.union_subset
      ((hunionq ▸ Set.subset_union_left).trans Set.subset_union_left)
      (hpC₂.trans Set.subset_union_right), hD₁, hev₁⟩
  · have hev₂ : Even (neg (Eq₂ ∪ Ep)) := by
      obtain ⟨_, hk₁⟩ := Nat.not_even_iff_odd.mp hev₁
      obtain ⟨_, hkC⟩ := (show Odd (neg C₁) from hC₁.2)
      dsimp only [neg] at hnegC hnegD₁ hnegD₂ hk₁ hkC ⊢; rw [Nat.even_iff]; omega
    exact ⟨Eq₂ ∪ Ep, .inr he₂p, Set.union_subset
      ((hunionq ▸ Set.subset_union_right).trans Set.subset_union_left)
      (hpC₂.trans Set.subset_union_right), hD₂, hev₂⟩

private lemma walk_end_mem_fv_of_first {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {E₁ E₂ : Set E} {z : V} : ∀ {w : V} (r : Γ.toLinkGraph.Walk w z), r.IsPath →
      w ∈ Γ.figureVertexSet E₂ → (∀ u ∈ r.support, u ≠ z → u ∉ Γ.figureVertexSet E₁) →
      (∀ g ∈ r.edges, g ∈ E₁ ∨ g ∈ E₂) → z ∈ Γ.figureVertexSet E₂
  | _, .nil, _, hw2, _, _ => hw2
  | w, .cons g hg r', hr, hw2, hfst, hrE => by
    rw [Graph.Walk.isPath_cons] at hr
    rcases hrE g (by simp) with hg1 | hg2
    · exact absurd (by_contra fun hwz ↦ hfst w (by simp) hwz
        ⟨g, hg1, (isIncident_of_toLinkGraph_isLink Γ hg).1⟩)
        fun hwz ↦ hr.2 (hwz ▸ r'.end_mem_support)
    · exact walk_end_mem_fv_of_first Γ r' hr.1 ⟨g, hg2, (isIncident_of_toLinkGraph_isLink Γ hg).2⟩
        (fun u hu ↦ hfst u (by simp [hu])) (fun g' hg' ↦ hrE g' (by simp [hg']))

private lemma walk_edges_subset_of_inter_subsingleton {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {E₁ E₂ : Set E}
    (hsub : (Γ.figureVertexSet E₁ ∩ Γ.figureVertexSet E₂).Subsingleton) :
    ∀ {x y : V} (q : Γ.toLinkGraph.Walk x y), q.IsPath →
      x ∈ Γ.figureVertexSet E₁ → y ∈ Γ.figureVertexSet E₁ →
      (∀ e ∈ q.edges, e ∈ E₁ ∨ e ∈ E₂) → ∀ e ∈ q.edges, e ∈ E₁
  | _, _, .nil, _, _, _, _, _, he => by simp at he
  | x, y, .cons (y := w) f hf q', hq, hx, hy, hE, e, he => by
    classical
    rw [Graph.Walk.isPath_cons] at hq
    by_cases hf1 : f ∈ E₁
    · exact (by simpa using he : e = f ∨ e ∈ q'.edges).elim (fun h ↦ h ▸ hf1)
        (walk_edges_subset_of_inter_subsingleton Γ hsub q' hq.1
          ⟨f, hf1, (isIncident_of_toLinkGraph_isLink Γ hf).2⟩ hy (fun g hg ↦ hE g (by simp [hg])) e)
    · have hf2 : f ∈ E₂ := (hE f (by simp)).resolve_left hf1
      obtain ⟨z, hz, hz1, hz_first⟩ :=
        exists_takeUntil_mem_set (Γ.figureVertexSet E₁) q' ⟨y, q'.end_mem_support, hy⟩
      have htz := walk_end_mem_fv_of_first Γ (q'.takeUntil z hz) (hq.1.takeUntil hz)
        ⟨f, hf2, (isIncident_of_toLinkGraph_isLink Γ hf).2⟩ hz_first
        fun g hg ↦ hE g (by simp [q'.edges_takeUntil_subset_edges hz hg])
      exact absurd (hsub ⟨hx, ⟨f, hf2, (isIncident_of_toLinkGraph_isLink Γ hf).1⟩⟩ ⟨hz1, htz⟩)
        fun hzx ↦ hq.2 (hzx.symm ▸ hz)

private lemma isCircle_subset_union_of_inter_subsingleton {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {B E₁ E₂ : Set E} (hB : Γ.toLinkGraph.IsCircle B)
    (hBE : B ⊆ E₁ ∪ E₂) (hsub : (Γ.figureVertexSet E₁ ∩ Γ.figureVertexSet E₂).Subsingleton) :
    B ⊆ E₁ ∨ B ⊆ E₂ := by
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨e₁, he₁B, he₁2⟩ := Set.not_subset.mp hnot.1
  obtain ⟨e₂, he₂B, he₂1⟩ := Set.not_subset.mp hnot.2
  have he₂1' : e₂ ∈ E₁ := (hBE he₂B).resolve_right he₂1
  obtain ⟨x, y, hxy⟩ := Γ.toLinkGraph.exists_isLink_of_mem_edgeSet (hB.subset_edgeSet he₂B)
  obtain ⟨q, hq, _, hq_edges, _⟩ := hB.exists_isPath_split_of_mem he₂B hxy
  exact he₁2 (walk_edges_subset_of_inter_subsingleton Γ hsub q hq
    ⟨e₂, he₂1', (isIncident_of_toLinkGraph_isLink Γ hxy).1⟩
    ⟨e₂, he₂1', (isIncident_of_toLinkGraph_isLink Γ hxy).2⟩
    (fun f hf ↦ hBE ((hq_edges ▸ hf : f ∈ B \ {e₂}).1)) e₁
    (by
      have hm : e₁ ∈ {f | f ∈ q.edges} := hq_edges ▸ ⟨he₁B, fun h ↦ he₁2 (h ▸ he₂1')⟩
      exact hm))

private lemma not_isCircle_subset_isPath {V E : Type*} {G : Graph V E} :
    ∀ {x y : V} (p : G.Walk x y), p.IsPath → ∀ {B : Set E}, G.IsCircle B →
      B ⊆ {f | f ∈ p.edges} → False
  | _, _, .nil, _, _, hB, hsub => by obtain ⟨e, he⟩ := hB.nonempty; exact absurd (hsub he) (by simp)
  | x, _, .cons f hf q, hp, B, hB, hsub => by
    rw [Graph.Walk.isPath_cons] at hp
    by_cases hfB : f ∈ B
    · obtain ⟨r, _, _, hr_edges, _⟩ := hB.exists_isPath_split_of_mem hfB hf
      rcases hr_eq : r with _ | ⟨g, hg, _⟩
      · exact hp.2 q.start_mem_support
      · have hm : g ∈ B \ {f} := hr_edges ▸ (by rw [hr_eq]; simp)
        exact hp.2 (q.mem_support_of_isLink_of_mem_edges hg
          ((by simpa using hsub hm.1 : g = f ∨ g ∈ q.edges).resolve_left hm.2))
    · exact not_isCircle_subset_isPath q hp.1 hB fun g hg ↦
        (by simpa using hsub hg : g = f ∨ g ∈ q.edges).resolve_left fun heq ↦ hfB (heq ▸ hg)

private lemma exists_isHandcuff_of_two_unbalancedFigures {V E : Type*}
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] {F₁ F₂ : Set E}
    (hF₁ : Γ.IsUnbalancedFigure F₁) (hF₂ : Γ.IsUnbalancedFigure F₂) (hdisj : Disjoint F₁ F₂)
    (hsub : (Γ.figureVertexSet F₁ ∩ Γ.figureVertexSet F₂).Subsingleton)
    {a b : V} (ha : a ∈ Γ.figureVertexSet F₁) (hb : b ∈ Γ.figureVertexSet F₂)
    (hreach : Γ.toLinkGraph.Reachable a b) :
    ∃ (u v : V) (p : Γ.toLinkGraph.Walk u v), Γ.IsHandcuff (F₁ ∪ F₂ ∪ {e | e ∈ p.edges}) := by
  by_cases hne : (Γ.figureVertexSet F₁ ∩ Γ.figureVertexSet F₂).Nonempty
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, z, .nil, F₁, F₂, z, z, .nil, hF₁, hF₂, hdisj, hz.1, hz.2,
      fun _ hw ↦ ⟨hsub hw hz, hsub hw hz⟩, by simp, by simp, fun _ hw hwu _ ↦
        absurd (by simpa using hw) hwu, rfl⟩
  obtain ⟨u, v, p, hu, hv, hp, hp₁, hp₂⟩ := exists_isPath_between_sets ha hb hreach
  have hdisj_edge : ∀ {F' : Set E} {w₀ : V},
      (∀ w ∈ p.support, w ≠ w₀ → w ∉ Γ.figureVertexSet F') → ∀ {e}, e ∈ p.edges → e ∉ F' := by
    intro F' w₀ hw₀ e he heF
    obtain ⟨x, y, hxy, _, _, hpeq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
    have := Γ.toLinkGraph_loopless; have hi := isIncident_of_toLinkGraph_isLink Γ hxy
    exact hxy.ne ((by_contra fun h ↦ hw₀ x (by rw [hpeq, Graph.Walk.support_append]; simp) h
      ⟨e, heF, hi.1⟩ : x = w₀).trans (by_contra fun h ↦ hw₀ y
        (by rw [hpeq, Graph.Walk.support_append, Graph.Walk.support_cons]; simp) h
        ⟨e, heF, hi.2⟩ : y = w₀).symm)
  exact ⟨u, v, p, F₁, F₂, u, v, p, hF₁, hF₂, hdisj, hu, hv, fun z hz ↦ absurd ⟨z, hz⟩ hne, hp,
    Set.disjoint_left.mpr fun e he h ↦ h.elim (hdisj_edge hp₁ he) (hdisj_edge hp₂ he),
    fun w hw hwu hwv ↦ by simp [hp₁ w hw hwu, hp₂ w hw hwv], rfl⟩

private lemma figureVertexSet_circle_eq {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {C : Set E} (hC : Γ.toLinkGraph.IsCircle C) :
    Γ.figureVertexSet C = Γ.toLinkGraph.circleVertexSet C := by
  ext v; simp only [mem_figureVertexSet_iff, Graph.mem_circleVertexSet_iff]
  refine ⟨fun ⟨e, he, hv⟩ ↦ ?_, fun ⟨e, he, ⟨_, hvw⟩⟩ ↦
    ⟨e, he, (isIncident_of_toLinkGraph_isLink Γ hvw).1⟩⟩
  have hl := hC.subset_edgeSet he; rw [edgeSet_toLinkGraph, Set.mem_ofPred_eq] at hl
  cases hs : Γ.edge e <;> rw [hs] at hv hl
  · rcases hv with rfl | rfl <;> exact ⟨e, he, _, by rw [toLinkGraph_isLink, hs]; tauto⟩
  · rcases hv with rfl | rfl <;> exact ⟨e, he, _, by rw [toLinkGraph_isLink, hs]; tauto⟩
  exacts [Bool.noConfusion hl, Bool.noConfusion hl]

private lemma figureVertexSet_ncard_eq_of_isUnbalancedFigure {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {F : Set E}
    (hF : Γ.IsUnbalancedFigure F) :
    F.Finite ∧ (Γ.figureVertexSet F).Finite ∧ (Γ.figureVertexSet F).ncard = F.ncard := by
  classical
  rcases hF with hC | ⟨e, v, rfl, he⟩ | ⟨e, v, rfl, he⟩
  · obtain ⟨e, he⟩ := hC.1.nonempty
    obtain ⟨x, y, hxy⟩ := Γ.toLinkGraph.exists_isLink_of_mem_edgeSet (hC.1.subset_edgeSet he)
    obtain ⟨q, hq, heq, hq_edges, hq_supp⟩ := hC.1.exists_isPath_split_of_mem he hxy
    have hVeq : Γ.figureVertexSet F = {z | z ∈ q.support} := by
      rw [figureVertexSet_circle_eq Γ hC.1, hq_supp]
    have hVcard : (Γ.figureVertexSet F).ncard = q.support.length := by
      rw [hVeq, show ({z | z ∈ q.support} : Set V) = (q.support.toFinset : Set V) from by ext; simp,
        Set.ncard_coe_finset, List.toFinset_card_of_nodup hq.support_nodup]
    have hFcard : F.ncard = q.edges.length + 1 := by
      rw [show F = insert e {f | f ∈ q.edges} by rw [hq_edges, Set.insert_sdiff_self_of_mem he],
        show ({f | f ∈ q.edges} : Set E) = (q.edges.toFinset : Set E) from by ext; simp,
        Set.ncard_insert_of_notMem (by simp [heq]), Set.ncard_coe_finset,
        List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def _).mp hq.isTrail)]
    have hlen := Graph.Walk.length_support q; rw [← Graph.Walk.length_edges] at hlen
    exact ⟨hC.1.finite, by rw [hVeq]; simp, by omega⟩
  all_goals
    have hVeq : Γ.figureVertexSet {e} = {v} := by
      ext x; simp [mem_figureVertexSet_iff, he, isIncident_halfedge, isIncident_negLoop]
    exact ⟨Set.finite_singleton e, hVeq ▸ Set.finite_singleton v, by simp [hVeq]⟩

private lemma not_linearIndependent_of_isHandcuff {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) {C : Set E}
    (hC : Γ.IsHandcuff C) :
    ¬ LinearIndependent ℚ (fun e : C ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) := by
  classical
  obtain ⟨F₁, F₂, u, v, p, hF₁, hF₂, hdisj, hu, hv, _, hp, hdisj_p, _, hCeq⟩ := hC
  obtain ⟨hF₁f, hV₁f, hc₁⟩ := figureVertexSet_ncard_eq_of_isUnbalancedFigure Γ hF₁
  obtain ⟨hF₂f, hV₂f, hc₂⟩ := figureVertexSet_ncard_eq_of_isUnbalancedFigure Γ hF₂
  let sF₁ := hF₁f.toFinset; let sF₂ := hF₂f.toFinset; let sP := p.edges.toFinset
  let V₁ := hV₁f.toFinset; let V₂ := hV₂f.toFinset; let VP := p.support.toFinset \ {u, v}
  let s := sF₁ ∪ sF₂ ∪ sP; let V₀ := V₁ ∪ V₂ ∪ VP
  have hs_sub : (s : Set E) ⊆ C := fun e he ↦ by
    rw [hCeq]; simp only [s, sF₁, sF₂, sP, Finset.mem_coe, Finset.mem_union,
      Set.Finite.mem_toFinset, List.mem_toFinset] at he; tauto
  have hsupp : ∀ e ∈ s, ∀ w : V, (Γ.edge e).IsIncident w → w ∈ V₀ := fun e he w hw ↦ by
    simp only [s, V₀, sF₁, sF₂, sP, V₁, V₂, VP, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset, List.mem_toFinset] at he ⊢
    rcases he with (he | he) | he
    exacts [.inl (.inl ⟨e, he, hw⟩), .inl (.inr ⟨e, he, hw⟩), by
      by_cases hwu : w = u; · exact .inl (.inl (hwu ▸ hu))
      by_cases hwv : w = v; · exact .inl (.inr (hwv ▸ hv))
      refine .inr ⟨?_, fun h ↦ by simp [hwu, hwv] at h⟩
      obtain ⟨x, y, hxy, _, _, hpeq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      have hxy_eq : x = w ∨ y = w := by
        rcases (toLinkGraph_isLink Γ e x y).mp hxy with (h | h) | (h | h) <;>
          rw [h] at hw <;> simp only [isIncident_posLink, isIncident_negLink] at hw <;> tauto
      rcases hxy_eq with rfl | rfl <;> [rw [hpeq, Graph.Walk.support_append];
        rw [hpeq, Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons]] <;> simp]
  have hs_card : s.card = F₁.ncard + F₂.ncard + p.length := by
    have hd1 : Disjoint sF₁ sF₂ := Finset.disjoint_coe.mp (by simpa [sF₁, sF₂] using hdisj)
    have hdP : Disjoint (sF₁ ∪ sF₂) sP := Finset.disjoint_coe.mp
      (by rw [Finset.coe_union, disjoint_comm]; simpa [sF₁, sF₂, sP] using hdisj_p)
    simp only [s, sP, Finset.card_union_of_disjoint hdP, Finset.card_union_of_disjoint hd1,
      List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def _).mp hp.isTrail),
      Graph.Walk.length_edges]
    rw [show sF₁.card = F₁.ncard from by rw [← Set.ncard_coe_finset sF₁]; simp [sF₁],
      show sF₂.card = F₂.ncard from by rw [← Set.ncard_coe_finset sF₂]; simp [sF₂]]
  have hV₁c : V₁.card = F₁.ncard := by rw [← Set.ncard_coe_finset V₁]; simp [V₁, hc₁]
  have hV₂c : V₂.card = F₂.ncard := by rw [← Set.ncard_coe_finset V₂]; simp [V₂, hc₂]
  have hVcard : V₀.card < s.card := by
    by_cases huv : u = v
    · subst v; have hpeq := (Graph.Walk.isPath_iff_nil.mp hp).eq_nil
      have hVP : VP = ∅ := by ext w; simp [VP, hpeq]
      have hi : 1 ≤ (V₁ ∩ V₂).card := Finset.card_pos.mpr ⟨u, by simp [V₁, V₂, hu, hv]⟩
      have hU := Finset.card_union_add_card_inter V₁ V₂
      simp only [V₀, hVP, Finset.union_empty, hs_card, hpeq, Graph.Walk.length_nil, add_zero]
      omega
    · have hlen : 1 ≤ p.length := Nat.pos_of_ne_zero fun h ↦ huv (Graph.Walk.eq_of_length_eq_zero h)
      have hsub_uv : ({u, v} : Finset V) ⊆ p.support.toFinset := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        exacts [by simp [p.start_mem_support],
          by simp [Finset.mem_singleton.mp hw, p.end_mem_support]]
      have hVPc : VP.card = p.length - 1 := by
        rw [Finset.card_sdiff_of_subset hsub_uv, Finset.card_pair huv,
          List.toFinset_card_of_nodup hp.support_nodup, Graph.Walk.length_support]; omega
      have hle : V₀.card ≤ F₁.ncard + F₂.ncard + (p.length - 1) := by
        simpa [V₀, hV₁c, hV₂c, hVPc] using (Finset.card_union_le (V₁ ∪ V₂) VP).trans
          (Nat.add_le_add_right (Finset.card_union_le V₁ V₂) VP.card)
      omega
  exact fun hli ↦ not_linearIndependent_of_support_card_lt Γ τ s V₀ hsupp hVcard
    (hli.comp (fun x : s ↦ (⟨x.val, hs_sub x.property⟩ : C))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → E) h))

private lemma mapEdgeSpec_isIncident_exists {V₁ V₂ : Type*} {fV : V₁ → V₂}
    (s : SignedEdgeSpec V₁) {y : V₂} (hy : (mapEdgeSpec fV s).IsIncident y) :
    ∃ x : V₁, s.IsIncident x ∧ fV x = y := by
  cases s <;> simp only [mapEdgeSpec, isIncident_posLink, isIncident_negLink,
    isIncident_negLoop, isIncident_halfedge] at hy ⊢
  exacts [hy.elim (fun h ↦ ⟨_, .inl rfl, h.symm⟩) (fun h ↦ ⟨_, .inr rfl, h.symm⟩),
    hy.elim (fun h ↦ ⟨_, .inl rfl, h.symm⟩) (fun h ↦ ⟨_, .inr rfl, h.symm⟩),
    ⟨_, rfl, hy.symm⟩, ⟨_, rfl, hy.symm⟩]

private lemma mapEdgeSpec_isUnbalancedFigure {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {F : Set E₁} (hF : Γ₁.IsUnbalancedFigure F) : Γ₂.IsUnbalancedFigure (fE '' F) := by
  rcases hF with hC₀ | ⟨e, x, rfl, he⟩ | ⟨e, x, rfl, he⟩
  · exact .inl ⟨mapEdgeSpec_isCircle hfV hfE hedge hC₀.1,
      (mapEdgeSpec_ncard_negLink hfE hedge _).symm ▸ hC₀.2⟩
  · exact .inr (.inl ⟨fE e, fV x, Set.image_singleton,
      by simpa [he, mapEdgeSpec] using (hedge e).symm⟩)
  · exact .inr (.inr ⟨fE e, fV x, Set.image_singleton,
      by simpa [he, mapEdgeSpec] using (hedge e).symm⟩)

private lemma mapEdgeSpec_isHandcuff {V₁ V₂ E₁ E₂ : Type*}
    {Γ₁ : SignedBidirectedGraph V₁ E₁} {Γ₂ : SignedBidirectedGraph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Injective fV) (hfE : Injective fE)
    (hedge : ∀ e, mapEdgeSpec fV (Γ₁.edge e) = Γ₂.edge (fE e))
    {C : Set E₁} (hC : Γ₁.IsHandcuff C) : Γ₂.IsHandcuff (fE '' C) := by
  obtain ⟨F₁, F₂, u, v, p, hF₁, hF₂, hdisj, hu, hv, hinter_f, hp, hdisj_p, hinter_p, rfl⟩ := hC
  let hl := fun e x y (h : Γ₁.toLinkGraph.IsLink e x y) ↦ mapEdgeSpec_isLink_imp hedge h
  have mem_fv : ∀ {F y}, y ∈ Γ₂.figureVertexSet (fE '' F) →
      ∃ x ∈ Γ₁.figureVertexSet F, fV x = y := by
    rintro F y ⟨_, ⟨e, heF, rfl⟩, hy⟩; rw [← hedge e] at hy
    obtain ⟨x, hx, hxy⟩ := mapEdgeSpec_isIncident_exists (Γ₁.edge e) hy
    exact ⟨x, ⟨e, heF, hx⟩, hxy⟩
  have to_fv : ∀ {F x}, x ∈ Γ₁.figureVertexSet F → fV x ∈ Γ₂.figureVertexSet (fE '' F) :=
    fun ⟨e, heF, hx⟩ ↦ ⟨fE e, Set.mem_image_of_mem fE heF,
      by rw [← hedge e]; exact (mapEdgeSpec_isIncident_iff hfV _ _).mpr hx⟩
  have hpeq : {e | e ∈ (mapWalk fV fE hl p).edges} = fE '' {e | e ∈ p.edges} := by
    ext e; simp [mapWalk_edges]
  refine ⟨fE '' F₁, fE '' F₂, fV u, fV v, mapWalk fV fE hl p,
    mapEdgeSpec_isUnbalancedFigure hfV hfE hedge hF₁,
    mapEdgeSpec_isUnbalancedFigure hfV hfE hedge hF₂,
    Set.disjoint_left.mpr (by rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
                              exact Set.disjoint_left.mp hdisj ha (hfE hab ▸ hb)),
    to_fv hu, to_fv hv, fun z ⟨hz1, hz2⟩ ↦ ?_, (mapWalk_isPath hfV hl p).mpr hp, ?_,
    fun w hw hwu hwv hmem ↦ ?_, by simp [Set.image_union, hpeq]⟩
  · obtain ⟨x₁, hx₁, rfl⟩ := mem_fv hz1; obtain ⟨x₂, hx₂, hxeq⟩ := mem_fv hz2
    obtain ⟨rfl, rfl⟩ := hinter_f x₁ ⟨hx₁, hfV hxeq.symm ▸ hx₂⟩; exact ⟨rfl, rfl⟩
  · rw [hpeq, ← Set.image_union]; exact Set.disjoint_left.mpr (by
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact Set.disjoint_left.mp hdisj_p ha (hfE hab ▸ hb))
  · rw [mapWalk_support, List.mem_map] at hw; obtain ⟨y, hy, rfl⟩ := hw
    rcases hmem with h1 | h2 <;> obtain ⟨x, hx, hxy⟩ := mem_fv (by assumption) <;>
      rw [hfV hxy] at hx
    exacts [hinter_p y hy (fun h ↦ hwu (congrArg fV h)) (fun h ↦ hwv (congrArg fV h)) (.inl hx),
      hinter_p y hy (fun h ↦ hwu (congrArg fV h)) (fun h ↦ hwv (congrArg fV h)) (.inr hx)]

private lemma isSignedPseudoForest_sdiff_mem_of_isBalancedCircle {V E : Type*}
    {Γ : SignedBidirectedGraph V E} {B : Set E} (hB : Γ.IsBalancedCircle B) {e : E} (he : e ∈ B) :
    (Γ.restrictEdges (B \ {e})).IsSignedPseudoForest := by
  intro K; let ΓD := Γ.restrictEdges (B \ {e}); let gE : ΓD.compEdges K → E := fun f ↦ f.val.val
  have hgE : Function.Injective gE := Subtype.val_injective.comp Subtype.val_injective
  have hedge := induceComponent_restrictEdges_mapEdgeSpec Γ (B \ {e}) K
  refine component_pseudoForest_of_cases ΓD K (.inl ⟨Graph.isForest_def.mpr fun u p hp ↦ ?_,
    fun f₁ hf₁ _ _ ↦ ?_⟩)
  · have hC := mapEdgeSpec_isCircle Subtype.val_injective hgE hedge
      (Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ _, p, hp, rfl⟩)
    obtain ⟨f, _, hfe⟩ := (show e ∈ gE '' {f | f ∈ p.edges} from
      (hC.eq_of_subset hB.1 (by rintro _ ⟨f, _, rfl⟩; exact f.val.property.1)).symm ▸ he)
    exact f.val.property.2 hfe
  · have hl := hB.1.subset_edgeSet f₁.val.property.1; rw [edgeSet_toLinkGraph, Set.mem_ofPred_eq]
      at hl
    have hfl := (mapEdgeSpec_flags Subtype.val ((ΓD.induceComponent K).edge f₁)).2.2.1
    rw [hedge f₁, hl] at hfl
    exact absurd (hfl.trans (hf₁ : ((ΓD.induceComponent K).edge f₁).isLink = false))
      Bool.noConfusion

private lemma unbalFig_sdiff_props {V E : Type*} {Γ : SignedBidirectedGraph V E} {F : Set E}
    (hF : Γ.IsUnbalancedFigure F) :
    (∀ g ∈ F, ∀ f ∈ F \ {g}, (Γ.edge f).isLink = true) ∧
    (∀ g ∈ F, ∀ B, Γ.toLinkGraph.IsCircle B → ¬ B ⊆ F \ {g}) := by
  rcases hF with hC | ⟨e₀, _, rfl, _⟩ | ⟨e₀, _, rfl, _⟩
  · refine ⟨fun _ _ f hf ↦ ?_, fun g hg B hB hsub ↦ ?_⟩
    · have hl := hC.1.subset_edgeSet hf.1; rwa [edgeSet_toLinkGraph, Set.mem_ofPred_eq] at hl
    · exact (hsub ((hB.eq_of_subset hC.1 (hsub.trans Set.sdiff_subset)) ▸ hg)).2 rfl
  all_goals exact ⟨fun _ hg _ hf ↦ absurd (hf.1.trans hg.symm) hf.2,
    fun _ hg _ hB hsub ↦ by
      obtain ⟨f, hf⟩ := hB.nonempty; exact (hsub hf).2 ((hsub hf).1.trans hg.symm)⟩

private lemma isSignedPseudoForest_component_of_subset_figure_union {V E : Type*}
    {Γ : SignedBidirectedGraph V E} {D F₀ R : Set E}
    (K : (Γ.restrictEdges D).toLinkGraph.ConnectedComponent) (hF₀ : Γ.IsUnbalancedFigure F₀)
    (hsub : (Γ.figureVertexSet F₀ ∩ Γ.figureVertexSet R).Subsingleton)
    (hR_link : ∀ f ∈ R, (Γ.edge f).isLink = true)
    (hR_noCirc : ∀ B, Γ.toLinkGraph.IsCircle B → ¬ B ⊆ R)
    (hK_sub : ∀ e : (Γ.restrictEdges D).compEdges K, e.val.val ∈ F₀ ∪ R) :
    ((Γ.restrictEdges D).induceComponent K).IsSignedTree ∨
      ((Γ.restrictEdges D).induceComponent K).IsHalfedgeTree ∨
      ((Γ.restrictEdges D).induceComponent K).IsLoopTree ∨
      ((Γ.restrictEdges D).induceComponent K).IsSignedPseudoTree := by
  let ΓD := Γ.restrictEdges D; let gE : ΓD.compEdges K → E := fun e ↦ e.val.val
  have hgE : Function.Injective gE := Subtype.val_injective.comp Subtype.val_injective
  have hedge := induceComponent_restrictEdges_mapEdgeSpec Γ D K
  have hB_sub : ∀ {B}, (ΓD.induceComponent K).toLinkGraph.IsCircle B → gE '' B ⊆ F₀ := fun hB ↦ by
    have hBΓ := mapEdgeSpec_isCircle Subtype.val_injective hgE hedge hB
    exact (isCircle_subset_union_of_inter_subsingleton Γ hBΓ
      (by rintro _ ⟨e, _, rfl⟩; exact hK_sub e) hsub).resolve_right (hR_noCirc _ hBΓ)
  have hnl_of : ∀ (e₀ : E), F₀ = {e₀} → (Γ.edge e₀).isLink = false →
      ((ΓD.induceComponent K).IsSignedTree ∨ (ΓD.induceComponent K).IsHalfedgeTree ∨
        (ΓD.induceComponent K).IsLoopTree ∨ (ΓD.induceComponent K).IsSignedPseudoTree) := by
    rintro e₀ rfl he₀
    refine component_pseudoForest_of_cases ΓD K (.inl ⟨Graph.isForest_def.mpr fun u p hp ↦ ?_,
      fun f₁ hf₁ f₂ hf₂ ↦ hgE ?_⟩)
    · have hC := Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ _, p, hp, rfl⟩
      obtain ⟨f, hf⟩ := (mapEdgeSpec_isCircle Subtype.val_injective hgE hedge hC).nonempty
      have hl := (mapEdgeSpec_isCircle Subtype.val_injective hgE hedge hC).subset_edgeSet hf
      rw [edgeSet_toLinkGraph, Set.mem_ofPred_eq, hB_sub hC hf, he₀] at hl; cases hl
    · have hf_nl : ∀ f, ((ΓD.induceComponent K).edge f).isLink = false → gE f = e₀ := fun f hf ↦ by
        have h1 := (mapEdgeSpec_flags Subtype.val ((ΓD.induceComponent K).edge f)).2.2.1
        rw [hedge f] at h1
        exact (hK_sub f).resolve_right fun hR ↦
          Bool.noConfusion ((hR_link _ hR).symm.trans (h1.trans hf))
      exact (hf_nl f₁ hf₁).trans (hf_nl f₂ hf₂).symm
  rcases hF₀ with hC₀ | ⟨e₀, _, rfl, he₀⟩ | ⟨e₀, _, rfl, he₀⟩
  · have noNL : ∀ e : ΓD.compEdges K, ((ΓD.induceComponent K).edge e).isLink = true := fun e ↦ by
      have hfl := (mapEdgeSpec_flags Subtype.val ((ΓD.induceComponent K).edge e)).2.2.1
      rw [← hfl, hedge e]
      exact (hK_sub e).elim (fun h ↦ by
        have hl := hC₀.1.subset_edgeSet h; rwa [edgeSet_toLinkGraph, Set.mem_ofPred_eq] at hl)
        (hR_link _)
    have noH : ¬ (ΓD.induceComponent K).HasHalfedge :=
      fun ⟨e, he⟩ ↦ Bool.noConfusion ((noNL e).symm.trans (isLink_false_of_isHalfedge he))
    have noL : ¬ (ΓD.induceComponent K).HasNegLoop :=
      fun ⟨e, he⟩ ↦ Bool.noConfusion ((noNL e).symm.trans (isLink_false_of_isNegLoop he))
    by_cases hc : ∃ B, (ΓD.induceComponent K).toLinkGraph.IsCircle B
    · obtain ⟨B₀, hB₀⟩ := hc
      have hB_eq : ∀ B, (ΓD.induceComponent K).toLinkGraph.IsCircle B → gE '' B = F₀ := fun B hB ↦
        (mapEdgeSpec_isCircle Subtype.val_injective hgE hedge hB).eq_of_subset hC₀.1 (hB_sub hB)
      exact component_pseudoForest_of_cases ΓD K (.inr ⟨noH, noL, B₀, ⟨hB₀, by
        have := mapEdgeSpec_ncard_negLink hgE hedge B₀; rw [hB_eq B₀ hB₀] at this
        exact this ▸ hC₀.2⟩, fun B' hB' ↦
          Set.image_injective.mpr hgE ((hB_eq B' hB').trans (hB_eq B₀ hB₀).symm)⟩)
    · push Not at hc
      exact component_pseudoForest_of_cases ΓD K (.inl ⟨Graph.isForest_def.mpr fun u p hp ↦ hc _
        (Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ _, p, hp, rfl⟩),
        fun f hf ↦ Bool.noConfusion ((noNL f).symm.trans hf)⟩)
  exacts [hnl_of e₀ rfl (by rw [he₀]; rfl), hnl_of e₀ rfl (by rw [he₀]; rfl)]

private lemma walk_edges_isLink_true {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    ∀ {a b : V} (q : Γ.toLinkGraph.Walk a b) {f : E}, f ∈ q.edges → (Γ.edge f).isLink = true
  | _, _, .nil, _, hf => by simp at hf
  | _, _, .cons e₀ h q', f, hf => by
      simp only [Graph.Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf'
      · rcases (toLinkGraph_isLink Γ f _ _).mp h with (h | h) | (h | h) <;> simp [h]
      · exact walk_edges_isLink_true Γ q' hf'

private lemma figureVertexSet_walk_subset {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    ∀ {a b : V} (q : Γ.toLinkGraph.Walk a b),
      Γ.figureVertexSet {f | f ∈ q.edges} ⊆ {w | w ∈ q.support}
  | _, _, .nil, _, ⟨_, hf, _⟩ => by simp at hf
  | x, _, .cons (y := z) _ h q', w, ⟨f, hf, hfw⟩ => by
    simp only [Set.mem_ofPred_eq, Graph.Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf'
    · rcases (by rcases (toLinkGraph_isLink Γ f x z).mp h with (h1 | h1) | (h1 | h1) <;>
        rw [h1] at hfw <;> simp only [isIncident_posLink, isIncident_negLink] at hfw <;>
        tauto : w = x ∨ w = z) with rfl | rfl <;> [simp; simp [q'.start_mem_support]]
    · rw [Set.mem_ofPred_eq, Graph.Walk.support_cons]
      exact List.mem_cons_of_mem x (figureVertexSet_walk_subset Γ q' ⟨f, hf', hfw⟩)

private lemma subsingleton_inter_fv_walk {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {G : Set E} {a b : V} (q : Γ.toLinkGraph.Walk a b) (hq : q.IsPath)
    (hint : ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ Γ.figureVertexSet G)
    (hb : a ≠ b → b ∉ Γ.figureVertexSet G) :
    (Γ.figureVertexSet G ∩ Γ.figureVertexSet {f | f ∈ q.edges}).Subsingleton := by
  intro z ⟨hzG, hzQ⟩ z' ⟨hzG', hzQ'⟩
  by_cases hnil : q.Nil
  · rcases hzQ with ⟨f, hf, _⟩; simp [Graph.Walk.edges_eq_nil.mpr hnil] at hf
  · have hab : a ≠ b := fun h ↦ hnil (by subst h; exact Graph.Walk.isPath_iff_nil.mp hq)
    have hza : ∀ {w}, w ∈ Γ.figureVertexSet G → w ∈ Γ.figureVertexSet {f | f ∈ q.edges} →
        w = a := fun {w} hwG hwQ ↦ by_contra fun hwa ↦ hb hab
      ((by_contra fun hwb ↦ hint w (figureVertexSet_walk_subset Γ q hwQ) hwa hwb hwG : w = b) ▸ hwG)
    exact (hza hzG hzQ).trans (hza hzG' hzQ').symm

private lemma isSignedPseudoForest_sdiff_mem_of_isHandcuff {V E : Type*}
    {Γ : SignedBidirectedGraph V E} {C : Set E}
    (hC : Γ.IsHandcuff C) {e : E} (he : e ∈ C) :
    (Γ.restrictEdges (C \ {e})).IsSignedPseudoForest := by
  rcases hC with ⟨F₁, F₂, u, v, p, hF₁, hF₂, _, hu, hv, hinter_f, hp, _, hinter_p, rfl⟩
  have hdel : ∀ {G₁ G₂ : Set E} {a b : V} (q : Γ.toLinkGraph.Walk a b),
      Γ.IsUnbalancedFigure G₁ → Γ.IsUnbalancedFigure G₂ → q.IsPath →
      a ∈ Γ.figureVertexSet G₁ → b ∈ Γ.figureVertexSet G₂ →
      (∀ z ∈ Γ.figureVertexSet G₁ ∩ Γ.figureVertexSet G₂, z = a ∧ z = b) →
      (∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ Γ.figureVertexSet G₁ ∪ Γ.figureVertexSet G₂) →
      ∀ {e₀}, e₀ ∈ G₁ →
        (Γ.restrictEdges ((G₁ ∪ G₂ ∪ {f | f ∈ q.edges}) \ {e₀})).IsSignedPseudoForest := by
    intro G₁ G₂ a b q hG₁ hG₂ hq ha hb hab hq_int e₀ he₀ K
    let R := (G₁ \ {e₀}) ∪ {f | f ∈ q.edges}; have hG₁p := unbalFig_sdiff_props hG₁
    have hsub₁q : (Γ.figureVertexSet (G₁ \ {e₀}) ∩
        Γ.figureVertexSet {f | f ∈ q.edges}).Subsingleton := by
      refine (subsingleton_inter_fv_walk Γ q hq
        (fun w hw hwa hwb hw1 ↦ hq_int w hw hwa hwb (.inl hw1))
        fun hba hb1 ↦ hba (hab b ⟨hb1, hb⟩).1.symm).anti ?_
      rintro z ⟨⟨f, hf, hv⟩, hq2⟩
      exact ⟨⟨f, hf.1, hv⟩, hq2⟩
    have hsub₂R : (Γ.figureVertexSet G₂ ∩ Γ.figureVertexSet R).Subsingleton := by
      have hzb : ∀ {w}, w ∈ Γ.figureVertexSet G₂ → w ∈ Γ.figureVertexSet R → w = b := by
        rintro w hw2 ⟨f, hf1 | hfq, hfw⟩
        · exact (hab w ⟨⟨f, hf1.1, hfw⟩, hw2⟩).2
        · exact by_contra fun hwb ↦ hwb (hab w ⟨(by_contra fun hwa ↦
            hq_int w (figureVertexSet_walk_subset Γ q ⟨f, hfq, hfw⟩) hwa hwb
              (.inr hw2) : w = a) ▸ ha, hw2⟩).2
      exact fun z ⟨hz2, hzR⟩ z' ⟨hz2', hzR'⟩ ↦ (hzb hz2 hzR).trans (hzb hz2' hzR').symm
    refine isSignedPseudoForest_component_of_subset_figure_union K hG₂ hsub₂R
      (fun _ hf ↦ hf.elim (hG₁p.1 e₀ he₀ _) (walk_edges_isLink_true Γ q))
      (fun B hB hBR ↦ (isCircle_subset_union_of_inter_subsingleton Γ hB hBR hsub₁q).elim
        (hG₁p.2 e₀ he₀ B hB) (not_isCircle_subset_isPath q hq hB)) ?_
    rintro ⟨⟨f, (hf1 | hf2) | hfq, hne⟩, _⟩
    exacts [.inr (.inl ⟨hf1, hne⟩), .inl hf2, .inr (.inr hfq)]
  rcases he with (he₁ | he₂) | heP
  · exact hdel p hF₁ hF₂ hp hu hv hinter_f hinter_p he₁
  · have hswap : (F₂ ∪ F₁ ∪ {f | f ∈ p.reverse.edges}) \ {e} =
        (F₁ ∪ F₂ ∪ {f | f ∈ p.edges}) \ {e} := by ext f; simp [or_comm, or_assoc]
    exact hswap ▸ hdel p.reverse hF₂ hF₁ ((Graph.Walk.isPath_reverse _).mpr hp) hv hu
      (fun z ⟨hz2, hz1⟩ ↦ (hinter_f z ⟨hz1, hz2⟩).symm) (fun w hw hwv hwu hm ↦ hinter_p w
        (by rwa [Graph.Walk.support_reverse, List.mem_reverse] at hw) hwu hwv (hm.elim .inr .inl))
      he₂
  · have huv : u ≠ v := fun h ↦ by
      subst h; rw [(Graph.Walk.isPath_iff_nil.mp hp).eq_nil] at heP; simp at heP
    have hdisj₁₂ : Disjoint (Γ.figureVertexSet F₁) (Γ.figureVertexSet F₂) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦
        huv ((hinter_f z ⟨hz1, hz2⟩).1.symm.trans (hinter_f z ⟨hz1, hz2⟩).2)
    obtain ⟨x, y, hxy, q₁, q₂, hpeq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp heP
    have hps : p.support = q₁.support ++ q₂.support := by
      rw [hpeq, Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons]
    have hnd := hp.support_nodup; rw [hps, List.nodup_append] at hnd
    have hq₁ : q₁.IsPath := (Graph.Walk.isPath_def _).mpr hnd.1
    have hq₂ : q₂.IsPath := (Graph.Walk.isPath_def _).mpr hnd.2.1
    have hq₁₂ : q₁.support.Disjoint q₂.support := List.disjoint_iff_ne.mpr hnd.2.2
    have hno₁ : ∀ w ∈ q₁.support, w ≠ u → w ∉ Γ.figureVertexSet F₁ ∪ Γ.figureVertexSet F₂ :=
      fun w hw hwu ↦ hinter_p w (hps ▸ List.mem_append.mpr (.inl hw)) hwu
        (fun hwv ↦ hq₁₂ hw (hwv ▸ q₂.end_mem_support))
    have hno₂ : ∀ w ∈ q₂.support, w ≠ v → w ∉ Γ.figureVertexSet F₁ ∪ Γ.figureVertexSet F₂ :=
      fun w hw hwv ↦ hinter_p w (hps ▸ List.mem_append.mpr (.inr hw))
        (fun hwu ↦ hq₁₂ (hwu ▸ q₁.start_mem_support) hw) hwv
    let A₁ := F₁ ∪ {f | f ∈ q₁.edges}; let A₂ := F₂ ∪ {f | f ∈ q₂.edges}
    have hD_sub : (F₁ ∪ F₂ ∪ {f | f ∈ p.edges}) \ {e} ⊆ A₁ ∪ A₂ := fun f ⟨hfC, hfe⟩ ↦ by
      rcases hfC with (hf1 | hf2) | hfp
      exacts [.inl (.inl hf1), .inr (.inl hf2), by
        have hpf : f ∈ (q₁.append (.cons e hxy q₂)).edges := hpeq ▸ hfp
        simp only [Graph.Walk.edges_append, Graph.Walk.edges_cons, List.mem_append,
          List.mem_cons] at hpf
        rcases hpf with h1 | rfl | h2
        exacts [.inl (.inr h1), absurd rfl hfe, .inr (.inr h2)]]
    have hdisj_A : Disjoint (Γ.figureVertexSet A₁) (Γ.figureVertexSet A₂) :=
      Set.disjoint_left.mpr fun w ⟨f₁, hf₁, hw₁⟩ ⟨f₂, hf₂, hw₂⟩ ↦ by
        rcases hf₁ with hf1 | hq1 <;> rcases hf₂ with hf2 | hq2
        · exact Set.disjoint_left.mp hdisj₁₂ ⟨f₁, hf1, hw₁⟩ ⟨f₂, hf2, hw₂⟩
        · exact (by_cases
            (fun h : w = v ↦ Set.disjoint_left.mp hdisj₁₂ ⟨f₁, hf1, hw₁⟩ (h ▸ hv))
            fun h ↦ hno₂ w (figureVertexSet_walk_subset Γ q₂ ⟨f₂, hq2, hw₂⟩) h
              (.inl ⟨f₁, hf1, hw₁⟩))
        · exact (by_cases
            (fun h : w = u ↦ Set.disjoint_left.mp hdisj₁₂ (h ▸ hu) ⟨f₂, hf2, hw₂⟩)
            fun h ↦ hno₁ w (figureVertexSet_walk_subset Γ q₁ ⟨f₁, hq1, hw₁⟩) h
              (.inr ⟨f₂, hf2, hw₂⟩))
        · exact hq₁₂ (figureVertexSet_walk_subset Γ q₁ ⟨f₁, hq1, hw₁⟩)
            (figureVertexSet_walk_subset Γ q₂ ⟨f₂, hq2, hw₂⟩)
    let ΓD := Γ.restrictEdges ((F₁ ∪ F₂ ∪ {f | f ∈ p.edges}) \ {e})
    have hcomp_in : ∀ {B₁ B₂ : Set E}, (F₁ ∪ F₂ ∪ {f | f ∈ p.edges}) \ {e} ⊆ B₁ ∪ B₂ →
        Disjoint (Γ.figureVertexSet B₁) (Γ.figureVertexSet B₂) → ∀ K (v₀ : V),
        v₀ ∈ V(K.val) → v₀ ∉ Γ.figureVertexSet B₂ → ∀ f : ΓD.compEdges K, f.val.val ∈ B₁ :=
      fun hB hdj K v₀ hv₀ hnot f ↦ (hB f.val.property).resolve_right fun h2 ↦ hnot <| by
        have hstay : ∀ {a b : V}, ΓD.toLinkGraph.Walk a b →
            a ∈ Γ.figureVertexSet _ → b ∈ Γ.figureVertexSet _ := fun w ha ↦ by
          induction w with
          | nil => exact ha
          | @cons a c _ g hg _ ih =>
            apply ih; have hgi := isIncident_of_toLinkGraph_isLink Γ
              ((Γ.toLinkGraph_restrictEdges_isLink _ g a c).mp hg)
            exact (hB g.property).elim
              (fun h1 ↦ absurd ⟨g.val, h1, hgi.1⟩ (Set.disjoint_left.mp hdj.symm ha))
              (fun h2 ↦ ⟨g.val, h2, hgi.2⟩)
        obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (K.property.connected.reachable
          ((ΓD.mem_compEdges_iff_incVertex_mem K f.val).mp f.property) hv₀)
        exact hstay (w.mapLe K.property.le) ⟨f.val.val, h2, (Γ.edge f.val.val).incVertex_isIncident⟩
    intro K; obtain ⟨v₀, hv₀⟩ := K.property.nonempty
    have hside : ∀ {G' : Set E} {a' b' : V} (q' : Γ.toLinkGraph.Walk a' b'),
        Γ.IsUnbalancedFigure G' → q'.IsPath →
        (∀ w ∈ q'.support, w ≠ a' → w ∉ Γ.figureVertexSet G') →
        (∀ f : ΓD.compEdges K, f.val.val ∈ G' ∪ {f | f ∈ q'.edges}) →
        ((ΓD.induceComponent K).IsSignedTree ∨ (ΓD.induceComponent K).IsHalfedgeTree ∨
          (ΓD.induceComponent K).IsLoopTree ∨ (ΓD.induceComponent K).IsSignedPseudoTree) :=
      fun {G' a' b'} q' hG' hq' hno' hsub ↦
        isSignedPseudoForest_component_of_subset_figure_union K hG'
          (subsingleton_inter_fv_walk Γ q' hq' (fun w hw ha _ ↦ hno' w hw ha)
            fun hab ↦ hno' b' q'.end_mem_support hab.symm)
          (fun _ hf ↦ walk_edges_isLink_true Γ q' hf)
          (fun _ hB h ↦ not_isCircle_subset_isPath q' hq' hB h) hsub
    by_cases hv₀A : v₀ ∈ Γ.figureVertexSet A₁
    · exact hside q₁ hF₁ hq₁ (fun w hw hwu hw1 ↦ hno₁ w hw hwu (.inl hw1))
        (hcomp_in hD_sub hdisj_A K v₀ hv₀ (Set.disjoint_left.mp hdisj_A hv₀A))
    · have hrevE : ({f | f ∈ q₂.reverse.edges} : Set E) = {f | f ∈ q₂.edges} := by ext; simp
      exact hside q₂.reverse hF₂ ((Graph.Walk.isPath_reverse _).mpr hq₂)
        (fun w hw hwv hw2 ↦ hno₂ w (by rwa [Graph.Walk.support_reverse, List.mem_reverse] at hw)
          hwv (.inr hw2))
        (hcomp_in (hrevE ▸ hD_sub.trans (Set.union_comm _ _).subset)
          (hrevE ▸ hdisj_A.symm) K v₀ hv₀ hv₀A)

private lemma unbalancedFigure_of_not_isBalanced {V E : Type*} {Γ : SignedBidirectedGraph V E}
    (hunbal : ¬ Γ.IsBalanced) : ∃ F : Set E, Γ.IsUnbalancedFigure F := by
  rw [isBalanced_iff_not_exists_isUnbalancedCircle, not_and_or, not_and_or, not_not, not_not]
    at hunbal
  rcases hunbal with ⟨e, he⟩ | ⟨e, he⟩ | hC
  · exact ⟨{e}, isUnbalancedFigure_singleton_of_isLink_false (isLink_false_of_isHalfedge he)⟩
  · exact ⟨{e}, isUnbalancedFigure_singleton_of_isLink_false (isLink_false_of_isNegLoop he)⟩
  · push Not at hC; exact ⟨hC.choose, .inl hC.choose_spec⟩

private lemma exists_isBalancedCircle_or_isHandcuff_of_not_isSignedPseudoForest {V E : Type*}
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] {F : Set E}
    (hnot : ¬ (Γ.restrictEdges F).IsSignedPseudoForest) :
    ∃ C ⊆ F, Γ.IsBalancedCircle C ∨ Γ.IsHandcuff C := by
  classical
  let ΓF := Γ.restrictEdges F; rw [isSignedPseudoForest_def] at hnot; push Not at hnot
  obtain ⟨K, hnotT, hnotH, hnotL, hnotP⟩ := hnot
  let ΓK := ΓF.induceComponent K; have hconn := ΓF.induceComponent_toLinkGraph_connected K
  let gE : ΓF.compEdges K → E := fun e ↦ e.val.val
  have hgE : Function.Injective gE := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hedge := induceComponent_restrictEdges_mapEdgeSpec Γ F K
  have sub_nl : ∀ (e₁ : ΓF.compEdges K) {S : Set (ΓF.compEdges K)}, (ΓK.edge e₁).isLink = false →
      (ΓK.figureVertexSet {e₁} ∩ ΓK.figureVertexSet S).Subsingleton :=
    fun e₁ S he₁ z hz z' hz' ↦ by
      obtain ⟨a, ha, hza⟩ := hz.1; obtain ⟨b, hb, hza'⟩ := hz'.1
      rw [Set.mem_singleton_iff.mp ha] at hza; rw [Set.mem_singleton_iff.mp hb] at hza'
      cases h : ΓK.edge e₁ <;> rw [h] at he₁ hza hza'
      exacts [Bool.noConfusion he₁, Bool.noConfusion he₁, hza.trans hza'.symm, hza.trans hza'.symm]
  have mkHan : ∀ {F₁ F₂ : Set (ΓF.compEdges K)} {a b}, ΓK.IsUnbalancedFigure F₁ →
      ΓK.IsUnbalancedFigure F₂ → Disjoint F₁ F₂ →
      (ΓK.figureVertexSet F₁ ∩ ΓK.figureVertexSet F₂).Subsingleton →
      a ∈ ΓK.figureVertexSet F₁ → b ∈ ΓK.figureVertexSet F₂ →
      ∃ C ⊆ F, Γ.IsBalancedCircle C ∨ Γ.IsHandcuff C := fun h1 h2 hdj hsb ha hb ↦ by
    obtain ⟨_, _, _, hp⟩ := exists_isHandcuff_of_two_unbalancedFigures ΓK h1 h2 hdj hsb ha hb
      (hconn.reachable (Set.mem_univ _) (Set.mem_univ _))
    exact ⟨gE '' _, by rintro _ ⟨e, _, rfl⟩; exact e.val.property,
      .inr (mapEdgeSpec_isHandcuff Subtype.val_injective hgE hedge hp)⟩
  by_cases hbalB : ∃ B : Set (ΓF.compEdges K), ΓK.IsBalancedCircle B
  · obtain ⟨B, hB⟩ := hbalB
    exact ⟨gE '' B, by rintro _ ⟨e, _, rfl⟩; exact e.val.property,
      .inl (mapEdgeSpec_isBalancedCircle Subtype.val_injective hgE hedge hB)⟩
  push Not at hbalB
  by_cases hfor : ΓK.toLinkGraph.IsForest
  · have hnot_sub : ¬ {e : ΓF.compEdges K | (ΓK.edge e).isLink = false}.Subsingleton :=
      fun hs ↦ by
        rcases component_pseudoForest_of_cases ΓF K (.inl ⟨hfor, hs⟩) with h | h | h | h
        exacts [hnotT h, hnotH h, hnotL h, hnotP h]
    simp only [Set.Subsingleton, Set.mem_ofPred_eq, not_forall] at hnot_sub
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := hnot_sub
    exact mkHan (isUnbalancedFigure_singleton_of_isLink_false he₁)
      (isUnbalancedFigure_singleton_of_isLink_false he₂) (Set.disjoint_singleton.mpr hne)
      (sub_nl e₁ he₁) ⟨e₁, rfl, (ΓK.edge e₁).incVertex_isIncident⟩
      ⟨e₂, rfl, (ΓK.edge e₂).incVertex_isIncident⟩
  rw [Graph.isForest_def] at hfor; push Not at hfor; obtain ⟨u, p, hp⟩ := hfor
  let C₁ := {e | e ∈ p.edges}
  have hC₁ : ΓK.toLinkGraph.IsCircle C₁ :=
    Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ _, p, hp, rfl⟩
  have unbal : ∀ C, ΓK.toLinkGraph.IsCircle C → ΓK.IsUnbalancedCircle C := fun C hC ↦
    (isUnbalancedCircle_iff_not_isBalancedCircle ΓK C).mpr ⟨hC, hbalB C⟩
  obtain ⟨e₁, he₁C₁⟩ := hC₁.nonempty
  have hv₁ : (ΓK.edge e₁).incVertex ∈ ΓK.figureVertexSet C₁ :=
    ⟨e₁, he₁C₁, (ΓK.edge e₁).incVertex_isIncident⟩
  by_cases hnl : ΓK.HasHalfedge ∨ ΓK.HasNegLoop
  · obtain ⟨e₀, he₀⟩ : ∃ e₀, (ΓK.edge e₀).isLink = false := hnl.elim
      (fun ⟨e₀, h0⟩ ↦ ⟨e₀, isLink_false_of_isHalfedge h0⟩)
      (fun ⟨e₀, h0⟩ ↦ ⟨e₀, isLink_false_of_isNegLoop h0⟩)
    have he₀_not : e₀ ∉ C₁ := fun hm ↦ by
      have hl := hC₁.subset_edgeSet hm; rw [edgeSet_toLinkGraph, Set.mem_ofPred_eq, he₀] at hl
      cases hl
    exact mkHan (isUnbalancedFigure_singleton_of_isLink_false he₀) (.inl (unbal C₁ hC₁))
      (Set.disjoint_singleton_left.mpr he₀_not) (sub_nl e₀ he₀)
      ⟨e₀, rfl, (ΓK.edge e₀).incVertex_isIncident⟩ hv₁
  rw [not_or] at hnl
  have hnotU : ¬ ∀ C', ΓK.toLinkGraph.IsCircle C' → C' = C₁ := fun hu ↦ by
    rcases component_pseudoForest_of_cases ΓF K
        (.inr ⟨hnl.1, hnl.2, C₁, unbal C₁ hC₁, hu⟩) with h | h | h | h
    exacts [hnotT h, hnotH h, hnotL h, hnotP h]
  push Not at hnotU; obtain ⟨C₂, hC₂, hneC⟩ := hnotU
  obtain ⟨e₂, he₂C₂, he₂C₁⟩ : ∃ e₂ ∈ C₂, e₂ ∉ C₁ :=
    Set.not_subset.mp fun hsub ↦ hneC (hC₂.eq_of_subset hC₁ hsub)
  have hsub_circ :
      (ΓK.toLinkGraph.circleVertexSet C₁ ∩ ΓK.toLinkGraph.circleVertexSet C₂).Subsingleton :=
    fun z₁ hz₁ z₂ hz₂ ↦ by_contra fun hne ↦ hbalB _
      (exists_isBalancedCircle_of_two_isCircle_nontrivial_inter ΓK (unbal C₁ hC₁) hC₂ he₂C₂ he₂C₁
        ⟨z₁, hz₁, z₂, hz₂, hne⟩).choose_spec.2.2
  have hsub_fig : (ΓK.figureVertexSet C₁ ∩ ΓK.figureVertexSet C₂).Subsingleton := by
    rwa [figureVertexSet_circle_eq ΓK hC₁, figureVertexSet_circle_eq ΓK hC₂]
  have hdisj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun f hf1 hf2 ↦ by
    obtain ⟨x, y, hxy⟩ := ΓK.toLinkGraph.exists_isLink_of_mem_edgeSet (hC₁.subset_edgeSet hf1)
    have := ΓK.toLinkGraph_loopless; have hi := isIncident_of_toLinkGraph_isLink ΓK hxy
    exact hxy.ne (hsub_fig ⟨⟨f, hf1, hi.1⟩, ⟨f, hf2, hi.1⟩⟩ ⟨⟨f, hf1, hi.2⟩, ⟨f, hf2, hi.2⟩⟩)
  exact mkHan (.inl (unbal C₁ hC₁)) (.inl (unbal C₂ hC₂)) hdisj hsub_fig hv₁
    ⟨e₂, he₂C₂, (ΓK.edge e₂).incVertex_isIncident⟩

private lemma linearIndependent_of_isSignedPseudoForest_fin {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) {F : Set E}
    (hPF : (Γ.restrictEdges F).IsSignedPseudoForest) (s : Finset F) :
    LinearIndependent ℚ (fun e : s ↦ fun v : V ↦ (Γ.incidenceCol τ e.val.val v : ℚ)) ∧
      LinearIndependent ℝ (fun e : s ↦ fun v : V ↦ (Γ.incidenceCol τ e.val.val v : ℝ)) := by
  classical
  let s₀ : Finset E := s.image Subtype.val
  have hli := linearIndependent_of_isSignedPseudoForest_finset Γ τ s₀
    ((by simp [s₀] : (s₀ : Set E) = Subtype.val '' (s : Set F)) ▸
      isSignedPseudoForest_restrictEdges_mono (Subtype.coe_image_subset F s) hPF)
  let f : s → s₀ := fun x ↦ ⟨x.val.val, Finset.mem_image_of_mem _ x.property⟩
  have hf : Injective f :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : s₀ → E) h))
  exact ⟨hli.1.comp f hf, hli.2.comp f hf⟩

end Helpers

/-! ### 2. Independence, Bases, and Dependence -/

section IndependenceAndBases

variable {V E : Type*} [DecidableEq V]

/-- **Independence Theorem**: a subset `F : Set E` is independent in `Γ.signedMatroid` if and
only if the edge-restricted graph `Γ.restrictEdges F` is a signed pseudo-forest. -/
theorem signedMatroid_indep_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (F : Set E) :
    Γ.signedMatroid.Indep F ↔ (Γ.restrictEdges F).IsSignedPseudoForest := by
  refine ⟨fun hind ↦ by_contra fun hnot ↦ ?_,
    fun hPF ↦ (signedMatroid_indep_eq Γ F).mpr
      (linearIndependent_iff_linearIndepOn_finset.mpr fun s ↦
        (linearIndependent_of_isSignedPseudoForest_fin Γ (fun _ ↦ true) hPF s).1)⟩
  rw [signedMatroid_indep_eq] at hind
  obtain ⟨C, hCF, hC⟩ := exists_isBalancedCircle_or_isHandcuff_of_not_isSignedPseudoForest Γ hnot
  have hliC := hind.comp (fun x : C ↦ (⟨x.val, hCF x.property⟩ : F))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F → E) h)
  exact hC.elim (fun hB ↦ not_linearIndependent_of_isBalancedCircle Γ (fun _ ↦ true) hB hliC)
    (fun hH ↦ not_linearIndependent_of_isHandcuff Γ (fun _ ↦ true) hH hliC)

/-- Independence in `Γ.biasMatroid τ` agrees with signed pseudo-forests for every `τ`. -/
theorem biasMatroid_indep_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (F : Set E) :
    (Γ.biasMatroid τ).Indep F ↔ (Γ.restrictEdges F).IsSignedPseudoForest := by
  rw [biasMatroid_eq_signedMatroid]; exact Γ.signedMatroid_indep_iff F

/-- Linear independence over `ℚ` of incidence columns on `F` characterizes signed
pseudo-forests. -/
theorem linearIndependent_incidenceCol_rat_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (F : Set E) :
    LinearIndependent ℚ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) ↔
      (Γ.restrictEdges F).IsSignedPseudoForest := by
  rw [← Γ.biasMatroid_indep_iff τ F, biasMatroid_indep_eq]

/-- Linear independence over `ℝ` of incidence columns on `F` agrees with independence in
`Γ.signedMatroid`, equivalently `(Γ.restrictEdges F).IsSignedPseudoForest`. -/
theorem linearIndependent_incidenceCol_real_iff (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (F : Set E) :
    LinearIndependent ℝ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℝ)) ↔
      (Γ.restrictEdges F).IsSignedPseudoForest := by
  refine ⟨fun hR ↦ (Γ.linearIndependent_incidenceCol_rat_iff τ F).mp ?_,
    fun hPF ↦ linearIndependent_iff_linearIndepOn_finset.mpr fun s ↦
      (linearIndependent_of_isSignedPseudoForest_fin Γ τ hPF s).2⟩
  rw [linearIndependent_iff'] at hR ⊢; intro s g hsum i hi
  have hsumR : ∑ j ∈ s, (g j : ℝ) • (fun v : V ↦ (Γ.incidenceCol τ j.val v : ℝ)) = 0 := by
    ext v; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (Rat.cast (K := ℝ)) (congrFun hsum v)
  exact Rat.cast_injective ((hR s (fun j ↦ (g j : ℝ)) hsumR i hi).trans Rat.cast_zero.symm)

/-- **Base Characterization**: `B : Set E` is a base of `Γ.signedMatroid` if and only if `B` is
an inclusion-maximal edge subset inducing a signed pseudo-forest. -/
theorem signedMatroid_isBase_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (B : Set E) :
    Γ.signedMatroid.IsBase B ↔
      Maximal (fun F : Set E ↦ (Γ.restrictEdges F).IsSignedPseudoForest) B := by
  rw [Matroid.isBase_iff_maximal_indep]; simp only [Maximal, Γ.signedMatroid_indep_iff]

/-- Base characterization for `Γ.biasMatroid τ`. -/
theorem biasMatroid_isBase_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (B : Set E) :
    (Γ.biasMatroid τ).IsBase B ↔
      Maximal (fun F : Set E ↦ (Γ.restrictEdges F).IsSignedPseudoForest) B := by
  rw [biasMatroid_eq_signedMatroid]; exact Γ.signedMatroid_isBase_iff B

/-- **Dependence Characterization**: `D : Set E` is dependent in `Γ.signedMatroid` if and only if
`Γ.restrictEdges D` is not a signed pseudo-forest. -/
theorem signedMatroid_dep_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (D : Set E) :
    Γ.signedMatroid.Dep D ↔ ¬ (Γ.restrictEdges D).IsSignedPseudoForest := by
  rw [Matroid.dep_iff, Γ.signedMatroid_indep_iff]; exact and_iff_left (Set.subset_univ D)

/-- Dependence characterization for `Γ.biasMatroid τ`. -/
theorem biasMatroid_dep_iff (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (D : Set E) :
    (Γ.biasMatroid τ).Dep D ↔ ¬ (Γ.restrictEdges D).IsSignedPseudoForest := by
  rw [biasMatroid_eq_signedMatroid]; exact Γ.signedMatroid_dep_iff D

end IndependenceAndBases

/-! ### 3. Circuits, Balanced Circles, and Handcuffs -/

section CircuitsAndHandcuffs

variable {V E : Type*}

/-- **Matroid Circuits = Signed Circuits**: the circuits of `Γ.signedMatroid` coincide with
`Γ.IsSignedCircuit`. -/
theorem signedMatroid_isCircuit_iff [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (C : Set E) :
    Γ.signedMatroid.IsCircuit C ↔ Γ.IsSignedCircuit C := by
  rw [isSignedCircuit_def, Matroid.isCircuit_iff_minimal_not_indep (Set.subset_univ C)]
  simp only [Γ.signedMatroid_indep_iff]

/-- Circuit characterization for `Γ.biasMatroid τ`. -/
theorem biasMatroid_isCircuit_iff [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (C : Set E) :
    (Γ.biasMatroid τ).IsCircuit C ↔ Γ.IsSignedCircuit C := by
  rw [biasMatroid_eq_signedMatroid]; exact Γ.signedMatroid_isCircuit_iff C

/-- **Circuit Dichotomy**: `C : Set E` is a signed circuit of `Γ` if and only if `C` is either
a balanced circle or a (tight or loose) handcuff of `Γ`. -/
theorem isSignedCircuit_iff_isBalancedCircle_or_isHandcuff
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (C : Set E) :
    Γ.IsSignedCircuit C ↔ Γ.IsBalancedCircle C ∨ Γ.IsHandcuff C := by
  let _ : DecidableEq V := Classical.decEq V
  have hnot_of : ∀ {B}, Γ.IsBalancedCircle B ∨ Γ.IsHandcuff B →
      ¬ (Γ.restrictEdges B).IsSignedPseudoForest := fun {B} hB hPF ↦
    let hli := (Γ.linearIndependent_incidenceCol_rat_iff (fun _ ↦ true) B).mpr hPF
    hB.elim (fun h ↦ not_linearIndependent_of_isBalancedCircle Γ (fun _ ↦ true) h hli)
      (fun h ↦ not_linearIndependent_of_isHandcuff Γ (fun _ ↦ true) h hli)
  rw [isSignedCircuit_def]
  refine ⟨fun ⟨hnot, hmin⟩ ↦ ?_, fun hC ↦ ⟨hnot_of hC, fun D hnotD hDC ↦ by_contra fun hns ↦ ?_⟩⟩
  · obtain ⟨B, hBC, hB⟩ :=
      exists_isBalancedCircle_or_isHandcuff_of_not_isSignedPseudoForest Γ hnot
    exact (Set.Subset.antisymm (hmin (hnot_of hB) hBC) hBC) ▸ hB
  · obtain ⟨e, heC, heD⟩ := Set.not_subset.mp hns
    exact hnotD (isSignedPseudoForest_restrictEdges_mono (Set.subset_sdiff_singleton hDC heD)
      (hC.elim (fun h ↦ isSignedPseudoForest_sdiff_mem_of_isBalancedCircle h heC)
        (fun h ↦ isSignedPseudoForest_sdiff_mem_of_isHandcuff h heC)))

/-- A set `D : Set E` is dependent in `Γ.signedMatroid` if and only if it contains a signed
circuit. -/
theorem signedMatroid_dep_iff_exists_isSignedCircuit [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (D : Set E) :
    Γ.signedMatroid.Dep D ↔ ∃ C ⊆ D, Γ.IsSignedCircuit C := by
  rw [Matroid.dep_iff_superset_isCircuit (Set.subset_univ D)]
  simp only [Γ.signedMatroid_isCircuit_iff]

end CircuitsAndHandcuffs

end SignedBidirectedGraph

end SignedGraph
