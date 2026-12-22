/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.HeppBound
public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Union

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Hepp Bound Factorization Across Vertex-Subsingleton Unions

This module proves additivity of component counts, cyclomatic numbers, and superficial degree
`Graph.heppOmega` across edge-disjoint multigraph unions meeting in at most one vertex, together
with multiplicative factorization of `Graph.heppBound`, invariance under adding isolated vertices,
and invariance for spanning-edge subgraphs.

## References

* Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi, *Tropical QFT and the
  sine-Gordon model*, arXiv:2610.12653 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

universe u v

namespace Graph

section Factorization

variable {α : Type u} {β : Type v}

private theorem isClosedSubgraph_left_of_disjoint {G₁ G₂ : Graph α β} (h : G₁.Compatible G₂)
    (hV : Disjoint V(G₁) V(G₂)) : G₁ ≤c h.union := by
  refine IsClosedSubgraph.mk' h.left_le_union fun e x ⟨y, hxy⟩ hx ↦ ?_
  rw [h.union_isLink] at hxy
  rcases hxy with h₁ | h₂
  · exact h₁.edge_mem
  · exact (hV.le_bot ⟨hx, h₂.left_mem⟩).elim

private theorem reachable_of_isClosedSubgraph {H G : Graph α β} (hHG : H ≤c G) {x y : α}
    (hx : x ∈ V(H)) (hxy : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hxy; clear hxy
  induction p with
  | nil => exact Reachable.refl hx
  | @cons a b c e h p ih =>
    have hHab : H.IsLink e a b := (hHG.isLink_congr hx).mpr h
    exact hHab.reachable.trans (ih hHab.right_mem)

private noncomputable def liftComponent {H G : Graph α β} (hHG : H ≤ G) :
    H.toSimpleGraph.ConnectedComponent → G.toSimpleGraph.ConnectedComponent :=
  SimpleGraph.ConnectedComponent.lift
    (fun x ↦ G.toSimpleGraph.connectedComponentMk ⟨x.val, hHG.vertexSet_mono x.property⟩)
    fun _ _ p _ ↦ toSimpleGraph_connectedComponentMk_eq_iff.mpr
      ((toSimpleGraph_connectedComponentMk_eq_iff.mp
        (SimpleGraph.ConnectedComponent.sound ⟨p⟩)).mono hHG)

/-- Component count is additive for compatible finite-component multigraphs with disjoint vertex
sets. -/
theorem Compatible.componentCount_union_of_disjoint {G₁ G₂ : Graph α β} (h : G₁.Compatible G₂)
    [Finite G₁.ConnectedComponent] [Finite G₂.ConnectedComponent] (hV : Disjoint V(G₁) V(G₂)) :
    h.union.componentCount = G₁.componentCount + G₂.componentCount := by
  have hc₁ : G₁ ≤c h.union := isClosedSubgraph_left_of_disjoint h hV
  have hc₂ : G₂ ≤c h.union := by
    have := isClosedSubgraph_left_of_disjoint h.symm hV.symm; rwa [← h.union_comm] at this
  let ψ : G₁.toSimpleGraph.ConnectedComponent ⊕ G₂.toSimpleGraph.ConnectedComponent →
      h.union.toSimpleGraph.ConnectedComponent :=
    Sum.elim (liftComponent h.left_le_union) (liftComponent h.right_le_union)
  have hbij : Function.Bijective ψ := by
    refine ⟨fun a b hab ↦ ?_, fun C ↦ ?_⟩
    · rcases a with C | C <;> rcases b with D | D <;>
        induction C using SimpleGraph.ConnectedComponent.ind with | h x => ?_ <;>
        induction D using SimpleGraph.ConnectedComponent.ind with | h y => ?_ <;>
        simp only [ψ, Sum.elim_inl, Sum.elim_inr, liftComponent,
          SimpleGraph.ConnectedComponent.lift_mk] at hab <;>
        have hr := toSimpleGraph_connectedComponentMk_eq_iff.mp hab
      · exact congrArg Sum.inl
          (toSimpleGraph_connectedComponentMk_eq_iff.mpr
              (reachable_of_isClosedSubgraph hc₁ x.property hr))
      · exact (hV.le_bot ⟨hc₁.mem_vertexSet_of_reachable x.property hr, y.property⟩).elim
      · exact (hV.le_bot ⟨y.property, hc₂.mem_vertexSet_of_reachable x.property hr⟩).elim
      · exact congrArg Sum.inr
          (toSimpleGraph_connectedComponentMk_eq_iff.mpr
              (reachable_of_isClosedSubgraph hc₂ x.property hr))
    · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
      rcases h.vertexSet_union.subset z.property with hz₁ | hz₂
      · exact ⟨Sum.inl (G₁.toSimpleGraph.connectedComponentMk ⟨z.val, hz₁⟩),
          by simp [ψ, liftComponent]⟩
      · exact ⟨Sum.inr (G₂.toSimpleGraph.connectedComponentMk ⟨z.val, hz₂⟩),
          by simp [ψ, liftComponent]⟩
  have : Finite G₁.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ G₁.connectedComponentEquiv
  have : Finite G₂.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ G₂.connectedComponentEquiv
  have : Finite h.union.toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ (Equiv.ofBijective ψ hbij)
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph,
    componentCount_eq_natCard_toSimpleGraph, ← Nat.card_sum,
    Nat.card_congr (Equiv.ofBijective ψ hbij)]

private theorem union_reachable_from_inter_iff {G₁ G₂ : Graph α β} (h : G₁.Compatible G₂)
    {v₀ : α} (hv₀₁ : v₀ ∈ V(G₁)) (hinter : V(G₁) ∩ V(G₂) = {v₀}) {z : α} :
    h.union.Reachable v₀ z ↔
      (z ∈ V(G₁) ∧ G₁.Reachable v₀ z) ∨ (z ∈ V(G₂) ∧ G₂.Reachable v₀ z) := by
  refine ⟨fun hr ↦ ?_, fun hlr ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
    suffices hstep : ∀ {x y : α} (q : h.union.Walk x y),
        ((x ∈ V(G₁) ∧ G₁.Reachable v₀ x) ∨ (x ∈ V(G₂) ∧ G₂.Reachable v₀ x)) →
          (y ∈ V(G₁) ∧ G₁.Reachable v₀ y) ∨ (y ∈ V(G₂) ∧ G₂.Reachable v₀ y) from
      hstep p (Or.inl ⟨hv₀₁, Reachable.refl hv₀₁⟩)
    intro x y q hxq
    induction q with
    | nil => exact hxq
    | @cons u _ _ _ huw q' ihq =>
      rw [h.union_isLink] at huw; apply ihq
      rcases huw with h₁ | h₂
      · rcases hxq with ⟨_, hrx⟩ | ⟨hx₂, _⟩
        · exact Or.inl ⟨h₁.right_mem, hrx.trans h₁.reachable⟩
        · rw [show u = v₀ from hinter.subset ⟨h₁.left_mem, hx₂⟩] at h₁
          exact Or.inl ⟨h₁.right_mem, h₁.reachable⟩
      · rcases hxq with ⟨hx₁, _⟩ | ⟨_, hrx⟩
        · rw [show u = v₀ from hinter.subset ⟨hx₁, h₂.left_mem⟩] at h₂
          exact Or.inr ⟨h₂.right_mem, h₂.reachable⟩
        · exact Or.inr ⟨h₂.right_mem, hrx.trans h₂.reachable⟩
  · rcases hlr with ⟨_, h₁⟩ | ⟨_, h₂⟩
    · exact h₁.mono h.left_le_union
    · exact h₂.mono h.right_le_union

private theorem union_reachable_not_inter_left {G₁ G₂ : Graph α β} (h : G₁.Compatible G₂)
    {v₀ : α} (hinter : V(G₁) ∩ V(G₂) = {v₀}) {x z : α}
    (hx₁ : x ∈ V(G₁)) (hnr : ¬ G₁.Reachable v₀ x) (hxz : h.union.Reachable x z) :
    z ∈ V(G₁) ∧ G₁.Reachable x z := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hxz
  suffices hstep : ∀ {a b : α} (q : h.union.Walk a b),
      (a ∈ V(G₁) ∧ ¬ G₁.Reachable v₀ a) → b ∈ V(G₁) ∧ G₁.Reachable a b from
    hstep p ⟨hx₁, hnr⟩
  intro a b q ha
  induction q with
  | nil => exact ⟨ha.1, Reachable.refl ha.1⟩
  | @cons u _ _ _ huw q' ih =>
    rw [h.union_isLink] at huw
    rcases huw with h₁ | h₂
    · obtain ⟨hz₁, hwz⟩ := ih ⟨h₁.right_mem, fun hrw ↦ ha.2 (hrw.trans h₁.reachable.symm)⟩
      exact ⟨hz₁, h₁.reachable.trans hwz⟩
    · have hu_inter : u ∈ V(G₁) ∩ V(G₂) := ⟨ha.1, h₂.left_mem⟩
      rw [hinter, Set.mem_singleton_iff] at hu_inter
      exact (ha.2 (hu_inter ▸ Reachable.refl ha.1)).elim

private theorem union_inter_disj_not_reachable {G₁ G₂ : Graph α β} (h : G₁.Compatible G₂)
    {v₀ : α} (hv₀₂ : v₀ ∈ V(G₂)) (hinter : V(G₁) ∩ V(G₂) = {v₀}) {x y : α}
    (hx : x ∈ V(G₁)) (hy : y ∈ V(G₂)) (hnr₁ : ¬ G₁.Reachable v₀ x)
    (hnr₂ : ¬ G₂.Reachable v₀ y) : ¬ h.union.Reachable x y := fun hxy ↦ by
  have hyi : y ∈ V(G₁) ∩ V(G₂) := ⟨(union_reachable_not_inter_left h hinter hx hnr₁ hxy).1, hy⟩
  rw [hinter, Set.mem_singleton_iff] at hyi; exact hnr₂ (hyi.symm ▸ Reachable.refl hv₀₂)

/-- When compatible finite-component multigraphs share a single vertex `v₀`, their union has
`G₁.componentCount + G₂.componentCount - 1` connected components. -/
theorem Compatible.componentCount_union_of_inter_eq_singleton {G₁ G₂ : Graph α β}
    (h : G₁.Compatible G₂) [Finite G₁.ConnectedComponent] [Finite G₂.ConnectedComponent]
    [Finite h.union.ConnectedComponent] {v₀ : α} (hv₀₁ : v₀ ∈ V(G₁)) (hv₀₂ : v₀ ∈ V(G₂))
    (hinter : V(G₁) ∩ V(G₂) = {v₀}) :
    h.union.componentCount + 1 = G₁.componentCount + G₂.componentCount := by
  classical
  let A₁ := G₁.toSimpleGraph.connectedComponentMk ⟨v₀, hv₀₁⟩
  let A₂ := G₂.toSimpleGraph.connectedComponentMk ⟨v₀, hv₀₂⟩
  let A := h.union.toSimpleGraph.connectedComponentMk ⟨v₀, h.left_le_union.vertexSet_mono hv₀₁⟩
  let mapL := liftComponent h.left_le_union; let mapR := liftComponent h.right_le_union
  have hL_ne : ∀ C₁ ≠ A₁, mapL C₁ ≠ A := fun C₁ hne heq ↦ by
    induction C₁ using SimpleGraph.ConnectedComponent.ind with | h x => ?_
    simp only [mapL, liftComponent, SimpleGraph.ConnectedComponent.lift_mk, A] at heq
    rcases (union_reachable_from_inter_iff h hv₀₁ hinter).mp
        (toSimpleGraph_connectedComponentMk_eq_iff.mp heq).symm with ⟨_, h₁⟩ | ⟨hx₂, _⟩
    · exact hne (toSimpleGraph_connectedComponentMk_eq_iff.mpr h₁.symm)
    · have hx0 : x = ⟨v₀, hv₀₁⟩ := Subtype.ext (hinter.subset ⟨x.property, hx₂⟩)
      rw [hx0] at hne; exact hne (Eq.refl _)
  have hR_ne : ∀ C₂ ≠ A₂, mapR C₂ ≠ A := fun C₂ hne heq ↦ by
    induction C₂ using SimpleGraph.ConnectedComponent.ind with | h x => ?_
    simp only [mapR, liftComponent, SimpleGraph.ConnectedComponent.lift_mk, A] at heq
    rcases (union_reachable_from_inter_iff h hv₀₁ hinter).mp
        (toSimpleGraph_connectedComponentMk_eq_iff.mp heq).symm with ⟨hx₁, _⟩ | ⟨_, h₂⟩
    · have hx0 : x = ⟨v₀, hv₀₂⟩ := Subtype.ext (hinter.subset ⟨hx₁, x.property⟩)
      rw [hx0] at hne; exact hne (Eq.refl _)
    · exact hne (toSimpleGraph_connectedComponentMk_eq_iff.mpr h₂.symm)
  let ψ : {C₁ // C₁ ≠ A₁} ⊕ {C₂ // C₂ ≠ A₂} → {C // C ≠ A} := Sum.elim
    (fun ⟨C₁, hne⟩ ↦ ⟨mapL C₁, hL_ne C₁ hne⟩) (fun ⟨C₂, hne⟩ ↦ ⟨mapR C₂, hR_ne C₂ hne⟩)
  have hbij : Function.Bijective ψ := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨C, hne⟩ ↦ ?_⟩
    · have hval : (ψ a).val = (ψ b).val := congrArg Subtype.val hab
      rcases a with ⟨C, hC⟩ | ⟨C, hC⟩ <;> rcases b with ⟨D, hD⟩ | ⟨D, hD⟩ <;>
        induction C using SimpleGraph.ConnectedComponent.ind with | h x => ?_ <;>
        induction D using SimpleGraph.ConnectedComponent.ind with | h y => ?_ <;>
        simp only [ψ, Sum.elim_inl, Sum.elim_inr, mapL, mapR, liftComponent,
          SimpleGraph.ConnectedComponent.lift_mk] at hval
      · have hnr := fun hr ↦ hC (toSimpleGraph_connectedComponentMk_eq_iff.mpr (Reachable.symm hr))
        exact congrArg Sum.inl (Subtype.ext (toSimpleGraph_connectedComponentMk_eq_iff.mpr
          (union_reachable_not_inter_left h hinter x.property hnr
            (toSimpleGraph_connectedComponentMk_eq_iff.mp hval)).2))
      · exact (union_inter_disj_not_reachable h hv₀₂ hinter x.property y.property
          (fun hr ↦ hC (toSimpleGraph_connectedComponentMk_eq_iff.mpr hr.symm))
          (fun hr ↦ hD (toSimpleGraph_connectedComponentMk_eq_iff.mpr hr.symm))
          (toSimpleGraph_connectedComponentMk_eq_iff.mp hval)).elim
      · exact (union_inter_disj_not_reachable h hv₀₂ hinter y.property x.property
          (fun hr ↦ hD (toSimpleGraph_connectedComponentMk_eq_iff.mpr hr.symm))
          (fun hr ↦ hC (toSimpleGraph_connectedComponentMk_eq_iff.mpr hr.symm))
          (toSimpleGraph_connectedComponentMk_eq_iff.mp hval.symm)).elim
      · have hnr := fun hr ↦ hC (toSimpleGraph_connectedComponentMk_eq_iff.mpr (Reachable.symm hr))
        have hu : h.symm.union.Reachable x.val y.val := by
          rw [← h.union_comm]; exact toSimpleGraph_connectedComponentMk_eq_iff.mp hval
        exact congrArg Sum.inr (Subtype.ext (toSimpleGraph_connectedComponentMk_eq_iff.mpr
          (union_reachable_not_inter_left h.symm (by rwa [Set.inter_comm]) x.property hnr hu).2))
    · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
      rcases h.vertexSet_union.subset z.property with hz₁ | hz₂
      · refine ⟨Sum.inl ⟨G₁.toSimpleGraph.connectedComponentMk ⟨z.val, hz₁⟩, fun heq ↦ hne ?_⟩,
          Subtype.ext (by simp [ψ, mapL, liftComponent])⟩
        exact toSimpleGraph_connectedComponentMk_eq_iff.mpr
          ((toSimpleGraph_connectedComponentMk_eq_iff.mp heq).mono h.left_le_union)
      · refine ⟨Sum.inr ⟨G₂.toSimpleGraph.connectedComponentMk ⟨z.val, hz₂⟩, fun heq ↦ hne ?_⟩,
          Subtype.ext (by simp [ψ, mapR, liftComponent])⟩
        exact toSimpleGraph_connectedComponentMk_eq_iff.mpr
          ((toSimpleGraph_connectedComponentMk_eq_iff.mp heq).mono h.right_le_union)
  have : Finite G₁.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ G₁.connectedComponentEquiv
  have : Finite G₂.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ G₂.connectedComponentEquiv
  have : Finite h.union.toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ h.union.connectedComponentEquiv
  have hcnt : ∀ {W : Graph α β} [Finite W.toSimpleGraph.ConnectedComponent]
      (B : W.toSimpleGraph.ConnectedComponent), W.componentCount = Nat.card {C // C ≠ B} + 1 :=
    fun B ↦ by rw [componentCount_eq_natCard_toSimpleGraph,
      ← Nat.card_congr (Equiv.optionSubtypeNe B), Finite.card_option]
  have := hcnt A₁; have := hcnt A₂; have := hcnt A
  have : Nat.card {C₁ // C₁ ≠ A₁} + Nat.card {C₂ // C₂ ≠ A₂} = Nat.card {C // C ≠ A} := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective ψ hbij)]
  omega

/-- For finite edge-disjoint multigraphs meeting in at most one vertex, the cyclomatic number of
their union equals the sum of their cyclomatic numbers. -/
theorem Compatible.cyclomaticNumber_union_of_disjoint_subsingleton {G₁ G₂ : Graph α β}
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)]
    (hdisj : Disjoint E(G₁) E(G₂)) (hsub : (V(G₁) ∩ V(G₂)).Subsingleton) :
    (Compatible.of_disjoint_edgeSet hdisj).union.cyclomaticNumber =
      G₁.cyclomaticNumber + G₂.cyclomaticNumber := by
  let h := Compatible.of_disjoint_edgeSet hdisj
  have hVU : V(h.union) = V(G₁) ∪ V(G₂) := h.vertexSet_union
  have hEU : E(h.union) = E(G₁) ∪ E(G₂) := h.edgeSet_union
  have : Finite V(h.union) := by
    rw [hVU]; exact ((Set.toFinite V(G₁)).union (Set.toFinite V(G₂))).to_subtype
  have : Finite E(h.union) := by
    rw [hEU]; exact ((Set.toFinite E(G₁)).union (Set.toFinite E(G₂))).to_subtype
  have hEcard : E(h.union).ncard = E(G₁).ncard + E(G₂).ncard := by
    rw [hEU]; exact Set.ncard_union_eq hdisj (Set.toFinite E(G₁)) (Set.toFinite E(G₂))
  have hle₁ := G₁.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  have hle₂ := G₂.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  have hleU := h.union.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rcases hsub.eq_empty_or_singleton with hempty | ⟨v₀, hv₀⟩
  · have hVdisj : Disjoint V(G₁) V(G₂) := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hVcard : V(h.union).ncard = V(G₁).ncard + V(G₂).ncard := by
      rw [hVU]; exact Set.ncard_union_eq hVdisj (Set.toFinite V(G₁)) (Set.toFinite V(G₂))
    have hCcard := h.componentCount_union_of_disjoint hVdisj
    rw [cyclomaticNumber_def, cyclomaticNumber_def, cyclomaticNumber_def]; omega
  · have hVcard : V(h.union).ncard + 1 = V(G₁).ncard + V(G₂).ncard := by
      have hUadd := Set.ncard_union_add_ncard_inter V(G₁) V(G₂)
        (Set.toFinite V(G₁)) (Set.toFinite V(G₂))
      rw [← hVU, hv₀, Set.ncard_singleton] at hUadd; exact hUadd
    have hCcard := h.componentCount_union_of_inter_eq_singleton
      (hv₀.symm ▸ Set.mem_singleton v₀).1 (hv₀.symm ▸ Set.mem_singleton v₀).2 hv₀
    rw [cyclomaticNumber_def, cyclomaticNumber_def, cyclomaticNumber_def]; omega

/-- Additivity of superficial degree `heppOmega` across edge-disjoint vertex-subsingleton
unions. -/
theorem Compatible.heppOmega_union_of_disjoint_subsingleton {G₁ G₂ : Graph α β}
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)]
    (hdisj : Disjoint E(G₁) E(G₂)) (hsub : (V(G₁) ∩ V(G₂)).Subsingleton) :
    (Compatible.of_disjoint_edgeSet hdisj).union.heppOmega = G₁.heppOmega + G₂.heppOmega := by
  let h := Compatible.of_disjoint_edgeSet hdisj
  have hEcard : E(h.union).ncard = E(G₁).ncard + E(G₂).ncard := by
    rw [h.edgeSet_union]; exact Set.ncard_union_eq hdisj (Set.toFinite E(G₁)) (Set.toFinite E(G₂))
  rw [heppOmega_eq, heppOmega_eq, heppOmega_eq, hEcard,
    Compatible.cyclomaticNumber_union_of_disjoint_subsingleton hdisj hsub]
  simp only [Nat.cast_add, map_add, map_div₀]; ring

private theorem union_deleteEdges_left {G₁ G₂ : Graph α β} (hdisj : Disjoint E(G₁) E(G₂))
    {e : β} (he₁ : e ∈ E(G₁)) :
    (Compatible.of_disjoint_edgeSet hdisj).union.deleteEdges {e} =
      (Compatible.of_disjoint_edgeSet
        (hdisj.mono_left (deleteEdges_le (F := {e})).edgeSet_mono)).union := by
  let h := Compatible.of_disjoint_edgeSet hdisj
  let h' := Compatible.of_disjoint_edgeSet
    (hdisj.mono_left (deleteEdges_le (F := {e})).edgeSet_mono)
  refine Graph.ext ?_ fun f x y ↦ ?_
  · rw [vertexSet_deleteEdges, h.vertexSet_union, h'.vertexSet_union, vertexSet_deleteEdges]
  · simp only [deleteEdges_isLink, Set.mem_singleton_iff, h.union_isLink, h'.union_isLink]
    exact ⟨fun ⟨h₁₂, hfe⟩ ↦ h₁₂.elim (fun h₁ ↦ Or.inl ⟨h₁, hfe⟩) Or.inr,
      fun h₁₂ ↦ h₁₂.elim (fun ⟨h₁, hfe⟩ ↦ ⟨Or.inl h₁, hfe⟩) fun h₂ ↦
        ⟨Or.inr h₂, fun hfe ↦ (Set.disjoint_left.mp hdisj) he₁ (hfe ▸ h₂.edge_mem)⟩⟩

private theorem heppBound_union_empty_right_aux {G₁ G₂ : Graph α β} [Finite V(G₁)] [Finite E(G₁)]
    [Finite V(G₂)] [Finite E(G₂)] (hdisj : Disjoint E(G₁) E(G₂))
    (hsub : (V(G₁) ∩ V(G₂)).Subsingleton) (hE₂ : E(G₂) = ∅) (hE₁ : E(G₁).Nonempty)
    (ih : ∀ e ∈ E(G₁),
      (Compatible.of_disjoint_edgeSet
        (hdisj.mono_left (deleteEdges_le (F := {e})).edgeSet_mono)).union.heppBound =
        (G₁.deleteEdges {e}).heppBound * G₂.heppBound) :
    (Compatible.of_disjoint_edgeSet hdisj).union.heppBound = G₁.heppBound * G₂.heppBound := by
  classical
  let h := Compatible.of_disjoint_edgeSet hdisj
  have : Finite E(h.union) := by
    rw [h.edgeSet_union]; exact ((Set.toFinite E(G₁)).union (Set.toFinite E(G₂))).to_subtype
  have hEU : E(h.union).Nonempty := by rw [h.edgeSet_union]; exact hE₁.mono Set.subset_union_left
  have hOm₂ : G₂.heppOmega = 0 := by
    have hF₂ : G₂.IsForest := edgeSet_eq_empty.mp hE₂ ▸ isForest_noEdge V(G₂)
    rw [heppOmega_eq, hE₂, Set.ncard_empty, cyclomaticNumber_eq_zero_iff_isForest.mpr hF₂]; simp
  have hOm_eq := Compatible.heppOmega_union_of_disjoint_subsingleton hdisj hsub
  rw [hOm₂, add_zero] at hOm_eq
  have hterm : ∀ e ∈ (Set.toFinite E(G₁)).toFinset,
      (h.union.deleteEdges {e}).heppBound = (G₁.deleteEdges {e}).heppBound := fun e he ↦ by
    have he₁ := (Set.Finite.mem_toFinset _).mp he
    rw [union_deleteEdges_left hdisj he₁, ih e he₁, heppBound_of_edgeSet_eq_empty hE₂, mul_one]
  rw [heppBound_rec hEU, hOm_eq, show (Set.toFinite E(h.union)).toFinset =
      (Set.toFinite E(G₁)).toFinset by ext e; simp [hE₂],
    Finset.sum_congr rfl hterm, ← heppBound_rec hE₁, heppBound_of_edgeSet_eq_empty hE₂, mul_one]

private theorem heppBound_union_of_disjoint_subsingleton_aux (N : ℕ) {G₁ G₂ : Graph α β}
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)]
    (hdisj : Disjoint E(G₁) E(G₂)) (hsub : (V(G₁) ∩ V(G₂)).Subsingleton)
    (hN : E(G₁).ncard + E(G₂).ncard = N) :
    (Compatible.of_disjoint_edgeSet hdisj).union.heppBound = G₁.heppBound * G₂.heppBound := by
  classical
  let h := Compatible.of_disjoint_edgeSet hdisj
  have : Finite V(h.union) := by
    rw [h.vertexSet_union]; exact ((Set.toFinite V(G₁)).union (Set.toFinite V(G₂))).to_subtype
  have : Finite E(h.union) := by
    rw [h.edgeSet_union]; exact ((Set.toFinite E(G₁)).union (Set.toFinite E(G₂))).to_subtype
  have hstepL : ∀ {A B : Graph α β} [Finite V(A)] [Finite E(A)] [Finite V(B)] [Finite E(B)]
      (hd : Disjoint E(A) E(B)) (hs : (V(A) ∩ V(B)).Subsingleton),
      E(A).ncard + E(B).ncard = N → ∀ e ∈ E(A),
        (Compatible.of_disjoint_edgeSet
          (hd.mono_left (deleteEdges_le (F := {e})).edgeSet_mono)).union.heppBound =
          (A.deleteEdges {e}).heppBound * B.heppBound := fun {A B} _ _ _ _ hd hs hNAB e heA ↦ by
    have hVA' : Finite V(A.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
    have hEA' : Finite E(A.deleteEdges {e}) :=
      ((Set.toFinite E(A)).subset deleteEdges_le.edgeSet_mono).to_subtype
    have hNlt : E(A.deleteEdges {e}).ncard + E(B).ncard < N := by
      have := Set.ncard_sdiff_singleton_add_one heA (Set.toFinite E(A))
      rw [edgeSet_deleteEdges]; omega
    exact @heppBound_union_of_disjoint_subsingleton_aux
      (E(A.deleteEdges {e}).ncard + E(B).ncard) (A.deleteEdges {e}) B hVA' hEA' _ _
      (hd.mono_left (deleteEdges_le (F := {e})).edgeSet_mono) (by rwa [vertexSet_deleteEdges]) rfl
  by_cases hE₁ : E(G₁).Nonempty
  · by_cases hE₂ : E(G₂).Nonempty
    · have hEU : E(h.union).Nonempty := by
        rw [h.edgeSet_union]; exact hE₁.mono Set.subset_union_left
      have hOm₁ := heppOmega_ne_zero hE₁; have hOm₂ := heppOmega_ne_zero hE₂
      have hOmU := heppOmega_ne_zero hEU
      have hOm_eq := Compatible.heppOmega_union_of_disjoint_subsingleton hdisj hsub
      have hdisj_fin : Disjoint (Set.toFinite E(G₁)).toFinset (Set.toFinite E(G₂)).toFinset := by
        rw [Finset.disjoint_left]; intro e he₁ he₂
        exact Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp he₁)
          ((Set.Finite.mem_toFinset _).mp he₂)
      have hsum₁ : ∑ e ∈ (Set.toFinite E(G₁)).toFinset, (h.union.deleteEdges {e}).heppBound =
          (G₁.heppOmega * G₁.heppBound) * G₂.heppBound := by
        have hterm : ∀ e ∈ (Set.toFinite E(G₁)).toFinset,
            (h.union.deleteEdges {e}).heppBound =
              (G₁.deleteEdges {e}).heppBound * G₂.heppBound := fun e he ↦ by
          have he₁ := (Set.Finite.mem_toFinset _).mp he
          rw [union_deleteEdges_left hdisj he₁]; exact hstepL hdisj hsub hN e he₁
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, heppBound_rec hE₁, ← mul_assoc,
          mul_inv_cancel₀ hOm₁, one_mul]
      have hsum₂ : ∑ e ∈ (Set.toFinite E(G₂)).toFinset, (h.union.deleteEdges {e}).heppBound =
          G₁.heppBound * (G₂.heppOmega * G₂.heppBound) := by
        have hterm : ∀ e ∈ (Set.toFinite E(G₂)).toFinset,
            (h.union.deleteEdges {e}).heppBound =
              G₁.heppBound * (G₂.deleteEdges {e}).heppBound := fun e he ↦ by
          have he₂ := (Set.Finite.mem_toFinset _).mp he
          rw [h.union_comm, union_deleteEdges_left hdisj.symm he₂,
            hstepL hdisj.symm (by rwa [Set.inter_comm]) (by omega) e he₂, mul_comm]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, heppBound_rec hE₂,
          mul_inv_cancel_left₀ hOm₂]
      have hfinset : (Set.toFinite E(h.union)).toFinset =
          (Set.toFinite E(G₁)).toFinset ∪ (Set.toFinite E(G₂)).toFinset := by ext e; simp
      rw [heppBound_rec hEU, hfinset, Finset.sum_union hdisj_fin, hsum₁, hsum₂,
        show (G₁.heppOmega * G₁.heppBound) * G₂.heppBound +
          G₁.heppBound * (G₂.heppOmega * G₂.heppBound) =
          (G₁.heppOmega + G₂.heppOmega) * (G₁.heppBound * G₂.heppBound) by ring,
        ← hOm_eq, ← mul_assoc, inv_mul_cancel₀ hOmU, one_mul]
    · exact heppBound_union_empty_right_aux hdisj hsub (Set.not_nonempty_iff_eq_empty.mp hE₂)
        hE₁ (hstepL hdisj hsub hN)
  · by_cases hE₂ : E(G₂).Nonempty
    · rw [h.union_comm, mul_comm]
      exact heppBound_union_empty_right_aux hdisj.symm (by rwa [Set.inter_comm])
        (Set.not_nonempty_iff_eq_empty.mp hE₁) hE₂
        (hstepL hdisj.symm (by rwa [Set.inter_comm]) (by omega))
    · have hE₁' := Set.not_nonempty_iff_eq_empty.mp hE₁
      have hE₂' := Set.not_nonempty_iff_eq_empty.mp hE₂
      rw [heppBound_of_edgeSet_eq_empty (by rw [h.edgeSet_union, hE₁', hE₂', Set.union_empty]),
        heppBound_of_edgeSet_eq_empty hE₁', heppBound_of_edgeSet_eq_empty hE₂', mul_one]
termination_by N

/-- **Vertex-Subsingleton Factorization**: for finite edge-disjoint multigraphs `G₁, G₂` sharing at
most one vertex (`(V(G₁) ∩ V(G₂)).Subsingleton`), `(Compatible.of_disjoint_edgeSet hdisj).union`
has Hepp bound `G₁.heppBound * G₂.heppBound`. -/
theorem heppBound_union_of_disjoint_subsingleton {G₁ G₂ : Graph α β} [Finite V(G₁)] [Finite E(G₁)]
    [Finite V(G₂)] [Finite E(G₂)] (hdisj : Disjoint E(G₁) E(G₂))
    (hsub : (V(G₁) ∩ V(G₂)).Subsingleton) :
    (Compatible.of_disjoint_edgeSet hdisj).union.heppBound = G₁.heppBound * G₂.heppBound :=
  heppBound_union_of_disjoint_subsingleton_aux (E(G₁).ncard + E(G₂).ncard) hdisj hsub rfl

/-- Adjoining an edgeless graph on `S` sharing at most one vertex with `G` leaves `G.heppBound`
unchanged. -/
theorem heppBound_union_noEdge {G : Graph α β} [Finite V(G)] [Finite E(G)] {S : Set α}
    [Finite S] (hsub : (V(G) ∩ S).Subsingleton) :
    (Compatible.of_disjoint_edgeSet
      (by rw [edgeSet_noEdge]; exact disjoint_bot_right :
        Disjoint E(G) E(Graph.noEdge S β))).union.heppBound = G.heppBound := by
  have : Finite V(Graph.noEdge S β) := by rw [vertexSet_noEdge]; infer_instance
  have : Finite E(Graph.noEdge S β) := by rw [edgeSet_noEdge]; infer_instance
  rw [heppBound_union_of_disjoint_subsingleton
    (by rw [edgeSet_noEdge]; exact disjoint_bot_right) (by rwa [vertexSet_noEdge]),
    heppBound_noEdge, mul_one]

/-- Adjoining any finite set `S` of isolated vertices to a finite multigraph `G` leaves
`G.heppBound` unchanged. -/
theorem heppBound_union_noEdge_of_finite {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (S : Set α) [Finite S] :
    (Compatible.of_disjoint_edgeSet
      (by rw [edgeSet_noEdge]; exact disjoint_bot_right :
        Disjoint E(G) E(Graph.noEdge S β))).union.heppBound = G.heppBound := by
  let u (A : Graph α β) (T : Set α) := (Compatible.of_disjoint_edgeSet
    (by rw [edgeSet_noEdge]; exact disjoint_bot_right :
      Disjoint E(A) E(Graph.noEdge T β))).union
  suffices hgen : ∀ T : Set α, T.Finite → (u G T).heppBound = G.heppBound from
    hgen S (Set.toFinite S)
  intro T hTfin
  induction T, hTfin using Set.Finite.induction_on with
  | empty =>
    rw [show u G ∅ = G from
      Graph.ext (by simp [u]) fun _ _ _ ↦ by simp [u, Compatible.union_isLink]]
  | @insert v T _ hTfin ih =>
    have : Finite V(u G T) := by
      rw [Compatible.vertexSet_union, vertexSet_noEdge]
      exact ((Set.toFinite V(G)).union hTfin).to_subtype
    have : Finite E(u G T) := by
      rw [Compatible.edgeSet_union, edgeSet_noEdge, Set.union_empty]; infer_instance
    have heq : u G (insert v T) = u (u G T) {v} := Graph.ext
      (by simp only [u, Compatible.vertexSet_union, vertexSet_noEdge]
          rw [Set.insert_eq, Set.union_comm {v} T, ← Set.union_assoc])
      fun _ _ _ ↦ by simp [u, Compatible.union_isLink]
    rw [heq, heppBound_union_noEdge (Set.subsingleton_singleton.anti Set.inter_subset_right), ih]

/-- If `K ≤ H` on finite multigraphs has the exact same edge set (`E(K) = E(H)`), then
`K.heppBound = H.heppBound`. -/
theorem heppBound_eq_of_le_of_edgeSet_eq {K H : Graph α β} [Finite V(H)] [Finite E(H)]
    (hKH : K ≤ H) (hE : E(K) = E(H)) : K.heppBound = H.heppBound := by
  have : Finite V(K) := ((Set.toFinite V(H)).subset hKH.vertexSet_mono).to_subtype
  have : Finite E(K) := by rw [hE]; infer_instance
  have hdisj : Disjoint E(K) E(Graph.noEdge V(H) β) := by
    rw [edgeSet_noEdge]; exact disjoint_bot_right
  have heq : H = (Compatible.of_disjoint_edgeSet hdisj).union := Graph.ext
    (by rw [Compatible.vertexSet_union, vertexSet_noEdge,
      Set.union_eq_right.mpr hKH.vertexSet_mono])
    fun e x y ↦ by
      simp only [Compatible.union_isLink, noEdge_isLink, or_false]
      exact ⟨fun hxy ↦ (hKH.isLink_iff (hE ▸ hxy.edge_mem)).mpr hxy, fun hxy ↦ hxy.mono hKH⟩
  rw [heq, heppBound_union_noEdge_of_finite V(H)]

end Factorization

end Graph
