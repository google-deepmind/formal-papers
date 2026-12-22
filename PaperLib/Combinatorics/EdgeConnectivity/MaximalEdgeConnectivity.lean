/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Maximal Edge-Connectivity, Minimal Edge-Cuts, Chartrand's Theorem, and Hamidoune's Lemma

This module develops maximal edge-connectivity, edge-cuts and minimal/minimum edge-cuts on
`SimpleGraph V`, Chartrand's degree condition (1966), and Hamidoune's interior-vertex lemma (1980)
for minimal edge-cuts, together with concrete sharpness witnesses:

1. **Maximal edge-connectivity (`SimpleGraph.IsMaximallyEdgeConnected`)**: the property
   `G.IsEdgeConnected G.minDegree`, equivalent to `G.edgeConnectivity = G.minDegree` whenever
   `Nontrivial V` (and unconditionally true on `Subsingleton V`), together with isomorphism
   invariance.
2. **Edge-cuts and minimal edge-cuts (`SimpleGraph.IsEdgeCut`, `SimpleGraph.IsMinimalEdgeCut`,
   `SimpleGraph.IsMinEdgeCut`)**: characterization of `k`-edge-connectivity via edge-cuts,
   existence of finite minimum edge-cuts on nontrivial finite graphs, and the exact two-component
   partition theorem for minimal edge-cuts of connected graphs.
3. **Chartrand's Theorem (1966)**: every finite graph with `Fintype.card V ≤ 2 * G.minDegree + 1`
   is maximally edge-connected (equivalently `δ(G) ≥ (n - 1) / 2` over `ℝ`).
4. **Hamidoune's Lemma (1980) for minimal edge-cuts**: if `G` is a finite connected graph and `S`
   is a minimal edge-cut (or more generally, every edge of `S` touching component `C` leaves `C`)
   with `S.card < G.minDegree`, then every component of `G - S` contains an interior vertex
   incident with no edge in `S`.
5. **Non-vacuity and sharpness witnesses**: `(cycleGraph 4).IsMaximallyEdgeConnected`, a `Fin 6`
   two-triangle bridge witness (`δ = 2`, `λ = 1`, `n = 2δ + 2 = 6`) showing sharpness of Chartrand's
   theorem, and a `Fin 10` non-minimal edge-cut witness (`S.card = 3 < 4 = δ`) having a component
   with zero interior vertices, showing sharpness of the minimality hypothesis in Hamidoune's lemma.

## Main declarations

* `SimpleGraph.IsMaximallyEdgeConnected`, `SimpleGraph.isMaximallyEdgeConnected_def`,
  `SimpleGraph.isMaximallyEdgeConnected_iff`,
  `SimpleGraph.isMaximallyEdgeConnected_iff_le_edgeConnectivity`,
  `SimpleGraph.isMaximallyEdgeConnected_iff_edgeConnectivity_eq`,
  `SimpleGraph.IsMaximallyEdgeConnected.of_subsingleton`,
  `SimpleGraph.IsMaximallyEdgeConnected.nontrivial_of_not`,
  `SimpleGraph.not_isMaximallyEdgeConnected_iff`,
  `SimpleGraph.Iso.isMaximallyEdgeConnected_iff`.
* `SimpleGraph.IsEdgeCut`, `SimpleGraph.isEdgeCut_def`, `SimpleGraph.isEdgeCut_iff`,
  `SimpleGraph.IsMinimalEdgeCut`, `SimpleGraph.isMinimalEdgeCut_def`,
  `SimpleGraph.isMinimalEdgeCut_iff`, `SimpleGraph.IsMinimalEdgeCut.isEdgeCut`,
  `SimpleGraph.IsMinEdgeCut`, `SimpleGraph.isMinEdgeCut_def`, `SimpleGraph.isMinEdgeCut_iff`,
  `SimpleGraph.IsMinEdgeCut.isEdgeCut`, `SimpleGraph.IsMinEdgeCut.isMinimalEdgeCut`,
  `SimpleGraph.IsEdgeCut.nonempty_of_connected`,
  `SimpleGraph.isEdgeConnected_iff_forall_isEdgeCut`,
  `SimpleGraph.exists_isMinEdgeCut_encard_eq_edgeConnectivity`,
  `SimpleGraph.Connected.two_component_of_isMinimalEdgeCut`,
  `SimpleGraph.Connected.two_component_finset_of_isMinimalEdgeCut`.
* `SimpleGraph.isMaximallyEdgeConnected_of_card_le_two_mul_minDegree_add_one`,
  `SimpleGraph.edgeConnectivity_eq_minDegree_of_card_le_two_mul_minDegree_add_one`.
* `SimpleGraph.exists_interior_vertex_of_edgeBoundaryFinset_subset`,
  `SimpleGraph.Connected.exists_interior_vertex_of_isMinimalEdgeCut_lt_minDegree`.
* `SimpleGraph.isMaximallyEdgeConnected_cycleGraph_four`,
  `SimpleGraph.not_isMaximallyEdgeConnected_twoTriangleBridge_fin6`,
  `SimpleGraph.exists_isEdgeCut_no_interior_vertex_fin10`.

## References

* Camino Balbuena, Peter Dankelmann, *On the Edge-Connectivity of the Square of a Graph*,
  arXiv:2408.09020 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Maximal Edge-Connectivity -/

section MaximalEdgeConnectivity

variable {V W : Type*}

/-- A finite simple graph `G` is *maximally edge-connected* if it is `G.minDegree`-edge-connected.
On graphs with at least two vertices, this is equivalent to `G.edgeConnectivity = G.minDegree`; on
subsingletons it holds trivially. -/
def IsMaximallyEdgeConnected (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.IsEdgeConnected G.minDegree

/-- Definitional unfolding of `SimpleGraph.IsMaximallyEdgeConnected`. -/
theorem isMaximallyEdgeConnected_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsMaximallyEdgeConnected = G.IsEdgeConnected G.minDegree := by rfl

/-- Characterization of `SimpleGraph.IsMaximallyEdgeConnected`. -/
theorem isMaximallyEdgeConnected_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsMaximallyEdgeConnected ↔ G.IsEdgeConnected G.minDegree := Iff.rfl

/-- Maximal edge-connectivity expressed as a lower bound on `G.edgeConnectivity`. -/
theorem isMaximallyEdgeConnected_iff_le_edgeConnectivity (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    G.IsMaximallyEdgeConnected ↔ (G.minDegree : ℕ∞) ≤ G.edgeConnectivity :=
  isEdgeConnected_iff_le_edgeConnectivity

/-- On a graph with at least two vertices, maximal edge-connectivity is equality between edge
connectivity and minimum degree. -/
theorem isMaximallyEdgeConnected_iff_edgeConnectivity_eq (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nontrivial V] :
    G.IsMaximallyEdgeConnected ↔ G.edgeConnectivity = G.minDegree := by
  rw [isMaximallyEdgeConnected_iff_le_edgeConnectivity]
  exact ⟨fun h ↦ le_antisymm G.edgeConnectivity_le_minDegree h, fun h ↦ h.ge⟩

/-- Every graph on at most one vertex is maximally edge-connected. -/
theorem IsMaximallyEdgeConnected.of_subsingleton (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Subsingleton V] : G.IsMaximallyEdgeConnected :=
  IsEdgeConnected.of_subsingleton

/-- A graph that is not maximally edge-connected has at least two vertices. -/
theorem IsMaximallyEdgeConnected.nontrivial_of_not {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : ¬ G.IsMaximallyEdgeConnected) : Nontrivial V := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact h (.of_subsingleton G)

/-- Failure of maximal edge-connectivity means `G.edgeConnectivity < G.minDegree`. -/
theorem not_isMaximallyEdgeConnected_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ¬ G.IsMaximallyEdgeConnected ↔ G.edgeConnectivity < G.minDegree := by
  rw [isMaximallyEdgeConnected_iff_le_edgeConnectivity (G := G), not_le]

/-- Graph isomorphisms preserve maximal edge-connectivity. -/
theorem Iso.isMaximallyEdgeConnected_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    H.IsMaximallyEdgeConnected ↔ G.IsMaximallyEdgeConnected := by
  rw [SimpleGraph.isMaximallyEdgeConnected_iff H, SimpleGraph.isMaximallyEdgeConnected_iff G,
    ← e.minDegree_eq, e.isEdgeConnected_iff]

end MaximalEdgeConnectivity

/-! ### 2. Edge-Cuts, Minimal Edge-Cuts, and Two-Component Decomposition -/

section EdgeCuts

variable {V : Type*}

/-- An *edge-cut* of `G` is a subset `S ⊆ G.edgeSet` whose deletion leaves `G.deleteEdges S`
disconnected (`¬ (G.deleteEdges S).Preconnected`). -/
def IsEdgeCut (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  S ⊆ G.edgeSet ∧ ¬ (G.deleteEdges S).Preconnected

/-- Definitional unfolding of `SimpleGraph.IsEdgeCut`. -/
theorem isEdgeCut_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsEdgeCut S = (S ⊆ G.edgeSet ∧ ¬ (G.deleteEdges S).Preconnected) := by rfl

/-- Characterization of `SimpleGraph.IsEdgeCut`. -/
theorem isEdgeCut_iff (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsEdgeCut S ↔ S ⊆ G.edgeSet ∧ ¬ (G.deleteEdges S).Preconnected := Iff.rfl

/-- A *minimal edge-cut* of `G` is an edge-cut no proper subset of which is an edge-cut. -/
def IsMinimalEdgeCut (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  G.IsEdgeCut S ∧ ∀ ⦃T : Set (Sym2 V)⦄, T ⊆ S → G.IsEdgeCut T → T = S

/-- Definitional unfolding of `SimpleGraph.IsMinimalEdgeCut`. -/
theorem isMinimalEdgeCut_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsMinimalEdgeCut S =
      (G.IsEdgeCut S ∧ ∀ ⦃T : Set (Sym2 V)⦄, T ⊆ S → G.IsEdgeCut T → T = S) := by rfl

/-- Characterization of `SimpleGraph.IsMinimalEdgeCut`. -/
theorem isMinimalEdgeCut_iff (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsMinimalEdgeCut S ↔
      G.IsEdgeCut S ∧ ∀ ⦃T : Set (Sym2 V)⦄, T ⊆ S → G.IsEdgeCut T → T = S := Iff.rfl

/-- Every minimal edge-cut is an edge-cut. -/
theorem IsMinimalEdgeCut.isEdgeCut {G : SimpleGraph V} {S : Set (Sym2 V)}
    (h : G.IsMinimalEdgeCut S) : G.IsEdgeCut S := h.1

/-- A *minimum edge-cut* of `G` is an edge-cut of minimum extended cardinality among all edge-cuts
of `G`. -/
def IsMinEdgeCut (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  G.IsEdgeCut S ∧ ∀ ⦃T : Set (Sym2 V)⦄, G.IsEdgeCut T → S.encard ≤ T.encard

/-- Definitional unfolding of `SimpleGraph.IsMinEdgeCut`. -/
theorem isMinEdgeCut_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsMinEdgeCut S =
      (G.IsEdgeCut S ∧ ∀ ⦃T : Set (Sym2 V)⦄, G.IsEdgeCut T → S.encard ≤ T.encard) := by rfl

/-- Characterization of `SimpleGraph.IsMinEdgeCut`. -/
theorem isMinEdgeCut_iff (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsMinEdgeCut S ↔
      G.IsEdgeCut S ∧ ∀ ⦃T : Set (Sym2 V)⦄, G.IsEdgeCut T → S.encard ≤ T.encard := Iff.rfl

/-- Every minimum edge-cut is an edge-cut. -/
theorem IsMinEdgeCut.isEdgeCut {G : SimpleGraph V} {S : Set (Sym2 V)} (h : G.IsMinEdgeCut S) :
    G.IsEdgeCut S := h.1

/-- Every finite minimum edge-cut is a minimal edge-cut. -/
theorem IsMinEdgeCut.isMinimalEdgeCut {G : SimpleGraph V} {S : Set (Sym2 V)}
    (h : G.IsMinEdgeCut S) (hfin : S.Finite) : G.IsMinimalEdgeCut S := by
  refine ⟨h.1, fun T hTS hT ↦ ?_⟩
  by_contra hne
  have hlt : T.encard < S.encard :=
    (hfin.subset hTS).encard_lt_encard (Set.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩)
  exact hlt.not_ge (h.2 hT)

/-- A connected graph has no empty edge-cut. -/
theorem IsEdgeCut.nonempty_of_connected {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hconn : G.Connected) (hS : G.IsEdgeCut S) : S.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact hS.2 (by simpa using hconn.preconnected)

/-- Characterization of `k`-edge-connectivity in terms of edge-cuts. -/
theorem isEdgeConnected_iff_forall_isEdgeCut {G : SimpleGraph V} {k : ℕ∞} :
    G.IsEdgeConnected k ↔ ∀ S, G.IsEdgeCut S → k ≤ S.encard := by
  rw [isEdgeConnected_iff]
  refine ⟨fun h S hS ↦ by_contra fun hlt ↦ hS.2 (h (not_le.mp hlt)), fun h S hS ↦ ?_⟩
  by_contra hnp
  have hcut : G.IsEdgeCut (S ∩ G.edgeSet) := by
    refine ⟨Set.inter_subset_right, ?_⟩
    rwa [← G.deleteEdges_eq_inter_edgeSet S]
  have hle : k ≤ (S ∩ G.edgeSet).encard := h _ hcut
  exact (hle.trans (Set.encard_le_encard Set.inter_subset_left)).not_gt hS

/-- Every finite simple graph on at least two vertices admits a finite minimum edge-cut whose
cardinality equals `G.edgeConnectivity`. -/
theorem exists_isMinEdgeCut_encard_eq_edgeConnectivity [Finite V] {G : SimpleGraph V}
    [Nontrivial V] :
    ∃ S : Finset (Sym2 V), G.IsMinEdgeCut (S : Set (Sym2 V)) ∧
      (S.card : ℕ∞) = G.edgeConnectivity := by
  classical
  have := Fintype.ofFinite V
  let cuts : Finset (Finset (Sym2 V)) :=
    Finset.univ.filter fun S : Finset (Sym2 V) ↦ G.IsEdgeCut (S : Set (Sym2 V))
  have hall : G.edgeFinset ∈ cuts := by
    simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, isEdgeCut_iff, coe_edgeFinset]
    refine ⟨Set.Subset.rfl, fun hpre ↦ ?_⟩
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hbot : G.deleteEdges G.edgeSet = ⊥ := deleteEdges_eq_bot.mpr Set.Subset.rfl
    rw [hbot] at hpre
    obtain ⟨p⟩ := hpre u v
    cases p with
    | nil => exact huv rfl
    | cons h _ => exact h
  obtain ⟨S, hSmem, hSmin⟩ := cuts.exists_min_image Finset.card ⟨G.edgeFinset, hall⟩
  have hScut : G.IsEdgeCut (S : Set (Sym2 V)) := (Finset.mem_filter.mp hSmem).2
  have hmin : G.IsMinEdgeCut (S : Set (Sym2 V)) := by
    refine ⟨hScut, fun T hT ↦ ?_⟩
    have hTfin : T.Finite := Set.Finite.subset (Set.toFinite G.edgeSet) hT.1
    let Tf : Finset (Sym2 V) := hTfin.toFinset
    have hTf_coe : (Tf : Set (Sym2 V)) = T := Set.Finite.coe_toFinset hTfin
    have hTf_mem : Tf ∈ cuts := by
      simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hTf_coe] using hT
    have hle := hSmin Tf hTf_mem
    rw [Set.encard_coe_eq_coe_finsetCard, ← hTf_coe, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hle
  refine ⟨S, hmin, ?_⟩
  have hconn : G.IsEdgeConnected S.card := by
    rw [isEdgeConnected_iff_forall_isEdgeCut]
    intro T hT
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact hmin.2 hT
  have h1 : (S.card : ℕ∞) ≤ G.edgeConnectivity :=
    isEdgeConnected_iff_le_edgeConnectivity.mp hconn
  have h2 : G.edgeConnectivity ≤ (S.card : ℕ∞) := by
    have hec : G.IsEdgeConnected G.edgeConnectivity :=
      isEdgeConnected_iff_le_edgeConnectivity.mpr le_rfl
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact isEdgeConnected_iff_forall_isEdgeCut.mp hec (S : Set (Sym2 V)) hScut
  exact le_antisymm h1 h2

/-- Deleting a minimal edge-cut `S` from a connected graph splits the vertex set into two
nonempty complementary components `V₁` and `V₁ᶜ`, and `S` consists precisely of all edges of `G`
crossing `V₁`. -/
theorem Connected.two_component_of_isMinimalEdgeCut {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set (Sym2 V)} (hmin : G.IsMinimalEdgeCut S) :
    ∃ V₁ : Set V, V₁.Nonempty ∧ V₁ᶜ.Nonempty ∧
      (∀ x y, (G.deleteEdges S).Reachable x y ↔ (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∉ V₁ ∧ y ∉ V₁)) ∧
      S = {e ∈ G.edgeSet | e.Crosses V₁} := by
  classical
  let H := G.deleteEdges S
  have hnp : ¬ H.Preconnected := hmin.1.2
  rw [Preconnected] at hnp
  push Not at hnp
  obtain ⟨u₀, v₀, huv₀⟩ := hnp
  let V₁ : Set V := {x : V | H.Reachable u₀ x}
  have hu₀ : u₀ ∈ V₁ := Reachable.refl u₀
  have hv₀ : v₀ ∈ V₁ᶜ := huv₀
  let T₁ : Set (Sym2 V) := {e ∈ S | e.Crosses V₁}
  have hT₁_cut : G.IsEdgeCut T₁ := by
    refine ⟨Set.Subset.trans (fun _ he ↦ he.1) hmin.1.1, fun hpre ↦ ?_⟩
    obtain ⟨p⟩ := hpre u₀ v₀
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart V₁ hu₀ hv₀
    obtain ⟨hxy, hnot⟩ := deleteEdges_adj.mp d.adj
    have heS : s(d.fst, d.snd) ∈ S := by
      by_contra hnotS
      exact hd2 (hd1.trans (deleteEdges_adj.mpr ⟨hxy, hnotS⟩).reachable)
    exact hnot ⟨heS, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)⟩
  have hT₁_eq : T₁ = S := hmin.2 (fun _ he ↦ he.1) hT₁_cut
  have hS_cross : ∀ e ∈ S, e.Crosses V₁ := fun e he ↦ (hT₁_eq ▸ he).2
  have hS_eq : S = {e ∈ G.edgeSet | e.Crosses V₁} := by
    ext e
    refine ⟨fun he ↦ ⟨hmin.1.1 he, hS_cross e he⟩, fun ⟨heG, hcr⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_contra hnotS
      have hadj : H.Adj x y := deleteEdges_adj.mpr ⟨heG, hnotS⟩
      rcases Sym2.crosses_mk_iff.mp hcr with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact hy (hx.trans hadj.reachable)
      · exact hx (hy.trans hadj.symm.reachable)
  have hV₂_conn : ∀ x ∈ V₁ᶜ, ∀ y ∈ V₁ᶜ, H.Reachable x y := by
    intro x hx y hy
    by_contra hxy_not
    let K : Set V := {z : V | H.Reachable x z}
    have hxK : x ∈ K := Reachable.refl x
    have hyK : y ∉ K := hxy_not
    have hK_sub : K ⊆ V₁ᶜ := fun z hz hzV₁ ↦ hx (hzV₁.trans hz.symm)
    let T₂ : Set (Sym2 V) := {e ∈ S | e.Crosses K}
    have hT₂_cut : G.IsEdgeCut T₂ := by
      refine ⟨Set.Subset.trans (fun _ he ↦ he.1) hmin.1.1, fun hpre ↦ ?_⟩
      obtain ⟨p⟩ := hpre x y
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart K hxK hyK
      obtain ⟨hab, hnot⟩ := deleteEdges_adj.mp d.adj
      have heS : s(d.fst, d.snd) ∈ S := by
        by_contra hnotS
        exact hd2 (hd1.trans (deleteEdges_adj.mpr ⟨hab, hnotS⟩).reachable)
      exact hnot ⟨heS, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)⟩
    have hT₂_eq : T₂ = S := hmin.2 (fun _ he ↦ he.1) hT₂_cut
    let Cy : Set V := {z : V | H.Reachable y z}
    have hyCy : y ∈ Cy := Reachable.refl y
    have hu₀Cy : u₀ ∉ Cy := fun hu ↦ hy hu.symm
    obtain ⟨q⟩ := hconn.preconnected y u₀
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart Cy hyCy hu₀Cy
    have habS : s(d.fst, d.snd) ∈ S := by
      by_contra hnotS
      exact hd2 (hd1.trans (deleteEdges_adj.mpr ⟨d.adj, hnotS⟩).reachable)
    have hcrK : s(d.fst, d.snd).Crosses K := (hT₂_eq ▸ habS).2
    have haK : d.fst ∉ K := fun haK ↦ hyK (haK.trans hd1.symm)
    have haV₁ : d.fst ∉ V₁ := fun haV₁ ↦ hy (haV₁.trans hd1.symm)
    have hbV₁ : d.snd ∈ V₁ := by
      rcases Sym2.crosses_mk_iff.mp (hS_cross s(d.fst, d.snd) habS) with ⟨ha1, _⟩ | ⟨hb1, _⟩
      · exact (haV₁ ha1).elim
      · exact hb1
    have hbK : d.snd ∉ K := fun hbK ↦ hK_sub hbK hbV₁
    rcases Sym2.crosses_mk_iff.mp hcrK with ⟨h, _⟩ | ⟨h, _⟩
    · exact haK h
    · exact hbK h
  refine ⟨V₁, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩, hS_eq⟩
  · by_cases hx : x ∈ V₁
    · exact Or.inl ⟨hx, hx.trans hxy⟩
    · exact Or.inr ⟨hx, fun hy ↦ hx (hy.trans hxy.symm)⟩
  · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hx.symm.trans hy
    · exact hV₂_conn x hx y hy

/-- Finset version of `SimpleGraph.Connected.two_component_of_isMinimalEdgeCut` for finite graphs:
deleting a minimal edge-cut `S` splits the vertices into two complementary nonempty finsets `V₁`
and `V₁ᶜ` with `S = G.edgeBoundaryFinset V₁`. -/
theorem Connected.two_component_finset_of_isMinimalEdgeCut [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset (Sym2 V)}
    (hmin : G.IsMinimalEdgeCut (S : Set (Sym2 V))) :
    ∃ V₁ : Finset V, V₁.Nonempty ∧ V₁ᶜ.Nonempty ∧
      (∀ x y, (G.deleteEdges (S : Set (Sym2 V))).Reachable x y ↔
        (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∉ V₁ ∧ y ∉ V₁)) ∧
      S = G.edgeBoundaryFinset V₁ := by
  obtain ⟨W₁, hW₁, hW₁c, hreach, hSeq⟩ := hconn.two_component_of_isMinimalEdgeCut hmin
  classical
  let V₁ : Finset V := Set.Finite.toFinset (Set.toFinite W₁)
  have hV₁_coe : (V₁ : Set V) = W₁ := Set.Finite.coe_toFinset (Set.toFinite W₁)
  refine ⟨V₁, ⟨hW₁.some, (Set.Finite.mem_toFinset _).mpr hW₁.some_mem⟩,
    ⟨hW₁c.some, Finset.mem_compl.mpr ((Set.Finite.mem_toFinset _).not.mpr hW₁c.some_mem)⟩,
    ?_, ?_⟩
  · intro x y
    simpa [V₁] using hreach x y
  · ext e
    rw [mem_edgeBoundaryFinset_iff, hV₁_coe, ← Finset.mem_coe, hSeq, Set.mem_ofPred_eq]

end EdgeCuts

/-! ### 3. Chartrand's Theorem (1966) -/

section Chartrand

variable {V : Type*}

private lemma nat_le_mul_add_one_sub {a d : ℕ} (ha1 : 1 ≤ a) (had : a ≤ d) :
    d ≤ a * (d + 1 - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le had
  have hsub : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
  rw [hsub]
  simp only [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
  omega

/-- **Chartrand's Theorem (1966)**: every finite simple graph of order `n` with `n ≤ 2 * δ(G) + 1`
(equivalently `δ(G) ≥ (n - 1) / 2`) is maximally edge-connected. -/
theorem isMaximallyEdgeConnected_of_card_le_two_mul_minDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 2 * G.minDegree + 1) :
    G.IsMaximallyEdgeConnected := by
  classical
  rw [isMaximallyEdgeConnected_iff, isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro A hA hAc
  have hcard_sum : A.card + Aᶜ.card = Fintype.card V := Finset.card_add_card_compl A
  have hbound : ∀ B : Finset V, B.Nonempty → B.card ≤ G.minDegree →
      G.minDegree ≤ (G.edgeBoundaryFinset B).card := by
    intro B hB hBcard
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    have hterm : ∀ v ∈ B, G.minDegree + 1 - B.card ≤ (G.neighborFinset v \ B).card := by
      intro v hv
      have hsub : G.neighborFinset v ∩ B ⊆ B.erase v := by
        intro w hw
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨(hw.1.ne).symm, hw.2⟩
      have hinter : (G.neighborFinset v ∩ B).card ≤ B.card - 1 := by
        calc
          (G.neighborFinset v ∩ B).card ≤ (B.erase v).card := Finset.card_le_card hsub
          _ = B.card - 1 := Finset.card_erase_of_mem hv
      have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset v) B
      rw [card_neighborFinset_eq_degree] at hsplit
      have hmin := G.minDegree_le_degree v
      have hpos : 1 ≤ B.card := hB.card_pos
      omega
    calc
      G.minDegree ≤ B.card * (G.minDegree + 1 - B.card) :=
        nat_le_mul_add_one_sub hB.card_pos hBcard
      _ = ∑ _ ∈ B, (G.minDegree + 1 - B.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, (G.neighborFinset v \ B).card := Finset.sum_le_sum hterm
  rcases le_or_gt A.card G.minDegree with hAle | hAgt
  · exact hbound A hA hAle
  · have hAcle : Aᶜ.card ≤ G.minDegree := by omega
    rw [← G.edgeBoundaryFinset_compl A]
    exact hbound Aᶜ hAc hAcle

/-- **Chartrand's Theorem (1966)** on nontrivial finite graphs:
`Fintype.card V ≤ 2 * G.minDegree + 1` implies `G.edgeConnectivity = G.minDegree`. -/
theorem edgeConnectivity_eq_minDegree_of_card_le_two_mul_minDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nontrivial V]
    (hcard : Fintype.card V ≤ 2 * G.minDegree + 1) :
    G.edgeConnectivity = G.minDegree :=
  (isMaximallyEdgeConnected_iff_edgeConnectivity_eq G).mp
    (isMaximallyEdgeConnected_of_card_le_two_mul_minDegree_add_one hcard)

end Chartrand

/-! ### 4. Hamidoune's Interior-Vertex Lemma (1980, Minimal-Cut Form) -/

section Hamidoune

variable {V : Type*}

/-- **Hamidoune's Interior-Vertex Lemma (boundary-edge form)**: let `G` be a finite simple graph,
`C : Finset V` be nonempty, and `S : Finset (Sym2 V)` satisfy `G.edgeBoundaryFinset C ⊆ S` with
no edge of `S` having both endpoints in `C`. If `S.card < G.minDegree`, then `C` contains an
interior vertex incident with no edge in `S`. -/
theorem exists_interior_vertex_of_edgeBoundaryFinset_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hC : C.Nonempty)
    {S : Finset (Sym2 V)} (hbdy : G.edgeBoundaryFinset C ⊆ S)
    (hno_int : ∀ e ∈ S, ¬ ∀ x ∈ e, x ∈ C) (hS : S.card < G.minDegree) :
    ∃ v ∈ C, ∀ e ∈ S, v ∉ e := by
  by_contra hnone
  push Not at hnone
  obtain ⟨v, hv⟩ := hC
  have hinj : ∀ u ∈ C.erase v, ∃ e ∈ S, u ∈ e := fun u hu ↦
    hnone u (Finset.mem_of_mem_erase hu)
  choose edgeOf hedgeOf using hinj
  have hno_pair : ∀ e ∈ S, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ∈ e → y ∈ e → False := by
    intro e he x hx y hy hxy hxe hye
    refine hno_int e he fun z hz ↦ ?_
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Sym2.mem_iff] at hxe hye hz
      rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
      · exact absurd rfl hxy
      · rcases hz with rfl | rfl <;> assumption
      · rcases hz with rfl | rfl <;> assumption
      · exact absurd rfl hxy
  let S_ext : Finset (Sym2 V) := (G.neighborFinset v \ C).image fun w ↦ s(v, w)
  let S_oth : Finset (Sym2 V) := (C.erase v).attach.image fun u ↦ edgeOf u.val u.property
  have hS_ext_sub : S_ext ⊆ S := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_sdiff, mem_neighborFinset] at hw
    exact hbdy (sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hw.1, Or.inl ⟨hv, hw.2⟩⟩)
  have hS_oth_sub : S_oth ⊆ S := by
    intro e he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact (hedgeOf u.val u.property).1
  have hnot_v : ∀ u : ↥(C.erase v), v ∉ edgeOf u.val u.property := fun ⟨u, hu⟩ hv_mem ↦
    hno_pair _ (hedgeOf u hu).1 u (Finset.mem_of_mem_erase hu) v hv
      (Finset.mem_erase.mp hu).1 (hedgeOf u hu).2 hv_mem
  have hdisj : Disjoint S_ext S_oth := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp he2
    exact hnot_v u (hu_eq.symm ▸ Sym2.mem_mk_left v w)
  have hcard_ext : S_ext.card = (G.neighborFinset v \ C).card := by
    refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h ↦ ?_
    rw [Finset.mem_coe, Finset.mem_sdiff] at hw₁ hw₂
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd hv hw₁.2
  have hcard_oth : S_oth.card = (C.erase v).card := by
    rw [Finset.card_image_of_injective _ ?_, Finset.card_attach]
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    dsimp only at h
    ext
    by_contra hne
    exact hno_pair _ (hedgeOf u₂ hu₂).1 u₁ (Finset.mem_of_mem_erase hu₁) u₂
      (Finset.mem_of_mem_erase hu₂) hne (h ▸ (hedgeOf u₁ hu₁).2) (hedgeOf u₂ hu₂).2
  have hS_ge : (G.neighborFinset v \ C).card + (C.card - 1) ≤ S.card := by
    rw [← Finset.card_erase_of_mem hv, ← hcard_ext, ← hcard_oth,
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hS_ext_sub hS_oth_sub)
  have hdeg_le : G.degree v ≤ (G.neighborFinset v \ C).card + (C.card - 1) := by
    have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset v) C
    rw [card_neighborFinset_eq_degree] at hsplit
    have hinter : (G.neighborFinset v ∩ C).card ≤ (C.erase v).card := by
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [Finset.mem_inter, mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.1.ne.symm, hw.2⟩
    rw [Finset.card_erase_of_mem hv] at hinter
    omega
  exact absurd (hdeg_le.trans hS_ge) (not_le_of_gt ((G.minDegree_le_degree v).trans_lt' hS))

/-- **Hamidoune's Lemma (1980, minimal-cut form)**: in a finite connected graph `G`, if `S` is a
minimal edge-cut with `S.card < G.minDegree`, then every connected component of `G - S` has an
interior vertex incident with no edge in `S`. -/
theorem Connected.exists_interior_vertex_of_isMinimalEdgeCut_lt_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {S : Finset (Sym2 V)} (hmin : G.IsMinimalEdgeCut (S : Set (Sym2 V)))
    (hS : S.card < G.minDegree) (w : V) :
    ∃ v : V, (G.deleteEdges (S : Set (Sym2 V))).Reachable w v ∧ ∀ e ∈ S, v ∉ e := by
  classical
  obtain ⟨V₁, -, -, hreach, hSeq⟩ := hconn.two_component_finset_of_isMinimalEdgeCut hmin
  by_cases hw : w ∈ V₁
  · have hno : ∀ e ∈ S, ¬ ∀ x ∈ e, x ∈ V₁ := fun e he hall ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [hSeq, sym2_mem_edgeBoundaryFinset_iff] at he
        have ha := hall a (Sym2.mem_mk_left a b)
        have hb := hall b (Sym2.mem_mk_right a b)
        rcases he.2 with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact hnb hb
        · exact hna ha
    obtain ⟨v, hv, hint⟩ := exists_interior_vertex_of_edgeBoundaryFinset_subset ⟨w, hw⟩
      (by rw [← hSeq]) hno hS
    exact ⟨v, (hreach w v).mpr (Or.inl ⟨hw, hv⟩), hint⟩
  · have hno : ∀ e ∈ S, ¬ ∀ x ∈ e, x ∈ V₁ᶜ := fun e he hall ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [hSeq, sym2_mem_edgeBoundaryFinset_iff] at he
        have ha : a ∉ V₁ := Finset.mem_compl.mp (hall a (Sym2.mem_mk_left a b))
        have hb : b ∉ V₁ := Finset.mem_compl.mp (hall b (Sym2.mem_mk_right a b))
        rcases he.2 with ⟨ha', _⟩ | ⟨hb', _⟩
        · exact ha ha'
        · exact hb hb'
    obtain ⟨v, hv, hint⟩ := exists_interior_vertex_of_edgeBoundaryFinset_subset
      ⟨w, Finset.mem_compl.mpr hw⟩ (by rw [edgeBoundaryFinset_compl, ← hSeq]) hno hS
    exact ⟨v, (hreach w v).mpr (Or.inr ⟨hw, Finset.mem_compl.mp hv⟩), hint⟩

end Hamidoune

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `C₄` (`cycleGraph 4`) is maximally edge-connected with `δ = λ = 2`. -/
theorem isMaximallyEdgeConnected_cycleGraph_four :
    (cycleGraph 4).IsMaximallyEdgeConnected := by
  refine isMaximallyEdgeConnected_of_card_le_two_mul_minDegree_add_one ?_
  decide

private def twoTriangleBridgeFin6 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelTwoTriangleBridgeFin6Adj :
    DecidableRel twoTriangleBridgeFin6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val) ∨ (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2))))

/-- Sharpness witness for Chartrand's theorem: two triangles joined by a bridge on `Fin 6` have
`minDegree = 2` and `Fintype.card (Fin 6) = 6 = 2 * minDegree + 2`, yet are not maximally
edge-connected (`edgeConnectivity = 1 < 2`). -/
theorem not_isMaximallyEdgeConnected_twoTriangleBridge_fin6 :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.minDegree = 2 ∧ ¬ G.IsMaximallyEdgeConnected ∧ G.edgeConnectivity = 1 := by
  refine ⟨twoTriangleBridgeFin6, instDecidableRelTwoTriangleBridgeFin6Adj, ?_⟩
  have hmin : twoTriangleBridgeFin6.minDegree = 2 := by decide
  have hnot : ¬ twoTriangleBridgeFin6.IsMaximallyEdgeConnected := by
    rw [isMaximallyEdgeConnected_iff, hmin, isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
    push Not
    refine ⟨{0, 1, 2}, by decide, by decide, by decide⟩
  have hconn : twoTriangleBridgeFin6.IsEdgeConnected (1 : ℕ) := by
    rw [isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
    decide
  have hle1 : (1 : ℕ∞) ≤ twoTriangleBridgeFin6.edgeConnectivity :=
    isEdgeConnected_iff_le_edgeConnectivity.mp hconn
  have hlt2 : twoTriangleBridgeFin6.edgeConnectivity < 2 := by
    have hlt := (not_isMaximallyEdgeConnected_iff twoTriangleBridgeFin6).mp hnot
    simpa [hmin] using hlt
  have heq : twoTriangleBridgeFin6.edgeConnectivity = 1 := by
    cases h : twoTriangleBridgeFin6.edgeConnectivity with
    | top => simp [h] at hlt2
    | coe n =>
      rw [h] at hle1 hlt2
      norm_cast at hle1 hlt2
      exact congrArg Nat.cast (by omega)
  exact ⟨hmin, hnot, heq⟩

private def twoK5BridgeFin10 : SimpleGraph (Fin 10) where
  Adj u v := u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨ (5 ≤ u.val ∧ 5 ≤ v.val) ∨
    (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelTwoK5BridgeFin10Adj :
    DecidableRel twoK5BridgeFin10.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val) ∨ (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4))))

/-- Sharpness witness for the minimal-cut hypothesis in Hamidoune's lemma: on two `K₅`'s joined by
the bridge `s(4, 5)`, the non-minimal edge-cut `S = {s(0, 1), s(2, 3), s(4, 5)}` has
`S.card = 3 < 4 = δ(G)`, yet the component `{0, 1, 2, 3, 4}` of `G - S` has no interior vertex. -/
theorem exists_isEdgeCut_no_interior_vertex_fin10 :
    ∃ (G : SimpleGraph (Fin 10)) (_ : DecidableRel G.Adj) (S : Finset (Sym2 (Fin 10))),
      G.Connected ∧ G.IsEdgeCut (S : Set (Sym2 (Fin 10))) ∧ S.card < G.minDegree ∧
      ∃ w : Fin 10, ∀ v : Fin 10,
        (G.deleteEdges (S : Set (Sym2 (Fin 10)))).Reachable w v → ∃ e ∈ S, v ∈ e := by
  let S : Finset (Sym2 (Fin 10)) := {s(0, 1), s(2, 3), s(4, 5)}
  refine ⟨twoK5BridgeFin10, instDecidableRelTwoK5BridgeFin10Adj, S, ?_, ?_, ?_, 0, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    have h04 : twoK5BridgeFin10.Reachable 0 4 := Adj.reachable (by decide)
    have h45 : twoK5BridgeFin10.Reachable 4 5 := Adj.reachable (by decide)
    have h05 : twoK5BridgeFin10.Reachable 0 5 := h04.trans h45
    fin_cases v
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact h04
    · exact h05
    · exact h05.trans (Adj.reachable (by decide))
    · exact h05.trans (Adj.reachable (by decide))
    · exact h05.trans (Adj.reachable (by decide))
    · exact h05.trans (Adj.reachable (by decide))
  · refine ⟨fun e he ↦ ?_, fun hpre ↦ ?_⟩
    · simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [twoK5BridgeFin10]
    · obtain ⟨p⟩ := hpre 0 5
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {u : Fin 10 | u.val < 5}
        (by decide) (by decide)
      obtain ⟨hxy, hnotS⟩ := deleteEdges_adj.mp d.adj
      simp only [Set.mem_ofPred_eq] at hd1 hd2
      simp only [twoK5BridgeFin10, ne_eq] at hxy
      rcases hxy.2 with ⟨_, hy'⟩ | ⟨hx', _⟩ | ⟨hx4, hy5⟩ | ⟨hx5, _⟩
      · exact hd2 hy'
      · exact absurd hx' (not_le_of_gt hd1)
      · exact hnotS (by
          have hx : d.fst = 4 := Fin.ext hx4
          have hy : d.snd = 5 := Fin.ext hy5
          simp [S, hx, hy])
      · omega
  · have hcard : S.card = 3 := by decide
    have hmin : 4 ≤ twoK5BridgeFin10.minDegree := by decide
    omega
  · intro v hreach
    have hvlt : v.val < 5 := by
      by_contra hv5
      obtain ⟨d, -, hd1, hd2⟩ := hreach.some.exists_boundary_dart {u : Fin 10 | u.val < 5}
        (by decide) (by simpa using hv5)
      obtain ⟨hxy, hnotS⟩ := deleteEdges_adj.mp d.adj
      simp only [Set.mem_ofPred_eq] at hd1 hd2
      simp only [twoK5BridgeFin10, ne_eq] at hxy
      rcases hxy.2 with ⟨_, hy'⟩ | ⟨hx', _⟩ | ⟨hx4, hy5⟩ | ⟨hx5, _⟩
      · exact hd2 hy'
      · exact absurd hx' (not_le_of_gt hd1)
      · exact hnotS (by
          have hx : d.fst = 4 := Fin.ext hx4
          have hy : d.snd = 5 := Fin.ext hy5
          simp [S, hx, hy])
      · omega
    fin_cases v
    · exact ⟨s(0, 1), by simp [S], by simp⟩
    · exact ⟨s(0, 1), by simp [S], by simp⟩
    · exact ⟨s(2, 3), by simp [S], by simp⟩
    · exact ⟨s(2, 3), by simp [S], by simp⟩
    · exact ⟨s(4, 5), by simp [S], by simp⟩
    all_goals simp at hvlt

end Witnesses

end SimpleGraph
