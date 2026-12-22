/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TightCut
public import PaperLib.Combinatorics.SimpleGraph.MatchingCovered

import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Set.Card

/-!
# Shore Contractions, Separating Cuts, Tight Cuts, Bricks, and Braces

This module develops $C$-contractions, separating cuts, tight cuts, bricks, and braces on
canonical Mathlib/TauCeti simple graphs and multigraphs.

## Main declarations

* **Shore contractions**: `SimpleGraph.shoreContractionVertex`, `SimpleGraph.shoreContraction`,
  `SimpleGraph.vertexSet_shoreContraction`, `SimpleGraph.edgeSet_shoreContraction`,
  `SimpleGraph.shoreContraction_isLink_iff`,
  `SimpleGraph.vertexSet_shoreContraction_of_nonempty`,
  `SimpleGraph.shoreContraction_loopless`, `SimpleGraph.shoreContraction_inc_none_iff`,
  `SimpleGraph.shoreContraction_inc_some_iff`, `SimpleGraph.Connected.shoreContraction`.
* **Separating cuts**: `SimpleGraph.IsSeparatingCut`, `SimpleGraph.isSeparatingCut_def`,
  `SimpleGraph.IsSeparatingCut.compl`,
  `SimpleGraph.isSeparatingCut_iff_forall_exists_isPerfectMatching` (the
  Lucchesi–Carvalho–Kothari–Murty characterization of separating cuts).
* **Tight cuts, bricks, and braces**: `SimpleGraph.IsMatchingTightCut`,
  `SimpleGraph.isMatchingTightCut_def`, `SimpleGraph.IsMatchingTightCut.compl`,
  `SimpleGraph.IsMatchingTightCut.isMatchingCovered`,
  `SimpleGraph.IsMatchingTightCut.isSeparatingCut`,
  `SimpleGraph.isMatchingTightCut_singleton`, `SimpleGraph.IsMatchingTightCut.odd_ncard`,
  `SimpleGraph.IsBipartiteWith.isMatchingTightCut_iff_of_odd` (Lovász's bipartite tight-cut
  characterization), `SimpleGraph.IsBrick`, `SimpleGraph.isBrick_def`, `SimpleGraph.IsBrace`,
  `SimpleGraph.isBrace_def`, `SimpleGraph.Iso.isMatchingTightCut_image_iff`,
  `SimpleGraph.Iso.isBrace_iff`, `SimpleGraph.Iso.isBrick_iff`.
* **Witnesses**: `SimpleGraph.isBrace_cycleGraph_four`,
  `SimpleGraph.exists_isSeparatingCut_not_isMatchingTightCut`.

## References

* Koustav De, *A Tight Lower Bound on Cubic Vertices and Upper Bounds on Thin and Non-thin edges
  in Planar Braces*, arXiv:2510.25188 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph

namespace SimpleGraph

section ShoreContraction

variable {V : Type*} {G : SimpleGraph V} {X : Set V}

/-- Vertex projection collapsing `X : Set V` to `none : Option V` and fixing `v ∉ X` as
`some v`. -/
noncomputable def shoreContractionVertex (X : Set V) (v : V) : Option V := by
  classical exact if v ∈ X then none else some v

@[simp]
theorem shoreContractionVertex_of_mem {v : V} (hv : v ∈ X) :
    shoreContractionVertex X v = none := by
  dsimp [shoreContractionVertex]
  split_ifs; simp_all

@[simp]
theorem shoreContractionVertex_of_notMem {v : V} (hv : v ∉ X) :
    shoreContractionVertex X v = some v := by
  dsimp [shoreContractionVertex]
  split_ifs; simp_all

@[simp]
theorem shoreContractionVertex_eq_none_iff {v : V} :
    shoreContractionVertex X v = none ↔ v ∈ X := by
  dsimp [shoreContractionVertex]
  split_ifs <;> simp_all

@[simp]
theorem shoreContractionVertex_eq_some_iff {u v : V} :
    shoreContractionVertex X u = some v ↔ u ∉ X ∧ u = v := by
  dsimp [shoreContractionVertex]
  split_ifs <;> simp_all

/-- The $C$-contraction multigraph `G / X` obtained by shrinking a vertex subset `X` to `none`,
deleting edges with both endpoints in `X`, and keeping parallel edges across `∂(X)`. -/
noncomputable def shoreContraction (G : SimpleGraph V) (X : Set V) :
    Graph (Option V) (Sym2 V) where
  vertexSet := Set.range (shoreContractionVertex X)
  edgeSet := {e ∈ G.edgeSet | ∃ w ∉ X, w ∈ e}
  IsLink e x y := ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ (u ∉ X ∨ v ∉ X) ∧
    x = shoreContractionVertex X u ∧ y = shoreContractionVertex X v
  isLink_symm := fun e _ ↦ ⟨fun x y ⟨u, v, he, hadj, hout, hx, hy⟩ ↦
    ⟨v, u, he.trans Sym2.eq_swap, hadj.symm, hout.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨a, b, he, _, _, hx, _⟩ ⟨c, d, he', _, _, hv, hw⟩
    rw [he] at he'
    rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hx.trans hv.symm)
    · exact Or.inr (hx.trans hw.symm)
  edge_mem_iff_exists_isLink := fun e ↦ by
    constructor
    · rintro ⟨he, w, hwX, hwe⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp he
        have hout : u ∉ X ∨ v ∉ X := by
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact Or.inl hwX
          · exact Or.inr hwX
        exact ⟨_, _, u, v, rfl, hadj, hout, rfl, rfl⟩
    · rintro ⟨x, y, u, v, rfl, hadj, hout, rfl, rfl⟩
      refine ⟨G.mem_edgeSet.mpr hadj, ?_⟩
      rcases hout with hu | hv
      · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
      · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
  left_mem_of_isLink := fun e x y ⟨u, v, _, _, _, hx, _⟩ ↦ hx ▸ ⟨u, rfl⟩

/-- Characterization of the vertex set of `G.shoreContraction X`. -/
theorem vertexSet_shoreContraction (G : SimpleGraph V) (X : Set V) :
    V(G.shoreContraction X) = Set.range (shoreContractionVertex X) := by
  dsimp [shoreContraction]

/-- Characterization of the edge set of `G.shoreContraction X`. -/
theorem edgeSet_shoreContraction (G : SimpleGraph V) (X : Set V) :
    E(G.shoreContraction X) = {e ∈ G.edgeSet | ∃ w ∉ X, w ∈ e} := by
  dsimp [shoreContraction]

/-- Characterization of link incidence in `G.shoreContraction X`. -/
theorem shoreContraction_isLink_iff (G : SimpleGraph V) (X : Set V) (e : Sym2 V)
    (x y : Option V) :
    (G.shoreContraction X).IsLink e x y ↔
      ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ (u ∉ X ∨ v ∉ X) ∧
        x = shoreContractionVertex X u ∧ y = shoreContractionVertex X v := by
  dsimp [shoreContraction]
  rfl

/-- When `X` is nonempty, the vertex set of `G.shoreContraction X` is
`insert none (some '' Xᶜ)`. -/
theorem vertexSet_shoreContraction_of_nonempty (G : SimpleGraph V) {X : Set V}
    (hX : X.Nonempty) :
    V(G.shoreContraction X) = insert none (some '' Xᶜ) := by
  ext x
  rw [vertexSet_shoreContraction]
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv : v ∈ X
    · exact Or.inl (shoreContractionVertex_of_mem hv)
    · exact Or.inr ⟨v, hv, (shoreContractionVertex_of_notMem hv).symm⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · obtain ⟨u, hu⟩ := hX
      exact ⟨u, shoreContractionVertex_of_mem hu⟩
    · exact ⟨v, shoreContractionVertex_of_notMem hv⟩

/-- Every shore contraction is loopless. -/
theorem shoreContraction_loopless (G : SimpleGraph V) (X : Set V) :
    (G.shoreContraction X).Loopless := by
  rw [Graph.loopless_iff_forall_ne_of_adj]
  rintro x y ⟨e, hlink⟩ hxy
  rw [shoreContraction_isLink_iff] at hlink
  obtain ⟨u, v, _, hadj, hout, rfl, rfl⟩ := hlink
  have huv : u ≠ v := hadj.ne
  rcases hout with hu | hv
  · rw [shoreContractionVertex_of_notMem hu] at hxy
    have hv' : v ∉ X := by
      intro hvX
      rw [shoreContractionVertex_of_mem hvX] at hxy
      cases hxy
    rw [shoreContractionVertex_of_notMem hv'] at hxy
    exact huv (Option.some.inj hxy)
  · rw [shoreContractionVertex_of_notMem hv] at hxy
    have hu' : u ∉ X := by
      intro huX
      rw [shoreContractionVertex_of_mem huX] at hxy
      cases hxy
    rw [shoreContractionVertex_of_notMem hu'] at hxy
    exact huv (Option.some.inj hxy)

/-- An edge in `G.shoreContraction X` is incident to `none` if and only if it belongs to the
edge boundary `G.edgeBoundary X`. -/
theorem shoreContraction_inc_none_iff (G : SimpleGraph V) (X : Set V) (e : Sym2 V) :
    (G.shoreContraction X).Inc e none ↔ e ∈ G.edgeBoundary X := by
  constructor
  · rintro ⟨y, hlink⟩
    rw [shoreContraction_isLink_iff] at hlink
    obtain ⟨u, v, rfl, hadj, hout, hnone, _⟩ := hlink
    have hu : u ∈ X := shoreContractionVertex_eq_none_iff.mp hnone.symm
    have hv : v ∉ X := hout.resolve_left (not_not.mpr hu)
    exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj, Or.inl ⟨hu, hv⟩⟩
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := sym2_mem_edgeBoundary_iff.mp he
      · refine ⟨shoreContractionVertex X v, (shoreContraction_isLink_iff _ _ _ _ _).mpr ?_⟩
        exact ⟨u, v, rfl, hadj, Or.inr hv, (shoreContractionVertex_of_mem hu).symm, rfl⟩
      · refine ⟨shoreContractionVertex X u, (shoreContraction_isLink_iff _ _ _ _ _).mpr ?_⟩
        exact ⟨v, u, Sym2.eq_swap, hadj.symm, Or.inr hu,
          (shoreContractionVertex_of_mem hv).symm, rfl⟩

/-- An edge in `G.shoreContraction X` is incident to `some v` if and only if `v ∉ X`,
`e ∈ G.edgeSet`, and `v ∈ e`. -/
theorem shoreContraction_inc_some_iff (G : SimpleGraph V) (X : Set V) (e : Sym2 V) (v : V) :
    (G.shoreContraction X).Inc e (some v) ↔ v ∉ X ∧ e ∈ G.edgeSet ∧ v ∈ e := by
  constructor
  · rintro ⟨y, hlink⟩
    rw [shoreContraction_isLink_iff] at hlink
    obtain ⟨a, b, rfl, hadj, _, hsome, _⟩ := hlink
    obtain ⟨ha, rfl⟩ := shoreContractionVertex_eq_some_iff.mp hsome.symm
    exact ⟨ha, G.mem_edgeSet.mpr hadj, Sym2.mem_mk_left a b⟩
  · rintro ⟨hvX, he, hve⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeSet.mp he
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · refine ⟨shoreContractionVertex X b, (shoreContraction_isLink_iff _ _ _ _ _).mpr ?_⟩
        exact ⟨v, b, rfl, hadj, Or.inl hvX, (shoreContractionVertex_of_notMem hvX).symm, rfl⟩
      · refine ⟨shoreContractionVertex X a, (shoreContraction_isLink_iff _ _ _ _ _).mpr ?_⟩
        exact ⟨v, a, Sym2.eq_swap, hadj.symm, Or.inl hvX,
          (shoreContractionVertex_of_notMem hvX).symm, rfl⟩

/-- Any shore contraction of a connected simple graph is connected. -/
theorem Connected.shoreContraction (hG : G.Connected) (X : Set V) :
    (G.shoreContraction X).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨⟨shoreContractionVertex X v₀, by rw [vertexSet_shoreContraction]; exact ⟨v₀, rfl⟩⟩, ?_⟩
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
  obtain ⟨w⟩ := hG.preconnected u v
  induction w with
  | nil =>
    exact Graph.Reachable.refl (by rw [vertexSet_shoreContraction]; exact ⟨_, rfl⟩)
  | @cons a b c hab q ih =>
    have hstep : (G.shoreContraction X).Reachable
        (shoreContractionVertex X a) (shoreContractionVertex X b) := by
      by_cases ha : a ∈ X
      · by_cases hb : b ∈ X
        · rw [shoreContractionVertex_of_mem ha, shoreContractionVertex_of_mem hb]
          exact Graph.Reachable.refl
            (by rw [vertexSet_shoreContraction]; exact ⟨a, shoreContractionVertex_of_mem ha⟩)
        · have hlink : (G.shoreContraction X).IsLink s(a, b)
              (shoreContractionVertex X a) (shoreContractionVertex X b) :=
            (shoreContraction_isLink_iff _ _ _ _ _).mpr
              ⟨a, b, rfl, hab, Or.inr hb, rfl, rfl⟩
          exact Graph.IsLink.reachable hlink
      · have hlink : (G.shoreContraction X).IsLink s(a, b)
            (shoreContractionVertex X a) (shoreContractionVertex X b) :=
          (shoreContraction_isLink_iff _ _ _ _ _).mpr
            ⟨a, b, rfl, hab, Or.inl ha, rfl, rfl⟩
        exact Graph.IsLink.reachable hlink
    exact hstep.trans ih

end ShoreContraction

section SeparatingCuts

variable {V : Type*} {G : SimpleGraph V} {X : Set V}

/-- An edge cut `∂(X)` of a matching covered graph `G` is **separating** if both shores are
nonempty and both $C$-contractions `G / X` and `G / Xᶜ` are matching covered. -/
def IsSeparatingCut (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsMatchingCovered ∧ X.Nonempty ∧ Xᶜ.Nonempty ∧
    (G.shoreContraction X).IsMatchingCovered ∧ (G.shoreContraction Xᶜ).IsMatchingCovered

/-- Unfolding lemma for `SimpleGraph.IsSeparatingCut`. -/
theorem isSeparatingCut_def (G : SimpleGraph V) (X : Set V) :
    G.IsSeparatingCut X ↔
      G.IsMatchingCovered ∧ X.Nonempty ∧ Xᶜ.Nonempty ∧
        (G.shoreContraction X).IsMatchingCovered ∧ (G.shoreContraction Xᶜ).IsMatchingCovered :=
  Iff.rfl

/-- Complementing the shore preserves separating cuts. -/
theorem IsSeparatingCut.compl (hX : G.IsSeparatingCut X) : G.IsSeparatingCut Xᶜ := by
  refine ⟨hX.1, hX.2.2.1, ?_, hX.2.2.2.2, ?_⟩
  · simpa using hX.2.1
  · simpa using hX.2.2.2.1

private lemma shoreContraction_edgeSet_subset (G : SimpleGraph V) (X : Set V) :
    E(G.shoreContraction X) ⊆ G.edgeSet := by
  intro e he
  rw [edgeSet_shoreContraction] at he
  exact he.1

private lemma edge_mem_edgeBoundary_of_mem_contraction {G : SimpleGraph V} {X : Set V}
    {e : E(G.shoreContraction X)} {v : V} (hvX : v ∈ X) (hve : v ∈ e.val) :
    e.val ∈ G.edgeBoundary X := by
  rcases e with ⟨ed, hed⟩
  rw [edgeSet_shoreContraction] at hed
  obtain ⟨heG, w, hwX, hwe⟩ := hed
  induction ed using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp heG
    rcases Sym2.mem_iff.mp hwe with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact False.elim (hwX hvX)
    · exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj, Or.inr ⟨hvX, hwX⟩⟩
    · exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj, Or.inl ⟨hvX, hwX⟩⟩
    · exact False.elim (hwX hvX)

private lemma mem_edgeSet_shoreContraction_of_mem_edgeBoundary {G : SimpleGraph V} {X : Set V}
    {f : Sym2 V} (hf : f ∈ G.edgeBoundary X) :
    f ∈ E(G.shoreContraction X) ∧ f ∈ E(G.shoreContraction Xᶜ) := by
  rw [edgeSet_shoreContraction, edgeSet_shoreContraction]
  induction f using Sym2.ind with
  | _ u v =>
    obtain ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := sym2_mem_edgeBoundary_iff.mp hf
    · exact ⟨⟨G.mem_edgeSet.mpr hadj, v, hv, Sym2.mem_mk_right u v⟩,
        ⟨G.mem_edgeSet.mpr hadj, u, not_not.mpr hu, Sym2.mem_mk_left u v⟩⟩
    · exact ⟨⟨G.mem_edgeSet.mpr hadj, u, hu, Sym2.mem_mk_left u v⟩,
        ⟨G.mem_edgeSet.mpr hadj, v, not_not.mpr hv, Sym2.mem_mk_right u v⟩⟩

private lemma perfectMatching_of_shoreContraction_pair (G : SimpleGraph V) (X : Set V)
    {M₁ : Set E(G.shoreContraction X)} {M₂ : Set E(G.shoreContraction Xᶜ)}
    (hM₁ : (G.shoreContraction X).IsPerfectMatching M₁)
    (hM₂ : (G.shoreContraction Xᶜ).IsPerfectMatching M₂)
    {f : Sym2 V} (hf : f ∈ G.edgeBoundary X)
    (hf₁ : f ∈ Subtype.val '' M₁) (hf₂ : f ∈ Subtype.val '' M₂) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      M.edgeSet = (Subtype.val '' M₁) ∪ (Subtype.val '' M₂) ∧
      M.edgeSet ∩ G.edgeBoundary X = {f} := by
  classical
  have hM₁' := Graph.isPerfectMatching_def.mp hM₁
  have hM₂' := Graph.isPerfectMatching_def.mp hM₂
  let E₁ : Set (Sym2 V) := Subtype.val '' M₁
  let E₂ : Set (Sym2 V) := Subtype.val '' M₂
  have hE₁_edge : E₁ ⊆ G.edgeSet := by
    rintro _ ⟨e, _, rfl⟩
    exact shoreContraction_edgeSet_subset G X e.property
  have hE₂_edge : E₂ ⊆ G.edgeSet := by
    rintro _ ⟨e, _, rfl⟩
    exact shoreContraction_edgeSet_subset G Xᶜ e.property
  have hf_unique₁ : ∀ e ∈ E₁, e ∈ G.edgeBoundary X → e = f := by
    rintro _ ⟨e, heM₁, rfl⟩ heB
    have hinc_e : (G.shoreContraction X).Inc e.val none :=
      (shoreContraction_inc_none_iff G X e.val).mpr heB
    obtain ⟨f', hf'M₁, rfl⟩ := hf₁
    have hinc_f : (G.shoreContraction X).Inc f'.val none :=
      (shoreContraction_inc_none_iff G X f'.val).mpr hf
    exact congrArg Subtype.val (hM₁'.1.eq_of_inc heM₁ hf'M₁ hinc_e hinc_f)
  have hf_unique₂ : ∀ e ∈ E₂, e ∈ G.edgeBoundary X → e = f := by
    rintro _ ⟨e, heM₂, rfl⟩ heB
    have hinc_e : (G.shoreContraction Xᶜ).Inc e.val none :=
      (shoreContraction_inc_none_iff G Xᶜ e.val).mpr (by rwa [edgeBoundary_compl])
    obtain ⟨f', hf'M₂, rfl⟩ := hf₂
    have hinc_f : (G.shoreContraction Xᶜ).Inc f'.val none :=
      (shoreContraction_inc_none_iff G Xᶜ f'.val).mpr (by rwa [edgeBoundary_compl])
    exact congrArg Subtype.val (hM₂'.1.eq_of_inc heM₂ hf'M₂ hinc_e hinc_f)
  have hE₁_disj : E₁.Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    by_cases hvX : v ∈ X
    · have h1B := edge_mem_edgeBoundary_of_mem_contraction hvX hv₁
      have h2B := edge_mem_edgeBoundary_of_mem_contraction hvX hv₂
      exact hne ((hf_unique₁ e₁.val ⟨e₁, he₁, rfl⟩ h1B).trans
        (hf_unique₁ e₂.val ⟨e₂, he₂, rfl⟩ h2B).symm)
    · have h1E := shoreContraction_edgeSet_subset G X e₁.property
      have h2E := shoreContraction_edgeSet_subset G X e₂.property
      have hinc₁ := (shoreContraction_inc_some_iff G X e₁.val v).mpr ⟨hvX, h1E, hv₁⟩
      have hinc₂ := (shoreContraction_inc_some_iff G X e₂.val v).mpr ⟨hvX, h2E, hv₂⟩
      exact hne (congrArg Subtype.val (hM₁'.1.eq_of_inc he₁ he₂ hinc₁ hinc₂))
  have hE₂_disj : E₂.Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    by_cases hvXc : v ∈ Xᶜ
    · have h1B : e₁.val ∈ G.edgeBoundary X := by
        rw [← edgeBoundary_compl]
        exact edge_mem_edgeBoundary_of_mem_contraction hvXc hv₁
      have h2B : e₂.val ∈ G.edgeBoundary X := by
        rw [← edgeBoundary_compl]
        exact edge_mem_edgeBoundary_of_mem_contraction hvXc hv₂
      exact hne ((hf_unique₂ e₁.val ⟨e₁, he₁, rfl⟩ h1B).trans
        (hf_unique₂ e₂.val ⟨e₂, he₂, rfl⟩ h2B).symm)
    · have h1E := shoreContraction_edgeSet_subset G Xᶜ e₁.property
      have h2E := shoreContraction_edgeSet_subset G Xᶜ e₂.property
      have hinc₁ := (shoreContraction_inc_some_iff G Xᶜ e₁.val v).mpr ⟨hvXc, h1E, hv₁⟩
      have hinc₂ := (shoreContraction_inc_some_iff G Xᶜ e₂.val v).mpr ⟨hvXc, h2E, hv₂⟩
      exact hne (congrArg Subtype.val (hM₂'.1.eq_of_inc he₁ he₂ hinc₁ hinc₂))
  have hcross_disj : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → Disjoint (e₁ : Set V) (e₂ : Set V) := by
    rintro _ ⟨e₁', he₁', rfl⟩ _ ⟨e₂', he₂', rfl⟩ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    by_cases hvX : v ∈ X
    · have h1B : e₁'.val ∈ G.edgeBoundary X := edge_mem_edgeBoundary_of_mem_contraction hvX hv₁
      have heq1 : e₁'.val = f := hf_unique₁ e₁'.val ⟨e₁', he₁', rfl⟩ h1B
      obtain ⟨f', hf'M₂, hfeq⟩ := hf₂
      have hv_f : v ∈ f'.val := hfeq.symm ▸ heq1 ▸ hv₁
      have hfE := shoreContraction_edgeSet_subset G Xᶜ f'.property
      have h2E := shoreContraction_edgeSet_subset G Xᶜ e₂'.property
      have hinc_f := (shoreContraction_inc_some_iff G Xᶜ f'.val v).mpr
        ⟨not_not.mpr hvX, hfE, hv_f⟩
      have hinc_2 := (shoreContraction_inc_some_iff G Xᶜ e₂'.val v).mpr
        ⟨not_not.mpr hvX, h2E, hv₂⟩
      have hsub := congrArg Subtype.val (hM₂'.1.eq_of_inc hf'M₂ he₂' hinc_f hinc_2)
      exact hne (heq1.trans (hfeq ▸ hsub))
    · have hvXc : v ∈ Xᶜ := hvX
      have h2B : e₂'.val ∈ G.edgeBoundary X := by
        rw [← edgeBoundary_compl]
        exact edge_mem_edgeBoundary_of_mem_contraction hvXc hv₂
      have heq2 : e₂'.val = f := hf_unique₂ e₂'.val ⟨e₂', he₂', rfl⟩ h2B
      obtain ⟨f', hf'M₁, hfeq⟩ := hf₁
      have hv_f : v ∈ f'.val := hfeq.symm ▸ heq2 ▸ hv₂
      have hfE := shoreContraction_edgeSet_subset G X f'.property
      have h1E := shoreContraction_edgeSet_subset G X e₁'.property
      have hinc_1 := (shoreContraction_inc_some_iff G X e₁'.val v).mpr ⟨hvX, h1E, hv₁⟩
      have hinc_f := (shoreContraction_inc_some_iff G X f'.val v).mpr ⟨hvX, hfE, hv_f⟩
      have hsub := congrArg Subtype.val (hM₁'.1.eq_of_inc he₁' hf'M₁ hinc_1 hinc_f)
      exact hne (hsub.trans (hfeq.trans heq2.symm))
  have hPM : G.IsPerfectMatchingSet (E₁ ∪ E₂) := by
    rw [isPerfectMatchingSet_iff]
    refine ⟨⟨Set.union_subset hE₁_edge hE₂_edge, ?_⟩, fun v ↦ ?_⟩
    · intro e₁ he₁ e₂ he₂ hne
      rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
      · exact hE₁_disj h1 h2 hne
      · exact hcross_disj e₁ h1 e₂ h2 hne
      · exact (hcross_disj e₂ h2 e₁ h1 hne.symm).symm
      · exact hE₂_disj h1 h2 hne
    · by_cases hv : v ∈ X
      · have hmem : some v ∈ V(G.shoreContraction Xᶜ) := by
          rw [vertexSet_shoreContraction]
          exact ⟨v, shoreContractionVertex_of_notMem (not_not.mpr hv)⟩
        obtain ⟨e, heM₂, hinc⟩ := hM₂'.2 ⟨some v, hmem⟩
        have hve := ((shoreContraction_inc_some_iff G Xᶜ e.val v).mp hinc).2.2
        exact ⟨e.val, Or.inr ⟨e, heM₂, rfl⟩, hve⟩
      · have hmem : some v ∈ V(G.shoreContraction X) := by
          rw [vertexSet_shoreContraction]
          exact ⟨v, shoreContractionVertex_of_notMem hv⟩
        obtain ⟨e, heM₁, hinc⟩ := hM₁'.2 ⟨some v, hmem⟩
        have hve := ((shoreContraction_inc_some_iff G X e.val v).mp hinc).2.2
        exact ⟨e.val, Or.inl ⟨e, heM₁, rfl⟩, hve⟩
  obtain ⟨M, hM, hMeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hPM
  refine ⟨M, hM, hMeq, ?_⟩
  ext e
  rw [hMeq]
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he | he, heB⟩
    · exact hf_unique₁ e he heB
    · exact hf_unique₂ e he heB
  · rintro rfl
    exact ⟨Or.inl hf₁, hf⟩

private lemma shoreContraction_isMatchingCovered_of_sep (hG : G.IsMatchingCovered)
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty)
    (hsep : ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet ∧
      (M.edgeSet ∩ G.edgeBoundary X).ncard = 1) :
    (G.shoreContraction X).IsMatchingCovered := by
  classical
  rw [Graph.isMatchingCovered_iff]
  refine ⟨hG.connected.shoreContraction X, ?_, ?_⟩
  · obtain ⟨e, he⟩ := edgeBoundary_nonempty_of_connected hG.connected hX hXc
    rw [edgeSet_shoreContraction]
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := sym2_mem_edgeBoundary_iff.mp he
      · exact ⟨s(u, v), G.mem_edgeSet.mpr hadj, v, hv, Sym2.mem_mk_right u v⟩
      · exact ⟨s(u, v), G.mem_edgeSet.mpr hadj, u, hu, Sym2.mem_mk_left u v⟩
  · intro ⟨e, he⟩
    have heG := shoreContraction_edgeSet_subset G X he
    obtain ⟨M, hM, heM, hcard⟩ := hsep e heG
    have hPM := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
    rw [isPerfectMatchingSet_iff] at hPM
    let M₁ : Set E(G.shoreContraction X) := {f | f.val ∈ M.edgeSet}
    refine ⟨M₁, ?_, heM⟩
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f _ x hloop
      exact (shoreContraction_loopless G X).not_isLoopAt f.val x hloop
    · intro f₁ hf₁ f₂ hf₂ hne x ⟨hx₁, hx₂⟩
      rcases x with _ | v
      · have h1B := (shoreContraction_inc_none_iff G X f₁.val).mp hx₁
        have h2B := (shoreContraction_inc_none_iff G X f₂.val).mp hx₂
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
        have hf1_eq : f₁.val = a := by
          have : f₁.val ∈ M.edgeSet ∩ G.edgeBoundary X := ⟨hf₁, h1B⟩
          rwa [ha, Set.mem_singleton_iff] at this
        have hf2_eq : f₂.val = a := by
          have : f₂.val ∈ M.edgeSet ∩ G.edgeBoundary X := ⟨hf₂, h2B⟩
          rwa [ha, Set.mem_singleton_iff] at this
        exact hne (Subtype.ext (hf1_eq.trans hf2_eq.symm))
      · have hv₁ := (shoreContraction_inc_some_iff G X f₁.val v).mp hx₁
        have hv₂ := (shoreContraction_inc_some_iff G X f₂.val v).mp hx₂
        exact hne (Subtype.ext (hPM.1.eq_of_mem_of_mem hf₁ hf₂ hv₁.2.2 hv₂.2.2))
    · rintro ⟨x, hx⟩
      rw [vertexSet_shoreContraction_of_nonempty G hX] at hx
      rcases hx with rfl | ⟨v, hvXc, rfl⟩
      · have hne0 : (M.edgeSet ∩ G.edgeBoundary X).ncard ≠ 0 := by omega
        obtain ⟨f, hfM, hfB⟩ := Set.nonempty_of_ncard_ne_zero hne0
        have hfE : f ∈ E(G.shoreContraction X) :=
          (mem_edgeSet_shoreContraction_of_mem_edgeBoundary hfB).1
        exact ⟨⟨f, hfE⟩, hfM, (shoreContraction_inc_none_iff G X f).mpr hfB⟩
      · obtain ⟨f, hfM, hfv⟩ := hPM.2 v
        have hfG : f ∈ G.edgeSet := M.edgeSet_subset hfM
        have hfE : f ∈ E(G.shoreContraction X) := by
          rw [edgeSet_shoreContraction]
          exact ⟨hfG, v, hvXc, hfv⟩
        exact ⟨⟨f, hfE⟩, hfM, (shoreContraction_inc_some_iff G X f v).mpr ⟨hvXc, hfG, hfv⟩⟩

/-- **Lucchesi–Carvalho–Kothari–Murty Characterization of Separating Cuts**: a cut `∂(X)` of a
matching covered simple graph `G` is separating if and only if every edge of `G` belongs to a
perfect matching meeting `∂(X)` in exactly one edge. -/
theorem isSeparatingCut_iff_forall_exists_isPerfectMatching (hG : G.IsMatchingCovered)
    (X : Set V) :
    G.IsSeparatingCut X ↔
      ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet ∧
        (M.edgeSet ∩ G.edgeBoundary X).ncard = 1 := by
  constructor
  · intro hsep e heG
    obtain ⟨_, hX, hXc, hC₁, hC₂⟩ := hsep
    by_cases heB : e ∈ G.edgeBoundary X
    · obtain ⟨he₁, he₂⟩ := mem_edgeSet_shoreContraction_of_mem_edgeBoundary heB
      obtain ⟨M₁, hM₁, heM₁⟩ := hC₁.exists_isPerfectMatching ⟨e, he₁⟩
      obtain ⟨M₂, hM₂, heM₂⟩ := hC₂.exists_isPerfectMatching ⟨e, he₂⟩
      obtain ⟨M, hM, hMeq, hMinter⟩ := perfectMatching_of_shoreContraction_pair G X hM₁ hM₂ heB
        ⟨⟨e, he₁⟩, heM₁, rfl⟩ ⟨⟨e, he₂⟩, heM₂, rfl⟩
      exact ⟨M, hM, hMeq ▸ Or.inl ⟨⟨e, he₁⟩, heM₁, rfl⟩, by rw [hMinter, Set.ncard_singleton]⟩
    · by_cases he₁ : ∃ w ∉ X, w ∈ e
      · have heE₁ : e ∈ E(G.shoreContraction X) := by
          rw [edgeSet_shoreContraction]
          exact ⟨heG, he₁⟩
        obtain ⟨M₁, hM₁, heM₁⟩ := hC₁.exists_isPerfectMatching ⟨e, heE₁⟩
        have hnone : none ∈ V(G.shoreContraction X) := by
          rw [vertexSet_shoreContraction_of_nonempty G hX]
          exact Or.inl rfl
        obtain ⟨f, hfM₁, hf_none⟩ := (Graph.isPerfectMatching_def.mp hM₁).2 ⟨none, hnone⟩
        have hfB : f.val ∈ G.edgeBoundary X := (shoreContraction_inc_none_iff G X f.val).mp hf_none
        have hfE₂ : f.val ∈ E(G.shoreContraction Xᶜ) :=
          (mem_edgeSet_shoreContraction_of_mem_edgeBoundary hfB).2
        obtain ⟨M₂, hM₂, hfM₂⟩ := hC₂.exists_isPerfectMatching ⟨f.val, hfE₂⟩
        obtain ⟨M, hM, hMeq, hMinter⟩ := perfectMatching_of_shoreContraction_pair G X hM₁ hM₂ hfB
          ⟨f, hfM₁, rfl⟩ ⟨⟨f.val, hfE₂⟩, hfM₂, rfl⟩
        exact ⟨M, hM, hMeq ▸ Or.inl ⟨⟨e, heE₁⟩, heM₁, rfl⟩, by rw [hMinter, Set.ncard_singleton]⟩
      · have heE₂ : e ∈ E(G.shoreContraction Xᶜ) := by
          rw [edgeSet_shoreContraction]
          refine ⟨heG, ?_⟩
          induction e using Sym2.ind with
          | _ u v =>
            refine ⟨u, ?_, Sym2.mem_mk_left u v⟩
            intro huXc
            exact he₁ ⟨u, huXc, Sym2.mem_mk_left u v⟩
        obtain ⟨M₂, hM₂, heM₂⟩ := hC₂.exists_isPerfectMatching ⟨e, heE₂⟩
        have hnone : none ∈ V(G.shoreContraction Xᶜ) := by
          rw [vertexSet_shoreContraction_of_nonempty G hXc]
          exact Or.inl rfl
        obtain ⟨f, hfM₂, hf_none⟩ := (Graph.isPerfectMatching_def.mp hM₂).2 ⟨none, hnone⟩
        have hfB : f.val ∈ G.edgeBoundary X := by
          rw [← edgeBoundary_compl]
          exact (shoreContraction_inc_none_iff G Xᶜ f.val).mp hf_none
        have hfE₁ : f.val ∈ E(G.shoreContraction X) :=
          (mem_edgeSet_shoreContraction_of_mem_edgeBoundary hfB).1
        obtain ⟨M₁, hM₁, hfM₁⟩ := hC₁.exists_isPerfectMatching ⟨f.val, hfE₁⟩
        obtain ⟨M, hM, hMeq, hMinter⟩ := perfectMatching_of_shoreContraction_pair G X hM₁ hM₂ hfB
          ⟨⟨f.val, hfE₁⟩, hfM₁, rfl⟩ ⟨f, hfM₂, rfl⟩
        exact ⟨M, hM, hMeq ▸ Or.inr ⟨⟨e, heE₂⟩, heM₂, rfl⟩, by rw [hMinter, Set.ncard_singleton]⟩
  · intro hforall
    obtain ⟨e₀, he₀⟩ := hG.edgeSet_nonempty
    obtain ⟨M₀, _, _, hcard₀⟩ := hforall e₀ he₀
    have hBne : (G.edgeBoundary X).Nonempty := by
      have hne0 : (M₀.edgeSet ∩ G.edgeBoundary X).ncard ≠ 0 := by omega
      obtain ⟨f, _, hfB⟩ := Set.nonempty_of_ncard_ne_zero hne0
      exact ⟨f, hfB⟩
    obtain ⟨f, hfB⟩ := hBne
    obtain ⟨u, hu, v, hv, _⟩ := (mem_edgeBoundary_iff.mp hfB).2
    have hX : X.Nonempty := ⟨u, hu⟩
    have hXc : Xᶜ.Nonempty := ⟨v, hv⟩
    refine ⟨hG, hX, hXc,
      shoreContraction_isMatchingCovered_of_sep hG hX hXc hforall,
      shoreContraction_isMatchingCovered_of_sep hG hXc (by simpa using hX) fun e he ↦ ?_⟩
    simpa [edgeBoundary_compl] using hforall e he

end SeparatingCuts

section TightCutsBricksBraces

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {X A B : Set V}

/-- An edge cut `∂(X)` of a matching covered graph `G` is a **(matching) tight cut** if both
shores `X` and `Xᶜ` are nonempty and every perfect matching of `G` meets `∂(X)` in exactly one
edge. -/
def IsMatchingTightCut (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsMatchingCovered ∧ X.Nonempty ∧ Xᶜ.Nonempty ∧
    ∀ M : G.Subgraph, M.IsPerfectMatching → (M.edgeSet ∩ G.edgeBoundary X).ncard = 1

/-- Unfolding characterization of `SimpleGraph.IsMatchingTightCut`. -/
theorem isMatchingTightCut_def (G : SimpleGraph V) (X : Set V) :
    G.IsMatchingTightCut X ↔
      G.IsMatchingCovered ∧ X.Nonempty ∧ Xᶜ.Nonempty ∧
        ∀ M : G.Subgraph, M.IsPerfectMatching → (M.edgeSet ∩ G.edgeBoundary X).ncard = 1 :=
  Iff.rfl

/-- Complementing a shore preserves tight cuts. -/
theorem IsMatchingTightCut.compl (hX : G.IsMatchingTightCut X) : G.IsMatchingTightCut Xᶜ := by
  refine ⟨hX.1, hX.2.2.1, ?_, fun M hM ↦ ?_⟩
  · simpa using hX.2.1
  · rw [edgeBoundary_compl]; exact hX.2.2.2 M hM

/-- A matching tight cut is matching covered. -/
theorem IsMatchingTightCut.isMatchingCovered (hX : G.IsMatchingTightCut X) : G.IsMatchingCovered :=
  hX.1

/-- Every matching tight cut is a separating cut. -/
theorem IsMatchingTightCut.isSeparatingCut (hX : G.IsMatchingTightCut X) :
    G.IsSeparatingCut X := by
  rw [isSeparatingCut_iff_forall_exists_isPerfectMatching hX.1]
  intro e he
  obtain ⟨M, hM, heM⟩ := hX.1.exists_isPerfectMatching_of_mem he
  exact ⟨M, hM, heM, hX.2.2.2 M hM⟩

/-- On a finite vertex set, every singleton cut `{v}` (`2 ≤ Nat.card V`) is a tight cut. -/
theorem isMatchingTightCut_singleton (hG : G.IsMatchingCovered) [Finite V] (v : V) :
    G.IsMatchingTightCut {v} := by
  have h2 := hG.two_le_card
  have hc : ({v}ᶜ : Set V).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    have hcard : Nat.card V = 1 := by
      rw [← Set.ncard_univ, ← hempty, Set.ncard_singleton]
    omega
  refine ⟨hG, Set.singleton_nonempty v, hc, fun M hM ↦ ?_⟩
  have hPM := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
  rw [isPerfectMatchingSet_iff] at hPM
  obtain ⟨ed, hedM, hved⟩ := hPM.2 v
  have hinter : M.edgeSet ∩ G.edgeBoundary {v} = {ed} := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hfM, hfB⟩
      induction f using Sym2.ind with
      | _ a b =>
        obtain ⟨_, ⟨ha, _⟩ | ⟨hb, _⟩⟩ := sym2_mem_edgeBoundary_iff.mp hfB
        · have : a = v := ha
          subst this
          exact hPM.1.eq_of_mem_of_mem hfM hedM (Sym2.mem_mk_left _ _) hved
        · have : b = v := hb
          subst this
          exact hPM.1.eq_of_mem_of_mem hfM hedM (Sym2.mem_mk_right _ _) hved
    · rintro rfl
      refine ⟨hedM, ?_⟩
      induction f using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp (M.edgeSet_subset hedM)
        rcases Sym2.mem_iff.mp hved with rfl | rfl
        · exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj, Or.inl ⟨rfl, hadj.ne.symm⟩⟩
        · exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj, Or.inr ⟨rfl, hadj.ne⟩⟩
  rw [hinter, Set.ncard_singleton]

/-- Every tight cut of a finite matching covered graph has odd shore cardinality. -/
theorem IsMatchingTightCut.odd_ncard [Finite V] (hX : G.IsMatchingTightCut X) : Odd X.ncard := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨M, hM⟩ := hX.1.exists_isPerfectMatching
  have hPM := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
  rw [isPerfectMatchingSet_iff] at hPM
  have hcard1 := hX.2.2.2 M hM
  have hne0 : (M.edgeSet ∩ G.edgeBoundary X).ncard ≠ 0 := by omega
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero hne0
  have hunique : M.edgeSet ∩ G.edgeBoundary X = {e₀} := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard1
    have heq : e₀ = a := by simpa [ha] using he₀
    rwa [heq]
  let f : V → Sym2 V := fun v ↦ Classical.choose (hPM.2 v)
  have hf_mem : ∀ v, f v ∈ M.edgeSet ∧ v ∈ f v := fun v ↦ Classical.choose_spec (hPM.2 v)
  have hf_eq : ∀ {v e}, e ∈ M.edgeSet → v ∈ e → f v = e := fun he hv ↦
    hPM.1.eq_of_mem_of_mem (hf_mem _).1 he (hf_mem _).2 hv
  have hf_other : ∀ v : V, ∃! w : V, w ≠ v ∧ f v = s(v, w) := by
    intro v
    obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
    have hfe : f v = s(v, w) := hf_eq hw (Sym2.mem_mk_left v w)
    refine ⟨w, ⟨hw.ne.symm, hfe⟩, fun w' ⟨hwne, hfe'⟩ ↦ ?_⟩
    rw [hfe'] at hfe
    rcases Sym2.eq_iff.mp hfe with ⟨_, rfl⟩ | ⟨hvw, _⟩
    · rfl
    · exact False.elim (hw.ne hvw)
  let τ : V → V := fun v ↦ Classical.choose (hf_other v)
  have hτ_spec : ∀ v, τ v ≠ v ∧ f v = s(v, τ v) := fun v ↦
    (Classical.choose_spec (hf_other v)).1
  have hτ_invol : Function.Involutive τ := by
    intro v
    have h1 := hτ_spec v
    have h2 := hτ_spec (τ v)
    have hfe : f (τ v) = f v := hf_eq (hf_mem v).1 (by rw [h1.2]; exact Sym2.mem_mk_right v _)
    rw [h1.2, h2.2] at hfe
    rcases Sym2.eq_iff.mp hfe with ⟨hvv, _⟩ | ⟨_, hret⟩
    · exact False.elim (h1.1 hvv)
    · exact hret
  let Xfin : Finset V := X.toFinset
  let Xint : Finset V := Xfin.filter (fun x ↦ τ x ∈ X)
  let Xbnd : Finset V := Xfin.filter (fun x ↦ τ x ∉ X)
  have hpart : Xint.card + Xbnd.card = Xfin.card :=
    Finset.card_filter_add_card_filter_not (fun x ↦ τ x ∈ X)
  have hXbnd_card : Xbnd.card = 1 := by
    have he₀_mem : e₀ ∈ M.edgeSet ∧ e₀ ∈ G.edgeBoundary X := by
      have : e₀ ∈ ({e₀} : Set (Sym2 V)) := rfl
      rwa [← hunique] at this
    have hex_end : ∃ u v : V, e₀ = s(u, v) ∧ G.Adj u v ∧ u ∈ X ∧ v ∉ X := by
      induction e₀ using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj', ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := sym2_mem_edgeBoundary_iff.mp he₀_mem.2
        · exact ⟨a, b, rfl, hadj', ha, hb⟩
        · exact ⟨b, a, Sym2.eq_swap, hadj'.symm, hb, ha⟩
    obtain ⟨u, v, he₀_eq, hadj', hu, hv⟩ := hex_end
    have hτu : τ u = v := by
      have hfu : f u = s(u, v) := hf_eq (he₀_eq ▸ he₀_mem.1) (Sym2.mem_mk_left u v)
      have := (hτ_spec u).2
      rw [hfu] at this
      rcases Sym2.eq_iff.mp this with ⟨_, heq⟩ | ⟨_, hvu⟩
      · exact heq.symm
      · exact False.elim (hadj'.ne hvu.symm)
    have hsub : Xbnd = {u} := by
      ext x
      simp only [Xbnd, Finset.mem_filter, Set.mem_toFinset, Xfin, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hτx⟩
        have hfxB : f x ∈ G.edgeBoundary X := by
          rw [(hτ_spec x).2]
          have hadj'' : G.Adj x (τ x) :=
            G.mem_edgeSet.mp (M.edgeSet_subset ((hτ_spec x).2 ▸ (hf_mem x).1))
          exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj'', Or.inl ⟨hx, hτx⟩⟩
        have hfx_eq : f x = e₀ := by
          have : f x ∈ M.edgeSet ∩ G.edgeBoundary X := ⟨(hf_mem x).1, hfxB⟩
          rwa [hunique, Set.mem_singleton_iff] at this
        rw [he₀_eq, (hτ_spec x).2] at hfx_eq
        rcases Sym2.eq_iff.mp hfx_eq with ⟨hxu, _⟩ | ⟨hxv, _⟩
        · exact hxu
        · exact False.elim (hv (hxv ▸ hx))
      · rintro rfl; exact ⟨hu, hτu ▸ hv⟩
    rw [hsub, Finset.card_singleton]
  have hXint_even : Even Xint.card := by
    let S : Finset (Sym2 V) := Xint.image fun x ↦ s(x, τ x)
    have hcard_eq : Xint.card = 2 * S.card := by
      have hfib : Xint = S.biUnion fun e ↦ Xint.filter fun x ↦ s(x, τ x) = e := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_image]
        exact ⟨fun hx ↦ ⟨s(x, τ x), ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      rw [hfib, Finset.card_biUnion]
      · have hconst : ∀ e ∈ S, (Xint.filter fun x ↦ s(x, τ x) = e).card = 2 := by
          intro e heS
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp heS
          have hτx : τ x ∈ Xint := by
            simp only [Xint, Finset.mem_filter, Set.mem_toFinset, Xfin] at hx ⊢
            exact ⟨hx.2, by rw [hτ_invol x]; exact hx.1⟩
          have hpair : Xint.filter (fun y ↦ s(y, τ y) = s(x, τ x)) = {x, τ x} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨hyx, _⟩ | ⟨hyx, _⟩
              · exact Or.inl hyx
              · exact Or.inr hyx
            · rintro (rfl | rfl)
              · exact ⟨hx, rfl⟩
              · exact ⟨hτx, by rw [hτ_invol x, Sym2.eq_swap]⟩
          rw [hpair, Finset.card_pair (hτ_spec x).1.symm]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro e₁ _ e₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
    rw [hcard_eq]
    exact ⟨S.card, by ring⟩
  have hodd_fin : Odd Xfin.card := by
    obtain ⟨k, hk⟩ := hXint_even
    refine ⟨k, ?_⟩
    omega
  simpa [Xfin, Set.ncard_eq_toFinset_card'] using hodd_fin

private lemma pm_bipartite_inter_ncard [Finite V] (hbip : G.IsBipartiteWith A B) (X : Set V)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    (X ∩ A).ncard =
      {e ∈ M.edgeSet | ∀ v ∈ e, v ∈ X}.ncard +
        {e ∈ M.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)}.ncard := by
  classical
  have hPM := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
  let M_XX : Set (Sym2 V) := {e ∈ M.edgeSet | ∀ v ∈ e, v ∈ X}
  let M_AB : Set (Sym2 V) := {e ∈ M.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)}
  have hdisj : Disjoint M_XX M_AB := by
    rw [Set.disjoint_left]
    rintro e ⟨_, hXX⟩ ⟨_, x, _, y, hy, rfl⟩
    exact hy.1 (hXX y (Sym2.mem_mk_right x y))
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have heqv : Nonempty (↥(X ∩ A) ≃ ↥(M_XX ∪ M_AB)) := by
    let f : ↥(X ∩ A) → ↥(M_XX ∪ M_AB) := fun ⟨u, huX, huA⟩ ↦
      let w := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hM) u)
      have hw : M.Adj u w := (Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hM) u)).1
      have hwB : w ∈ B := hbip.mem_of_mem_adj huA (M.adj_sub hw)
      ⟨s(u, w), by
        by_cases hwX : w ∈ X
        · refine Or.inl ⟨hw, fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        · exact Or.inr ⟨hw, u, ⟨huX, huA⟩, w, ⟨hwX, hwB⟩, rfl⟩⟩
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
    · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have heq' : s(u₁, Classical.choose ((Subgraph.isPerfectMatching_iff.mp hM) u₁)) =
          s(u₂, Classical.choose ((Subgraph.isPerfectMatching_iff.mp hM) u₂)) :=
        congrArg Subtype.val heq
      have hw₁ : M.Adj u₁ _ :=
        (Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hM) u₁)).1
      have hw₁B : Classical.choose ((Subgraph.isPerfectMatching_iff.mp hM) u₁) ∈ B :=
        hbip.mem_of_mem_adj hu₁.2 (M.adj_sub hw₁)
      rcases Sym2.eq_iff.mp heq' with ⟨rfl, _⟩ | ⟨_, h2⟩
      · rfl
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint hu₂.2 (h2 ▸ hw₁B))
    · rintro ⟨e, he⟩
      have heM : e ∈ M.edgeSet := he.elim And.left And.left
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨x, hxA, y, hyB, heq⟩ : ∃ x ∈ A, ∃ y ∈ B, s(u, v) = s(x, y) := by
          rcases hbip.mem_of_adj (G.mem_edgeSet.mp (M.edgeSet_subset heM)) with
            ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨u, huA, v, hvB, rfl⟩
          · exact ⟨v, hvA, u, huB, Sym2.eq_swap⟩
        have hxX : x ∈ X := by
          rcases he with ⟨_, hXX⟩ | ⟨_, a, ha, b, hb, hab⟩
          · exact hXX x (heq ▸ Sym2.mem_mk_left x y)
          · rw [heq] at hab
            rcases Sym2.eq_iff.mp hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ha.1
            · exact False.elim (Set.disjoint_left.mp hbip.disjoint hxA hb.2)
        refine ⟨⟨x, hxX, hxA⟩, Subtype.ext ?_⟩
        dsimp [f]
        have hw : M.Adj x _ :=
          (Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hM) x)).1
        exact hPM.isMatchingSet.eq_of_mem_of_mem hw heM
          (Sym2.mem_mk_left x _) (heq ▸ Sym2.mem_mk_left x y)
  exact (Nat.card_eq_of_bijective _ heqv.some.bijective).symm.trans
    (by simp [Set.ncard_def]) |>.symm

private lemma pm_bipartite_cut_counts [Finite V] (hbip : G.IsBipartiteWith A B)
    (X : Set V) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    let M_AB := {e ∈ M.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)}
    let M_BA := {e ∈ M.edgeSet | ∃ x ∈ X ∩ B, ∃ y ∈ Xᶜ ∩ A, e = s(x, y)}
    (X ∩ A).ncard = {e ∈ M.edgeSet | ∀ v ∈ e, v ∈ X}.ncard + M_AB.ncard ∧
    (X ∩ B).ncard = {e ∈ M.edgeSet | ∀ v ∈ e, v ∈ X}.ncard + M_BA.ncard ∧
    (M.edgeSet ∩ G.edgeBoundary X).ncard = M_AB.ncard + M_BA.ncard := by
  classical
  let M_AB := {e ∈ M.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)}
  let M_BA := {e ∈ M.edgeSet | ∃ x ∈ X ∩ B, ∃ y ∈ Xᶜ ∩ A, e = s(x, y)}
  refine ⟨pm_bipartite_inter_ncard hbip X hM, pm_bipartite_inter_ncard hbip.symm X hM, ?_⟩
  have hpart : M.edgeSet ∩ G.edgeBoundary X = M_AB ∪ M_BA := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_union, M_AB, M_BA, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨heM, heB⟩
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hadj, ⟨huX, hvX⟩ | ⟨hvX, huX⟩⟩ := sym2_mem_edgeBoundary_iff.mp heB
        · rcases hbip.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact Or.inl ⟨heM, u, ⟨huX, huA⟩, v, ⟨hvX, hvB⟩, rfl⟩
          · exact Or.inr ⟨heM, u, ⟨huX, huB⟩, v, ⟨hvX, hvA⟩, rfl⟩
        · rcases hbip.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact Or.inr ⟨heM, v, ⟨hvX, hvB⟩, u, ⟨huX, huA⟩, Sym2.eq_swap⟩
          · exact Or.inl ⟨heM, v, ⟨hvX, hvA⟩, u, ⟨huX, huB⟩, Sym2.eq_swap⟩
    · rintro (⟨heM, x, hx, y, hy, rfl⟩ | ⟨heM, x, hx, y, hy, rfl⟩)
      · exact ⟨heM, sym2_mem_edgeBoundary_iff.mpr
          ⟨G.mem_edgeSet.mp (M.edgeSet_subset heM), Or.inl ⟨hx.1, hy.1⟩⟩⟩
      · exact ⟨heM, sym2_mem_edgeBoundary_iff.mpr
          ⟨G.mem_edgeSet.mp (M.edgeSet_subset heM), Or.inl ⟨hx.1, hy.1⟩⟩⟩
  have hdisj : Disjoint M_AB M_BA := by
    rw [Set.disjoint_left]
    rintro e ⟨_, x, hx, y, hy, rfl⟩ ⟨_, a, ha, b, hb, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.disjoint_left.mp hbip.disjoint hx.2 ha.2
    · exact hy.1 ha.1
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- **Lovász Bipartite Tight-Cut Characterization**: let `G[A, B]` be a finite matching covered
bipartite graph and `∂(X)` a cut with `|X|` odd. Then `∂(X)` is tight if and only if either
`|X ∩ B| = |X ∩ A| + 1` with no edges from `X ∩ A` to `Xᶜ ∩ B`, or `|X ∩ A| = |X ∩ B| + 1` with
no edges from `X ∩ B` to `Xᶜ ∩ A`. -/
theorem IsBipartiteWith.isMatchingTightCut_iff_of_odd [Finite V] (hG : G.IsMatchingCovered)
    (hbip : G.IsBipartiteWith A B) (hodd : Odd X.ncard) :
    G.IsMatchingTightCut X ↔
      ((X ∩ B).ncard = (X ∩ A).ncard + 1 ∧
        ∀ u ∈ X ∩ A, ∀ v ∈ Xᶜ ∩ B, ¬ G.Adj u v) ∨
      ((X ∩ A).ncard = (X ∩ B).ncard + 1 ∧
        ∀ u ∈ X ∩ B, ∀ v ∈ Xᶜ ∩ A, ¬ G.Adj u v) := by
  have hXne : X.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.ncard_empty] at hodd
    exact Nat.not_odd_zero hodd
  have hXcne : Xᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    have heven := hG.even_card
    rw [← Set.ncard_univ, ← hempty] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  constructor
  · intro htight
    obtain ⟨M₀, hM₀⟩ := hG.exists_isPerfectMatching
    obtain ⟨hA₀, hB₀, hcut₀⟩ := pm_bipartite_cut_counts hbip X hM₀
    have h1₀ := htight.2.2.2 M₀ hM₀
    set ab₀ := {e ∈ M₀.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)}.ncard
    set ba₀ := {e ∈ M₀.edgeSet | ∃ x ∈ X ∩ B, ∃ y ∈ Xᶜ ∩ A, e = s(x, y)}.ncard
    rcases (by omega : (ab₀ = 0 ∧ ba₀ = 1) ∨ (ab₀ = 1 ∧ ba₀ = 0)) with ⟨_, _⟩ | ⟨_, _⟩
    · refine Or.inl ⟨by omega, fun u hu v hv hadj ↦ ?_⟩
      obtain ⟨M, hM, heM⟩ := hG.exists_isPerfectMatching_of_mem (G.mem_edgeSet.mpr hadj)
      obtain ⟨hA', hB', hcut'⟩ := pm_bipartite_cut_counts hbip X hM
      have h1' := htight.2.2.2 M hM
      have hpos : 0 < {e ∈ M.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), heM, u, hu, v, hv, rfl⟩
      omega
    · refine Or.inr ⟨by omega, fun u hu v hv hadj ↦ ?_⟩
      obtain ⟨M, hM, heM⟩ := hG.exists_isPerfectMatching_of_mem (G.mem_edgeSet.mpr hadj)
      obtain ⟨hA', hB', hcut'⟩ := pm_bipartite_cut_counts hbip X hM
      have h1' := htight.2.2.2 M hM
      have hpos : 0 < {e ∈ M.edgeSet | ∃ x ∈ X ∩ B, ∃ y ∈ Xᶜ ∩ A, e = s(x, y)}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), heM, u, hu, v, hv, rfl⟩
      omega
  · rintro (⟨hBA, hno⟩ | ⟨hAB, hno⟩)
    · refine ⟨hG, hXne, hXcne, fun M hM ↦ ?_⟩
      obtain ⟨hA, hB, hcut⟩ := pm_bipartite_cut_counts hbip X hM
      have hempty : {e ∈ M.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro heM ⟨u, hu, v, hv, rfl⟩
        exact hno u hu v hv (G.mem_edgeSet.mp (M.edgeSet_subset heM))
      rw [hempty, Set.ncard_empty, add_zero] at hA
      rw [hempty, Set.ncard_empty, zero_add] at hcut
      omega
    · refine ⟨hG, hXne, hXcne, fun M hM ↦ ?_⟩
      obtain ⟨hA, hB, hcut⟩ := pm_bipartite_cut_counts hbip X hM
      have hempty : {e ∈ M.edgeSet | ∃ x ∈ X ∩ B, ∃ y ∈ Xᶜ ∩ A, e = s(x, y)} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro heM ⟨u, hu, v, hv, rfl⟩
        exact hno u hu v hv (G.mem_edgeSet.mp (M.edgeSet_subset heM))
      rw [hempty, Set.ncard_empty, add_zero] at hB hcut
      omega

/-- A **brick** is a non-bipartite matching covered simple graph free of nontrivial tight cuts. -/
def IsBrick (G : SimpleGraph V) : Prop :=
  G.IsMatchingCovered ∧ ¬ G.IsBipartite ∧
    ∀ X : Set V, G.IsMatchingTightCut X → X.ncard = 1 ∨ Xᶜ.ncard = 1

/-- A **brace** is a bipartite matching covered simple graph free of nontrivial tight cuts. -/
def IsBrace (G : SimpleGraph V) : Prop :=
  G.IsMatchingCovered ∧ G.IsBipartite ∧
    ∀ X : Set V, G.IsMatchingTightCut X → X.ncard = 1 ∨ Xᶜ.ncard = 1

/-- Unfolding lemma for `SimpleGraph.IsBrick`. -/
theorem isBrick_def (G : SimpleGraph V) :
    G.IsBrick ↔ G.IsMatchingCovered ∧ ¬ G.IsBipartite ∧
      ∀ X : Set V, G.IsMatchingTightCut X → X.ncard = 1 ∨ Xᶜ.ncard = 1 :=
  Iff.rfl

/-- Unfolding lemma for `SimpleGraph.IsBrace`. -/
theorem isBrace_def (G : SimpleGraph V) :
    G.IsBrace ↔ G.IsMatchingCovered ∧ G.IsBipartite ∧
      ∀ X : Set V, G.IsMatchingTightCut X → X.ncard = 1 ∨ Xᶜ.ncard = 1 :=
  Iff.rfl

/-- A brick is matching covered. -/
theorem IsBrick.isMatchingCovered (hG : G.IsBrick) : G.IsMatchingCovered := hG.1

/-- A brick is non-bipartite. -/
theorem IsBrick.not_isBipartite (hG : G.IsBrick) : ¬ G.IsBipartite := hG.2.1

/-- A brace is matching covered. -/
theorem IsBrace.isMatchingCovered (hG : G.IsBrace) : G.IsMatchingCovered := hG.1

/-- A brace is bipartite. -/
theorem IsBrace.isBipartite (hG : G.IsBrace) : G.IsBipartite := hG.2.1

/-- Every tight cut in a brace is trivial. -/
theorem IsBrace.trivial_of_isMatchingTightCut (hG : G.IsBrace) {X : Set V}
    (hX : G.IsMatchingTightCut X) : X.ncard = 1 ∨ Xᶜ.ncard = 1 :=
  hG.2.2 X hX

private lemma iso_isMatchingTightCut_imp {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (φ : GA ≃g GB) {S : Set A} (hS : GA.IsMatchingTightCut S) :
    GB.IsMatchingTightCut (φ '' S) := by
  have hcompl : (φ '' S)ᶜ = φ '' Sᶜ := by
    ext w
    refine ⟨fun hw ↦ ⟨φ.symm w, fun hm ↦ hw ⟨φ.symm w, hm, φ.apply_symm_apply w⟩,
      φ.apply_symm_apply w⟩, fun ⟨a, ha, h⟩ ⟨b, hb, hab⟩ ↦ ha (φ.injective (hab.trans h.symm) ▸ hb)⟩
  refine ⟨(φ.isMatchingCovered_iff).mp hS.1, hS.2.1.image φ,
    hcompl ▸ hS.2.2.1.image φ, fun M hM ↦ ?_⟩
  have hMpre : GA.IsPerfectMatchingSet (Sym2.map φ.symm '' M.edgeSet) :=
    (φ.symm.isPerfectMatchingSet_image_iff M.edgeSet).mpr
      (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
  obtain ⟨N, hN, hNeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hMpre
  have hB_eq : GB.edgeBoundary (φ '' S) = Sym2.map φ '' GA.edgeBoundary S := by
    ext ed
    induction ed using Sym2.ind with
    | _ u v =>
      constructor
      · intro he
        obtain ⟨hadj, ⟨⟨x, hx, hxu⟩, hv⟩ | ⟨⟨y, hy, hyv⟩, hu⟩⟩ :=
          sym2_mem_edgeBoundary_iff.mp he
        · refine ⟨s(φ.symm u, φ.symm v), sym2_mem_edgeBoundary_iff.mpr
            ⟨φ.symm.map_adj_iff.mpr hadj, Or.inl ⟨(hxu ▸ φ.symm_apply_apply x) ▸ hx,
              fun h ↦ hv ⟨φ.symm v, h, φ.apply_symm_apply v⟩⟩⟩, by simp [φ.apply_symm_apply]⟩
        · refine ⟨s(φ.symm u, φ.symm v), sym2_mem_edgeBoundary_iff.mpr
            ⟨φ.symm.map_adj_iff.mpr hadj, Or.inr ⟨(hyv ▸ φ.symm_apply_apply y) ▸ hy,
              fun h ↦ hu ⟨φ.symm u, h, φ.apply_symm_apply u⟩⟩⟩, by simp [φ.apply_symm_apply]⟩
      · rintro ⟨f, hf, heq⟩
        induction f using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk] at heq
          rw [← heq]
          obtain ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := sym2_mem_edgeBoundary_iff.mp hf
          · exact sym2_mem_edgeBoundary_iff.mpr ⟨φ.map_adj_iff.mpr hadj,
              Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨c, hc, hcb⟩ ↦ hb (φ.injective hcb ▸ hc)⟩⟩
          · exact sym2_mem_edgeBoundary_iff.mpr ⟨φ.map_adj_iff.mpr hadj,
              Or.inr ⟨⟨b, hb, rfl⟩, fun ⟨c, hc, hca⟩ ↦ ha (φ.injective hca ▸ hc)⟩⟩
  have hmap : M.edgeSet ∩ GB.edgeBoundary (φ '' S) =
      Sym2.map φ '' (N.edgeSet ∩ GA.edgeBoundary S) := by
    rw [hB_eq, hNeq]
    ext ed
    constructor
    · rintro ⟨hedM, f, hfB, rfl⟩
      exact ⟨f, ⟨⟨Sym2.map φ f, hedM, by simp [Sym2.map_map, φ.symm_apply_apply]⟩, hfB⟩, rfl⟩
    · rintro ⟨f, ⟨⟨g, hgM, hgf⟩, hfB⟩, rfl⟩
      have heq : Sym2.map φ f = g := by
        rw [← hgf]; simp [Sym2.map_map, φ.apply_symm_apply]
      exact ⟨heq ▸ hgM, f, hfB, rfl⟩
  rw [hmap, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]
  exact hS.2.2.2 N hN

/-- Graph isomorphisms preserve matching tight cuts. -/
theorem Iso.isMatchingTightCut_image_iff (e : G ≃g H) (X : Set V) :
    H.IsMatchingTightCut (e '' X) ↔ G.IsMatchingTightCut X := by
  refine ⟨fun h ↦ ?_, iso_isMatchingTightCut_imp e⟩
  have hpre := iso_isMatchingTightCut_imp e.symm h
  have heq : e.symm '' (e '' X) = X := by ext v; simp
  rwa [heq] at hpre

private lemma trivial_tightCut_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (φ : GA ≃g GB)
    (htriv : ∀ X : Set A, GA.IsMatchingTightCut X → X.ncard = 1 ∨ Xᶜ.ncard = 1) :
    ∀ Y : Set B, GB.IsMatchingTightCut Y → Y.ncard = 1 ∨ Yᶜ.ncard = 1 := by
  intro Y hY
  have hX : GA.IsMatchingTightCut (φ.symm '' Y) := (φ.symm.isMatchingTightCut_image_iff Y).mpr hY
  have hcompl : (φ.symm '' Y)ᶜ = φ.symm '' Yᶜ := by
    ext w
    refine ⟨fun hw ↦ ⟨φ w, fun hm ↦ hw ⟨φ w, hm, φ.symm_apply_apply w⟩, φ.symm_apply_apply w⟩,
      fun ⟨a, ha, h⟩ ⟨b, hb, hab⟩ ↦ ha (φ.symm.injective (hab.trans h.symm) ▸ hb)⟩
  rcases htriv (φ.symm '' Y) hX with h1 | h1
  · left; rwa [Set.ncard_image_of_injective Y φ.symm.injective] at h1
  · right; rwa [hcompl, Set.ncard_image_of_injective Yᶜ φ.symm.injective] at h1

/-- Isomorphisms preserve braces. -/
theorem Iso.isBrace_iff (e : G ≃g H) : G.IsBrace ↔ H.IsBrace := by
  have hbip : G.IsBipartite ↔ H.IsBipartite :=
    ⟨fun h ↦ h.of_hom e.symm.toHom, fun h ↦ h.of_hom e.toHom⟩
  exact ⟨fun hG ↦ ⟨e.isMatchingCovered_iff.mp hG.1, hbip.mp hG.2.1,
    trivial_tightCut_of_iso e hG.2.2⟩,
    fun hH ↦ ⟨e.isMatchingCovered_iff.mpr hH.1, hbip.mpr hH.2.1,
    trivial_tightCut_of_iso e.symm hH.2.2⟩⟩

/-- Isomorphisms preserve bricks. -/
theorem Iso.isBrick_iff (e : G ≃g H) : G.IsBrick ↔ H.IsBrick := by
  have hbip : ¬ G.IsBipartite ↔ ¬ H.IsBipartite :=
    not_congr ⟨fun h ↦ h.of_hom e.symm.toHom, fun h ↦ h.of_hom e.toHom⟩
  exact ⟨fun hG ↦ ⟨e.isMatchingCovered_iff.mp hG.1, hbip.mp hG.2.1,
    trivial_tightCut_of_iso e hG.2.2⟩,
    fun hH ↦ ⟨e.isMatchingCovered_iff.mpr hH.1, hbip.mpr hH.2.1,
    trivial_tightCut_of_iso e.symm hH.2.2⟩⟩

end TightCutsBricksBraces

section Witnesses

/-- **Positive brace witness**: the 4-cycle `cycleGraph 4` is a brace. -/
theorem isBrace_cycleGraph_four : (cycleGraph 4).IsBrace := by
  have hbip : (cycleGraph 4).IsBipartite :=
    ⟨Coloring.mk (fun v : Fin 4 ↦ (if v.val % 2 = 0 then (0 : Fin 2) else 1)) (by
      intro u v hadj
      fin_cases u <;> fin_cases v <;> first
        | exact False.elim (by revert hadj; decide)
        | decide)⟩
  refine ⟨isMatchingCovered_cycleGraph_four, hbip, fun X hX ↦ ?_⟩
  obtain ⟨k, hk⟩ := hX.odd_ncard
  have hle : X.ncard ≤ 4 := by
    calc X.ncard ≤ (Set.univ : Set (Fin 4)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = 4 := by simp
  have hpos : 0 < X.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hX.2.1
  rcases (by omega : X.ncard = 1 ∨ X.ncard = 3) with h1 | h3
  · exact Or.inl h1
  · right
    have hsum : X.ncard + Xᶜ.ncard = 4 := by simpa using Set.ncard_add_ncard_compl X
    omega

private lemma prism_mem_edgeBoundary_iff (u v : Fin 3 × Fin 2) :
    s(u, v) ∈ (completeGraph (Fin 3) □ completeGraph (Fin 2)).edgeBoundary
      {p : Fin 3 × Fin 2 | p.2 = 0} ↔
      (completeGraph (Fin 3) □ completeGraph (Fin 2)).Adj u v ∧ u.2 ≠ v.2 := by
  rcases u with ⟨i₁, j₁⟩
  rcases v with ⟨i₂, j₂⟩
  simp only [sym2_mem_edgeBoundary_iff, Set.mem_ofPred_eq]
  fin_cases j₁ <;> fin_cases j₂ <;> constructor <;> intro h <;> simp_all

private lemma prism_pRot_cut_iff (k i : Fin 3) (j : Fin 2) :
    let p : Fin 3 × Fin 2 → Fin 3 × Fin 2 := fun (a, b) ↦
      if a = k then (k, 1 - b) else if a = k + 1 then (k + 2, b) else (k + 1, b)
    j ≠ (p (i, j)).2 ↔ i = k := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private lemma prism_pRot_edge_cut_eq (k : Fin 3) :
    let G := completeGraph (Fin 3) □ completeGraph (Fin 2)
    let X : Set (Fin 3 × Fin 2) := {p | p.2 = 0}
    let p : Fin 3 × Fin 2 → Fin 3 × Fin 2 := fun (a, b) ↦
      if a = k then (k, 1 - b) else if a = k + 1 then (k + 2, b) else (k + 1, b)
    ∀ a b : Fin 3 × Fin 2, p a = b →
      (s(a, b) ∈ G.edgeBoundary X ↔ s(a, b) = s((k, 0), (k, 1))) := by
  intro G X p a b hab
  dsimp only [G, X]
  rw [prism_mem_edgeBoundary_iff]
  subst hab
  rcases a with ⟨i, j⟩
  have h1 : j ≠ (p (i, j)).2 ↔ i = k := prism_pRot_cut_iff k i j
  constructor
  · rintro ⟨_, hne⟩
    have hi : i = k := h1.mp hne
    subst hi
    fin_cases j <;> simp [p, Sym2.eq_swap]
  · intro heq
    have hadj : (completeGraph (Fin 3) □ completeGraph (Fin 2)).Adj (i, j) (p (i, j)) := by
      simp only [boxProd_adj, p]
      fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
    have hki : i = k := by
      have hm : (i, j) ∈ s((k, (0 : Fin 2)), (k, 1)) := heq ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hm with h0 | h0 <;> exact congrArg Prod.fst h0
    exact ⟨hadj, h1.mpr hki⟩

/-- **Separating-but-not-tight cut witness**: in the triangular prism `K₃ □ K₂`, the cut
`X = {(i, 0) | i : Fin 3}` is separating yet not tight. -/
theorem exists_isSeparatingCut_not_isMatchingTightCut :
    ∃ (G : SimpleGraph (Fin 3 × Fin 2)) (X : Set (Fin 3 × Fin 2)),
      G.IsSeparatingCut X ∧ ¬ G.IsMatchingTightCut X := by
  let G : SimpleGraph (Fin 3 × Fin 2) := completeGraph (Fin 3) □ completeGraph (Fin 2)
  let X : Set (Fin 3 × Fin 2) := {p | p.2 = 0}
  have hadj_iff : ∀ u v : Fin 3 × Fin 2, G.Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.2 ≠ v.2 ∧ u.1 = v.1) := fun u v ↦ by simp [G, boxProd_adj]
  have h0 : ∀ v : Fin 3 × Fin 2, G.Reachable (0, 0) v := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact .refl (0, 0)
    · exact ⟨.cons (u := (0, 0)) (v := (0, 1)) (by rw [hadj_iff]; right; decide) .nil⟩
    · exact ⟨.cons (u := (0, 0)) (v := (1, 0)) (by rw [hadj_iff]; left; decide) .nil⟩
    · exact ⟨.cons (u := (0, 0)) (v := (1, 0)) (by rw [hadj_iff]; left; decide)
        (.cons (u := (1, 0)) (v := (1, 1)) (by rw [hadj_iff]; right; decide) .nil)⟩
    · exact ⟨.cons (u := (0, 0)) (v := (2, 0)) (by rw [hadj_iff]; left; decide) .nil⟩
    · exact ⟨.cons (u := (0, 0)) (v := (2, 0)) (by rw [hadj_iff]; left; decide)
        (.cons (u := (2, 0)) (v := (2, 1)) (by rw [hadj_iff]; right; decide) .nil)⟩
  have hconn : G.Connected := by
    let _ : Nonempty (Fin 3 × Fin 2) := ⟨(0, 0)⟩
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  let mkSub (p : (Fin 3 × Fin 2) → (Fin 3 × Fin 2)) (hinv : Function.Involutive p)
      (hadj : ∀ x, G.Adj x (p x)) : G.Subgraph :=
    { verts := Set.univ
      Adj := fun x y ↦ p x = y
      adj_sub := fun {x y} h ↦ h ▸ hadj x
      edge_vert := fun _ ↦ trivial
      symm := ⟨fun {x y} h ↦ by rw [← h, hinv x]⟩ }
  have mkPM : ∀ p hinv hadj, (mkSub p hinv hadj).IsPerfectMatching := fun p hinv hadj ↦
    (Subgraph.isPerfectMatching_iff).mpr fun v ↦
      ⟨p v, rfl, fun _ hw ↦ Eq.symm hw⟩
  let pCross : Fin 3 × Fin 2 → Fin 3 × Fin 2 := fun x ↦ (x.1, 1 - x.2)
  have hpCross_inv : Function.Involutive pCross := fun ⟨i, j⟩ ↦ by
    fin_cases j <;> rfl
  have hpCross_adj : ∀ x, G.Adj x (pCross x) := fun ⟨i, j⟩ ↦ by
    rw [hadj_iff]
    right
    refine ⟨?_, rfl⟩
    dsimp only [pCross]
    fin_cases j <;> decide
  let Mcross := mkSub pCross hpCross_inv hpCross_adj
  let pRot (k : Fin 3) : Fin 3 × Fin 2 → Fin 3 × Fin 2 := fun (i, j) ↦
    if i = k then (k, 1 - j) else if i = k + 1 then (k + 2, j) else (k + 1, j)
  have hpRot_inv : ∀ k, Function.Involutive (pRot k) := fun k (i, j) ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hpRot_adj : ∀ k x, G.Adj x (pRot k x) := fun k (i, j) ↦ by
    rw [hadj_iff]; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hrot_cut : ∀ k : Fin 3,
      (mkSub (pRot k) (hpRot_inv k) (hpRot_adj k)).edgeSet ∩ G.edgeBoundary X =
        {s((k, 0), (k, 1))} := fun k ↦ by
    ext f
    induction f using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_inter_iff, Subgraph.mem_edgeSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hab, hb⟩
        exact (prism_pRot_edge_cut_eq k a b hab).mp hb
      · intro heq
        have hab : pRot k a = b := by
          rcases a with ⟨ia, ja⟩; rcases b with ⟨ib, jb⟩
          have h1 : (ia, ja) ∈ s((k, (0 : Fin 2)), (k, 1)) := heq ▸ Sym2.mem_mk_left _ _
          have h2 : (ib, jb) ∈ s((k, (0 : Fin 2)), (k, 1)) := heq ▸ Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp h1 with h1' | h1' <;>
            rcases Sym2.mem_iff.mp h2 with h2' | h2'
          · exfalso
            have : s((ia, ja), (ib, jb)) = s((k, (0 : Fin 2)), (k, 0)) := by rw [h1', h2']
            rw [this] at heq
            have : ((k, (0 : Fin 2)) : Fin 3 × Fin 2) = (k, 1) := by
              have hm : ((k, (1 : Fin 2)) : Fin 3 × Fin 2) ∈
                  s((k, (0 : Fin 2)), (k, 0)) := heq.symm ▸ Sym2.mem_mk_right _ _
              rcases Sym2.mem_iff.mp hm with h | h <;> exact h.symm
            cases (congrArg Prod.snd this)
          · rw [h1', h2']; simp [pRot]
          · rw [h1', h2']; simp [pRot]
          · exfalso
            have : s((ia, ja), (ib, jb)) = s((k, (1 : Fin 2)), (k, 1)) := by rw [h1', h2']
            rw [this] at heq
            have : ((k, (0 : Fin 2)) : Fin 3 × Fin 2) = (k, 1) := by
              have hm : ((k, (0 : Fin 2)) : Fin 3 × Fin 2) ∈
                  s((k, (1 : Fin 2)), (k, 1)) := heq.symm ▸ Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hm with h | h <;> exact h
            cases (congrArg Prod.snd this)
        exact ⟨hab, (prism_pRot_edge_cut_eq k a b hab).mpr heq⟩
  have hrot_cover : ∀ u v : Fin 3 × Fin 2, G.Adj u v →
      ∃ k : Fin 3, s(u, v) ∈ (mkSub (pRot k) (hpRot_inv k) (hpRot_adj k)).edgeSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ huv
    rw [hadj_iff] at huv
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
    all_goals first
      | exact False.elim (by revert huv; decide)
      | exact ⟨0, by simp only [Subgraph.mem_edgeSet, mkSub, pRot]; decide⟩
      | exact ⟨1, by simp only [Subgraph.mem_edgeSet, mkSub, pRot]; decide⟩
      | exact ⟨2, by simp only [Subgraph.mem_edgeSet, mkSub, pRot]; decide⟩
  have hMC : G.IsMatchingCovered := by
    rw [isMatchingCovered_iff]
    refine ⟨hconn, ⟨s((0, 0), (0, 1)), (hadj_iff _ _).mpr (Or.inr ⟨by decide, rfl⟩)⟩, fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨k, hk⟩ := hrot_cover u v (G.mem_edgeSet.mp he)
      exact ⟨mkSub (pRot k) (hpRot_inv k) (hpRot_adj k),
        mkPM (pRot k) (hpRot_inv k) (hpRot_adj k), hk⟩
  have hsep : G.IsSeparatingCut X := by
    rw [isSeparatingCut_iff_forall_exists_isPerfectMatching hMC]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨k, hk⟩ := hrot_cover u v (G.mem_edgeSet.mp he)
      refine ⟨mkSub (pRot k) (hpRot_inv k) (hpRot_adj k),
        mkPM (pRot k) (hpRot_inv k) (hpRot_adj k), hk, ?_⟩
      rw [hrot_cut k, Set.ncard_singleton]
  have hnot : ¬ G.IsMatchingTightCut X := by
    intro htight
    have h1 := htight.2.2.2 Mcross (mkPM pCross hpCross_inv hpCross_adj)
    have heq : Mcross.edgeSet ∩ G.edgeBoundary X =
        {s((0, 0), (0, 1)), s((1, 0), (1, 1)), s((2, 0), (2, 1))} := by
      ext f
      induction f using Sym2.ind with
      | _ a b =>
        simp only [Set.mem_inter_iff, Subgraph.mem_edgeSet, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        dsimp only [G, X]
        rw [prism_mem_edgeBoundary_iff]
        rcases a with ⟨ia, ja⟩; rcases b with ⟨ib, jb⟩
        constructor
        · rintro ⟨hab, _⟩
          have hpair : pCross (ia, ja) = (ib, jb) := hab
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          fin_cases ia <;> fin_cases ja <;> simp [pCross, Sym2.eq_swap]
        · rintro (h | h | h)
          all_goals
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (rw [h1, h2]; refine ⟨by simp [Mcross, mkSub, pCross], ?_, by decide⟩;
                rw [hadj_iff]; right; decide)
    rw [heq] at h1
    have hcard : ({s((0, 0), (0, 1)), s((1, 0), (1, 1)), s((2, 0), (2, 1))} :
        Set (Sym2 (Fin 3 × Fin 2))).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    omega
  exact ⟨G, X, hsep, hnot⟩

end Witnesses

end SimpleGraph
