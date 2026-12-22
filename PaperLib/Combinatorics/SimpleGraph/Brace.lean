/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MatchingCuts
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Card

/-!
# Braces, 2-Extendability, Thin Edges, $S$-Cuts, and Cubic Vertices

This module develops the structural theory of bipartite matching covered graphs free of
nontrivial tight cuts (*braces*) under standard Lean axioms, following Lovász–Plummer (1986),
Lovász (1987), Plummer (1980), Carvalho–Lucchesi–Murty (2015), and He–Lu (2025).

## Main declarations

* **Neighborhood characterization, subset closure, and minimum degree**:
  `SimpleGraph.IsMatchingCovered.ncard_left_eq_ncard_right`,
  `SimpleGraph.IsMatchingCovered.two_mul_ncard_left_eq_card`,
  `SimpleGraph.IsMatchingCovered.ncard_le_setNeighborSet_ncard`,
  `SimpleGraph.IsMatchingCovered.add_one_le_setNeighborSet_ncard`,
  `SimpleGraph.isBrace_iff_setNeighborSet_ncard`,
  `SimpleGraph.IsBrace.add_two_le_setNeighborSet_ncard`,
  `SimpleGraph.IsBrace.inter_right_eq_empty_of_setNeighborSet_subset`,
  `SimpleGraph.IsBrace.inter_right_eq_empty_of_ncard_eq_add_one`,
  `SimpleGraph.IsBrace.eq_empty_of_setNeighborSet_subset`,
  `SimpleGraph.IsBrace.three_le_ncard_neighborSet`, `SimpleGraph.IsBrace.three_le_degree`.
* **2-extendability and single-edge deletion**: `SimpleGraph.IsTwoExtendable`,
  `SimpleGraph.Iso.isTwoExtendable_iff`, `SimpleGraph.IsBrace.isTwoExtendable`,
  `SimpleGraph.isBrace_iff_isBipartite_and_isTwoExtendable_of_six_le`,
  `SimpleGraph.isBrace_iff_isBipartite_and_isTwoExtendable`,
  `SimpleGraph.isTwoExtendable_pathGraph_four`, `SimpleGraph.not_isBrace_pathGraph_four`,
  `SimpleGraph.IsBrace.isMatchingCovered_deleteEdges_singleton`.
* **Thin edges, nonthin edges, $S$-cuts, and the Carvalho–Lucchesi–Murty conjecture**:
  `SimpleGraph.IsThinEdge`, `SimpleGraph.thinEdges`, `SimpleGraph.nonthinEdges`,
  `SimpleGraph.isThinEdge_of_card_le_six`, `SimpleGraph.IsSCut`,
  `SimpleGraph.exists_isSCut_of_mem_nonthinEdges`,
  `SimpleGraph.mem_nonthinEdges_iff_exists_isSCut`,
  `SimpleGraph.IsSCut.card_inter_and_cross_eq`, `SimpleGraph.IsSCut.mem_compl_inter_right`,
  `SimpleGraph.IsSCut.adj_iff_eq_of_mem_inter`, `SimpleGraph.CarvalhoLucchesiMurtyConjecture`,
  `SimpleGraph.carvalhoLucchesiMurtyConjecture_iff_forall_fin`,
  `SimpleGraph.carvalhoLucchesiMurtyConjecture_iff_zero`.
* **Cubic / non-cubic vertex partition and 6-vertex brace witness**:
  `SimpleGraph.cubicVertices`, `SimpleGraph.nonCubicVertices`,
  `SimpleGraph.IsBrace.mem_nonCubicVertices_iff_four_le`,
  `SimpleGraph.IsBrace.mem_nonCubicVertices_iff_four_le_degree`,
  `SimpleGraph.IsBrace.cubicVertices_eq_univ_of_card_eq_six`,
  `SimpleGraph.ncard_cubicVertices_add_ncard_nonCubicVertices`,
  `SimpleGraph.isBrace_completeBipartiteGraph_three`.

## References

* Koustav De, *A Tight Lower Bound on Cubic Vertices and Upper Bounds on Thin and Non-thin edges
  in Planar Braces*, arXiv:2510.25188 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function

namespace SimpleGraph

section BipartiteMatchingHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {A B : Set V}

private noncomputable def pmPartner {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : V :=
  Classical.choose ((Subgraph.isPerfectMatching_iff.mp hM) v)

private lemma pmPartner_adj {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    M.Adj v (pmPartner hM v) := (Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hM) v)).1

private lemma pmPartner_unique {M : G.Subgraph} (hM : M.IsPerfectMatching) {v w : V}
    (hadj : M.Adj v w) : pmPartner hM v = w :=
  ((Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hM) v)).2 w hadj).symm

private lemma pmPartner_invol {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    Involutive (pmPartner hM) := fun v ↦ pmPartner_unique hM (pmPartner_adj hM v).symm

private lemma pmPartner_injective {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    Injective (pmPartner hM) := (pmPartner_invol hM).injective

private lemma pmPartner_mem_right (hbip : G.IsBipartiteWith A B) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {v : V} (hv : v ∈ A) : pmPartner hM v ∈ B :=
  hbip.mem_of_mem_adj hv (M.adj_sub (pmPartner_adj hM v))

private lemma pmPartner_mem_setNeighborSet {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {X : Set V} {v : V} (hv : v ∈ X) : pmPartner hM v ∈ G.setNeighborSet X :=
  (G.mem_setNeighborSet X _).mpr ⟨v, hv, M.adj_sub (pmPartner_adj hM v)⟩

private lemma pmPartner_eq_of_mem_edgeSet {M : G.Subgraph} (hM : M.IsPerfectMatching) {u w : V}
    (he : s(u, w) ∈ M.edgeSet) : pmPartner hM u = w := pmPartner_unique hM (M.mem_edgeSet.mp he)

private lemma bipartite_union_eq_univ_of_pm (hbip : G.IsBipartiteWith A B) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : A ∪ B = Set.univ := by
  ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact (hbip.mem_of_adj (M.adj_sub (pmPartner_adj hM v))).imp And.left And.left

private lemma ncard_left_eq_ncard_right_of_pm (hbip : G.IsBipartiteWith A B)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : A.ncard = B.ncard := by
  have himg : pmPartner hM '' A = B := Set.ext fun b ↦
    ⟨fun ⟨a, ha, h⟩ ↦ h ▸ pmPartner_mem_right hbip hM ha,
     fun hb ↦ ⟨pmPartner hM b, pmPartner_mem_right hbip.symm hM hb, pmPartner_invol hM b⟩⟩
  rw [← himg, Set.ncard_image_of_injective A (pmPartner_injective hM)]

private lemma two_mul_ncard_left_eq_card_of_pm [Finite V] (hbip : G.IsBipartiteWith A B)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : 2 * A.ncard = Nat.card V := by
  have heq := ncard_left_eq_ncard_right_of_pm hbip hM
  have hsum : A.ncard + B.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hbip.disjoint (Set.toFinite _) (Set.toFinite _),
      bipartite_union_eq_univ_of_pm hbip hM, Set.ncard_univ]
  omega

private lemma setNeighborSet_subset_right (hbip : G.IsBipartiteWith A B) {X : Set V}
    (hXA : X ⊆ A) : G.setNeighborSet X ⊆ B := fun w hw ↦ by
  obtain ⟨v, hvX, hadj⟩ := (G.mem_setNeighborSet X w).mp hw
  exact hbip.mem_of_mem_adj (hXA hvX) hadj

private lemma ncard_inter_add_compl [Finite V] (X S : Set V) :
    (X ∩ S).ncard + (Xᶜ ∩ S).ncard = S.ncard := by
  have hd : Disjoint (X ∩ S) (Xᶜ ∩ S) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]

private lemma image_compl_iso (φ : G ≃g H) (X : Set V) : (φ '' X)ᶜ = φ '' Xᶜ :=
  Set.ext fun w ↦
    ⟨fun hw ↦ ⟨φ.symm w, fun hm ↦ hw ⟨φ.symm w, hm, φ.apply_symm_apply w⟩, φ.apply_symm_apply w⟩,
     fun ⟨_, hv, h⟩ ⟨_, hv', h'⟩ ↦ hv (φ.injective (h'.trans h.symm) ▸ hv')⟩

private lemma sym2_map_injective {f : V → W} (hf : Injective f) : Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private lemma iso_edge_mem (φ : G ≃g H) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Sym2.map φ e ∈ H.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  exact H.mem_edgeSet.mpr (φ.map_adj_iff.mpr (G.mem_edgeSet.mp he))

private lemma iso_disjoint_edges (φ : G ≃g H) {e₁ e₂ : Sym2 V}
    (hd : Disjoint (e₁ : Set V) (e₂ : Set V)) :
    Disjoint (Sym2.map φ e₁ : Set W) (Sym2.map φ e₂ : Set W) := by
  rw [Set.disjoint_left]; intro w hw₁ hw₂; rw [SetLike.mem_coe, Sym2.mem_map] at hw₁ hw₂
  obtain ⟨x₁, hx₁, rfl⟩ := hw₁; obtain ⟨x₂, hx₂, heq⟩ := hw₂
  exact Set.disjoint_left.mp hd hx₁ (φ.injective heq ▸ hx₂)

/-- In a matching covered bipartite graph `G[A, B]`, both color classes have the same
cardinality. -/
theorem IsMatchingCovered.ncard_left_eq_ncard_right (hG : G.IsMatchingCovered)
    (hbip : G.IsBipartiteWith A B) : A.ncard = B.ncard :=
  let ⟨_, hM⟩ := hG.exists_isPerfectMatching; ncard_left_eq_ncard_right_of_pm hbip hM

/-- In a finite matching covered bipartite graph `G[A, B]`, `2 * |A| = |V|`. -/
theorem IsMatchingCovered.two_mul_ncard_left_eq_card [Finite V] (hG : G.IsMatchingCovered)
    (hbip : G.IsBipartiteWith A B) : 2 * A.ncard = Nat.card V :=
  let ⟨_, hM⟩ := hG.exists_isPerfectMatching; two_mul_ncard_left_eq_card_of_pm hbip hM

/-- Every vertex subset `X` of a finite matching covered graph satisfies `|X| ≤ |N(X)|`. -/
theorem IsMatchingCovered.ncard_le_setNeighborSet_ncard [Finite V] (hG : G.IsMatchingCovered)
    (X : Set V) : X.ncard ≤ (G.setNeighborSet X).ncard := by
  obtain ⟨M, hM⟩ := hG.exists_isPerfectMatching
  have hsub : pmPartner hM '' X ⊆ G.setNeighborSet X := by
    rintro _ ⟨x, hx, rfl⟩; exact pmPartner_mem_setNeighborSet hM hx
  exact (Set.ncard_image_of_injective X (pmPartner_injective hM)).symm.le.trans
    (Set.ncard_le_ncard hsub)

/-- **Hall $+1$ Surplus for Matching Covered Bipartite Graphs**: in a finite matching covered
bipartite graph `G[A, B]`, every proper nonempty subset `X ⊂ A` satisfies `|X| + 1 ≤ |N(X)|`. -/
theorem IsMatchingCovered.add_one_le_setNeighborSet_ncard [Finite V] (hG : G.IsMatchingCovered)
    (hbip : G.IsBipartiteWith A B) {X : Set V} (hXA : X ⊆ A) (h1 : 1 ≤ X.ncard)
    (hlt : X.ncard < A.ncard) : X.ncard + 1 ≤ (G.setNeighborSet X).ncard := by
  have hle := hG.ncard_le_setNeighborSet_ncard X
  by_contra hnot
  have heq_ncard : (G.setNeighborSet X).ncard = X.ncard := by omega
  let Z : Set V := X ∪ G.setNeighborSet X
  have hZne : Z.Nonempty :=
    ((Set.ncard_pos (Set.toFinite X)).mp (by omega)).mono Set.subset_union_left
  obtain ⟨a₀, ha₀A, ha₀X⟩ := (Set.ncard_pos (Set.toFinite (A \ X))).mp
    (by rw [Set.ncard_sdiff hXA]; omega)
  have hZcne : Zᶜ.Nonempty := ⟨a₀, fun hZ ↦ hZ.elim ha₀X fun hN ↦
    Set.disjoint_left.mp hbip.disjoint ha₀A (setNeighborSet_subset_right hbip hXA hN)⟩
  obtain ⟨e, heB⟩ := edgeBoundary_nonempty_of_connected hG.connected hZne hZcne
  have heG : e ∈ G.edgeSet := (mem_edgeBoundary_iff.mp heB).1
  obtain ⟨M, hM, heM⟩ := hG.exists_isPerfectMatching_of_mem heG
  have himg_sub : pmPartner hM '' X ⊆ G.setNeighborSet X := by
    rintro _ ⟨x, hx, rfl⟩; exact pmPartner_mem_setNeighborSet hM hx
  have himg_eq : pmPartner hM '' X = G.setNeighborSet X :=
    Set.eq_of_subset_of_ncard_le himg_sub (by
      rw [heq_ncard, Set.ncard_image_of_injective X (pmPartner_injective hM)]) (Set.toFinite _)
  obtain ⟨_, u, huZ, v, hvZ, rfl⟩ := mem_edgeBoundary_iff.mp heB
  rcases huZ with huX | huN
  · exact hvZ (Or.inr ((G.mem_setNeighborSet X v).mpr ⟨u, huX, G.mem_edgeSet.mp heG⟩))
  · rw [← himg_eq] at huN; obtain ⟨x, hxX, rfl⟩ := huN
    have hv_eq := pmPartner_eq_of_mem_edgeSet hM heM; rw [pmPartner_invol hM x] at hv_eq
    exact hvZ (Or.inl (hv_eq ▸ hxX))

end BipartiteMatchingHelpers

section NeighborhoodCharacterization

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

private lemma tight_shore_trivial_of_hall_add_two [Finite V] (hG : G.IsMatchingCovered)
    (hbip : G.IsBipartiteWith A B)
    (hHall : ∀ X ⊆ A, 1 ≤ X.ncard → X.ncard + 2 ≤ A.ncard →
      X.ncard + 2 ≤ (G.setNeighborSet X).ncard)
    {W : Set V} (hWB : (W ∩ B).ncard = (W ∩ A).ncard + 1)
    (hno : ∀ u ∈ W ∩ A, ∀ v ∈ Wᶜ ∩ B, ¬ G.Adj u v) :
    W.ncard = 1 ∨ Wᶜ.ncard = 1 := by
  have huniv := hG.bipartite_union_eq_univ hbip
  have hAB := hG.ncard_left_eq_ncard_right hbip
  have hNsub : G.setNeighborSet (W ∩ A) ⊆ W ∩ B := fun v hv ↦ by
    obtain ⟨u, huWA, hadj⟩ := (G.mem_setNeighborSet (W ∩ A) v).mp hv
    have hvB : v ∈ B := hbip.mem_of_mem_adj huWA.2 hadj
    by_contra hvW; exact hno u huWA v ⟨fun h ↦ hvW ⟨h, hvB⟩, hvB⟩ hadj
  have hNle : (G.setNeighborSet (W ∩ A)).ncard ≤ (W ∩ A).ncard + 1 :=
    (Set.ncard_le_ncard hNsub).trans hWB.le
  have hWA_le : (W ∩ A).ncard + 1 ≤ A.ncard := by
    rw [← hWB, hAB]; exact Set.ncard_le_ncard Set.inter_subset_right
  have hnot_mid : ¬ (1 ≤ (W ∩ A).ncard ∧ (W ∩ A).ncard + 2 ≤ A.ncard) := fun ⟨h1, hub⟩ ↦ by
    have := hHall (W ∩ A) Set.inter_subset_right h1 hub; omega
  have hpart : ∀ S : Set V, S.ncard = (S ∩ A).ncard + (S ∩ B).ncard := fun S ↦ by
    have hS : S = (S ∩ A) ∪ (S ∩ B) := by
      rw [← Set.inter_union_distrib_left, huniv, Set.inter_univ]
    have hd : Disjoint (S ∩ A) (S ∩ B) :=
      hbip.disjoint.mono Set.inter_subset_right Set.inter_subset_right
    exact (congrArg Set.ncard hS).trans (Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _))
  rcases (by omega : (W ∩ A).ncard = 0 ∨ (W ∩ A).ncard + 1 = A.ncard) with h0 | htop
  · left; have := hpart W; omega
  · right
    have := ncard_inter_add_compl W A
    have := ncard_inter_add_compl W B
    have := hpart Wᶜ
    omega

/-- **Lovász–Plummer Neighborhood Characterization of Braces**: a finite matching covered
bipartite graph `G[A, B]` is a brace if and only if every subset `X ⊆ A` with `1 ≤ |X|` and
`|X| + 2 ≤ |A|` satisfies `|X| + 2 ≤ |N(X)|`. -/
theorem isBrace_iff_setNeighborSet_ncard [Finite V] (hG : G.IsMatchingCovered)
    (hbip : G.IsBipartiteWith A B) :
    G.IsBrace ↔ ∀ X ⊆ A, 1 ≤ X.ncard → X.ncard + 2 ≤ A.ncard →
      X.ncard + 2 ≤ (G.setNeighborSet X).ncard := by
  have h2A := hG.two_mul_ncard_left_eq_card hbip
  have hAB := hG.ncard_left_eq_ncard_right hbip
  constructor
  · intro hBrace X hXA h1 hub
    have hle1 := hG.add_one_le_setNeighborSet_ncard hbip hXA h1 (by omega)
    by_contra hnot2
    have hNeq : (G.setNeighborSet X).ncard = X.ncard + 1 := by omega
    have hNB : G.setNeighborSet X ⊆ B := setNeighborSet_subset_right hbip hXA
    let Z : Set V := X ∪ G.setNeighborSet X
    have hZA : Z ∩ A = X := Set.Subset.antisymm
      (fun v ⟨hv, hvA⟩ ↦ hv.elim id fun hvN ↦
        False.elim (Set.disjoint_left.mp hbip.disjoint hvA (hNB hvN)))
      (fun v hv ↦ ⟨Or.inl hv, hXA hv⟩)
    have hZB : Z ∩ B = G.setNeighborSet X := Set.Subset.antisymm
      (fun v ⟨hv, hvB⟩ ↦ hv.elim
        (fun hvX ↦ False.elim (Set.disjoint_left.mp hbip.disjoint (hXA hvX) hvB)) id)
      (fun v hv ↦ ⟨Or.inr hv, hNB hv⟩)
    have hZ_ncard : Z.ncard = 2 * X.ncard + 1 := by
      rw [Set.ncard_union_eq (hbip.disjoint.mono hXA hNB) (Set.toFinite _) (Set.toFinite _), hNeq]
      omega
    have hno : ∀ u ∈ Z ∩ A, ∀ v ∈ Zᶜ ∩ B, ¬ G.Adj u v := by
      rw [hZA]; exact fun u huX v ⟨hvZ, _⟩ hadj ↦
        hvZ (Or.inr ((G.mem_setNeighborSet X v).mpr ⟨u, huX, hadj⟩))
    have htight : G.IsMatchingTightCut Z :=
      (hbip.isMatchingTightCut_iff_of_odd hG ⟨X.ncard, hZ_ncard⟩).mpr
        (Or.inl ⟨by rw [hZB, hZA, hNeq], hno⟩)
    have hsumZ : Z.ncard + Zᶜ.ncard = Nat.card V := by simpa using Set.ncard_add_ncard_compl Z
    rcases hBrace.trivial_of_isMatchingTightCut htight with htriv | htriv <;> omega
  · intro hHall
    refine (isBrace_def G).mpr ⟨hG, hbip.isBipartite, fun Z hZ ↦ ?_⟩
    rcases (hbip.isMatchingTightCut_iff_of_odd hG hZ.odd_ncard).mp hZ with
      ⟨hZB, hno⟩ | ⟨hZA, hno⟩
    · exact tight_shore_trivial_of_hall_add_two hG hbip hHall hZB hno
    · have := ncard_inter_add_compl Z A; have := ncard_inter_add_compl Z B
      have hZcB : (Zᶜ ∩ B).ncard = (Zᶜ ∩ A).ncard + 1 := by omega
      have hno' : ∀ u ∈ Zᶜ ∩ A, ∀ v ∈ Zᶜᶜ ∩ B, ¬ G.Adj u v := by
        rw [compl_compl]; exact fun u hu v hv hadj ↦ hno v hv u hu hadj.symm
      rcases tight_shore_trivial_of_hall_add_two hG hbip hHall hZcB hno' with h1 | h1
      · exact Or.inr h1
      · rw [compl_compl] at h1; exact Or.inl h1

/-- Projection of `isBrace_iff_setNeighborSet_ncard` for subsets `X ⊆ A` of a brace. -/
theorem IsBrace.add_two_le_setNeighborSet_ncard [Finite V] (hG : G.IsBrace)
    (hbip : G.IsBipartiteWith A B) {X : Set V} (hXA : X ⊆ A) (h1 : 1 ≤ X.ncard)
    (hub : X.ncard + 2 ≤ A.ncard) : X.ncard + 2 ≤ (G.setNeighborSet X).ncard :=
  (isBrace_iff_setNeighborSet_ncard hG.isMatchingCovered hbip).mp hG X hXA h1 hub

/-- **Neighbor-Closed Shore Vanishing in Braces**: let `G[A, B]` be a finite brace and `X ⊆ V`
satisfy `|X ∩ B| + 2 ≤ |B|` and `N(X ∩ B) ⊆ X ∩ A`. If `|X ∩ A| ≤ |X ∩ B| + 1`, then
`X ∩ B = ∅`. -/
theorem IsBrace.inter_right_eq_empty_of_setNeighborSet_subset [Finite V] (hG : G.IsBrace)
    (hbip : G.IsBipartiteWith A B) {X : Set V} (hXB : (X ∩ B).ncard + 2 ≤ B.ncard)
    (hN : G.setNeighborSet (X ∩ B) ⊆ X ∩ A) (hcard : (X ∩ A).ncard ≤ (X ∩ B).ncard + 1) :
    X ∩ B = ∅ := by
  by_cases h0 : (X ∩ B).ncard = 0
  · exact (Set.ncard_eq_zero (s := X ∩ B) (hs := Set.toFinite _)).mp h0
  · have := hG.add_two_le_setNeighborSet_ncard hbip.symm Set.inter_subset_right (by omega) hXB
    have := Set.ncard_le_ncard hN; omega

/-- Specialization of `IsBrace.inter_right_eq_empty_of_setNeighborSet_subset` when
`|X ∩ A| = |X ∩ B| + 1`. -/
theorem IsBrace.inter_right_eq_empty_of_ncard_eq_add_one [Finite V] (hG : G.IsBrace)
    (hbip : G.IsBipartiteWith A B) {X : Set V} (hXB : (X ∩ B).ncard + 2 ≤ B.ncard)
    (hN : G.setNeighborSet (X ∩ B) ⊆ X ∩ A) (hcard : (X ∩ A).ncard = (X ∩ B).ncard + 1) :
    X ∩ B = ∅ :=
  hG.inter_right_eq_empty_of_setNeighborSet_subset hbip hXB hN hcard.le

/-- If `G[A, B]` is a finite brace and `X ⊆ V` satisfies `|X ∩ B| + 2 ≤ |B|`,
`N(X ∩ B) ⊆ X ∩ A`, and `|X ∩ A| = |X ∩ B|`, then `X = ∅`. -/
theorem IsBrace.eq_empty_of_setNeighborSet_subset [Finite V] (hG : G.IsBrace)
    (hbip : G.IsBipartiteWith A B) {X : Set V} (hXB : (X ∩ B).ncard + 2 ≤ B.ncard)
    (hN : G.setNeighborSet (X ∩ B) ⊆ X ∩ A) (hcard : (X ∩ A).ncard = (X ∩ B).ncard) :
    X = ∅ := by
  have hB0 := hG.inter_right_eq_empty_of_setNeighborSet_subset hbip hXB hN (by omega)
  have hA0 : X ∩ A = ∅ := (Set.ncard_eq_zero (s := X ∩ A) (hs := Set.toFinite _)).mp
    (by rw [hcard, hB0, Set.ncard_empty])
  rw [← Set.inter_univ X, ← hG.isMatchingCovered.bipartite_union_eq_univ hbip,
    Set.inter_union_distrib_left, hA0, hB0, Set.empty_union]

/-- Every vertex in a finite brace on at least six vertices has at least three neighbors. -/
theorem IsBrace.three_le_ncard_neighborSet [Finite V] (hG : G.IsBrace) (h6 : 6 ≤ Nat.card V)
    (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  obtain ⟨A, B, hbip⟩ := hG.isBipartite.exists_isBipartiteWith
  have hsing : ({v} : Set V).ncard = 1 := Set.ncard_singleton v
  rcases (hG.isMatchingCovered.bipartite_union_eq_univ hbip ▸ Set.mem_univ v : v ∈ A ∪ B) with
    hvA | hvB
  · have := hG.isMatchingCovered.two_mul_ncard_left_eq_card hbip
    have h := hG.add_two_le_setNeighborSet_ncard hbip (Set.singleton_subset_iff.mpr hvA)
      (by omega) (by omega)
    rwa [G.setNeighborSet_singleton v, hsing] at h
  · have := hG.isMatchingCovered.two_mul_ncard_left_eq_card hbip.symm
    have h := hG.add_two_le_setNeighborSet_ncard hbip.symm (Set.singleton_subset_iff.mpr hvB)
      (by omega) (by omega)
    rwa [G.setNeighborSet_singleton v, hsing] at h

/-- Every vertex in a finite brace on at least six vertices has degree at least `3`. -/
theorem IsBrace.three_le_degree [Finite V] [G.LocallyFinite] (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) (v : V) : 3 ≤ G.degree v := by
  rw [← G.ncard_neighborSet v]; exact hG.three_le_ncard_neighborSet h6 v

end NeighborhoodCharacterization

section TwoExtendability

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **2-extendable** (Plummer, 1980) if it is connected, contains at least
one pair of vertex-disjoint edges, and every pair of vertex-disjoint edges extends to a perfect
matching of `G`. -/
def IsTwoExtendable (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∃ e₁ ∈ G.edgeSet, ∃ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
    ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V) →
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e₁ ∈ M.edgeSet ∧ e₂ ∈ M.edgeSet

/-- Unfolding characterization of `SimpleGraph.IsTwoExtendable`. -/
theorem isTwoExtendable_def (G : SimpleGraph V) :
    G.IsTwoExtendable ↔ G.Connected ∧
      (∃ e₁ ∈ G.edgeSet, ∃ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
      ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V) →
        ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e₁ ∈ M.edgeSet ∧ e₂ ∈ M.edgeSet :=
  Iff.rfl

@[simp, grind =]
theorem isTwoExtendable_iff {G : SimpleGraph V} :
    G.IsTwoExtendable ↔ G.Connected ∧
      (∃ e₁ ∈ G.edgeSet, ∃ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
      ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V) →
        ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e₁ ∈ M.edgeSet ∧ e₂ ∈ M.edgeSet :=
  Iff.rfl

/-- A 2-extendable graph is connected. -/
theorem IsTwoExtendable.connected (hG : G.IsTwoExtendable) : G.Connected := hG.1

/-- A 2-extendable graph contains at least two vertex-disjoint edges. -/
theorem IsTwoExtendable.exists_disjoint_edges (hG : G.IsTwoExtendable) :
    ∃ e₁ ∈ G.edgeSet, ∃ e₂ ∈ G.edgeSet, Disjoint (e₁ : Set V) (e₂ : Set V) := hG.2.1

/-- Every pair of vertex-disjoint edges in a 2-extendable graph lies in a perfect matching. -/
theorem IsTwoExtendable.exists_isPerfectMatching_of_disjoint (hG : G.IsTwoExtendable)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hd : Disjoint (e₁ : Set V) (e₂ : Set V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e₁ ∈ M.edgeSet ∧ e₂ ∈ M.edgeSet :=
  hG.2.2 e₁ he₁ e₂ he₂ hd

/-- Every 2-extendable graph admits a perfect matching. -/
theorem IsTwoExtendable.exists_isPerfectMatching (hG : G.IsTwoExtendable) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hG.exists_disjoint_edges
  obtain ⟨M, hM, _, _⟩ := hG.exists_isPerfectMatching_of_disjoint he₁ he₂ hd
  exact ⟨M, hM⟩

private lemma edge_ncard_eq_two {e : Sym2 V} (he : e ∈ G.edgeSet) : (e : Set V).ncard = 2 := by
  induction e using Sym2.ind with | _ u v =>
  have hset : (s(u, v) : Set V) = {u, v} := by ext z; simp
  rw [hset, Set.ncard_pair (G.mem_edgeSet.mp he).ne]

/-- Every finite 2-extendable graph has at least four vertices. -/
theorem IsTwoExtendable.four_le_card [Finite V] (hG : G.IsTwoExtendable) : 4 ≤ Nat.card V := by
  obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hG.exists_disjoint_edges
  calc 4 = ((e₁ : Set V) ∪ (e₂ : Set V)).ncard := by
        rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
          edge_ncard_eq_two he₁, edge_ncard_eq_two he₂]
    _ ≤ Nat.card V := (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ V)

/-- Every finite 2-extendable graph has an even number of vertices. -/
theorem IsTwoExtendable.even_card [Finite V] (hG : G.IsTwoExtendable) : Even (Nat.card V) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨M, hM⟩ := hG.exists_isPerfectMatching
  simpa [Nat.card_eq_fintype_card] using hM.even_card

private lemma isTwoExtendable_of_iso (φ : G ≃g H) (hG : G.IsTwoExtendable) :
    H.IsTwoExtendable := by
  refine ⟨hG.connected.map φ.toHom φ.surjective, ?_, ?_⟩
  · obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hG.exists_disjoint_edges
    exact ⟨Sym2.map φ e₁, iso_edge_mem φ he₁, Sym2.map φ e₂, iso_edge_mem φ he₂,
      iso_disjoint_edges φ hd⟩
  · intro f₁ hf₁ f₂ hf₂ hd
    obtain ⟨M, hM, hm₁, hm₂⟩ := hG.exists_isPerfectMatching_of_disjoint
      (iso_edge_mem φ.symm hf₁) (iso_edge_mem φ.symm hf₂) (iso_disjoint_edges φ.symm hd)
    have hPM := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
    obtain ⟨N, hN, hNeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp
      ((φ.isPerfectMatchingSet_image_iff M.edgeSet).mpr hPM)
    refine ⟨N, hN, ?_, ?_⟩ <;> rw [hNeq]
    · exact ⟨Sym2.map φ.symm f₁, hm₁, by simp [Sym2.map_map]⟩
    · exact ⟨Sym2.map φ.symm f₂, hm₂, by simp [Sym2.map_map]⟩

/-- Graph isomorphisms preserve 2-extendability. -/
theorem Iso.isTwoExtendable_iff (φ : G ≃g H) : G.IsTwoExtendable ↔ H.IsTwoExtendable :=
  ⟨isTwoExtendable_of_iso φ, isTwoExtendable_of_iso φ.symm⟩

private lemma orient_bipartite_edge {A B : Set V} (hbip : G.IsBipartiteWith A B) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ e = s(a, b) := by
  induction e using Sym2.ind with | _ u v =>
  have hadj := G.mem_edgeSet.mp he
  rcases hbip.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact ⟨u, huA, v, hvB, hadj, rfl⟩
  · exact ⟨v, hvA, u, huB, hadj.symm, Sym2.eq_swap⟩

private lemma disjoint_sym2_bipartite {A B : Set V} (hbip : G.IsBipartiteWith A B)
    {a₁ b₁ a₂ b₂ : V} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) : Disjoint (s(a₁, b₁) : Set V) (s(a₂, b₂) : Set V) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
  · exact ha h
  · exact Set.disjoint_left.mp hbip.disjoint ha₁ (h ▸ hb₂)
  · exact Set.disjoint_left.mp hbip.disjoint ha₂ (h.symm ▸ hb₁)
  · exact hb h

private lemma ncard_sdiff_pair_pos [Finite V] {S : Set V} (h3 : 3 ≤ S.ncard) (x y : V) :
    0 < (S \ {x, y}).ncard := by
  have hcov : S.ncard ≤ (S \ {x, y}).ncard + ({x, y} : Set V).ncard :=
    (Set.ncard_le_ncard (Set.subset_sdiff_union S {x, y})).trans (Set.ncard_union_le _ _)
  have hpair : ({x, y} : Set V).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by simp)
  omega

/-- Every finite brace on at least four vertices is 2-extendable. -/
theorem IsBrace.isTwoExtendable [Finite V] (hG : G.IsBrace) (h4 : 4 ≤ Nat.card V) :
    G.IsTwoExtendable := by
  classical
  obtain ⟨A, B, hbip⟩ := hG.isBipartite.exists_isBipartiteWith
  have hMC := hG.isMatchingCovered
  have h2A := hMC.two_mul_ncard_left_eq_card hbip
  have hAB := hMC.ncard_left_eq_ncard_right hbip
  have huniv := hMC.bipartite_union_eq_univ hbip
  refine ⟨hMC.connected, ?_, ?_⟩
  · obtain ⟨M₀, hM₀⟩ := hMC.exists_isPerfectMatching
    have h1A : 1 < A.ncard := by omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Set.one_lt_ncard_iff_nontrivial.mp h1A
    refine ⟨s(a₁, pmPartner hM₀ a₁), M₀.edgeSet_subset (pmPartner_adj hM₀ a₁),
      s(a₂, pmPartner hM₀ a₂), M₀.edgeSet_subset (pmPartner_adj hM₀ a₂),
      disjoint_sym2_bipartite hbip ha₁ (pmPartner_mem_right hbip hM₀ ha₁) ha₂
        (pmPartner_mem_right hbip hM₀ ha₂) hne (fun h ↦ hne (pmPartner_injective hM₀ h))⟩
  · intro e₁ he₁ e₂ he₂ hdisj
    obtain ⟨a₁, ha₁, b₁, hb₁, _, rfl⟩ := orient_bipartite_edge hbip he₁
    obtain ⟨a₂, ha₂, b₂, hb₂, _, rfl⟩ := orient_bipartite_edge hbip he₂
    have ha_ne : a₁ ≠ a₂ := fun h ↦
      Set.disjoint_left.mp hdisj (Sym2.mem_mk_left a₁ b₁) (h ▸ Sym2.mem_mk_left a₂ b₂)
    have hb_ne : b₁ ≠ b₂ := fun h ↦
      Set.disjoint_left.mp hdisj (Sym2.mem_mk_right a₁ b₁) (h ▸ Sym2.mem_mk_right a₂ b₂)
    let _ := Fintype.ofFinite V
    let A' : Set V := A \ {a₁, a₂}
    let B' : Set V := B \ {b₁, b₂}
    have hA'_ncard : A'.ncard = A.ncard - 2 := by
      rw [Set.ncard_sdiff (Set.pair_subset ha₁ ha₂), Set.ncard_pair ha_ne]
    have hB'_ncard : B'.ncard = A.ncard - 2 := by
      rw [Set.ncard_sdiff (Set.pair_subset hb₁ hb₂), Set.ncard_pair hb_ne, hAB]
    let t : ↥A' → Finset ↥B' := fun x ↦ Finset.univ.filter fun y ↦ G.Adj x.val y.val
    have hHall : ∀ s : Finset ↥A', s.card ≤ (s.biUnion t).card := fun s ↦ by
      by_cases hs : s.Nonempty
      · let S : Set V := Subtype.val '' (s : Set ↥A')
        have hSA' : S ⊆ A' := by rintro _ ⟨x, _, rfl⟩; exact x.property
        have hSA : S ⊆ A := hSA'.trans Set.sdiff_subset
        have hS_ncard : S.ncard = s.card := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        have hS1 : 1 ≤ S.ncard := hS_ncard ▸ Finset.one_le_card.mpr hs
        have hS_le : S.ncard ≤ A'.ncard := Set.ncard_le_ncard hSA'
        have hadd2 := hG.add_two_le_setNeighborSet_ncard hbip hSA hS1 (by omega)
        have hN_sub : G.setNeighborSet S \ {b₁, b₂} ⊆
            Subtype.val '' ((s.biUnion t : Finset ↥B') : Set ↥B') := fun w ⟨hwN, hwb⟩ ↦ by
          obtain ⟨_, ⟨x, hxs, rfl⟩, hadj⟩ := (G.mem_setNeighborSet S w).mp hwN
          refine ⟨⟨w, hbip.mem_of_mem_adj x.property.1 hadj, hwb⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨x, hxs, hadj⟩
        have hdiff_le : (G.setNeighborSet S \ {b₁, b₂}).ncard ≤ (s.biUnion t).card :=
          (Set.ncard_le_ncard hN_sub).trans_eq (by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset])
        have hN_le_add : (G.setNeighborSet S).ncard ≤
            (G.setNeighborSet S \ {b₁, b₂}).ncard + 2 := by
          have hsub := Set.subset_sdiff_union (G.setNeighborSet S) {b₁, b₂}
          have := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
          rwa [Set.ncard_pair hb_ne] at this
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
    obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hφ_adj : ∀ x : ↥A', G.Adj x.val (φ x).val := fun x ↦ by simpa [t] using hφ_mem x
    have hφ_bij : Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, hA'_ncard, hB'_ncard]⟩
    let E : Set (Sym2 V) := {s(a₁, b₁), s(a₂, b₂)} ∪ Set.range (fun x : ↥A' ↦ s(x.val, (φ x).val))
    have hPM : G.IsPerfectMatchingSet E := by
      rw [isPerfectMatchingSet_iff]
      refine ⟨⟨fun e he ↦ ?_, ?_⟩, fun v ↦ ?_⟩
      · rcases he with (rfl | rfl) | ⟨x, rfl⟩
        · exact he₁
        · exact he₂
        · exact G.mem_edgeSet.mpr (hφ_adj x)
      · have hdisj_range : ∀ (x : ↥A') {a b : V}, a ∈ A → b ∈ B →
            a ∈ ({a₁, a₂} : Set V) → b ∈ ({b₁, b₂} : Set V) →
            Disjoint (s(a, b) : Set V) (s(x.val, (φ x).val) : Set V) :=
          fun x a b ha hb ha12 hb12 ↦ disjoint_sym2_bipartite hbip ha hb x.property.1
              (φ x).property.1
            (fun h ↦ x.property.2 (h ▸ ha12)) (fun h ↦ (φ x).property.2 (h ▸ hb12))
        rintro f₁ hf₁ f₂ hf₂ hne
        rcases hf₁ with (rfl | rfl) | ⟨x₁, rfl⟩ <;> rcases hf₂ with (rfl | rfl) | ⟨x₂, rfl⟩
        · exact False.elim (hne rfl)
        · exact hdisj
        · exact hdisj_range x₂ ha₁ hb₁ (Or.inl rfl) (Or.inl rfl)
        · exact hdisj.symm
        · exact False.elim (hne rfl)
        · exact hdisj_range x₂ ha₂ hb₂ (Or.inr rfl) (Or.inr rfl)
        · exact (hdisj_range x₁ ha₁ hb₁ (Or.inl rfl) (Or.inl rfl)).symm
        · exact (hdisj_range x₁ ha₂ hb₂ (Or.inr rfl) (Or.inr rfl)).symm
        · have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg (fun x : ↥A' ↦ s(x.val, (φ x).val)) h)
          exact disjoint_sym2_bipartite hbip x₁.property.1 (φ x₁).property.1 x₂.property.1
              (φ x₂).property.1
            (Subtype.val_injective.ne hx_ne) (Subtype.val_injective.ne (hφ_inj.ne hx_ne))
      · rcases (huniv ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
        · by_cases hv12 : v ∈ ({a₁, a₂} : Set V)
          · rcases hv12 with rfl | rfl
            · exact ⟨s(v, b₁), Or.inl (Or.inl rfl), Sym2.mem_mk_left v b₁⟩
            · exact ⟨s(v, b₂), Or.inl (Or.inr rfl), Sym2.mem_mk_left v b₂⟩
          · exact ⟨s(v, (φ ⟨v, hvA, hv12⟩).val), Or.inr ⟨⟨v, hvA, hv12⟩, rfl⟩, Sym2.mem_mk_left v _⟩
        · by_cases hv12 : v ∈ ({b₁, b₂} : Set V)
          · rcases hv12 with rfl | rfl
            · exact ⟨s(a₁, v), Or.inl (Or.inl rfl), Sym2.mem_mk_right a₁ v⟩
            · exact ⟨s(a₂, v), Or.inl (Or.inr rfl), Sym2.mem_mk_right a₂ v⟩
          · obtain ⟨x, hx⟩ := hφ_bij.2 ⟨v, hvB, hv12⟩
            exact ⟨s(x.val, v), Or.inr ⟨x, by dsimp; rw [hx]⟩, Sym2.mem_mk_right x.val v⟩
    obtain ⟨M, hM, hMeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hPM
    exact ⟨M, hM, hMeq ▸ Or.inl (Or.inl rfl), hMeq ▸ Or.inl (Or.inr rfl)⟩

private lemma isBrace_of_isBipartite_and_isTwoExtendable_of_six_le [Finite V]
    (hbipG : G.IsBipartite) (h2ext : G.IsTwoExtendable) (h6 : 6 ≤ Nat.card V) : G.IsBrace := by
  obtain ⟨A, B, hbip⟩ := hbipG.exists_isBipartiteWith
  obtain ⟨e₀, he₀, _, _, _⟩ := h2ext.exists_disjoint_edges
  obtain ⟨M₀, hM₀⟩ := h2ext.exists_isPerfectMatching
  have h2A := two_mul_ncard_left_eq_card_of_pm hbip hM₀
  have hAB := ncard_left_eq_ncard_right_of_pm hbip hM₀
  have hMC : G.IsMatchingCovered := by
    refine (isMatchingCovered_def G).mpr ⟨h2ext.connected, ⟨e₀, he₀⟩, fun e he ↦ ?_⟩
    obtain ⟨a, ha, b, hb, _, rfl⟩ := orient_bipartite_edge hbip he
    obtain ⟨a', ha'A, ha'not⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (ncard_sdiff_pair_pos (S := A) (by omega) a (pmPartner hM₀ b))
    have ha'_ne : a ≠ a' := fun h ↦ ha'not (Or.inl h.symm)
    have hb'_ne : b ≠ pmPartner hM₀ a' := fun h ↦ by
      have := congrArg (pmPartner hM₀) h; rw [pmPartner_invol hM₀] at this
      exact ha'not (Set.mem_insert_of_mem a (Set.mem_singleton_iff.mpr this.symm))
    obtain ⟨M, hM, heM, _⟩ := h2ext.exists_isPerfectMatching_of_disjoint he
      (M₀.edgeSet_subset (pmPartner_adj hM₀ a'))
      (disjoint_sym2_bipartite hbip ha hb ha'A (pmPartner_mem_right hbip hM₀ ha'A) ha'_ne hb'_ne)
    exact ⟨M, hM, heM⟩
  rw [isBrace_iff_setNeighborSet_ncard hMC hbip]
  intro X hXA h1 hub
  have hle1 := hMC.add_one_le_setNeighborSet_ncard hbip hXA h1 (by omega)
  by_contra hnot2
  set N : Set V := G.setNeighborSet X
  have hNeq : N.ncard = X.ncard + 1 := by omega
  have hNB : N ⊆ B := setNeighborSet_subset_right hbip hXA
  have hno_single_B : ∀ b₀ ∈ N, ∃ b ∈ N \ {b₀}, ∃ a ∈ A \ X, G.Adj a b := by
    intro b₀ hb₀; by_contra hall; push Not at hall
    have hB'_ncard : (N \ {b₀}).ncard = X.ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hb₀), Set.ncard_singleton]; omega
    have hNB'_sub : G.setNeighborSet (N \ {b₀}) ⊆ X := fun a ha ↦ by
      obtain ⟨b, hbB', hadj⟩ := (G.mem_setNeighborSet (N \ {b₀}) a).mp ha
      have haA : a ∈ A := hbip.symm.mem_of_mem_adj (hNB hbB'.1) hadj
      by_contra haX; exact hall b hbB' a ⟨haA, haX⟩ hadj.symm
    have hsurp := hMC.add_one_le_setNeighborSet_ncard hbip.symm (X := N \ {b₀})
      (Set.sdiff_subset.trans hNB) (by omega) (by rw [hB'_ncard, ← hAB]; omega)
    have := Set.ncard_le_ncard hNB'_sub; omega
  have hno_single_A : ∀ a₀ ∈ A \ X, ∃ a ∈ (A \ X) \ {a₀}, ∃ b ∈ N, G.Adj a b := by
    intro a₀ ha₀; by_contra hall; push Not at hall
    have hXA_le : X.ncard ≤ A.ncard := Set.ncard_le_ncard hXA
    have hA'_ncard : ((A \ X) \ {a₀}).ncard = A.ncard - X.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha₀), Set.ncard_singleton,
        Set.ncard_sdiff hXA]
    have hNA'_sub : G.setNeighborSet ((A \ X) \ {a₀}) ⊆ B \ N := fun b hb ↦ by
      obtain ⟨a, haA', hadj⟩ := (G.mem_setNeighborSet ((A \ X) \ {a₀}) b).mp hb
      exact ⟨hbip.mem_of_mem_adj haA'.1.1 hadj, fun hbN ↦ hall a haA' b hbN hadj⟩
    have hBN_ncard : (B \ N).ncard = A.ncard - X.ncard - 1 := by
      have := Set.ncard_le_ncard hNB; rw [Set.ncard_sdiff hNB, ← hAB, hNeq]; omega
    have hsurp := hMC.add_one_le_setNeighborSet_ncard hbip (X := (A \ X) \ {a₀})
      (Set.sdiff_subset.trans Set.sdiff_subset) (by omega) (by rw [hA'_ncard]; omega)
    have := Set.ncard_le_ncard hNA'_sub; omega
  obtain ⟨b₀, hb₀⟩ := (Set.ncard_pos (Set.toFinite N)).mp (by omega)
  obtain ⟨b₁, ⟨hb₁N, _⟩, a₁, ha₁AX, hadj₁⟩ := hno_single_B b₀ hb₀
  obtain ⟨b₂, ⟨hb₂N, hb₂_ne⟩, a₂, ha₂AX, hadj₂⟩ := hno_single_B b₁ hb₁N
  obtain ⟨a₃, ⟨ha₃AX, ha₃_ne⟩, b₃, hb₃N, hadj₃⟩ := hno_single_A a₁ ha₁AX
  have hex_pair : ∃ u₁ ∈ A \ X, ∃ u₂ ∈ A \ X, ∃ v₁ ∈ N, ∃ v₂ ∈ N,
      u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ := by
    by_cases ha21 : a₂ = a₁
    · by_cases hb31 : b₃ = b₁
      · exact ⟨a₂, ha₂AX, a₃, ha₃AX, b₂, hb₂N, b₃, hb₃N,
          ha21 ▸ Ne.symm ha₃_ne, hb31 ▸ hb₂_ne, hadj₂, hadj₃⟩
      · exact ⟨a₁, ha₁AX, a₃, ha₃AX, b₁, hb₁N, b₃, hb₃N,
          Ne.symm ha₃_ne, Ne.symm hb31, hadj₁, hadj₃⟩
    · exact ⟨a₁, ha₁AX, a₂, ha₂AX, b₁, hb₁N, b₂, hb₂N,
        Ne.symm ha21, Ne.symm hb₂_ne, hadj₁, hadj₂⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hu_ne, hv_ne, hu₁v₁, hu₂v₂⟩ := hex_pair
  obtain ⟨M, hM, hm₁, hm₂⟩ := h2ext.exists_isPerfectMatching_of_disjoint
    (G.mem_edgeSet.mpr hu₁v₁) (G.mem_edgeSet.mpr hu₂v₂)
    (disjoint_sym2_bipartite hbip hu₁.1 (hNB hv₁) hu₂.1 (hNB hv₂) hu_ne hv_ne)
  have hX_into : pmPartner hM '' X ⊆ N \ {v₁, v₂} := by
    rintro _ ⟨x, hxX, rfl⟩
    refine ⟨pmPartner_mem_setNeighborSet hM hxX, ?_⟩
    rintro (h1 | h2)
    · have hv1 := pmPartner_eq_of_mem_edgeSet hM (Sym2.eq_swap ▸ hm₁)
      exact hu₁.2 ((by rw [← pmPartner_invol hM x, h1, hv1] : x = u₁) ▸ hxX)
    · have hv2 := pmPartner_eq_of_mem_edgeSet hM (Sym2.eq_swap ▸ hm₂)
      exact hu₂.2 ((by rw [← pmPartner_invol hM x, h2, hv2] : x = u₂) ▸ hxX)
  have hcard_X : X.ncard ≤ (N \ {v₁, v₂}).ncard :=
    (Set.ncard_image_of_injective X (pmPartner_injective hM)).symm.le.trans
      (Set.ncard_le_ncard hX_into)
  have hcard_diff : (N \ {v₁, v₂}).ncard = N.ncard - 2 := by
    rw [Set.ncard_sdiff (Set.pair_subset hv₁ hv₂), Set.ncard_pair hv_ne]
  omega

/-- **2-Extendability Characterization of Braces on at Least Six Vertices**: a finite graph `G`
with `6 ≤ |V|` is a brace if and only if it is bipartite and 2-extendable. -/
theorem isBrace_iff_isBipartite_and_isTwoExtendable_of_six_le [Finite V]
    (h6 : 6 ≤ Nat.card V) : G.IsBrace ↔ G.IsBipartite ∧ G.IsTwoExtendable :=
  ⟨fun hG ↦ ⟨hG.isBipartite, hG.isTwoExtendable (by omega)⟩,
   fun ⟨hbip, h2⟩ ↦ isBrace_of_isBipartite_and_isTwoExtendable_of_six_le hbip h2 h6⟩

private lemma equiv_fin_four {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (huniv : ({v₀, v₁, v₂, v₃} : Set V) = Set.univ) :
    ∃ f : Fin 4 ≃ V, f 0 = v₀ ∧ f 1 = v₁ ∧ f 2 = v₂ ∧ f 3 = v₃ := by
  let g : Fin 4 → V := ![v₀, v₁, v₂, v₃]
  have hinj : Injective g := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [g]
  have hsurj : Surjective g := fun x ↦ by
    rcases (huniv ▸ Set.mem_univ x : x ∈ ({v₀, v₁, v₂, v₃} : Set V)) with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, rfl, rfl, rfl, rfl⟩

private lemma iso_pathGraph_four_of_chain {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (huniv : ({v₀, v₁, v₂, v₃} : Set V) = Set.univ)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (n02 : ¬ G.Adj v₀ v₂) (n03 : ¬ G.Adj v₀ v₃) (n13 : ¬ G.Adj v₁ v₃) :
    Nonempty (G ≃g pathGraph 4) := by
  obtain ⟨f, hf0, hf1, hf2, hf3⟩ := equiv_fin_four h01 h02 h03 h12 h13 h23 huniv
  refine ⟨({ toEquiv := f, map_rel_iff' := ?_ } : pathGraph 4 ≃g G).symm⟩
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [hf0, hf1, hf2, hf3, pathGraph_adj, e01, e01.symm, e12, e12.symm, e23, e23.symm,
      n02, n03, n13, show ¬ G.Adj v₂ v₀ from fun h ↦ n02 h.symm,
      show ¬ G.Adj v₃ v₀ from fun h ↦ n03 h.symm, show ¬ G.Adj v₃ v₁ from fun h ↦ n13 h.symm]

/-- **2-Extendability Characterization of Braces**: a finite simple graph `G` on `4 ≤ |V|`
vertices not isomorphic to `pathGraph 4` is a brace if and only if it is bipartite and
2-extendable. -/
theorem isBrace_iff_isBipartite_and_isTwoExtendable [Finite V] (h4 : 4 ≤ Nat.card V)
    (hnotP4 : IsEmpty (G ≃g pathGraph 4)) :
    G.IsBrace ↔ G.IsBipartite ∧ G.IsTwoExtendable := by
  refine ⟨fun hG ↦ ⟨hG.isBipartite, hG.isTwoExtendable h4⟩, fun ⟨hbipG, h2ext⟩ ↦ ?_⟩
  have heven := h2ext.even_card
  by_cases h6 : 6 ≤ Nat.card V
  · exact isBrace_of_isBipartite_and_isTwoExtendable_of_six_le hbipG h2ext h6
  · obtain ⟨A, B, hbip⟩ := hbipG.exists_isBipartiteWith
    obtain ⟨M₀, hM₀⟩ := h2ext.exists_isPerfectMatching
    have h2A := two_mul_ncard_left_eq_card_of_pm hbip hM₀
    have hA2 : A.ncard = 2 := by obtain ⟨k, hk⟩ := heven; omega
    have hAB := ncard_left_eq_ncard_right_of_pm hbip hM₀
    have huniv := bipartite_union_eq_univ_of_pm hbip hM₀
    obtain ⟨a₀, a₁, ha_ne, hA_eq⟩ := Set.ncard_eq_two.mp hA2
    let b₀ : V := pmPartner hM₀ a₀
    let b₁ : V := pmPartner hM₀ a₁
    have ha₀A : a₀ ∈ A := hA_eq ▸ Or.inl rfl
    have ha₁A : a₁ ∈ A := hA_eq ▸ Or.inr rfl
    have hb₀B : b₀ ∈ B := pmPartner_mem_right hbip hM₀ ha₀A
    have hb₁B : b₁ ∈ B := pmPartner_mem_right hbip hM₀ ha₁A
    have hb_ne : b₀ ≠ b₁ := fun h ↦ ha_ne (pmPartner_injective hM₀ h)
    have hB_eq : B = {b₀, b₁} :=
      (Set.eq_of_subset_of_ncard_le (Set.pair_subset hb₀B hb₁B)
        (by rw [Set.ncard_pair hb_ne, ← hAB, hA2]) (Set.toFinite B)).symm
    have hadj00 : G.Adj a₀ b₀ := M₀.adj_sub (pmPartner_adj hM₀ a₀)
    have hadj11 : G.Adj a₁ b₁ := M₀.adj_sub (pmPartner_adj hM₀ a₁)
    have hdAB := Set.disjoint_left.mp hbip.disjoint
    have hneAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h ↦ hdAB hx (h ▸ hy)
    have hnoAA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy h ↦
      hdAB hy (hbip.mem_of_mem_adj hx h)
    have hnoBB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy h ↦
      hdAB (hbip.symm.mem_of_mem_adj hx h) hy
    have huniv4 : ({a₀, b₀, a₁, b₁} : Set V) = Set.univ := by
      ext x; have hx : x ∈ A ∪ B := huniv ▸ Set.mem_univ x; rw [hA_eq, hB_eq] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases hx with (rfl | rfl) | (rfl | rfl) <;> tauto
    have hcross : G.Adj a₀ b₁ ∨ G.Adj a₁ b₀ := by
      have hScne : ({a₀, b₀} : Set V)ᶜ.Nonempty := ⟨a₁, fun h ↦ by
        rcases h with h1 | h2
        · exact ha_ne h1.symm
        · exact hneAB a₁ ha₁A b₀ hb₀B h2⟩
      obtain ⟨e, heB⟩ := edgeBoundary_nonempty_of_connected h2ext.connected ⟨a₀, Or.inl rfl⟩ hScne
      obtain ⟨heG, u, huS, v, hvS, rfl⟩ := mem_edgeBoundary_iff.mp heB
      have hadj := G.mem_edgeSet.mp heG
      have hv4 : v ∈ ({a₀, b₀, a₁, b₁} : Set V) := huniv4 ▸ Set.mem_univ v
      rcases huS with hu | hu <;> rw [hu] at hadj <;> rcases hv4 with hv | hv | hv | hv
      · exact False.elim (hvS (Or.inl hv))
      · exact False.elim (hvS (Or.inr hv))
      · exact False.elim (hnoAA a₀ ha₀A a₁ ha₁A (hv ▸ hadj))
      · exact Or.inl (hv ▸ hadj)
      · exact False.elim (hvS (Or.inl hv))
      · exact False.elim (hvS (Or.inr hv))
      · exact Or.inr (hv ▸ hadj).symm
      · exact False.elim (hnoBB b₀ hb₀B b₁ hb₁B (hv ▸ hadj))
    have hboth : G.Adj a₀ b₁ ∧ G.Adj a₁ b₀ := by
      refine ⟨?_, ?_⟩
      · by_contra hnot01
        exact hnotP4.false (iso_pathGraph_four_of_chain
          (hneAB a₀ ha₀A b₀ hb₀B) ha_ne (hneAB a₀ ha₀A b₁ hb₁B)
          (hneAB a₁ ha₁A b₀ hb₀B).symm hb_ne (hneAB a₁ ha₁A b₁ hb₁B) huniv4
          hadj00 (hcross.resolve_left hnot01).symm hadj11
          (hnoAA a₀ ha₀A a₁ ha₁A) hnot01 (hnoBB b₀ hb₀B b₁ hb₁B)).some
      · by_contra hnot10
        have huniv_p : ({b₀, a₀, b₁, a₁} : Set V) = Set.univ := by
          rw [← huniv4]; ext x; simp; tauto
        exact hnotP4.false (iso_pathGraph_four_of_chain
          (hneAB a₀ ha₀A b₀ hb₀B).symm hb_ne (hneAB a₁ ha₁A b₀ hb₀B).symm
          (hneAB a₀ ha₀A b₁ hb₁B) ha_ne (hneAB a₁ ha₁A b₁ hb₁B).symm huniv_p
          hadj00.symm (hcross.resolve_right hnot10) hadj11.symm
          (hnoBB b₀ hb₀B b₁ hb₁B) (fun h ↦ hnot10 h.symm) (hnoAA a₀ ha₀A a₁ ha₁A)).some
    obtain ⟨f, hf0, hf1, hf2, hf3⟩ := equiv_fin_four
      (hneAB a₀ ha₀A b₀ hb₀B) ha_ne (hneAB a₀ ha₀A b₁ hb₁B)
      (hneAB a₁ ha₁A b₀ hb₀B).symm hb_ne (hneAB a₁ ha₁A b₁ hb₁B) huniv4
    have hiso : cycleGraph 4 ≃g G :=
      { toEquiv := f
        map_rel_iff' := by
          have hc4 : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
              (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
              (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 2) := by
            decide
          intro i j; rw [hc4 i j]; fin_cases i <;> fin_cases j <;>
            simp [hf0, hf1, hf2, hf3, hadj00, hadj00.symm, hadj11, hadj11.symm,
              hboth.1, hboth.1.symm, hboth.2, hboth.2.symm,
              hnoAA a₀ ha₀A a₁ ha₁A, hnoAA a₁ ha₁A a₀ ha₀A,
              hnoBB b₀ hb₀B b₁ hb₁B, hnoBB b₁ hb₁B b₀ hb₀B] }
    exact hiso.isBrace_iff.mp isBrace_cycleGraph_four

/-- **Sharpness witness**: `pathGraph 4` is bipartite and 2-extendable. -/
theorem isTwoExtendable_pathGraph_four :
    (pathGraph 4).IsBipartite ∧ (pathGraph 4).IsTwoExtendable := by
  have hbip : (pathGraph 4).IsBipartite :=
    ⟨Coloring.mk (fun v : Fin 4 ↦ if v.val % 2 = 0 then (0 : Fin 2) else 1) (by
      intro u v hadj; fin_cases u <;> fin_cases v <;>
        first | exact False.elim (by revert hadj; decide) | decide)⟩
  have h0 : ∀ v : Fin 4, (pathGraph 4).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact ⟨.cons (by decide) .nil⟩
    · exact ⟨.cons (u := 0) (v := 1) (by decide) (.cons (by decide) .nil)⟩
    · exact ⟨.cons (u := 0) (v := 1) (by decide)
        (.cons (v := 2) (by decide) (.cons (by decide) .nil))⟩
  have hconn : (pathGraph 4).Connected :=
    let _ : Nonempty (Fin 4) := ⟨0⟩; ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hdisj01_23 :
      Disjoint (s((0 : Fin 4), 1) : Set (Fin 4)) (s((2 : Fin 4), 3) : Set (Fin 4)) := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂; fin_cases z <;> simp_all
  have hPM_set : (pathGraph 4).IsPerfectMatchingSet {s(0, 1), s(2, 3)} := by
    rw [isPerfectMatchingSet_iff]
    refine ⟨⟨fun e he ↦ by rcases he with rfl | rfl <;> decide, ?_⟩, fun v ↦ ?_⟩
    · rintro e₁ (rfl | rfl) e₂ (rfl | rfl) hne
      · exact False.elim (hne rfl)
      · exact hdisj01_23
      · exact hdisj01_23.symm
      · exact False.elim (hne rfl)
    · fin_cases v
      · exact ⟨s(0, 1), Or.inl rfl, Sym2.mem_mk_left 0 1⟩
      · exact ⟨s(0, 1), Or.inl rfl, Sym2.mem_mk_right 0 1⟩
      · exact ⟨s(2, 3), Or.inr rfl, Sym2.mem_mk_left 2 3⟩
      · exact ⟨s(2, 3), Or.inr rfl, Sym2.mem_mk_right 2 3⟩
  obtain ⟨M, hM, hMeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hPM_set
  refine ⟨hbip, hconn, ⟨s(0, 1), by decide, s(2, 3), by decide, hdisj01_23⟩, ?_⟩
  intro e₁ he₁ e₂ he₂ hd
  have hmem : e₁ ∈ ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) ∧
      e₂ ∈ ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) := by
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have ha₁ : (pathGraph 4).Adj u₁ v₁ := (pathGraph 4).mem_edgeSet.mp he₁
    have ha₂ : (pathGraph 4).Adj u₂ v₂ := (pathGraph 4).mem_edgeSet.mp he₂
    have hnd : ∀ z : Fin 4, ¬ (z ∈ s(u₁, v₁) ∧ z ∈ s(u₂, v₂)) :=
      fun z ⟨h1, h2⟩ ↦ Set.disjoint_left.mp hd h1 h2
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> first
      | exact False.elim (by revert ha₁; decide)
      | exact False.elim (by revert ha₂; decide)
      | exact False.elim (hnd 0 (by decide))
      | exact False.elim (hnd 1 (by decide))
      | exact False.elim (hnd 2 (by decide))
      | simp [Sym2.eq_swap]
  exact ⟨M, hM, hMeq ▸ hmem.1, hMeq ▸ hmem.2⟩

/-- `pathGraph 4` is not a brace. -/
theorem not_isBrace_pathGraph_four : ¬ (pathGraph 4).IsBrace :=
  fun h ↦ not_isMatchingCovered_pathGraph_four h.isMatchingCovered

/-- Deleting any single edge from a finite brace on at least six vertices preserves being
matching covered. -/
theorem IsBrace.isMatchingCovered_deleteEdges_singleton [Finite V] (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).IsMatchingCovered := by
  obtain ⟨A, B, hbip⟩ := hG.isBipartite.exists_isBipartiteWith
  obtain ⟨u, huA, v, hvB, hadj_uv, rfl⟩ := orient_bipartite_edge hbip he
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  have h2ext := hG.isTwoExtendable (by omega)
  have hdeg_u : 3 ≤ (G.neighborSet u).ncard := hG.three_le_ncard_neighborSet h6 u
  have hex_pm : ∀ f ∈ G'.edgeSet, ∃ M : G'.Subgraph, M.IsPerfectMatching ∧ f ∈ M.edgeSet := by
    intro f hf
    rw [G.edgeSet_deleteEdges {s(u, v)}, Set.mem_sdiff, Set.mem_singleton_iff] at hf
    obtain ⟨hfG, hf_ne⟩ := hf
    obtain ⟨a, haA, b, hbB, _, rfl⟩ := orient_bipartite_edge hbip hfG
    have lift_pm : ∀ {M : G.Subgraph}, M.IsPerfectMatching → s(a, b) ∈ M.edgeSet →
        s(u, v) ∉ M.edgeSet → ∃ N : G'.Subgraph, N.IsPerfectMatching ∧ s(a, b) ∈ N.edgeSet := by
      intro M hM habM huv_not
      have hPM := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
      have hPM' : G'.IsPerfectMatchingSet M.edgeSet := by
        rw [isPerfectMatchingSet_iff] at hPM ⊢; refine ⟨⟨fun g hg ↦ ?_, hPM.1.2⟩, hPM.2⟩
        rw [G.edgeSet_deleteEdges {s(u, v)}, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨hPM.1.1 hg, fun hge ↦ huv_not (hge ▸ hg)⟩
      obtain ⟨N, hN, hNeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hPM'
      exact ⟨N, hN, hNeq ▸ habM⟩
    by_cases hau : a = u
    · subst hau; obtain ⟨M, hM, habM⟩ := hG.isMatchingCovered.exists_isPerfectMatching_of_mem hfG
      exact lift_pm hM habM fun huvM ↦ hf_ne (congrArg _
        ((pmPartner_eq_of_mem_edgeSet hM habM).symm.trans (pmPartner_eq_of_mem_edgeSet hM huvM)))
    · obtain ⟨w, hw_adj, hwnot⟩ :=
        (Set.ncard_pos (Set.toFinite _)).mp (ncard_sdiff_pair_pos hdeg_u v b)
      have hwv : w ≠ v := fun h ↦ hwnot (Or.inl h)
      have hwb : w ≠ b := fun h ↦ hwnot (Set.mem_insert_of_mem v (Set.mem_singleton_iff.mpr h))
      obtain ⟨M, hM, huwM, habM⟩ := h2ext.exists_isPerfectMatching_of_disjoint
        (G.mem_edgeSet.mpr hw_adj) hfG (disjoint_sym2_bipartite hbip huA
          (hbip.mem_of_mem_adj huA hw_adj) haA hbB (Ne.symm hau) hwb)
      exact lift_pm hM habM fun huvM ↦ hwv
        ((pmPartner_eq_of_mem_edgeSet hM huwM).symm.trans (pmPartner_eq_of_mem_edgeSet hM huvM))
  have hne_edge : G'.edgeSet.Nonempty := by
    obtain ⟨w, hw_adj, hwv⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet u \ {v}))).mp
      (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hadj_uv), Set.ncard_singleton]; omega)
    refine ⟨s(u, w), ?_⟩
    rw [G.edgeSet_deleteEdges {s(u, v)}, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨G.mem_edgeSet.mpr hw_adj, fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hwv rfl
    · exact Set.disjoint_left.mp hbip.disjoint huA hvB
  have hreach_uv : G'.Reachable u v := by
    by_contra hnot_reach
    let C : Set V := {x : V | G'.Reachable u x}
    have huC : u ∈ C := Reachable.refl u
    have hvC : v ∉ C := hnot_reach
    have hstay : ∀ {x y : V}, x ∈ C → G.Adj x y → s(x, y) ≠ s(u, v) → y ∈ C :=
      fun hx hadj hne ↦ hx.trans (deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable
    obtain ⟨f₀, hf₀⟩ := hne_edge; obtain ⟨M₀', hM₀', _⟩ := hex_pm f₀ hf₀
    have hPM₀ : G.IsPerfectMatchingSet M₀'.edgeSet := by
      have h0 := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM₀').2
      rw [isPerfectMatchingSet_iff] at h0 ⊢; refine ⟨⟨fun g hg ↦ ?_, h0.1.2⟩, h0.2⟩
      have hg' := h0.1.1 hg; rw [G.edgeSet_deleteEdges {s(u, v)}] at hg'; exact hg'.1
    obtain ⟨M₀, hM₀, hM₀_eq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hPM₀
    have hM₀_ne : ∀ x : V, s(x, pmPartner hM₀ x) ≠ s(u, v) := fun x h ↦ by
      have hxM₀ : s(x, pmPartner hM₀ x) ∈ M₀.edgeSet := pmPartner_adj hM₀ x
      have hm := M₀'.edgeSet_subset (hM₀_eq ▸ hxM₀)
      rw [G.edgeSet_deleteEdges {s(u, v)}] at hm; exact hm.2 h
    have hC_img₀ : pmPartner hM₀ '' (C ∩ A) = C ∩ B := Set.Subset.antisymm
      (by rintro _ ⟨x, ⟨hxC, hxA⟩, rfl⟩
          exact ⟨hstay hxC (M₀.adj_sub (pmPartner_adj hM₀ x)) (hM₀_ne x),
            pmPartner_mem_right hbip hM₀ hxA⟩)
      (fun y ⟨hyC, hyB⟩ ↦ ⟨pmPartner hM₀ y,
        ⟨hstay hyC (M₀.adj_sub (pmPartner_adj hM₀ y)) (hM₀_ne y),
          pmPartner_mem_right hbip.symm hM₀ hyB⟩, pmPartner_invol hM₀ y⟩)
    have hCB_eq₀ : (C ∩ B).ncard = (C ∩ A).ncard := by
      rw [← hC_img₀, Set.ncard_image_of_injective _ (pmPartner_injective hM₀)]
    obtain ⟨M₁, hM₁, huv₁⟩ := hG.isMatchingCovered.exists_isPerfectMatching_of_mem he
    have hτu : pmPartner hM₁ u = v := pmPartner_eq_of_mem_edgeSet hM₁ huv₁
    have hC_img₁ : pmPartner hM₁ '' ((C ∩ A) \ {u}) = C ∩ B := Set.Subset.antisymm
      (by rintro _ ⟨x, ⟨⟨hxC, hxA⟩, hxu⟩, rfl⟩
          have hne_uv : s(x, pmPartner hM₁ x) ≠ s(u, v) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hxu rfl
            · exact Set.disjoint_left.mp hbip.disjoint hxA hvB
          exact ⟨hstay hxC (M₁.adj_sub (pmPartner_adj hM₁ x)) hne_uv,
            pmPartner_mem_right hbip hM₁ hxA⟩)
      (fun y ⟨hyC, hyB⟩ ↦ by
        have hx_ne_u : pmPartner hM₁ y ≠ u := fun h ↦ by
          have := congrArg (pmPartner hM₁) h
          rw [pmPartner_invol hM₁ y, hτu] at this; exact hvC (this ▸ hyC)
        have hne_vu : s(y, pmPartner hM₁ y) ≠ s(u, v) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, hpu⟩
          · exact Set.disjoint_left.mp hbip.disjoint huA hyB
          · exact hx_ne_u hpu
        exact ⟨pmPartner hM₁ y, ⟨⟨hstay hyC (M₁.adj_sub (pmPartner_adj hM₁ y)) hne_vu,
          pmPartner_mem_right hbip.symm hM₁ hyB⟩, hx_ne_u⟩, pmPartner_invol hM₁ y⟩)
    have hCB_eq₁ : (C ∩ B).ncard = ((C ∩ A) \ {u}).ncard := by
      rw [← hC_img₁, Set.ncard_image_of_injective _ (pmPartner_injective hM₁)]
    have hCA_pos : 0 < (C ∩ A).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huC, huA⟩
    have hdiff_u : ((C ∩ A) \ {u}).ncard = (C ∩ A).ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (show u ∈ C ∩ A from ⟨huC, huA⟩)),
        Set.ncard_singleton]
    omega
  have hconn' : G'.Connected := by
    let _ : Nonempty V := ⟨u⟩; refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hG.isMatchingCovered.connected.preconnected x y
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hadj _ ih =>
      by_cases hab : s(a, b) = s(u, v)
      · exact (Sym2.eq_iff.mp hab).elim (fun ⟨rfl, rfl⟩ ↦ hreach_uv.trans ih)
          (fun ⟨rfl, rfl⟩ ↦ hreach_uv.symm.trans ih)
      · exact (deleteEdges_adj.mpr ⟨hadj, hab⟩).reachable.trans ih
  exact (isMatchingCovered_def G').mpr ⟨hconn', hne_edge, hex_pm⟩

end TwoExtendability

section ThinEdgesAndSCuts

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge `e` of `G` is **thin** if `e ∈ E(G)` and every tight cut `∂(X)` of `G - e` satisfies
`|X| ≤ 3` or `|Xᶜ| ≤ 3`. -/
def IsThinEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧
    ∀ X : Set V, (G.deleteEdges {e}).IsMatchingTightCut X → X.ncard ≤ 3 ∨ Xᶜ.ncard ≤ 3

/-- Unfolding characterization of `SimpleGraph.IsThinEdge`. -/
theorem isThinEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsThinEdge e ↔ e ∈ G.edgeSet ∧
      ∀ X : Set V, (G.deleteEdges {e}).IsMatchingTightCut X → X.ncard ≤ 3 ∨ Xᶜ.ncard ≤ 3 :=
  Iff.rfl

@[simp, grind =]
theorem isThinEdge_iff {G : SimpleGraph V} {e : Sym2 V} :
    G.IsThinEdge e ↔ e ∈ G.edgeSet ∧
      ∀ X : Set V, (G.deleteEdges {e}).IsMatchingTightCut X → X.ncard ≤ 3 ∨ Xᶜ.ncard ≤ 3 :=
  Iff.rfl

/-- Every thin edge of `G` belongs to `G.edgeSet`. -/
theorem IsThinEdge.edge_mem {e : Sym2 V} (he : G.IsThinEdge e) : e ∈ G.edgeSet := he.1

/-- Tight-cut shore bound for a thin edge. -/
theorem IsThinEdge.ncard_le_three_or_compl {e : Sym2 V} (he : G.IsThinEdge e) {X : Set V}
    (hX : (G.deleteEdges {e}).IsMatchingTightCut X) : X.ncard ≤ 3 ∨ Xᶜ.ncard ≤ 3 := he.2 X hX

/-- Set of thin edges of `G`. -/
def thinEdges (G : SimpleGraph V) : Set (Sym2 V) := {e | G.IsThinEdge e}

/-- Unfolding definition of `SimpleGraph.thinEdges`. -/
theorem thinEdges_def (G : SimpleGraph V) : G.thinEdges = {e | G.IsThinEdge e} := by rfl

@[simp, grind =]
theorem mem_thinEdges_iff {e : Sym2 V} : e ∈ G.thinEdges ↔ G.IsThinEdge e := Iff.rfl

/-- `G.thinEdges` is a subset of `G.edgeSet`. -/
theorem thinEdges_subset_edgeSet (G : SimpleGraph V) : G.thinEdges ⊆ G.edgeSet := fun _ he ↦ he.1

/-- Set of nonthin edges of `G`, i.e. edges of `G` that are not thin. -/
def nonthinEdges (G : SimpleGraph V) : Set (Sym2 V) := G.edgeSet \ G.thinEdges

/-- Unfolding definition of `SimpleGraph.nonthinEdges`. -/
theorem nonthinEdges_def (G : SimpleGraph V) : G.nonthinEdges = G.edgeSet \ G.thinEdges := by rfl

@[simp, grind =]
theorem mem_nonthinEdges_iff {e : Sym2 V} :
    e ∈ G.nonthinEdges ↔ e ∈ G.edgeSet ∧ ¬ G.IsThinEdge e := Iff.rfl

/-- `G.nonthinEdges` is a subset of `G.edgeSet`. -/
theorem nonthinEdges_subset_edgeSet (G : SimpleGraph V) : G.nonthinEdges ⊆ G.edgeSet :=
  Set.sdiff_subset

/-- `G.thinEdges` and `G.nonthinEdges` partition `G.edgeSet`. -/
theorem thinEdges_union_nonthinEdges (G : SimpleGraph V) :
    G.thinEdges ∪ G.nonthinEdges = G.edgeSet := Set.union_sdiff_cancel G.thinEdges_subset_edgeSet

/-- `G.thinEdges` and `G.nonthinEdges` are disjoint. -/
theorem disjoint_thinEdges_nonthinEdges (G : SimpleGraph V) :
    Disjoint G.thinEdges G.nonthinEdges := disjoint_sdiff_self_right

/-- Cardinality partition `|thinEdges| + |nonthinEdges| = |E(G)|` on finite graphs. -/
theorem ncard_thinEdges_add_ncard_nonthinEdges [Finite V] (G : SimpleGraph V) :
    G.thinEdges.ncard + G.nonthinEdges.ncard = G.edgeSet.ncard := by
  rw [← Set.ncard_union_eq G.disjoint_thinEdges_nonthinEdges (Set.toFinite _) (Set.toFinite _),
    G.thinEdges_union_nonthinEdges]

private def deleteEdgeIso (φ : G ≃g H) (e : Sym2 V) :
    G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map φ e} where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, Set.mem_singleton_iff]
    refine and_congr φ.map_adj_iff (not_congr ?_)
    change Sym2.map φ s(u, v) = Sym2.map φ e ↔ s(u, v) = e
    exact (sym2_map_injective φ.injective).eq_iff

/-- Graph isomorphisms preserve thin edges. -/
theorem Iso.isThinEdge_map_iff (φ : G ≃g H) (e : Sym2 V) :
    H.IsThinEdge (Sym2.map φ e) ↔ G.IsThinEdge e := by
  have hedge : Sym2.map φ e ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with | _ u v => simp [φ.map_adj_iff]
  refine ⟨fun ⟨heH, hcutH⟩ ↦ ⟨hedge.mp heH, fun X hX ↦ ?_⟩,
    fun ⟨heG, hcutG⟩ ↦ ⟨hedge.mpr heG, fun Y hY ↦ ?_⟩⟩
  · have hcoe : (⇑(deleteEdgeIso φ e) : V → W) = ⇑φ := rfl
    have hX' := ((deleteEdgeIso φ e).isMatchingTightCut_image_iff X).mpr hX
    rw [hcoe] at hX'
    rcases hcutH (φ '' X) hX' with h3 | h3
    · left; rwa [Set.ncard_image_of_injective X φ.injective] at h3
    · right; rwa [image_compl_iso φ X, Set.ncard_image_of_injective Xᶜ φ.injective] at h3
  · have hcoe : (⇑(deleteEdgeIso φ e).symm : W → V) = ⇑φ.symm := rfl
    have hY' := ((deleteEdgeIso φ e).symm.isMatchingTightCut_image_iff Y).mpr hY
    rw [hcoe] at hY'
    rcases hcutG (φ.symm '' Y) hY' with h3 | h3
    · left; rwa [Set.ncard_image_of_injective Y φ.symm.injective] at h3
    · right
      rwa [image_compl_iso φ.symm Y, Set.ncard_image_of_injective Yᶜ φ.symm.injective] at h3

/-- Graph isomorphisms preserve the number of thin edges. -/
theorem Iso.ncard_thinEdges_eq (φ : G ≃g H) : G.thinEdges.ncard = H.thinEdges.ncard := by
  have himg : Sym2.map φ '' G.thinEdges = H.thinEdges := Set.Subset.antisymm
    (by rintro _ ⟨e, he, rfl⟩; exact (φ.isThinEdge_map_iff e).mpr he)
    (fun f hf ↦ by
      have hmap : Sym2.map φ (Sym2.map φ.symm f) = f := by simp [Sym2.map_map]
      exact ⟨Sym2.map φ.symm f, (φ.isThinEdge_map_iff _).mp (hmap.symm ▸ hf), hmap⟩)
  rw [← himg, Set.ncard_image_of_injective _ (sym2_map_injective φ.injective)]

/-- In any finite graph on at most six vertices, every edge is thin. -/
theorem isThinEdge_of_card_le_six [Finite V] (hle : Nat.card V ≤ 6) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : G.IsThinEdge e := by
  refine ⟨he, fun X _ ↦ ?_⟩
  have hsum : X.ncard + Xᶜ.ncard = Nat.card V := by simpa using Set.ncard_add_ncard_compl X
  omega

/-- In a finite graph on at most six vertices, `G.thinEdges = G.edgeSet`. -/
theorem thinEdges_eq_edgeSet_of_card_le_six [Finite V] (hle : Nat.card V ≤ 6) :
    G.thinEdges = G.edgeSet :=
  Set.Subset.antisymm G.thinEdges_subset_edgeSet fun _ he ↦ isThinEdge_of_card_le_six hle he

/-- In a finite graph on at most six vertices, `G.nonthinEdges = ∅`. -/
theorem nonthinEdges_eq_empty_of_card_le_six [Finite V] (hle : Nat.card V ≤ 6) :
    G.nonthinEdges = ∅ := by
  rw [nonthinEdges_def, thinEdges_eq_edgeSet_of_card_le_six hle, Set.sdiff_self]

/-- An **$S$-cut** of `G` associated with an edge `e` is a tight cut `∂(X)` of `G - e` such that
`|X| ≥ 4` and `|Xᶜ| ≥ 4`. -/
def IsSCut (G : SimpleGraph V) (e : Sym2 V) (X : Set V) : Prop :=
  e ∈ G.edgeSet ∧ (G.deleteEdges {e}).IsMatchingTightCut X ∧ 4 ≤ X.ncard ∧ 4 ≤ Xᶜ.ncard

/-- Unfolding characterization of `SimpleGraph.IsSCut`. -/
theorem isSCut_def (G : SimpleGraph V) (e : Sym2 V) (X : Set V) :
    G.IsSCut e X ↔
      e ∈ G.edgeSet ∧ (G.deleteEdges {e}).IsMatchingTightCut X ∧ 4 ≤ X.ncard ∧ 4 ≤ Xᶜ.ncard :=
  Iff.rfl

@[simp, grind =]
theorem isSCut_iff {G : SimpleGraph V} {e : Sym2 V} {X : Set V} :
    G.IsSCut e X ↔
      e ∈ G.edgeSet ∧ (G.deleteEdges {e}).IsMatchingTightCut X ∧ 4 ≤ X.ncard ∧ 4 ≤ Xᶜ.ncard :=
  Iff.rfl

/-- If `X` is an $S$-cut for `e`, then `e ∈ G.edgeSet`. -/
theorem IsSCut.edge_mem {e : Sym2 V} {X : Set V} (hS : G.IsSCut e X) : e ∈ G.edgeSet := hS.1

/-- If `X` is an $S$-cut for `e`, then `X` is a tight cut of `G - e`. -/
theorem IsSCut.isMatchingTightCut {e : Sym2 V} {X : Set V} (hS : G.IsSCut e X) :
    (G.deleteEdges {e}).IsMatchingTightCut X := hS.2.1

/-- Lower shore-size bound `4 ≤ |X|` for an $S$-cut. -/
theorem IsSCut.four_le_ncard {e : Sym2 V} {X : Set V} (hS : G.IsSCut e X) : 4 ≤ X.ncard :=
  hS.2.2.1

/-- Lower co-shore-size bound `4 ≤ |Xᶜ|` for an $S$-cut. -/
theorem IsSCut.four_le_ncard_compl {e : Sym2 V} {X : Set V} (hS : G.IsSCut e X) :
    4 ≤ Xᶜ.ncard := hS.2.2.2

/-- Complement symmetry of $S$-cuts. -/
theorem IsSCut.compl {e : Sym2 V} {X : Set V} (hS : G.IsSCut e X) : G.IsSCut e Xᶜ := by
  refine ⟨hS.1, hS.2.1.compl, hS.2.2.2, ?_⟩; rw [compl_compl]; exact hS.2.2.1

/-- Any edge admitting an $S$-cut is nonthin. -/
theorem IsSCut.mem_nonthinEdges {e : Sym2 V} {X : Set V} (hS : G.IsSCut e X) :
    e ∈ G.nonthinEdges := by
  rw [mem_nonthinEdges_iff]; refine ⟨hS.1, fun hthin ↦ ?_⟩
  rcases hthin.ncard_le_three_or_compl hS.2.1 with h3 | h3 <;> [exact absurd hS.2.2.1 (by omega);
    exact absurd hS.2.2.2 (by omega)]

/-- Every nonthin edge admits an $S$-cut. -/
theorem exists_isSCut_of_mem_nonthinEdges {e : Sym2 V} (he : e ∈ G.nonthinEdges) :
    ∃ X : Set V, G.IsSCut e X := by
  obtain ⟨heG, hnot⟩ := mem_nonthinEdges_iff.mp he
  rw [isThinEdge_iff, not_and_or] at hnot
  have hnot' := hnot.resolve_left (not_not.mpr heG); push Not at hnot'
  obtain ⟨X, htight, hX, hXc⟩ := hnot'
  exact ⟨X, heG, htight, by omega, by omega⟩

/-- An edge is nonthin if and only if it admits an $S$-cut. -/
theorem mem_nonthinEdges_iff_exists_isSCut {e : Sym2 V} :
    e ∈ G.nonthinEdges ↔ ∃ X : Set V, G.IsSCut e X :=
  ⟨exists_isSCut_of_mem_nonthinEdges, fun ⟨_, hX⟩ ↦ hX.mem_nonthinEdges⟩

/-- **Structure of an $S$-Cut in a Brace**: let `G[A, B]` be a finite brace and let `X` be an
$S$-cut associated with `s(u, v)` with `u ∈ X ∩ A`. Then `|X ∩ B| = |X ∩ A| + 1` and `s(u, v)` is
the unique edge of `G` joining `X ∩ A` to `Xᶜ ∩ B` (in particular `v ∈ Xᶜ ∩ B`). -/
theorem IsSCut.card_inter_and_cross_eq [Finite V] {A B X : Set V} {u v : V}
    (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B) (hS : G.IsSCut s(u, v) X)
    (hu : u ∈ X ∩ A) :
    (X ∩ B).ncard = (X ∩ A).ncard + 1 ∧
      {e ∈ G.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)} = {s(u, v)} := by
  have hvB : v ∈ B := hbip.mem_of_mem_adj hu.2 (G.mem_edgeSet.mp hS.edge_mem)
  have hbip' : (G.deleteEdges {s(u, v)}).IsBipartiteWith A B :=
    ⟨hbip.disjoint, fun _ _ h ↦ hbip.mem_of_adj (deleteEdges_le _ h)⟩
  have htight' := hS.isMatchingTightCut
  have hodd : Odd X.ncard := htight'.odd_ncard
  have h4X := hS.four_le_ncard; have h4Xc := hS.four_le_ncard_compl
  rcases (hbip'.isMatchingTightCut_iff_of_odd htight'.isMatchingCovered hodd).mp htight' with
    ⟨hXB, hno'⟩ | ⟨hXA, hno'⟩
  · have hvXc : v ∈ Xᶜ := by
      by_contra hvX; rw [Set.mem_compl_iff, not_not] at hvX
      have hnoG : ∀ x ∈ X ∩ A, ∀ y ∈ Xᶜ ∩ B, ¬ G.Adj x y := fun x hx y hy hadj ↦ by
        have hne : s(x, y) ≠ s(u, v) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hy.1 hvX
          · exact Set.disjoint_left.mp hbip.disjoint hx.2 hvB
        exact hno' x hx y hy (deleteEdges_adj.mpr ⟨hadj, hne⟩)
      have htightG :=
        (hbip.isMatchingTightCut_iff_of_odd hG.isMatchingCovered hodd).mpr (Or.inl ⟨hXB, hnoG⟩)
      rcases hG.trivial_of_isMatchingTightCut htightG with h1 | h1 <;> omega
    refine ⟨hXB, ?_⟩
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨hS.edge_mem, u, hu, v, ⟨hvXc, hvB⟩, rfl⟩⟩
    rintro ⟨heG, x, hx, y, hy, rfl⟩; by_contra hne
    exact hno' x hx y hy (deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp heG, hne⟩)
  · exfalso
    have hnoG : ∀ x ∈ X ∩ B, ∀ y ∈ Xᶜ ∩ A, ¬ G.Adj x y := fun x hx y hy hadj ↦ by
      have hne : s(x, y) ≠ s(u, v) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Set.disjoint_left.mp hbip.disjoint hu.2 hx.2
        · exact hy.1 hu.1
      exact hno' x hx y hy (deleteEdges_adj.mpr ⟨hadj, hne⟩)
    have htightG :=
      (hbip.isMatchingTightCut_iff_of_odd hG.isMatchingCovered hodd).mpr (Or.inr ⟨hXA, hnoG⟩)
    rcases hG.trivial_of_isMatchingTightCut htightG with h1 | h1 <;> omega

/-- If `X` is an $S$-cut for `s(u, v)` in a finite brace `G[A, B]` with `u ∈ X ∩ A`, then
`v ∈ Xᶜ ∩ B`. -/
theorem IsSCut.mem_compl_inter_right [Finite V] {A B X : Set V} {u v : V}
    (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B) (hS : G.IsSCut s(u, v) X)
    (hu : u ∈ X ∩ A) : v ∈ Xᶜ ∩ B := by
  have hmem : s(u, v) ∈ {e ∈ G.edgeSet | ∃ x ∈ X ∩ A, ∃ y ∈ Xᶜ ∩ B, e = s(x, y)} := by
    rw [(hS.card_inter_and_cross_eq hG hbip hu).2]; rfl
  obtain ⟨_, x, hx, y, hy, heq⟩ := hmem
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
  · exact hy
  · exact False.elim (Set.disjoint_left.mp hbip.disjoint hx.2
      (hbip.mem_of_mem_adj hu.2 (G.mem_edgeSet.mp hS.edge_mem)))

/-- Adjacency characterization across `X ∩ A` and `Xᶜ ∩ B` for an $S$-cut of `s(u, v)`. -/
theorem IsSCut.adj_iff_eq_of_mem_inter [Finite V] {A B X : Set V} {u v x y : V}
    (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B) (hS : G.IsSCut s(u, v) X)
    (hu : u ∈ X ∩ A) (hx : x ∈ X ∩ A) (hy : y ∈ Xᶜ ∩ B) :
    G.Adj x y ↔ x = u ∧ y = v := by
  refine ⟨fun hadj ↦ ?_, fun ⟨rfl, rfl⟩ ↦ G.mem_edgeSet.mp hS.edge_mem⟩
  have hmem : s(x, y) ∈ ({s(u, v)} : Set (Sym2 V)) := by
    rw [← (hS.card_inter_and_cross_eq hG hbip hu).2]
    exact ⟨G.mem_edgeSet.mpr hadj, x, hx, y, hy, rfl⟩
  rcases Sym2.eq_iff.mp hmem with h | ⟨_, hyv⟩
  · exact h
  · exact False.elim (Set.disjoint_left.mp hbip.disjoint (hyv ▸ hu.2) hy.2)

/-- **Carvalho–Lucchesi–Murty Thin-Edge Conjecture** (Carvalho, Lucchesi, and Murty, *Thin edges
in braces*, Electronic Notes in Discrete Mathematics **50** (2015), 265–270): there exists an
absolute constant `c > 0` such that every finite brace `G` on `|V(G)| ≥ 6` vertices has at least
`c · |V(G)|` thin edges. -/
def CarvalhoLucchesiMurtyConjecture.{u} : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    G.IsBrace → 6 ≤ Nat.card V → c * (Nat.card V : ℝ) ≤ (G.thinEdges.ncard : ℝ)

/-- Unfolding characterization of `SimpleGraph.CarvalhoLucchesiMurtyConjecture`. -/
theorem carvalhoLucchesiMurtyConjecture_def.{u} :
    CarvalhoLucchesiMurtyConjecture.{u} ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.IsBrace → 6 ≤ Nat.card V → c * (Nat.card V : ℝ) ≤ (G.thinEdges.ncard : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem carvalhoLucchesiMurtyConjecture_iff.{u} :
    CarvalhoLucchesiMurtyConjecture.{u} ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.IsBrace → 6 ≤ Nat.card V → c * (Nat.card V : ℝ) ≤ (G.thinEdges.ncard : ℝ) :=
  Iff.rfl

private def equivGraphIso {α β : Type*} (e : α ≃ β) (G : SimpleGraph β) : G.comap e ≃g G :=
  { toEquiv := e, map_rel_iff' := Iff.rfl }

/-- Equivalent concrete `Fin n` formulation of `CarvalhoLucchesiMurtyConjecture.{u}`. -/
theorem carvalhoLucchesiMurtyConjecture_iff_forall_fin.{u} :
    CarvalhoLucchesiMurtyConjecture.{u} ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 6 ≤ n → ∀ G : SimpleGraph (Fin n),
        G.IsBrace → c * (n : ℝ) ≤ (G.thinEdges.ncard : ℝ) := by
  constructor
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, fun n hn G hG ↦ ?_⟩
    let φ := equivGraphIso (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) G
    have hcard : Nat.card (ULift.{u} (Fin n)) = n := by
      rw [Nat.card_congr Equiv.ulift, Nat.card_fin]
    have h := hall (ULift.{u} (Fin n)) (G.comap Equiv.ulift) (φ.isBrace_iff.mpr hG) (by omega)
    rwa [hcard, φ.ncard_thinEdges_eq] at h
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, fun V _ G hG h6 ↦ ?_⟩
    classical
    let _ := Fintype.ofFinite V
    let φ := equivGraphIso (Fintype.equivFin V).symm G
    rw [Nat.card_eq_fintype_card] at h6 ⊢
    have h := hall (Fintype.card V) h6 (G.comap (Fintype.equivFin V).symm) (φ.isBrace_iff.mpr hG)
    rwa [φ.ncard_thinEdges_eq] at h

/-- Universe invariance of `CarvalhoLucchesiMurtyConjecture`. -/
theorem carvalhoLucchesiMurtyConjecture_iff_zero.{u} :
    CarvalhoLucchesiMurtyConjecture.{u} ↔ CarvalhoLucchesiMurtyConjecture.{0} :=
  carvalhoLucchesiMurtyConjecture_iff_forall_fin.trans
    carvalhoLucchesiMurtyConjecture_iff_forall_fin.symm

end ThinEdgesAndSCuts

section CubicVertices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Set of **cubic** (degree-`3`) vertices of `G`. -/
def cubicVertices (G : SimpleGraph V) : Set V := {v : V | (G.neighborSet v).ncard = 3}

/-- Unfolding definition of `SimpleGraph.cubicVertices`. -/
theorem cubicVertices_def (G : SimpleGraph V) :
    G.cubicVertices = {v : V | (G.neighborSet v).ncard = 3} := by rfl

@[simp, grind =]
theorem mem_cubicVertices_iff {v : V} :
    v ∈ G.cubicVertices ↔ (G.neighborSet v).ncard = 3 := Iff.rfl

/-- Degree characterization of `G.cubicVertices` on finite-neighborhood vertices. -/
theorem mem_cubicVertices_iff_degree {v : V} [Fintype (G.neighborSet v)] :
    v ∈ G.cubicVertices ↔ G.degree v = 3 := by rw [mem_cubicVertices_iff, G.ncard_neighborSet v]

/-- Set of **non-cubic** vertices of `G`. -/
def nonCubicVertices (G : SimpleGraph V) : Set V := {v : V | (G.neighborSet v).ncard ≠ 3}

/-- Unfolding definition of `SimpleGraph.nonCubicVertices`. -/
theorem nonCubicVertices_def (G : SimpleGraph V) :
    G.nonCubicVertices = {v : V | (G.neighborSet v).ncard ≠ 3} := by rfl

@[simp, grind =]
theorem mem_nonCubicVertices_iff {v : V} :
    v ∈ G.nonCubicVertices ↔ (G.neighborSet v).ncard ≠ 3 := Iff.rfl

/-- `G.nonCubicVertices` is the set-theoretic complement of `G.cubicVertices`. -/
theorem nonCubicVertices_eq_compl (G : SimpleGraph V) :
    G.nonCubicVertices = G.cubicVerticesᶜ := by rfl

/-- Degree characterization of `G.nonCubicVertices` on finite-neighborhood vertices. -/
theorem mem_nonCubicVertices_iff_degree {v : V} [Fintype (G.neighborSet v)] :
    v ∈ G.nonCubicVertices ↔ G.degree v ≠ 3 := by
  rw [mem_nonCubicVertices_iff, G.ncard_neighborSet v]

/-- In a finite brace on at least six vertices, the non-cubic vertices are precisely the vertices
with at least four neighbors. -/
theorem IsBrace.mem_nonCubicVertices_iff_four_le [Finite V] (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) {v : V} :
    v ∈ G.nonCubicVertices ↔ 4 ≤ (G.neighborSet v).ncard := by
  have := hG.three_le_ncard_neighborSet h6 v; rw [mem_nonCubicVertices_iff]; omega

/-- Degree version of `IsBrace.mem_nonCubicVertices_iff_four_le`. -/
theorem IsBrace.mem_nonCubicVertices_iff_four_le_degree [Finite V] (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) {v : V} [Fintype (G.neighborSet v)] :
    v ∈ G.nonCubicVertices ↔ 4 ≤ G.degree v := by
  rw [hG.mem_nonCubicVertices_iff_four_le h6, G.ncard_neighborSet v]

/-- Every finite brace on exactly six vertices is `3`-regular (`G.cubicVertices = Set.univ`). -/
theorem IsBrace.cubicVertices_eq_univ_of_card_eq_six [Finite V] (hG : G.IsBrace)
    (h6 : Nat.card V = 6) : G.cubicVertices = Set.univ := by
  obtain ⟨A, B, hbip⟩ := hG.isBipartite.exists_isBipartiteWith
  have h2A := hG.isMatchingCovered.two_mul_ncard_left_eq_card hbip
  have hAB := hG.isMatchingCovered.ncard_left_eq_ncard_right hbip
  ext v; simp only [mem_cubicVertices_iff, Set.mem_univ, iff_true]
  have hge := hG.three_le_ncard_neighborSet (by omega) v
  have hle : (G.neighborSet v).ncard ≤ 3 := by
    rcases (hG.isMatchingCovered.bipartite_union_eq_univ hbip ▸ Set.mem_univ v : v ∈ A ∪ B) with
      hvA | hvB
    · have hsub : G.neighborSet v ⊆ B := fun w hw ↦ hbip.mem_of_mem_adj hvA hw
      have := Set.ncard_le_ncard hsub; omega
    · have hsub : G.neighborSet v ⊆ A := fun w hw ↦ hbip.symm.mem_of_mem_adj hvB hw
      have := Set.ncard_le_ncard hsub; omega
  omega

/-- `G.cubicVertices` and `G.nonCubicVertices` cover `Set.univ`. -/
theorem cubicVertices_union_nonCubicVertices (G : SimpleGraph V) :
    G.cubicVertices ∪ G.nonCubicVertices = Set.univ := by
  rw [nonCubicVertices_eq_compl]; exact Set.union_compl_self _

/-- `G.cubicVertices` and `G.nonCubicVertices` are disjoint. -/
theorem disjoint_cubicVertices_nonCubicVertices (G : SimpleGraph V) :
    Disjoint G.cubicVertices G.nonCubicVertices := by
  rw [nonCubicVertices_eq_compl]; exact disjoint_compl_right

/-- Vertex-count partition `|cubicVertices| + |nonCubicVertices| = |V|` on finite graphs. -/
theorem ncard_cubicVertices_add_ncard_nonCubicVertices [Finite V] (G : SimpleGraph V) :
    G.cubicVertices.ncard + G.nonCubicVertices.ncard = Nat.card V := by
  simpa [nonCubicVertices_eq_compl] using Set.ncard_add_ncard_compl G.cubicVertices

/-- Graph isomorphisms preserve cubic vertices. -/
theorem Iso.image_cubicVertices (φ : G ≃g H) : φ '' G.cubicVertices = H.cubicVertices := by
  have hN : ∀ v : V, φ '' G.neighborSet v = H.neighborSet (φ v) := fun v ↦ by
    ext w; simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ φ.map_adj_iff.mpr hu,
      fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
    have hw' : H.Adj (φ v) (φ (φ.symm w)) := by rwa [φ.apply_symm_apply]
    exact φ.map_adj_iff.mp hw'
  ext w; simp only [Set.mem_image, mem_cubicVertices_iff]
  refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
  · rw [← h, ← hN v, Set.ncard_image_of_injective _ φ.injective, hv]
  · rw [← Set.ncard_image_of_injective _ φ.injective, hN (φ.symm w), φ.apply_symm_apply, hw]

/-- Graph isomorphisms preserve non-cubic vertices. -/
theorem Iso.image_nonCubicVertices (φ : G ≃g H) :
    φ '' G.nonCubicVertices = H.nonCubicVertices := by
  rw [nonCubicVertices_eq_compl, nonCubicVertices_eq_compl, ← image_compl_iso φ,
    φ.image_cubicVertices]

/-- **6-vertex brace witness**: the complete bipartite graph `K₃,₃` is a cubic brace on six
vertices in which every edge is thin. -/
theorem isBrace_completeBipartiteGraph_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsBrace := by
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hbip : K.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 3)
  have hconn : K.Connected := by
    let _ : Nonempty (Fin 3 ⊕ Fin 3) := ⟨Sum.inl 0⟩
    have h0 : ∀ v : Fin 3 ⊕ Fin 3, K.Reachable (Sum.inl 0) v := by
      rintro (i | j)
      · exact ⟨.cons (v := Sum.inr 0) (by simp [K]) (.cons (by simp [K]) .nil)⟩
      · exact ⟨.cons (by simp [K]) .nil⟩
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hMC : K.IsMatchingCovered := by
    refine (isMatchingCovered_def K).mpr ⟨hconn, ⟨s(Sum.inl 0, Sum.inr 0), by simp [K]⟩, ?_⟩
    intro e he
    obtain ⟨_, ⟨i₀, rfl⟩, _, ⟨j₀, rfl⟩, _, rfl⟩ := orient_bipartite_edge hbip he
    let shift : Fin 3 ≃ Fin 3 := Equiv.addRight (j₀ - i₀)
    have hPM : K.IsPerfectMatchingSet
        (Set.range fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (shift i))) := by
      rw [isPerfectMatchingSet_iff]
      refine ⟨⟨fun _ ⟨i, h⟩ ↦ h ▸ K.mem_edgeSet.mpr (by simp [K]), ?_⟩, ?_⟩
      · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
        have hi : i₁ ≠ i₂ := fun h ↦
          hne (congrArg (fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (shift i))) h)
        exact disjoint_sym2_bipartite hbip ⟨i₁, rfl⟩ ⟨shift i₁, rfl⟩ ⟨i₂, rfl⟩ ⟨shift i₂, rfl⟩
          (Sum.inl_injective.ne hi) (Sum.inr_injective.ne (shift.injective.ne hi))
      · rintro (i | j)
        · exact ⟨s(Sum.inl i, Sum.inr (shift i)), ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(Sum.inl (shift.symm j), Sum.inr j), ⟨shift.symm j, by dsimp; simp⟩,
            Sym2.mem_mk_right _ _⟩
    obtain ⟨M, hM, hMeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hPM
    exact ⟨M, hM, hMeq ▸ ⟨i₀, by dsimp [shift]; simp⟩⟩
  rw [isBrace_iff_setNeighborSet_ncard hMC hbip]
  intro X hXA h1 _
  obtain ⟨x, hxX⟩ := (Set.ncard_pos (Set.toFinite X)).mp h1
  obtain ⟨i, rfl⟩ := hXA hxX
  have hN_eq : K.setNeighborSet X = Set.range Sum.inr :=
    Set.Subset.antisymm (setNeighborSet_subset_right hbip hXA) fun _ ⟨j, h⟩ ↦
      h ▸ (K.mem_setNeighborSet X _).mpr ⟨Sum.inl i, hxX, by simp [K]⟩
  have hA3 : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hB3 : (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  have := Set.ncard_le_ncard hXA; rw [hN_eq, hB3]; omega

end CubicVertices

end SimpleGraph
