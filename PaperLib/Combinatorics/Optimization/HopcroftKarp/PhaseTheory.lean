/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matchings, Augmenting Paths, Berge's Theorem, and Hopcroft–Karp Phase Progress

Finite edge-finset matchings, alternating augmenting paths, multi-path symmetric-difference
augmentation, Berge's maximum-matching theorem, and Hopcroft–Karp shortest-augmenting-path phase
progress bounds (`O(√|V|)` general phases and `O(√n)` bipartite phases) under standard Lean axioms.

## Main declarations

- `SimpleGraph.IsMatchingFinset`, `SimpleGraph.IsEdgeFree`, `SimpleGraph.IsMaxCardMatching`,
  `SimpleGraph.IsAugmentingPath`, `SimpleGraph.IsAugPathFamily`, `SimpleGraph.augFamilyEdges`,
  `SimpleGraph.augFamilyVerts`.
- `SimpleGraph.isMatchingFinset_symmDiff_disjoint_augPaths`,
  `SimpleGraph.isMatchingFinset_symmDiff_augPath`,
  `SimpleGraph.exists_disjoint_isAugmentingPath_of_card_lt`,
  `SimpleGraph.isMaxCardMatching_iff_not_exists_isAugmentingPath`.
- `SimpleGraph.minAugPathLen`, `SimpleGraph.IsMaximalAugPathFamilyOfLen`,
  `SimpleGraph.minAugPathLen_strict_increase_of_maximal`,
  `SimpleGraph.minAugPathLen_add_two_le_of_maximal`, `SimpleGraph.IsHopcroftKarpPhaseSeq`,
  `SimpleGraph.hopcroftKarp_terminates_le`, `SimpleGraph.hopcroftKarp_terminates_bipartite_le`.

## References

* Meyer Scetbon, *Polynomial-Time Solvers for the Discrete $\infty$-Optimal Transport Problems*,
  arXiv:2304.13467 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Edge-Finset Matchings, Free Vertices, and Augmenting Paths -/

section MatchingsAndAugPaths

variable {V : Type*}

/-- Finite edge-finset matching of `G`. -/
def IsMatchingFinset (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V))

theorem isMatchingFinset_def (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMatchingFinset M ↔ G.IsMatchingSet (M : Set (Sym2 V)) := Iff.rfl

@[grind =] theorem isMatchingFinset_iff_isMatchingSet (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : G.IsMatchingFinset M ↔ G.IsMatchingSet (M : Set (Sym2 V)) := Iff.rfl

theorem isMatchingFinset_iff [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMatchingFinset M ↔ (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) := by
  rw [isMatchingFinset_def, isMatchingSet_iff]
  exact ⟨fun ⟨hs, hp⟩ ↦ ⟨fun _ h ↦ hs h, fun _ h₁ _ h₂ hn ↦ Finset.disjoint_left.mpr fun _ a b ↦
      Set.disjoint_left.mp (hp h₁ h₂ hn) (Sym2.mem_toFinset.mp a) (Sym2.mem_toFinset.mp b)⟩,
    fun ⟨hs, hp⟩ ↦ ⟨fun _ h ↦ hs _ h, fun _ h₁ _ h₂ hn ↦ Set.disjoint_left.mpr fun _ a b ↦
      Finset.disjoint_left.mp (hp h₁ h₂ hn) (Sym2.mem_toFinset.mpr a) (Sym2.mem_toFinset.mpr b)⟩⟩

theorem isMatchingFinset_iff_exists_subgraph_isMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMatchingFinset M ↔ ∃ S : G.Subgraph, S.IsMatching ∧ S.edgeSet = (M : Set (Sym2 V)) :=
  ⟨fun h ↦ h.exists_subgraph_isMatching,
    fun ⟨_, hS, hE⟩ ↦ (isMatchingFinset_iff_isMatchingSet G M).mpr (hE ▸ hS.isMatchingSet_edgeSet)⟩

@[simp] theorem isMatchingFinset_empty (G : SimpleGraph V) : G.IsMatchingFinset ∅ := by
  simp [isMatchingFinset_def]

@[simp] theorem isMatchingFinset_singleton_iff (G : SimpleGraph V) (e : Sym2 V) :
    G.IsMatchingFinset {e} ↔ e ∈ G.edgeSet := by simp [isMatchingFinset_def]

theorem IsMatchingFinset.subset {G : SimpleGraph V} {M N : Finset (Sym2 V)}
    (hM : G.IsMatchingFinset M) (hNM : N ⊆ M) : G.IsMatchingFinset N :=
  hM.mono (Finset.coe_subset.mpr hNM)

theorem IsMatchingFinset.of_le {G H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingFinset M) (hGH : G ≤ H) : H.IsMatchingFinset M := IsMatchingSet.of_le hM hGH

theorem IsMatchingFinset.eq_of_mem {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingFinset M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := IsMatchingSet.eq_of_mem hM he₁ he₂ hv₁ hv₂

theorem IsMatchingFinset.card_edgeMatchingVerts [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) : (edgeMatchingVerts M).card = 2 * M.card :=
  IsMatchingSet.card_edgeMatchingVerts hM

private lemma edgeMatchingVerts_mono [DecidableEq V] {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    edgeMatchingVerts A ⊆ edgeMatchingVerts B := fun _ hv ↦
  let ⟨e, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hv; mem_edgeMatchingVerts_iff.mpr ⟨e, h he, hve⟩

private lemma card_symmDiff_add_two_mul_inter [DecidableEq V] (A B : Finset (Sym2 V)) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := by ext e; simp [Finset.mem_symmDiff]
  have hd : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ a b ↦
    (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp a).1
  have h2 := Finset.card_sdiff_add_card_inter A B; have h3 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h3; rw [h1, Finset.card_union_of_disjoint hd]; omega

/-- `v` is free with respect to `M` if `v ∉ edgeMatchingVerts M`. -/
def IsEdgeFree [DecidableEq V] (M : Finset (Sym2 V)) (v : V) : Prop := v ∉ edgeMatchingVerts M

theorem isEdgeFree_def [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    IsEdgeFree M v ↔ v ∉ edgeMatchingVerts M := Iff.rfl

@[grind =] theorem isEdgeFree_iff [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    IsEdgeFree M v ↔ v ∉ edgeMatchingVerts M := Iff.rfl

theorem isEdgeFree_iff_forall_notMem [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    IsEdgeFree M v ↔ ∀ e ∈ M, v ∉ e := by simp [isEdgeFree_def, mem_edgeMatchingVerts_iff]

@[simp] theorem isEdgeFree_empty [DecidableEq V] (v : V) : IsEdgeFree (∅ : Finset (Sym2 V)) v := by
  simp [isEdgeFree_def, edgeMatchingVerts_def]

/-- `M` has maximum cardinality among edge-finset matchings of `G`. -/
def IsMaxCardMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingFinset M ∧ ∀ M' : Finset (Sym2 V), G.IsMatchingFinset M' → M'.card ≤ M.card

theorem isMaxCardMatching_def (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMaxCardMatching M ↔
      G.IsMatchingFinset M ∧ ∀ M' : Finset (Sym2 V), G.IsMatchingFinset M' → M'.card ≤ M.card :=
  Iff.rfl

theorem isMaxCardMatching_iff_card_eq_maxMatchingSize [Fintype V]
    (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMaxCardMatching M ↔ G.IsMatchingFinset M ∧ M.card = G.maxMatchingSize :=
  ⟨fun ⟨hM, hmax⟩ ↦ let ⟨M', hM', hc⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
      ⟨hM, le_antisymm (IsMatchingSet.card_le_maxMatchingSize hM) (hc ▸ hmax M' hM')⟩,
    fun ⟨hM, hc⟩ ↦ ⟨hM, fun _ hM' ↦ hc ▸ IsMatchingSet.card_le_maxMatchingSize hM'⟩⟩

/-- Simple path of positive length with `M`-free endpoints and alternating edges (`∉ M`, `∈ M`). -/
def IsAugmentingPath [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ 0 < p.length ∧ u ∉ edgeMatchingVerts M ∧ v ∉ edgeMatchingVerts M ∧
    ∀ (i : ℕ) (hi : i < p.edges.length), (i % 2 = 0 → p.edges[i] ∉ M) ∧ (i % 2 = 1 → p.edges[i] ∈ M)

theorem isAugmentingPath_def [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) :
    G.IsAugmentingPath M p ↔ p.IsPath ∧ 0 < p.length ∧ u ∉ edgeMatchingVerts M ∧
      v ∉ edgeMatchingVerts M ∧ ∀ (i : ℕ) (hi : i < p.edges.length),
        (i % 2 = 0 → p.edges[i] ∉ M) ∧ (i % 2 = 1 → p.edges[i] ∈ M) := Iff.rfl

theorem IsAugmentingPath.odd_length [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {u v : V} {p : G.Walk u v} (hp : G.IsAugmentingPath M p) : Odd p.length := by
  rw [Nat.odd_iff]; by_contra hne
  have hlt : p.length - 1 < p.edges.length := by rw [p.length_edges]; have := hp.2.1; omega
  have hed : p.edges[p.length - 1] = s(p.getVert (p.length - 1), v) := by
    rw [p.getElem_edges hlt, show (p.length - 1) + 1 = p.length by have := hp.2.1; omega,
      p.getVert_length]
  exact hp.2.2.2.1 (mem_edgeMatchingVerts_iff.mpr ⟨_, (hp.2.2.2.2 (p.length - 1) hlt).2
    (by have := hp.2.1; omega), hed ▸ Sym2.mem_mk_right _ _⟩)

theorem IsAugmentingPath.reverse [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {u v : V} {p : G.Walk u v} (hp : G.IsAugmentingPath M p) : G.IsAugmentingPath M p.reverse := by
  refine ⟨hp.1.reverse, by simpa using hp.2.1, hp.2.2.2.1, hp.2.2.1, fun i hi ↦ ?_⟩
  have hodd : p.edges.length % 2 = 1 := by rw [p.length_edges]; exact Nat.odd_iff.mp hp.odd_length
  have hj : p.edges.length - 1 - i < p.edges.length := by
    simp only [Walk.edges_reverse, List.length_reverse] at hi; omega
  rw [show p.reverse.edges[i] = p.edges[p.edges.length - 1 - i] by simp [Walk.edges_reverse]]
  have hp2 : (p.edges.length - 1 - i) % 2 = i % 2 := by
    simp only [Walk.edges_reverse, List.length_reverse] at hi; omega
  exact ⟨fun h0 ↦ (hp.2.2.2.2 _ hj).1 (hp2.trans h0), fun h1 ↦ (hp.2.2.2.2 _ hj).2 (hp2.trans h1)⟩

private lemma walk_alt_edge_counts [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → ∀ {A B : Finset (Sym2 V)}, Disjoint A B →
      (∀ (i : ℕ) (hi : i < p.edges.length),
        (i % 2 = 0 → p.edges[i] ∈ B) ∧ (i % 2 = 1 → p.edges[i] ∈ A)) →
      (p.edges.toFinset ∩ A).card = p.length / 2 ∧
        (p.edges.toFinset ∩ B).card = (p.length + 1) / 2
  | _, _, .nil, _, _, _, _, _ => by simp
  | u, _, .cons (v := w) h q, hp, A, B, hdisj, halt => by
    have ⟨hq, hu_nq⟩ := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨ihB, ihA⟩ := walk_alt_edge_counts hq hdisj.symm fun i hi ↦ by
      have hi' : i + 1 < (Walk.cons h q).edges.length := by
        rw [Walk.edges_cons, List.length_cons]; omega
      have h1 := halt (i + 1) hi'; simp only [Walk.edges_cons, List.getElem_cons_succ] at h1
      exact ⟨fun h0 ↦ h1.2 (by omega), fun h1' ↦ h1.1 (by omega)⟩
    have he0B : s(u, w) ∈ B := (halt 0 (by simp)).1 rfl
    have hnq : s(u, w) ∉ q.edges.toFinset := fun hm ↦ hu_nq
      (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨s(u, w), List.mem_toFinset.mp hm, Sym2.mem_mk_left u w⟩))
    have hed : (Walk.cons h q).edges.toFinset = insert s(u, w) q.edges.toFinset := by
      ext e; simp [Finset.mem_insert]
    have hA_eq : (Walk.cons h q).edges.toFinset ∩ A = q.edges.toFinset ∩ A := by
      ext e; simp only [hed, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨he, ha⟩ ↦ ⟨he.resolve_left fun h' ↦
          Finset.disjoint_left.mp hdisj ha (h' ▸ he0B), ha⟩, fun ⟨hq', ha⟩ ↦ ⟨Or.inr hq', ha⟩⟩
    have hB_eq : (Walk.cons h q).edges.toFinset ∩ B = insert s(u, w) (q.edges.toFinset ∩ B) := by
      ext e; simp only [hed, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨he, hb⟩ ↦ he.elim Or.inl (fun hq' ↦ Or.inr ⟨hq', hb⟩),
        fun h' ↦ h'.elim (fun h'' ↦ ⟨Or.inl h'', h'' ▸ he0B⟩) fun ⟨hq', hb⟩ ↦ ⟨Or.inr hq', hb⟩⟩
    rw [hA_eq, hB_eq, Finset.card_insert_of_notMem (fun hm ↦ hnq (Finset.mem_inter.mp hm).1),
      ihA, ihB, Walk.length_cons, Nat.add_assoc, Nat.add_div_right _ (by decide)]
    exact ⟨rfl, rfl⟩

theorem IsAugmentingPath.card_inter_and_sdiff [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {u v : V} {p : G.Walk u v} (hp : G.IsAugmentingPath M p) :
    (p.edges.toFinset ∩ M).card = p.length / 2 ∧
      (p.edges.toFinset \ M).card = p.length / 2 + 1 := by
  have hdisj : Disjoint (p.edges.toFinset ∩ M) (p.edges.toFinset \ M) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  obtain ⟨h1, h2⟩ := walk_alt_edge_counts hp.1 hdisj fun i hi ↦
    ⟨fun h0 ↦ Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi),
      (hp.2.2.2.2 i hi).1 h0⟩,
     fun h1 ↦ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi),
      (hp.2.2.2.2 i hi).2 h1⟩⟩
  rw [Finset.inter_eq_right.mpr Finset.inter_subset_left] at h1
  rw [Finset.inter_eq_right.mpr Finset.sdiff_subset] at h2
  obtain ⟨k, hk⟩ := hp.odd_length; rw [hk] at h1 h2 ⊢; omega

/-- Pairwise vertex-disjoint family of `M`-augmenting paths. -/
def IsAugPathFamily [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) : Prop :=
  (∀ P ∈ Pfam, G.IsAugmentingPath M P.2.2) ∧
    (Pfam : Set ((u : V) × (v : V) × G.Walk u v)).Pairwise
      fun P Q ↦ Disjoint P.2.2.support.toFinset Q.2.2.support.toFinset

theorem isAugPathFamily_def [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) :
    G.IsAugPathFamily M Pfam ↔ (∀ P ∈ Pfam, G.IsAugmentingPath M P.2.2) ∧
      (Pfam : Set ((u : V) × (v : V) × G.Walk u v)).Pairwise
        fun P Q ↦ Disjoint P.2.2.support.toFinset Q.2.2.support.toFinset := Iff.rfl

/-- Union of edge sets of a walk family. -/
def augFamilyEdges [DecidableEq V] {G : SimpleGraph V}
    (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) : Finset (Sym2 V) :=
  Pfam.biUnion fun P ↦ P.2.2.edges.toFinset

theorem augFamilyEdges_def [DecidableEq V] {G : SimpleGraph V}
    (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) :
    augFamilyEdges Pfam = Pfam.biUnion fun P ↦ P.2.2.edges.toFinset := rfl

@[simp, grind =] theorem mem_augFamilyEdges_iff [DecidableEq V] {G : SimpleGraph V}
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)} {e : Sym2 V} :
    e ∈ augFamilyEdges Pfam ↔ ∃ P ∈ Pfam, e ∈ P.2.2.edges := by simp [augFamilyEdges_def]

/-- Union of vertex supports of a walk family. -/
def augFamilyVerts [DecidableEq V] {G : SimpleGraph V}
    (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) : Finset V :=
  Pfam.biUnion fun P ↦ P.2.2.support.toFinset

theorem augFamilyVerts_def [DecidableEq V] {G : SimpleGraph V}
    (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) :
    augFamilyVerts Pfam = Pfam.biUnion fun P ↦ P.2.2.support.toFinset := rfl

@[simp, grind =] theorem mem_augFamilyVerts_iff [DecidableEq V] {G : SimpleGraph V}
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)} {v : V} :
    v ∈ augFamilyVerts Pfam ↔ ∃ P ∈ Pfam, v ∈ P.2.2.support := by simp [augFamilyVerts_def]

private lemma pairwiseDisjoint_edges_of_pairwise [DecidableEq V] {G : SimpleGraph V}
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)}
    (hpw : (Pfam : Set ((u : V) × (v : V) × G.Walk u v)).Pairwise
      fun P Q ↦ Disjoint P.2.2.support.toFinset Q.2.2.support.toFinset) :
    (Pfam : Set ((u : V) × (v : V) × G.Walk u v)).PairwiseDisjoint
      fun P ↦ P.2.2.edges.toFinset := fun P hP Q hQ hne ↦
  Finset.disjoint_left.mpr fun e heP heQ ↦ by
    induction e using Sym2.ind with | _ a b =>
    exact Finset.disjoint_left.mp (hpw hP hQ hne)
      (List.mem_toFinset.mpr (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨s(a, b), List.mem_toFinset.mp heP, Sym2.mem_mk_left a b⟩)))
      (List.mem_toFinset.mpr (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨s(a, b), List.mem_toFinset.mp heQ, Sym2.mem_mk_left a b⟩)))

private lemma IsAugmentingPath.mem_edges_getElem_iff [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {u v : V} {p : G.Walk u v} (hp : G.IsAugmentingPath M p)
    {j i : ℕ} (hj : j ≤ p.length) (hi : i < p.edges.length) :
    p.getVert j ∈ p.edges[i] ↔ i = j ∨ i + 1 = j := by
  rw [p.getElem_edges hi, Sym2.mem_iff]
  have h1 : i ≤ p.length := by rw [p.length_edges] at hi; omega
  have h2 : i + 1 ≤ p.length := by rw [p.length_edges] at hi; omega
  exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (hp.1.getVert_injOn hj h1 h').symm)
      (fun h' ↦ Or.inr (hp.1.getVert_injOn hj h2 h').symm),
    fun h ↦ h.elim (fun h' ↦ Or.inl (h' ▸ rfl)) (fun h' ↦ Or.inr (h' ▸ rfl))⟩

/-- Unique incident edge of `symmDiff M p.edges.toFinset` at each vertex of an augmenting path. -/
theorem IsAugmentingPath.exists_unique_mem_symmDiff [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) {u v : V} {p : G.Walk u v}
    (hp : G.IsAugmentingPath M p) {w : V} (hw : w ∈ p.support) :
    ∃ e₀ ∈ p.edges.toFinset, e₀ ∈ symmDiff M p.edges.toFinset ∧ w ∈ e₀ ∧
        ∀ e ∈ symmDiff M p.edges.toFinset, w ∈ e → e = e₀ := by
  obtain ⟨j, hjw, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hodd := Nat.odd_iff.mp hp.odd_length
  let i₀ := if j % 2 = 0 then j else j - 1
  have hi₀ : i₀ < p.edges.length := by rw [p.length_edges]; dsimp [i₀]; split_ifs <;> omega
  have hw₀ : w ∈ p.edges[i₀] := by
    rw [← hjw, p.getElem_edges hi₀, Sym2.mem_iff]; dsimp [i₀]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr (by rw [show j - 1 + 1 = j by omega])
  have he₀_mem : p.edges[i₀] ∈ p.edges.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi₀)
  refine ⟨p.edges[i₀], he₀_mem, Finset.mem_symmDiff.mpr (Or.inr ⟨he₀_mem, (hp.2.2.2.2 i₀ hi₀).1
      (by dsimp [i₀]; split_ifs <;> omega)⟩), hw₀, fun e he hwe ↦ ?_⟩
  rcases Finset.mem_symmDiff.mp he with ⟨heM, heP⟩ | ⟨heP, heM⟩
  · have hj0 : j ≠ 0 := fun h ↦ hp.2.2.1 (by
        rw [h, p.getVert_zero] at hjw; exact mem_edgeMatchingVerts_iff.mpr ⟨e, heM, hjw ▸ hwe⟩)
    have hjl : j ≠ p.length := fun h ↦ hp.2.2.2.1 (by
        rw [h, p.getVert_length] at hjw; exact mem_edgeMatchingVerts_iff.mpr ⟨e, heM, hjw ▸ hwe⟩)
    let i₁ := if j % 2 = 0 then j - 1 else j
    have hi₁ : i₁ < p.edges.length := by rw [p.length_edges]; dsimp [i₁]; split_ifs <;> omega
    have hw₁ : w ∈ p.edges[i₁] := by
      rw [← hjw, p.getElem_edges hi₁, Sym2.mem_iff]; dsimp [i₁]; split_ifs
      · exact Or.inr (by rw [show j - 1 + 1 = j by omega])
      · exact Or.inl rfl
    exact absurd ((hM.eq_of_mem heM ((hp.2.2.2.2 i₁ hi₁).2 (by dsimp [i₁]; split_ifs <;> omega))
      hwe hw₁) ▸ List.mem_toFinset.mpr (List.getElem_mem hi₁)) heP
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp heP)
    have hji := (hp.mem_edges_getElem_iff hj hi).mp (hjw ▸ heq ▸ hwe)
    have hi_mod : i % 2 = 0 := by_contra fun hm ↦ heM (heq ▸ (hp.2.2.2.2 i hi).2 (by omega))
    have : i = i₀ := by dsimp [i₀]; split_ifs <;> rcases hji with rfl | rfl <;> omega
    exact heq ▸ this ▸ rfl

private lemma exists_unique_mem_symmDiff_family [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M)
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)} (hPfam : G.IsAugPathFamily M Pfam)
    {w : V} (hw : w ∈ augFamilyVerts Pfam) :
    ∃ e₀ ∈ augFamilyEdges Pfam, e₀ ∈ symmDiff M (augFamilyEdges Pfam) ∧ w ∈ e₀ ∧
      ∀ e ∈ symmDiff M (augFamilyEdges Pfam), w ∈ e → e = e₀ := by
  obtain ⟨P, hP, hwP⟩ := mem_augFamilyVerts_iff.mp hw
  obtain ⟨e₀, he₀P, he₀_sd, hw₀, huniq⟩ := (hPfam.1 P hP).exists_unique_mem_symmDiff hM hwP
  have hmem_E : ∀ {e' : Sym2 V}, e' ∈ augFamilyEdges Pfam → w ∈ e' → e' ∈ P.2.2.edges :=
    fun {e'} he' hwe' ↦ let ⟨Q, hQ, heQ⟩ := mem_augFamilyEdges_iff.mp he'
      (show P = Q from by_contra fun hne ↦ Finset.disjoint_left.mp (hPfam.2 hP hQ hne)
        (List.mem_toFinset.mpr hwP) (List.mem_toFinset.mpr
          (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e', heQ, hwe'⟩)))) ▸ heQ
  have he₀E := mem_augFamilyEdges_iff.mpr ⟨P, hP, List.mem_toFinset.mp he₀P⟩
  exact ⟨e₀, he₀E, (Finset.mem_symmDiff.mp he₀_sd).elim
      (fun ⟨h1, h2⟩ ↦ Finset.mem_symmDiff.mpr
        (Or.inl ⟨h1, fun hE ↦ h2 (List.mem_toFinset.mpr (hmem_E hE hw₀))⟩))
      fun ⟨_, h2⟩ ↦ Finset.mem_symmDiff.mpr (Or.inr ⟨he₀E, h2⟩),
    hw₀, fun e he hwe ↦ huniq e ((Finset.mem_symmDiff.mp he).elim
      (fun ⟨h1, h2⟩ ↦ Finset.mem_symmDiff.mpr (Or.inl ⟨h1, fun hp ↦ h2
        (mem_augFamilyEdges_iff.mpr ⟨P, hP, List.mem_toFinset.mp hp⟩)⟩))
      fun ⟨h1, h2⟩ ↦ Finset.mem_symmDiff.mpr (Or.inr ⟨List.mem_toFinset.mpr (hmem_E h1 hwe), h2⟩))
      hwe⟩

private lemma mem_augFamilyEdges_of_mem_symmDiff [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M)
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)} (hPfam : G.IsAugPathFamily M Pfam)
    {w : V} (hw : w ∈ augFamilyVerts Pfam)
    {e : Sym2 V} (he : e ∈ symmDiff M (augFamilyEdges Pfam)) (hwe : w ∈ e) :
    e ∈ augFamilyEdges Pfam :=
  let ⟨_, he₀E, _, _, hu⟩ := exists_unique_mem_symmDiff_family hM hPfam hw
  (hu e he hwe).symm ▸ he₀E

/-- Multi-path symmetric-difference augmentation. -/
theorem isMatchingFinset_symmDiff_disjoint_augPaths [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M)
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)} (hPfam : G.IsAugPathFamily M Pfam) :
    G.IsMatchingFinset (symmDiff M (augFamilyEdges Pfam)) ∧
      (symmDiff M (augFamilyEdges Pfam)).card = M.card + Pfam.card ∧
      edgeMatchingVerts (symmDiff M (augFamilyEdges Pfam)) =
        edgeMatchingVerts M ∪ augFamilyVerts Pfam := by
  let EP := augFamilyEdges Pfam
  have hnotV : ∀ {w : V} {e : Sym2 V}, w ∉ augFamilyVerts Pfam → e ∈ EP → w ∉ e :=
    fun {w e} hwV he hwe ↦ let ⟨P, hP, heP⟩ := mem_augFamilyEdges_iff.mp he
      hwV (mem_augFamilyVerts_iff.mpr ⟨P, hP,
        Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, heP, hwe⟩)⟩)
  have hmatch : G.IsMatchingFinset (symmDiff M EP) := by
    rw [isMatchingFinset_iff]
    refine ⟨fun e he ↦ (Finset.mem_symmDiff.mp he).elim (fun ⟨hm, _⟩ ↦ hM.1 hm)
        fun ⟨hE, _⟩ ↦ let ⟨_, _, heP⟩ := mem_augFamilyEdges_iff.mp hE
          Walk.edges_subset_edgeSet _ heP,
      fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_⟩
    have hw₁' := Sym2.mem_toFinset.mp hw₁; have hw₂' := Sym2.mem_toFinset.mp hw₂
    by_cases hwV : w ∈ augFamilyVerts Pfam
    · obtain ⟨_, _, _, _, hu⟩ := exists_unique_mem_symmDiff_family hM hPfam hwV
      exact (hu e₁ he₁ hw₁').trans (hu e₂ he₂ hw₂').symm
    · exact hM.eq_of_mem
        ((Finset.mem_symmDiff.mp he₁).elim And.left fun ⟨h, _⟩ ↦ (hnotV hwV h hw₁').elim)
        ((Finset.mem_symmDiff.mp he₂).elim And.left fun ⟨h, _⟩ ↦ (hnotV hwV h hw₂').elim)
        hw₁' hw₂'
  have hverts : edgeMatchingVerts (symmDiff M EP) = edgeMatchingVerts M ∪ augFamilyVerts Pfam := by
    ext w; simp only [mem_edgeMatchingVerts_iff, Finset.mem_union]
    refine ⟨fun ⟨e, he, hwe⟩ ↦ (Finset.mem_symmDiff.mp he).elim (fun ⟨hm, _⟩ ↦ Or.inl ⟨e, hm, hwe⟩)
        fun ⟨hE, _⟩ ↦ let ⟨P, hP, heP⟩ := mem_augFamilyEdges_iff.mp hE
          Or.inr (mem_augFamilyVerts_iff.mpr ⟨P, hP,
            Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, heP, hwe⟩)⟩),
      fun h ↦ h.elim (fun ⟨e, hm, hwe⟩ ↦ by
          by_cases hwV : w ∈ augFamilyVerts Pfam
          · obtain ⟨_, _, he₀, hw₀, _⟩ := exists_unique_mem_symmDiff_family hM hPfam hwV
            exact ⟨_, he₀, hw₀⟩
          · exact ⟨e, Finset.mem_symmDiff.mpr (Or.inl ⟨hm, fun heE ↦ hnotV hwV heE hwe⟩), hwe⟩)
        fun hwV ↦ let ⟨_, _, he₀, hw₀, _⟩ := exists_unique_mem_symmDiff_family hM hPfam hwV
          ⟨_, he₀, hw₀⟩⟩
  have hdisj_e := pairwiseDisjoint_edges_of_pairwise hPfam.2
  have hsdiff_eq : (EP \ M).card = (EP ∩ M).card + Pfam.card := by
    have h1 : EP \ M = Pfam.biUnion fun P ↦ P.2.2.edges.toFinset \ M := by
      ext e; simp only [EP, Finset.mem_sdiff, mem_augFamilyEdges_iff, Finset.mem_biUnion,
        List.mem_toFinset]
      exact ⟨fun ⟨⟨P, hP, he⟩, hm⟩ ↦ ⟨P, hP, he, hm⟩, fun ⟨P, hP, he, hm⟩ ↦ ⟨⟨P, hP, he⟩, hm⟩⟩
    have h2 : EP ∩ M = Pfam.biUnion fun P ↦ P.2.2.edges.toFinset ∩ M := by
      ext e; simp only [EP, Finset.mem_inter, mem_augFamilyEdges_iff, Finset.mem_biUnion,
        List.mem_toFinset]
      exact ⟨fun ⟨⟨P, hP, he⟩, hm⟩ ↦ ⟨P, hP, he, hm⟩, fun ⟨P, hP, he, hm⟩ ↦ ⟨⟨P, hP, he⟩, hm⟩⟩
    rw [h1, h2, Finset.card_biUnion (fun P hP Q hQ hne ↦ (hdisj_e hP hQ hne).mono
        Finset.sdiff_subset Finset.sdiff_subset),
      Finset.card_biUnion (fun P hP Q hQ hne ↦ (hdisj_e hP hQ hne).mono
        Finset.inter_subset_left Finset.inter_subset_left)]
    calc ∑ P ∈ Pfam, (P.2.2.edges.toFinset \ M).card
        = ∑ P ∈ Pfam, ((P.2.2.edges.toFinset ∩ M).card + 1) :=
          Finset.sum_congr rfl fun P hP ↦ by have := (hPfam.1 P hP).card_inter_and_sdiff; omega
      _ = (∑ P ∈ Pfam, (P.2.2.edges.toFinset ∩ M).card) + Pfam.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsd := card_symmDiff_add_two_mul_inter M EP
  have hM1 := Finset.card_sdiff_add_card_inter M EP
  have hEP1 := Finset.card_sdiff_add_card_inter EP M
  rw [Finset.inter_comm M EP] at hsd hM1
  exact ⟨hmatch, by change (symmDiff M EP).card = M.card + Pfam.card; omega, hverts⟩

theorem isMatchingFinset_symmDiff_augPath [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) {u v : V} {p : G.Walk u v}
    (hp : G.IsAugmentingPath M p) :
    G.IsMatchingFinset (symmDiff M p.edges.toFinset) ∧
      (symmDiff M p.edges.toFinset).card = M.card + 1 := by
  let P0 : (a : V) × (b : V) × G.Walk a b := ⟨u, v, p⟩
  have hfam : G.IsAugPathFamily M {P0} :=
    ⟨fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; exact hp, by simp⟩
  obtain ⟨hm, hc, _⟩ := isMatchingFinset_symmDiff_disjoint_augPaths hM hfam
  rw [show augFamilyEdges {P0} = p.edges.toFinset by simp [augFamilyEdges_def, P0]] at hm hc
  exact ⟨hm, by simpa using hc⟩

end MatchingsAndAugPaths

/-! ### 2. Symmetric-Difference Decomposition and Berge's Theorem -/

section BergeTheorem

variable {V : Type*}

private lemma exists_unique_partner_of_mem_edgeMatchingVerts [DecidableEq V]
    {G : SimpleGraph V} {A : Finset (Sym2 V)} (hA : G.IsMatchingFinset A)
    {u : V} (hu : u ∈ edgeMatchingVerts A) :
    ∃ w : V, s(u, w) ∈ A ∧ G.Adj u w ∧
      u ∉ edgeMatchingVerts (A.erase s(u, w)) ∧ w ∉ edgeMatchingVerts (A.erase s(u, w)) := by
  obtain ⟨e, heA, hue⟩ := mem_edgeMatchingVerts_iff.mp hu
  induction e using Sym2.ind with | _ a b =>
  have hnot : ∀ {x y : V}, s(x, y) ∈ A → x ∉ edgeMatchingVerts (A.erase s(x, y)) ∧
      y ∉ edgeMatchingVerts (A.erase s(x, y)) := fun hxy ↦
    ⟨fun hx ↦ let ⟨_, he', hx'⟩ := mem_edgeMatchingVerts_iff.mp hx
      (Finset.mem_erase.mp he').1 (hA.eq_of_mem (Finset.mem_erase.mp he').2 hxy hx'
        (Sym2.mem_mk_left _ _)),
     fun hy ↦ let ⟨_, he', hy'⟩ := mem_edgeMatchingVerts_iff.mp hy
      (Finset.mem_erase.mp he').1 (hA.eq_of_mem (Finset.mem_erase.mp he').2 hxy hy'
        (Sym2.mem_mk_right _ _))⟩
  rcases Sym2.mem_iff.mp hue with rfl | rfl
  · exact ⟨b, heA, hA.1 heA, hnot heA⟩
  · exact ⟨a, Sym2.eq_swap ▸ heA, (hA.1 heA).symm, hnot (Sym2.eq_swap ▸ heA)⟩

private structure ABAltProps [DecidableEq V] (G : SimpleGraph V) (A B : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) : Prop where
  isPath : p.IsPath
  pos_len : 0 < p.length
  alt : ∀ (i : ℕ) (hi : i < p.edges.length),
    (i % 2 = 0 → p.edges[i] ∈ B) ∧ (i % 2 = 1 → p.edges[i] ∈ A)
  start_memB : u ∈ edgeMatchingVerts B
  start_notA : u ∉ edgeMatchingVerts A
  odd_end : p.length % 2 = 1 → v ∈ edgeMatchingVerts B ∧ v ∉ edgeMatchingVerts A
  even_end : p.length % 2 = 0 → v ∉ edgeMatchingVerts B ∧ v ∈ edgeMatchingVerts A
  iso : ∀ x ∈ p.support, x ∉ edgeMatchingVerts (A \ p.edges.toFinset) ∧
    x ∉ edgeMatchingVerts (B \ p.edges.toFinset)

private lemma extract_ab_alt_path [DecidableEq V] (G : SimpleGraph V) :
    ∀ (k : ℕ) (A B : Finset (Sym2 V)), A.card + B.card ≤ k →
      G.IsMatchingFinset A → G.IsMatchingFinset B → Disjoint A B →
      ∀ u : V, u ∈ edgeMatchingVerts B → u ∉ edgeMatchingVerts A →
      ∃ (v : V) (p : G.Walk u v), G.ABAltProps A B p := by
  intro k; induction k with
  | zero =>
    intro A B hcard _ _ _ u huB _; have : B = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this, edgeMatchingVerts_def] at huB
  | succ k ih =>
    intro A B hcard hA hB hdisj u huB huA
    obtain ⟨w, huwB, huw_adj, hu_notB₁, hw_notB₁⟩ :=
      exists_unique_partner_of_mem_edgeMatchingVerts hB huB
    let B₁ := B.erase s(u, w)
    have hB₁ : G.IsMatchingFinset B₁ := hB.subset (Finset.erase_subset _ _)
    by_cases hwA : w ∈ edgeMatchingVerts A
    · have hlt_card : B₁.card + A.card ≤ k := by
        have := Finset.card_erase_lt_of_mem huwB; change B₁.card < B.card at this; omega
      obtain ⟨v, q, hq⟩ :=
        ih B₁ A hlt_card hB₁ hA (hdisj.symm.mono_left (Finset.erase_subset _ _)) w hwA hw_notB₁
      have hq_not_u : u ∉ q.support := fun huq ↦ by
        obtain ⟨e, heq, hue⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
          (Walk.not_nil_iff_lt_length.mpr hq.pos_len)).mp huq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heq
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · exact huA (mem_edgeMatchingVerts_iff.mpr ⟨_, (hq.alt i hi).1 h0, hue⟩)
        · exact hu_notB₁ (mem_edgeMatchingVerts_iff.mpr ⟨_, (hq.alt i hi).2 h1, hue⟩)
      let p : G.Walk u v := Walk.cons huw_adj q
      have hA_eq : A \ p.edges.toFinset = A \ q.edges.toFinset := by
        ext e; simp only [p, Walk.edges_cons, List.toFinset_cons, Finset.mem_sdiff,
          Finset.mem_insert, not_or]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨h1, fun heq ↦ Finset.disjoint_left.mp hdisj h1 (heq ▸ huwB), h3⟩⟩
      have hB_eq : B \ p.edges.toFinset = B₁ \ q.edges.toFinset := by
        ext e; simp [p, B₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hv_ne_u : v ≠ u := fun h ↦ hq_not_u (h ▸ q.end_mem_support)
      have hv_ne_w : v ≠ w := fun h ↦ Nat.ne_of_lt hq.pos_len
        (((hq.isPath.getVert_eq_start_iff le_rfl).mp (q.getVert_length.trans h)).symm)
      refine ⟨v, p, ⟨by simpa [p, Walk.cons_isPath_iff] using ⟨hq.isPath, hq_not_u⟩,
        by simp [p], fun i hi ↦ ?_, huB, huA, fun hodd ↦ ?_, fun heven ↦ ?_, fun x hx ↦ ?_⟩⟩
      · rcases i with _ | i
        · exact ⟨fun _ ↦ huwB, fun h ↦ absurd h (by decide)⟩
        · have hi' : i < q.edges.length := by simpa [p] using hi
          exact ⟨fun _ ↦ Finset.erase_subset _ _ ((hq.alt i hi').2 (by omega)),
            fun _ ↦ (hq.alt i hi').1 (by omega)⟩
      · have hv := hq.even_end (by simp [p] at hodd; omega)
        exact ⟨edgeMatchingVerts_mono (Finset.erase_subset _ _) hv.2, hv.1⟩
      · have hv := hq.odd_end (by simp [p] at heven; omega)
        refine ⟨fun hvB ↦ ?_, hv.1⟩
        obtain ⟨e, heB, hve⟩ := mem_edgeMatchingVerts_iff.mp hvB
        by_cases heq : e = s(u, w)
        · subst heq; rcases Sym2.mem_iff.mp hve with rfl | rfl <;> contradiction
        · exact hv.2 (mem_edgeMatchingVerts_iff.mpr ⟨e, Finset.mem_erase.mpr ⟨heq, heB⟩, hve⟩)
      · rw [hA_eq, hB_eq]; simp only [p, Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact ⟨fun hxA ↦ huA (edgeMatchingVerts_mono Finset.sdiff_subset hxA),
            fun hxB ↦ hu_notB₁ (edgeMatchingVerts_mono Finset.sdiff_subset hxB)⟩
        · exact ⟨(hq.iso x hxq).2, (hq.iso x hxq).1⟩
    · let p : G.Walk u w := huw_adj.toWalk
      have hA_eq : A \ p.edges.toFinset = A := by
        ext e; simp only [p, SimpleGraph.Adj.toWalk, Walk.edges_cons, Walk.edges_nil,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_sdiff,
          Finset.mem_singleton]
        exact ⟨And.left, fun heA ↦ ⟨heA, fun h ↦ Finset.disjoint_left.mp hdisj heA (h ▸ huwB)⟩⟩
      have hB_eq : B \ p.edges.toFinset = B₁ := by
        ext e; simp [p, SimpleGraph.Adj.toWalk, B₁, Finset.mem_sdiff, Finset.mem_erase, and_comm]
      refine ⟨w, p, ⟨huw_adj.isPath_toWalk, by simp [p], fun i hi ↦ ?_, huB, huA, fun _ ↦ ?_,
        fun h ↦ by simp [p] at h, fun x hx ↦ ?_⟩⟩
      · rcases i with _ | i
        · exact ⟨fun _ ↦ huwB, fun h ↦ absurd h (by decide)⟩
        · simp [p] at hi
      · exact ⟨mem_edgeMatchingVerts_iff.mpr ⟨s(u, w), huwB, Sym2.mem_mk_right u w⟩, hwA⟩
      · rw [hA_eq, hB_eq]; simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> [exact ⟨huA, hu_notB₁⟩; exact ⟨hwA, hw_notB₁⟩]

private lemma notMem_edgeMatchingVerts_of_notMem_supp [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (X Y : Finset (Sym2 V)) {x : V} (hx : x ∉ p.support)
    (hx' : x ∉ edgeMatchingVerts (X \ Y)) (hYp : Y ⊆ p.edges.toFinset) :
    x ∉ edgeMatchingVerts X := fun hxX ↦ by
  obtain ⟨e, heX, hxe⟩ := mem_edgeMatchingVerts_iff.mp hxX
  by_cases heY : e ∈ Y
  · exact hx (Walk.mem_support_iff_exists_mem_edges.mpr
      (Or.inr ⟨e, List.mem_toFinset.mp (hYp heY), hxe⟩))
  · exact hx' (mem_edgeMatchingVerts_iff.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heX, heY⟩, hxe⟩)

private lemma exists_disjoint_ab_alt_paths [DecidableEq V] (G : SimpleGraph V) :
    ∀ (k : ℕ) (A B : Finset (Sym2 V)), A.card + B.card ≤ k →
      G.IsMatchingFinset A → G.IsMatchingFinset B → Disjoint A B → A.card < B.card →
      ∃ Pfam : Finset ((u : V) × (v : V) × G.Walk u v),
        (∀ P ∈ Pfam, G.ABAltProps A B P.2.2 ∧ P.2.2.length % 2 = 1 ∧
          P.2.2.edges.toFinset ⊆ A ∪ B) ∧
        ((Pfam : Set ((u : V) × (v : V) × G.Walk u v)).Pairwise
          fun P Q ↦ Disjoint P.2.2.support.toFinset Q.2.2.support.toFinset) ∧
        B.card - A.card ≤ Pfam.card := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B hcard hA hB hdisj hlt
    have hvlt : (edgeMatchingVerts A).card < (edgeMatchingVerts B).card := by
      rw [hA.card_edgeMatchingVerts, hB.card_edgeMatchingVerts]; omega
    obtain ⟨u, huB, huA⟩ : ∃ u ∈ edgeMatchingVerts B, u ∉ edgeMatchingVerts A := by
      by_contra hsub; push Not at hsub; exact (Finset.card_le_card hsub).not_gt hvlt
    obtain ⟨v, p, hp⟩ := extract_ab_alt_path G (A.card + B.card) A B le_rfl hA hB hdisj u huB huA
    let E := p.edges.toFinset; let A' := A \ E; let B' := B \ E
    have hA' : G.IsMatchingFinset A' := hA.subset Finset.sdiff_subset
    have hB' : G.IsMatchingFinset B' := hB.subset Finset.sdiff_subset
    have hdisj' : Disjoint A' B' := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hE_sub : E ⊆ A ∪ B := fun e he ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · exact Finset.mem_union_right _ ((hp.alt i hi).1 h0)
      · exact Finset.mem_union_left _ ((hp.alt i hi).2 h1)
    have hcounts := walk_alt_edge_counts hp.isPath hdisj hp.alt
    have hB_pos : 0 < (E ∩ B).card := by
      have h0 : 0 < p.edges.length := by rw [p.length_edges]; exact hp.pos_len
      exact Finset.card_pos.mpr ⟨p.edges[0], Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.getElem_mem h0), (hp.alt 0 h0).1 rfl⟩⟩
    have hA_eq : A'.card + (E ∩ A).card = A.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter A E
    have hB_eq : B'.card + (E ∩ B).card = B.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B E
    have hlift : ∀ Q : (a : V) × (b : V) × G.Walk a b,
        G.ABAltProps A' B' Q.2.2 → Q.2.2.edges.toFinset ⊆ A' ∪ B' →
        Disjoint Q.2.2.support.toFinset p.support.toFinset ∧ G.ABAltProps A B Q.2.2 :=
      fun Q hQ hQE ↦ by
      have hds : Disjoint Q.2.2.support.toFinset p.support.toFinset :=
        Finset.disjoint_left.mpr fun x hxQ hxp ↦ by
          obtain ⟨e, heQ, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
            (Walk.not_nil_iff_lt_length.mpr hQ.pos_len)).mp (List.mem_toFinset.mp hxQ)
          have hxi := hp.iso x (List.mem_toFinset.mp hxp)
          exact (Finset.mem_union.mp (hQE (List.mem_toFinset.mpr heQ))).elim
            (fun h ↦ hxi.1 (mem_edgeMatchingVerts_iff.mpr ⟨e, h, hxe⟩))
            fun h ↦ hxi.2 (mem_edgeMatchingVerts_iff.mpr ⟨e, h, hxe⟩)
      have hnp : ∀ x ∈ Q.2.2.support, x ∉ p.support := fun x hx hxp ↦
        Finset.disjoint_left.mp hds (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hxp)
      have sdiff_eq : ∀ X : Finset (Sym2 V),
          (X \ E) \ Q.2.2.edges.toFinset = (X \ Q.2.2.edges.toFinset) \ E := fun X ↦ by
        ext e; simp only [Finset.mem_sdiff]; tauto
      exact ⟨hds, hQ.isPath, hQ.pos_len, fun i hi ↦
          ⟨fun h0 ↦ Finset.sdiff_subset ((hQ.alt i hi).1 h0),
           fun h1 ↦ Finset.sdiff_subset ((hQ.alt i hi).2 h1)⟩,
        edgeMatchingVerts_mono Finset.sdiff_subset hQ.start_memB,
        notMem_edgeMatchingVerts_of_notMem_supp A E (hnp _ Q.2.2.start_mem_support)
          hQ.start_notA le_rfl,
        fun ho ↦ ⟨edgeMatchingVerts_mono Finset.sdiff_subset (hQ.odd_end ho).1,
          notMem_edgeMatchingVerts_of_notMem_supp A E (hnp _ Q.2.2.end_mem_support)
            (hQ.odd_end ho).2 le_rfl⟩,
        fun he ↦ ⟨notMem_edgeMatchingVerts_of_notMem_supp B E (hnp _ Q.2.2.end_mem_support)
            (hQ.even_end he).1 le_rfl,
          edgeMatchingVerts_mono Finset.sdiff_subset (hQ.even_end he).2⟩,
        fun x hx ↦ ⟨notMem_edgeMatchingVerts_of_notMem_supp _ E (hnp x hx)
            (sdiff_eq A ▸ (hQ.iso x hx).1) le_rfl,
          notMem_edgeMatchingVerts_of_notMem_supp _ E (hnp x hx)
            (sdiff_eq B ▸ (hQ.iso x hx).2) le_rfl⟩⟩
    rcases Nat.mod_two_eq_zero_or_one p.length with hpar | hpar
    · have hc_eq : (E ∩ B).card = (E ∩ A).card := by rw [hcounts.2, hcounts.1]; omega
      obtain ⟨Qfam, hQp, hQpw, hQc⟩ :=
        ih (A'.card + B'.card) (by omega) A' B' le_rfl hA' hB' hdisj' (by omega)
      exact ⟨Qfam, fun Q hQ ↦ let ⟨hQa, hQo, hQs⟩ := hQp Q hQ; ⟨(hlift Q hQa hQs).2, hQo,
        hQs.trans (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset)⟩,
        hQpw, by omega⟩
    · have hc_eq : (E ∩ B).card = (E ∩ A).card + 1 := by rw [hcounts.2, hcounts.1]; omega
      by_cases hlt' : A'.card < B'.card
      · obtain ⟨Qfam, hQp, hQpw, hQc⟩ :=
          ih (A'.card + B'.card) (by omega) A' B' le_rfl hA' hB' hdisj' hlt'
        let P0 : (a : V) × (b : V) × G.Walk a b := ⟨u, v, p⟩
        have hP0_not : P0 ∉ Qfam := fun hm ↦ by
          have h0 : 0 < P0.2.2.edges.length := by rw [P0.2.2.length_edges]; exact hp.pos_len
          exact (Finset.mem_sdiff.mp (((hQp P0 hm).1.alt 0 h0).1 rfl)).2
            (List.mem_toFinset.mpr (List.getElem_mem h0))
        refine ⟨insert P0 Qfam, fun Q hQ ↦ (Finset.mem_insert.mp hQ).elim
            (fun h ↦ h ▸ ⟨hp, hpar, hE_sub⟩) fun hQ' ↦ let ⟨hQa, hQo, hQs⟩ := hQp Q hQ'
              ⟨(hlift Q hQa hQs).2, hQo, hQs.trans (Finset.union_subset_union
                Finset.sdiff_subset Finset.sdiff_subset)⟩,
          ?_, by rw [Finset.card_insert_of_notMem hP0_not]; omega⟩
        simp only [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hQpw, fun Q hQ' _ ↦
          let h := (hlift Q (hQp Q hQ').1 (hQp Q hQ').2.2).1; ⟨h.symm, h⟩⟩
      · refine ⟨{⟨u, v, p⟩}, fun Q hQ ↦ (Finset.mem_singleton.mp hQ) ▸ ⟨hp, hpar, hE_sub⟩,
          by simp, by simp only [Finset.card_singleton]; omega⟩

/-- **Berge's multi-path symmetric-difference decomposition.** -/
theorem exists_disjoint_isAugmentingPath_of_card_lt [DecidableEq V] {G : SimpleGraph V}
    {M M' : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) (hM' : G.IsMatchingFinset M')
    (hlt : M.card < M'.card) :
    ∃ Pfam : Finset ((u : V) × (v : V) × G.Walk u v),
      G.IsAugPathFamily M Pfam ∧
      (∀ P ∈ Pfam, P.2.2.edges.toFinset ⊆ symmDiff M M') ∧ M'.card - M.card ≤ Pfam.card := by
  let A := M \ M'; let B := M' \ M
  have hA : G.IsMatchingFinset A := hM.subset Finset.sdiff_subset
  have hB : G.IsMatchingFinset B := hM'.subset Finset.sdiff_subset
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hM_eq : A.card + (M ∩ M').card = M.card := Finset.card_sdiff_add_card_inter M M'
  have hM'_eq : B.card + (M ∩ M').card = M'.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter M' M
  obtain ⟨Pfam, hPp, hPpw, hPc⟩ :=
    exists_disjoint_ab_alt_paths G (A.card + B.card) A B le_rfl hA hB hdisj (by omega)
  have hAB : A ∪ B = symmDiff M M' := by ext e; simp [A, B, Finset.mem_symmDiff]
  have hfree : ∀ x : V, x ∈ edgeMatchingVerts B → x ∉ edgeMatchingVerts A →
      x ∉ edgeMatchingVerts M := fun x hxB hxA hxM ↦ by
    obtain ⟨e, heM, hxe⟩ := mem_edgeMatchingVerts_iff.mp hxM
    by_cases heM' : e ∈ M'
    · obtain ⟨e', heB, hxe'⟩ := mem_edgeMatchingVerts_iff.mp hxB
      exact (Finset.mem_sdiff.mp heB).2
        ((hM'.eq_of_mem heM' (Finset.sdiff_subset heB) hxe hxe') ▸ heM)
    · exact hxA (mem_edgeMatchingVerts_iff.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heM, heM'⟩, hxe⟩)
  refine ⟨Pfam, ⟨fun P hP ↦ ?_, hPpw⟩, fun P hP ↦ (hPp P hP).2.2.trans hAB.le, by omega⟩
  obtain ⟨hPa, hPo, _⟩ := hPp P hP
  exact ⟨hPa.isPath, hPa.pos_len, hfree P.1 hPa.start_memB hPa.start_notA,
    hfree P.2.1 (hPa.odd_end hPo).1 (hPa.odd_end hPo).2, fun i hi ↦
      ⟨fun h0 hm ↦ (Finset.mem_sdiff.mp ((hPa.alt i hi).1 h0)).2 hm,
       fun h1 ↦ Finset.sdiff_subset ((hPa.alt i hi).2 h1)⟩⟩

/-- **Berge's theorem.** `M` has maximum cardinality iff `G` admits no `M`-augmenting path. -/
theorem isMaxCardMatching_iff_not_exists_isAugmentingPath [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) :
    G.IsMaxCardMatching M ↔ ¬ ∃ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p := by
  refine ⟨fun ⟨_, hmax⟩ ⟨u, v, p, hp⟩ ↦ ?_, fun hno ↦ ⟨hM, fun M' hM' ↦ by_contra fun hlt ↦ ?_⟩⟩
  · obtain ⟨hM', _⟩ := isMatchingFinset_symmDiff_augPath hM hp; have := hmax _ hM'; omega
  · push Not at hlt
    obtain ⟨Pfam, hPfam, _, hcard⟩ := exists_disjoint_isAugmentingPath_of_card_lt hM hM' hlt
    obtain ⟨P, hP⟩ := Finset.card_pos.mp (by omega : 0 < Pfam.card)
    exact hno ⟨P.1, P.2.1, P.2.2, hPfam.1 P hP⟩

end BergeTheorem

/-! ### 3. Hopcroft–Karp Phase Progress Theorems -/

section HopcroftKarpPhases

variable {V : Type*}

/-- Minimum length in `ℕ∞` of an `M`-augmenting path in `G` (`⊤` when none exists). -/
noncomputable def minAugPathLen [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p ∧ n = (p.length : ℕ∞)}

theorem minAugPathLen_def [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.minAugPathLen M =
      sInf {n : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p ∧ n = (p.length : ℕ∞)} :=
  rfl

theorem le_minAugPathLen_iff [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : ℕ∞} :
    r ≤ G.minAugPathLen M ↔
      ∀ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p → r ≤ (p.length : ℕ∞) := by
  simp only [minAugPathLen_def, le_sInf_iff, Set.mem_ofPred_eq]
  exact ⟨fun h u v p hp ↦ h _ ⟨u, v, p, hp, rfl⟩, fun h _ ⟨u, v, p, hp, hn⟩ ↦ hn ▸ h u v p hp⟩

theorem natCast_le_minAugPathLen_iff [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {r : ℕ} : (r : ℕ∞) ≤ G.minAugPathLen M ↔
      ∀ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p → r ≤ p.length := by
  simp only [le_minAugPathLen_iff, Nat.cast_le]

theorem minAugPathLen_eq_top_iff [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.minAugPathLen M = ⊤ ↔ ¬ ∃ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p := by
  simp only [minAugPathLen_def, sInf_eq_top, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h ⟨u, v, p, hp⟩ ↦ ENat.natCast_ne_top p.length (h _ u v p hp rfl),
    fun hno _ u v p hp _ ↦ (hno ⟨u, v, p, hp⟩).elim⟩

theorem isMaxCardMatching_iff_minAugPathLen_eq_top [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) :
    G.IsMaxCardMatching M ↔ G.minAugPathLen M = ⊤ :=
  (isMaxCardMatching_iff_not_exists_isAugmentingPath hM).trans (minAugPathLen_eq_top_iff G M).symm

theorem minAugPathLen_eq_natCast_iff [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {r : ℕ} : G.minAugPathLen M = (r : ℕ∞) ↔
      (∃ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p ∧ p.length = r) ∧
        (∀ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p → r ≤ p.length) := by
  refine ⟨fun heq ↦ ?_, fun ⟨⟨u, v, p, hp, hlen⟩, hle⟩ ↦ ?_⟩
  · have hne : {n : ℕ∞ | ∃ (u v : V) (p : G.Walk u v),
        G.IsAugmentingPath M p ∧ n = (p.length : ℕ∞)}.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      exact ENat.natCast_ne_top r (heq.symm.trans (by simp [minAugPathLen_def, h]))
    obtain ⟨u, v, p, hp, hlen⟩ := csInf_mem hne; rw [← minAugPathLen_def, heq] at hlen
    exact ⟨⟨u, v, p, hp, (Nat.cast_inj.mp hlen).symm⟩, natCast_le_minAugPathLen_iff.mp heq.ge⟩
  · subst hlen
    exact le_antisymm (sInf_le ⟨u, v, p, hp, rfl⟩) (natCast_le_minAugPathLen_iff.mpr hle)

theorem exists_minAugPathLen_of_not_isMaxCardMatching [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) (hnot : ¬ G.IsMaxCardMatching M) :
    ∃ r : ℕ, 0 < r ∧ G.minAugPathLen M = (r : ℕ∞) := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp fun ht ↦
    hnot ((isMaxCardMatching_iff_minAugPathLen_eq_top hM).mpr ht)
  obtain ⟨⟨_, _, p, hp, hlen⟩, _⟩ := minAugPathLen_eq_natCast_iff.mp hr.symm
  exact ⟨r, hlen ▸ hp.2.1, hr.symm⟩

/-- **Remaining-cardinality bound.** -/
theorem remaining_card_mul_le_of_minAugPathLen [DecidableEq V] {G : SimpleGraph V}
    {M M' : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) (hM' : G.IsMatchingFinset M')
    (hlt : M.card < M'.card) {r : ℕ} (hr : (r : ℕ∞) ≤ G.minAugPathLen M) :
    (M'.card - M.card) * ((r - 1) / 2) ≤ M.card := by
  obtain ⟨Pfam, hPfam, _, hcard⟩ := exists_disjoint_isAugmentingPath_of_card_lt hM hM' hlt
  have hdisj := pairwiseDisjoint_edges_of_pairwise hPfam.2
  calc (M'.card - M.card) * ((r - 1) / 2)
      ≤ Pfam.card * ((r - 1) / 2) := Nat.mul_le_mul_right _ hcard
    _ = ∑ _P ∈ Pfam, ((r - 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ Pfam, (P.2.2.edges.toFinset ∩ M).card := Finset.sum_le_sum fun P hP ↦ by
        have := ((hPfam.1 P hP).card_inter_and_sdiff).1
        have := natCast_le_minAugPathLen_iff.mp hr P.1 P.2.1 P.2.2 (hPfam.1 P hP)
        have := Nat.odd_iff.mp (hPfam.1 P hP).odd_length; omega
    _ = (Pfam.biUnion fun P ↦ P.2.2.edges.toFinset ∩ M).card :=
        (Finset.card_biUnion fun P hP Q hQ hne ↦
          (hdisj hP hQ hne).mono Finset.inter_subset_left Finset.inter_subset_left).symm
    _ ≤ M.card := Finset.card_le_card fun _ he ↦
        (Finset.mem_inter.mp (Finset.mem_biUnion.mp he).choose_spec.2).2

/-- Maximal pairwise vertex-disjoint family of length-`r` `M`-augmenting paths. -/
def IsMaximalAugPathFamilyOfLen [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (r : ℕ) (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) : Prop :=
  G.IsAugPathFamily M Pfam ∧ (∀ P ∈ Pfam, P.2.2.length = r) ∧
    ∀ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p → p.length = r →
      ∃ P ∈ Pfam, ¬ Disjoint p.support.toFinset P.2.2.support.toFinset

theorem isMaximalAugPathFamilyOfLen_def [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (r : ℕ) (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)) :
    G.IsMaximalAugPathFamilyOfLen M r Pfam ↔
      G.IsAugPathFamily M Pfam ∧ (∀ P ∈ Pfam, P.2.2.length = r) ∧
        ∀ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p → p.length = r →
          ∃ P ∈ Pfam, ¬ Disjoint p.support.toFinset P.2.2.support.toFinset := Iff.rfl

private lemma exists_isMaximalAugPathFamilyOfLen_aux [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : ℕ) :
    ∀ k : ℕ, ∀ Pfam : Finset ((u : V) × (v : V) × G.Walk u v),
      G.IsAugPathFamily M Pfam → (∀ P ∈ Pfam, P.2.2.length = r) →
      Fintype.card V - (augFamilyVerts Pfam).card ≤ k →
      ∃ Qfam, G.IsMaximalAugPathFamilyOfLen M r Qfam := by
  intro k; induction k with
  | zero =>
    intro Pfam hPfam hlen hk; refine ⟨Pfam, hPfam, hlen, fun u v p _ _ ↦ ?_⟩
    have huniv : augFamilyVerts Pfam = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    obtain ⟨P, hP, huP⟩ := mem_augFamilyVerts_iff.mp (huniv ▸ Finset.mem_univ u)
    exact ⟨P, hP, Finset.not_disjoint_iff.mpr
      ⟨u, List.mem_toFinset.mpr p.start_mem_support, List.mem_toFinset.mpr huP⟩⟩
  | succ k ih =>
    intro Pfam hPfam hlen hk
    by_cases hmax : ∀ (u v : V) (p : G.Walk u v), G.IsAugmentingPath M p → p.length = r →
        ∃ P ∈ Pfam, ¬ Disjoint p.support.toFinset P.2.2.support.toFinset
    · exact ⟨Pfam, hPfam, hlen, hmax⟩
    · push Not at hmax; obtain ⟨u, v, p, hp, hpr, hdisj⟩ := hmax
      let P0 : (a : V) × (b : V) × G.Walk a b := ⟨u, v, p⟩
      have hcard_lt : (augFamilyVerts Pfam).card < (augFamilyVerts (insert P0 Pfam)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ let ⟨Q, hQ, hxq⟩ := mem_augFamilyVerts_iff.mp hx
            mem_augFamilyVerts_iff.mpr ⟨Q, Finset.mem_insert_of_mem hQ, hxq⟩, fun heq ↦ by
            obtain ⟨Q, hQ, huQ⟩ := mem_augFamilyVerts_iff.mp (heq ▸ mem_augFamilyVerts_iff.mpr
              ⟨P0, Finset.mem_insert_self _ _, p.start_mem_support⟩)
            exact Finset.disjoint_left.mp (hdisj Q hQ)
              (List.mem_toFinset.mpr p.start_mem_support) (List.mem_toFinset.mpr huQ)⟩)
      have hle_u : (augFamilyVerts (insert P0 Pfam)).card ≤ Fintype.card V := Finset.card_le_univ _
      have hPfam' : G.IsAugPathFamily M (insert P0 Pfam) :=
        ⟨fun Q hQ ↦ (Finset.mem_insert.mp hQ).elim (fun h ↦ h ▸ hp) (hPfam.1 Q), by
          simp only [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨hPfam.2, fun Q hQ _ ↦ ⟨hdisj Q hQ, (hdisj Q hQ).symm⟩⟩⟩
      exact ih (insert P0 Pfam) hPfam'
        (fun Q hQ ↦ (Finset.mem_insert.mp hQ).elim (fun h ↦ h ▸ hpr) (hlen Q)) (by omega)

theorem exists_isMaximalAugPathFamilyOfLen [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (r : ℕ) :
    ∃ Pfam : Finset ((u : V) × (v : V) × G.Walk u v), G.IsMaximalAugPathFamilyOfLen M r Pfam := by
  let _ := Fintype.ofFinite V
  exact exists_isMaximalAugPathFamilyOfLen_aux G M r (Fintype.card V) ∅
    ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Nat.sub_le _ _)

/-- **Hopcroft–Karp phase strict length increase.** -/
theorem minAugPathLen_strict_increase_of_maximal [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) {r : ℕ}
    (hr : G.minAugPathLen M = (r : ℕ∞))
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)}
    (hPfam : G.IsMaximalAugPathFamilyOfLen M r Pfam)
    {a b : V} {q : G.Walk a b}
    (hq : G.IsAugmentingPath (symmDiff M (augFamilyEdges Pfam)) q) :
    r + 2 ≤ q.length := by
  let EP := augFamilyEdges Pfam; let M' := symmDiff M EP
  obtain ⟨⟨_, _, p₀, hp₀, rfl⟩, hmin⟩ := minAugPathLen_eq_natCast_iff.mp hr
  have hr_odd := Nat.odd_iff.mp hp₀.odd_length; have hq_odd := Nat.odd_iff.mp hq.odd_length
  obtain ⟨hM', hM'_card, hM'_verts⟩ := isMatchingFinset_symmDiff_disjoint_augPaths hM hPfam.1
  by_cases hdisj : ∀ P ∈ Pfam, Disjoint q.support.toFinset P.2.2.support.toFinset
  · have hq_not : ∀ e ∈ q.edges, e ∉ EP := fun e heq heEP ↦ by
      obtain ⟨P, hP, heP⟩ := mem_augFamilyEdges_iff.mp heEP
      induction e using Sym2.ind with | _ x y =>
      exact Finset.disjoint_left.mp (hdisj P hP)
        (List.mem_toFinset.mpr (Walk.mem_support_iff_exists_mem_edges.mpr
          (Or.inr ⟨s(x, y), heq, Sym2.mem_mk_left x y⟩)))
        (List.mem_toFinset.mpr (Walk.mem_support_iff_exists_mem_edges.mpr
          (Or.inr ⟨s(x, y), heP, Sym2.mem_mk_left x y⟩)))
    have hq_M : G.IsAugmentingPath M q := ⟨hq.1, hq.2.1,
      fun ha ↦ hq.2.2.1 (hM'_verts ▸ Finset.mem_union_left _ ha),
      fun hb ↦ hq.2.2.2.1 (hM'_verts ▸ Finset.mem_union_left _ hb), fun i hi ↦ by
        have hiff : q.edges[i] ∈ M' ↔ q.edges[i] ∈ M := by
          simp [M', Finset.mem_symmDiff, hq_not _ (List.getElem_mem hi)]
        exact ⟨fun h0 ↦ mt hiff.mpr ((hq.2.2.2.2 i hi).1 h0),
          fun h1 ↦ hiff.mp ((hq.2.2.2.2 i hi).2 h1)⟩⟩
    have hle := hmin a b q hq_M
    have hne : q.length ≠ p₀.length := fun heq ↦
      let ⟨P, hP, hnd⟩ := hPfam.2.2 a b q hq_M heq; hnd (hdisj P hP)
    omega
  · push Not at hdisj; obtain ⟨P, hP, hnd⟩ := hdisj
    obtain ⟨w, hwq, hwP⟩ := Finset.not_disjoint_iff.mp hnd
    have hwV : w ∈ augFamilyVerts Pfam :=
      mem_augFamilyVerts_iff.mpr ⟨P, hP, List.mem_toFinset.mp hwP⟩
    have hwM' : w ∈ edgeMatchingVerts M' := hM'_verts ▸ Finset.mem_union_right _ hwV
    obtain ⟨j, hjw, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hwq)
    have hj0 : j ≠ 0 := fun h ↦ hq.2.2.1 (by rw [h, q.getVert_zero] at hjw; exact hjw ▸ hwM')
    have hjl : j ≠ q.length := fun h ↦
      hq.2.2.2.1 (by rw [h, q.getVert_length] at hjw; exact hjw ▸ hwM')
    let i₁ := if j % 2 = 0 then j - 1 else j
    have hi₁ : i₁ < q.edges.length := by rw [q.length_edges]; dsimp [i₁]; split_ifs <;> omega
    have hw_edge : w ∈ q.edges[i₁] := by
      rw [← hjw, q.getElem_edges hi₁, Sym2.mem_iff]; dsimp [i₁]; split_ifs
      · exact Or.inr (by rw [show j - 1 + 1 = j by omega])
      · exact Or.inl rfl
    have he_EP := mem_augFamilyEdges_of_mem_symmDiff hM hPfam.1 hwV
      ((hq.2.2.2.2 i₁ hi₁).2 (by dsimp [i₁]; split_ifs <;> omega)) hw_edge
    have hinter_pos : 1 ≤ (EP ∩ q.edges.toFinset).card := Finset.card_pos.mpr ⟨q.edges[i₁],
      Finset.mem_inter.mpr ⟨he_EP, List.mem_toFinset.mpr (List.getElem_mem hi₁)⟩⟩
    let N := symmDiff M' q.edges.toFinset
    obtain ⟨hN, hN_card⟩ := isMatchingFinset_symmDiff_augPath hM' hq
    have hlt_MN : M.card < N.card := by
      change M.card < (symmDiff M' q.edges.toFinset).card
      change (symmDiff M EP).card = M.card + Pfam.card at hM'_card
      rw [hN_card]; change M.card < M'.card + 1; dsimp only [M']; rw [hM'_card]; omega
    obtain ⟨Rfam, hRfam, hRfam_sub, hRfam_card⟩ :=
      exists_disjoint_isAugmentingPath_of_card_lt hM hN hlt_MN
    have hMN_eq : symmDiff M N = symmDiff EP q.edges.toFinset := by
      ext e; by_cases hm : e ∈ M <;> by_cases hp : e ∈ EP <;>
        by_cases hqe : e ∈ q.edges.toFinset <;> simp [N, M', Finset.mem_symmDiff, hm, hp, hqe]
    have hEP_card : EP.card = Pfam.card * p₀.length := by
      rw [show EP = Pfam.biUnion fun P ↦ P.2.2.edges.toFinset from rfl,
        Finset.card_biUnion (pairwiseDisjoint_edges_of_pairwise hPfam.1.2)]
      calc ∑ P ∈ Pfam, P.2.2.edges.toFinset.card = ∑ _P ∈ Pfam, p₀.length :=
            Finset.sum_congr rfl fun P hP ↦ by
              rw [List.toFinset_card_of_nodup (hPfam.1.1 P hP).1.isTrail.edges_nodup,
                P.2.2.length_edges, hPfam.2.1 P hP]
        _ = Pfam.card * p₀.length := by rw [Finset.sum_const, smul_eq_mul]
    have hEQ_card : q.edges.toFinset.card = q.length := by
      rw [List.toFinset_card_of_nodup hq.1.isTrail.edges_nodup, q.length_edges]
    have hsd_sum := card_symmDiff_add_two_mul_inter EP q.edges.toFinset
    have hR_le : (Pfam.card + 1) * p₀.length ≤ (symmDiff EP q.edges.toFinset).card :=
      calc (Pfam.card + 1) * p₀.length ≤ Rfam.card * p₀.length := Nat.mul_le_mul_right _ (by omega)
        _ = ∑ _R ∈ Rfam, p₀.length := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ R ∈ Rfam, R.2.2.edges.toFinset.card := Finset.sum_le_sum fun R hR ↦ by
            rw [List.toFinset_card_of_nodup (hRfam.1 R hR).1.isTrail.edges_nodup,
              R.2.2.length_edges]; exact hmin R.1 R.2.1 R.2.2 (hRfam.1 R hR)
        _ = (Rfam.biUnion fun R ↦ R.2.2.edges.toFinset).card :=
            (Finset.card_biUnion (pairwiseDisjoint_edges_of_pairwise hRfam.2)).symm
        _ ≤ (symmDiff EP q.edges.toFinset).card := Finset.card_le_card fun e he ↦
            let ⟨R, hR, heR⟩ := Finset.mem_biUnion.mp he; hMN_eq ▸ hRfam_sub R hR heR
    nlinarith

theorem minAugPathLen_add_two_le_of_maximal [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) {r : ℕ}
    (hr : G.minAugPathLen M = (r : ℕ∞))
    {Pfam : Finset ((u : V) × (v : V) × G.Walk u v)}
    (hPfam : G.IsMaximalAugPathFamilyOfLen M r Pfam) :
    ((r + 2 : ℕ) : ℕ∞) ≤ G.minAugPathLen (symmDiff M (augFamilyEdges Pfam)) :=
  natCast_le_minAugPathLen_iff.mpr fun _ _ _ hq ↦
    minAugPathLen_strict_increase_of_maximal hM hr hPfam hq

/-- Sequence of Hopcroft–Karp maximal-disjoint-shortest-path phases starting from `∅`. -/
def IsHopcroftKarpPhaseSeq [DecidableEq V] (G : SimpleGraph V) (Mseq : ℕ → Finset (Sym2 V)) :
    Prop :=
  Mseq 0 = ∅ ∧ ∀ t : ℕ, (G.IsMaxCardMatching (Mseq t) ∧ Mseq (t + 1) = Mseq t) ∨
    (∃ (r : ℕ) (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)),
      G.minAugPathLen (Mseq t) = (r : ℕ∞) ∧ G.IsMaximalAugPathFamilyOfLen (Mseq t) r Pfam ∧
      Mseq (t + 1) = symmDiff (Mseq t) (augFamilyEdges Pfam))

theorem isHopcroftKarpPhaseSeq_def [DecidableEq V] (G : SimpleGraph V)
    (Mseq : ℕ → Finset (Sym2 V)) :
    G.IsHopcroftKarpPhaseSeq Mseq ↔
      Mseq 0 = ∅ ∧ ∀ t : ℕ, (G.IsMaxCardMatching (Mseq t) ∧ Mseq (t + 1) = Mseq t) ∨
        (∃ (r : ℕ) (Pfam : Finset ((u : V) × (v : V) × G.Walk u v)),
          G.minAugPathLen (Mseq t) = (r : ℕ∞) ∧ G.IsMaximalAugPathFamilyOfLen (Mseq t) r Pfam ∧
          Mseq (t + 1) = symmDiff (Mseq t) (augFamilyEdges Pfam)) := Iff.rfl

private lemma IsHopcroftKarpPhaseSeq.props [DecidableEq V] {G : SimpleGraph V}
    {Mseq : ℕ → Finset (Sym2 V)} (hseq : G.IsHopcroftKarpPhaseSeq Mseq) :
    (∀ t, G.IsMatchingFinset (Mseq t)) ∧
      (∀ t, G.IsMaxCardMatching (Mseq t) → G.IsMaxCardMatching (Mseq (t + 1))) ∧
      (∀ t, ¬ G.IsMaxCardMatching (Mseq t) →
        ((2 * t + 1 : ℕ) : ℕ∞) ≤ G.minAugPathLen (Mseq t) ∧
          (Mseq t).card + 1 ≤ (Mseq (t + 1)).card) := by
  have hmatch : ∀ t, G.IsMatchingFinset (Mseq t) := fun t ↦ by
    induction t with
    | zero => rw [hseq.1]; exact isMatchingFinset_empty G
    | succ t ih => rcases hseq.2 t with ⟨_, heq⟩ | ⟨_, _, _, hP, heq⟩
                   · exact heq ▸ ih
                   · exact heq ▸ (isMatchingFinset_symmDiff_disjoint_augPaths ih hP.1).1
  have hmono : ∀ t, G.IsMaxCardMatching (Mseq t) → G.IsMaxCardMatching (Mseq (t + 1)) :=
    fun t ht ↦ (hseq.2 t).elim (fun ⟨_, heq⟩ ↦ heq ▸ ht) fun ⟨r, _, hr, _, _⟩ ↦ by
      rw [(isMaxCardMatching_iff_minAugPathLen_eq_top (hmatch t)).mp ht] at hr
      exact absurd hr.symm (ENat.natCast_ne_top r)
  refine ⟨hmatch, hmono, fun t hnot ↦ ⟨?_, (hseq.2 t).elim (fun ⟨hm, _⟩ ↦ (hnot hm).elim)
      fun ⟨_, Pfam, hr, hPfam, heq⟩ ↦ by
        obtain ⟨u, v, p, hp, hlen⟩ := (minAugPathLen_eq_natCast_iff.mp hr).1
        obtain ⟨P, hP, _⟩ := hPfam.2.2 u v p hp hlen
        have hpos := Finset.card_pos.mpr ⟨P, hP⟩
        have hc := (isMatchingFinset_symmDiff_disjoint_augPaths (hmatch t) hPfam.1).2.1
        rw [← heq] at hc; omega⟩⟩
  induction t with
  | zero => exact natCast_le_minAugPathLen_iff.mpr fun _ _ _ hp ↦ hp.2.1
  | succ t ih =>
    have hnp : ¬ G.IsMaxCardMatching (Mseq t) := fun hm ↦ hnot (hmono t hm)
    rcases hseq.2 t with ⟨hm, _⟩ | ⟨r, Pfam, hr, hPfam, heq⟩
    · exact (hnp hm).elim
    · have hr_le : 2 * t + 1 ≤ r := by have := ih hnp; rw [hr, Nat.cast_le] at this; exact this
      have := minAugPathLen_add_two_le_of_maximal (hmatch t) hr hPfam
      rw [← heq] at this; exact le_trans (Nat.cast_le.mpr (by omega)) this

private lemma hopcroftKarp_terminates_of_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Mseq : ℕ → Finset (Sym2 V)} (hseq : G.IsHopcroftKarpPhaseSeq Mseq)
    (B K s : ℕ) (hB : G.maxMatchingSize ≤ B) (hsq : B < (s + 1) * (s + 1)) (hK : 2 * s ≤ K) :
    G.IsMaxCardMatching (Mseq K) := by
  obtain ⟨hmatch, hmono, hprog⟩ := hseq.props
  have hmono_le : ∀ a b, a ≤ b → G.IsMaxCardMatching (Mseq a) → G.IsMaxCardMatching (Mseq b) := by
    intro a b hab ha; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with | zero => exact ha | succ d ih => exact hmono _ (ih (Nat.le_add_right a d))
  by_cases hmax_s : G.IsMaxCardMatching (Mseq s)
  · exact hmono_le s K (by omega) hmax_s
  · obtain ⟨Ms, hMs, hMs_card⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    have hcard_lt : (Mseq s).card < Ms.card := by
      by_contra hle; push Not at hle
      exact hmax_s ((isMaxCardMatching_iff_card_eq_maxMatchingSize G _).mpr
        ⟨hmatch s, le_antisymm (IsMatchingSet.card_le_maxMatchingSize (hmatch s)) (hMs_card ▸ hle)⟩)
    have hrem := remaining_card_mul_le_of_minAugPathLen (hmatch s) hMs hcard_lt (hprog s hmax_s).1
    rw [show ((2 * s + 1) - 1) / 2 = s by omega] at hrem
    have hmul_lt : (Ms.card - (Mseq s).card) * (s + 1) < (s + 1) * (s + 1) := by
      calc (Ms.card - (Mseq s).card) * (s + 1)
          = (Ms.card - (Mseq s).card) * s + (Ms.card - (Mseq s).card) := by ring
        _ ≤ Ms.card := by omega
        _ = G.maxMatchingSize := hMs_card
        _ ≤ B := hB
        _ < (s + 1) * (s + 1) := hsq
    have hdiff_le : Ms.card - (Mseq s).card ≤ s :=
      Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul_lt)
    have hinc_le : ∀ d, ¬ G.IsMaxCardMatching (Mseq (s + d)) →
        (Mseq s).card + d ≤ (Mseq (s + d)).card := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hnot
        have hnot' : ¬ G.IsMaxCardMatching (Mseq (s + d)) := fun hm ↦
          hnot (by rw [show s + (d + 1) = s + d + 1 by omega]; exact hmono _ hm)
        have := ih hnot'; have := (hprog (s + d) hnot').2
        rw [show s + (d + 1) = s + d + 1 by omega]; omega
    by_contra hnotK
    have hnot_2s : ¬ G.IsMaxCardMatching (Mseq (2 * s)) := fun hm ↦ hnotK (hmono_le _ _ hK hm)
    have hle_2s := hinc_le s (by rwa [show s + s = 2 * s by omega])
    have hlt_2s : (Mseq (s + s)).card < Ms.card := by
      by_contra hge; push Not at hge
      exact hnot_2s (by
        rw [show 2 * s = s + s by omega]
        exact (isMaxCardMatching_iff_card_eq_maxMatchingSize G _).mpr
          ⟨hmatch _, le_antisymm (IsMatchingSet.card_le_maxMatchingSize (hmatch (s + s)))
            (hMs_card ▸ hge)⟩)
    omega

/-- **General total-phase upper bound.** -/
theorem hopcroftKarp_terminates_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Mseq : ℕ → Finset (Sym2 V)} (hseq : G.IsHopcroftKarpPhaseSeq Mseq) :
    G.IsMaxCardMatching (Mseq (2 * Nat.sqrt (Fintype.card V) + 2)) :=
  hopcroftKarp_terminates_of_bound hseq (Fintype.card V) (2 * Nat.sqrt (Fintype.card V) + 2)
    (Nat.sqrt (Fintype.card V)) (by have := G.two_mul_maxMatchingSize_le_card; omega)
    (Nat.lt_succ_sqrt _) (by omega)

/-- **Bipartite total-phase upper bound.** -/
theorem hopcroftKarp_terminates_bipartite_le [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) {n : ℕ}
    (hX : X.card ≤ n) {Mseq : ℕ → Finset (Sym2 V)} (hseq : G.IsHopcroftKarpPhaseSeq Mseq) :
    G.IsMaxCardMatching (Mseq (2 * Nat.sqrt n + 2)) := by
  let _ := Fintype.ofFinite V
  obtain ⟨M, hM, hMc⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have hinj : ∀ e ∈ M, ∃ x ∈ X, x ∈ e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rcases hbip.mem_of_adj (hM.1 he) with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
    · exact ⟨b, hb, Sym2.mem_mk_right a b⟩
  have hM_le_X : M.card ≤ X.card := by
    calc M.card = M.attach.card := Finset.card_attach.symm
      _ = (M.attach.image fun e : {x // x ∈ M} ↦ (hinj e.val e.property).choose).card :=
          (Finset.card_image_of_injOn fun e₁ _ e₂ _ heq ↦
            Subtype.ext (hM.eq_of_mem e₁.property e₂.property
                (hinj e₁.val e₁.property).choose_spec.2
              ((show (hinj e₁.val e₁.property).choose = (hinj e₂.val e₂.property).choose from heq) ▸
                (hinj e₂.val e₂.property).choose_spec.2))).symm
      _ ≤ X.card := Finset.card_le_card fun _ hx ↦
          let ⟨e, _, heq⟩ := Finset.mem_image.mp hx; heq ▸ (hinj e.val e.property).choose_spec.1
  exact hopcroftKarp_terminates_of_bound hseq n (2 * Nat.sqrt n + 2) (Nat.sqrt n)
    (by omega) (Nat.lt_succ_sqrt _) (by omega)

end HopcroftKarpPhases

end SimpleGraph
