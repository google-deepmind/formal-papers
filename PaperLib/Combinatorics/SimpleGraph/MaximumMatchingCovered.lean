/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import PaperLib.Combinatorics.SimpleGraph.MatchingCovered
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Maximum-Matching-Covered Graphs and Niu–Lian–Wang Characterization

This module develops maximum-matching-covered simple graphs and connects them to
`SimpleGraph.IsMatchingCovered` from `PaperLib.Combinatorics.SimpleGraph.MatchingCovered`,
bridges `SimpleGraph.matchingNumber` and `SimpleGraph.IsMatchOn`, derives structural consequences
of the Gallai–Edmonds decomposition (factor-criticality of the odd components of $D(G)$,
existence of a perfect matching on $C(G)$, positive surplus of $A(G)$, and full maximum-matching
tightness), and proves the Niu–Lian–Wang characterization of connected maximum-matching-covered
graphs without a perfect matching.

## Main declarations

- `SimpleGraph.IsMaximumMatchingCovered`, `SimpleGraph.isMaximumMatchingCovered_def`,
  `SimpleGraph.isMaximumMatchingCovered_iff`, `SimpleGraph.Iso.isMaximumMatchingCovered_iff`:
  graphs in which every edge belongs to at least one maximum matching.
- `SimpleGraph.IsMatchingCovered.isMaximumMatchingCovered`,
  `SimpleGraph.IsMaximumMatchingCovered.isMatchingCovered_of_exists_isPerfectMatching`:
  equivalence on finite connected graphs with a perfect matching between
  `SimpleGraph.IsMatchingCovered` and `SimpleGraph.IsMaximumMatchingCovered`.
- `SimpleGraph.two_mul_matchingNumber_eq_maxMatchedOn`,
  `SimpleGraph.isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn`,
  `SimpleGraph.two_mul_matchingNumber_add_card_gallaiEdmondsComps`:
  finite bridge between `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.matchingNumber`, and
  `SimpleGraph.IsMatchOn`, together with the Gallai–Edmonds matching-number formula.
- `SimpleGraph.gallaiEdmondsC`, `SimpleGraph.gallaiEdmondsC_def`,
  `SimpleGraph.mem_gallaiEdmondsC`, `SimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsC`,
  `SimpleGraph.disjoint_gallaiEdmondsA_gallaiEdmondsC`,
  `SimpleGraph.not_adj_gallaiEdmondsD_gallaiEdmondsC`,
  `SimpleGraph.isFactorCritical_induce_of_mem_gallaiEdmondsComps`,
  `SimpleGraph.exists_isPerfectMatching_induce_gallaiEdmondsC`,
  `SimpleGraph.even_card_gallaiEdmondsC`, `SimpleGraph.gallaiEdmondsA_positive_surplus`,
  `SimpleGraph.gallai_edmonds_maxMatch_structure`:
  Gallai–Edmonds partition complement $C(G)$ and its structural consequences.
- `SimpleGraph.Connected.isMaximumMatchingCovered_iff_gallaiEdmondsC_empty_and_isIndepSet_A`:
  Niu–Lian–Wang characterization for connected graphs without a perfect matching.
- `SimpleGraph.isMaximumMatchingCovered_pathGraph_three`,
  `SimpleGraph.not_isMaximumMatchingCovered_join_top_fin2_bot_fin3`:
  concrete `[Nontrivial]` positive and negative witnesses on $P_3$ and $K_2 \vee 3 K_1$.

## References

* Xinying Tang, Wenqian Zhang, *Spectral radius and maximum matching covered graphs with bounded
  matching number*, arXiv:2606.06157 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Maximum-Matching-Covered Graphs -/

section Predicates

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is *maximum-matching-covered* if every edge of `G` extends to a finite
matching of size `G.matchingNumber`. -/
def IsMaximumMatchingCovered (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧
      M.coe.edgeSet.ncard = G.matchingNumber ∧ M.Adj u v

/-- Definitional unfolding of `SimpleGraph.IsMaximumMatchingCovered`. -/
theorem isMaximumMatchingCovered_def (G : SimpleGraph V) :
    G.IsMaximumMatchingCovered =
      (∀ ⦃u v : V⦄, G.Adj u v →
        ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧
          M.coe.edgeSet.ncard = G.matchingNumber ∧ M.Adj u v) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsMaximumMatchingCovered`. -/
@[simp, grind =]
theorem isMaximumMatchingCovered_iff :
    G.IsMaximumMatchingCovered ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧
          M.coe.edgeSet.ncard = G.matchingNumber ∧ M.Adj u v := by
  rfl

private lemma ncard_coe_edgeSet_map_iso (e : G ≃g H) (M : G.Subgraph) :
    (M.map e.toHom).coe.edgeSet.ncard = M.coe.edgeSet.ncard := by
  have hM : M.coe.edgeSet.ncard = M.edgeSet.ncard := by
    rw [← Subgraph.image_coe_edgeSet_coe M]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  have hM' : (M.map e.toHom).coe.edgeSet.ncard = (M.map e.toHom).edgeSet.ncard := by
    rw [← Subgraph.image_coe_edgeSet_coe (M.map e.toHom)]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  rw [hM, hM', Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)

private lemma isMaximumMatchingCovered_of_iso (e : G ≃g H)
    (hG : G.IsMaximumMatchingCovered) : H.IsMaximumMatchingCovered := by
  rw [isMaximumMatchingCovered_iff] at hG ⊢
  intro u' v' hadj'
  obtain ⟨M, hM, hfin, hcard, hMadj⟩ := hG (e.symm.map_rel_iff.mpr hadj')
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM, hfin.image e, ?_, ?_⟩
  · rw [ncard_coe_edgeSet_map_iso e M, hcard, e.matchingNumber_eq]
  · exact ⟨e.symm u', e.symm v', hMadj, e.apply_symm_apply u', e.apply_symm_apply v'⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsMaximumMatchingCovered`. -/
theorem Iso.isMaximumMatchingCovered_iff (e : G ≃g H) :
    G.IsMaximumMatchingCovered ↔ H.IsMaximumMatchingCovered :=
  ⟨isMaximumMatchingCovered_of_iso e, isMaximumMatchingCovered_of_iso e.symm⟩

private lemma two_mul_ncard_coe_edgeSet_eq_card_verts [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.coe.edgeSet.ncard = Nat.card M.verts := by
  classical
  have _ : Fintype M.verts := Fintype.ofFinite _
  have hcard : M.coe.edgeSet.ncard = #M.coe.edgeFinset := by
    rw [← Set.ncard_coe_finset M.coe.edgeFinset, coe_edgeFinset]
  rw [hcard, Nat.card_eq_fintype_card, ← M.coe.sum_degrees_eq_twice_card_edges]
  trans ∑ _v : M.verts, 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    obtain ⟨w, hw, huniq⟩ := hM v.property
    convert (@SimpleGraph.degree_eq_one_iff_existsUnique_adj _ M.coe v
      (Subgraph.coeFiniteAt v)).mpr
      ⟨⟨w, M.edge_vert hw.symm⟩, hw, fun y hy ↦ Subtype.ext (huniq y.val hy)⟩
  · simp

private lemma ncard_coe_edgeSet_eq_matchingNumber_of_isPerfectMatching [Finite V]
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : M.coe.edgeSet.ncard = G.matchingNumber := by
  have hle1 : M.coe.edgeSet.ncard ≤ G.matchingNumber :=
    hM.1.ncard_coe_edgeSet_le_matchingNumber
  have hle2 : 2 * G.matchingNumber ≤ Nat.card V := G.matchingNumber_le_card_div_two
  have hcard : 2 * M.coe.edgeSet.ncard = Nat.card V := by
    rw [two_mul_ncard_coe_edgeSet_eq_card_verts hM.1, hM.2.verts_eq_univ, Nat.card_coe_set_eq,
      Set.ncard_univ]
  omega

/-- Every finite matching-covered graph is maximum-matching-covered. -/
theorem IsMatchingCovered.isMaximumMatchingCovered [Finite V] (h : G.IsMatchingCovered) :
    G.IsMaximumMatchingCovered := by
  rw [isMaximumMatchingCovered_iff]
  intro u v hadj
  obtain ⟨M, hM, hMadj⟩ := h.exists_isPerfectMatching_of_mem (G.mem_edgeSet.mpr hadj)
  exact ⟨M, hM.1, Set.toFinite _,
    ncard_coe_edgeSet_eq_matchingNumber_of_isPerfectMatching hM, Subgraph.mem_edgeSet.mp hMadj⟩

/-- A finite connected maximum-matching-covered graph admitting at least one perfect matching is
matching-covered. -/
theorem IsMaximumMatchingCovered.isMatchingCovered_of_exists_isPerfectMatching [Finite V]
    (hcov : G.IsMaximumMatchingCovered) (hconn : G.Connected)
    (hpm : ∃ M : G.Subgraph, M.IsPerfectMatching) : G.IsMatchingCovered := by
  obtain ⟨M₀, hM₀⟩ := hpm
  have hedge : G.edgeSet.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM₀) v₀
    exact ⟨s(v₀, w), G.mem_edgeSet.mpr (M₀.adj_sub hw)⟩
  rw [isMatchingCovered_iff]
  refine ⟨hconn, hedge, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hM₀card := ncard_coe_edgeSet_eq_matchingNumber_of_isPerfectMatching hM₀
    have hVcard : 2 * G.matchingNumber = Nat.card V := by
      rw [← hM₀card, two_mul_ncard_coe_edgeSet_eq_card_verts hM₀.1, hM₀.2.verts_eq_univ,
        Nat.card_coe_set_eq, Set.ncard_univ]
    obtain ⟨M, hM, -, hMcard, hMadj⟩ :=
      (isMaximumMatchingCovered_iff.mp hcov) (G.mem_edgeSet.mp he)
    have hMverts : Nat.card M.verts = Nat.card V := by
      rw [← two_mul_ncard_coe_edgeSet_eq_card_verts hM, hMcard, hVcard]
    have hspan : M.IsSpanning := by
      classical
      cases nonempty_fintype V
      have hfin : M.verts.toFinset.card = Fintype.card V := by
        simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hMverts
      have huniv : M.verts.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ hfin
      intro x
      exact Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
    exact ⟨M, ⟨hM, hspan⟩, Subgraph.mem_edgeSet.mpr hMadj⟩

end Predicates

/-! ### 2. Finite Bridge Between `Subgraph.IsMatching` and `IsMatchOn` -/

section MatchOnBridge

variable {V : Type*}

private def subgraphOfIsMatchOn [Fintype V] (G : SimpleGraph V) (m : V → Option V)
    (hm : G.IsMatchOn Finset.univ m) : G.Subgraph where
  verts := {v : V | (m v).isSome}
  Adj u v := m u = some v
  adj_sub h := (hm.1 _ _ h).2.2
  edge_vert h := by simp [h]
  symm.symm _ _ h := hm.2 _ _ h

private lemma isMatching_subgraphOfIsMatchOn [Fintype V] (G : SimpleGraph V) (m : V → Option V)
    (hm : G.IsMatchOn Finset.univ m) : (subgraphOfIsMatchOn G m hm).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨w, hw, fun y hy ↦ Option.some.inj ((Eq.symm (hy : m v = some y)).trans hw)⟩

private lemma two_mul_ncard_subgraphOfIsMatchOn [Fintype V] (G : SimpleGraph V) (m : V → Option V)
    (hm : G.IsMatchOn Finset.univ m) :
    2 * (subgraphOfIsMatchOn G m hm).coe.edgeSet.ncard = matchedOn Finset.univ m := by
  classical
  rw [two_mul_ncard_coe_edgeSet_eq_card_verts (isMatching_subgraphOfIsMatchOn G m hm),
    Nat.card_coe_set_eq, matchedOn_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [subgraphOfIsMatchOn, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]

private noncomputable def isMatchOnOfSubgraph {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) : V → Option V := by
  classical
  exact fun v ↦ if hv : v ∈ M.verts then some (hM hv).choose else none

private lemma isMatchOnOfSubgraph_eq_some_iff {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {u v : V} : isMatchOnOfSubgraph M hM u = some v ↔ M.Adj u v := by
  classical
  simp only [isMatchOnOfSubgraph]
  constructor
  · intro h
    split_ifs at h with hu
    exact (Option.some.inj h) ▸ (hM hu).choose_spec.1
  · intro hadj
    have hu : u ∈ M.verts := M.edge_vert hadj
    split_ifs
    exact congrArg some ((hM hu).unique (hM hu).choose_spec.1 hadj)

private lemma isMatchOn_isMatchOnOfSubgraph [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : G.IsMatchOn Finset.univ (isMatchOnOfSubgraph M hM) := by
  refine ⟨fun u v h ↦ ?_, fun u v h ↦ ?_⟩
  · have hadj := (isMatchOnOfSubgraph_eq_some_iff hM).mp h
    exact ⟨Finset.mem_univ u, Finset.mem_univ v, hadj.adj_sub⟩
  · exact (isMatchOnOfSubgraph_eq_some_iff hM).mpr
      ((isMatchOnOfSubgraph_eq_some_iff hM).mp h).symm

private lemma matchedOn_isMatchOnOfSubgraph [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    matchedOn Finset.univ (isMatchOnOfSubgraph M hM) = 2 * M.coe.edgeSet.ncard := by
  classical
  rw [two_mul_ncard_coe_edgeSet_eq_card_verts hM, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card', matchedOn_def]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
    Option.isSome_iff_exists, isMatchOnOfSubgraph_eq_some_iff hM]
  exact ⟨fun ⟨w, hw⟩ ↦ M.edge_vert hw, fun hv ↦ let ⟨w, hw, _⟩ := hM hv; ⟨w, hw⟩⟩

/-- On a finite vertex type, twice the matching number equals `G.maxMatchedOn Finset.univ`. -/
theorem two_mul_matchingNumber_eq_maxMatchedOn [Fintype V] (G : SimpleGraph V) :
    2 * G.matchingNumber = G.maxMatchedOn Finset.univ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, -, hcard⟩ :=
      cliqueUnion_two_isContained_iff_exists_isMatching.mp
        (cliqueUnion_two_isContained_matchingNumber G)
    have hle := matchedOn_le_maxMatchedOn (isMatchOn_isMatchOnOfSubgraph hM)
    rwa [matchedOn_isMatchOnOfSubgraph hM, hcard] at hle
  · obtain ⟨m, hm, hmmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    have hM := isMatching_subgraphOfIsMatchOn G m hm
    have hle := hM.ncard_coe_edgeSet_le_matchingNumber
    have heq := two_mul_ncard_subgraphOfIsMatchOn G m hm
    omega

/-- Finite `IsMatchOn` characterization of `SimpleGraph.IsMaximumMatchingCovered`. -/
theorem isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn [Fintype V]
    (G : SimpleGraph V) :
    G.IsMaximumMatchingCovered ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ∃ m : V → Option V,
          G.IsMatchOn Finset.univ m ∧ matchedOn Finset.univ m = G.maxMatchedOn Finset.univ ∧
            m u = some v := by
  rw [isMaximumMatchingCovered_iff]
  constructor
  · intro h u v hadj
    obtain ⟨M, hM, -, hcard, hMadj⟩ := h hadj
    refine ⟨isMatchOnOfSubgraph M hM, isMatchOn_isMatchOnOfSubgraph hM, ?_, ?_⟩
    · rw [matchedOn_isMatchOnOfSubgraph hM, hcard, two_mul_matchingNumber_eq_maxMatchedOn]
    · exact (isMatchOnOfSubgraph_eq_some_iff hM).mpr hMadj
  · intro h u v hadj
    obtain ⟨m, hm, hmmax, hmu⟩ := h hadj
    refine ⟨subgraphOfIsMatchOn G m hm, isMatching_subgraphOfIsMatchOn G m hm, Set.toFinite _,
      ?_, hmu⟩
    have heq := two_mul_ncard_subgraphOfIsMatchOn G m hm
    have hnu := two_mul_matchingNumber_eq_maxMatchedOn G
    omega

/-- The Gallai–Edmonds matching-number identity for finite graphs:
`2 * G.matchingNumber + (G.gallaiEdmondsComps Finset.univ).card =
Fintype.card V + (G.gallaiEdmondsA Finset.univ).card`. -/
theorem two_mul_matchingNumber_add_card_gallaiEdmondsComps [Fintype V] (G : SimpleGraph V) :
    2 * G.matchingNumber + (G.gallaiEdmondsComps Finset.univ).card =
      Fintype.card V + (G.gallaiEdmondsA Finset.univ).card := by
  have hge := (G.gallai_edmonds_structure Finset.univ).2
  rw [Finset.card_univ, ← two_mul_matchingNumber_eq_maxMatchedOn] at hge
  omega

end MatchOnBridge

/-! ### 3. Gallai–Edmonds Complement `C(G)` and Structural Consequences -/

section GallaiEdmondsConsequences

variable {V : Type*}

/-- The Gallai–Edmonds complement `C(G) = V \ (D(G) ∪ A(G))` of vertices matched inside `C(G)`
by every maximum matching of `G`. -/
noncomputable def gallaiEdmondsC (G : SimpleGraph V) [Fintype V] : Finset V := by
  classical
  exact Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ)

/-- Definitional characterization of `SimpleGraph.gallaiEdmondsC`. -/
theorem gallaiEdmondsC_def [DecidableEq V] (G : SimpleGraph V) [Fintype V] :
    G.gallaiEdmondsC =
      Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ) := by
  classical
  ext v
  simp [gallaiEdmondsC]

/-- Membership characterization for `SimpleGraph.gallaiEdmondsC`. -/
@[simp]
theorem mem_gallaiEdmondsC {G : SimpleGraph V} [Fintype V] {v : V} :
    v ∈ G.gallaiEdmondsC ↔
      v ∉ G.gallaiEdmondsD Finset.univ ∧ v ∉ G.gallaiEdmondsA Finset.univ := by
  classical
  simp [gallaiEdmondsC, not_or]

/-- `D(G)` and `C(G)` are disjoint. -/
theorem disjoint_gallaiEdmondsD_gallaiEdmondsC (G : SimpleGraph V) [Fintype V] :
    Disjoint (G.gallaiEdmondsD Finset.univ) G.gallaiEdmondsC :=
  Finset.disjoint_left.mpr fun _ hvD hvC ↦ (mem_gallaiEdmondsC.mp hvC).1 hvD

/-- `A(G)` and `C(G)` are disjoint. -/
theorem disjoint_gallaiEdmondsA_gallaiEdmondsC (G : SimpleGraph V) [Fintype V] :
    Disjoint (G.gallaiEdmondsA Finset.univ) G.gallaiEdmondsC :=
  Finset.disjoint_left.mpr fun _ hvA hvC ↦ (mem_gallaiEdmondsC.mp hvC).2 hvA

/-- There are no edges in `G` between `D(G)` and `C(G)`. -/
theorem not_adj_gallaiEdmondsD_gallaiEdmondsC {G : SimpleGraph V} [Fintype V] {d c : V}
    (hd : d ∈ G.gallaiEdmondsD Finset.univ) (hc : c ∈ G.gallaiEdmondsC) : ¬ G.Adj d c := by
  intro hadj
  have hmc := mem_gallaiEdmondsC.mp hc
  exact hmc.2 (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ c, hmc.1, d, hd, hadj⟩)

/-- Every maximum matching `m` of `G` on `Finset.univ` matches `C(G)` into `C(G)`, matches
`A(G)` into `D(G)`, and leaves a unique vertex per component
`K ∈ G.gallaiEdmondsComps Finset.univ` either unmatched or matched into `A(G)` while matching all
other vertices of `K` inside `K`. -/
theorem gallai_edmonds_maxMatch_structure {G : SimpleGraph V} [Fintype V] {m : V → Option V}
    (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    (∀ c ∈ G.gallaiEdmondsC, ∃ c' ∈ G.gallaiEdmondsC, m c = some c') ∧
      (∀ a ∈ G.gallaiEdmondsA Finset.univ, ∃ d ∈ G.gallaiEdmondsD Finset.univ, m a = some d) ∧
      ∀ K ∈ G.gallaiEdmondsComps Finset.univ,
        (∃! x, x ∈ K ∧ (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a)) ∧
        ∀ x ∈ K, (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a) →
          ∀ y ∈ K, y ≠ x → ∃ z ∈ K, m y = some z := by
  classical
  obtain ⟨htA, htK⟩ := G.gallai_edmonds_tightness hm hmax
  obtain ⟨hCbasic, hCclosed, _, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hc_part : ∀ c ∈ G.gallaiEdmondsC, ∃ c' ∈ G.gallaiEdmondsC, m c = some c' := by
    intro c hc
    obtain ⟨hcNotD, hcNotA⟩ := mem_gallaiEdmondsC.mp hc
    have hne_none : m c ≠ none := fun hnone ↦
      hcNotD (mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ c, m, hm, hmax, hnone⟩)
    obtain ⟨c', hcc'⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne_none)
    refine ⟨c', mem_gallaiEdmondsC.mpr ⟨?_, ?_⟩, hcc'⟩
    · intro hc'D
      exact hcNotA (mem_gallaiEdmondsA.mpr
        ⟨Finset.mem_univ c, hcNotD, c', hc'D, (hm.1 c c' hcc').2.2.symm⟩)
    · intro hc'A
      obtain ⟨d, hdD, hc'd⟩ := htA c' hc'A
      have hcd : c = d := Option.some.inj ((hm.2 c c' hcc').symm.trans hc'd)
      exact hcNotD (hcd ▸ hdD)
  refine ⟨hc_part, htA, fun K hK ↦ ?_⟩
  have hKsub : K ⊆ G.gallaiEdmondsD Finset.univ := (hCbasic K hK).2.1
  have hcond_iff : ∀ x ∈ K,
      (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a) ↔
        (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K) := fun x hxK ↦ by
    refine or_congr_right ⟨fun ⟨a, haA, hxa⟩ ↦ ⟨a, hxa, fun haK ↦ ?_⟩, fun ⟨y, hxy, hyK⟩ ↦ ?_⟩
    · exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        (hKsub haK) haA
    · have hyD : y ∉ G.gallaiEdmondsD Finset.univ := fun hyD ↦
        hyK (hCclosed K hK x hxK y hyD (hm.1 x y hxy).2.2)
      exact ⟨y, mem_gallaiEdmondsA.mpr
        ⟨Finset.mem_univ y, hyD, x, hKsub hxK, (hm.1 x y hxy).2.2⟩, hxy⟩
  obtain ⟨x₀, ⟨hx₀K, hx₀cond⟩, hx₀uniq⟩ := htK K hK
  have huniq :
      ∃! x, x ∈ K ∧ (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a) :=
    ⟨x₀, ⟨hx₀K, (hcond_iff x₀ hx₀K).mpr hx₀cond⟩,
      fun y ⟨hyK, hycond⟩ ↦ hx₀uniq y ⟨hyK, (hcond_iff y hyK).mp hycond⟩⟩
  refine ⟨huniq, fun x hxK hxcond y hyK hyx ↦ ?_⟩
  have hnot_out : ¬ (m y = none ∨ ∃ z, m y = some z ∧ z ∉ K) := fun hycond ↦ by
    have heqx := hx₀uniq x ⟨hxK, (hcond_iff x hxK).mp hxcond⟩
    have heqy := hx₀uniq y ⟨hyK, hycond⟩
    exact hyx (heqy.trans heqx.symm)
  push Not at hnot_out
  obtain ⟨z, hyz⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hnot_out.1)
  by_contra hzK
  push Not at hzK
  exact hzK z (hnot_out.2 z hyz) hyz

/-- Every connected component `K ∈ G.gallaiEdmondsComps Finset.univ` induces a factor-critical
subgraph of `G`. -/
theorem isFactorCritical_induce_of_mem_gallaiEdmondsComps {G : SimpleGraph V} [Fintype V]
    {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ) :
    (G.induce (K : Set V)).IsFactorCritical := by
  classical
  rw [isFactorCritical_iff]
  intro ⟨x, hxK⟩
  obtain ⟨hCbasic, -, -, -⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hxD : x ∈ G.gallaiEdmondsD Finset.univ := (hCbasic K hK).2.1 hxK
  obtain ⟨-, m, hm, hmax, hmx⟩ := mem_gallaiEdmondsD.mp hxD
  obtain ⟨-, -, htK⟩ := gallai_edmonds_maxMatch_structure hm hmax
  obtain ⟨-, hother⟩ := htK K hK
  let M : ((G.induce (K : Set V)).induce ({(⟨x, hxK⟩ : (K : Set V))}ᶜ :
      Set (K : Set V))).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ m u.val.val = some v.val.val
      adj_sub := fun huv ↦ (hm.1 _ _ huv).2.2
      edge_vert := fun _ ↦ Set.mem_univ _
      symm.symm := fun _ _ huv ↦ hm.2 _ _ huv }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun ⟨⟨y, hyK⟩, hyne⟩ ↦ ?_⟩
  have hyx : y ≠ x := fun h ↦ hyne (Subtype.ext h)
  obtain ⟨z, hzK, hyz⟩ := hother x hxK (Or.inl hmx) y hyK hyx
  have hzne : (⟨z, hzK⟩ : (K : Set V)) ≠ ⟨x, hxK⟩ := fun h ↦ by
    have hzx : z = x := congrArg Subtype.val h
    have hmx' : m x = some y := hzx ▸ hm.2 y z hyz
    rw [hmx] at hmx'
    cases hmx'
  refine ⟨⟨⟨z, hzK⟩, hzne⟩, hyz, fun ⟨⟨w, hwK⟩, hwne⟩ hyw ↦ ?_⟩
  exact Subtype.ext (Subtype.ext (Option.some.inj ((Eq.symm hyw).trans hyz)))

/-- For any finite simple graph `G`, `G.induce (G.gallaiEdmondsC : Set V)` admits a perfect
matching. -/
theorem exists_isPerfectMatching_induce_gallaiEdmondsC (G : SimpleGraph V) [Fintype V] :
    ∃ M : (G.induce (G.gallaiEdmondsC : Set V)).Subgraph, M.IsPerfectMatching := by
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨hc_part, -, -⟩ := gallai_edmonds_maxMatch_structure hm hmax
  let M : (G.induce (G.gallaiEdmondsC : Set V)).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ m u.val = some v.val
      adj_sub := fun huv ↦ (hm.1 _ _ huv).2.2
      edge_vert := fun _ ↦ Set.mem_univ _
      symm.symm := fun _ _ huv ↦ hm.2 _ _ huv }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨c', hc', hcc'⟩ := hc_part c hc
  exact ⟨⟨c', hc'⟩, hcc',
    fun ⟨w, hw⟩ hcw ↦ Subtype.ext (Option.some.inj ((Eq.symm hcw).trans hcc'))⟩

/-- The Gallai–Edmonds set `G.gallaiEdmondsC` has even cardinality. -/
theorem even_card_gallaiEdmondsC (G : SimpleGraph V) [Fintype V] :
    Even G.gallaiEdmondsC.card := by
  obtain ⟨M, hM⟩ := G.exists_isPerfectMatching_induce_gallaiEdmondsC
  simpa using hM.even_card

/-- Positive surplus of `A(G)`: every nonempty subset `S ⊆ G.gallaiEdmondsA Finset.univ` is
adjacent to strictly more than `S.card` components of `G.gallaiEdmondsComps Finset.univ`. -/
theorem gallaiEdmondsA_positive_surplus {G : SimpleGraph V} [Fintype V] {S : Finset V}
    (hS : S ⊆ G.gallaiEdmondsA Finset.univ) (hne : S.Nonempty) :
    S.card < (@Finset.filter (Finset V) (fun K ↦ ∃ a ∈ S, ∃ d ∈ K, G.Adj a d)
      (Classical.decPred _) (G.gallaiEdmondsComps Finset.univ)).card := by
  classical
  let CS : Finset (Finset V) :=
    (G.gallaiEdmondsComps Finset.univ).filter fun K ↦ ∃ a ∈ S, ∃ d ∈ K, G.Adj a d
  have hCS_eq :
      (@Finset.filter (Finset V) (fun K ↦ ∃ a ∈ S, ∃ d ∈ K, G.Adj a d)
        (Classical.decPred _) (G.gallaiEdmondsComps Finset.univ)) = CS := by
    ext K
    simp only [CS, Finset.mem_filter]
  rw [hCS_eq]
  obtain ⟨a₀, ha₀S⟩ := hne
  obtain ⟨-, -, d₀, hd₀D, ha₀d₀⟩ := mem_gallaiEdmondsA.mp (hS ha₀S)
  obtain ⟨hCbasic, -, -, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hd₀un : d₀ ∈ (G.gallaiEdmondsComps Finset.univ).biUnion id := hCun.symm ▸ hd₀D
  obtain ⟨K₀, hK₀comps, hd₀K₀⟩ := Finset.mem_biUnion.mp hd₀un
  have hK₀CS : K₀ ∈ CS := Finset.mem_filter.mpr ⟨hK₀comps, a₀, ha₀S, d₀, hd₀K₀, ha₀d₀.symm⟩
  obtain ⟨-, m₀, hm₀, hm₀max, hm₀d₀⟩ := mem_gallaiEdmondsD.mp hd₀D
  obtain ⟨-, htA, htK⟩ := gallai_edmonds_maxMatch_structure hm₀ hm₀max
  have hK_exists : ∀ a ∈ S, ∃ K ∈ CS, ∃ d ∈ K, m₀ a = some d := fun a haS ↦ by
    obtain ⟨d, hdD, had⟩ := htA a (hS haS)
    obtain ⟨K, hKcomps, hdK⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hdD : d ∈ _)
    exact ⟨K, Finset.mem_filter.mpr ⟨hKcomps, a, haS, d, hdK, (hm₀.1 a d had).2.2⟩, d, hdK, had⟩
  let φ : V → Finset V := fun a ↦
    if haS : a ∈ S then (hK_exists a haS).choose else ∅
  have hφ_mem : ∀ a ∈ S, φ a ∈ CS ∧ ∃ d ∈ φ a, m₀ a = some d := fun a haS ↦ by
    simpa [φ, haS] using (hK_exists a haS).choose_spec
  have hφ_inj : Set.InjOn φ (S : Set V) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    obtain ⟨hK₁CS, d₁, hd₁K₁, hm₁⟩ := hφ_mem a₁ ha₁
    obtain ⟨-, d₂, hd₂K₂, hm₂⟩ := hφ_mem a₂ ha₂
    have hK₁comps : φ a₁ ∈ G.gallaiEdmondsComps Finset.univ := (Finset.mem_filter.mp hK₁CS).1
    obtain ⟨x₀, -, hx₀uniq⟩ := (htK (φ a₁) hK₁comps).1
    have hd₁eq : d₁ = x₀ := hx₀uniq d₁ ⟨hd₁K₁, Or.inr ⟨a₁, hS ha₁, hm₀.2 a₁ d₁ hm₁⟩⟩
    have hd₂eq : d₂ = x₀ := hx₀uniq d₂ ⟨heq ▸ hd₂K₂, Or.inr ⟨a₂, hS ha₂, hm₀.2 a₂ d₂ hm₂⟩⟩
    have hm₁' : m₀ d₁ = some a₁ := hm₀.2 a₁ d₁ hm₁
    have hm₂' : m₀ d₂ = some a₂ := hm₀.2 a₂ d₂ hm₂
    rw [hd₁eq, ← hd₂eq, hm₂'] at hm₁'
    exact Option.some.inj hm₁'.symm
  have hK₀_notMem : K₀ ∉ S.image φ := fun hmem ↦ by
    obtain ⟨a, haS, hφa⟩ := Finset.mem_image.mp hmem
    obtain ⟨-, d, hdK, had⟩ := hφ_mem a haS
    obtain ⟨x₀, -, hx₀uniq⟩ := (htK K₀ hK₀comps).1
    have hdeq : d = x₀ := hx₀uniq d ⟨hφa ▸ hdK, Or.inr ⟨a, hS haS, hm₀.2 a d had⟩⟩
    have hd₀eq : d₀ = x₀ := hx₀uniq d₀ ⟨hd₀K₀, Or.inl hm₀d₀⟩
    have hmd : m₀ d = some a := hm₀.2 a d had
    rw [hdeq, ← hd₀eq, hm₀d₀] at hmd
    cases hmd
  have hsub : S.image φ ⊂ CS :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun K hK ↦ by
        obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hK
        exact (hφ_mem a haS).1,
       fun heq ↦ hK₀_notMem (heq.symm ▸ hK₀CS)⟩
  rw [← Finset.card_image_of_injOn hφ_inj]
  exact Finset.card_lt_card hsub

end GallaiEdmondsConsequences

/-! ### 4. Niu–Lian–Wang Characterization -/

section NiuLianWang

variable {V : Type*}

private lemma nonempty_gallaiEdmondsD_of_not_exists_isPerfectMatching [Fintype V]
    {G : SimpleGraph V} (hnoPM : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    (G.gallaiEdmondsD Finset.univ).Nonempty := by
  by_contra hDempty
  rw [Finset.not_nonempty_iff_eq_empty] at hDempty
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  have hunm : ∀ v : V, m v ≠ none := fun v hv ↦ by
    have hvD : v ∈ G.gallaiEdmondsD Finset.univ :=
      mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ v, m, hm, hmax, hv⟩
    simp [hDempty] at hvD
  let M := subgraphOfIsMatchOn G m hm
  exact hnoPM ⟨M, isMatching_subgraphOfIsMatchOn G m hm,
    fun v ↦ Option.isSome_iff_ne_none.mpr (hunm v)⟩

private lemma exists_adj_A_C_of_walk [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hu : u ∉ G.gallaiEdmondsC) (hv : v ∈ G.gallaiEdmondsC) :
    ∃ b ∈ G.gallaiEdmondsA Finset.univ, ∃ c ∈ G.gallaiEdmondsC, G.Adj b c := by
  induction p with
  | nil => exact absurd hv hu
  | @cons u w v hadj q ih =>
    by_cases hw : w ∈ G.gallaiEdmondsC
    · have huA : u ∈ G.gallaiEdmondsA Finset.univ := by
        by_contra huNotA
        have huD : u ∈ G.gallaiEdmondsD Finset.univ := by
          by_contra huNotD
          exact hu (mem_gallaiEdmondsC.mpr ⟨huNotD, huNotA⟩)
        exact G.not_adj_gallaiEdmondsD_gallaiEdmondsC huD hw hadj
      exact ⟨u, huA, w, hw, hadj⟩
    · exact ih hw hv

private lemma isMatchOn_factorCritical_replace_edge {G : SimpleGraph V}
    {K : Finset V} (hfc : (G.induce (K : Set V)).IsFactorCritical)
    {u v : V} (huK : u ∈ K) (hvK : v ∈ K) (hadj : G.Adj u v) :
    ∃ w ∈ K, ∃ mK : V → Option V,
      G.IsMatchOn K mK ∧ mK u = some v ∧ mK w = none ∧
        ∀ y ∈ K, y ≠ w → ∃ z ∈ K, mK y = some z := by
  classical
  let uK : (K : Set V) := ⟨u, huK⟩
  obtain ⟨τ, hτ_inv, hτ_fp, hτ_adj⟩ := hfc.exists_involution_adj uK
  have hvu : v ≠ u := (G.ne_of_adj hadj).symm
  let v' : {x : (K : Set V) // x ≠ uK} := ⟨⟨v, hvK⟩, fun h ↦ hvu (congrArg Subtype.val h)⟩
  let w' := τ v'
  let w : V := w'.val.val
  have hwK : w ∈ K := w'.val.property
  have hwu : w ≠ u := fun h ↦ w'.property (Subtype.ext h)
  have hwv : w ≠ v := fun h ↦ hτ_fp v' (Subtype.ext (Subtype.ext h))
  let mK : V → Option V := fun x ↦
    if hxu : x = u then some v
    else if hxv : x = v then some u
    else if hxw : x = w then none
    else if hx : x ∈ K then
      some (τ ⟨⟨x, hx⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩).val.val
    else none
  have hmK_im : ∀ x (hx : x ∈ K) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w),
      let z' := τ ⟨⟨x, hx⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩
      z'.val.val ∈ K ∧ z'.val.val ≠ u ∧ z'.val.val ≠ v ∧ z'.val.val ≠ w := by
    intro x hx hxu hxv hxw z'
    let x' : {y : (K : Set V) // y ≠ uK} := ⟨⟨x, hx⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩
    have hz_eq : τ x' = z' := rfl
    have hzu : z'.val.val ≠ u := fun h ↦ z'.property (Subtype.ext h)
    have hzv : z'.val.val ≠ v := fun h ↦ by
      have hx'w' : x' = w' := by
        rw [← hτ_inv x', hz_eq, show z' = v' from Subtype.ext (Subtype.ext h)]
      exact hxw (congrArg (fun t ↦ t.val.val) hx'w')
    have hzw : z'.val.val ≠ w := fun h ↦ by
      have hx'v' : x' = v' := by
        rw [← hτ_inv x', hz_eq, show z' = w' from Subtype.ext (Subtype.ext h), hτ_inv v']
      exact hxv (congrArg (fun t ↦ t.val.val) hx'v')
    exact ⟨z'.val.property, hzu, hzv, hzw⟩
  have hmK_match : G.IsMatchOn K mK := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only [mK] at hxy
      split_ifs at hxy with hxu hxv hxw hxK
      · cases hxy; exact ⟨hxu ▸ huK, hvK, hxu ▸ hadj⟩
      · cases hxy; exact ⟨hxv ▸ hvK, huK, hxv ▸ hadj.symm⟩
      · cases hxy
        let x' : {t : (K : Set V) // t ≠ uK} := ⟨⟨x, hxK⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩
        exact ⟨hxK, (τ x').val.property, hτ_adj x'⟩
    · dsimp only [mK] at hxy
      split_ifs at hxy with hxu hxv hxw hxK
      · cases hxy; simp [mK, hxu, hvu]
      · cases hxy; simp [mK, hxv]
      · cases hxy
        obtain ⟨hyK, hyu, hyv, hyw⟩ := hmK_im x hxK hxu hxv hxw
        simp only [mK, hyu, hyv, hyw, hyK, ↓reduceDIte]
        exact congrArg (fun t ↦ some t.val.val)
          (hτ_inv ⟨⟨x, hxK⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩)
  refine ⟨w, hwK, mK, hmK_match, by simp [mK], by simp [mK, hwu, hwv], fun y hyK hyw ↦ ?_⟩
  by_cases hyu : y = u
  · subst hyu; exact ⟨v, hvK, by simp [mK]⟩
  · by_cases hyv : y = v
    · subst hyv; exact ⟨u, huK, by simp [mK, hvu]⟩
    · obtain ⟨hzK, -, -, -⟩ := hmK_im y hyK hyu hyv hyw
      exact ⟨_, hzK, by simp [mK, hyu, hyv, hyw, hyK]⟩

private lemma exists_maxMatch_adj_inside_D [Fintype V] {G : SimpleGraph V}
    {u v : V} (huD : u ∈ G.gallaiEdmondsD Finset.univ)
    (hvD : v ∈ G.gallaiEdmondsD Finset.univ) (hadj : G.Adj u v) :
    ∃ m : V → Option V,
      G.IsMatchOn Finset.univ m ∧ matchedOn Finset.univ m = G.maxMatchedOn Finset.univ ∧
        m u = some v := by
  classical
  obtain ⟨hCbasic, hCclosed, -, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  obtain ⟨K, hKcomps, huK⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ huD : u ∈ _)
  have huK : u ∈ K := huK
  have hvK : v ∈ K := hCclosed K hKcomps u huK v hvD hadj
  obtain ⟨w, hwK, mK, hmK, hmKu, hmKw, hmKother⟩ :=
    isMatchOn_factorCritical_replace_edge
      (G.isFactorCritical_induce_of_mem_gallaiEdmondsComps hKcomps) huK hvK hadj
  have hwD : w ∈ G.gallaiEdmondsD Finset.univ := (hCbasic K hKcomps).2.1 hwK
  obtain ⟨-, m, hm, hmax, hmw⟩ := mem_gallaiEdmondsD.mp hwD
  obtain ⟨-, -, htK⟩ := gallai_edmonds_maxMatch_structure hm hmax
  obtain ⟨x₀, -, hx₀uniq⟩ := (htK K hKcomps).1
  have hw_eq_x₀ : w = x₀ := hx₀uniq w ⟨hwK, Or.inl hmw⟩
  have hm_out : ∀ x ∈ K, ∀ y, m x = some y → y ∈ K := fun x hxK y hxy ↦ by
    by_contra hyK
    have hx_out : x ∈ K ∧ (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a) :=
      ⟨hxK, Or.inr ⟨y, mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ y, fun hyD ↦
        hyK (hCclosed K hKcomps x hxK y hyD (hm.1 x y hxy).2.2), x,
        (hCbasic K hKcomps).2.1 hxK, (hm.1 x y hxy).2.2⟩, hxy⟩⟩
    have hx_eq : x = w := (hx₀uniq x hx_out).trans hw_eq_x₀.symm
    rw [hx_eq, hmw] at hxy
    cases hxy
  let m' : V → Option V := fun x ↦ if x ∈ K then mK x else m x
  have hm' : G.IsMatchOn Finset.univ m' := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases hxK : x ∈ K
      · simp only [m', hxK, ↓reduceIte] at hxy
        exact ⟨Finset.mem_univ x, Finset.mem_univ y, (hmK.1 x y hxy).2.2⟩
      · simp only [m', hxK, ↓reduceIte] at hxy
        exact hm.1 x y hxy
    · by_cases hxK : x ∈ K
      · simp only [m', hxK, ↓reduceIte] at hxy
        simp only [m', (hmK.1 x y hxy).2.1, ↓reduceIte, hmK.2 x y hxy]
      · simp only [m', hxK, ↓reduceIte] at hxy
        have hyK : y ∉ K := fun hyK ↦ hxK (hm_out y hyK x (hm.2 x y hxy))
        simp only [m', hyK, ↓reduceIte, hm.2 x y hxy]
  have hm'max : matchedOn Finset.univ m' = matchedOn Finset.univ m := by
    rw [matchedOn_def, matchedOn_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxK : x ∈ K
    · by_cases hxw : x = w
      · subst hxw; simp [m', hxK, hmKw, hmw]
      · obtain ⟨z, -, hxz⟩ := hmKother x hxK hxw
        obtain ⟨z', -, hxz'⟩ := (htK K hKcomps).2 w hwK (Or.inl hmw) x hxK hxw
        simp [m', hxK, hxz, hxz']
    · simp [m', hxK]
  exact ⟨m', hm', hm'max.trans hmax, by simp [m', huK, hmKu]⟩

private lemma exists_maxMatch_adj_A_D [Fintype V] {G : SimpleGraph V}
    {a d : V} (haA : a ∈ G.gallaiEdmondsA Finset.univ)
    (hdD : d ∈ G.gallaiEdmondsD Finset.univ) (hadj : G.Adj a d) :
    ∃ m : V → Option V,
      G.IsMatchOn Finset.univ m ∧ matchedOn Finset.univ m = G.maxMatchedOn Finset.univ ∧
        m a = some d := by
  classical
  obtain ⟨-, m, hm, hmax, hmd⟩ := mem_gallaiEdmondsD.mp hdD
  obtain ⟨-, htA, -⟩ := gallai_edmonds_maxMatch_structure hm hmax
  obtain ⟨d', -, hmad'⟩ := htA a haA
  have hdd' : d ≠ d' := fun h ↦ by
    have hmd' : m d' = some a := hm.2 a d' hmad'
    rw [← h, hmd] at hmd'
    cases hmd'
  have had' : a ≠ d' := G.ne_of_adj (hm.1 a d' hmad').2.2
  have had : a ≠ d := G.ne_of_adj hadj
  let m' : V → Option V := fun x ↦
    if x = a then some d else if x = d then some a else if x = d' then none else m x
  have hm' : G.IsMatchOn Finset.univ m' := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only [m'] at hxy
      split_ifs at hxy with hxa hxd hxd'
      · cases hxy; exact ⟨Finset.mem_univ _, Finset.mem_univ _, hxa ▸ hadj⟩
      · cases hxy; exact ⟨Finset.mem_univ _, Finset.mem_univ _, hxd ▸ hadj.symm⟩
      · exact hm.1 x y hxy
    · dsimp only [m'] at hxy
      split_ifs at hxy with hxa hxd hxd'
      · cases hxy; simp [m', hxa, had.symm]
      · cases hxy; simp [m', hxd]
      · have hya : y ≠ a := fun h ↦ by
          have hmy : m y = some x := hm.2 x y hxy
          rw [h, hmad'] at hmy
          exact hxd' (Option.some.inj hmy).symm
        have hyd : y ≠ d := fun h ↦ by
          have hmy : m y = some x := hm.2 x y hxy
          rw [h, hmd] at hmy
          cases hmy
        have hyd' : y ≠ d' := fun h ↦ by
          have hmy : m y = some x := hm.2 x y hxy
          rw [h, hm.2 a d' hmad'] at hmy
          exact hxa (Option.some.inj hmy).symm
        simp [m', hya, hyd, hyd', hm.2 x y hxy]
  have hm'max : matchedOn Finset.univ m' = matchedOn Finset.univ m := by
    have hset :
        insert d' (Finset.univ.filter fun x ↦ (m' x).isSome) =
          insert d (Finset.univ.filter fun x ↦ (m x).isSome) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxa : x = a
      · subst hxa; simp [m', hmad']
      · by_cases hxd : x = d
        · subst hxd; simp [m', hxa, hdd']
        · by_cases hxd' : x = d'
          · rw [hxd']; simp [m', had'.symm, hdd'.symm, hm.2 a d' hmad']
          · simp [m', hxa, hxd, hxd']
    have hd'_not : d' ∉ Finset.univ.filter fun x ↦ (m' x).isSome := by
      simp [m', had'.symm, hdd'.symm]
    have hd_not : d ∉ Finset.univ.filter fun x ↦ (m x).isSome := by
      simp [hmd]
    have hcard := congrArg Finset.card hset
    rw [Finset.card_insert_of_notMem hd'_not, Finset.card_insert_of_notMem hd_not] at hcard
    rw [matchedOn_def, matchedOn_def]
    omega
  exact ⟨m', hm', hm'max.trans hmax, by simp [m']⟩

/-- **Niu–Lian–Wang characterization**: a finite connected graph `G` with no perfect matching is
maximum-matching-covered if and only if its Gallai–Edmonds complement `C(G)` is empty and
`A(G)` is an independent set. -/
theorem Connected.isMaximumMatchingCovered_iff_gallaiEdmondsC_empty_and_isIndepSet_A
    [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hnoPM : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    G.IsMaximumMatchingCovered ↔
      G.gallaiEdmondsC = ∅ ∧ G.IsIndepSet (G.gallaiEdmondsA Finset.univ : Set V) := by
  rw [isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn]
  constructor
  · intro hcov
    refine ⟨?_, ?_⟩
    · by_contra hCne
      obtain ⟨c, hc⟩ := Finset.ne_empty_iff_nonempty.mp hCne
      obtain ⟨d, hd⟩ := nonempty_gallaiEdmondsD_of_not_exists_isPerfectMatching hnoPM
      obtain ⟨p⟩ := hG.preconnected d c
      have hdNotC : d ∉ G.gallaiEdmondsC :=
        Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsC) hd
      obtain ⟨b, hbA, c', hc'C, hadj⟩ := exists_adj_A_C_of_walk p hdNotC hc
      obtain ⟨m, hm, hmax, hmb⟩ := hcov hadj
      obtain ⟨d', hd'D, hmbd'⟩ := (gallai_edmonds_maxMatch_structure hm hmax).2.1 b hbA
      have hc'd' : c' = d' := Option.some.inj (hmb.symm.trans hmbd')
      exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsC)
        (hc'd' ▸ hd'D) hc'C
    · intro a ha b hb _ hadj
      obtain ⟨m, hm, hmax, hma⟩ := hcov hadj
      obtain ⟨d, hdD, hmad⟩ := (gallai_edmonds_maxMatch_structure hm hmax).2.1 a ha
      have hbd : b = d := Option.some.inj (hma.symm.trans hmad)
      exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        (hbd ▸ hdD) hb
  · rintro ⟨hCempty, hAindep⟩ u v hadj
    have hu_DA : u ∈ G.gallaiEdmondsD Finset.univ ∨ u ∈ G.gallaiEdmondsA Finset.univ := by
      by_contra hneither
      push Not at hneither
      have huC : u ∈ G.gallaiEdmondsC := mem_gallaiEdmondsC.mpr hneither
      simp [hCempty] at huC
    have hv_DA : v ∈ G.gallaiEdmondsD Finset.univ ∨ v ∈ G.gallaiEdmondsA Finset.univ := by
      by_contra hneither
      push Not at hneither
      have hvC : v ∈ G.gallaiEdmondsC := mem_gallaiEdmondsC.mpr hneither
      simp [hCempty] at hvC
    rcases hu_DA with huD | huA <;> rcases hv_DA with hvD | hvA
    · exact exists_maxMatch_adj_inside_D huD hvD hadj
    · obtain ⟨m, hm, hmax, hmv⟩ := exists_maxMatch_adj_A_D hvA huD hadj.symm
      exact ⟨m, hm, hmax, hm.2 v u hmv⟩
    · exact exists_maxMatch_adj_A_D huA hvD hadj
    · exact absurd hadj (hAindep huA hvA (G.ne_of_adj hadj))

end NiuLianWang

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma fin3_isMatchOn {G : SimpleGraph (Fin 3)} {m : Fin 3 → Option (Fin 3)}
    (h1 : ∀ u v : Fin 3, m u = some v → G.Adj u v)
    (h2 : ∀ u v : Fin 3, m u = some v → m v = some u) :
    G.IsMatchOn Finset.univ m :=
  ⟨fun u v huv ↦ ⟨Finset.mem_univ u, Finset.mem_univ v, h1 u v huv⟩, h2⟩

private def fin3PairMatch (a b : Fin 3) : Fin 3 → Option (Fin 3) :=
  fun x ↦ if x = a then some b else if x = b then some a else none

/-- Positive `[Nontrivial]` witness: the 3-vertex path `P_3 = pathGraph 3` is
maximum-matching-covered (`ν(P_3) = 1`, and each of its two edges forms a maximum matching). -/
theorem isMaximumMatchingCovered_pathGraph_three :
    (pathGraph 3).IsMaximumMatchingCovered := by
  rw [isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn]
  have hm01 : (pathGraph 3).IsMatchOn Finset.univ (fin3PairMatch 0 1) :=
    fin3_isMatchOn
      (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all [fin3PairMatch, pathGraph_adj])
      (by decide)
  have hm12 : (pathGraph 3).IsMatchOn Finset.univ (fin3PairMatch 1 2) :=
    fin3_isMatchOn
      (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all [fin3PairMatch, pathGraph_adj])
      (by decide)
  have hmax : (pathGraph 3).maxMatchedOn Finset.univ = 2 := by
    have hle := (pathGraph 3).maxMatchedOn_le_card Finset.univ
    have hge : 2 ≤ (pathGraph 3).maxMatchedOn Finset.univ :=
      (by decide : matchedOn Finset.univ (fin3PairMatch 0 1) = 2) ▸
        matchedOn_le_maxMatchedOn hm01
    obtain ⟨r, hr⟩ := (pathGraph 3).even_maxMatchedOn Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  intro u v hadj
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd hadj (by decide)
    | exact ⟨fin3PairMatch 0 1, hm01, by rw [hmax]; decide, rfl⟩
    | exact ⟨fin3PairMatch 1 2, hm12, by rw [hmax]; decide, rfl⟩

/-- Negative `[Nontrivial]` witness: `K_2 ∨ 3 K_1` on `Fin 2 ⊕ Fin 3` has `C = ∅` while
`A = Fin 2` is not independent, and the edge inside `K_2` extends to no maximum matching of
size `2`. -/
theorem not_isMaximumMatchingCovered_join_top_fin2_bot_fin3 :
    ¬ ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))).IsMaximumMatchingCovered := by
  set G := (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))
  rw [isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn]
  intro hcov
  let m₂ : (Fin 2 ⊕ Fin 3) → Option (Fin 2 ⊕ Fin 3) := fun x ↦
    match x with
    | Sum.inl 0 => some (Sum.inr 0)
    | Sum.inl 1 => some (Sum.inr 1)
    | Sum.inr 0 => some (Sum.inl 0)
    | Sum.inr 1 => some (Sum.inl 1)
    | Sum.inr 2 => none
  have hm₂ : G.IsMatchOn Finset.univ m₂ := by
    refine ⟨fun u v h ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun u v h ↦ ?_⟩
    · rcases u with u | u
      · fin_cases u <;> (dsimp only [m₂] at h; cases h; exact join_adj_inl_inr _ _)
      · fin_cases u
        · dsimp only [m₂] at h; cases h; exact join_adj_inr_inl _ _
        · dsimp only [m₂] at h; cases h; exact join_adj_inr_inl _ _
        · dsimp only [m₂] at h; cases h
    · rcases u with u | u
      · fin_cases u <;> (dsimp only [m₂] at h; cases h; rfl)
      · fin_cases u
        · dsimp only [m₂] at h; cases h; rfl
        · dsimp only [m₂] at h; cases h; rfl
        · dsimp only [m₂] at h; cases h
  have hmax_ge : 4 ≤ G.maxMatchedOn Finset.univ := by
    have h4 : matchedOn Finset.univ m₂ = 4 := by decide
    exact h4 ▸ matchedOn_le_maxMatchedOn hm₂
  have hadj01 : G.Adj (Sum.inl 0) (Sum.inl 1) := by simp [G]
  obtain ⟨m, hm, hmax, hm0⟩ := hcov hadj01
  have hm1 : m (Sum.inl 1) = some (Sum.inl 0) := hm.2 _ _ hm0
  have hmr : ∀ j : Fin 3, m (Sum.inr j) = none := fun j ↦ by
    by_contra hne
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
    have hadj := (hm.1 _ _ hy).2.2
    rcases y with y | y
    · fin_cases y
      · have hmy := hm.2 _ _ hy; simp [hm0] at hmy
      · have hmy := hm.2 _ _ hy; simp [hm1] at hmy
    · simp [G] at hadj
  have hsub :
      (Finset.univ.filter fun x : Fin 2 ⊕ Fin 3 ↦ (m x).isSome) ⊆
        ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)) := fun x hx ↦ by
    rcases x with x | x
    · fin_cases x <;> simp
    · have hxs := (Finset.mem_filter.mp hx).2
      rw [hmr x] at hxs
      simp at hxs
  have hle2 : matchedOn Finset.univ m ≤ 2 := by
    rw [matchedOn_def]
    exact (Finset.card_le_card hsub).trans (by decide)
  omega

end Witnesses

end SimpleGraph
