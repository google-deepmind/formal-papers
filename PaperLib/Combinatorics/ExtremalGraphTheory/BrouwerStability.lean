module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike

import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching
import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brouwer's Multipartite Turán Stability Theorem and Extremal Tools

This module establishes four foundational tools of extremal graph theory on canonical `Mathlib` and
`PaperLib` carriers:

1. **Complete multipartite graphs on disjoint vertex sets and the folklore `K_r`-free missing-edge
   lemma (`SimpleGraph.completeMultipartiteOn`)**:
   explicit complete `r`-partite graph on `U : Fin r → Finset V`, its edge formula and Turán bound,
   and the double-counting lower bound showing that any subgraph with a `K_r`-free transversal
   system `S i ⊆ U i` misses at least `min_{i ≠ j} |S i| * |S j|` crossing edges.
2. **Chvátal–Hanson / Korándi matching lemma
   (`exists_hasMatchingOfSize_of_card_edgeFinset_gt`)**:
   every finite graph of max degree `≤ Δ` with `> (k - 1) * Δ` edges and `2 * k - 1 ≤ Δ`
   contains a `k`-matching, deduced via the Gallai–Edmonds structure theorem.
3. **Andrásfai–Erdős–Sós real-threshold wrappers**:
   both global (`colorable_of_cliqueFree_minDegree_gt_real`) and induced-subgraph
   (`colorable_induce_of_cliqueFree_degreeIn_gt_real`) forms of the `(3r - 4) / (3r - 1)` threshold.
4. **Brouwer's `r`-partite Turán stability theorem
   (`card_edgeFinset_add_div_le_turanNumber_add_one`,
   `colorable_of_cliqueFree_of_turanNumber_sub_div_le`)**:
   every non-`r`-colorable `K_{r+1}`-free graph on `n` vertices (`r ≥ 2`) satisfies
   `e(G) + ⌊n / r⌋ ≤ t_r(n) + 1`, equivalently every `K_{r+1}`-free graph with at least
   `t_r(n) - ⌊n / r⌋ + 2` edges is `r`-colorable, with `C₅` sharpness witness.

## Main declarations

- `SimpleGraph.completeMultipartiteOn`, `SimpleGraph.completeMultipartiteOn_adj`,
  `SimpleGraph.two_mul_card_edgeFinset_completeMultipartiteOn`,
  `SimpleGraph.card_edgeFinset_completeMultipartiteOn_le_turanNumber`,
  `SimpleGraph.card_edgeFinset_add_sdiff_completeMultipartiteOn`.
- `SimpleGraph.card_sdiff_completeMultipartiteOn_ge`,
  `SimpleGraph.card_sdiff_completeMultipartiteOn_ge_of_cliqueFree`.
- `SimpleGraph.exists_hasMatchingOfSize_of_card_edgeFinset_gt`,
  `SimpleGraph.exists_matching_finset_of_card_edgeFinset_gt`.
- `SimpleGraph.colorable_of_cliqueFree_minDegree_gt_real`,
  `SimpleGraph.colorable_induce_of_cliqueFree_degreeIn_gt_real`.
- `SimpleGraph.card_edgeFinset_add_div_le_turanNumber_add_one`,
  `SimpleGraph.colorable_of_cliqueFree_of_turanNumber_sub_div_le`,
  `SimpleGraph.colorable_of_cliqueFree_of_turanNumber_sub_real_le`.

## References

* Dániel Korándi, Alexander Roberts, Alex Scott, *Exact stability for Tur\'an's Theorem*,
  arXiv:2004.10685 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Complete Multipartite Graphs on Disjoint Finsets & Folklore Missing-Edge Lemma -/

section Folklore

variable {V : Type*}

/-- Complete `r`-partite graph on `V` induced across a family of vertex subsets
`U : Fin r → Finset V`: two distinct vertices are adjacent iff they belong to `U i` and `U j` for
some `i ≠ j`. -/
def completeMultipartiteOn {r : ℕ} (U : Fin r → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i j : Fin r, i ≠ j ∧ u ∈ U i ∧ v ∈ U j
  symm := ⟨fun _ _ ⟨hne, i, j, hij, hu, hv⟩ ↦ ⟨hne.symm, j, i, hij.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
theorem completeMultipartiteOn_adj {r : ℕ} {U : Fin r → Finset V} {u v : V} :
    (completeMultipartiteOn U).Adj u v ↔ u ≠ v ∧ ∃ i j : Fin r, i ≠ j ∧ u ∈ U i ∧ v ∈ U j :=
  Iff.rfl

/-- Decidability instance for adjacency in `completeMultipartiteOn U`. -/
instance instDecidableRelCompleteMultipartiteOnAdj [DecidableEq V] {r : ℕ}
    (U : Fin r → Finset V) : DecidableRel (completeMultipartiteOn U).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ i j : Fin r, i ≠ j ∧ u ∈ U i ∧ v ∈ U j))

/-- Simplified adjacency characterization for `completeMultipartiteOn U` on disjoint `U`. -/
theorem completeMultipartiteOn_adj_of_pairwise_disjoint {r : ℕ} {U : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) {u v : V} :
    (completeMultipartiteOn U).Adj u v ↔ ∃ i j : Fin r, i ≠ j ∧ u ∈ U i ∧ v ∈ U j := by
  refine ⟨And.right, fun ⟨i, j, hij, hu, hv⟩ ↦ ⟨fun heq ↦ ?_, i, j, hij, hu, hv⟩⟩
  exact Finset.disjoint_left.mp (hdisj hij) hu (heq ▸ hv)

/-- Double-counting edge formula for `completeMultipartiteOn U` on pairwise disjoint `U`. -/
theorem two_mul_card_edgeFinset_completeMultipartiteOn [Fintype V] [DecidableEq V]
    {r : ℕ} {U : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) :
    2 * (completeMultipartiteOn U).edgeFinset.card =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then (U i).card * (U j).card else 0 := by
  rw [← (completeMultipartiteOn U).sum_degrees_eq_twice_card_edges]
  have hpart : ∀ i : Fin r,
      ∑ u ∈ U i, (completeMultipartiteOn U).degree u =
        ∑ j : Fin r, if i ≠ j then (U i).card * (U j).card else 0 := fun i ↦ by
    have hdeg : ∀ u ∈ U i,
        (completeMultipartiteOn U).degree u =
          ∑ j : Fin r, if i ≠ j then (U j).card else 0 := fun u hu ↦ by
      rw [← (completeMultipartiteOn U).card_neighborFinset_eq_degree, neighborFinset_eq_filter,
        Finset.card_filter]
      have hsub : (Finset.univ.filter fun v ↦ (completeMultipartiteOn U).Adj u v) =
          (Finset.univ.filter fun j : Fin r ↦ i ≠ j).biUnion U := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          completeMultipartiteOn_adj_of_pairwise_disjoint hdisj]
        constructor
        · rintro ⟨i', j', hij', hu', hv'⟩
          have hii' : i = i' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hu hu'
          subst hii'
          exact ⟨j', hij', hv'⟩
        · rintro ⟨j, hij, hv⟩
          exact ⟨i, j, hij, hu, hv⟩
      rw [← Finset.card_filter, hsub, Finset.card_biUnion]
      · simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      · exact fun j₁ _ j₂ _ hj ↦ hdisj hj
    rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hzero : ∀ u ∈ (Finset.univ \ (Finset.univ : Finset (Fin r)).biUnion U),
      (completeMultipartiteOn U).degree u = 0 := fun u hu ↦ by
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hu
    push Not at hu
    rw [← (completeMultipartiteOn U).card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_neighborFinset, completeMultipartiteOn_adj_of_pairwise_disjoint hdisj] at hv
    obtain ⟨i, _, _, hui, _⟩ := hv
    exact hu.2 i (Finset.mem_univ i) hui
  have huniv :
      (Finset.univ : Finset V) =
        (Finset.univ : Finset (Fin r)).biUnion U ∪
          (Finset.univ \ (Finset.univ : Finset (Fin r)).biUnion U) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  rw [huniv, Finset.sum_union Finset.disjoint_sdiff,
    Finset.sum_eq_zero hzero, add_zero, Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  exact Finset.sum_congr rfl fun i _ ↦ hpart i

/-- `completeMultipartiteOn U` is `r`-colorable whenever `U` are pairwise disjoint and `r > 0`. -/
theorem colorable_completeMultipartiteOn {r : ℕ} (hr : 0 < r)
    {U : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) :
    (completeMultipartiteOn U).Colorable r := by
  classical
  let c : V → Fin r := fun v ↦
    if h : ∃ i : Fin r, v ∈ U i then Classical.choose h else ⟨0, hr⟩
  refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
  rw [completeMultipartiteOn_adj_of_pairwise_disjoint hdisj] at huv
  obtain ⟨i, j, hij, hu, hv⟩ := huv
  have huex : ∃ i' : Fin r, u ∈ U i' := ⟨i, hu⟩
  have hvex : ∃ j' : Fin r, v ∈ U j' := ⟨j, hv⟩
  have hci : c u = i := by
    simp only [c, huex, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec huex) hu
  have hcj : c v = j := by
    simp only [c, hvex, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hvex) hv
  rw [hci, hcj]
  exact hij

/-- Turán upper bound for `completeMultipartiteOn U` when `U` are pairwise disjoint. -/
theorem card_edgeFinset_completeMultipartiteOn_le_turanNumber [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 0 < r) {U : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) :
    (completeMultipartiteOn U).edgeFinset.card ≤
      turanNumber (Fintype.card V) r :=
  ((colorable_completeMultipartiteOn hr hdisj).cliqueFree
    (Nat.lt_succ_self r)).card_edgeFinset_le

/-- Edge-decomposition identity on a partition `U : Fin r → Finset V` of `V`:
edges of `G` plus missing crossing edges equals edges of `completeMultipartiteOn U` plus
edges of `G` induced inside the parts `U i`. -/
theorem card_edgeFinset_add_sdiff_completeMultipartiteOn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {U : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hcov : (Finset.univ : Finset (Fin r)).biUnion U = Finset.univ) :
    G.edgeFinset.card + ((completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card =
      (completeMultipartiteOn U).edgeFinset.card +
        ∑ i : Fin r, (G.induce (U i : Set V)).edgeFinset.card := by
  classical
  let K := completeMultipartiteOn U
  let crossG := G.edgeFinset ∩ K.edgeFinset
  let intG := G.edgeFinset \ K.edgeFinset
  have hsplitG : G.edgeFinset.card = crossG.card + intG.card :=
    (Finset.card_inter_add_card_sdiff G.edgeFinset K.edgeFinset).symm
  have hsplitK : crossG.card + (K.edgeFinset \ G.edgeFinset).card = K.edgeFinset.card := by
    dsimp only [crossG]
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff K.edgeFinset G.edgeFinset
  have hint : intG.card = ∑ i : Fin r, (G.induce (U i : Set V)).edgeFinset.card := by
    let emb : ∀ i : Fin r, Sym2 (U i : Set V) ↪ Sym2 V := fun _ ↦
      ⟨Sym2.map Subtype.val, fun e₁ e₂ h ↦ by
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]⟩
    have hdisjE :
        Pairwise fun i j : Fin r ↦ Disjoint
          ((G.induce (U i : Set V)).edgeFinset.map (emb i))
          ((G.induce (U j : Set V)).edgeFinset.map (emb j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_map] at he1 he2
      obtain ⟨e1, _, rfl⟩ := he1
      obtain ⟨e2, _, heq⟩ := he2
      induction e1 using Sym2.ind with | _ u1 v1 =>
      induction e2 using Sym2.ind with | _ u2 v2 =>
      change Sym2.map Subtype.val s(u2, v2) = Sym2.map Subtype.val s(u1, v1) at heq
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact Finset.disjoint_left.mp (hdisj hij) u1.property (hu ▸ u2.property)
      · exact Finset.disjoint_left.mp (hdisj hij) u1.property (hv ▸ v2.property)
    have hunion :
        intG =
          (Finset.univ : Finset (Fin r)).biUnion (fun i ↦
            (G.induce (U i : Set V)).edgeFinset.map (emb i)) := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      dsimp only [intG]
      rw [Finset.mem_sdiff, G.mem_edgeFinset, K.mem_edgeFinset, G.mem_edgeSet, K.mem_edgeSet]
      dsimp only [K]
      rw [completeMultipartiteOn_adj_of_pairwise_disjoint hdisj, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨huv, hnot⟩
        push Not at hnot
        have hu : u ∈ (Finset.univ : Finset (Fin r)).biUnion U := hcov ▸ Finset.mem_univ u
        have hv : v ∈ (Finset.univ : Finset (Fin r)).biUnion U := hcov ▸ Finset.mem_univ v
        rw [Finset.mem_biUnion] at hu hv
        obtain ⟨i, _, hui⟩ := hu
        obtain ⟨j, _, hvj⟩ := hv
        have hij : i = j := by
          by_contra hne
          exact hnot i j hne hui hvj
        subst hij
        exact ⟨i, s(⟨u, hui⟩, ⟨v, hvj⟩), (G.induce (U i : Set V)).mem_edgeFinset.mpr huv, rfl⟩
      · rintro ⟨i, e', he', heq⟩
        induction e' using Sym2.ind with | _ u' v' =>
        rw [(G.induce (U i : Set V)).mem_edgeFinset] at he'
        change Sym2.map Subtype.val s(u', v') = s(u, v) at heq
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨he', ?_⟩
          rintro ⟨i', j', hij', hui', hvj'⟩
          have hii' : i = i' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) u'.property hui'
          have hij'2 : i = j' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) v'.property hvj'
          exact hij' (hii'.symm.trans hij'2)
        · refine ⟨he'.symm, ?_⟩
          rintro ⟨i', j', hij', hvi', huj'⟩
          have hii' : i = i' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) v'.property hvi'
          have hij'2 : i = j' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) u'.property huj'
          exact hij' (hii'.symm.trans hij'2)
    rw [hunion, Finset.card_biUnion (fun i _ j _ hij ↦ hdisjE hij)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
  dsimp only [K, crossG, intG] at hsplitG hsplitK hint
  omega

/-- **Folklore multipartite missing-edge lemma (transversal form).** If `r ≥ 2`, `U` are
pairwise disjoint, `S i ⊆ U i`, `G` has no transversal `r`-clique across `S`, and
`m ≤ (S i).card * (S j).card` for all `i ≠ j`, then `G` misses at least `m` edges of
`completeMultipartiteOn U`. -/
theorem card_sdiff_completeMultipartiteOn_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m : ℕ} (hr : 2 ≤ r)
    {U S : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsub : ∀ i, S i ⊆ U i)
    (hnoclique : ¬ ∃ f : Fin r → V, (∀ i, f i ∈ S i) ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (hm : ∀ i j : Fin r, i ≠ j → m ≤ (S i).card * (S j).card) :
    m ≤ ((completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card := by
  classical
  let M := (completeMultipartiteOn U).edgeFinset \ G.edgeFinset
  by_cases hzero : ∃ k : Fin r, (S k).card = 0
  · obtain ⟨k, hk⟩ := hzero
    let j : Fin r := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hkj : k ≠ j := by
      intro heq
      by_cases h0 : k.val = 0 <;> simp [j, h0, Fin.ext_iff] at heq
    have hm0 := hm k j hkj
    rw [hk, zero_mul] at hm0
    omega
  push Not at hzero
  let T := ∀ i : Fin r, {v : V // v ∈ S i}
  have hPpos : 0 < Fintype.card T := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos fun i _ ↦ by
      rw [Fintype.card_coe]
      exact Nat.pos_of_ne_zero (hzero i)
  have hpair : ∀ t : T, ∃ i j : Fin r, i ≠ j ∧ ¬ G.Adj (t i).val (t j).val := by
    intro t
    by_contra hcon
    push Not at hcon
    exact hnoclique ⟨fun i ↦ (t i).val, fun i ↦ (t i).property, hcon⟩
  let pickI : T → Fin r := fun t ↦ Classical.choose (hpair t)
  let pickJ : T → Fin r := fun t ↦ Classical.choose (Classical.choose_spec (hpair t))
  have hpick_ne : ∀ t : T, pickI t ≠ pickJ t := fun t ↦
    (Classical.choose_spec (Classical.choose_spec (hpair t))).1
  have hpick_nadj : ∀ t : T, ¬ G.Adj (t (pickI t)).val (t (pickJ t)).val := fun t ↦
    (Classical.choose_spec (Classical.choose_spec (hpair t))).2
  let φ : T → Sym2 V := fun t ↦ s((t (pickI t)).val, (t (pickJ t)).val)
  have hmemM : ∀ t ∈ (Finset.univ : Finset T), φ t ∈ M := by
    intro t _
    rw [Finset.mem_sdiff, (completeMultipartiteOn U).mem_edgeFinset, G.mem_edgeFinset]
    change (completeMultipartiteOn U).Adj (t (pickI t)).val (t (pickJ t)).val ∧
      ¬ G.Adj (t (pickI t)).val (t (pickJ t)).val
    rw [completeMultipartiteOn_adj_of_pairwise_disjoint hdisj]
    exact ⟨⟨pickI t, pickJ t, hpick_ne t, hsub _ (t (pickI t)).property, hsub _ (t
        (pickJ t)).property⟩,
      hpick_nadj t⟩
  have hfib_sum : Fintype.card T = ∑ e ∈ M, (Finset.univ.filter fun t : T ↦ φ t = e).card := by
    simpa [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise hmemM
  have hfib_le : ∀ e ∈ M, m * (Finset.univ.filter fun t : T ↦ φ t = e).card ≤ Fintype.card T := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_sdiff, (completeMultipartiteOn U).mem_edgeFinset, G.mem_edgeFinset] at he
    change (completeMultipartiteOn U).Adj u v ∧ ¬ G.Adj u v at he
    rw [completeMultipartiteOn_adj_of_pairwise_disjoint hdisj] at he
    obtain ⟨⟨i₀, j₀, hij₀, hu, hv⟩, _⟩ := he
    have huniq : ∀ t : T, φ t = s(u, v) → (t i₀).val = u ∧ (t j₀).val = v := by
      intro t ht
      simp only [φ, Sym2.eq_iff] at ht
      have hi1 : (t (pickI t)).val ∈ U (pickI t) := hsub _ (t (pickI t)).property
      have hj1 : (t (pickJ t)).val ∈ U (pickJ t) := hsub _ (t (pickJ t)).property
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hei : pickI t = i₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hi1 (h1 ▸ hu)
        have hej : pickJ t = j₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hj1 (h2 ▸ hv)
        exact ⟨hei ▸ h1, hej ▸ h2⟩
      · have hei : pickI t = j₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hi1 (h1 ▸ hv)
        have hej : pickJ t = i₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hj1 (h2 ▸ hu)
        exact ⟨hej ▸ h2, hei ▸ h1⟩
    let rest := {k : Fin r // k ≠ i₀ ∧ k ≠ j₀}
    let proj : T → (∀ k : rest, {w : V // w ∈ S k.val}) := fun t k ↦ t k.val
    have hinj : Set.InjOn proj (Finset.univ.filter fun t : T ↦ φ t = s(u, v)) := by
      intro t₁ ht₁ t₂ ht₂ hproj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      obtain ⟨h1u, h1v⟩ := huniq t₁ ht₁
      obtain ⟨h2u, h2v⟩ := huniq t₂ ht₂
      ext k
      by_cases hki : k = i₀
      · subst hki; exact h1u.trans h2u.symm
      · by_cases hkj : k = j₀
        · subst hkj; exact h1v.trans h2v.symm
        · exact congrArg Subtype.val (congrFun hproj ⟨k, hki, hkj⟩)
    have hcard_fib :
        (Finset.univ.filter fun t : T ↦ φ t = s(u, v)).card ≤
          Fintype.card (∀ k : rest, {w : V // w ∈ S k.val}) :=
      Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    have hprod_split :
        Fintype.card T =
          (S i₀).card * (S j₀).card * Fintype.card (∀ k : rest, {w : V // w ∈ S k.val}) := by
      rw [Fintype.card_pi, Fintype.card_pi]
      simp_rw [Fintype.card_coe]
      have hpart : (Finset.univ : Finset (Fin r)) =
          insert i₀
            (insert j₀ ((Finset.univ : Finset (Fin r)).filter fun k ↦ k ≠ i₀ ∧ k ≠ j₀)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        tauto
      have hni0 :
          i₀ ∉ insert j₀ ((Finset.univ : Finset (Fin r)).filter fun k ↦ k ≠ i₀ ∧ k ≠ j₀) := by
        simp [hij₀]
      have hnj0 : j₀ ∉ ((Finset.univ : Finset (Fin r)).filter fun k ↦ k ≠ i₀ ∧ k ≠ j₀) := by
        simp
      have hsub_prod :
          (∏ k : rest, (S k.val).card) =
            ∏ k ∈ ((Finset.univ : Finset (Fin r)).filter fun k ↦ k ≠ i₀ ∧ k ≠ j₀), (S k).card :=
        (Finset.prod_subtype ((Finset.univ : Finset (Fin r)).filter fun k ↦ k ≠ i₀ ∧ k ≠ j₀)
          (fun _ ↦ by simp) (fun k ↦ (S k).card)).symm
      rw [hpart, Finset.prod_insert hni0, Finset.prod_insert hnj0, hsub_prod, mul_assoc]
    have hmul_le :
        m * (Finset.univ.filter fun t : T ↦ φ t = s(u, v)).card ≤
          (S i₀).card * (S j₀).card * Fintype.card (∀ k : rest, {w : V // w ∈ S k.val}) :=
      Nat.mul_le_mul (hm i₀ j₀ hij₀) hcard_fib
    exact hmul_le.trans_eq hprod_split.symm
  have hsum_ineq : m * Fintype.card T ≤ M.card * Fintype.card T := by
    calc m * Fintype.card T
        = m * ∑ e ∈ M, (Finset.univ.filter fun t : T ↦ φ t = e).card := by rw [hfib_sum]
      _ = ∑ e ∈ M, m * (Finset.univ.filter fun t : T ↦ φ t = e).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _e ∈ M, Fintype.card T := Finset.sum_le_sum hfib_le
      _ = M.card * Fintype.card T := by simp
  exact Nat.le_of_mul_le_mul_right hsum_ineq hPpos

/-- **Folklore `K_r`-free multipartite missing-edge lemma (`CliqueFree r` form).** -/
theorem card_sdiff_completeMultipartiteOn_ge_of_cliqueFree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m : ℕ} (hr : 2 ≤ r)
    {U S : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsub : ∀ i, S i ⊆ U i)
    (hcf :
      (G.induce (((Finset.univ : Finset (Fin r)).biUnion S : Finset V) : Set V)).CliqueFree r)
    (hm : ∀ i j : Fin r, i ≠ j → m ≤ (S i).card * (S j).card) :
    m ≤ ((completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card := by
  refine card_sdiff_completeMultipartiteOn_ge G hr hdisj hsub ?_ hm
  rintro ⟨f, hfS, hfadj⟩
  have hmem : ∀ i : Fin r, f i ∈ (Finset.univ : Finset (Fin r)).biUnion S := fun i ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hfS i⟩
  let g : Fin r → (((Finset.univ : Finset (Fin r)).biUnion S : Finset V) : Set V) :=
    fun i ↦ ⟨f i, hmem i⟩
  have hginj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    have hval : f i = f j := congrArg Subtype.val hij
    exact Finset.disjoint_left.mp (hdisj hne) (hsub i (hfS i)) (hval ▸ hsub j (hfS j))
  let C : Finset (((Finset.univ : Finset (Fin r)).biUnion S : Finset V) : Set V) :=
    Finset.univ.image g
  have hC :
      (G.induce (((Finset.univ : Finset (Fin r)).biUnion S : Finset V) : Set V)).IsNClique r C := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      have hij : i ≠ j := fun heq ↦ hxy (congrArg g heq)
      exact hfadj i j hij
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  exact hcf C hC

end Folklore

/-! ### 2. Chvátal–Hanson / Korándi Matching Lemma -/

section Matching

variable {V : Type*}

private lemma two_mul_card_edgesIn_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    let E := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
    2 * E.card = ∑ v ∈ T, (E.filter fun e ↦ v ∈ e).card := by
  intro E
  have h1 : ∀ e ∈ E, (T.filter fun v ↦ v ∈ e).card = 2 := fun e he ↦ by
    have he1 := Finset.mem_filter.mp he
    have heq : T.filter (fun v ↦ v ∈ e) = e.toFinset := by
      ext v; simp only [Finset.mem_filter, Sym2.mem_toFinset]
      exact ⟨And.right, fun hv ↦ ⟨he1.2 v hv, hv⟩⟩
    rw [heq]
    exact Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he1.1))
  calc 2 * E.card = ∑ _e ∈ E, 2 := by simp [mul_comm]
    _ = ∑ e ∈ E, (T.filter fun v ↦ v ∈ e).card :=
        Finset.sum_congr rfl fun e he ↦ (h1 e he).symm
    _ = ∑ e ∈ E, ∑ v ∈ T, if v ∈ e then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
    _ = ∑ v ∈ T, ∑ e ∈ E, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ T, (E.filter fun e ↦ v ∈ e).card :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]

private lemma card_edgesIn_odd_le_mul_of_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    {K : Finset V} (hodd : Odd K.card) (hK : K.card ≤ Δ) :
    (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ K).card ≤ Δ * (K.card / 2) := by
  obtain ⟨m, hm⟩ := hodd
  have hdiv : K.card / 2 = m := by omega
  let E := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ K
  have hsum : 2 * E.card = ∑ v ∈ K, (E.filter fun e ↦ v ∈ e).card :=
    two_mul_card_edgesIn_eq G K
  have hle : ∑ v ∈ K, (E.filter fun e ↦ v ∈ e).card ≤ ∑ v ∈ K, (K.erase v).card := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have himg : (E.filter fun e ↦ v ∈ e) ⊆ (K.erase v).image (fun w ↦ s(v, w)) := by
      intro e he
      have he1 := Finset.mem_filter.mp he
      have he2 := Finset.mem_filter.mp he1.1
      induction e using Sym2.ind with | _ a b =>
      have hne := G.ne_of_adj (G.mem_edgeFinset.mp he2.1)
      rcases Sym2.mem_iff.mp he1.2 with rfl | rfl
      · exact Finset.mem_image.mpr
          ⟨b, Finset.mem_erase.mpr ⟨hne.symm, he2.2 b (Sym2.mem_mk_right _ _)⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨a, Finset.mem_erase.mpr ⟨hne, he2.2 a (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hcards : ∑ v ∈ K, (K.erase v).card = K.card * (K.card - 1) := by
    rw [Finset.sum_congr rfl fun v hv ↦ Finset.card_erase_of_mem hv]
    simp
  have h2le : 2 * E.card ≤ K.card * (K.card - 1) := by omega
  rw [hm] at h2le hK
  have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega]
    ring
  rw [hmul] at h2le
  rw [hdiv]
  exact (by omega : E.card ≤ (2 * m + 1) * m).trans (Nat.mul_le_mul_right m hK)

/-- **Chvátal–Hanson / Korándi matching lemma.** Every finite graph of maximum degree at most `Δ`
with strictly more than `(k - 1) * Δ` edges and `2 * k - 1 ≤ Δ` (`k ≥ 1`) has matching number
at least `k` (`G.HasMatchingOfSize k`). -/
theorem exists_hasMatchingOfSize_of_card_edgeFinset_gt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k Δ : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ Δ) (h2k : 2 * k - 1 ≤ Δ)
    (hedge : (k - 1) * Δ < G.edgeFinset.card) :
    G.HasMatchingOfSize k := by
  classical
  have hk_le_nu : k ≤ G.maxMatchingSize := by
    by_contra hlt
    have hnu : G.maxMatchingSize ≤ k - 1 := by omega
    obtain ⟨hodd, hform⟩ := G.gallai_edmonds_structure Finset.univ
    obtain ⟨_, hCclosed, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
    have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
    set D := G.gallaiEdmondsD Finset.univ
    set A := G.gallaiEdmondsA Finset.univ
    set Comps := G.gallaiEdmondsComps Finset.univ
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D ∪ A))
    set C := Finset.univ \ (D ∪ A)
    let edgesIn : Finset V → Finset (Sym2 V) :=
      fun T ↦ G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
    have hcardV : Fintype.card V = D.card + A.card + C.card := by
      rw [Finset.card_univ, Finset.card_union_of_disjoint hdisjDA] at h1
      omega
    have hcardD_split : D.card = Comps.card + 2 * ∑ K ∈ Comps, (K.card / 2) := by
      have hD : D.card = ∑ K ∈ Comps, K.card := by
        rw [← hCun, Finset.card_biUnion hCdisj]
        rfl
      rw [hD, Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      obtain ⟨m, hm⟩ := hodd K hK
      omega
    have hmatched : 2 * G.maxMatchingSize =
        C.card + 2 * A.card + 2 * ∑ K ∈ Comps, (K.card / 2) := by
      rw [G.two_mul_maxMatchingSize_eq_maxMatchedOn]
      rw [Finset.card_univ] at hform
      omega
    have hCeven : C.card = 2 * (C.card / 2) := by omega
    have hnu_eq : G.maxMatchingSize = C.card / 2 + A.card + ∑ K ∈ Comps, (K.card / 2) := by
      omega
    have hcov : G.edgeFinset ⊆
        (A.biUnion fun a ↦ G.incidenceFinset a) ∪ edgesIn C ∪ Comps.biUnion edgesIn := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      by_cases huA : u ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨u, huA, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_left u v⟩⟩))
      · by_cases hvA : v ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr
              ⟨v, hvA, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_right u v⟩⟩))
        · by_cases huD : u ∈ D
          · have hvD : v ∈ D := by_contra fun hvD ↦
              hvA (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ v, hvD, u, huD, huv⟩)
            obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp (by rwa [hCun] : u ∈ Comps.biUnion id)
            have hvK : v ∈ K := hCclosed K hK u huK v hvD huv
            refine Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨he, fun w hw ↦ ?_⟩⟩)
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · have hvD : v ∉ D := fun hvD ↦
              huA (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ u, huD, v, hvD, huv.symm⟩)
            refine Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun w hw ↦ ?_⟩))
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huD, huA, hvD, hvA]⟩
    have hA_bound : (A.biUnion fun a ↦ G.incidenceFinset a).card ≤ Δ * A.card := by
      calc (A.biUnion fun a ↦ G.incidenceFinset a).card
          ≤ ∑ a ∈ A, (G.incidenceFinset a).card := Finset.card_biUnion_le
        _ = ∑ a ∈ A, G.degree a := Finset.sum_congr rfl fun a _ ↦ G.card_incidenceFinset_eq_degree a
        _ ≤ ∑ _a ∈ A, Δ := Finset.sum_le_sum fun a _ ↦ hdeg a
        _ = Δ * A.card := by simp [mul_comm]
    have hC_bound : (edgesIn C).card ≤ Δ * (C.card / 2) := by
      have h2 := two_mul_card_edgesIn_eq G C
      have hle :
          ∑ v ∈ C,
            ((G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ C).filter fun e ↦ v ∈ e).card ≤
          Δ * C.card := by
        calc ∑ v ∈ C,
              ((G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ C).filter fun e ↦ v ∈ e).card
            ≤ ∑ v ∈ C, (G.incidenceFinset v).card :=
                Finset.sum_le_sum fun v _ ↦ Finset.card_le_card fun e he ↦ by
                  have h := Finset.mem_filter.mp he
                  exact G.mem_incidenceFinset.mpr
                    ⟨G.mem_edgeFinset.mp (Finset.mem_filter.mp h.1).1, h.2⟩
          _ = ∑ v ∈ C, G.degree v :=
              Finset.sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v
          _ ≤ ∑ _v ∈ C, Δ := Finset.sum_le_sum fun v _ ↦ hdeg v
          _ = Δ * C.card := by simp [mul_comm]
      rw [← h2, hCeven, mul_left_comm Δ 2 (C.card / 2)] at hle
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    have hD_bound : (Comps.biUnion edgesIn).card ≤ Δ * ∑ K ∈ Comps, (K.card / 2) := by
      calc (Comps.biUnion edgesIn).card
          ≤ ∑ K ∈ Comps, (edgesIn K).card := Finset.card_biUnion_le
        _ ≤ ∑ K ∈ Comps, Δ * (K.card / 2) := by
            refine Finset.sum_le_sum fun K hK ↦ ?_
            have hk_sub : K.card / 2 ≤ ∑ K' ∈ Comps, (K'.card / 2) :=
              Finset.single_le_sum (fun K' _ ↦ Nat.zero_le (K'.card / 2)) hK
            obtain ⟨m, hm⟩ := hodd K hK
            have hK_le : K.card ≤ Δ := by omega
            exact card_edgesIn_odd_le_mul_of_le G (hodd K hK) hK_le
        _ = Δ * ∑ K ∈ Comps, (K.card / 2) := (Finset.mul_sum _ _ _).symm
    have htot :
        G.edgeFinset.card ≤
          (A.biUnion fun a ↦ G.incidenceFinset a).card + (edgesIn C).card +
            (Comps.biUnion edgesIn).card :=
      (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcalc : G.edgeFinset.card ≤ Δ * G.maxMatchingSize := by
      calc G.edgeFinset.card
          ≤ (A.biUnion fun a ↦ G.incidenceFinset a).card + (edgesIn C).card +
              (Comps.biUnion edgesIn).card := htot
        _ ≤ Δ * A.card + Δ * (C.card / 2) + Δ * ∑ K ∈ Comps, (K.card / 2) :=
            Nat.add_le_add (Nat.add_le_add hA_bound hC_bound) hD_bound
        _ = Δ * (C.card / 2 + A.card + ∑ K ∈ Comps, (K.card / 2)) := by ring
        _ = Δ * G.maxMatchingSize := by rw [hnu_eq]
    have hle_k : Δ * G.maxMatchingSize ≤ (k - 1) * Δ := by
      rw [mul_comm Δ G.maxMatchingSize]
      exact Nat.mul_le_mul_right Δ hnu
    omega
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hMcard.symm ▸ hk_le_nu)
  have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ hM.1 (hM'sub he),
      fun e₁ he₁ e₂ he₂ hne ↦ hM.2 (hM'sub he₁) (hM'sub he₂) hne⟩
  exact ⟨M', hM', hM'card⟩

/-- Finset version of the Chvátal–Hanson / Korándi matching lemma: returns a `Finset (Sym2 V)`
forming a matching set of size `k` in `G`. -/
theorem exists_matching_finset_of_card_edgeFinset_gt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k Δ : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ Δ) (h2k : 2 * k - 1 ≤ Δ)
    (hedge : (k - 1) * Δ < G.edgeFinset.card) :
    ∃ M : Finset (Sym2 V), M.card = k ∧ G.IsMatchingSet (M : Set (Sym2 V)) := by
  classical
  obtain ⟨M, hM, hcard⟩ :=
    exists_hasMatchingOfSize_of_card_edgeFinset_gt G hk hdeg h2k hedge
  exact ⟨M, hcard, hM⟩

end Matching

/-! ### 3. Andrásfai–Erdős–Sós Real-Threshold Wrappers -/

section AESWrapper

variable {V : Type*}

/-- Real-threshold form of the Andrásfai–Erdős–Sós theorem (`r ≥ 2`): if `G` is `K_{r+1}`-free
and `((3r - 4) / (3r - 1)) * |V| < δ(G)`, then `G` is `r`-colorable. -/
theorem colorable_of_cliqueFree_minDegree_gt_real [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1))
    (hdeg : ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (Fintype.card V : ℝ) < (G.minDegree : ℝ)) :
    G.Colorable r := by
  have hden_pos : (0 : ℝ) < 3 * (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hmul_real :
      (3 * (r : ℝ) - 4) * (Fintype.card V : ℝ) < (G.minDegree : ℝ) * (3 * (r : ℝ) - 1) := by
    refine (div_lt_iff₀ hden_pos).mp ?_
    simpa [div_mul_eq_mul_div] using hdeg
  have hmul_nat : (3 * r - 4) * Fintype.card V < G.minDegree * (3 * r - 1) := by
    have h1 : 4 ≤ 3 * r := by omega
    have h2 : 1 ≤ 3 * r := by omega
    have hlt :
        (((3 * r - 4) * Fintype.card V : ℕ) : ℝ) < (((G.minDegree * (3 * r - 1) : ℕ) : ℝ)) := by
      push_cast [h1, h2]
      exact hmul_real
    exact Nat.cast_lt.mp hlt
  have hdiv_nat : (3 * r - 4) * Fintype.card V / (3 * r - 1) < G.minDegree :=
    Nat.div_lt_of_lt_mul (by linarith)
  exact G.colorable_of_cliqueFree_lt_minDegree hcf hdiv_nat

/-- Induced-subgraph form of the Andrásfai–Erdős–Sós theorem (`r ≥ 2`): if `G.induce S` is
`K_{r+1}`-free, `S.card ≤ N`, and `((3r - 4) / (3r - 1)) * N < G.degreeIn S v` for all `v ∈ S`,
then `G.induce S` is `r`-colorable. -/
theorem colorable_induce_of_cliqueFree_degreeIn_gt_real
    (G : SimpleGraph V) [DecidableRel G.Adj] {r N : ℕ} (hr : 2 ≤ r)
    (S : Finset V) (hcard : S.card ≤ N)
    (hcf : (G.induce (S : Set V)).CliqueFree (r + 1))
    (hdeg : ∀ v ∈ S, ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (N : ℝ) < (G.degreeIn S v : ℝ)) :
    (G.induce (S : Set V)).Colorable r := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨Coloring.mk (fun v ↦ False.elim (Finset.notMem_empty v.val v.property))
      (fun {u} ↦ False.elim (Finset.notMem_empty u.val u.property))⟩
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h34 : (0 : ℝ) ≤ (3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hleN : (S.card : ℝ) ≤ N := Nat.cast_le.mpr hcard
  have hcardS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have hmin :
      ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (Fintype.card (S : Set V) : ℝ) <
        ((G.induce (S : Set V)).minDegree : ℝ) := by
    rw [hcardS]
    have : Nonempty (S : Set V) := Finset.Nonempty.coe_sort hSne
    obtain ⟨v, hvmin⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
    rw [hvmin, ← G.degreeIn_eq_degree_induce v.property]
    have h1 := hdeg v.val v.property
    have h2 : ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (S.card : ℝ) ≤
        ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hleN h34
    linarith
  exact colorable_of_cliqueFree_minDegree_gt_real (G.induce (S : Set V)) hr hcf hmin

end AESWrapper

/-! ### 4. Brouwer's Multipartite Turán Stability Theorem -/

section Brouwer

variable {V : Type*}

private lemma two_mul_turanNumber_eq_int (k : ℕ) (hk : 0 < k) (n : ℕ) :
    2 * (turanNumber n k : ℤ) =
      (n : ℤ) ^ 2 -
        ((k : ℤ) * ((n / k : ℕ) : ℤ) ^ 2 +
          2 * ((n / k : ℕ) : ℤ) * ((n % k : ℕ) : ℤ) + ((n % k : ℕ) : ℤ)) := by
  set q : ℤ := ((n / k : ℕ) : ℤ)
  set s : ℤ := ((n % k : ℕ) : ℤ)
  have hn_nat : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have hn_eq : (n : ℤ) = (k : ℤ) * q + s := by
    simpa [q, s] using congrArg (Nat.cast : ℕ → ℤ) hn_nat
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
  have hT := turanNumber_eq (n := n) (r := k)
  have hdvd : 2 * k ∣ (n ^ 2 - (n % k) ^ 2) * (k - 1) := by
    obtain ⟨t, ht⟩ := Int.even_mul_pred_self (k : ℤ)
    have hz : (2 * (k : ℤ)) ∣ ((n : ℤ) ^ 2 - s ^ 2) * ((k : ℤ) - 1) := by
      refine ⟨q * s * ((k : ℤ) - 1) + q ^ 2 * t, ?_⟩
      rw [hn_eq]
      linear_combination q ^ 2 * (k : ℤ) * ht
    have hs2 : (n % k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n k) 2
    have hk1 : 1 ≤ k := hk
    apply Int.ofNat_dvd.mp
    push_cast [hs2, hk1]
    exact hz
  have hmul :
      2 * k * turanNumber n k =
        (n ^ 2 - (n % k) ^ 2) * (k - 1) + k * ((n % k) * (n % k - 1)) := by
    rw [hT, mul_add, Nat.mul_div_cancel' hdvd, Nat.choose_two_right,
      ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self _).two_dvd, mul_assoc,
      Nat.mul_div_cancel_left _ zero_lt_two]
  have hs2 : (n % k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n k) 2
  have hk1 : 1 ≤ k := hk
  have hpred : (((n % k) * (n % k - 1) : ℕ) : ℤ) = s * (s - 1) := by
    rcases Nat.eq_zero_or_pos (n % k) with h0 | hpos
    · dsimp only [s]; rw [h0]; norm_num
    · push_cast [hpos]; rfl
  have hmulZ :
      2 * (k : ℤ) * (turanNumber n k : ℤ) =
        ((n : ℤ) ^ 2 - s ^ 2) * ((k : ℤ) - 1) + (k : ℤ) * (s * (s - 1)) := by
    have h1 := congrArg (Nat.cast : ℕ → ℤ) hmul
    push_cast [hs2, hk1, hpred] at h1
    exact h1
  have hdiff : (k : ℤ) * (2 * (turanNumber n k : ℤ)) =
      (k : ℤ) * ((n : ℤ) ^ 2 - ((k : ℤ) * q ^ 2 + 2 * q * s + s)) := by
    rw [show (k : ℤ) * (2 * (turanNumber n k : ℤ)) = 2 * (k : ℤ) * (turanNumber n k : ℤ) by ring,
      hmulZ, hn_eq]
    ring
  exact mul_left_cancel₀ hk_pos.ne' hdiff

private lemma turanNumber_sub_sum_sq_ge_int {k : ℕ} (hk : 0 < k) (n : ℕ) (m : Fin k → ℕ)
    (hsum : ∑ i : Fin k, m i = n) (i₀ : Fin k) :
    let q : ℤ := ((n / k : ℕ) : ℤ)
    let u : ℤ := q - (m i₀ : ℤ)
    u ^ 2 + u ≤
      2 * ((turanNumber n k : ℤ) - ((⊤ : SimpleGraph (Fin k)).blowup m).edgeFinset.card) := by
  intro q u
  set s : ℤ := ((n % k : ℕ) : ℤ)
  have hn_nat : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have hn_eq : (n : ℤ) = (k : ℤ) * q + s := by
    simpa [q, s] using congrArg (Nat.cast : ℕ → ℤ) hn_nat
  have h2K :
      2 * (((⊤ : SimpleGraph (Fin k)).blowup m).edgeFinset.card : ℤ) =
        (n : ℤ) ^ 2 - ∑ i : Fin k, (m i : ℤ) ^ 2 := by
    have hblow := two_mul_card_edgeFinset_blowup (⊤ : SimpleGraph (Fin k)) m
    have hblowZ :
        2 * (((⊤ : SimpleGraph (Fin k)).blowup m).edgeFinset.card : ℤ) =
          ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then (m i : ℤ) * (m j : ℤ) else 0 := by
      exact_mod_cast hblow
    rw [hblowZ]
    have hsq : (n : ℤ) ^ 2 =
        (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then (m i : ℤ) * (m j : ℤ) else 0) +
          ∑ i : Fin k, (m i : ℤ) ^ 2 := by
      have hnZ : (n : ℤ) = ∑ i : Fin k, (m i : ℤ) := by exact_mod_cast hsum.symm
      rw [hnZ, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow :
          (∑ j : Fin k, (m i : ℤ) * (m j : ℤ)) =
            (∑ j : Fin k, if i ≠ j then (m i : ℤ) * (m j : ℤ) else 0) + (m i : ℤ) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (m i : ℤ) * (m j : ℤ)) (Finset.mem_univ i)]
        have hnerase :
            (∑ j ∈ Finset.univ.erase i, (m i : ℤ) * (m j : ℤ)) =
              ∑ j : Fin k, if i ≠ j then (m i : ℤ) * (m j : ℤ) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j
          simp [Finset.mem_erase, ne_comm]
        rw [hnerase, sq, add_comm]
      exact hrow
    linarith
  have h2T := two_mul_turanNumber_eq_int k hk n
  let d : Fin k → ℤ := fun i ↦ (m i : ℤ) - q
  have hd0 : d i₀ = -u := by simp [d, u]
  have hd_tot : ∑ i : Fin k, d i = s := by
    have hsumZ : ∑ i : Fin k, (m i : ℤ) = (n : ℤ) := by exact_mod_cast hsum
    calc ∑ i : Fin k, ((m i : ℤ) - q)
        = (∑ i : Fin k, (m i : ℤ)) - ∑ _i : Fin k, q := Finset.sum_sub_distrib _ _
      _ = (n : ℤ) - (k : ℤ) * q := by simp [hsumZ]
      _ = s := by linarith
  have hd_sum : ∑ i ∈ Finset.univ.erase i₀, d i = s + u := by
    rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀), hd0] at hd_tot
    linarith
  have hsq_sum :
      ∑ i : Fin k, (m i : ℤ) ^ 2 =
        (k : ℤ) * q ^ 2 + 2 * q * s + u ^ 2 + ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 := by
    have hexp : ∀ i : Fin k, (m i : ℤ) ^ 2 = q ^ 2 + 2 * q * d i + d i ^ 2 := fun i ↦ by
      simp only [d]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1 : (∑ _i : Fin k, q ^ 2) = (k : ℤ) * q ^ 2 := by simp
    have h2 : (∑ i : Fin k, 2 * q * d i) = 2 * q * s := by
      rw [← Finset.mul_sum, hd_tot]
    have h3 : (∑ i : Fin k, d i ^ 2) = u ^ 2 + ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ d i ^ 2) (Finset.mem_univ i₀), hd0, neg_sq]
    rw [h1, h2, h3]
    ring
  have hd_sq : s + u ≤ ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 := by
    rw [← hd_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : 0 ≤ d i * (d i - 1) := by
      by_cases h1 : d i ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos h1 (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith [show d i ^ 2 - d i = d i * (d i - 1) by ring]
  linarith

private lemma brouwer_colorable_neighbor_case
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r' : ℕ} (hr'2 : 2 ≤ r') (hcf : G.CliqueFree (r' + 1 + 1))
    (hncol : ¬ G.Colorable (r' + 1))
    {x : V} (hxmax_le : ∀ v : V, G.degree v ≤ G.degree x)
    (CA : (G.induce (G.neighborFinset x : Set V)).Coloring (Fin r')) :
    G.edgeFinset.card + Fintype.card V / (r' + 1) ≤
      turanNumber (Fintype.card V) (r' + 1) + 1 := by
  classical
  set n := Fintype.card V
  set d := G.degree x
  set A := G.neighborFinset x
  set B := Finset.univ \ A
  have hAcard : A.card = d := G.card_neighborFinset_eq_degree x
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hAB_bip : IsBipartition A B := ⟨hAB_disj, hAB_union⟩
  set q := n / (r' + 1)
  have hr'_pos : 0 < r' := by omega
  have hr1_pos : 0 < r' + 1 := by omega
  let APart : Fin r' → Finset V := fun i ↦
    (A.attach.filter fun v ↦ CA v = i).image Subtype.val
  have hAPart_mem : ∀ i v, v ∈ APart i ↔ ∃ hv : v ∈ A, CA ⟨v, hv⟩ = i := fun i v ↦ by
    simp only [APart, Finset.mem_image, Finset.mem_filter, Subtype.exists]
    exact ⟨fun ⟨w, hw, ⟨_, hcw⟩, hweq⟩ ↦ ⟨hweq ▸ hw, by subst hweq; exact hcw⟩,
      fun ⟨hv, hcv⟩ ↦ ⟨v, hv, ⟨Finset.mem_attach A ⟨v, hv⟩, hcv⟩, rfl⟩⟩
  have hAPart_disj : Pairwise fun i j ↦ Disjoint (APart i) (APart j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨_, hc1⟩ := (hAPart_mem i v).mp hvi
    obtain ⟨_, hc2⟩ := (hAPart_mem j v).mp hvj
    exact hij (hc1.symm.trans hc2)
  have hAPart_sub : ∀ i, APart i ⊆ A := fun i v hv ↦ ((hAPart_mem i v).mp hv).1
  have hAPart_cov : (Finset.univ : Finset (Fin r')).biUnion APart = A := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hAPart_mem]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨CA ⟨v, hv⟩, hv, rfl⟩⟩
  have hAPart_indep : ∀ i, ∀ u ∈ APart i, ∀ v ∈ APart i, ¬ G.Adj u v := by
    intro i u hu v hv hadj
    obtain ⟨_, hcu⟩ := (hAPart_mem i u).mp hu
    obtain ⟨_, hcv⟩ := (hAPart_mem i v).mp hv
    exact CA.valid (G.induce_adj.mpr hadj) (hcu.trans hcv.symm)
  have hBedge : ∃ y ∈ B, ∃ z ∈ B, G.Adj y z := by
    by_contra hno
    push Not at hno
    let C : V → Fin (r' + 1) := fun v ↦
      if hv : v ∈ A then (CA ⟨v, hv⟩).castSucc else Fin.last r'
    refine hncol ⟨Coloring.mk C fun {u v} huv heq ↦ ?_⟩
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [C, huA, hvA, ↓reduceDIte, Fin.castSucc_inj] at heq
      exact CA.valid (G.induce_adj.mpr huv) heq
    · simp only [C, huA, hvA, ↓reduceDIte] at heq
      exact Fin.castSucc_ne_last _ heq
    · simp only [C, huA, hvA, ↓reduceDIte] at heq
      exact (Fin.castSucc_ne_last _).symm heq
    · exact hno u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩)
        v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩) huv
  obtain ⟨y, hyB, z, hzB, hyz⟩ := hBedge
  have hyz_ne : y ≠ z := G.ne_of_adj hyz
  let CSet : Fin r' → Finset V := fun i ↦ (APart i).filter fun w ↦ G.Adj y w ∧ G.Adj z w
  obtain ⟨i₀, _, hi₀min⟩ := Finset.univ.exists_min_image
    (fun i : Fin r' ↦ (CSet i).card) ⟨⟨0, hr'_pos⟩, Finset.mem_univ _⟩
  set c := (CSet i₀).card
  have hcfC :
      (G.induce
        (((Finset.univ : Finset (Fin r')).biUnion CSet : Finset V) : Set V)).CliqueFree r' := by
    intro S hS
    let T1 : Finset V := insert z (S.image Subtype.val)
    let S' : Finset V := insert y T1
    have hz_not : z ∉ S.image Subtype.val := by
      rw [Finset.mem_image]
      rintro ⟨w, _, hzw⟩
      obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (hzw ▸ w.property)
      exact Finset.disjoint_left.mp hAB_disj (hAPart_sub i (Finset.mem_filter.mp hwi).1) hzB
    have hy_not : y ∉ T1 := by
      rw [Finset.mem_insert, Finset.mem_image]
      rintro (hyz' | ⟨w, _, hyw⟩)
      · exact hyz_ne hyz'
      · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (hyw ▸ w.property)
        exact Finset.disjoint_left.mp hAB_disj (hAPart_sub i (Finset.mem_filter.mp hwi).1) hyB
    have hS' : G.IsNClique (r' + 1 + 1) S' := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [S', T1, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image] at hu hv
        rcases hu with rfl | rfl | ⟨u', hu', rfl⟩ <;>
          rcases hv with rfl | rfl | ⟨v', hv', rfl⟩
        · exact (huv rfl).elim
        · exact hyz
        · obtain ⟨_, _, hvi⟩ := Finset.mem_biUnion.mp v'.property
          exact (Finset.mem_filter.mp hvi).2.1
        · exact hyz.symm
        · exact (huv rfl).elim
        · obtain ⟨_, _, hvi⟩ := Finset.mem_biUnion.mp v'.property
          exact (Finset.mem_filter.mp hvi).2.2
        · obtain ⟨_, _, hui⟩ := Finset.mem_biUnion.mp u'.property
          exact (Finset.mem_filter.mp hui).2.1.symm
        · obtain ⟨_, _, hui⟩ := Finset.mem_biUnion.mp u'.property
          exact (Finset.mem_filter.mp hui).2.2.symm
        · exact hS.isClique hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
      · rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hz_not,
          Finset.card_image_of_injective _ Subtype.val_injective, hS.card_eq]
    exact hcf S' hS'
  have hmissAA :
      c * c ≤ ((completeMultipartiteOn APart).edgeFinset \ G.edgeFinset).card := by
    refine card_sdiff_completeMultipartiteOn_ge_of_cliqueFree G hr'2 hAPart_disj
      (fun i ↦ Finset.filter_subset _ _) hcfC fun i j _ ↦ ?_
    exact Nat.mul_le_mul (hi₀min i (Finset.mem_univ i)) (hi₀min j (Finset.mem_univ j))
  have hc_le_sq : c ≤ c * c := Nat.le_mul_self c
  let UAll : Fin (r' + 1) → Finset V := Fin.snoc APart B
  have hUAll_disj : Pairwise fun i j ↦ Disjoint (UAll i) (UAll j) := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j' =>
        simp only [UAll, Fin.snoc_last, Fin.snoc_castSucc]
        exact hAB_disj.symm.mono_right (hAPart_sub j')
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [UAll, Fin.snoc_last, Fin.snoc_castSucc]
        exact hAB_disj.mono_left (hAPart_sub i')
      | cast j' =>
        simp only [UAll, Fin.snoc_castSucc]
        exact hAPart_disj (fun h ↦ hij (congrArg Fin.castSucc h))
  have hUAll_cov :
      (Finset.univ : Finset (Fin (r' + 1))).biUnion UAll = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases hAB_bip.mem_or_mem v with hvA | hvB
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (hAPart_cov ▸ hvA)
      exact ⟨i.castSucc, by simpa [UAll] using hvi⟩
    · exact ⟨Fin.last r', by simpa [UAll] using hvB⟩
  let missA : V → ℕ := fun w ↦ d - G.degreeIn A w
  have hAi₀_le : (APart i₀).card ≤ c + missA y + missA z := by
    have hsub : APart i₀ \ CSet i₀ ⊆
        (A \ G.neighborFinsetIn A y) ∪ (A \ G.neighborFinsetIn A z) := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_filter] at hw
      have hwA : w ∈ A := hAPart_sub i₀ hw.1
      have hnot : ¬ (G.Adj y w ∧ G.Adj z w) := fun h ↦ hw.2 ⟨hw.1, h⟩
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
        mem_neighborFinsetIn, mem_neighborFinsetIn]
      tauto
    have hcard1 : (APart i₀ \ CSet i₀).card ≤ missA y + missA z := by
      calc (APart i₀ \ CSet i₀).card
          ≤ ((A \ G.neighborFinsetIn A y) ∪ (A \ G.neighborFinsetIn A z)).card :=
              Finset.card_le_card hsub
        _ ≤ (A \ G.neighborFinsetIn A y).card + (A \ G.neighborFinsetIn A z).card :=
              Finset.card_union_le _ _
        _ = missA y + missA z := by
              rw [Finset.card_sdiff_of_subset (G.neighborFinsetIn_subset A y),
                Finset.card_sdiff_of_subset (G.neighborFinsetIn_subset A z),
                hAcard, ← G.degreeIn_def A y, ← G.degreeIn_def A z]
    have hcard2 : (APart i₀ \ CSet i₀).card + c = (APart i₀).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  let missABSet : Finset (Sym2 V) :=
    B.attach.biUnion fun w ↦
      (A \ G.neighborFinsetIn A w.val).attach.image fun u ↦ s(w.val, u.val)
  have hmissAB_card : missABSet.card = ∑ w ∈ B, missA w := by
    rw [Finset.card_biUnion]
    · rw [← Finset.sum_attach B missA]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_sdiff_of_subset (G.neighborFinsetIn_subset A w.val),
          hAcard, ← G.degreeIn_def A w.val]
      · intro u₁ u₂ heq
        simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact Subtype.ext h
        · exact (Finset.disjoint_left.mp hAB_disj (Finset.mem_sdiff.mp u₂.property).1
            (h1 ▸ w.property)).elim
    · intro w₁ _ w₂ _ hne
      change Disjoint
        ((A \ G.neighborFinsetIn A w₁.val).attach.image fun u ↦ s(w₁.val, u.val))
        ((A \ G.neighborFinsetIn A w₂.val).attach.image fun u ↦ s(w₂.val, u.val))
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he1 he2
      obtain ⟨u₁, _, rfl⟩ := he1
      obtain ⟨u₂, _, heq⟩ := he2
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hw, _⟩ | ⟨hw, _⟩
      · exact hne (Subtype.ext hw.symm)
      · exact Finset.disjoint_left.mp hAB_disj
          (hw ▸ (Finset.mem_sdiff.mp u₁.property).1) w₂.property
  have hmiss_disj :
      Disjoint missABSet ((completeMultipartiteOn APart).edgeFinset \ G.edgeFinset) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨w, _, he1'⟩ := Finset.mem_biUnion.mp he1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he1'
    rw [Finset.mem_sdiff, (completeMultipartiteOn APart).mem_edgeFinset] at he2
    have hadj : (completeMultipartiteOn APart).Adj w.val u.val := he2.1
    rw [completeMultipartiteOn_adj_of_pairwise_disjoint hAPart_disj] at hadj
    obtain ⟨i, _, _, hwi, _⟩ := hadj
    exact Finset.disjoint_left.mp hAB_disj (hAPart_sub i hwi) w.property
  have hmiss_sub :
      missABSet ∪ ((completeMultipartiteOn APart).edgeFinset \ G.edgeFinset) ⊆
        (completeMultipartiteOn UAll).edgeFinset \ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · obtain ⟨w, _, he1'⟩ := Finset.mem_biUnion.mp he1
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he1'
      have huA : u.val ∈ A := (Finset.mem_sdiff.mp u.property).1
      have hnadj : ¬ G.Adj w.val u.val := fun hadj ↦
        (Finset.mem_sdiff.mp u.property).2 (mem_neighborFinsetIn.mpr ⟨huA, hadj⟩)
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp
        (@Eq.subst (Finset V) (fun S ↦ u.val ∈ S) A _ hAPart_cov.symm huA)
      rw [Finset.mem_sdiff, (completeMultipartiteOn UAll).mem_edgeFinset, G.mem_edgeFinset]
      change (completeMultipartiteOn UAll).Adj w.val u.val ∧ ¬ G.Adj w.val u.val
      rw [completeMultipartiteOn_adj_of_pairwise_disjoint hUAll_disj]
      exact ⟨⟨Fin.last r', i.castSucc, (Fin.castSucc_ne_last i).symm,
        by simp [UAll, w.property], by simp [UAll, hui]⟩, hnadj⟩
    · induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_sdiff, (completeMultipartiteOn APart).mem_edgeFinset, G.mem_edgeFinset] at he2
      have hadj : (completeMultipartiteOn APart).Adj u v := he2.1
      rw [completeMultipartiteOn_adj_of_pairwise_disjoint hAPart_disj] at hadj
      obtain ⟨i, j, hij, hui, hvj⟩ := hadj
      rw [Finset.mem_sdiff, (completeMultipartiteOn UAll).mem_edgeFinset, G.mem_edgeFinset]
      change (completeMultipartiteOn UAll).Adj u v ∧ ¬ G.Adj u v
      rw [completeMultipartiteOn_adj_of_pairwise_disjoint hUAll_disj]
      exact ⟨⟨i.castSucc, j.castSucc, fun h ↦ hij (Fin.castSucc_inj.mp h),
        by simp [UAll, hui], by simp [UAll, hvj]⟩, he2.2⟩
  have hmissU_ge :
      (∑ w ∈ B, missA w) + c ≤
        ((completeMultipartiteOn UAll).edgeFinset \ G.edgeFinset).card := by
    have h1 :
        missABSet.card + ((completeMultipartiteOn APart).edgeFinset \ G.edgeFinset).card ≤
          ((completeMultipartiteOn UAll).edgeFinset \ G.edgeFinset).card := by
      rw [← Finset.card_union_of_disjoint hmiss_disj]
      exact Finset.card_le_card hmiss_sub
    omega
  have hB_ind_le :
      (G.induce (B : Set V)).edgeFinset.card + missA y + missA z ≤
        (∑ w ∈ B, missA w) + 1 := by
    let B' := (B.erase y).erase z
    let e₀ : Sym2 (B : Set V) := s(⟨y, hyB⟩, ⟨z, hzB⟩)
    have he₀_mem : e₀ ∈ (G.induce (B : Set V)).edgeFinset :=
      (G.induce (B : Set V)).mem_edgeFinset.mpr hyz
    have hcovB :
        (G.induce (B : Set V)).edgeFinset.erase e₀ ⊆
          B'.attach.biUnion fun w ↦
            (G.induce (B : Set V)).incidenceFinset
              ⟨w.val, (Finset.mem_erase.mp (Finset.mem_erase.mp w.property).2).2⟩ := by
      intro e he
      rw [Finset.mem_erase, (G.induce (B : Set V)).mem_edgeFinset] at he
      rcases he with ⟨hne, hadj⟩
      induction e using Sym2.ind with | _ u v =>
      have huv_ne : u.val ≠ v.val := G.ne_of_adj hadj
      by_cases huB' : u.val ∈ B'
      · exact Finset.mem_biUnion.mpr ⟨⟨u.val, huB'⟩, Finset.mem_attach _ _,
          (G.induce (B : Set V)).mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left u v⟩⟩
      · have hvB' : v.val ∈ B' := by
          by_contra hvB'
          have hmem_not : ∀ w : V, w ∈ B → w ∉ B' → w = y ∨ w = z := fun w hwB hwB' ↦ by
            by_cases hwy : w = y
            · exact Or.inl hwy
            · right; by_contra hwz
              exact hwB' (Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwy, hwB⟩⟩)
          rcases hmem_not u.val u.property huB' with huy | huz <;>
            rcases hmem_not v.val v.property hvB' with hvy | hvz
          · exact huv_ne (huy.trans hvy.symm)
          · have hu_eq : u = ⟨y, hyB⟩ := Subtype.ext huy
            have hv_eq : v = ⟨z, hzB⟩ := Subtype.ext hvz
            rw [hu_eq, hv_eq] at hne
            exact hne rfl
          · have hu_eq : u = ⟨z, hzB⟩ := Subtype.ext huz
            have hv_eq : v = ⟨y, hyB⟩ := Subtype.ext hvy
            rw [hu_eq, hv_eq, Sym2.eq_swap] at hne
            exact hne rfl
          · exact huv_ne (huz.trans hvz.symm)
        exact Finset.mem_biUnion.mpr ⟨⟨v.val, hvB'⟩, Finset.mem_attach _ _,
          (G.induce (B : Set V)).mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_right u v⟩⟩
    have hdegB_le : ∀ w : V, G.degreeIn B w ≤ missA w := fun w ↦ by
      have hsum_deg := @IsBipartition.degreeIn_add_degreeIn V _ _ G _ A B hAB_bip w
      have hmax_deg := hxmax_le w
      dsimp [missA, d]
      omega
    have hB'_bound : (G.induce (B : Set V)).edgeFinset.card - 1 ≤ ∑ w ∈ B', missA w := by
      have h1 :
          ((G.induce (B : Set V)).edgeFinset.erase e₀).card ≤
            ∑ w ∈ B'.attach,
              ((G.induce (B : Set V)).incidenceFinset
                ⟨w.val, (Finset.mem_erase.mp (Finset.mem_erase.mp w.property).2).2⟩).card :=
        (Finset.card_le_card hcovB).trans Finset.card_biUnion_le
      have h2 :
          (∑ w ∈ B'.attach,
            ((G.induce (B : Set V)).incidenceFinset
              ⟨w.val, (Finset.mem_erase.mp (Finset.mem_erase.mp w.property).2).2⟩).card) ≤
          ∑ w ∈ B', missA w := by
        calc (∑ w ∈ B'.attach,
              ((G.induce (B : Set V)).incidenceFinset
                ⟨w.val, (Finset.mem_erase.mp (Finset.mem_erase.mp w.property).2).2⟩).card)
            = ∑ w ∈ B'.attach, G.degreeIn B w.val :=
                Finset.sum_congr rfl fun w _ ↦ by
                  rw [(G.induce (B : Set V)).card_incidenceFinset_eq_degree,
                    ← G.degreeIn_eq_degree_induce]
          _ ≤ ∑ w ∈ B'.attach, missA w.val := Finset.sum_le_sum fun w _ ↦ hdegB_le w.val
          _ = ∑ w ∈ B', missA w := Finset.sum_attach B' missA
      rw [← Finset.card_erase_of_mem he₀_mem]
      omega
    have hB_split : ∑ w ∈ B, missA w = missA y + missA z + ∑ w ∈ B', missA w := by
      have hz_mem : z ∈ B.erase y := Finset.mem_erase.mpr ⟨hyz_ne.symm, hzB⟩
      rw [← Finset.add_sum_erase B missA hyB, ← Finset.add_sum_erase (B.erase y) missA hz_mem]
      ring
    have hposB : 1 ≤ (G.induce (B : Set V)).edgeFinset.card := Finset.card_pos.mpr ⟨e₀, he₀_mem⟩
    omega
  have hpart_edges := G.card_edgeFinset_add_sdiff_completeMultipartiteOn hUAll_disj hUAll_cov
  have hsum_ind :
      (∑ k : Fin (r' + 1), (G.induce (UAll k : Set V)).edgeFinset.card) =
        (G.induce (B : Set V)).edgeFinset.card := by
    rw [Fin.sum_univ_castSucc]
    have h0 : (∑ i : Fin r', (G.induce (UAll i.castSucc : Set V)).edgeFinset.card) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [(G.induce (UAll i.castSucc : Set V)).mem_edgeFinset] at he
      exact hAPart_indep i u.val (by simpa [UAll] using u.property) v.val
          (by simpa [UAll] using v.property) he
    rw [h0, zero_add]
    have hlast : UAll (Fin.last r') = B := by simp [UAll]
    refine SimpleGraph.Iso.card_edgeFinset_eq
      ⟨⟨fun x ↦ ⟨x.val, hlast ▸ x.property⟩, fun x ↦ ⟨x.val, hlast.symm ▸ x.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  rw [hsum_ind] at hpart_edges
  let mSize : Fin (r' + 1) → ℕ := fun k ↦ (UAll k).card
  have hmSize_sum : ∑ k : Fin (r' + 1), mSize k = n := by
    have hcard_u : (Finset.univ.biUnion UAll).card = ∑ k : Fin (r' + 1), (UAll k).card :=
      Finset.card_biUnion (fun i _ j _ hij ↦ hUAll_disj hij)
    rw [hUAll_cov, Finset.card_univ] at hcard_u
    exact hcard_u.symm
  have hK_blow :
      (completeMultipartiteOn UAll).edgeFinset.card =
        ((⊤ : SimpleGraph (Fin (r' + 1))).blowup mSize).edgeFinset.card := by
    have h2 :
        2 * (completeMultipartiteOn UAll).edgeFinset.card =
          2 * ((⊤ : SimpleGraph (Fin (r' + 1))).blowup mSize).edgeFinset.card := by
      rw [two_mul_card_edgeFinset_completeMultipartiteOn hUAll_disj, two_mul_card_edgeFinset_blowup]
      rfl
    omega
  let k₀ : Fin (r' + 1) := i₀.castSucc
  have hk₀_card : mSize k₀ = (APart i₀).card := by simp [mSize, k₀, UAll]
  have hT_sub := turanNumber_sub_sum_sq_ge_int hr1_pos n mSize hmSize_sum k₀
  set u : ℤ := (q : ℤ) - (mSize k₀ : ℤ)
  have hK_diffZ :
      (mSize k₀ : ℤ) - 1 ≤
        (((⊤ : SimpleGraph (Fin (r' + 1))).blowup mSize).edgeFinset.card : ℤ) -
          (G.edgeFinset.card : ℤ) := by
    have h1 :
        (G.edgeFinset.card : ℤ) +
          (((completeMultipartiteOn UAll).edgeFinset \ G.edgeFinset).card : ℤ) =
        (((⊤ : SimpleGraph (Fin (r' + 1))).blowup mSize).edgeFinset.card : ℤ) +
          ((G.induce (B : Set V)).edgeFinset.card : ℤ) := by
      exact_mod_cast (by linarith [hpart_edges, hK_blow] :
        G.edgeFinset.card + ((completeMultipartiteOn UAll).edgeFinset \ G.edgeFinset).card =
          ((⊤ : SimpleGraph (Fin (r' + 1))).blowup mSize).edgeFinset.card +
            (G.induce (B : Set V)).edgeFinset.card)
    have h2 :
        ((∑ w ∈ B, missA w : ℕ) : ℤ) + (c : ℤ) ≤
          (((completeMultipartiteOn UAll).edgeFinset \ G.edgeFinset).card : ℤ) := by
      exact_mod_cast hmissU_ge
    have h3 :
        ((G.induce (B : Set V)).edgeFinset.card : ℤ) + (missA y : ℤ) + (missA z : ℤ) ≤
          ((∑ w ∈ B, missA w : ℕ) : ℤ) + 1 := by
      exact_mod_cast hB_ind_le
    have h4 : (mSize k₀ : ℤ) ≤ (c : ℤ) + (missA y : ℤ) + (missA z : ℤ) := by
      rw [hk₀_card]; exact_mod_cast hAi₀_le
    linarith
  have hu_sq : 0 ≤ u * (u - 1) := by
    by_cases h1 : u ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h1 (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hT_sub' :
      u ^ 2 + u ≤
        2 * ((turanNumber n (r' + 1) : ℤ) -
          (((⊤ : SimpleGraph (Fin (r' + 1))).blowup mSize).edgeFinset.card : ℤ)) := hT_sub
  have hid : u ^ 2 + u + 2 * ((mSize k₀ : ℤ) - 1) = 2 * (q : ℤ) - 2 + u * (u - 1) := by
    simp only [u]; ring
  have hgoalZ : (G.edgeFinset.card : ℤ) + (q : ℤ) ≤ (turanNumber n (r' + 1) : ℤ) + 1 := by omega
  exact_mod_cast hgoalZ

/-- **Brouwer's `r`-partite Turán stability theorem (sharp additive inequality).** For every
`r ≥ 2`, every `K_{r+1}`-free finite graph `G` on `n` vertices that is not `r`-colorable satisfies
`e(G) + ⌊n / r⌋ ≤ t_r(n) + 1`. -/
theorem card_edgeFinset_add_div_le_turanNumber_add_one :
    ∀ {r : ℕ}, 2 ≤ r →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree (r + 1) → ¬ G.Colorable r →
        G.edgeFinset.card + Fintype.card V / r ≤ turanNumber (Fintype.card V) r + 1 := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro V _ G _ hcf hncol
    classical
    set n := Fintype.card V
    rcases eq_or_ne r 2 with rfl | hr_ne
    · have hreal := G.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three hncol hcf
      have hn_pos : 1 ≤ n := by
        by_contra hle0
        have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega : n = 0)
        exact hncol
          ⟨Coloring.mk (fun v ↦ (IsEmpty.false v).elim) (fun {u} ↦ (IsEmpty.false u).elim)⟩
      set q := n / 2
      set s := n % 2
      have hns : n = 2 * q + s := (Nat.div_add_mod n 2).symm
      have hs_cases : s = 0 ∨ s = 1 := by omega
      have h4Z : 4 * (G.edgeFinset.card : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 4 := by
        have h1 : ((4 * G.edgeFinset.card : ℕ) : ℝ) ≤ (((n - 1) ^ 2 + 4 : ℕ) : ℝ) := by
          push_cast [hn_pos]; linarith
        exact_mod_cast (Nat.cast_le.mp h1)
      have ht2 : turanNumber n 2 = q ^ 2 + q * s := by
        rw [turanNumber_two, hns]
        rcases hs_cases with hs0 | hs1
        · rw [hs0, add_zero, mul_zero, add_zero, show (2 * q) ^ 2 = 4 * q ^ 2 by ring,
            Nat.mul_div_right _ (by omega)]
        · rw [hs1, mul_one, show (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring,
            Nat.mul_add_div (by omega)]
          simp
      have hnsZ : (n : ℤ) = 2 * (q : ℤ) + (s : ℤ) := by exact_mod_cast hns
      have hgoalZ : (G.edgeFinset.card : ℤ) + (q : ℤ) ≤ (turanNumber n 2 : ℤ) + 1 := by
        have ht2Z : (turanNumber n 2 : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) * (s : ℤ) := by
          exact_mod_cast ht2
        rw [ht2Z]
        rw [hnsZ] at h4Z
        rcases hs_cases with hs0 | hs1
        · have hs0Z : (s : ℤ) = 0 := by exact_mod_cast hs0
          rw [hs0Z] at h4Z ⊢
          nlinarith
        · have hs1Z : (s : ℤ) = 1 := by exact_mod_cast hs1
          rw [hs1Z] at h4Z ⊢
          nlinarith
      exact_mod_cast hgoalZ
    · obtain ⟨r', hreq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      subst hreq
      have hr'2 : 2 ≤ r' := by omega
      have hr'_pos : 0 < r' := by omega
      have hr1_pos : 0 < r' + 1 := by omega
      have hVne : Nonempty V := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        exact hncol
          ⟨Coloring.mk (fun v ↦ (IsEmpty.false v).elim) (fun {u} ↦ (IsEmpty.false u).elim)⟩
      obtain ⟨x, hxmax⟩ := G.exists_maximal_degree_vertex
      have hxmax_le : ∀ v : V, G.degree v ≤ G.degree x := fun v ↦
        (G.degree_le_maxDegree v).trans_eq hxmax
      set d := G.degree x
      set A := G.neighborFinset x
      set B := Finset.univ \ A
      have hAcard : A.card = d := G.card_neighborFinset_eq_degree x
      have hAB_bip : IsBipartition A B := ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
        (Finset.subset_univ _)⟩
      have hBcard : B.card = n - d := by have h1 := hAB_bip.card_add_card; omega
      have hd_le_n : d ≤ n := by rw [← hAcard]; exact Finset.card_le_univ A
      set q := n / (r' + 1)
      set s := n % (r' + 1)
      have hns : n = q * (r' + 1) + s := (Nat.div_add_mod' n (r' + 1)).symm
      have hn_ge_r2 : r' + 2 ≤ n := by
        by_contra hlt
        let e := Fintype.equivFinOfCardEq (rfl : Fintype.card V = n)
        exact hncol ⟨Coloring.mk (fun v ↦ (e v).castLE (by omega)) fun {u v} huv heq ↦
          G.ne_of_adj huv (e.injective (Fin.ext (by simpa using congrArg Fin.val heq)))⟩
      have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hr1_pos).mpr (by omega)
      by_cases hd_small : d ≤ q * r' - 1
      · have hhand : 2 * G.edgeFinset.card ≤ n * d := by
          rw [← G.sum_degrees_eq_twice_card_edges]
          calc ∑ v : V, G.degree v ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ ↦ hxmax_le v
            _ = n * d := by simp [n]
        have hhand2 : 2 * (G.edgeFinset.card : ℤ) ≤ (n : ℤ) * ((q : ℤ) * (r' : ℤ) - 1) := by
          have h1 : 1 ≤ q * r' := Nat.mul_pos hq_pos hr'_pos
          have h3 : ((2 * G.edgeFinset.card : ℕ) : ℤ) ≤ ((n * (q * r' - 1) : ℕ) : ℤ) :=
            Nat.cast_le.mpr (hhand.trans (Nat.mul_le_mul_left n hd_small))
          push_cast [h1] at h3
          exact h3
        have h2T := two_mul_turanNumber_eq_int (r' + 1) hr1_pos n
        have hnsZ : (n : ℤ) = ((r' : ℤ) + 1) * (q : ℤ) + (s : ℤ) := by
          exact_mod_cast (by linarith : n = (r' + 1) * q + s)
        have hrem :
            0 ≤ (q : ℤ) * (r' : ℤ) * (s : ℤ) + (s : ℤ) ^ 2 + (q : ℤ) * ((r' : ℤ) - 1) + 2 := by
          have : (0 : ℤ) ≤ (r' : ℤ) - 1 := by omega
          positivity
        have hid :
            (n : ℤ) ^ 2 - (((r' : ℤ) + 1) * (q : ℤ) ^ 2 + 2 * (q : ℤ) * (s : ℤ) + (s : ℤ)) +
              2 - 2 * (q : ℤ) - (n : ℤ) * ((q : ℤ) * (r' : ℤ) - 1) =
            (q : ℤ) * (r' : ℤ) * (s : ℤ) + (s : ℤ) ^ 2 + (q : ℤ) * ((r' : ℤ) - 1) + 2 := by
          rw [hnsZ]; ring
        have h2T' :
            2 * (turanNumber n (r' + 1) : ℤ) =
              (n : ℤ) ^ 2 -
                (((r' : ℤ) + 1) * (q : ℤ) ^ 2 + 2 * (q : ℤ) * (s : ℤ) + (s : ℤ)) := h2T
        have hgoalZ : (G.edgeFinset.card : ℤ) + (q : ℤ) ≤ (turanNumber n (r' + 1) : ℤ) + 1 := by
          omega
        exact_mod_cast hgoalZ
      · have hq_le_div : q ≤ d / r' := by
          have h1 := Nat.div_le_div_right (c := r') (by omega : q * r' ≤ d)
          rwa [Nat.mul_div_left q hr'_pos] at h1
        have hcfA : (G.induce (A : Set V)).CliqueFree (r' + 1) := by
          intro C hC
          let C' : Finset V := insert x (C.image Subtype.val)
          have hx_not : x ∉ C.image Subtype.val := by
            rw [Finset.mem_image]
            rintro ⟨y, _, hyx⟩
            have hyA : y.val ∈ G.neighborFinset x := y.property
            exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (hyx ▸ hyA))
          have hC' : G.IsNClique (r' + 1 + 1) C' := by
            refine ⟨?_, ?_⟩
            · intro u hu v hv huv
              simp only [C', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
                Set.mem_image] at hu hv
              rcases hu with hux | ⟨u', hu', rfl⟩ <;> rcases hv with hvx | ⟨v', hv', rfl⟩
              · exact (huv (hux.trans hvx.symm)).elim
              · rw [hux]; exact (G.mem_neighborFinset x v'.val).mp v'.property
              · rw [hvx]; exact ((G.mem_neighborFinset x u'.val).mp u'.property).symm
              · exact hC.isClique hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
            · rw [Finset.card_insert_of_notMem hx_not,
                Finset.card_image_of_injective _ Subtype.val_injective, hC.card_eq]
          exact hcf C' hC'
        by_cases hcolA : (G.induce (A : Set V)).Colorable r'
        · obtain ⟨CA⟩ := hcolA
          exact brouwer_colorable_neighbor_case G hr'2 hcf hncol hxmax_le CA
        · have hIH := ih r' (Nat.lt_succ_self r') hr'2 (G.induce (A : Set V)) hcfA hcolA
          have hcardA : Fintype.card (A : Set V) = d :=
            (Fintype.card_of_subtype A fun _ ↦ Finset.mem_coe).trans hAcard
          rw [hcardA] at hIH
          have hB_edges :
              G.edgeFinset.card ≤ (G.induce (A : Set V)).edgeFinset.card + (n - d) * d := by
            let touchB := G.edgeFinset.filter fun e ↦ ∃ v ∈ B, v ∈ e
            let embA : Sym2 (A : Set V) ↪ Sym2 V :=
              ⟨Sym2.map Subtype.val, fun e₁ e₂ h ↦ by
                induction e₁ using Sym2.ind with | _ a₁ b₁ =>
                induction e₂ using Sym2.ind with | _ a₂ b₂ =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at h
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [Subtype.ext h1, Subtype.ext h2]
                · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]⟩
            have hcovE :
                G.edgeFinset ⊆ touchB ∪ (G.induce (A : Set V)).edgeFinset.map embA := by
              intro e he
              induction e using Sym2.ind with | _ u v =>
              rw [G.mem_edgeFinset] at he
              by_cases huB : u ∈ B
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, u, huB, Sym2.mem_mk_left u v⟩)
              · by_cases hvB : v ∈ B
                · exact Finset.mem_union_left _
                    (Finset.mem_filter.mpr
                      ⟨G.mem_edgeFinset.mpr he, v, hvB, Sym2.mem_mk_right u v⟩)
                · exact Finset.mem_union_right _
                    (Finset.mem_map.mpr ⟨s(⟨u, (hAB_bip.mem_or_mem u).resolve_right huB⟩,
                        ⟨v, (hAB_bip.mem_or_mem v).resolve_right hvB⟩),
                      (G.induce (A : Set V)).mem_edgeFinset.mpr he, rfl⟩)
            have htouch_sub : touchB ⊆ B.biUnion fun v ↦ G.incidenceFinset v := by
              intro e he
              obtain ⟨heE, v, hvB, hve⟩ := Finset.mem_filter.mp he
              exact Finset.mem_biUnion.mpr
                ⟨v, hvB, G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp heE, hve⟩⟩
            have htouch_card : touchB.card ≤ (n - d) * d := by
              calc touchB.card
                  ≤ (B.biUnion fun v ↦ G.incidenceFinset v).card :=
                      Finset.card_le_card htouch_sub
                _ ≤ ∑ v ∈ B, (G.incidenceFinset v).card := Finset.card_biUnion_le
                _ = ∑ v ∈ B, G.degree v :=
                    Finset.sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v
                _ ≤ ∑ _v ∈ B, d := Finset.sum_le_sum fun v _ ↦ hxmax_le v
                _ = (n - d) * d := by simp [hBcard]
            have htotE :
                G.edgeFinset.card ≤ touchB.card + (G.induce (A : Set V)).edgeFinset.card :=
              (Finset.card_le_card hcovE).trans
                ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_map]))
            omega
          have hT_join : turanNumber d r' + (n - d) * d ≤ turanNumber n (r' + 1) :=
            turanNumber_pred_add_mul_le hr'_pos hd_le_n
          change G.edgeFinset.card + n / (r' + 1) ≤ turanNumber n (r' + 1) + 1
          omega

/-- **Brouwer's `r`-partite Turán stability theorem (integer-floor threshold).** For every `r ≥ 2`,
every `K_{r+1}`-free finite graph `G` on `n` vertices with `t_r(n) + 2 ≤ e(G) + ⌊n / r⌋` is
`r`-colorable. -/
theorem colorable_of_cliqueFree_of_turanNumber_sub_div_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 2 ≤ r) (hcf : G.CliqueFree (r + 1))
    (hedge : turanNumber (Fintype.card V) r + 2 ≤ G.edgeFinset.card + Fintype.card V / r) :
    G.Colorable r := by
  by_contra hncol
  have hle := card_edgeFinset_add_div_le_turanNumber_add_one hr G hcf hncol
  omega

/-- **Brouwer's `r`-partite Turán stability theorem (real threshold).** For every `r ≥ 2`, every
`K_{r+1}`-free finite graph `G` on `n` vertices with `e(G) ≥ t_r(n) - n / r + 2` is
`r`-colorable. -/
theorem colorable_of_cliqueFree_of_turanNumber_sub_real_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 2 ≤ r) (hcf : G.CliqueFree (r + 1))
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) - (Fintype.card V : ℝ) / (r : ℝ) + 2 ≤
        (G.edgeFinset.card : ℝ)) :
    G.Colorable r := by
  have hr_pos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hle_div : turanNumber (Fintype.card V) r + 2 - G.edgeFinset.card ≤ Fintype.card V / r := by
    rw [Nat.le_div_iff_mul_le hr_pos]
    have hmulR : ((turanNumber (Fintype.card V) r + 2 - G.edgeFinset.card : ℕ) : ℝ) * (r : ℝ) ≤
        (Fintype.card V : ℝ) := by
      have hsub : ((turanNumber (Fintype.card V) r + 2 - G.edgeFinset.card : ℕ) : ℝ) ≤
          (Fintype.card V : ℝ) / (r : ℝ) := by
        rcases le_or_gt (turanNumber (Fintype.card V) r + 2) G.edgeFinset.card with hle | hgt
        · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
        · rw [Nat.cast_sub hgt.le]; push_cast; linarith
      exact (le_div_iff₀ hrR).mp hsub
    exact_mod_cast hmulR
  exact colorable_of_cliqueFree_of_turanNumber_sub_div_le G hr hcf (by omega)

/-- Sharpness witness for Brouwer's theorem at `r = 2, n = 5`: `cycleGraph 5` is triangle-free,
non-bipartite, and achieves `e(C₅) + ⌊5 / 2⌋ = 5 + 2 = 7 = t₂(5) + 1`. -/
theorem brouwer_sharpness_cycleGraph_five :
    (cycleGraph 5).CliqueFree 3 ∧ ¬ (cycleGraph 5).Colorable 2 ∧
      (cycleGraph 5).edgeFinset.card + Fintype.card (Fin 5) / 2 =
        turanNumber (Fintype.card (Fin 5)) 2 + 1 := by
  refine ⟨cycleGraph_five_cliqueFree_three, not_isBipartite_cycleGraph_five, ?_⟩
  rw [card_edgeFinset_cycleGraph_five, Fintype.card_fin, turanNumber_two]
  decide

end Brouwer

end SimpleGraph
