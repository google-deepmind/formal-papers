module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Bipartite Degree Peeling and Tight BFS Layer Bounds for `C_{2k}`-Free Graphs

This module provides the structural graph-theoretic core for the sharp Naor–Verstraëte (2005)
asymmetric even-cycle Turán bound (`BipartiteEvenCycle`):

1. **Bipartite edge characterization** (`SimpleGraph.isBipartiteWith_coe_iff_edgeFinset`).
2. **Asymmetric bipartite degree peeling** (`SimpleGraph.exists_subset_bipartite_minDegree_ge`):
   if `e(G) > dU * |U| + dW * |W|`, deleting low-degree vertices yields nonempty `U' ⊆ U`,
   `W' ⊆ W` with minimum degrees `≥ dU + 1` in `W'` and `≥ dW + 1` in `U'`.
3. **Tight BFS adjacent-layer edge bound** (`SimpleGraph.card_edgeFinset_induce_bfsLayers_le`):
   in a finite bipartite `C_{2k}`-free graph (`k ≥ 2`), consecutive BFS layers `L_j, L_{j+1}`
   (`1 ≤ j ≤ k - 1`) satisfy
   `e(L_j, L_{j+1}) ≤ (k - 2) * |L_j| + (k - 1) * |L_{j+1}|`.
   Here `(k - 2) + (k - 1) = 2k - 3` is the exact source of Naor–Verstraëte's `(2k - 3)` factor.
4. **BFS ball edge decomposition** (`SimpleGraph.card_edgeFinset_le_bfsBall_add_induce`):
   for `1 ≤ r ≤ k`, deleting `S_r = L_0 ∪ ⋯ ∪ L_{r-1}` leaves a bipartite subgraph on
   `(U \ S_r, W \ S_r)` while removing at most `(2k - 3) * |S_r| + (k - 1) * |L_r|` edges.

## Main declarations

* `SimpleGraph.isBipartiteWith_coe_iff_edgeFinset`: characterization of finite bipartite graphs.
* `SimpleGraph.exists_subset_bipartite_minDegree_ge`: asymmetric bipartite degree peeling.
* `SimpleGraph.card_edgeFinset_induce_bfsLayers_le`: sharp adjacent BFS layer bound.
* `SimpleGraph.card_edgeFinset_le_bfsBall_add_induce`: BFS ball deletion bound for `1 ≤ r ≤ k`.

## References

* Yifan Jing, Akshat Mudgal, *Finding large additive and multiplicative Sidon sets in sets of
  integers*, arXiv:2203.13174 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Bipartite edge condition and asymmetric degree peeling -/

section BipartitePeeling

variable {V : Type*}

/-- A graph `G` is bipartite with finite parts `U, W : Finset V` (`G.IsBipartiteWith U W`) if
and only if `U` and `W` are disjoint and every edge of `G` connects a vertex in `U` to a vertex
in `W`. -/
theorem isBipartiteWith_coe_iff_edgeFinset
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V} :
    G.IsBipartiteWith (U : Set V) (W : Set V) ↔
      Disjoint U W ∧ ∀ e ∈ G.edgeFinset, ∃ u ∈ U, ∃ w ∈ W, e = s(u, w) := by
  classical
  constructor
  · intro h
    refine ⟨disjoint_coe.mp h.disjoint, fun e he ↦ ?_⟩
    rcases e with ⟨a, b⟩
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases h.mem_of_adj he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
  · rintro ⟨hdisj, hedges⟩
    refine ⟨disjoint_coe.mpr hdisj, fun a b hadj ↦ ?_⟩
    have he : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
    obtain ⟨u, hu, w, hw, heq⟩ := hedges s(a, b) he
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hw⟩
    · exact Or.inr ⟨hw, hu⟩

private lemma sum_filter_adj_comm
    (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    ∑ u ∈ U, (W.filter (G.Adj u)).card = ∑ w ∈ W, (U.filter (G.Adj w)).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp [G.adj_comm]

private lemma exists_subset_bipartite_minDegree_ge_aux
    (G : SimpleGraph V) [DecidableRel G.Adj] {dU dW : ℕ} (U W : Finset V)
    (h : dU * U.card + dW * W.card < ∑ u ∈ U, (W.filter (G.Adj u)).card) :
    ∃ U' ⊆ U, ∃ W' ⊆ W, U'.Nonempty ∧ W'.Nonempty ∧
      (∀ u ∈ U', dU + 1 ≤ (W'.filter (G.Adj u)).card) ∧
      (∀ w ∈ W', dW + 1 ≤ (U'.filter (G.Adj w)).card) := by
  classical
  induction hn : U.card + W.card using Nat.strongRecOn generalizing U W with
  | ind n ih =>
    have hUne : U.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      subst hem
      simp at h
    have hWne : W.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      subst hem
      simp at h
    by_cases hUall : ∀ u ∈ U, dU + 1 ≤ (W.filter (G.Adj u)).card
    · by_cases hWall : ∀ w ∈ W, dW + 1 ≤ (U.filter (G.Adj w)).card
      · exact ⟨U, Subset.rfl, W, Subset.rfl, hUne, hWne, hUall, hWall⟩
      · push Not at hWall
        obtain ⟨w, hw, hw_deg⟩ := hWall
        have hW_pos : 1 ≤ W.card := card_pos.mpr hWne
        have hcardW : (W.erase w).card = W.card - 1 := card_erase_of_mem hw
        have hsum_eq : ∑ u ∈ U, (W.filter (G.Adj u)).card =
            (U.filter (G.Adj w)).card + ∑ y ∈ W.erase w, (U.filter (G.Adj y)).card := by
          rw [sum_filter_adj_comm, ← Finset.add_sum_erase W (fun y ↦ (U.filter (G.Adj y)).card) hw]
        have hstrict : dU * U.card + dW * (W.erase w).card <
            ∑ u ∈ U, ((W.erase w).filter (G.Adj u)).card := by
          rw [sum_filter_adj_comm]
          have hdW_eq : dW * W.card = dW * (W.erase w).card + dW := by
            rw [hcardW, ← Nat.mul_add_one, Nat.sub_add_cancel hW_pos]
          omega
        obtain ⟨U', hU', W', hW', hU'ne, hW'ne, hdegU', hdegW'⟩ :=
          ih (U.card + (W.erase w).card) (by omega) U (W.erase w) hstrict rfl
        exact ⟨U', hU', W', hW'.trans (erase_subset w W), hU'ne, hW'ne, hdegU', hdegW'⟩
    · push Not at hUall
      obtain ⟨u, hu, hu_deg⟩ := hUall
      have hU_pos : 1 ≤ U.card := card_pos.mpr hUne
      have hcardU : (U.erase u).card = U.card - 1 := card_erase_of_mem hu
      have hsum_eq : ∑ x ∈ U, (W.filter (G.Adj x)).card =
          (W.filter (G.Adj u)).card + ∑ x ∈ U.erase u, (W.filter (G.Adj x)).card :=
        (Finset.add_sum_erase U (fun x ↦ (W.filter (G.Adj x)).card) hu).symm
      have hstrict : dU * (U.erase u).card + dW * W.card <
          ∑ x ∈ U.erase u, (W.filter (G.Adj x)).card := by
        have hdU_eq : dU * U.card = dU * (U.erase u).card + dU := by
          rw [hcardU, ← Nat.mul_add_one, Nat.sub_add_cancel hU_pos]
        omega
      obtain ⟨U', hU', W', hW', hU'ne, hW'ne, hdegU', hdegW'⟩ :=
        ih ((U.erase u).card + W.card) (by omega) (U.erase u) W hstrict rfl
      exact ⟨U', hU'.trans (erase_subset u U), W', hW', hU'ne, hW'ne, hdegU', hdegW'⟩

/-- **Asymmetric bipartite degree peeling**: if a finite bipartite graph `G` with parts `U, W`
has strictly more than `dU * |U| + dW * |W|` edges, then there exist nonempty subsets `U' ⊆ U`
and `W' ⊆ W` such that every `u ∈ U'` has at least `dU + 1` neighbors in `W'` and every
`w ∈ W'` has at least `dW + 1` neighbors in `U'`. -/
theorem exists_subset_bipartite_minDegree_ge
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {dU dW : ℕ}
    (hcard : dU * U.card + dW * W.card < G.edgeFinset.card) :
    ∃ U' ⊆ U, ∃ W' ⊆ W, U'.Nonempty ∧ W'.Nonempty ∧
      (∀ u ∈ U', dU + 1 ≤ (W'.filter (G.Adj u)).card) ∧
      (∀ w ∈ W', dW + 1 ≤ (U'.filter (G.Adj w)).card) := by
  classical
  have hsum : ∑ u ∈ U, (W.filter (G.Adj u)).card = G.edgeFinset.card := by
    rw [← Finset.card_sigma]
    refine card_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · simp only [mem_sigma, mem_filter] at hp
      exact mem_edgeFinset.mpr hp.2.2
    · simp only [mem_sigma, mem_filter] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact False.elim (Set.disjoint_left.mp hUW.disjoint hp₁.1 (h1 ▸ hp₂.2.1))
    · obtain ⟨u, hu, w, hw, rfl⟩ := (isBipartiteWith_coe_iff_edgeFinset.mp hUW).2 e he
      have hadj : G.Adj u w := mem_edgeFinset.mp he
      exact ⟨⟨u, w⟩, mem_sigma.mpr ⟨hu, mem_filter.mpr ⟨hw, hadj⟩⟩, rfl⟩
  exact exists_subset_bipartite_minDegree_ge_aux G U W (hsum.symm ▸ hcard)

end BipartitePeeling

/-! ### Tight BFS adjacent-layer bound and bichromatic even-cycle closure -/

section TightBfsLayer

variable {V : Type*}

private lemma degree_induce_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ = (S.filter (G.Adj v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ mem_filter.mpr ⟨w.property, (mem_neighborFinset (G.induce (S : Set V)) ⟨v,
      hv⟩ w).mp hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_filter.mp hw).1⟩,
      (mem_neighborFinset (G.induce (S : Set V)) ⟨v, hv⟩ _).mpr (mem_filter.mp hw).2, rfl⟩)

private lemma coloring_fin_two_walk {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    c v = if p.length % 2 = 0 then c u else c u + 1 := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    have hstep : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
    have hadd : ∀ a : Fin 2, (a + 1) + 1 = a := by decide
    rw [ih, hstep _ _ (c.valid hadj), Walk.length_cons]
    by_cases hpar : q.length % 2 = 0
    · have h1 : (q.length + 1) % 2 ≠ 0 := by omega
      simp [hpar, h1]
    · have h1 : (q.length + 1) % 2 = 0 := by omega
      simp [hpar, h1, hadd]

private lemma not_adj_of_edist_eq {G : SimpleGraph V} (hbip : G.IsBipartite)
    {v₀ u v : V} {r : ℕ} (hu : G.edist v₀ u = (r : ℕ∞)) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ¬ G.Adj u v := by
  obtain ⟨c⟩ := hbip
  obtain ⟨pu, hpu⟩ := exists_walk_of_edist_eq_coe hu
  obtain ⟨pv, hpv⟩ := exists_walk_of_edist_eq_coe hv
  intro hadj
  have hcu := coloring_fin_two_walk c pu
  have hcv := coloring_fin_two_walk c pv
  rw [hpu] at hcu; rw [hpv] at hcv
  exact c.valid hadj (hcu.trans hcv.symm)

private lemma edist_neighbor_cases {G : SimpleGraph V} (hbip : G.IsBipartite)
    {v₀ u v : V} {r : ℕ} (hr : 1 ≤ r) (hu : G.edist v₀ u = (r : ℕ∞)) (hadj : G.Adj u v) :
    G.edist v₀ v = ((r - 1 : ℕ) : ℕ∞) ∨ G.edist v₀ v = ((r + 1 : ℕ) : ℕ∞) := by
  have hle1 : G.edist v₀ v ≤ (r : ℕ∞) + 1 := by
    calc G.edist v₀ v ≤ G.edist v₀ u + G.edist u v := G.edist_triangle
      _ = (r : ℕ∞) + 1 := by rw [hu, edist_eq_one_iff_adj.mpr hadj]
  have hne_top : G.edist v₀ v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist v₀ v = (s : ℕ∞) :=
    ⟨(G.edist v₀ v).toNat, (ENat.natCast_toNat hne_top).symm⟩
  have hle2 : (r : ℕ∞) ≤ (s : ℕ∞) + 1 := by
    calc (r : ℕ∞) = G.edist v₀ u := hu.symm
      _ ≤ G.edist v₀ v + G.edist v u := G.edist_triangle
      _ = (s : ℕ∞) + 1 := by rw [hs, edist_eq_one_iff_adj.mpr hadj.symm]
  have hs1 : s ≤ r + 1 := by rw [hs] at hle1; exact_mod_cast hle1
  have hs2 : r ≤ s + 1 := by exact_mod_cast hle2
  have hsne : s ≠ r := fun hsr ↦ not_adj_of_edist_eq hbip hu (hs.trans (by rw [hsr])) hadj
  rcases (by omega : s = r - 1 ∨ s = r + 1) with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

private lemma card_edgeFinset_induce_union_eq_sum [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      ∑ v ∈ A, (B.filter (G.Adj v)).card := by
  classical
  let H : SimpleGraph (A ∪ B : Finset V) := G.induce ((A ∪ B : Finset V) : Set V)
  let A' : Finset (A ∪ B : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ A
  let B' : Finset (A ∪ B : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ B
  have hbip : H.IsBipartiteWith (A' : Set (A ∪ B : Finset V)) (B' : Set (A ∪ B : Finset V)) := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
    · simp only [A', B', mem_coe, mem_filter, mem_univ, true_and] at hxA hxB
      exact Finset.disjoint_left.mp hdisj hxA hxB
    · rcases mem_union.mp x.property with hxA | hxB <;> rcases mem_union.mp y.property with hyA
        | hyB
      · exact False.elim (hA x.val hxA y.val hyA hadj)
      · exact Or.inl ⟨by simp [A', hxA], by simp [B', hyB]⟩
      · exact Or.inr ⟨by simp [B', hxB], by simp [A', hyA]⟩
      · exact False.elim (hB x.val hxB y.val hyB hadj)
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_bij (fun x _ ↦ x.val)
    (fun x hx ↦ by simpa [A'] using hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, mem_union_left B hv⟩, by simp [A', hv], rfl⟩)
    (fun ⟨v, hv⟩ hx ↦ ?_)
  have hvA : v ∈ A := by simpa [A'] using hx
  change (G.induce ((A ∪ B : Finset V) : Set V)).degree ⟨v, hv⟩ = _
  rw [degree_induce_eq_card_filter G (A ∪ B) hv]
  congr 1; ext w
  simp only [mem_filter, mem_union]
  exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left fun hwA ↦ hA v hvA w hwA hadj, hadj⟩,
    fun ⟨hw, hadj⟩ ↦ ⟨Or.inr hw, hadj⟩⟩

private lemma exists_parent_of_edist_eq {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∃ p : V, G.Adj v p ∧ G.edist v₀ p = ((r - 1 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hv
  have hwnil : ¬ w.Nil := fun hnil ↦ by have := hnil.length_eq_zero; omega
  refine ⟨w.penultimate, (w.adj_penultimate hwnil).symm, le_antisymm ?_ ?_⟩
  · simpa [Walk.length_dropLast, hw] using (w.dropLast.edist_le : G.edist v₀ w.penultimate ≤ _)
  · have htri : (r : ℕ∞) ≤ G.edist v₀ w.penultimate + 1 := by
      calc (r : ℕ∞) = G.edist v₀ v := hv.symm
        _ ≤ G.edist v₀ w.penultimate + G.edist w.penultimate v := G.edist_triangle
        _ = G.edist v₀ w.penultimate + 1 := by
            rw [edist_eq_one_iff_adj.mpr (w.adj_penultimate hwnil)]
    cases h : G.edist v₀ w.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri
      have : r ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : r - 1 ≤ s)

private noncomputable def bfsParent (G : SimpleGraph V) (v₀ v : V) : V := by
  classical
  exact if h : ∃ r : ℕ, 1 ≤ r ∧ G.edist v₀ v = (r : ℕ∞) then
    Classical.choose (exists_parent_of_edist_eq h.choose_spec.1 h.choose_spec.2)
  else v₀

private lemma bfsParent_spec {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    G.Adj v (bfsParent G v₀ v) ∧ G.edist v₀ (bfsParent G v₀ v) = ((r - 1 : ℕ) : ℕ∞) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ G.edist v₀ v = (m : ℕ∞) := ⟨r, hr, hv⟩
  have hdef : bfsParent G v₀ v =
      Classical.choose (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2) := by
    dsimp only [bfsParent]
    split_ifs
    rfl
  have heq : hex.choose = r := Nat.cast_injective (hex.choose_spec.2.symm.trans hv)
  rw [hdef]
  have hspec :=
    Classical.choose_spec (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2)
  exact ⟨hspec.1, hspec.2.trans (by rw [heq])⟩

private lemma iterate_bfsParent_edist {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ t : ℕ, t ≤ r → G.edist v₀ ((bfsParent G v₀)^[t] v) = ((r - t : ℕ) : ℕ∞)
  | 0, _ => by simpa using hv
  | t + 1, ht => by
    rw [Function.iterate_succ_apply']
    have hprev := iterate_bfsParent_edist hv t (by omega)
    simpa [show r - t - 1 = r - (t + 1) by omega] using
      (bfsParent_spec (by omega : 1 ≤ r - t) hprev).2

private lemma iterate_bfsParent_adj {G : SimpleGraph V} {v₀ v : V} {r t : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) (ht : t < r) :
    G.Adj ((bfsParent G v₀)^[t] v) ((bfsParent G v₀)^[t + 1] v) := by
  rw [Function.iterate_succ_apply']
  exact (bfsParent_spec (by omega : 1 ≤ r - t) (iterate_bfsParent_edist hv t (by omega))).1

private noncomputable def bfsTreeWalk {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ), t ≤ r → G.Walk ((bfsParent G v₀)^[t] v) v
  | 0, _ => .nil
  | t + 1, ht =>
    .cons (iterate_bfsParent_adj hv (by omega)).symm (bfsTreeWalk hv t (by omega))

private lemma bfsTreeWalk_length {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by rw [bfsTreeWalk, Walk.length_cons, bfsTreeWalk_length hv t (by omega)]

private lemma mem_bfsTreeWalk_support_iff {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r) (z : V),
      z ∈ (bfsTreeWalk hv t ht).support ↔ ∃ s ≤ t, z = (bfsParent G v₀)^[s] v
  | 0, _, z => by simp [bfsTreeWalk]
  | t + 1, ht, z => by
    simp only [bfsTreeWalk, Walk.support_cons, List.mem_cons,
      mem_bfsTreeWalk_support_iff hv t (by omega)]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨t + 1, le_rfl, rfl⟩
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨s, by omega, rfl⟩

private lemma bfsTreeWalk_isPath {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).IsPath
  | 0, _ => .nil
  | t + 1, ht =>
    (bfsTreeWalk_isPath hv t (by omega)).cons fun hmem ↦ by
      obtain ⟨s, hs, heq⟩ := (mem_bfsTreeWalk_support_iff hv t (by omega) _).mp hmem
      have h1 := iterate_bfsParent_edist hv (t + 1) ht
      have h2 := iterate_bfsParent_edist hv s (by omega)
      rw [heq] at h1
      have : r - (t + 1) = r - s := Nat.cast_injective (h1.symm.trans h2)
      omega

private lemma exists_bichromatic_pair_of_walk {α : Type*} {G : SimpleGraph V}
    {A₀ B₀ : Finset V} {col : V → α}
    (hstepA : ∀ u ∈ A₀, ∀ w, G.Adj u w → w ∈ B₀)
    (hstepB : ∀ b ∈ B₀, ∀ w, G.Adj b w → w ∈ A₀)
    (hnoA : ∀ u ∈ A₀, ∀ v ∈ A₀, ¬ G.Adj u v)
    {u₁ u₂ : V} (w : G.Walk u₁ u₂) (hu₁ : u₁ ∈ A₀) (hu₂ : u₂ ∈ A₀)
    (hcol : col u₁ ≠ col u₂) :
    ∃ b ∈ B₀, ∃ x ∈ A₀, ∃ y ∈ A₀, G.Adj x b ∧ G.Adj y b ∧ col x ≠ col y := by
  induction hn : w.length using Nat.strongRecOn generalizing u₁ u₂ with
  | ind n ih =>
    match w with
    | .nil => exact False.elim (hcol rfl)
    | .cons h₁ .nil => exact False.elim (hnoA u₁ hu₁ u₂ hu₂ h₁)
    | .cons (v := b) h₁ (.cons (v := u') h₂ w') =>
      have hb : b ∈ B₀ := hstepA u₁ hu₁ b h₁
      have hu' : u' ∈ A₀ := hstepB b hb u' h₂
      by_cases hne : col u₁ ≠ col u'
      · exact ⟨b, hb, u₁, hu₁, u', hu', h₁, h₂.symm, hne⟩
      · push Not at hne
        exact ih w'.length (by simp [← hn]) w' hu' hu₂ (hne ▸ hcol) rfl

private lemma exists_avoiding_path_of_bipartite_deg [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    {A B S_A : Finset V} (hAB : ∀ u ∈ A, ∀ w, K.Adj u w → w ∈ B)
    (hBA : ∀ b ∈ B, ∀ w, K.Adj b w → w ∈ A)
    (hdisj : Disjoint A B) (hSA : S_A ⊆ A)
    {dA dB : ℕ} (hdegA : ∀ u ∈ A, dA ≤ K.degree u) (hdegB : ∀ b ∈ B, dB ≤ K.degree b)
    {b₀ : V} (hb₀ : b₀ ∈ B) :
    ∀ ℓ : ℕ, (∀ s : ℕ, 2 * s < ℓ → s + S_A.card < dB) →
      (∀ s : ℕ, 2 * s + 1 < ℓ → s + 1 < dA) →
      ∃ (w : V) (q : K.Walk b₀ w), q.IsPath ∧ q.length = ℓ ∧
        (∀ z ∈ q.support, z ∉ S_A) ∧
        (Even ℓ → w ∈ B) ∧ (Odd ℓ → w ∈ A) ∧
        (q.support.toFinset ∩ A).card ≤ (ℓ + 1) / 2 ∧
        (q.support.toFinset ∩ B).card ≤ ℓ / 2 + 1
  | 0, _, _ => by
    have hb₀A : b₀ ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h hb₀
    have hb₀S : b₀ ∉ S_A := fun h ↦ hb₀A (hSA h)
    refine ⟨b₀, .nil, .nil, rfl, fun z hz ↦ ?_, fun _ ↦ hb₀,
      fun h ↦ False.elim (Nat.not_odd_zero h), ?_, ?_⟩
    · rw [Walk.mem_support_nil_iff.mp hz]; exact hb₀S
    · simp [hb₀A]
    · simp [hb₀]
  | ℓ + 1, hs_even, hs_odd => by
    classical
    obtain ⟨w, q, hq, hqlen, hqav, hEven, hOdd, hcntA, hcntB⟩ :=
      exists_avoiding_path_of_bipartite_deg K hAB hBA hdisj hSA hdegA hdegB hb₀ ℓ
        (fun s hs ↦ hs_even s (by omega)) (fun s hs ↦ hs_odd s (by omega))
    by_cases hℓ_even : Even ℓ
    · have hwB : w ∈ B := hEven hℓ_even
      obtain ⟨s, hs⟩ := hℓ_even
      have hℓ_eq : ℓ = 2 * s := by omega
      let F : Finset V := (q.support.toFinset ∩ A) ∪ S_A
      have hF_card : F.card ≤ s + S_A.card := by
        have h1 : F.card ≤ (q.support.toFinset ∩ A).card + S_A.card := card_union_le _ _
        have h2 : (ℓ + 1) / 2 = s := by omega
        omega
      have hs_lt : s + S_A.card < dB := hs_even s (by omega)
      have hne : (K.neighborFinset w \ F).Nonempty := by
        rw [← card_pos]
        have hdegw : dB ≤ (K.neighborFinset w).card := by
          rw [card_neighborFinset_eq_degree]; exact hdegB w hwB
        have hsdiff := Finset.le_card_sdiff F (K.neighborFinset w)
        omega
      obtain ⟨w', hw'⟩ := hne
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw'
      obtain ⟨hadj, hw'F⟩ := hw'
      have hw'A : w' ∈ A := hBA w hwB w' hadj
      have hw'S : w' ∉ S_A := fun h ↦ hw'F (mem_union_right _ h)
      have hw'q : w' ∉ q.support := fun hm ↦
        hw'F (mem_union_left _ (mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hw'A⟩))
      refine ⟨w', q.concat hadj, hq.concat hw'q hadj, by simp [Walk.length_concat, hqlen],
        fun z hz ↦ ?_, fun hev ↦ ?_, fun _ ↦ hw'A, ?_, ?_⟩
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hqav z hz
        · exact hw'S
      · exfalso
        exact absurd hev
          (by rw [hℓ_eq]; exact Nat.not_even_iff_odd.mpr (odd_two_mul_add_one s))
      · have hsupp : (q.concat hadj).support.toFinset = insert w' q.support.toFinset := by
          ext z; simp [Walk.support_concat]
        rw [hsupp, insert_inter_of_mem hw'A]
        exact (card_insert_le _ _).trans (by omega)
      · have hsupp : (q.concat hadj).support.toFinset = insert w' q.support.toFinset := by
          ext z; simp [Walk.support_concat]
        have hw'B : w' ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj hw'A h
        rw [hsupp, insert_inter_of_notMem hw'B]
        exact hcntB.trans (by omega)
    · obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hℓ_even
      have hℓ_eq : ℓ = 2 * s + 1 := hs
      have hwA : w ∈ A := hOdd (Nat.not_even_iff_odd.mp hℓ_even)
      let F : Finset V := q.support.toFinset ∩ B
      have hF_card : F.card ≤ s + 1 := hcntB.trans (by omega)
      have hs_lt : s + 1 < dA := hs_odd s (by omega)
      have hne : (K.neighborFinset w \ F).Nonempty := by
        rw [← card_pos]
        have hdegw : dA ≤ (K.neighborFinset w).card := by
          rw [card_neighborFinset_eq_degree]; exact hdegA w hwA
        have hsdiff := Finset.le_card_sdiff F (K.neighborFinset w)
        omega
      obtain ⟨w', hw'⟩ := hne
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw'
      obtain ⟨hadj, hw'F⟩ := hw'
      have hw'B : w' ∈ B := hAB w hwA w' hadj
      have hw'A : w' ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h hw'B
      have hw'S : w' ∉ S_A := fun h ↦ hw'A (hSA h)
      have hw'q : w' ∉ q.support := fun hm ↦
        hw'F (mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hw'B⟩)
      refine ⟨w', q.concat hadj, hq.concat hw'q hadj, by simp [Walk.length_concat, hqlen],
        fun z hz ↦ ?_, fun _ ↦ hw'B, fun hodd ↦ ?_, ?_, ?_⟩
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hqav z hz
        · exact hw'S
      · exfalso
        have hev : Even (ℓ + 1) := by rw [hℓ_eq]; exact ⟨s + 1, by omega⟩
        exact Nat.not_even_iff_odd.mpr hodd hev
      · have hsupp : (q.concat hadj).support.toFinset = insert w' q.support.toFinset := by
          ext z; simp [Walk.support_concat]
        rw [hsupp, insert_inter_of_notMem hw'A]
        exact hcntA.trans (by omega)
      · have hsupp : (q.concat hadj).support.toFinset = insert w' q.support.toFinset := by
          ext z; simp [Walk.support_concat]
        rw [hsupp, insert_inter_of_mem hw'B]
        exact (card_insert_le _ _).trans (by omega)

private lemma close_bfs_tree_cycle {G : SimpleGraph V} {v₀ rstar u a : V} {j dstar : ℕ}
    (hdstar1 : 1 ≤ dstar) (hdstar_le : dstar ≤ j)
    (hu_ed : G.edist v₀ u = (j : ℕ∞)) (ha_ed : G.edist v₀ a = (j : ℕ∞))
    (hu_anc : (bfsParent G v₀)^[dstar] u = rstar) (ha_anc : (bfsParent G v₀)^[dstar] a = rstar)
    (hcol_ne : (bfsParent G v₀)^[dstar - 1] u ≠ (bfsParent G v₀)^[dstar - 1] a)
    {R : G.Walk u a} (hR_path : R.IsPath)
    (hR_ed : ∀ z ∈ R.support, G.edist v₀ z = (j : ℕ∞) ∨ G.edist v₀ z = ((j + 1 : ℕ) : ℕ∞)) :
    ∃ c : G.Walk rstar rstar, c.IsCycle ∧ c.length = 2 * dstar + R.length := by
  let P : G.Walk rstar a := (bfsTreeWalk ha_ed dstar hdstar_le).copy ha_anc rfl
  let Q : G.Walk rstar u := (bfsTreeWalk hu_ed dstar hdstar_le).copy hu_anc rfl
  have hP_path : P.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (bfsTreeWalk_isPath ha_ed dstar hdstar_le)
  have hQ_path : Q.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (bfsTreeWalk_isPath hu_ed dstar hdstar_le)
  have hP_supp : ∀ z, z ∈ P.support ↔ ∃ s ≤ dstar, z = (bfsParent G v₀)^[s] a := fun z ↦ by
    dsimp only [P]
    rw [Walk.support_copy]
    exact mem_bfsTreeWalk_support_iff ha_ed dstar hdstar_le z
  have hQ_supp : ∀ z, z ∈ Q.support ↔ ∃ s ≤ dstar, z = (bfsParent G v₀)^[s] u := fun z ↦ by
    dsimp only [Q]
    rw [Walk.support_copy]
    exact mem_bfsTreeWalk_support_iff hu_ed dstar hdstar_le z
  have hPQ : ∀ z ∈ P.support, z ∈ Q.support → z = rstar := by
    intro z hzP hzQ
    obtain ⟨s₁, hs₁, rfl⟩ := (hP_supp z).mp hzP
    obtain ⟨s₂, hs₂, heq⟩ := (hQ_supp _).mp hzQ
    have hed1 := iterate_bfsParent_edist ha_ed s₁ (by omega)
    have hed2 := iterate_bfsParent_edist hu_ed s₂ (by omega)
    have hs_eq : s₁ = s₂ := by
      have : j - s₁ = j - s₂ := Nat.cast_injective (hed1.symm.trans (by rw [heq]; exact hed2))
      omega
    subst hs_eq
    rcases eq_or_lt_of_le hs₁ with rfl | hlt
    · exact ha_anc
    · exfalso
      have hsum : (dstar - 1 - s₁) + s₁ = dstar - 1 := by omega
      have hcol_eq : (bfsParent G v₀)^[dstar - 1] a = (bfsParent G v₀)^[dstar - 1] u := by
        rw [← hsum, Function.iterate_add_apply, Function.iterate_add_apply]
        exact congrArg ((bfsParent G v₀)^[dstar - 1 - s₁]) heq
      exact hcol_ne hcol_eq.symm
  have hmeet : ∀ {w : V} (hw : G.edist v₀ w = (j : ℕ∞)) {z : V},
      (∃ s ≤ dstar, z = (bfsParent G v₀)^[s] w) → z ∈ R.support → z = w := by
    rintro w hw z ⟨s, hs, rfl⟩ hzR
    have hed := iterate_bfsParent_edist hw s (by omega)
    rcases hR_ed _ hzR with h1 | h2
    · have : j - s = j := Nat.cast_injective (hed.symm.trans h1)
      simp [show s = 0 by omega]
    · have : j - s = j + 1 := Nat.cast_injective (hed.symm.trans h2)
      omega
  refine ⟨(Q.append R).append P.reverse,
    hP_path.isCycle_append_append_reverse hQ_path hR_path (fun h ↦ hcol_ne (by rw [h])) hPQ
      (fun z hzP hzR ↦ hmeet ha_ed ((hP_supp z).mp hzP) hzR)
      (fun z hzQ hzR ↦ hmeet hu_ed ((hQ_supp z).mp hzQ) hzR), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, P, Q, Walk.length_copy, bfsTreeWalk_length]
  omega

/-- **Tight adjacent BFS layer edge bound**: in a finite bipartite `C_{2k}`-free simple graph `G`
(`2 ≤ k`), for any root `v₀` and `1 ≤ j ≤ k - 1`, the BFS layers
`L r = {v | G.edist v₀ v = r}` satisfy
`e(L_j, L_{j+1}) ≤ (k - 2) * |L_j| + (k - 1) * |L_{j+1}|`. -/
theorem card_edgeFinset_induce_bfsLayers_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (v₀ : V)
    (hfree : (cycleGraph (2 * k)).Free G) :
    let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (r : ℕ∞)
    (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card ≤
      (k - 2) * (L j).card + (k - 1) * (L (j + 1)).card := by
  classical
  intro L
  by_contra hlt
  push Not at hlt
  have hLdisj : Disjoint (L j) (L (j + 1)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv1 hv2
      exact (by omega : j ≠ j + 1) (Nat.cast_injective (hv1.symm.trans hv2))
  have hnoLj : ∀ u ∈ L j, ∀ v ∈ L j, ¬ G.Adj u v := fun u hu v hv ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have hnoLj1 : ∀ u ∈ L (j + 1), ∀ v ∈ L (j + 1), ¬ G.Adj u v := fun u hu v hv ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have hedges_eq := card_edgeFinset_induce_union_eq_sum G hLdisj hnoLj hnoLj1
  obtain ⟨A₁, hA₁L, B₁, hB₁L, ⟨x₀, hx₀A₁⟩, _, hdegA₁, hdegB₁⟩ :=
    exists_subset_bipartite_minDegree_ge_aux G (L j) (L (j + 1)) (hedges_eq ▸ hlt)
  let T₁ : Finset V := A₁ ∪ B₁
  have hx₀T₁ : x₀ ∈ T₁ := mem_union_left B₁ hx₀A₁
  let H₁ : SimpleGraph T₁ := G.induce (T₁ : Set V)
  let T₀ : Finset V := T₁.filter fun v ↦ ∃ hv : v ∈ T₁, H₁.Reachable ⟨x₀, hx₀T₁⟩ ⟨v, hv⟩
  have hT₀T₁ : T₀ ⊆ T₁ := filter_subset _ _
  have hx₀T₀ : x₀ ∈ T₀ := mem_filter.mpr ⟨hx₀T₁, hx₀T₁, Reachable.rfl⟩
  let K₀ : SimpleGraph T₀ := G.induce (T₀ : Set V)
  have hK₀_conn : ∀ u v : T₀, K₀.Reachable u v := by
    have hto : ∀ v : T₀, K₀.Reachable ⟨x₀, hx₀T₀⟩ v := by
      intro ⟨v, hv⟩
      obtain ⟨_, ⟨w⟩⟩ := (mem_filter.mp hv).2
      have hlift : ∀ {a b : T₁} (p : H₁.Walk a b),
          H₁.Reachable ⟨x₀, hx₀T₁⟩ a →
          ∃ (ha : a.val ∈ T₀) (hb : b.val ∈ T₀), K₀.Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
        intro a b p
        induction p with
        | @nil a' =>
          intro ha_r
          have ha : a'.val ∈ T₀ := mem_filter.mpr ⟨a'.property, a'.property, ha_r⟩
          exact ⟨ha, ha, Reachable.rfl⟩
        | @cons a' b' c' hadj q ih =>
          intro ha_r
          obtain ⟨hb, hc, hqr⟩ := ih (ha_r.trans hadj.reachable)
          have ha : a'.val ∈ T₀ := mem_filter.mpr ⟨a'.property, a'.property, ha_r⟩
          have hadjK : K₀.Adj ⟨a'.val, ha⟩ ⟨b'.val, hb⟩ := hadj
          exact ⟨ha, hc, hadjK.reachable.trans hqr⟩
      obtain ⟨_, _, hr⟩ := hlift w Reachable.rfl
      exact hr
    exact fun u v ↦ (hto u).symm.trans (hto v)
  let A₀ : Finset V := T₀ ∩ A₁
  let B₀ : Finset V := T₀ ∩ B₁
  have hdisjAB : Disjoint A₀ B₀ :=
    (hLdisj.mono hA₁L hB₁L).mono inter_subset_right inter_subset_right
  have hA₀_sub : ∀ u ∈ A₀, u ∈ T₀ ∧ G.edist v₀ u = (j : ℕ∞) := fun u hu ↦
    ⟨(mem_inter.mp hu).1, (mem_filter.mp (hA₁L (mem_inter.mp hu).2)).2⟩
  have hT₀_part : ∀ z ∈ T₀, z ∈ A₀ ∨ z ∈ B₀ := fun z hz ↦ by
    rcases mem_union.mp (hT₀T₁ hz) with hzA | hzB
    · exact Or.inl (mem_inter.mpr ⟨hz, hzA⟩)
    · exact Or.inr (mem_inter.mpr ⟨hz, hzB⟩)
  have hstepA : ∀ u ∈ A₀, ∀ w ∈ T₀, G.Adj u w → w ∈ B₀ := fun u hu w hw hadj ↦
    (hT₀_part w hw).resolve_left fun hwA ↦
      hnoLj u (hA₁L (mem_inter.mp hu).2) w (hA₁L (mem_inter.mp hwA).2) hadj
  have hstepB : ∀ b ∈ B₀, ∀ w ∈ T₀, G.Adj b w → w ∈ A₀ := fun b hb w hw hadj ↦
    (hT₀_part w hw).resolve_right fun hwB ↦
      hnoLj1 b (hB₁L (mem_inter.mp hb).2) w (hB₁L (mem_inter.mp hwB).2) hadj
  have hdegK_A : ∀ u ∈ A₀, ∀ hu : u ∈ T₀, k - 1 ≤ K₀.degree ⟨u, hu⟩ := fun u hu huT₀ ↦ by
    obtain ⟨_, hreach⟩ := (mem_filter.mp huT₀).2
    rw [degree_induce_eq_card_filter G T₀ huT₀]
    have hd1 : k - 1 ≤ (B₁.filter (G.Adj u)).card := by
      have := hdegA₁ u (mem_inter.mp hu).2
      omega
    refine hd1.trans (card_le_card fun w hw ↦ ?_)
    rw [mem_filter] at hw ⊢
    exact ⟨mem_filter.mpr ⟨mem_union_right A₁ hw.1, mem_union_right A₁ hw.1,
      hreach.trans (Adj.reachable (G := H₁) hw.2)⟩, hw.2⟩
  have hdegK_B : ∀ b ∈ B₀, ∀ hb : b ∈ T₀, k ≤ K₀.degree ⟨b, hb⟩ := fun b hb hbT₀ ↦ by
    obtain ⟨_, hreach⟩ := (mem_filter.mp hbT₀).2
    rw [degree_induce_eq_card_filter G T₀ hbT₀]
    have hd1 : k ≤ (A₁.filter (G.Adj b)).card := by
      have := hdegB₁ b (mem_inter.mp hb).2
      omega
    refine hd1.trans (card_le_card fun w hw ↦ ?_)
    rw [mem_filter] at hw ⊢
    exact ⟨mem_filter.mpr ⟨mem_union_left B₁ hw.1, mem_union_left B₁ hw.1,
      hreach.trans (Adj.reachable (G := H₁) hw.2)⟩, hw.2⟩
  have hx₀A₀ : x₀ ∈ A₀ := mem_inter.mpr ⟨hx₀T₀, hx₀A₁⟩
  have hA₀_card : k ≤ A₀.card := by
    have hdegx₀ : 1 ≤ K₀.degree ⟨x₀, hx₀T₀⟩ := (by omega : 1 ≤ k - 1).trans (hdegK_A x₀ hx₀A₀ hx₀T₀)
    rw [degree_induce_eq_card_filter G T₀ hx₀T₀] at hdegx₀
    obtain ⟨b, hb⟩ := card_pos.mp hdegx₀
    have hbB₀ : b ∈ B₀ := hstepA x₀ hx₀A₀ b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    have hdegb := hdegK_B b hbB₀ (mem_inter.mp hbB₀).1
    rw [degree_induce_eq_card_filter G T₀ (mem_inter.mp hbB₀).1] at hdegb
    exact hdegb.trans (card_le_card fun w hw ↦ hstepB b hbB₀ w (mem_filter.mp hw).1
      (mem_filter.mp hw).2)
  let P_const : ℕ → Prop := fun t ↦ 1 ≤ t ∧ ∃ r : V, ∀ u ∈ A₀, (bfsParent G v₀)^[t] u = r
  have hPj : P_const j := ⟨hj1, v₀, fun u hu ↦ by
    have hed := iterate_bfsParent_edist (hA₀_sub u hu).2 j le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, edist_eq_zero_iff] at hed
    exact hed.symm⟩
  set dstar : ℕ := Nat.find ⟨j, hPj⟩
  have hdstar_le : dstar ≤ j := Nat.find_min' ⟨j, hPj⟩ hPj
  obtain ⟨hdstar1, rstar, hrstar⟩ := Nat.find_spec ⟨j, hPj⟩
  let col : V → V := fun u ↦ (bfsParent G v₀)^[dstar - 1] u
  have hcol_nonconst : ∃ u₁ ∈ A₀, ∃ u₂ ∈ A₀, col u₁ ≠ col u₂ := by
    rcases eq_or_lt_of_le hdstar1 with hd1 | hd2
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := one_lt_card.mp (by omega : 1 < A₀.card)
      have hd1' : dstar - 1 = 0 := by omega
      exact ⟨u₁, hu₁, u₂, hu₂, by simpa [col, hd1'] using hne⟩
    · by_contra hconst; push Not at hconst
      exact Nat.find_min ⟨j, hPj⟩ (show dstar - 1 < dstar by omega)
        ⟨by omega, col x₀, fun u hu ↦ (hconst x₀ hx₀A₀ u hu).symm⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hcol12⟩ := hcol_nonconst
  let A_sub : Finset T₀ := Finset.univ.filter fun z ↦ z.val ∈ A₀
  let B_sub : Finset T₀ := Finset.univ.filter fun z ↦ z.val ∈ B₀
  have hstepA_sub : ∀ u ∈ A_sub, ∀ w : T₀, K₀.Adj u w → w ∈ B_sub := fun u hu w hadj ↦ by
    simp only [A_sub, B_sub, mem_filter, mem_univ, true_and] at hu ⊢
    exact hstepA u.val hu w.val w.property hadj
  have hstepB_sub : ∀ b ∈ B_sub, ∀ w : T₀, K₀.Adj b w → w ∈ A_sub := fun b hb w hadj ↦ by
    simp only [A_sub, B_sub, mem_filter, mem_univ, true_and] at hb ⊢
    exact hstepB b.val hb w.val w.property hadj
  have hdisj_sub : Disjoint A_sub B_sub :=
    Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      simp only [A_sub, B_sub, mem_filter, mem_univ, true_and] at hzA hzB
      exact Finset.disjoint_left.mp hdisjAB hzA hzB
  have hdegA_sub : ∀ u ∈ A_sub, k - 1 ≤ K₀.degree u := fun u hu ↦
    hdegK_A u.val (mem_filter.mp hu).2 u.property
  have hdegB_sub : ∀ b ∈ B_sub, k ≤ K₀.degree b := fun b hb ↦
    hdegK_B b.val (mem_filter.mp hb).2 b.property
  obtain ⟨w_conn⟩ := hK₀_conn ⟨u₁, (hA₀_sub u₁ hu₁).1⟩ ⟨u₂, (hA₀_sub u₂ hu₂).1⟩
  obtain ⟨b₀, hb₀_sub, x, hx_sub, y, hy_sub, hxb, hyb, hcolxy⟩ :=
    exists_bichromatic_pair_of_walk (col := fun z : T₀ ↦ col z.val) (A₀ := A_sub) (B₀ := B_sub)
      hstepA_sub hstepB_sub
      (fun u hu v hv hadj ↦ by
        have huA : u.val ∈ A₀ := (mem_filter.mp hu).2
        have hvA : v.val ∈ A₀ := (mem_filter.mp hv).2
        exact hnoLj u.val (hA₁L (mem_inter.mp huA).2) v.val (hA₁L (mem_inter.mp hvA).2) hadj)
      w_conn (by simp [A_sub, hu₁]) (by simp [A_sub, hu₂]) hcol12
  let m : ℕ := k - dstar
  have hm1 : 1 ≤ m := by omega
  let S_A : Finset T₀ := if dstar = 1 then {x} else {x, y}
  have hSA_sub : S_A ⊆ A_sub := by
    dsimp only [S_A]
    split_ifs
    · exact singleton_subset_iff.mpr hx_sub
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hx_sub
      · rw [mem_singleton.mp hz']; exact hy_sub
  have hSA_even : ∀ s : ℕ, 2 * s < 2 * m - 1 → s + S_A.card < k := fun s hs ↦ by
    dsimp only [S_A]
    split_ifs with hd1
    · have : S_A.card = 1 := by simp [S_A, hd1]
      have hcard1 : ({x} : Finset T₀).card = 1 := card_singleton x
      omega
    · have : ({x, y} : Finset T₀).card ≤ 2 := card_le_two
      omega
  have hSA_odd : ∀ s : ℕ, 2 * s + 1 < 2 * m - 1 → s + 1 < k - 1 := fun s hs ↦ by omega
  obtain ⟨a_m, q, hq, hqlen, hqav, _, hqOdd, _, _⟩ :=
    exists_avoiding_path_of_bipartite_deg K₀ hstepA_sub hstepB_sub hdisj_sub hSA_sub
      hdegA_sub hdegB_sub hb₀_sub (2 * m - 1) hSA_even hSA_odd
  have ham_sub : a_m ∈ A_sub := hqOdd ⟨m - 1, by omega⟩
  have ham_A₀ : a_m.val ∈ A₀ := (mem_filter.mp ham_sub).2
  obtain ⟨u, hu_not_q, hu_sub, hub, hcol_ua⟩ :
      ∃ u : T₀, u ∉ q.support ∧ u ∈ A_sub ∧ K₀.Adj u b₀ ∧ col u.val ≠ col a_m.val := by
    by_cases hd1 : dstar = 1
    · have hx_not : x ∉ q.support := fun hm ↦ hqav x hm (by simp [S_A, hd1])
      have hxa : x ≠ a_m := fun h ↦ hqav x (h ▸ q.end_mem_support) (by simp [S_A, hd1])
      have hcol_ne : col x.val ≠ col a_m.val := by
        simpa [col, hd1] using fun heq ↦ hxa (Subtype.ext heq)
      exact ⟨x, hx_not, hx_sub, hxb, hcol_ne⟩
    · have hx_not : x ∉ q.support := fun hm ↦ hqav x hm (by simp [S_A, hd1])
      have hy_not : y ∉ q.support := fun hm ↦ hqav y hm (by simp [S_A, hd1])
      by_cases h1 : col x.val ≠ col a_m.val
      · exact ⟨x, hx_not, hx_sub, hxb, h1⟩
      · push Not at h1
        exact ⟨y, hy_not, hy_sub, hyb, fun h2 ↦ hcolxy (h1.trans h2.symm)⟩
  have hu_A₀ : u.val ∈ A₀ := (mem_filter.mp hu_sub).2
  let emb : K₀ →g G := ⟨Subtype.val, fun h ↦ h⟩
  let R : G.Walk u.val a_m.val := (Walk.cons hub q).map emb
  have hR_len : R.length = 2 * m := by
    dsimp only [R]; rw [Walk.length_map, Walk.length_cons, hqlen]; omega
  have hR_supp : ∀ z ∈ R.support, z ∈ L j ∪ L (j + 1) := fun z hz ↦ by
    dsimp only [R] at hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨z', _, rfl⟩ := hz
    rcases hT₀_part z'.val z'.property with hzA | hzB
    · exact mem_union_left _ (hA₁L (mem_inter.mp hzA).2)
    · exact mem_union_right _ (hB₁L (mem_inter.mp hzB).2)
  have hR_path : R.IsPath := (hq.cons hu_not_q).map Subtype.val_injective
  have hR_ed : ∀ z ∈ R.support, G.edist v₀ z = (j : ℕ∞) ∨ G.edist v₀ z = ((j + 1 : ℕ) : ℕ∞) := by
    intro z hz
    rcases mem_union.mp (hR_supp z hz) with h1 | h2
    · exact Or.inl (mem_filter.mp h1).2
    · exact Or.inr (mem_filter.mp h2).2
  obtain ⟨c, hc, hclen⟩ := close_bfs_tree_cycle hdstar1 hdstar_le
    (hA₀_sub u.val hu_A₀).2 (hA₀_sub a_m.val ham_A₀).2 (hrstar u.val hu_A₀) (hrstar a_m.val ham_A₀)
    hcol_ua hR_path hR_ed
  have hcopy : cycleGraph (2 * k) ⊑ G :=
    (cycleGraph_isContained_iff (by omega : 2 < 2 * k)).mpr ⟨rstar, c, hc, by omega⟩
  exact hfree hcopy

/-- **BFS ball deletion edge bound**: in a finite bipartite `C_{2k}`-free simple graph `G`
(`2 ≤ k`), for any root `v₀` and `1 ≤ r ≤ k`, letting
`L t := {v | G.edist v₀ v = t}` and `S := (Finset.range r).biUnion L`, we have
`G.edgeFinset.card ≤ (2 * k - 3) * S.card + (k - 1) * (L r).card +`
`(G.induce (Finset.univ \ S)).edgeFinset.card`. -/
theorem card_edgeFinset_le_bfsBall_add_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k) (v₀ : V)
    (hfree : (cycleGraph (2 * k)).Free G) :
    let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
    let S : Finset V := (Finset.range r).biUnion L
    G.edgeFinset.card ≤
      (2 * k - 3) * S.card + (k - 1) * (L r).card +
        (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card := by
  classical
  intro L S
  have hLdisj : ∀ a b : ℕ, a ≠ b → Disjoint (L a) (L b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv1 hv2
      exact hab (Nat.cast_injective (hv1.symm.trans hv2))
  have hLdisj_pair : (Finset.range r : Set ℕ).PairwiseDisjoint L :=
    fun a _ b _ hab ↦ hLdisj a b hab
  have hS_card : S.card = ∑ t ∈ Finset.range r, (L t).card :=
    Finset.card_biUnion hLdisj_pair
  have hL0 : L 0 = {v₀} := by
    ext v
    simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
      edist_eq_zero_iff]
    exact eq_comm
  have hL01_card :
      (G.induce ((L 0 ∪ L 1 : Finset V) : Set V)).edgeFinset.card = (L 1).card := by
    have hno0 : ∀ x ∈ L 0, ∀ y ∈ L 0, ¬ G.Adj x y := fun x hx y hy ↦
      not_adj_of_edist_eq hbip (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hno1 : ∀ x ∈ L 1, ∀ y ∈ L 1, ¬ G.Adj x y := fun x hx y hy ↦
      not_adj_of_edist_eq hbip (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [card_edgeFinset_induce_union_eq_sum G (hLdisj 0 1 (by omega)) hno0 hno1, hL0,
      Finset.sum_singleton]
    congr 1; ext w
    simp only [L, mem_filter, mem_univ, true_and, Nat.cast_one]
    exact ⟨And.left, fun h ↦ ⟨h, edist_eq_one_iff_adj.mp h⟩⟩
  -- Partition `G.edgeFinset` into edges entirely outside `S` and edges in `L j ∪ L (j + 1)`.
  let E_layer : ℕ → Finset (Sym2 V) := fun j ↦
    ((G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset).map
      ⟨Sym2.map Subtype.val, fun a b h ↦ by
        rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; simpa [Sym2.eq_iff] using h⟩
  let E_out : Finset (Sym2 V) :=
    ((G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset).map
      ⟨Sym2.map Subtype.val, fun a b h ↦ by
        rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; simpa [Sym2.eq_iff] using h⟩
  have hE_sub : G.edgeFinset ⊆ E_out ∪ (Finset.range r).biUnion E_layer := by
    intro e he
    rcases e with ⟨u, w⟩
    have hadj : G.Adj u w := mem_edgeFinset.mp he
    by_cases huS : u ∈ S
    · obtain ⟨j, hjr, huj⟩ := mem_biUnion.mp huS
      rw [mem_range] at hjr
      have huj_ed : G.edist v₀ u = (j : ℕ∞) := (mem_filter.mp huj).2
      by_cases hj0 : j = 0
      · subst hj0
        have hu0 : u = v₀ := by simpa [hL0] using huj
        have hadj' : G.Adj v₀ w := hu0 ▸ hadj
        have hw1 : w ∈ L 1 := by
          simp only [L, mem_filter, mem_univ, true_and, Nat.cast_one]
          exact edist_eq_one_iff_adj.mpr hadj'
        refine mem_union_right _ (mem_biUnion.mpr ⟨0, mem_range.mpr hr1, mem_map.mpr ?_⟩)
        refine ⟨s(⟨u, mem_union_left _ huj⟩, ⟨w, mem_union_right _ hw1⟩), ?_, rfl⟩
        simpa [mem_edgeFinset] using hadj
      · rcases edist_neighbor_cases hbip (by omega : 1 ≤ j) huj_ed hadj with hw_prev | hw_next
        · have hwL : w ∈ L (j - 1) := mem_filter.mpr ⟨mem_univ _, hw_prev⟩
          have hj_eq : j - 1 + 1 = j := by omega
          refine mem_union_right _
            (mem_biUnion.mpr ⟨j - 1, mem_range.mpr (by omega), mem_map.mpr ?_⟩)
          refine ⟨s(⟨u, mem_union_right _ (hj_eq ▸ huj)⟩, ⟨w, mem_union_left _ hwL⟩), ?_, rfl⟩
          simpa [mem_edgeFinset] using hadj
        · have hwL : w ∈ L (j + 1) := mem_filter.mpr ⟨mem_univ _, hw_next⟩
          refine mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hjr, mem_map.mpr ?_⟩)
          refine ⟨s(⟨u, mem_union_left _ huj⟩, ⟨w, mem_union_right _ hwL⟩), ?_, rfl⟩
          simpa [mem_edgeFinset] using hadj
    · by_cases hwS : w ∈ S
      · obtain ⟨j, hjr, hwj⟩ := mem_biUnion.mp hwS
        rw [mem_range] at hjr
        have hwj_ed : G.edist v₀ w = (j : ℕ∞) := (mem_filter.mp hwj).2
        by_cases hj0 : j = 0
        · subst hj0
          have hw0 : w = v₀ := by simpa [hL0] using hwj
          have hadj' : G.Adj v₀ u := hw0 ▸ hadj.symm
          have hu1 : u ∈ L 1 := by
            simp only [L, mem_filter, mem_univ, true_and, Nat.cast_one]
            exact edist_eq_one_iff_adj.mpr hadj'
          refine mem_union_right _ (mem_biUnion.mpr ⟨0, mem_range.mpr hr1, mem_map.mpr ?_⟩)
          refine ⟨s(⟨u, mem_union_right _ hu1⟩, ⟨w, mem_union_left _ hwj⟩), ?_, rfl⟩
          simpa [mem_edgeFinset] using hadj
        · rcases edist_neighbor_cases hbip (by omega : 1 ≤ j) hwj_ed hadj.symm with
            hu_prev | hu_next
          · have huL : u ∈ L (j - 1) := mem_filter.mpr ⟨mem_univ _, hu_prev⟩
            have hj_eq : j - 1 + 1 = j := by omega
            refine mem_union_right _
              (mem_biUnion.mpr ⟨j - 1, mem_range.mpr (by omega), mem_map.mpr ?_⟩)
            refine ⟨s(⟨u, mem_union_left _ huL⟩, ⟨w, mem_union_right _ (hj_eq ▸ hwj)⟩), ?_, rfl⟩
            simpa [mem_edgeFinset] using hadj
          · have huL : u ∈ L (j + 1) := mem_filter.mpr ⟨mem_univ _, hu_next⟩
            refine mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hjr, mem_map.mpr ?_⟩)
            refine ⟨s(⟨u, mem_union_right _ huL⟩, ⟨w, mem_union_left _ hwj⟩), ?_, rfl⟩
            simpa [mem_edgeFinset] using hadj
      · refine mem_union_left _ (mem_map.mpr ?_)
        refine ⟨s(⟨u, mem_sdiff.mpr ⟨mem_univ _, huS⟩⟩, ⟨w, mem_sdiff.mpr ⟨mem_univ _, hwS⟩⟩),
          ?_, rfl⟩
        simpa [mem_edgeFinset] using hadj
  have hE_card : G.edgeFinset.card ≤
      (∑ j ∈ Finset.range r, (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card) +
        (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card := by
    have h1 : G.edgeFinset.card ≤ (E_out ∪ (Finset.range r).biUnion E_layer).card :=
      card_le_card hE_sub
    have h2 : (E_out ∪ (Finset.range r).biUnion E_layer).card ≤
        E_out.card + ((Finset.range r).biUnion E_layer).card := card_union_le _ _
    have h3 : ((Finset.range r).biUnion E_layer).card ≤ ∑ j ∈ Finset.range r, (E_layer j).card :=
      card_biUnion_le
    have hEout : E_out.card = (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card :=
      card_map _
    have hElayer : ∀ j, (E_layer j).card =
        (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card := fun j ↦ card_map _
    simp_rw [hElayer] at h3
    omega
  have hsum_layers :
      ∑ j ∈ Finset.range r, (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card ≤
        (2 * k - 3) * S.card + (k - 1) * (L r).card := by
    rw [hS_card]
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp only [Finset.sum_range_one, hL01_card, hL0, card_singleton]
      have hk1 : 1 ≤ k - 1 := by omega
      have hk2 : 1 ≤ 2 * k - 3 := by omega
      rcases eq_or_ne (L 1).card 0 with h0 | hne
      · rw [h0]; omega
      · have hL1pos : 1 ≤ (L 1).card := Nat.pos_of_ne_zero hne
        have hmul : 1 * (L 1).card ≤ (k - 1) * (L 1).card := Nat.mul_le_mul_right _ hk1
        omega
    · have hsplit :
          ∑ j ∈ Finset.range r,
              (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card =
            (G.induce ((L 0 ∪ L 1 : Finset V) : Set V)).edgeFinset.card +
              ∑ j ∈ Finset.Ico 1 r,
                (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ r), Finset.sum_range_one]
      have hico_le :
          ∑ j ∈ Finset.Ico 1 r,
              (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card ≤
            ∑ j ∈ Finset.Ico 1 r, ((k - 2) * (L j).card + (k - 1) * (L (j + 1)).card) :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact card_edgeFinset_induce_bfsLayers_le G hbip hk hj.1 (by omega) v₀ hfree
      have htele :
          (L 1).card + ∑ j ∈ Finset.Ico 1 r, ((k - 2) * (L j).card + (k - 1) * (L (j + 1)).card) ≤
            (2 * k - 3) * (∑ t ∈ Finset.range r, (L t).card) + (k - 1) * (L r).card := by
        have hsum_split :
            ∑ j ∈ Finset.Ico 1 r, ((k - 2) * (L j).card + (k - 1) * (L (j + 1)).card) =
              (k - 2) * (∑ j ∈ Finset.Ico 1 r, (L j).card) +
                (k - 1) * (∑ j ∈ Finset.Ico 1 r, (L (j + 1)).card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hshift :
            ∑ j ∈ Finset.Ico 1 r, (L (j + 1)).card =
              ∑ t ∈ Finset.Ico 2 (r + 1), (L t).card := by
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun t ht ↦ ⟨t - 1, by rw [Finset.mem_Ico] at ht ⊢; omega,
              by rw [Finset.mem_Ico] at ht; omega⟩)
            (fun _ _ ↦ rfl)
        have hIco1 : ∑ t ∈ Finset.Ico 1 r, (L t).card =
            (L 1).card + ∑ t ∈ Finset.Ico 2 r, (L t).card := by
          rw [Finset.sum_eq_sum_Ico_succ_bot hr2]
        have hIco2 : ∑ t ∈ Finset.Ico 2 (r + 1), (L t).card =
            (∑ t ∈ Finset.Ico 2 r, (L t).card) + (L r).card := by
          rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ r)]
        have hrange_eq : ∑ t ∈ Finset.range r, (L t).card =
            (L 0).card + (L 1).card + ∑ t ∈ Finset.Ico 2 r, (L t).card := by
          rw [← Finset.sum_range_add_sum_Ico _ hr2,
            show Finset.range 2 = {0, 1} from rfl,
            Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        rw [hsum_split, hshift, hIco1, hIco2, hrange_eq]
        have hk_id1 : 1 + (k - 2) = k - 1 := by omega
        have hk_id2 : k - 1 ≤ 2 * k - 3 := by omega
        have hk_id3 : (k - 2) + (k - 1) = 2 * k - 3 := by omega
        set mid := ∑ t ∈ Finset.Ico 2 r, (L t).card
        calc (L 1).card + ((k - 2) * ((L 1).card + mid) + (k - 1) * (mid + (L r).card))
            = (1 + (k - 2)) * (L 1).card + ((k - 2) + (k - 1)) * mid + (k - 1) * (L r).card := by
                ring
          _ = (k - 1) * (L 1).card + (2 * k - 3) * mid + (k - 1) * (L r).card := by
                rw [hk_id1, hk_id3]
          _ ≤ (2 * k - 3) * (L 1).card + (2 * k - 3) * mid + (k - 1) * (L r).card := by
                gcongr
          _ ≤ (2 * k - 3) * ((L 0).card + (L 1).card + mid) + (k - 1) * (L r).card := by
                nlinarith
      rw [hsplit, hL01_card]
      exact (Nat.add_le_add_left hico_le _).trans htele
  omega

/-- Restricting a finite bipartite graph `G` with parts `U, W` to `(U ∪ W : Finset V)` yields a
graph on a `Fintype` vertex subtype with the same edge count, matching part sizes,
and `C_m`-freeness. -/
theorem exists_fintype_bipartite_eq_edgeFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) :
    let H := G.induce ((U ∪ W : Finset V) : Set V)
    let A : Finset (U ∪ W : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ U
    let B : Finset (U ∪ W : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ W
    H.IsBipartiteWith (A : Set _) (B : Set _) ∧
      A.card = U.card ∧ B.card = W.card ∧
      H.edgeFinset.card = G.edgeFinset.card ∧
      ∀ {m : ℕ}, (cycleGraph m).Free G → (cycleGraph m).Free H := by
  classical
  intro H A B
  have hdisjUW : Disjoint U W := disjoint_coe.mp hUW.disjoint
  have hAB : H.IsBipartiteWith (A : Set _) (B : Set _) := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
    · simp only [A, B, mem_coe, mem_filter, mem_univ, true_and] at hxA hxB
      exact Finset.disjoint_left.mp hdisjUW hxA hxB
    · rcases hUW.mem_of_adj hadj with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
      · exact Or.inl ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ x, hxU⟩),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ y, hyW⟩)⟩
      · exact Or.inr ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ x, hxW⟩),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ y, hyU⟩)⟩
  have hA_card : A.card = U.card := card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, mem_union_left W hu⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
  have hB_card : B.card = W.card := card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, mem_union_right U hw⟩, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
  have hE_card : H.edgeFinset.card = G.edgeFinset.card := by
    refine card_bij (fun e _ ↦ Sym2.map Subtype.val e)
      (fun e he ↦ ?_) (fun a _ b _ h ↦ ?_) (fun e he ↦ ?_)
    · rcases e with ⟨x, y⟩
      rw [mem_edgeFinset] at he ⊢
      exact he
    · rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
      simpa [Sym2.eq_iff] using h
    · rcases e with ⟨x, y⟩
      have hadj : G.Adj x y := mem_edgeFinset.mp he
      have hx_mem : x ∈ U ∪ W := by
        rcases hUW.mem_of_adj hadj with ⟨hxU, _⟩ | ⟨hxW, _⟩
        · exact mem_union_left W hxU
        · exact mem_union_right U hxW
      have hy_mem : y ∈ U ∪ W := by
        rcases hUW.mem_of_adj hadj with ⟨_, hyW⟩ | ⟨_, hyU⟩
        · exact mem_union_right U hyW
        · exact mem_union_left W hyU
      refine ⟨s(⟨x, hx_mem⟩, ⟨y, hy_mem⟩), ?_, rfl⟩
      rw [mem_edgeFinset]; exact hadj
  refine ⟨hAB, hA_card, hB_card, hE_card, fun hfree ⟨f⟩ ↦
    hfree ⟨(Copy.induce G ((U ∪ W : Finset V) : Set V)).comp f⟩⟩

private lemma walk_parity_mem_parts {G : SimpleGraph V} {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {u v : V} (p : G.Walk u v) :
    (u ∈ U → (Even p.length → v ∈ U) ∧ (Odd p.length → v ∈ W)) ∧
      (u ∈ W → (Even p.length → v ∈ W) ∧ (Odd p.length → v ∈ U)) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    constructor
    · intro ha
      have hb : b ∈ W := hUW.mem_of_mem_adj ha hadj
      have hq := ih.2 hb
      rw [Walk.length_cons]
      exact ⟨fun hev ↦ hq.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)),
        fun hodd ↦ hq.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))⟩
    · intro ha
      have hb : b ∈ U := hUW.symm.mem_of_mem_adj ha hadj
      have hq := ih.1 hb
      rw [Walk.length_cons]
      exact ⟨fun hev ↦ hq.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)),
        fun hodd ↦ hq.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))⟩

/-- **Bipartite BFS ball deletion lemma**: in a finite `C_{2k}`-free bipartite graph `G`
(`2 ≤ k`) with parts `U, W` and root `v₀ ∈ U`, for every `1 ≤ r ≤ k`, the BFS layers `L t`
alternate between `U` and `W`, and deleting `S = L 0 ∪ ⋯ ∪ L (r - 1)` leaves a `C_{2k}`-free
bipartite graph `G'` on `(U \ S, W \ S)` satisfying
`e(G) ≤ (2 * k - 3) * |S| + (k - 1) * |L r| + e(G')` with `1 ≤ |S ∩ U|`. -/
theorem card_edgeFinset_le_bfsBall_add_parts [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V))
    {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k) {v₀ : V} (hv₀ : v₀ ∈ U)
    (hfree : (cycleGraph (2 * k)).Free G) :
    let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
    let S : Finset V := (Finset.range r).biUnion L
    let H := G.induce ((Finset.univ \ S : Finset V) : Set V)
    let U' : Finset (Finset.univ \ S : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ U \ S
    let W' : Finset (Finset.univ \ S : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ W \ S
    (∀ t, Even t → L t ⊆ U) ∧ (∀ t, Odd t → L t ⊆ W) ∧
      1 ≤ (S ∩ U).card ∧
      S.card = (S ∩ U).card + (S ∩ W).card ∧
      U'.card + (S ∩ U).card = U.card ∧
      W'.card + (S ∩ W).card = W.card ∧
      H.IsBipartiteWith (U' : Set _) (W' : Set _) ∧
      (cycleGraph (2 * k)).Free H ∧
      G.edgeFinset.card ≤ (2 * k - 3) * S.card + (k - 1) * (L r).card + H.edgeFinset.card := by
  classical
  intro L S H U' W'
  have hLeven : ∀ t, Even t → L t ⊆ U := fun t ht v hv ↦ by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_filter.mp hv).2
    exact (walk_parity_mem_parts hUW p).1 hv₀ |>.1 (hp ▸ ht)
  have hLodd : ∀ t, Odd t → L t ⊆ W := fun t ht v hv ↦ by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_filter.mp hv).2
    exact (walk_parity_mem_parts hUW p).1 hv₀ |>.2 (hp ▸ ht)
  have hSsub : S ⊆ U ∪ W := by
    intro v hv
    obtain ⟨t, _, hvt⟩ := mem_biUnion.mp hv
    by_cases ht : Even t
    · exact mem_union_left W (hLeven t ht hvt)
    · exact mem_union_right U (hLodd t (Nat.not_even_iff_odd.mp ht) hvt)
  have hv₀S : v₀ ∈ S := mem_biUnion.mpr ⟨0, mem_range.mpr hr1,
    mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hSU_pos : 1 ≤ (S ∩ U).card := card_pos.mpr ⟨v₀, mem_inter.mpr ⟨hv₀S, hv₀⟩⟩
  have hdisjUW : Disjoint U W := disjoint_coe.mp hUW.disjoint
  have hS_eq : S = (S ∩ U) ∪ (S ∩ W) := by
    ext v; simp only [mem_union, mem_inter]
    constructor
    · intro hv
      rcases mem_union.mp (hSsub hv) with hU | hW
      · exact Or.inl ⟨hv, hU⟩
      · exact Or.inr ⟨hv, hW⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hS_card : S.card = (S ∩ U).card + (S ∩ W).card := by
    conv_lhs => rw [hS_eq]
    exact card_union_of_disjoint (hdisjUW.mono inter_subset_right inter_subset_right)
  have hU'_eq : U'.card = (U \ S).card := card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hu).2⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
  have hW'_eq : W'.card = (W \ S).card := card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
  have hU_part : U'.card + (S ∩ U).card = U.card := by
    rw [hU'_eq, inter_comm]; exact card_sdiff_add_card_inter U S
  have hW_part : W'.card + (S ∩ W).card = W.card := by
    rw [hW'_eq, inter_comm]; exact card_sdiff_add_card_inter W S
  have hH_bip : H.IsBipartiteWith (U' : Set _) (W' : Set _) := by
    refine ⟨Set.disjoint_left.mpr fun x hxU hxW ↦ ?_, fun x y hadj ↦ ?_⟩
    · simp only [U', W', mem_coe, mem_filter, mem_univ, true_and, mem_sdiff] at hxU hxW
      exact Finset.disjoint_left.mp hdisjUW hxU.1 hxW.1
    · have hxS : x.val ∉ S := (mem_sdiff.mp x.property).2
      have hyS : y.val ∉ S := (mem_sdiff.mp y.property).2
      rcases hUW.mem_of_adj hadj with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
      · exact Or.inl ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hxU, hxS⟩⟩),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hyW, hyS⟩⟩)⟩
      · exact Or.inr ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hxW, hxS⟩⟩),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hyU, hyS⟩⟩)⟩
  have hH_free : (cycleGraph (2 * k)).Free H := fun ⟨f⟩ ↦
    hfree ⟨(Copy.induce G ((Finset.univ \ S : Finset V) : Set V)).comp f⟩
  exact ⟨hLeven, hLodd, hSU_pos, hS_card, hU_part, hW_part, hH_bip, hH_free,
    card_edgeFinset_le_bfsBall_add_induce G hUW.isBipartite hk hr1 hrk v₀ hfree⟩

/-- Deleting a vertex `v` from a finite simple graph removes `G.degree v` edges. -/
theorem card_edgeFinset_erase_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset.card + G.degree v =
      G.edgeFinset.card := by
  let e : (G.induce ((Finset.univ.erase v : Finset V) : Set V)) ≃g
      G.induce ({v}ᶜ : Set V) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y, by simpa [Finset.mem_erase] using hy⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨y, Finset.mem_erase.mpr ⟨by simpa using hy, mem_univ y⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 : (G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset.card =
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card := e.card_edgeFinset_eq
  have h2 := card_edgeFinset_induce_compl_singleton G v
  have h3 := card_edgeFinset_deleteIncidenceSet G v
  have heq_inst : ∀ (H : SimpleGraph ({v}ᶜ : Set V)) (i₁ i₂ : Fintype H.edgeSet),
      (@edgeFinset _ H i₁).card = (@edgeFinset _ H i₂).card := fun _ _ _ ↦
    congrArg Finset.card (by ext a; simp only [mem_edgeFinset])
  have h1' : (G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset.card =
      (G.deleteIncidenceSet v).edgeFinset.card := by
    rw [h1, ← h2]
  rw [h1', h3]
  have hle : G.degree v ≤ G.edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card (G.incidenceFinset_subset v)
  exact Nat.sub_add_cancel hle

/-- In a finite bipartite graph `G` with nonempty part `U` and `B < e(G)`, some vertex in `U`
has degree strictly greater than `B / |U|`. -/
theorem exists_vertex_degree_gt_of_sum_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) (hU : U.Nonempty)
    {B : ℝ} (hB : B < (G.edgeFinset.card : ℝ)) :
    ∃ v₀ ∈ U, B / (U.card : ℝ) < (G.degree v₀ : ℝ) := by
  classical
  have hdisj : Disjoint U W := disjoint_coe.mp hUW.disjoint
  have hsum : ∑ u ∈ U, G.degree u = G.edgeFinset.card := by
    simp_rw [← card_neighborFinset_eq_degree]
    rw [← Finset.card_sigma]
    refine card_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · simp only [mem_sigma, mem_neighborFinset] at hp
      exact mem_edgeFinset.mpr hp.2
    · simp only [mem_sigma, mem_neighborFinset] at hp₁ hp₂
      have hw₂ : p₂.snd ∈ (W : Set V) := hUW.mem_of_mem_adj (mem_coe.mpr hp₂.1) hp₂.2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1 (h1 ▸ hw₂))
    · obtain ⟨u, hu, w, hw, rfl⟩ := (isBipartiteWith_coe_iff_edgeFinset.mp hUW).2 e he
      have hadj : G.Adj u w := mem_edgeFinset.mp he
      exact ⟨⟨u, w⟩, mem_sigma.mpr ⟨hu, (mem_neighborFinset G u w).mpr hadj⟩, rfl⟩
  have hsumR : ∑ u ∈ U, (G.degree u : ℝ) = (G.edgeFinset.card : ℝ) := by exact_mod_cast hsum
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  have hB_eq : ∑ _u ∈ U, (B / (U.card : ℝ)) = B := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hU_pos.ne']
  exact Finset.exists_lt_of_sum_lt (by rw [hB_eq, hsumR]; exact hB)

/-- Degree sum over BFS layer `L i` (`1 ≤ i ≤ k - 1`) in a finite bipartite `C_{2k}`-free
graph (`3 ≤ k`) satisfies
`∑ v ∈ L i, deg v ≤ (k - 2) * |L (i - 1)| + (2 * k - 3) * |L i| + (k - 1) * |L (i + 1)|`. -/
theorem bfsLayer_deg_sum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) (v₀ : V)
    (hfree : (cycleGraph (2 * k)).Free G) :
    let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
    ∑ v ∈ L i, G.degree v ≤
      (k - 2) * (L (i - 1)).card + (2 * k - 3) * (L i).card + (k - 1) * (L (i + 1)).card := by
  classical
  intro L
  have hLdisj : ∀ a b : ℕ, a ≠ b → Disjoint (L a) (L b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv1 hv2
      exact hab (Nat.cast_injective (hv1.symm.trans hv2))
  have hno : ∀ t : ℕ, ∀ x ∈ L t, ∀ y ∈ L t, ¬ G.Adj x y := fun t x hx y hy ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hx).2 (mem_filter.mp hy).2
  let ePrev : ℕ := ∑ v ∈ L i, ((L (i - 1)).filter (G.Adj v)).card
  let eNext : ℕ := ∑ v ∈ L i, ((L (i + 1)).filter (G.Adj v)).card
  have hsum_deg : ∑ v ∈ L i, G.degree v = ePrev + eNext := by
    symm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_ed : G.edist v₀ v = (i : ℕ∞) := (mem_filter.mp hv).2
    have hd_sub : Disjoint ((L (i - 1)).filter (G.Adj v)) ((L (i + 1)).filter (G.Adj v)) :=
      (hLdisj (i - 1) (i + 1) (by omega)).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint hd_sub, ← card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [mem_union, mem_filter, mem_neighborFinset]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hadj ↦ ?_⟩
    rcases edist_neighbor_cases hbip hi1 hv_ed hadj with hw | hw
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hadj⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hadj⟩
  have hadj_sum : ∀ a b : ℕ, a ≠ b →
      ∑ v ∈ L a, ((L b).filter (G.Adj v)).card =
        (G.induce ((L a ∪ L b : Finset V) : Set V)).edgeFinset.card := by
    intro a b hab
    exact (card_edgeFinset_induce_union_eq_sum G (hLdisj a b hab) (hno a) (hno b)).symm
  have heNext_le : eNext ≤ (k - 2) * (L i).card + (k - 1) * (L (i + 1)).card := by
    dsimp only [eNext]
    rw [hadj_sum i (i + 1) (by omega)]
    exact card_edgeFinset_induce_bfsLayers_le G hbip (by omega) hi1 hik v₀ hfree
  have hePrev_le : ePrev ≤ (k - 2) * (L (i - 1)).card + (k - 1) * (L i).card := by
    by_cases hi1_eq : i = 1
    · subst hi1_eq
      have hL0 : L 0 = {v₀} := by
        ext v; simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
          edist_eq_zero_iff]; exact eq_comm
      have he1 : ePrev ≤ (L 1).card := by
        calc ePrev = ∑ v ∈ L 1, ((L 0).filter (G.Adj v)).card := rfl
          _ ≤ ∑ _v ∈ L 1, (L 0).card := Finset.sum_le_sum fun _ _ ↦ card_le_card (filter_subset _ _)
          _ = (L 1).card * (L 0).card := by simp
          _ = (L 1).card := by simp [hL0]
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : 1 * (L 1).card ≤ (k - 1) * (L 1).card := Nat.mul_le_mul_right _ hk1
      omega
    · have hcomm : ePrev = ∑ w ∈ L (i - 1), ((L i).filter (G.Adj w)).card := by
        dsimp only [ePrev]
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [G.adj_comm]
      rw [hcomm, hadj_sum (i - 1) i (by omega)]
      have hbd := card_edgeFinset_induce_bfsLayers_le G hbip (by omega)
        (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ k - 1) v₀ hfree
      have hid : i - 1 + 1 = i := by omega
      rw [hid] at hbd
      exact hbd
  have hk_id : (k - 2) + (k - 1) = 2 * k - 3 := by omega
  calc ∑ v ∈ L i, G.degree v = ePrev + eNext := hsum_deg
    _ ≤ ((k - 2) * (L (i - 1)).card + (k - 1) * (L i).card) +
          ((k - 2) * (L i).card + (k - 1) * (L (i + 1)).card) := Nat.add_le_add hePrev_le heNext_le
    _ = (k - 2) * (L (i - 1)).card + ((k - 2) + (k - 1)) * (L i).card +
          (k - 1) * (L (i + 1)).card := by ring
    _ = (k - 2) * (L (i - 1)).card + (2 * k - 3) * (L i).card +
          (k - 1) * (L (i + 1)).card := by rw [hk_id]

end TightBfsLayer

section CycleFour

/-- A bipartite graph with an empty left part has zero edges. -/
theorem card_edgeFinset_eq_zero_of_left_empty {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) (hU : U = ∅) :
    G.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero]
  ext e
  simp only [notMem_empty, iff_false]
  intro he
  obtain ⟨u, hu, -⟩ := (isBipartiteWith_coe_iff_edgeFinset.mp hUW).2 e he
  rw [hU] at hu
  exact notMem_empty u hu

/-- A bipartite graph with an empty right part has zero edges. -/
theorem card_edgeFinset_eq_zero_of_right_empty {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) (hW : W = ∅) :
    G.edgeFinset.card = 0 :=
  card_edgeFinset_eq_zero_of_left_empty hUW.symm hW

/-- **Kővári–Sós–Turán `C_4`-free bipartite bound**: in a finite `C_4`-free bipartite graph with
parts `U, W`, `e(G) ≤ |U| |W|^(1/2) + |W|`. -/
theorem card_edgeFinset_le_of_free_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) (hfree : (cycleGraph 4).Free G) :
    (G.edgeFinset.card : ℝ) ≤ (U.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) := by
  classical
  have hdisj : Disjoint U W := disjoint_coe.mp hUW.disjoint
  have hsum_deg : ∑ w ∈ W, (U.filter (G.Adj w)).card = G.edgeFinset.card := by
    rw [← Finset.card_sigma]
    refine card_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · simp only [mem_sigma, mem_filter] at hp
      exact mem_edgeFinset.mpr hp.2.2
    · simp only [mem_sigma, mem_filter] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact False.elim (Finset.disjoint_left.mp hdisj hp₂.2.1 (h1 ▸ hp₁.1))
    · obtain ⟨u, hu, w, hw, rfl⟩ := (isBipartiteWith_coe_iff_edgeFinset.mp hUW).2 e he
      have hadj : G.Adj w u := (mem_edgeFinset.mp he).symm
      exact ⟨⟨w, u⟩, mem_sigma.mpr ⟨hw, mem_filter.mpr ⟨hu, hadj⟩⟩, Sym2.eq_swap⟩
  let P : Finset (V × (V × V)) :=
    (W.sigma fun w ↦ (U.filter (G.Adj w)).offDiag).map
      ⟨fun ⟨w, p⟩ ↦ (w, p), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
  let Q : Finset (V × V) := U.offDiag
  have hP_inj : ∀ a ∈ P, ∀ b ∈ P, a.2 = b.2 → a = b := by
    rintro ⟨w₁, u₁, u₂⟩ ha ⟨w₂, v₁, v₂⟩ hb heq
    simp only [P, mem_map, mem_sigma, mem_offDiag, mem_filter] at ha hb
    rcases ha with ⟨⟨w₁', u₁', u₂'⟩, ⟨hw₁, ⟨hu₁U, hadj₁₁⟩, ⟨hu₂U, hadj₁₂⟩, hu₁₂⟩, heq1⟩
    rcases hb with ⟨⟨w₂', v₁', v₂'⟩, ⟨hw₂, ⟨hv₁U, hadj₂₁⟩, ⟨hv₂U, hadj₂₂⟩, _⟩, heq2⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, heq1'⟩
    rcases Prod.mk.inj heq1' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, heq2'⟩
    rcases Prod.mk.inj heq2' with ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ : u₁' = v₁' ∧ u₂' = v₂' := Prod.mk.inj heq
    have hw_eq : w₁' = w₂' := by
      by_contra hne
      let g : Fin 4 → V
        | 0 => u₁' | 1 => w₁' | 2 => u₂' | 3 => w₂'
      have hg_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → G.Adj (g i) (g j) := by
        have hpar : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
            (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
            (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by decide
        intro i j hij
        rcases hpar i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj₁₁.symm
        · exact hadj₁₁
        · exact hadj₁₂
        · exact hadj₁₂.symm
        · exact hadj₂₂.symm
        · exact hadj₂₂
        · exact hadj₂₁
        · exact hadj₂₁.symm
      have hg_inj : Function.Injective g := by
        have hw₁u₁ : w₁' ≠ u₁' := fun h ↦ Finset.disjoint_left.mp hdisj hu₁U (h ▸ hw₁)
        have hw₁u₂ : w₁' ≠ u₂' := fun h ↦ Finset.disjoint_left.mp hdisj hu₂U (h ▸ hw₁)
        have hw₂u₁ : w₂' ≠ u₁' := fun h ↦ Finset.disjoint_left.mp hdisj hu₁U (h ▸ hw₂)
        have hw₂u₂ : w₂' ≠ u₂' := fun h ↦ Finset.disjoint_left.mp hdisj hu₂U (h ▸ hw₂)
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [g]
      exact hfree ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩
    rw [hw_eq]
  have hP_sub : ∀ a ∈ P, a.2 ∈ Q := by
    rintro ⟨w, u₁, u₂⟩ ha
    simp only [P, mem_map, mem_sigma, mem_offDiag, mem_filter] at ha
    rcases ha with ⟨⟨w', u₁', u₂'⟩, ⟨_, ⟨hu₁U, _⟩, ⟨hu₂U, _⟩, hu₁₂⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
    exact mem_offDiag.mpr ⟨hu₁U, hu₂U, hu₁₂⟩
  have hP_le_Q : P.card ≤ Q.card := Finset.card_le_card_of_injOn Prod.snd hP_sub hP_inj
  have hP_card : P.card =
      ∑ w ∈ W, (U.filter (G.Adj w)).card * ((U.filter (G.Adj w)).card - 1) := by
    rw [card_map, card_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hQ_card : Q.card = U.card * (U.card - 1) := by
    rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hpair_nat :
      ∑ w ∈ W, (U.filter (G.Adj w)).card * ((U.filter (G.Adj w)).card - 1) ≤
        U.card * (U.card - 1) := hP_card ▸ hQ_card ▸ hP_le_Q
  have hcs : ((G.edgeFinset.card : ℝ)) ^ 2 ≤
      (W.card : ℝ) * ∑ w ∈ W, ((U.filter (G.Adj w)).card : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ))
      (fun w ↦ ((U.filter (G.Adj w)).card : ℝ))
    have hsumR : ∑ w ∈ W, ((U.filter (G.Adj w)).card : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hsum_deg
    simpa [hsumR] using h1
  have hsq_sum : ∑ w ∈ W, ((U.filter (G.Adj w)).card : ℝ) ^ 2 ≤
      (U.card : ℝ) ^ 2 + (G.edgeFinset.card : ℝ) := by
    have hle_ind : ∀ w ∈ W,
        ((U.filter (G.Adj w)).card : ℝ) ^ 2 ≤
          ((U.filter (G.Adj w)).card * ((U.filter (G.Adj w)).card - 1) : ℕ) +
            ((U.filter (G.Adj w)).card : ℝ) := fun w _ ↦ by
      set d := (U.filter (G.Adj w)).card
      rcases eq_or_ne d 0 with hd0 | hdpos
      · simp [hd0]
      · have hsub : d * (d - 1) + d = d ^ 2 := by
          have : 1 ≤ d := Nat.pos_of_ne_zero hdpos
          zify [this]; ring
        have hcast : ((d * (d - 1) : ℕ) : ℝ) + (d : ℝ) = (d : ℝ) ^ 2 := by exact_mod_cast hsub
        linarith
    have hsum1 : ∑ w ∈ W, ((U.filter (G.Adj w)).card : ℝ) ^ 2 ≤
        ∑ w ∈ W, (((U.filter (G.Adj w)).card * ((U.filter (G.Adj w)).card - 1) : ℕ) : ℝ) +
          ∑ w ∈ W, ((U.filter (G.Adj w)).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hle_ind
    have hpairR :
        ∑ w ∈ W, (((U.filter (G.Adj w)).card * ((U.filter (G.Adj w)).card - 1) : ℕ) : ℝ) ≤
          ((U.card * (U.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpair_nat
    have hU_le : ((U.card * (U.card - 1) : ℕ) : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      have : U.card * (U.card - 1) ≤ U.card * U.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast (by simpa [sq] using this)
    have hsumR : ∑ w ∈ W, ((U.filter (G.Adj w)).card : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hsum_deg
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hn_nonneg : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have hquad : (G.edgeFinset.card : ℝ) ^ 2 ≤
      (W.card : ℝ) * (U.card : ℝ) ^ 2 + (W.card : ℝ) * (G.edgeFinset.card : ℝ) := by nlinarith
  by_contra hlt
  push Not at hlt
  have hsqrt_sq : ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (W.card : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn_nonneg]; norm_num
  have hdiff_pos : 0 ≤ (U.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) / 2 := by positivity
  have hgt : (U.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) / 2 <
      (G.edgeFinset.card : ℝ) - (W.card : ℝ) / 2 := by linarith
  have hsq_lt :
      ((U.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) / 2) ^ 2 <
        ((G.edgeFinset.card : ℝ) - (W.card : ℝ) / 2) ^ 2 := by nlinarith
  have hsq_exp :
      ((U.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) / 2) ^ 2 =
        (W.card : ℝ) * (U.card : ℝ) ^ 2 +
          (U.card : ℝ) * (W.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) ^ 2 / 4 := by
    calc ((U.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) / 2) ^ 2
        = (U.card : ℝ) ^ 2 * ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 +
            (U.card : ℝ) * (W.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) ^ 2 / 4 := by
          ring
      _ = (W.card : ℝ) * (U.card : ℝ) ^ 2 +
            (U.card : ℝ) * (W.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + (W.card : ℝ) ^ 2 / 4 := by
          rw [hsqrt_sq]; ring
  have hnonneg_mid : 0 ≤ (U.card : ℝ) * (W.card : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) := by positivity
  nlinarith

end CycleFour

end SimpleGraph
