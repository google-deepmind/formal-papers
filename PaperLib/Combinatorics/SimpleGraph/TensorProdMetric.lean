/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.SimpleGraph.TensorPower

/-!
# Tensor-Product Connectivity, Walk-Existence Index, Hu–Xu Diameter, and Block Distance Matrices

This module develops connectivity, walk-existence indices, shortest-path metrics, diameter formulas,
and block distance matrices for graph products on canonical Mathlib `SimpleGraph` carriers:

1. **Box product connectivity (`SimpleGraph.connected_boxProd_iff`)**: Imrich–Klavžar–Rall's
   characterization `(G.boxProd H).Connected ↔ G.Connected ∧ H.Connected`.
2. **Walk pairing and Weichsel's theorem (1962)**: exact walk-length pairing
   `SimpleGraph.exists_walk_tensorProd_length_iff`, odd-cycle characterizations of non-bipartiteness
   `SimpleGraph.not_isBipartite_iff_exists_odd_cycle` and
   `SimpleGraph.exists_odd_closed_walk_iff_not_isBipartite`, Weichsel's theorem
   `SimpleGraph.connected_tensorProd_iff` for arbitrary connected graphs on nontrivial vertex sets,
   and the complete-graph specialization `SimpleGraph.connected_top_tensorProd`.
3. **Walk-existence index $\gamma(G; x, y)$ and $\gamma(G)$**: `SimpleGraph.walkIndexPair` and
   `SimpleGraph.walkIndex` in `ℕ∞`, with unfolding, order, symmetry, and diameter-two triangle-edge
   characterizations `SimpleGraph.Connected.walkIndex_le_two_iff`.
4. **Exact metrics and Hu–Xu (2013) diameter of `G.tensorProd H` for complete $t$-partite `H`
   ($t \ge 3$)**: walk existence of every length `k ≥ 2` in `completeMultipartiteGraph`, exact
   piecewise extended and finite distances `SimpleGraph.edist_tensorProd_completeMultipartite` and
   `SimpleGraph.dist_tensorProd_completeMultipartite`, Hu–Xu's trichotomy
   `SimpleGraph.ediam_tensorProd_completeMultipartite` and
   `SimpleGraph.diam_tensorProd_completeMultipartite`, and the specialization
   `SimpleGraph.dist_top_tensorProd`.
5. **Exact block distance matrix of `(⊤ : SimpleGraph (Fin n)).tensorProd G`**: closed-form block
   expressions in both the triangle-free regime
   `SimpleGraph.distanceMatrix_top_tensorProd_of_cliqueFree` and the edge-in-triangle regime
   `SimpleGraph.distanceMatrix_top_tensorProd_of_edge_in_triangle`.
6. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses for Weichsel's theorem,
   and Hu–Xu diameter `= 2` (`walkIndex = 2`) and `= 3` (`2 < walkIndex`).

## Main declarations

* `SimpleGraph.connected_boxProd_iff`, `SimpleGraph.exists_walk_tensorProd_length_iff`,
  `SimpleGraph.exists_odd_closed_walk_iff_not_isBipartite`,
  `SimpleGraph.not_isBipartite_iff_exists_odd_cycle`,
  `SimpleGraph.not_isBipartite_iff_exists_cycleGraph_odd`, `SimpleGraph.connected_tensorProd_iff`,
  `SimpleGraph.connected_top_tensorProd`.
* `SimpleGraph.walkIndexPair`, `SimpleGraph.walkIndexPair_def`, `SimpleGraph.walkIndexPair_le_iff`,
  `SimpleGraph.walkIndexPair_comm`, `SimpleGraph.edist_le_walkIndexPair`,
  `SimpleGraph.walkIndexPair_eq_top_of_isBipartite`, `SimpleGraph.walkIndex`,
  `SimpleGraph.walkIndex_def`, `SimpleGraph.walkIndexPair_le_walkIndex`,
  `SimpleGraph.walkIndex_le_iff_forall_pair`, `SimpleGraph.walkIndex_le_iff`,
  `SimpleGraph.ediam_le_walkIndex`, `SimpleGraph.walkIndex_eq_top_of_isBipartite`,
  `SimpleGraph.Connected.walkIndex_le_two_iff`.
* `SimpleGraph.exists_walk_completeMultipartiteGraph_of_two_le`,
  `SimpleGraph.exists_walk_completeMultipartiteGraph_iff`,
  `SimpleGraph.Connected.tensorProd_completeMultipartite`,
  `SimpleGraph.edist_tensorProd_completeMultipartite`,
  `SimpleGraph.dist_tensorProd_completeMultipartite`,
  `SimpleGraph.ediam_tensorProd_completeMultipartite`,
  `SimpleGraph.diam_tensorProd_completeMultipartite`,
  `SimpleGraph.diam_tensorProd_completeMultipartite_of_three_le_diam`,
  `SimpleGraph.diam_tensorProd_completeMultipartite_of_walkIndex_le_two`,
  `SimpleGraph.diam_tensorProd_completeMultipartite_of_two_lt_walkIndex`,
  `SimpleGraph.topIsoCompleteMultipartiteUnit`,
  `SimpleGraph.topIsoCompleteMultipartiteUnit_apply`,
  `SimpleGraph.topIsoCompleteMultipartiteUnit_symm_apply`,
  `SimpleGraph.edist_top_tensorProd`, `SimpleGraph.dist_top_tensorProd`.
* `SimpleGraph.distanceMatrix_top_tensorProd_of_cliqueFree`,
  `SimpleGraph.distanceMatrix_top_tensorProd_of_edge_in_triangle`.
* `SimpleGraph.connected_top_fin_three_tensorProd_cycleGraph_four`,
  `SimpleGraph.not_connected_top_fin_two_tensorProd_cycleGraph_four`,
  `SimpleGraph.walkIndex_top_fin_three`, `SimpleGraph.diam_top_fin_three_tensorProd_top_fin_four`,
  `SimpleGraph.two_lt_walkIndex_pathGraph_three`,
  `SimpleGraph.diam_pathGraph_three_tensorProd_top_fin_four`.

## References

* Priti Prasanna Mondal, Fouzul Atik, *On the distance spectrum of the Kronecker product of
  distance regular graphs*, arXiv:2411.19784 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Box Product Connectivity and Tensor-Product Walk Pairing -/

section BoxAndWalkPairing

/-- **Box product connectivity** (Imrich–Klavžar–Rall): the Cartesian box product `G.boxProd H`
is connected if and only if both factors `G` and `H` are connected. -/
theorem connected_boxProd_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    (G.boxProd H).Connected ↔ G.Connected ∧ H.Connected :=
  connected_boxProd

private def Walk.tensorProdPair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u₁ u₂ : V} {v₁ v₂ : W} (p : G.Walk u₁ u₂) (q : H.Walk v₁ v₂),
      p.length = q.length → (G.tensorProd H).Walk (u₁, v₁) (u₂, v₂)
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, .cons hp p', .cons hq q', hlen =>
    .cons (tensorProd_adj.mpr ⟨hp, hq⟩) (Walk.tensorProdPair p' q' (Nat.succ.inj hlen))

private lemma Walk.tensorProdPair_length {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u₁ u₂ : V} {v₁ v₂ : W} (p : G.Walk u₁ u₂) (q : H.Walk v₁ v₂) (hlen : p.length = q.length),
      (Walk.tensorProdPair p q hlen).length = p.length
  | _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, .cons _ p', .cons _ q', hlen => by
    simp [Walk.tensorProdPair, Walk.tensorProdPair_length p' q' (Nat.succ.inj hlen)]

/-- A walk of length `k` exists between `(u₁, v₁)` and `(u₂, v₂)` in `G.tensorProd H` if and
only if walks of length `k` exist from `u₁` to `u₂` in `G` and from `v₁` to `v₂` in `H`. -/
theorem exists_walk_tensorProd_length_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u₁ u₂ : V} {v₁ v₂ : W} {k : ℕ} :
    (∃ w : (G.tensorProd H).Walk (u₁, v₁) (u₂, v₂), w.length = k) ↔
      (∃ p : G.Walk u₁ u₂, p.length = k) ∧ (∃ q : H.Walk v₁ v₂, q.length = k) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨⟨(w.map (G.tensorProdFst H)).copy (tensorProdFst_apply _ _ _)
      (tensorProdFst_apply _ _ _), by rw [Walk.length_copy, Walk.length_map, hw]⟩,
      ⟨(w.map (G.tensorProdSnd H)).copy (tensorProdSnd_apply _ _ _)
      (tensorProdSnd_apply _ _ _), by rw [Walk.length_copy, Walk.length_map, hw]⟩⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have hlen : p.length = q.length := hp.trans hq.symm
  exact ⟨Walk.tensorProdPair p q hlen, (Walk.tensorProdPair_length p q hlen).trans hp⟩

private def Walk.repeatLoop {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u) :
    ℕ → G.Walk u u
  | 0 => .nil
  | n + 1 => c.append (Walk.repeatLoop c n)

private lemma Walk.length_repeatLoop {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (n : ℕ) : (Walk.repeatLoop c n).length = n * c.length := by
  induction n with
  | zero => simp [Walk.repeatLoop]
  | succ n ih => simp [Walk.repeatLoop, Walk.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma Connected.exists_closed_walk_length_two {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    ∃ c : G.Walk u u, c.length = 2 := by
  obtain ⟨v, hne⟩ := exists_ne u
  obtain ⟨w, hw⟩ := (hG u v).nonempty_neighborSet_left hne.symm
  exact ⟨.cons hw (.cons hw.symm .nil), rfl⟩

private lemma exists_common_neighbor_of_walk_length_two {V : Type*} {G : SimpleGraph V} {x u : V}
    {p : G.Walk x u} (hp : p.length = 2) : ∃ w : V, G.Adj x w ∧ G.Adj w u := by
  cases p with
  | nil => simp at hp
  | @cons _ w _ hxw p' =>
    cases p' with
    | nil => simp at hp
    | @cons _ _ _ hwu p'' =>
      cases p'' with
      | nil => exact ⟨w, hxw, hwu⟩
      | cons _ _ => simp at hp

private lemma exists_walk_of_le_of_two_consec {V : Type*} {G : SimpleGraph V} {x y : V}
    (hloop : ∃ c : G.Walk x x, c.length = 2)
    {m : ℕ} (hm : ∃ p : G.Walk x y, p.length = m)
    (hm1 : ∃ q : G.Walk x y, q.length = m + 1) :
    ∀ n : ℕ, m ≤ n → ∃ r : G.Walk x y, r.length = n := by
  obtain ⟨c, hc⟩ := hloop; obtain ⟨p, hp⟩ := hm; obtain ⟨q, hq⟩ := hm1
  intro n hn
  rcases Nat.even_or_odd (n - m) with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨(Walk.repeatLoop c k).append p, ?_⟩
    rw [Walk.length_append, Walk.length_repeatLoop, hc, hp]; omega
  · refine ⟨(Walk.repeatLoop c k).append q, ?_⟩
    rw [Walk.length_append, Walk.length_repeatLoop, hc, hq]; omega

private lemma two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (hnadj : ¬ G.Adj x y) : (2 : ℕ∞) ≤ G.edist x y := by
  rw [← one_add_one_eq_two, ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)]
  refine lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)) ?_
  intro h1; exact hnadj (edist_eq_one_iff_adj.mp h1.symm)

private lemma three_le_of_two_lt {a : ℕ∞} (h : (2 : ℕ∞) < a) : (3 : ℕ∞) ≤ a := by
  rw [show (3 : ℕ∞) = 2 + 1 from rfl, ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)]; exact h

end BoxAndWalkPairing

/-! ### 2. Odd Cycles and Weichsel's Theorem (1962) -/

section Weichsel

/-- A simple graph contains a closed walk of odd length if and only if it is not bipartite. -/
theorem exists_odd_closed_walk_iff_not_isBipartite {V : Type*} {G : SimpleGraph V} :
    (∃ (u : V) (w : G.Walk u u), Odd w.length) ↔ ¬ G.IsBipartite := by
  rw [isBipartite_iff_forall_walk_even]; push Not; rfl

/-- A simple graph is non-bipartite if and only if it contains a simple cycle of odd length. -/
theorem not_isBipartite_iff_exists_odd_cycle {V : Type*} {G : SimpleGraph V} :
    ¬ G.IsBipartite ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length :=
  isBipartite_iff_not_exists_odd_isCycle.not_left

/-- A simple graph is non-bipartite if and only if it contains `cycleGraph (2 * n + 3)` for some
`n : ℕ`. -/
theorem not_isBipartite_iff_exists_cycleGraph_odd {V : Type*} {G : SimpleGraph V} :
    ¬ G.IsBipartite ↔ ∃ n : ℕ, cycleGraph (2 * n + 3) ⊑ G := by
  rw [not_isBipartite_iff_exists_odd_cycle]
  constructor
  · rintro ⟨u, c, hc, k, hk⟩
    have h3 : 3 ≤ c.length := hc.three_le_length
    exact ⟨k - 1, (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc, by omega⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨u, c, hc, hlen⟩ := (cycleGraph_isContained_iff (by omega)).mp h
    exact ⟨u, c, hc, n + 1, by omega⟩

private lemma preconnected_tensorProd_of_not_isBipartite_left {V W : Type*} [Nontrivial V]
    [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hnb : ¬ G.IsBipartite) : (G.tensorProd H).Preconnected := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  obtain ⟨z, c₀, hc₀⟩ := exists_odd_closed_walk_iff_not_isBipartite.mpr hnb
  obtain ⟨r⟩ := hG u₁ z
  let c : G.Walk u₁ u₁ := r.append (c₀.append r.reverse)
  have hcodd : Odd c.length := by
    obtain ⟨k, hk⟩ := hc₀
    exact ⟨r.length + k, by simp [c, Walk.length_append, Walk.length_reverse, hk]; ring⟩
  obtain ⟨p₀⟩ := hG u₁ u₂; obtain ⟨q₀⟩ := hH v₁ v₂
  have hparity : ∃ p₁ : G.Walk u₁ u₂, Even (p₁.length + q₀.length) := by
    by_cases hpq : Even (p₀.length + q₀.length)
    · exact ⟨p₀, hpq⟩
    · refine ⟨c.append p₀, ?_⟩
      rw [Walk.length_append, add_assoc]
      exact Odd.add_odd hcodd (Nat.not_even_iff_odd.mp hpq)
  obtain ⟨p₁, m, hm⟩ := hparity
  obtain ⟨cG, hcG⟩ := hG.exists_closed_walk_length_two u₁
  obtain ⟨cH, hcH⟩ := hH.exists_closed_walk_length_two v₁
  rcases le_or_gt p₁.length q₀.length with hle | hlt
  · obtain ⟨w, _⟩ := (exists_walk_tensorProd_length_iff (k := q₀.length)).mpr
      ⟨⟨(Walk.repeatLoop cG (q₀.length - m)).append p₁,
        by rw [Walk.length_append, Walk.length_repeatLoop, hcG]; omega⟩, ⟨q₀, rfl⟩⟩
    exact ⟨w⟩
  · obtain ⟨w, _⟩ := (exists_walk_tensorProd_length_iff (k := p₁.length)).mpr
      ⟨⟨p₁, rfl⟩, ⟨(Walk.repeatLoop cH (p₁.length - m)).append q₀,
        by rw [Walk.length_append, Walk.length_repeatLoop, hcH]; omega⟩⟩
    exact ⟨w⟩

/-- **Weichsel's theorem (1962)**: the tensor product `G.tensorProd H` of two connected graphs on
nontrivial vertex types is connected if and only if at least one of `G` or `H` is non-bipartite. -/
theorem connected_tensorProd_iff {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G.tensorProd H).Connected ↔ ¬ G.IsBipartite ∨ ¬ H.IsBipartite := by
  constructor
  · intro hconn; by_contra hboth; push Not at hboth; obtain ⟨hGbip, hHbip⟩ := hboth
    obtain ⟨u₀⟩ := hG.nonempty; obtain ⟨v₀⟩ := hH.nonempty; obtain ⟨u', hne⟩ := exists_ne u₀
    obtain ⟨u₁, hadj⟩ := (hG u₀ u').nonempty_neighborSet_left hne.symm
    obtain ⟨w⟩ := hconn.preconnected (u₀, v₀) (u₁, v₀)
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ :=
      (exists_walk_tensorProd_length_iff (k := w.length)).mp ⟨w, rfl⟩
    have hp_even : Even p.length := by
      rw [hp, ← hq]; exact isBipartite_iff_forall_walk_even.mp hHbip v₀ q
    let cG : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hGbip.some
    exact cG.valid hadj (Bool.coe_iff_coe.mp ((cG.even_length_iff_congr p).mp hp_even))
  · rintro (hnbG | hnbH)
    · have : Nonempty (V × W) := ⟨(hG.nonempty.some, hH.nonempty.some)⟩
      exact ⟨preconnected_tensorProd_of_not_isBipartite_left hG hH hnbG⟩
    · have : Nonempty (V × W) := ⟨(hG.nonempty.some, hH.nonempty.some)⟩
      exact ⟨(preconnected_tensorProd_of_not_isBipartite_left hH hG hnbH).map
        (Iso.tensorProdComm : H.tensorProd G ≃g G.tensorProd H).toHom
        Iso.tensorProdComm.surjective⟩

/-- For any finite type `V` with `3 ≤ Fintype.card V` and any connected graph `G` on a nontrivial
vertex type `W`, the tensor product `(⊤ : SimpleGraph V).tensorProd G` is connected. -/
theorem connected_top_tensorProd {V W : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V)
    [Nontrivial W] {G : SimpleGraph W} (hG : G.Connected) :
    ((⊤ : SimpleGraph V).tensorProd G).Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnb : ¬ (⊤ : SimpleGraph V).IsBipartite := by
    rintro ⟨c⟩
    have hcard := Fintype.card_le_of_injective c fun a b hab ↦
      by_contra fun hne ↦ c.valid hne hab
    rw [Fintype.card_fin] at hcard; omega
  exact (connected_tensorProd_iff connected_top hG).mpr (Or.inl hnb)

end Weichsel

/-! ### 3. Walk-Existence Index $\gamma(G; x, y)$ and $\gamma(G)$ -/

section WalkIndex

variable {V : Type*} {G : SimpleGraph V}

/-- The **pair walk-existence index** $\gamma(G; x, y)$ in `ℕ∞`: the least `m : ℕ` (or `⊤` if no
such `m` exists) such that `G` admits a walk from `x` to `y` of every length `n ≥ m`. -/
noncomputable def walkIndexPair (G : SimpleGraph V) (x y : V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = m ∧ ∀ n : ℕ, m ≤ n → ∃ p : G.Walk x y, p.length = n}

/-- Definitional unfolding of `SimpleGraph.walkIndexPair`. -/
theorem walkIndexPair_def (G : SimpleGraph V) (x y : V) :
    G.walkIndexPair x y =
      sInf {k : ℕ∞ | ∃ m : ℕ, k = m ∧ ∀ n : ℕ, m ≤ n → ∃ p : G.Walk x y, p.length = n} :=
  rfl

/-- Characterization of upper bounds `G.walkIndexPair x y ≤ m` for natural numbers `m`. -/
theorem walkIndexPair_le_iff {x y : V} {m : ℕ} :
    G.walkIndexPair x y ≤ m ↔ ∀ n : ℕ, m ≤ n → ∃ p : G.Walk x y, p.length = n := by
  let S : Set ℕ∞ := {k : ℕ∞ | ∃ m' : ℕ, k = m' ∧ ∀ n : ℕ, m' ≤ n → ∃ p : G.Walk x y, p.length = n}
  constructor
  · intro hle
    let T : Set ℕ := {m' : ℕ | ∀ n : ℕ, m' ≤ n → ∃ p : G.Walk x y, p.length = n}
    have hTne : T.Nonempty := by
      by_contra hTe; rw [Set.not_nonempty_iff_eq_empty] at hTe
      have hSe : S = ∅ := by
        ext k; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m', _, hm'⟩
        have hmem : m' ∈ T := hm'
        rw [hTe] at hmem
        exact hmem
      have htop : G.walkIndexPair x y = ⊤ := by
        rw [walkIndexPair_def]; change sInf S = ⊤; rw [hSe, sInf_empty]
      rw [htop, top_le_iff] at hle; exact ENat.natCast_ne_top m hle
    let m₀ : ℕ := sInf T
    have hm₀ : m₀ ∈ T := Nat.sInf_mem hTne
    have hm₀_le : (m₀ : ℕ∞) ≤ G.walkIndexPair x y := by
      rw [walkIndexPair_def]; refine le_sInf ?_; rintro k ⟨m', rfl, hm'⟩
      have hm'T : m' ∈ T := hm'
      exact Nat.cast_le.mpr (Nat.sInf_le hm'T)
    intro n hn; exact hm₀ n ((Nat.cast_le.mp (hm₀_le.trans hle)).trans hn)
  · intro h; rw [walkIndexPair_def]; exact sInf_le ⟨m, rfl, h⟩

/-- Symmetry of the pair walk-existence index: `G.walkIndexPair x y = G.walkIndexPair y x`. -/
@[grind =]
theorem walkIndexPair_comm (G : SimpleGraph V) (x y : V) :
    G.walkIndexPair x y = G.walkIndexPair y x := by
  have hset :
      {k : ℕ∞ | ∃ m : ℕ, k = m ∧ ∀ n : ℕ, m ≤ n → ∃ p : G.Walk x y, p.length = n} =
        {k : ℕ∞ | ∃ m : ℕ, k = m ∧ ∀ n : ℕ, m ≤ n → ∃ p : G.Walk y x, p.length = n} := by
    ext k; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨m, rfl, h⟩ <;> refine ⟨m, rfl, fun n hn ↦ ?_⟩ <;>
      obtain ⟨p, hp⟩ := h n hn <;> exact ⟨p.reverse, by simpa using hp⟩
  rw [walkIndexPair_def, walkIndexPair_def, hset]

/-- The extended distance between two vertices is at most their pair walk-existence index. -/
theorem edist_le_walkIndexPair (G : SimpleGraph V) (x y : V) :
    G.edist x y ≤ G.walkIndexPair x y := by
  rw [walkIndexPair_def]; refine le_sInf ?_; rintro k ⟨m, rfl, hm⟩
  obtain ⟨p, hp⟩ := hm m le_rfl; exact (edist_le p).trans_eq (by rw [hp])

/-- In a bipartite graph, every pair of vertices has pair walk-existence index `⊤`. -/
theorem walkIndexPair_eq_top_of_isBipartite {x y : V} (hbip : G.IsBipartite) :
    G.walkIndexPair x y = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  have hall := walkIndexPair_le_iff.mp hm.symm.le
  obtain ⟨p, hp⟩ := hall m le_rfl; obtain ⟨q, hq⟩ := hall (m + 1) (Nat.le_succ m)
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hbip.some
  have hpq : Even p.length ↔ Even q.length :=
    (c.even_length_iff_congr p).trans (c.even_length_iff_congr q).symm
  rw [hp, hq, Nat.even_add_one] at hpq
  exact iff_not_self hpq

/-- The **walk-existence index** $\gamma(G)$ of `G` in `ℕ∞`: the supremum of `G.walkIndexPair x y`
over all pairs `x, y : V`. -/
noncomputable def walkIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨆ x : V, ⨆ y : V, G.walkIndexPair x y

/-- Definitional unfolding of `SimpleGraph.walkIndex`. -/
theorem walkIndex_def (G : SimpleGraph V) :
    G.walkIndex = ⨆ x : V, ⨆ y : V, G.walkIndexPair x y :=
  rfl

/-- Every pair walk-existence index is bounded above by `G.walkIndex`. -/
theorem walkIndexPair_le_walkIndex (G : SimpleGraph V) (x y : V) :
    G.walkIndexPair x y ≤ G.walkIndex :=
  le_iSup₂ (f := G.walkIndexPair) x y

/-- Upper-bound characterization of `G.walkIndex ≤ k` for `k : ℕ∞`. -/
theorem walkIndex_le_iff_forall_pair {k : ℕ∞} :
    G.walkIndex ≤ k ↔ ∀ x y : V, G.walkIndexPair x y ≤ k :=
  iSup₂_le_iff

/-- Upper-bound characterization of `G.walkIndex ≤ m` for natural numbers `m`. -/
theorem walkIndex_le_iff {m : ℕ} :
    G.walkIndex ≤ m ↔ ∀ x y : V, ∀ n : ℕ, m ≤ n → ∃ p : G.Walk x y, p.length = n := by
  rw [walkIndex_le_iff_forall_pair]
  exact forall₂_congr fun _ _ ↦ walkIndexPair_le_iff

/-- The extended diameter of `G` is at most its walk-existence index `G.walkIndex`. -/
theorem ediam_le_walkIndex (G : SimpleGraph V) : G.ediam ≤ G.walkIndex :=
  iSup₂_mono fun _ _ ↦ G.edist_le_walkIndexPair _ _

/-- On any nonempty vertex type, a bipartite graph has walk-existence index `⊤`. -/
theorem walkIndex_eq_top_of_isBipartite [Nonempty V] (hbip : G.IsBipartite) :
    G.walkIndex = ⊤ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact top_unique <| (walkIndexPair_eq_top_of_isBipartite hbip).symm.trans_le
    (G.walkIndexPair_le_walkIndex v v)

/-- For a connected graph `G` with `1 ≤ G.ediam` and `G.ediam ≤ 2`, one has `G.walkIndex ≤ 2` if
and only if every edge of `G` lies in a triangle. -/
theorem Connected.walkIndex_le_two_iff (hG : G.Connected) (h1 : 1 ≤ G.ediam) (h2 : G.ediam ≤ 2) :
    G.walkIndex ≤ 2 ↔ ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  have hne0 : G.ediam ≠ 0 := fun h0 ↦ absurd (h0 ▸ h1) (by decide)
  have hnt : Nontrivial V := nontrivial_of_ediam_ne_zero hne0
  constructor
  · intro hwi u v _
    have hcast : G.walkIndex ≤ ((2 : ℕ) : ℕ∞) := hwi
    obtain ⟨p, hp⟩ := (walkIndex_le_iff.mp hcast) u v 2 le_rfl
    exact exists_common_neighbor_of_walk_length_two hp
  · intro htri
    refine (walkIndex_le_iff (m := 2)).mpr fun x y ↦
      exists_walk_of_le_of_two_consec (hG.exists_closed_walk_length_two x) ?_ ?_
    · by_cases hxy : x = y
      · subst hxy; exact hG.exists_closed_walk_length_two x
      · by_cases hadj : G.Adj x y
        · obtain ⟨w, hxw, hwy⟩ := htri x y hadj; exact ⟨.cons hxw (.cons hwy .nil), rfl⟩
        · have hnotlt : ¬ 2 < G.edist x y := not_lt_of_ge (edist_le_ediam.trans h2)
          rw [two_lt_edist_iff] at hnotlt; push Not at hnotlt
          obtain ⟨w, hw⟩ := hnotlt hxy hadj; rw [mem_commonNeighbors] at hw
          exact ⟨.cons hw.1 (.cons hw.2.symm .nil), rfl⟩
    · by_cases hxy : x = y
      · subst hxy; obtain ⟨c, hc⟩ := hG.exists_closed_walk_length_two x
        obtain ⟨u, hxu⟩ : ∃ u : V, G.Adj x u := by
          cases c with | nil => simp at hc | cons h _ => exact ⟨_, h⟩
        obtain ⟨w, hxw, hwu⟩ := htri x u hxu
        exact ⟨.cons hxw (.cons hwu (.cons hxu.symm .nil)), rfl⟩
      · by_cases hadj : G.Adj x y
        · exact ⟨.cons hadj (.cons hadj.symm (.cons hadj .nil)), rfl⟩
        · have hnotlt : ¬ 2 < G.edist x y := not_lt_of_ge (edist_le_ediam.trans h2)
          rw [two_lt_edist_iff] at hnotlt; push Not at hnotlt
          obtain ⟨w, hw⟩ := hnotlt hxy hadj; rw [mem_commonNeighbors] at hw
          obtain ⟨z, hxz, hzw⟩ := htri x w hw.1
          exact ⟨.cons hxz (.cons hzw (.cons hw.2.symm .nil)), rfl⟩

end WalkIndex

/-! ### 4. Complete Multipartite Walks, Tensor-Product Distances, and Hu–Xu Diameter -/

section CompleteMultipartiteTensorMetric

private lemma exists_three_ne_of_three_le_enatCard {ι : Type*} (hι : 3 ≤ ENat.card ι) :
    ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨s, hs⟩ := Cardinal.exists_finset_eq_card (Cardinal.ofNat_le_toENat.mp hι)
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := s.card_eq_three.mp hs.symm
  exact ⟨a, b, c, hab, hac, hbc⟩

/-- Every complete multipartite graph with at least three nonempty parts admits a walk of every
length `k ≥ 2` between any pair of vertices. -/
theorem exists_walk_completeMultipartiteGraph_of_two_le {ι : Type*} {P : ι → Type*}
    (hι : 3 ≤ ENat.card ι) [∀ i, Nonempty (P i)] (y v : Σ i, P i) :
    ∀ {k : ℕ}, 2 ≤ k → ∃ q : (completeMultipartiteGraph P).Walk y v, q.length = k := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_ne_of_three_le_enatCard hι
  have hex_ne : ∀ i₁ : ι, ∃ j : ι, j ≠ i₁ := fun i₁ ↦
    if h : i₁ = a then ⟨b, h ▸ hab.symm⟩ else ⟨a, Ne.symm h⟩
  have hex_ne₂ : ∀ i₁ i₂ : ι, ∃ j : ι, j ≠ i₁ ∧ j ≠ i₂ := fun i₁ i₂ ↦ by
    by_cases ha : a ≠ i₁ ∧ a ≠ i₂
    · exact ⟨a, ha⟩
    · by_cases hb : b ≠ i₁ ∧ b ≠ i₂
      · exact ⟨b, hb⟩
      · refine ⟨c, ?_, ?_⟩
        · rintro rfl
          exact hab ((not_not.mp (not_and.mp ha hac)).trans
            (not_not.mp (not_and.mp hb hbc)).symm)
        · rintro rfl
          have ha1 : a = i₁ := by by_contra hna; exact ha ⟨hna, hac⟩
          have hb1 : b = i₁ := by by_contra hnb; exact hb ⟨hnb, hbc⟩
          exact hab (ha1.trans hb1.symm)
  intro k hk; obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; subst hm; clear hk
  induction m generalizing y with
  | zero =>
    obtain ⟨j, hjy, hjv⟩ := hex_ne₂ y.1 v.1
    let w : Σ i, P i := ⟨j, Classical.arbitrary (P j)⟩
    have hyw : (completeMultipartiteGraph P).Adj y w := by simp [w, Ne.symm hjy]
    have hwv : (completeMultipartiteGraph P).Adj w v := by simp [w, hjv]
    exact ⟨.cons hyw (.cons hwv .nil), rfl⟩
  | succ m ih =>
    obtain ⟨j, hjy⟩ := hex_ne y.1
    let z : Σ i, P i := ⟨j, Classical.arbitrary (P j)⟩
    have hyz : (completeMultipartiteGraph P).Adj y z := by simp [z, Ne.symm hjy]
    obtain ⟨q, hq⟩ := ih z
    exact ⟨.cons hyz q, by rw [Walk.length_cons, hq]⟩

/-- Complete characterization of walk lengths between two vertices in a complete multipartite graph
with at least three nonempty parts. -/
theorem exists_walk_completeMultipartiteGraph_iff {ι : Type*} {P : ι → Type*}
    (hι : 3 ≤ ENat.card ι) [∀ i, Nonempty (P i)] (y v : Σ i, P i) (k : ℕ) :
    (∃ q : (completeMultipartiteGraph P).Walk y v, q.length = k) ↔
      (k = 0 ∧ y = v) ∨ (k = 1 ∧ (completeMultipartiteGraph P).Adj y v) ∨ 2 ≤ k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hkz : k = 0 := by omega
    subst hkz; simp
  · subst hk1; simp [Walk.exists_length_eq_one_iff]
  · refine ⟨fun _ ↦ Or.inr (Or.inr hk2), fun _ ↦
      exists_walk_completeMultipartiteGraph_of_two_le hι y v hk2⟩

private lemma completeMultipartiteGraph_connected_and_not_isBipartite {ι : Type*} {P : ι → Type*}
    (hι : 3 ≤ ENat.card ι) [∀ i, Nonempty (P i)] :
    (completeMultipartiteGraph P).Connected ∧ ¬ (completeMultipartiteGraph P).IsBipartite ∧
      Nontrivial (Σ i, P i) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_ne_of_three_le_enatCard hι
  let va : Σ i, P i := ⟨a, Classical.arbitrary (P a)⟩
  let vb : Σ i, P i := ⟨b, Classical.arbitrary (P b)⟩
  let vc : Σ i, P i := ⟨c, Classical.arbitrary (P c)⟩
  have : Nonempty (Σ i, P i) := ⟨va⟩
  have hnt : Nontrivial (Σ i, P i) := ⟨⟨va, vb, fun h ↦ hab (congrArg Sigma.fst h)⟩⟩
  have hconn : (completeMultipartiteGraph P).Connected := ⟨fun y v ↦
    let ⟨q, _⟩ := exists_walk_completeMultipartiteGraph_of_two_le hι y v (le_rfl : 2 ≤ 2); ⟨q⟩⟩
  have hnb : ¬ (completeMultipartiteGraph P).IsBipartite := by
    rintro ⟨col⟩
    have h01 : (col va).val ≠ (col vb).val := fun h ↦ col.valid (by simp [va, vb, hab]) (Fin.ext h)
    have h02 : (col va).val ≠ (col vc).val := fun h ↦ col.valid (by simp [va, vc, hac]) (Fin.ext h)
    have h12 : (col vb).val ≠ (col vc).val := fun h ↦ col.valid (by simp [vb, vc, hbc]) (Fin.ext h)
    have ha := (col va).isLt; have hb := (col vb).isLt; have hc := (col vc).isLt; omega
  exact ⟨hconn, hnb, hnt⟩

/-- If `G` is connected on a nontrivial vertex type and `H = completeMultipartiteGraph P` has at
least three nonempty parts, then `G.tensorProd H` is connected. -/
theorem Connected.tensorProd_completeMultipartite {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} [Nontrivial U] (hG : G.Connected) (hι : 3 ≤ ENat.card ι)
    [∀ i, Nonempty (P i)] :
    (G.tensorProd (completeMultipartiteGraph P)).Connected := by
  obtain ⟨hH, hnb, _⟩ := completeMultipartiteGraph_connected_and_not_isBipartite (P := P) hι
  exact (connected_tensorProd_iff hG hH).mpr (Or.inr hnb)

/-- Exact extended shortest-path distance in `G.tensorProd (completeMultipartiteGraph P)` for any
connected `G` on a nontrivial vertex type and complete multipartite graph on at least three nonempty
parts. -/
theorem edist_tensorProd_completeMultipartite {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} [Nontrivial U] (hG : G.Connected) (hι : 3 ≤ ENat.card ι)
    [∀ i, Nonempty (P i)] (x u : U) (y v : Σ i, P i) :
    (G.tensorProd (completeMultipartiteGraph P)).edist (x, y) (u, v) =
      let _ := Classical.propDecidable
      if x = u then if y = v then 0 else 2
      else if G.Adj x u then
        if (completeMultipartiteGraph P).Adj y v then 1
        else if ∃ w, G.Adj x w ∧ G.Adj w u then 2 else 3
      else G.edist x u := by
  set H := completeMultipartiteGraph P
  dsimp only
  by_cases hxu : x = u
  · subst hxu; simp only [↓reduceIte]
    by_cases hyv : y = v
    · subst hyv; simp
    · simp only [hyv, ↓reduceIte]
      refine le_antisymm ?_ (two_le_edist_of_ne_of_not_adj
        (fun h ↦ hyv (congrArg Prod.snd h)) (fun h ↦ G.irrefl (tensorProd_adj.mp h).1))
      obtain ⟨c, hc⟩ := hG.exists_closed_walk_length_two x
      obtain ⟨q, hq⟩ := exists_walk_completeMultipartiteGraph_of_two_le hι y v (le_rfl : 2 ≤ 2)
      obtain ⟨w, hw⟩ := (exists_walk_tensorProd_length_iff (k := 2)).mpr ⟨⟨c, hc⟩, ⟨q, hq⟩⟩
      exact (edist_le w).trans_eq (by rw [hw]; rfl)
  · simp only [hxu, ↓reduceIte]
    by_cases hadjG : G.Adj x u
    · simp only [hadjG, ↓reduceIte]
      by_cases hadjH : H.Adj y v
      · simp only [hadjH, ↓reduceIte]
        exact edist_eq_one_iff_adj.mpr (tensorProd_adj.mpr ⟨hadjG, hadjH⟩)
      · simp only [hadjH, ↓reduceIte]
        have htwo_le : (2 : ℕ∞) ≤ (G.tensorProd H).edist (x, y) (u, v) :=
          two_le_edist_of_ne_of_not_adj (fun h ↦ hxu (congrArg Prod.fst h))
            (fun h ↦ hadjH (tensorProd_adj.mp h).2)
        by_cases htri : ∃ w, G.Adj x w ∧ G.Adj w u
        · simp only [htri, ↓reduceIte]
          refine le_antisymm ?_ htwo_le
          obtain ⟨z, hxz, hzu⟩ := htri
          obtain ⟨q, hq⟩ := exists_walk_completeMultipartiteGraph_of_two_le hι y v (le_rfl : 2 ≤ 2)
          obtain ⟨w, hw⟩ := (exists_walk_tensorProd_length_iff (k := 2)).mpr
            ⟨⟨.cons hxz (.cons hzu .nil), rfl⟩, ⟨q, hq⟩⟩
          exact (edist_le w).trans_eq (by rw [hw]; rfl)
        · simp only [htri, ↓reduceIte]
          refine le_antisymm ?_ ?_
          · let p3 : G.Walk x u := .cons hadjG (.cons hadjG.symm (.cons hadjG .nil))
            obtain ⟨q, hq⟩ :=
              exists_walk_completeMultipartiteGraph_of_two_le hι y v (by decide : 2 ≤ 3)
            obtain ⟨w, hw⟩ := (exists_walk_tensorProd_length_iff (k := 3)).mpr
              ⟨⟨p3, rfl⟩, ⟨q, hq⟩⟩
            exact (edist_le w).trans_eq (by rw [hw]; rfl)
          · refine three_le_of_two_lt (lt_of_le_of_ne htwo_le fun h2 ↦ ?_)
            obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe h2.symm
            obtain ⟨⟨p, hp⟩, -⟩ := (exists_walk_tensorProd_length_iff (k := 2)).mp ⟨w, hw⟩
            exact htri (exists_common_neighbor_of_walk_length_two hp)
    · simp only [hadjG, ↓reduceIte]
      refine le_antisymm ?_ ((G.tensorProdFst H).edist_le (x, y) (u, v))
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x u
      have h2p : 2 ≤ p.length := by rw [hp]; exact hG.one_lt_dist_of_ne_of_not_adj hxu hadjG
      obtain ⟨q, hq⟩ := exists_walk_completeMultipartiteGraph_of_two_le hι y v h2p
      obtain ⟨w, hw⟩ := (exists_walk_tensorProd_length_iff (k := p.length)).mpr ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      exact (edist_le w).trans_eq (by rw [hw, hp, (hG x u).coe_dist_eq_edist])

/-- Exact finite shortest-path distance in `G.tensorProd (completeMultipartiteGraph P)` for any
connected `G` on a nontrivial vertex type and complete multipartite graph on at least three nonempty
parts. -/
theorem dist_tensorProd_completeMultipartite {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} [Nontrivial U] (hG : G.Connected) (hι : 3 ≤ ENat.card ι)
    [∀ i, Nonempty (P i)] (x u : U) (y v : Σ i, P i) :
    (G.tensorProd (completeMultipartiteGraph P)).dist (x, y) (u, v) =
      let _ := Classical.propDecidable
      if x = u then if y = v then 0 else 2
      else if G.Adj x u then
        if (completeMultipartiteGraph P).Adj y v then 1
        else if ∃ w, G.Adj x w ∧ G.Adj w u then 2 else 3
      else G.dist x u := by
  have hconn := hG.tensorProd_completeMultipartite (P := P) hι
  have hed := edist_tensorProd_completeMultipartite hG hι x u y v
  rw [← (hconn (x, y) (u, v)).coe_dist_eq_edist, ← (hG x u).coe_dist_eq_edist] at hed
  apply Nat.cast_injective (R := ℕ∞)
  simpa only [apply_ite (Nat.cast : ℕ → ℕ∞), Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hed

/-- **Hu–Xu diameter theorem (extended version)**: for a connected graph `G` with `1 ≤ G.ediam`
and a complete multipartite graph `H = completeMultipartiteGraph P` with at least three nonempty
parts, `(G.tensorProd H).ediam` equals `G.ediam` if `3 ≤ G.ediam`, `2` if `G.ediam ≤ 2` and
`G.walkIndex ≤ 2`, and `3` if `G.ediam ≤ 2` and `2 < G.walkIndex`. -/
theorem ediam_tensorProd_completeMultipartite {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} (hG : G.Connected) (h1 : 1 ≤ G.ediam) (hι : 3 ≤ ENat.card ι)
    [∀ i, Nonempty (P i)] :
    (G.tensorProd (completeMultipartiteGraph P)).ediam =
      let _ := Classical.propDecidable
      if 3 ≤ G.ediam then G.ediam
      else if G.walkIndex ≤ 2 then 2 else 3 := by
  set H := completeMultipartiteGraph P
  dsimp only
  have hnt : Nontrivial U := nontrivial_of_ediam_ne_zero fun h0 ↦ absurd (h0 ▸ h1) (by decide)
  obtain ⟨a, b, _, hab, _, _⟩ := exists_three_ne_of_three_le_enatCard hι
  let y₀ : Σ i, P i := ⟨a, Classical.arbitrary (P a)⟩
  let v₀ : Σ i, P i := ⟨b, Classical.arbitrary (P b)⟩
  have hy₀v₀ : y₀ ≠ v₀ := fun h ↦ hab (congrArg Sigma.fst h)
  by_cases h3 : 3 ≤ G.ediam
  · simp only [h3, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun ⟨x, y⟩ ⟨u, v⟩ ↦ ?_
      rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only
      split_ifs
      · exact zero_le
      · exact le_trans (by decide : (2 : ℕ∞) ≤ 3) h3
      · exact le_trans (by decide : (1 : ℕ∞) ≤ 3) h3
      · exact le_trans (by decide : (2 : ℕ∞) ≤ 3) h3
      · exact h3
      · exact edist_le_ediam
    · have h2lt : (2 : ℕ∞) < G.ediam := lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) h3
      rw [ediam_eq_iSup_iSup_edist, lt_iSup_iff] at h2lt
      obtain ⟨x', hx'⟩ := h2lt; rw [lt_iSup_iff] at hx'; obtain ⟨u', hxu'⟩ := hx'
      have h2' := two_lt_edist_iff.mp hxu'
      have h3prod : (3 : ℕ∞) ≤ (G.tensorProd H).ediam := by
        have hlt2 : (2 : ℕ∞) < (G.tensorProd H).edist (x', y₀) (u', y₀) := by
          rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only
          simp [h2'.1, h2'.2.1, hxu']
        exact (three_le_of_two_lt hlt2).trans edist_le_ediam
      rw [ediam_eq_iSup_iSup_edist, iSup₂_le_iff]; intro x u
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hadj : G.Adj x u
        · rw [edist_eq_one_iff_adj.mpr hadj]; exact le_trans (by decide : (1 : ℕ∞) ≤ 3) h3prod
        · calc G.edist x u = (G.tensorProd H).edist (x, y₀) (u, y₀) := by
                rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only
                simp [hxu, hadj]
            _ ≤ (G.tensorProd H).ediam := edist_le_ediam
  · simp only [h3, ↓reduceIte]
    have h2 : G.ediam ≤ 2 := by by_contra hlt; push Not at hlt; exact h3 (three_le_of_two_lt hlt)
    by_cases hwi : G.walkIndex ≤ 2
    · simp only [hwi, ↓reduceIte]
      have htri := (hG.walkIndex_le_two_iff h1 h2).mp hwi
      refine le_antisymm ?_ ?_
      · refine ediam_le_of_edist_le fun ⟨x, y⟩ ⟨u, v⟩ ↦ ?_
        rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only
        split_ifs with hxu hyv hadjG hadjH hhex
        · exact zero_le
        · exact le_rfl
        · exact by decide
        · exact le_rfl
        · exact absurd (htri x u hadjG) hhex
        · exact edist_le_ediam.trans h2
      · obtain ⟨x₀⟩ := hG.nonempty
        calc (2 : ℕ∞) = (G.tensorProd H).edist (x₀, y₀) (x₀, v₀) := by
              rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only; simp [hy₀v₀]
          _ ≤ (G.tensorProd H).ediam := edist_le_ediam
    · simp only [hwi, ↓reduceIte]
      have hnot_tri : ∃ x u : U, G.Adj x u ∧ ¬ ∃ w : U, G.Adj x w ∧ G.Adj w u := by
        by_contra hall; push Not at hall; exact hwi ((hG.walkIndex_le_two_iff h1 h2).mpr hall)
      obtain ⟨x₀, u₀, hadj0, hnot0⟩ := hnot_tri
      refine le_antisymm ?_ ?_
      · refine ediam_le_of_edist_le fun ⟨x, y⟩ ⟨u, v⟩ ↦ ?_
        rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only
        split_ifs
        · exact zero_le
        · exact by decide
        · exact by decide
        · exact by decide
        · exact le_rfl
        · exact edist_le_ediam.trans (h2.trans (by decide : (2 : ℕ∞) ≤ 3))
      · calc (3 : ℕ∞) = (G.tensorProd H).edist (x₀, y₀) (u₀, y₀) := by
              rw [edist_tensorProd_completeMultipartite hG hι]; dsimp only
              simp [hadj0.ne, hadj0, hnot0]
          _ ≤ (G.tensorProd H).ediam := edist_le_ediam

/-- **Hu–Xu diameter theorem (2013)**: for a connected graph `G` with `1 ≤ G.diam` (in particular,
any finite connected graph on at least two vertices) and a complete multipartite graph
`H = completeMultipartiteGraph P` with at least three nonempty parts, `(G.tensorProd H).diam`
equals `G.diam` if `3 ≤ G.diam`, `2` if `G.diam ≤ 2` and `G.walkIndex ≤ 2`, and `3` if
`G.diam ≤ 2` and `2 < G.walkIndex`. -/
theorem diam_tensorProd_completeMultipartite {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} (hG : G.Connected) (hd : 1 ≤ G.diam) (hι : 3 ≤ ENat.card ι)
    [∀ i, Nonempty (P i)] :
    (G.tensorProd (completeMultipartiteGraph P)).diam =
      let _ := Classical.propDecidable
      if 3 ≤ G.diam then G.diam
      else if G.walkIndex ≤ 2 then 2 else 3 := by
  have hcast : (G.diam : ℕ∞) = G.ediam :=
    natCast_diam_eq_ediam_iff.mpr (ediam_ne_top_of_diam_ne_zero (by omega))
  have hed := ediam_tensorProd_completeMultipartite hG (hcast ▸ (by exact_mod_cast hd)) hι (P := P)
  rw [diam, hed]
  dsimp only
  by_cases h3 : 3 ≤ G.diam
  · have h3e : 3 ≤ G.ediam := by rw [← hcast]; exact_mod_cast h3
    simp [h3, ← hcast]
  · have h3e : ¬ 3 ≤ G.ediam := fun h3e ↦ h3 (Nat.cast_le.mp (hcast ▸ h3e))
    by_cases hwi : G.walkIndex ≤ 2 <;> simp [h3, h3e, hwi]

/-- Hu–Xu diameter specialization when `3 ≤ G.diam`. -/
theorem diam_tensorProd_completeMultipartite_of_three_le_diam {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} (hG : G.Connected) (hd : 3 ≤ G.diam) (hι : 3 ≤ ENat.card ι)
    [∀ i, Nonempty (P i)] :
    (G.tensorProd (completeMultipartiteGraph P)).diam = G.diam := by
  rw [diam_tensorProd_completeMultipartite hG (by omega) hι]; simp [hd]

/-- Hu–Xu diameter specialization when `1 ≤ G.diam ≤ 2` and `G.walkIndex ≤ 2`. -/
theorem diam_tensorProd_completeMultipartite_of_walkIndex_le_two {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} (hG : G.Connected) (hd1 : 1 ≤ G.diam) (_ : G.diam ≤ 2)
    (hwi : G.walkIndex ≤ 2) (hι : 3 ≤ ENat.card ι) [∀ i, Nonempty (P i)] :
    (G.tensorProd (completeMultipartiteGraph P)).diam = 2 := by
  rw [diam_tensorProd_completeMultipartite hG hd1 hι]
  have hnot3 : ¬ 3 ≤ G.diam := by omega
  simp [hnot3, hwi]

/-- Hu–Xu diameter specialization when `1 ≤ G.diam ≤ 2` and `2 < G.walkIndex`. -/
theorem diam_tensorProd_completeMultipartite_of_two_lt_walkIndex {U ι : Type*} {P : ι → Type*}
    {G : SimpleGraph U} (hG : G.Connected) (hd1 : 1 ≤ G.diam) (_ : G.diam ≤ 2)
    (hwi : 2 < G.walkIndex) (hι : 3 ≤ ENat.card ι) [∀ i, Nonempty (P i)] :
    (G.tensorProd (completeMultipartiteGraph P)).diam = 3 := by
  rw [diam_tensorProd_completeMultipartite hG hd1 hι]
  have hnot3 : ¬ 3 ≤ G.diam := by omega
  simp [hnot3, not_le_of_gt hwi]

/-- Canonical isomorphism identifying `⊤ : SimpleGraph V` with the complete multipartite graph
whose parts are singletons indexed by `V`. -/
def topIsoCompleteMultipartiteUnit (V : Type*) :
    (⊤ : SimpleGraph V) ≃g completeMultipartiteGraph (fun _ : V ↦ Unit) where
  toFun v := ⟨v, ()⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp

@[simp, grind =]
theorem topIsoCompleteMultipartiteUnit_apply (V : Type*) (v : V) :
    topIsoCompleteMultipartiteUnit V v = ⟨v, ()⟩ := rfl

@[simp, grind =]
theorem topIsoCompleteMultipartiteUnit_symm_apply (V : Type*) (p : Σ _ : V, Unit) :
    (topIsoCompleteMultipartiteUnit V).symm p = p.1 := rfl

/-- Exact extended shortest-path distance in `(⊤ : SimpleGraph V).tensorProd G` for any finite
type `V` with `3 ≤ Fintype.card V` and any connected graph `G` on a nontrivial vertex type `W`. -/
theorem edist_top_tensorProd {V W : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V)
    [Nontrivial W] {G : SimpleGraph W} (hG : G.Connected) (i j : V) (u v : W) :
    ((⊤ : SimpleGraph V).tensorProd G).edist (i, u) (j, v) =
      let _ := Classical.propDecidable
      if i = j then
        if G.Adj u v then (if ∃ w, G.Adj u w ∧ G.Adj w v then 2 else 3) else G.edist u v
      else if u = v then 2 else G.edist u v := by
  let e : (⊤ : SimpleGraph V).tensorProd G ≃g
      G.tensorProd (completeMultipartiteGraph (fun _ : V ↦ Unit)) :=
    Iso.tensorProdComm.trans (Iso.tensorProdCongr Iso.refl (topIsoCompleteMultipartiteUnit V))
  have he : ((⊤ : SimpleGraph V).tensorProd G).edist (i, u) (j, v) =
      (G.tensorProd (completeMultipartiteGraph (fun _ : V ↦ Unit))).edist
        (u, ⟨i, ()⟩) (v, ⟨j, ()⟩) := (e.edist_eq (i, u) (j, v)).symm
  have hcard : 3 ≤ ENat.card V := by simpa [ENat.card_eq_coe_fintype_card] using hV
  rw [he, edist_tensorProd_completeMultipartite (P := fun _ : V ↦ Unit) hG hcard u v]
  dsimp only
  by_cases hij : i = j <;> by_cases huv : u = v
  · subst huv; simp [hij]
  · by_cases hadj : G.Adj u v <;> simp [hij, huv, hadj]
  · subst huv; simp [hij]
  · by_cases hadj : G.Adj u v <;> simp [hij, huv, hadj, edist_eq_one_iff_adj.mpr]

/-- Exact finite shortest-path distance in `(⊤ : SimpleGraph V).tensorProd G` for any finite type
`V` with `3 ≤ Fintype.card V` and any connected graph `G` on a nontrivial vertex type `W`. -/
theorem dist_top_tensorProd {V W : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V)
    [Nontrivial W] {G : SimpleGraph W} (hG : G.Connected) (i j : V) (u v : W) :
    ((⊤ : SimpleGraph V).tensorProd G).dist (i, u) (j, v) =
      let _ := Classical.propDecidable
      if i = j then
        if G.Adj u v then (if ∃ w, G.Adj u w ∧ G.Adj w v then 2 else 3) else G.dist u v
      else if u = v then 2 else G.dist u v := by
  have hconn := connected_top_tensorProd hV hG
  have hed := edist_top_tensorProd hV hG i j u v
  rw [← (hconn (i, u) (j, v)).coe_dist_eq_edist, ← (hG u v).coe_dist_eq_edist] at hed
  apply Nat.cast_injective (R := ℕ∞)
  simpa only [apply_ite (Nat.cast : ℕ → ℕ∞), Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hed

end CompleteMultipartiteTensorMetric

/-! ### 5. Exact Block Distance Matrices of `(⊤ : SimpleGraph (Fin n)).tensorProd G` -/

section BlockDistanceMatrix

private lemma distanceMatrix_top_tensorProd_offDiag_or_not_adj {n : ℕ} (hn : 3 ≤ n) {W : Type*}
    [Nontrivial W] [DecidableEq W] {G : SimpleGraph W} (hG : G.Connected)
    (R : Type*) [Semiring R] (i j : Fin n) (u v : W) (h : i ≠ j ∨ ¬ G.Adj u v) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd G).distanceMatrix R (i, u) (j, v) =
      (if i = j then 0 else if u = v then 2 else 0) + G.distanceMatrix R u v := by
  rw [distanceMatrix_apply, dist_top_tensorProd (by simpa using hn) hG i j u v]
  rw [distanceMatrix_apply]
  by_cases hij : i = j
  · have hnadj : ¬ G.Adj u v := h.resolve_left (not_not.mpr hij)
    simp [hij, hnadj]
  · by_cases huv : u = v <;> simp [hij, huv]

/-- Exact block formula for the distance matrix of `(⊤ : SimpleGraph (Fin n)).tensorProd G` when
`3 ≤ n` and `G` is connected and triangle-free (`G.CliqueFree 3`) on a nontrivial vertex type. -/
theorem distanceMatrix_top_tensorProd_of_cliqueFree {n : ℕ} (hn : 3 ≤ n) {W : Type*}
    [Nontrivial W] [DecidableEq W] {G : SimpleGraph W} (hG : G.Connected)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (R : Type*) [Semiring R]
    (i j : Fin n) (u v : W) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd G).distanceMatrix R (i, u) (j, v) =
      if i = j then 2 * G.adjMatrix R u v + G.distanceMatrix R u v
      else (if u = v then 2 else 0) + G.distanceMatrix R u v := by
  by_cases h : i ≠ j ∨ ¬ G.Adj u v
  · rw [distanceMatrix_top_tensorProd_offDiag_or_not_adj hn hG R i j u v h]
    by_cases hij : i = j
    · simp [hij, h.resolve_left (not_not.mpr hij)]
    · simp [hij]
  · push Not at h; obtain ⟨rfl, hadj⟩ := h
    have hnot : ¬ ∃ w : W, G.Adj u w ∧ G.Adj w v := fun ⟨w, huw, hwv⟩ ↦
      hcf {u, v, w} (is3Clique_triple_iff.mpr ⟨hadj, huw, hwv.symm⟩)
    rw [distanceMatrix_apply, dist_top_tensorProd (by simpa using hn) hG i i u v]
    simp [hadj, hnot, dist_eq_one_iff_adj.mpr hadj]
    norm_num

/-- Exact block formula for the distance matrix of `(⊤ : SimpleGraph (Fin n)).tensorProd G` when
`3 ≤ n` and `G` is a connected graph on a nontrivial vertex type in which every edge belongs to a
triangle. -/
theorem distanceMatrix_top_tensorProd_of_edge_in_triangle {n : ℕ} (hn : 3 ≤ n) {W : Type*}
    [Nontrivial W] [DecidableEq W] {G : SimpleGraph W} (hG : G.Connected)
    [DecidableRel G.Adj] (htri : ∀ x y : W, G.Adj x y → ∃ w : W, G.Adj x w ∧ G.Adj w y)
    (R : Type*) [Semiring R] (i j : Fin n) (u v : W) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd G).distanceMatrix R (i, u) (j, v) =
      if i = j then G.adjMatrix R u v + G.distanceMatrix R u v
      else (if u = v then 2 else 0) + G.distanceMatrix R u v := by
  by_cases h : i ≠ j ∨ ¬ G.Adj u v
  · rw [distanceMatrix_top_tensorProd_offDiag_or_not_adj hn hG R i j u v h]
    by_cases hij : i = j
    · simp [hij, h.resolve_left (not_not.mpr hij)]
    · simp [hij]
  · push Not at h; obtain ⟨rfl, hadj⟩ := h
    rw [distanceMatrix_apply, dist_top_tensorProd (by simpa using hn) hG i i u v]
    simp [hadj, htri u v hadj, dist_eq_one_iff_adj.mpr hadj]
    norm_num

end BlockDistanceMatrix

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive Weichsel witness: `(⊤ : SimpleGraph (Fin 3)).tensorProd (cycleGraph 4)` is
connected because `K_3` is non-bipartite. -/
theorem connected_top_fin_three_tensorProd_cycleGraph_four :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (cycleGraph 4)).Connected :=
  connected_top_tensorProd (by decide : 3 ≤ Fintype.card (Fin 3)) connected_cycleGraph_add_one

/-- Negative Weichsel witness: `(⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph 4)` is
disconnected because both `K_2` and `C_4` are bipartite. -/
theorem not_connected_top_fin_two_tensorProd_cycleGraph_four :
    ¬ ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph 4)).Connected := by
  rw [connected_tensorProd_iff connected_top connected_cycleGraph_add_one]
  push Not
  refine ⟨?_, IsBipartite.cycleGraph_of_even (by decide)⟩
  rw [show (completeGraph (Fin 2)) = cycleGraph 2 from cycleGraph_two_eq_top.symm]
  exact IsBipartite.cycleGraph_of_even (by decide)

/-- The complete graph `K_3` on `Fin 3` has walk-existence index `2`. -/
theorem walkIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).walkIndex = 2 := by
  have h1 : 1 ≤ (⊤ : SimpleGraph (Fin 3)).ediam := by rw [ediam_top]
  have h2 : (⊤ : SimpleGraph (Fin 3)).ediam ≤ 2 := by rw [ediam_top]; decide
  have hle : (⊤ : SimpleGraph (Fin 3)).walkIndex ≤ 2 :=
    ((connected_top : (⊤ : SimpleGraph (Fin 3)).Connected).walkIndex_le_two_iff h1 h2).mpr
      (by decide)
  have hge : (2 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 3)).walkIndex := by
    by_contra hlt; push Not at hlt
    have hle1 : (⊤ : SimpleGraph (Fin 3)).walkIndex ≤ ((1 : ℕ) : ℕ∞) :=
      (ENat.lt_add_one_iff (by decide : ((1 : ℕ) : ℕ∞) ≠ ⊤)).mp hlt
    obtain ⟨p, hp⟩ := (walkIndex_le_iff.mp hle1) (0 : Fin 3) 0 1 le_rfl
    exact (⊤ : SimpleGraph (Fin 3)).irrefl (Walk.adj_of_length_eq_one hp)
  exact le_antisymm hle hge

private lemma iso_diam_eq {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} (e : G ≃g H) :
    G.diam = H.diam := by
  have hed : G.ediam = H.ediam := by
    simp only [ediam_eq_iSup_iSup_edist]
    refine le_antisymm (iSup₂_le fun u v ↦ ?_) (iSup₂_le fun u v ↦ ?_)
    · rw [← e.edist_eq u v]; exact edist_le_ediam
    · rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, e.edist_eq]; exact edist_le_ediam
  rw [diam, diam, hed]

/-- Hu–Xu witness for `diam = 2`: `((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 4)))`
has diameter `2` since `K_3` has diameter `1` and walk-existence index `2`. -/
theorem diam_top_fin_three_tensorProd_top_fin_four :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 4))).diam = 2 := by
  let e : (⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 4)) ≃g
      (⊤ : SimpleGraph (Fin 3)).tensorProd (completeMultipartiteGraph (fun _ : Fin 4 ↦ Unit)) :=
    Iso.tensorProdCongr Iso.refl (topIsoCompleteMultipartiteUnit (Fin 4))
  rw [iso_diam_eq e, diam_tensorProd_completeMultipartite_of_walkIndex_le_two connected_top
    (by simp) (by simp) (by rw [walkIndex_top_fin_three])
    (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide)]

/-- The 3-vertex path `pathGraph 3` is bipartite and therefore satisfies `2 < walkIndex`. -/
theorem two_lt_walkIndex_pathGraph_three : 2 < (pathGraph 3).walkIndex := by
  rw [walkIndex_eq_top_of_isBipartite (IsBipartite.pathGraph 3)]
  decide

/-- Hu–Xu witness for `diam = 3`: `((pathGraph 3).tensorProd (⊤ : SimpleGraph (Fin 4)))` has
diameter `3` since `pathGraph 3` has diameter `2` and `2 < walkIndex`. -/
theorem diam_pathGraph_three_tensorProd_top_fin_four :
    ((pathGraph 3).tensorProd (⊤ : SimpleGraph (Fin 4))).diam = 3 := by
  let e : (pathGraph 3).tensorProd (⊤ : SimpleGraph (Fin 4)) ≃g
      (pathGraph 3).tensorProd (completeMultipartiteGraph (fun _ : Fin 4 ↦ Unit)) :=
    Iso.tensorProdCongr Iso.refl (topIsoCompleteMultipartiteUnit (Fin 4))
  have hdiam : (pathGraph 3).diam = 2 := diam_pathGraph 3
  rw [iso_diam_eq e, diam_tensorProd_completeMultipartite_of_two_lt_walkIndex
    (connected_pathGraph_add_one 2) (by simp [hdiam]) (by simp [hdiam])
    two_lt_walkIndex_pathGraph_three
    (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide)]

end Witnesses

end SimpleGraph
