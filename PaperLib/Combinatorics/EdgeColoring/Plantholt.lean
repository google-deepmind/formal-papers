module

public import PaperLib.Combinatorics.EdgeColoring.Vizing

import PaperLib.Combinatorics.EdgeColoring.Detachment
import PaperLib.Combinatorics.SimpleGraph.LocalMultigraphVizing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plantholt's Edge-Coloring Theorem for Graphs with a Spanning Star

This module proves Plantholt's theorem (M. Plantholt, *The chromatic index of graphs with a
spanning star*, J. Graph Theory **5** (1981), no. 1, 45–53, Theorem 1) for finite simple graphs on
$k + 1$ vertices ($k > 0$ even) with maximum degree $\Delta(G) = k$ (equivalently, containing a
spanning star): such a graph is properly $k$-edge-colorable if and only if $|E(G)| \le k^2 / 2$.
All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.card_edgeFinset_le_sq_div_two_of_colorable_lineGraph` and
  `SimpleGraph.exists_degree_eq_and_maxDegree_eq_of_card_edgeFinset_eq_sq_div_two`: necessity
  $|E(G)| \le k^2 / 2$ and universal-vertex pigeonhole when $|E(G)| = k^2 / 2$.
- `SimpleGraph.colorable_lineGraph_of_card_edgeFinset_le`,
  `SimpleGraph.exists_plantholt_graph_colorable_lineGraph`,
  `SimpleGraph.not_colorable_lineGraph_top_of_even`, `SimpleGraph.plantholt_sharp_edge_bound_four`,
  `SimpleGraph.plantholt_sharp_odd_three`: base cases, infinite extremal family, and edge/parity
  sharpness witnesses.
- `SimpleGraph.colorable_lineGraph_of_plantholt`: Plantholt's sufficiency theorem via edge-padding
  to $2r^2$ edges, local hub multigraph Vizing extension
  (`Graph.nonempty_edgeColoring_of_hub_bound`), equitable Kempe-component edge-coloring, and fair
  colored detachment (`LoopedMultigraph.exists_detachment_approxEq`).
- `SimpleGraph.colorable_lineGraph_iff_card_edgeFinset_le_of_plantholt`,
  `SimpleGraph.colorable_lineGraph_of_card_edgeFinset_le_sq_div_two`,
  `SimpleGraph.colorable_lineGraph_of_card_edgeFinset_eq_sq_div_two`,
  `SimpleGraph.exists_isProperEdgeColoring_of_plantholt`: biconditional, $\Delta$-free, exact-edge,
  and `EdgeLabeling` corollaries.

## References

* Anastasia Halfpap, *A note on the rainbow Turán number of brooms with length 2 handles*,
  arXiv:2512.15978 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Necessity, pigeonhole, base cases, and sharpness (standard Lean axioms) -/

section StandardAxioms

private lemma maxDegree_le_of_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (h : ∀ v : V, G.degree v ≤ d) :
    G.maxDegree ≤ d := by
  by_cases hne : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex; rw [hv]; exact h v
  · have hE : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 hne)
    simp [SimpleGraph.maxDegree, hE]

private lemma two_mul_card_colorClass_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) (hprop : G.IsProperEdgeColoring c) (a : Fin k)
    [DecidablePred fun e : G.edgeSet ↦ c e = a] :
    2 * (Finset.univ.filter fun e : G.edgeSet ↦ c e = a).card ≤ Fintype.card V := by
  let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ c e = a
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ h : G.Adj u v, c.get u v h = a
      symm := ⟨fun {u v} ⟨h, hc⟩ ↦
        ⟨h.symm, (congrArg c (Subtype.ext Sym2.eq_swap)).trans hc⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩ }
  classical
  have hdeg : ∀ v : V, H.degree v ≤ 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    rcases (mem_neighborFinset H v w₁).1 hw₁ with ⟨h₁, hc₁⟩
    rcases (mem_neighborFinset H v w₂).1 hw₂ with ⟨h₂, hc₂⟩
    exact (isProperEdgeColoring_iff_forall_adj.1 hprop) v w₁ w₂ h₁ h₂ (hc₁.trans hc₂.symm)
  have hsum : 2 * #H.edgeFinset ≤ Fintype.card V := by
    rw [← sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_le_sum fun v _ ↦ hdeg v).trans (by simp)
  have hcard_eq : S.card = #H.edgeFinset := by
    refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun e he ↦ ?_
    · rw [Finset.mem_filter] at he; rw [mem_edgeFinset]
      rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v => exact ⟨he', he.2⟩
    · rw [mem_edgeFinset] at he; induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨huv, hcol⟩
        exact ⟨⟨s(u, v), huv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol⟩, rfl⟩
  rwa [hcard_eq]

/-- Necessity direction of Plantholt's theorem: if $k$ is even and $G$ is a properly
$k$-edge-colorable simple graph on $k + 1$ vertices, then $|E(G)| \le k^2 / 2$. -/
theorem card_edgeFinset_le_sq_div_two_of_colorable_lineGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (heven : Even k)
    (hcard : Fintype.card V = k + 1) (hcol : G.lineGraph.Colorable k) :
    #G.edgeFinset ≤ k ^ 2 / 2 := by
  classical
  obtain ⟨c, hprop⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.1 hcol
  rcases heven with ⟨r, rfl⟩
  have hclass : ∀ a : Fin (r + r), (Finset.univ.filter fun e : G.edgeSet ↦ c e = a).card ≤ r :=
    fun a ↦ by have h2 := two_mul_card_colorClass_le c hprop a; rw [hcard] at h2; omega
  have hpart : #G.edgeFinset =
      ∑ a : Fin (r + r), (Finset.univ.filter fun e : G.edgeSet ↦ c e = a).card := by
    rw [edgeFinset_card, ← Finset.card_univ]
    convert Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := c)
      fun _ _ ↦ Finset.mem_univ _
  have hsum : #G.edgeFinset ≤ (r + r) * r := by
    rw [hpart]; exact (Finset.sum_le_sum fun a _ ↦ hclass a).trans (by simp)
  have hsq : (r + r) ^ 2 / 2 = (r + r) * r := by
    have : (r + r) ^ 2 = 2 * ((r + r) * r) := by ring
    omega
  omega

/-- Every simple graph $G$ on $k + 1$ vertices ($k$ even) with exactly $k^2 / 2$ edges contains a
universal vertex of degree $k$, and hence satisfies $\Delta(G) = k$. -/
theorem exists_degree_eq_and_maxDegree_eq_of_card_edgeFinset_eq_sq_div_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (heven : Even k)
    (hcard : Fintype.card V = k + 1) (hedges : #G.edgeFinset = k ^ 2 / 2) :
    (∃ v : V, G.degree v = k) ∧ G.maxDegree = k := by
  have hdeg_le : ∀ v : V, G.degree v ≤ k := fun v ↦ by have := G.degree_lt_card_verts v; omega
  have hex : ∃ v : V, G.degree v = k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨v⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
      exact ⟨v, Nat.eq_zero_of_le_zero (hdeg_le v)⟩
    · by_contra hno; push Not at hno
      have hle_sub : ∀ v : V, G.degree v ≤ k - 1 := fun v ↦ by
        have := hdeg_le v; have := hno v; omega
      have hsum : ∑ v : V, G.degree v ≤ (k + 1) * (k - 1) :=
        (Finset.sum_le_sum fun v _ ↦ hle_sub v).trans (by simp [hcard])
      rw [sum_degrees_eq_twice_card_edges, hedges] at hsum
      rcases heven with ⟨r, rfl⟩
      have h2 : 2 * ((r + r) ^ 2 / 2) = (r + r) ^ 2 := by
        have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
        omega
      rw [h2] at hsum; zify [show 1 ≤ r + r by omega] at hsum; nlinarith
  refine ⟨hex, le_antisymm (maxDegree_le_of_forall G hdeg_le) ?_⟩
  obtain ⟨v, hv⟩ := hex; exact hv ▸ G.degree_le_maxDegree v

/-- Any finite simple graph with at most $m$ edges is properly $m$-edge-colorable (by assigning
distinct colors in `Fin m` to all edges). In particular, this gives the unconditional $k = 2$ base
case of Plantholt's theorem (`#G.edgeFinset ≤ 2 = 2^2 / 2`). -/
theorem colorable_lineGraph_of_card_edgeFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hedges : #G.edgeFinset ≤ m) :
    G.lineGraph.Colorable m := by
  classical
  have hcard_e : Fintype.card G.edgeSet ≤ m := by rwa [← edgeFinset_card]
  let e : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  let c : G.EdgeLabeling (Fin m) := fun x ↦ Fin.castLE hcard_e (e x)
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  refine ⟨c, isProperEdgeColoring_iff.2 fun e₁ e₂ hadj heq ↦ ?_⟩
  exact G.lineGraph.loopless.irrefl e₁ (e.injective (Fin.castLE_injective hcard_e heq) ▸ hadj)

/-- Helper graph on `ZMod (2 * m + 1)` obtained from $K_{2m + 1}$ by deleting the zero color class
of the sum edge-coloring `(u, v) ↦ u + v`. -/
private def zmodSumSubGraph (m : ℕ) : SimpleGraph (ZMod (2 * m + 1)) where
  Adj u v := u ≠ v ∧ u + v ≠ 0
  symm := ⟨fun {u v} ⟨hne, hsum⟩ ↦ ⟨hne.symm, fun h ↦ hsum ((add_comm u v).trans h)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma zmod_add_self_eq_zero_iff (m : ℕ) (u : ZMod (2 * m + 1)) :
    u + u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hu : IsUnit (2 : ZMod (2 * m + 1)) :=
    (ZMod.isUnit_iff_coprime 2 (2 * m + 1)).2 (Nat.coprime_two_left.2 (odd_two_mul_add_one m))
  exact hu.mul_right_eq_zero.1 ((two_mul u).trans h)

/-- Infinite unconditional base family for Plantholt's theorem under standard Lean axioms: for every
even $k > 0$, there exists a simple graph $G$ on `Fin (k + 1)` with $\Delta(G) = k$,
$|E(G)| = k^2 / 2$, and a proper $k$-edge-colorable line graph (constructed by deleting the zero
color class from the canonical sum edge-coloring of $K_{k+1}$ on $\mathbb{Z} / (k + 1)\mathbb{Z}$).
-/
theorem exists_plantholt_graph_colorable_lineGraph {k : ℕ} (heven : Even k) (hk : 0 < k) :
    ∃ (G : SimpleGraph (Fin (k + 1))) (_ : DecidableRel G.Adj),
      G.maxDegree = k ∧ #G.edgeFinset = k ^ 2 / 2 ∧ G.lineGraph.Colorable k := by
  classical
  rcases heven with ⟨m, rfl⟩
  let H : SimpleGraph (ZMod (2 * m + 1)) := zmodSumSubGraph m
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hcardZ : Fintype.card (ZMod (2 * m + 1)) = m + m + 1 := by rw [ZMod.card]; omega
  have hdeg0 : H.degree 0 = m + m := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : H.neighborFinset 0 = Finset.univ.erase 0 := by
      ext v; rw [mem_neighborFinset]
      simp only [H, zmodSumSubGraph, zero_add, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm, h⟩⟩
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardZ]; omega
  have hdeg_ne : ∀ u : ZMod (2 * m + 1), u ≠ 0 → H.degree u = m + m - 1 := by
    intro u hu; rw [← card_neighborFinset_eq_degree]
    have hnb : H.neighborFinset u = (Finset.univ.erase u).erase (-u) := by
      ext v; rw [mem_neighborFinset]
      simp only [H, zmodSumSubGraph, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨huv, hsum⟩ ↦ ⟨fun hvu ↦ hsum (hvu ▸ add_neg_cancel u), huv.symm⟩,
        fun ⟨hvneg, hvu⟩ ↦ ⟨hvu.symm, fun hsum ↦ hvneg (eq_neg_of_add_eq_zero_right hsum)⟩⟩
    have hneg_ne : -u ≠ u := fun h ↦
      hu ((zmod_add_self_eq_zero_iff m u).1 (by rw [← add_neg_cancel u, h]))
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hneg_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardZ]; omega
  have hdeg_le : ∀ u : ZMod (2 * m + 1), H.degree u ≤ m + m := fun u ↦ by
    by_cases hu : u = 0 <;> [rw [hu, hdeg0]; (rw [hdeg_ne u hu]; omega)]
  have hmaxH : H.maxDegree = m + m :=
    le_antisymm (maxDegree_le_of_forall H hdeg_le) (hdeg0 ▸ H.degree_le_maxDegree 0)
  have hedgesH : #H.edgeFinset = (m + m) ^ 2 / 2 := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (2 * m + 1))), hdeg0] at hsum
    have hcard_erase : (Finset.univ.erase (0 : ZMod (2 * m + 1))).card = m + m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardZ]; omega
    have hrest : ∑ u ∈ Finset.univ.erase (0 : ZMod (2 * m + 1)), H.degree u =
        (m + m) * (m + m - 1) := by
      rw [Finset.sum_congr rfl fun u hu ↦ hdeg_ne u (Finset.mem_erase.1 hu).1, Finset.sum_const,
        hcard_erase, smul_eq_mul]
    rw [hrest] at hsum
    have hmul : m + m + (m + m) * (m + m - 1) = (m + m) ^ 2 := by
      zify [show 1 ≤ m + m by omega]; ring
    have hsq : (m + m) ^ 2 = 2 * (2 * m * m) := by ring
    omega
  have hcolH : H.lineGraph.Colorable (m + m) := by
    let Pal := {x : ZMod (2 * m + 1) // x ≠ 0}
    have hcardPal : Fintype.card Pal = m + m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardZ]; omega
    let ePal : Pal ≃ Fin (m + m) := Fintype.equivFinOfCardEq hcardPal
    let c : H.EdgeLabeling (Fin (m + m)) :=
      EdgeLabeling.mk (fun u v h ↦ ePal ⟨u + v, h.2⟩) (fun u v _ ↦ by simp [add_comm])
    rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
    refine ⟨c, isProperEdgeColoring_iff_forall_adj.2 fun v w₁ w₂ _ _ heq ↦
      add_left_cancel (congrArg Subtype.val (ePal.injective heq))⟩
  let eV : ZMod (2 * m + 1) ≃ Fin (m + m + 1) := Fintype.equivFinOfCardEq hcardZ
  let G : SimpleGraph (Fin (m + m + 1)) := H.map eV.toEmbedding
  let iso : H ≃g G := Iso.map eV H
  refine ⟨G, inferInstance, by rw [← iso.maxDegree_eq, hmaxH],
    by rw [← iso.card_edgeFinset_eq, hedgesH], ?_⟩
  obtain ⟨c, hprop⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.1 hcolH
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  exact ⟨c.pullback iso.symm.toHom, hprop.pullback_of_injective iso.symm.toHom iso.symm.injective⟩

/-- Hypothesis sharpness for Plantholt's theorem (exceeding $k^2 / 2$ edges on $K_{k+1}$): for every
even $k > 0$, the complete graph $K_{k+1}$ has $\Delta(K_{k+1}) = k$ and
$|E(K_{k+1})| = k(k + 1)/2 > k^2 / 2$, and is not properly $k$-edge-colorable. -/
theorem not_colorable_lineGraph_top_of_even {k : ℕ} (heven : Even k) (hk : 0 < k) :
    (⊤ : SimpleGraph (Fin (k + 1))).maxDegree = k ∧
      k ^ 2 / 2 < #(⊤ : SimpleGraph (Fin (k + 1))).edgeFinset ∧
      ¬ (⊤ : SimpleGraph (Fin (k + 1))).lineGraph.Colorable k := by
  have hdeg : ∀ v : Fin (k + 1), (⊤ : SimpleGraph (Fin (k + 1))).degree v = k := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]; omega
  have hmax : (⊤ : SimpleGraph (Fin (k + 1))).maxDegree = k :=
    le_antisymm (maxDegree_le_of_forall _ fun v ↦ (hdeg v).le)
      ((hdeg ⟨0, Nat.succ_pos k⟩).symm.trans_le
        ((⊤ : SimpleGraph (Fin (k + 1))).degree_le_maxDegree _))
  have h2e : 2 * #(⊤ : SimpleGraph (Fin (k + 1))).edgeFinset = k * (k + 1) := by
    rw [← sum_degrees_eq_twice_card_edges]; simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hgt : k ^ 2 / 2 < #(⊤ : SimpleGraph (Fin (k + 1))).edgeFinset := by
    rcases heven with ⟨r, rfl⟩
    have hsq : (r + r) ^ 2 / 2 = 2 * r * r := by
      have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
      omega
    have hprod : (r + r) * (r + r + 1) = 2 * (2 * r * r + r) := by ring
    omega
  refine ⟨hmax, hgt, fun hcol ↦ ?_⟩
  have hle := card_edgeFinset_le_sq_div_two_of_colorable_lineGraph heven (Fintype.card_fin _) hcol
  omega

/-- Single-edge sharpness of the bound $|E(G)| \le k^2 / 2$ at $k = 4$: deleting one edge from
$K_5$ yields a $5$-vertex graph with $\Delta(G) = 4$ and $|E(G)| = 9 = 4^2 / 2 + 1$ that is not
properly $4$-edge-colorable. -/
theorem plantholt_sharp_edge_bound_four :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      G.maxDegree = 4 ∧ #G.edgeFinset = 4 ^ 2 / 2 + 1 ∧ ¬ G.lineGraph.Colorable 4 := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)
      symm := ⟨fun {_ _} ⟨hne, h1, h2⟩ ↦
        ⟨hne.symm, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩, fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let _ : DecidableRel G.Adj := fun i j ↦ by dsimp [G]; infer_instance
  have hmax : G.maxDegree = 4 := by decide
  have hedges : #G.edgeFinset = 9 := by decide
  refine ⟨G, inferInstance, hmax, by omega, fun hcol ↦ ?_⟩
  have hle := card_edgeFinset_le_sq_div_two_of_colorable_lineGraph (k := 4)
    (by decide) (Fintype.card_fin 5) hcol
  omega

/-- Parity sharpness for Plantholt's equivalence: for odd $k = 3$, the complete graph $K_4$ has
$|V(K_4)| = 3 + 1$, $\Delta(K_4) = 3$, and a proper $3$-edge-colorable line graph, yet
$|E(K_4)| = 6 > 3^2 / 2 = 4$, showing that `Even k` cannot be dropped from the necessity half of
Plantholt's theorem. -/
theorem plantholt_sharp_odd_three :
    Odd 3 ∧ Fintype.card (Fin 4) = 3 + 1 ∧
      (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).lineGraph.Colorable 3 ∧
      3 ^ 2 / 2 < #(⊤ : SimpleGraph (Fin 4)).edgeFinset := by
  refine ⟨⟨1, rfl⟩, Fintype.card_fin 4, by decide, ?_, by decide⟩
  exact colorable_lineGraph_iff_exists_isProperEdgeColoring.2
    ⟨topFinFourEdgeColoring, isProperEdgeColoring_topFinFour⟩

end StandardAxioms

/-! ### 2. Proof of Plantholt's theorem (standard Lean axioms) -/

section PlantholtProof

open scoped Graph

/-! #### 2a. Hub multigraph on `Option A` -/

private abbrev PlantholtHubEdge {A : Type*} (G_A : SimpleGraph A) (d : A → ℕ) :=
  G_A.edgeSet ⊕ (u : A) × Fin (d u)

private def plantholtHubGraph {A : Type*} (G_A : SimpleGraph A) (d : A → ℕ) :
    Graph (Option A) (PlantholtHubEdge G_A d) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | Sum.inl e₀ => s(x, y) = e₀.val.map Option.some
    | Sum.inr p => s(x, y) = s(none, some p.1)
  isLink_symm e _ := ⟨fun _ _ h ↦ by cases e <;> simpa only [Sym2.eq_swap] using h⟩
  eq_or_eq_of_isLink_of_isLink e u v w z h₁ h₂ := by
    have hsym : s(u, v) = s(w, z) := by cases e <;> exact h₁.trans h₂.symm
    rcases Sym2.eq_iff.1 hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; cases e with
    | inl e₀ =>
      rcases e₀ with ⟨e', _⟩
      induction e' using Sym2.ind with | _ u v => exact ⟨some u, some v, rfl⟩
    | inr p => exact ⟨none, some p.1, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma plantholtHubGraph_loopless {A : Type*} (G_A : SimpleGraph A) (d : A → ℕ) :
    (plantholtHubGraph G_A d).Loopless where
  not_isLoopAt e x h := by
    cases e with
    | inl e₀ =>
      rcases e₀ with ⟨e', he'⟩; induction e' using Sym2.ind with
      | _ u v =>
        change s(x, x) = s(some u, some v) at h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G_A.loopless.irrefl u (Option.some.inj (h1.symm.trans h2) ▸ he')
        · exact G_A.loopless.irrefl u (Option.some.inj (h2.symm.trans h1) ▸ he')
    | inr p =>
      change s(x, x) = s(none, some p.1) at h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1.symm.trans h2
      · cases h2.symm.trans h1

private lemma plantholtHubGraph_inc_inl_none {A : Type*} {G_A : SimpleGraph A} {d : A → ℕ}
    (e₀ : G_A.edgeSet) : ¬ (plantholtHubGraph G_A d).Inc (Sum.inl e₀) none := by
  rintro ⟨y, h⟩; rcases e₀ with ⟨e', _⟩; induction e' using Sym2.ind with
  | _ u v =>
    change s(none, y) = s(some u, some v) at h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private lemma plantholtHubGraph_inc_inl_some {A : Type*} {G_A : SimpleGraph A} {d : A → ℕ}
    (e₀ : G_A.edgeSet) (u : A) :
    (plantholtHubGraph G_A d).Inc (Sum.inl e₀) (some u) ↔ u ∈ e₀.val := by
  rcases e₀ with ⟨e', _⟩; induction e' using Sym2.ind with
  | _ x y =>
    refine ⟨fun ⟨z, h⟩ ↦ ?_, fun hu ↦ ?_⟩
    · change s(some u, z) = s(some x, some y) at h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (cases Option.some.inj h1; simp)
    · rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact ⟨some y, rfl⟩
      · exact ⟨some x, Sym2.eq_swap⟩

private lemma plantholtHubGraph_inc_inr_none {A : Type*} {G_A : SimpleGraph A} {d : A → ℕ}
    (p : (u : A) × Fin (d u)) : (plantholtHubGraph G_A d).Inc (Sum.inr p) none :=
  ⟨some p.1, rfl⟩

private lemma plantholtHubGraph_inc_inr_some {A : Type*} {G_A : SimpleGraph A} {d : A → ℕ}
    (p : (u : A) × Fin (d u)) (u : A) :
    (plantholtHubGraph G_A d).Inc (Sum.inr p) (some u) ↔ p.1 = u := by
  refine ⟨fun ⟨z, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨none, Sym2.eq_swap⟩⟩
  change s(some u, z) = s(none, some p.1) at h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · cases h1
  · exact (Option.some.inj h1).symm

private lemma plantholtHubGraph_incidenceCount_none {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) (d : A → ℕ) :
    (plantholtHubGraph G_A d).incidenceCount none = ∑ u : A, d u := by
  classical
  rw [Graph.incidenceCount_def]
  have hset : (plantholtHubGraph G_A d).incidenceSet none = Set.range Sum.inr := by
    ext e; rw [Graph.mem_incidenceSet]; cases e with
    | inl e₀ => simp [plantholtHubGraph_inc_inl_none]
    | inr p => simp [plantholtHubGraph_inc_inr_none]
  rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_sigma]; simp

private lemma plantholtHubGraph_ncard_isLink_none_some {A : Type*}
    (G_A : SimpleGraph A) (d : A → ℕ) (u : A) :
    {e : PlantholtHubEdge G_A d | (plantholtHubGraph G_A d).IsLink e none (some u)}.ncard =
      d u := by
  let f : Fin (d u) → PlantholtHubEdge G_A d := fun i ↦ Sum.inr ⟨u, i⟩
  have hfinj : Function.Injective f :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
  have hset : {e : PlantholtHubEdge G_A d | (plantholtHubGraph G_A d).IsLink e none (some u)} =
      Set.range f := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_range, f]; cases e with
    | inl e₀ => exact ⟨fun h ↦ (plantholtHubGraph_inc_inl_none e₀ ⟨some u, h⟩).elim,
        fun ⟨_, h⟩ ↦ by cases h⟩
    | inr p =>
      refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ by cases hi; rfl⟩
      have hpu := (plantholtHubGraph_inc_inr_some p u).1 ⟨none, h.symm⟩
      rcases p with ⟨w, i⟩; subst hpu; exact ⟨i, rfl⟩
  rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma plantholtHubGraph_incidenceCount_some {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) [DecidableRel G_A.Adj] (d : A → ℕ) (u : A) :
    (plantholtHubGraph G_A d).incidenceCount (some u) = G_A.degree u + d u := by
  classical
  rw [Graph.incidenceCount_def]
  let f₁ : G_A.neighborFinset u → PlantholtHubEdge G_A d :=
    fun w ↦ Sum.inl ⟨s(u, w.val), (mem_neighborFinset G_A u w.val).1 w.property⟩
  let f₂ : Fin (d u) → PlantholtHubEdge G_A d := fun i ↦ Sum.inr ⟨u, i⟩
  have hset : (plantholtHubGraph G_A d).incidenceSet (some u) = Set.range f₁ ∪ Set.range f₂ := by
    ext e; rw [Graph.mem_incidenceSet, Set.mem_union]; cases e with
    | inl e₀ =>
      rw [plantholtHubGraph_inc_inl_some]
      have hnot : Sum.inl e₀ ∉ Set.range f₂ := by rintro ⟨_, h⟩; cases h
      simp only [hnot, or_false, f₁, Set.mem_range, Sum.inl.injEq]
      refine ⟨fun hu ↦ ?_, fun ⟨w, hw⟩ ↦ by rw [← congrArg Subtype.val hw]; simp⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hu
      exact ⟨⟨w, (mem_neighborFinset G_A u w).2 (by simpa [hw] using e₀.property)⟩,
        Subtype.ext hw.symm⟩
    | inr p =>
      rw [plantholtHubGraph_inc_inr_some]
      have hnot : Sum.inr p ∉ Set.range f₁ := by rintro ⟨_, h⟩; cases h
      simp only [hnot, false_or, f₂, Set.mem_range, Sum.inr.injEq]
      exact ⟨fun hpu ↦ by rcases p with ⟨w, i⟩; subst hpu; exact ⟨i, rfl⟩,
        fun ⟨i, hi⟩ ↦ by cases hi; rfl⟩
  have hdisj : Disjoint (Set.range f₁) (Set.range f₂) :=
    Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by rw [← h1] at h2; cases h2
  have hinj₁ : Function.Injective f₁ := fun w₁ w₂ h ↦ by
    rcases Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inl.inj h)) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exact (G_A.ne_of_adj ((mem_neighborFinset G_A u w₂.val).1 w₂.property) h1).elim
  have hinj₂ : Function.Injective f₂ :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hinj₁, Set.ncard_range_of_injective hinj₂,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_neighborFinset_eq_degree, Fintype.card_fin]

private lemma plantholtHubGraph_deleteVerts_none_edgeColoring {A : Type*}
    (G_A : SimpleGraph A) (d : A → ℕ) {k : ℕ}
    (c₀ : G_A.EdgeLabeling (Fin k)) (hc₀ : G_A.IsProperEdgeColoring c₀) :
    Nonempty (((plantholtHubGraph G_A d).deleteVerts {none}).EdgeColoring (Fin k)) := by
  let M := plantholtHubGraph G_A d
  have hne_inr : ∀ p : (u : A) × Fin (d u), Sum.inr p ∉ E(M.deleteVerts {none}) := by
    intro p hp; rw [M.edgeSet_deleteVerts] at hp; obtain ⟨x, y, hlink, hx, hy⟩ := hp
    change s(x, y) = s(none, some p.1) at hlink
    rcases Sym2.eq_iff.1 hlink with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hx rfl; exact hy rfl]
  let col : E(M.deleteVerts {none}) → Fin k := fun e ↦
    match h : e.val with | Sum.inl e₀ => c₀ e₀ | Sum.inr p => (hne_inr p (h ▸ e.property)).elim
  refine ⟨Graph.EdgeColoring.mk col fun e f x hef hex hfx hcol ↦ ?_⟩
  obtain ⟨_, hl₁⟩ := hex; obtain ⟨_, hl₂⟩ := hfx
  obtain ⟨hM₁, hxne, _⟩ := (M.deleteVerts_isLink {none}).1 hl₁
  obtain ⟨hM₂, _, _⟩ := (M.deleteVerts_isLink {none}).1 hl₂
  cases x with
  | none => exact (hxne rfl).elim
  | some u =>
    rcases e with ⟨e₁ | p, he⟩; swap; · exact (hne_inr p he).elim
    rcases f with ⟨f₁ | q, hf⟩; swap; · exact (hne_inr q hf).elim
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.1 ((plantholtHubGraph_inc_inl_some e₁ u).1 hM₁.inc_left)
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.1 ((plantholtHubGraph_inc_inl_some f₁ u).1 hM₂.inc_left)
    have hadj₁ : G_A.Adj u w₁ := by simpa [hw₁] using e₁.property
    have hadj₂ : G_A.Adj u w₂ := by simpa [hw₂] using f₁.property
    have hw : w₁ = w₂ := (isProperEdgeColoring_iff_forall_adj.1 hc₀) u w₁ w₂ hadj₁ hadj₂
      (by simpa [col, show e₁ = ⟨s(u, w₁), hadj₁⟩ from Subtype.ext hw₁,
        show f₁ = ⟨s(u, w₂), hadj₂⟩ from Subtype.ext hw₂] using hcol)
    exact hef (Subtype.ext (congrArg Sum.inl (Subtype.ext (by rw [hw₁, hw₂, hw]))))

/-! #### 2b. Colored quotient looped multigraph and detachment extraction -/

private abbrev PlantholtQuotEdge {A : Type*} (G_A : SimpleGraph A) {k : ℕ}
    (S : Fin k → Finset A) (t : Fin k → ℕ) :=
  G_A.edgeSet ⊕ {p : A × Fin k // p.1 ∈ S p.2} ⊕ (ℓ : Fin k) × Fin (t ℓ)

private def plantholtQuotEndpts {A : Type*} {G_A : SimpleGraph A} {k : ℕ}
    {S : Fin k → Finset A} {t : Fin k → ℕ} :
    PlantholtQuotEdge G_A S t → Multiset (Option A)
  | Sum.inl e => Sym2.lift ⟨fun u v ↦ ({some u, some v} : Multiset (Option A)),
      fun u v ↦ Multiset.pair_comm (some u) (some v)⟩ e.val
  | Sum.inr (Sum.inl p) => {none, some p.val.1}
  | Sum.inr (Sum.inr _) => {none, none}

private noncomputable def plantholtQuotGraph {A : Type*} [Fintype A] (G_A : SimpleGraph A)
    {k : ℕ} (S : Fin k → Finset A) (t : Fin k → ℕ) :
    LoopedMultigraph (Option A) (PlantholtQuotEdge G_A S t) := by
  classical
  exact
    { verts := Finset.univ, edges := Finset.univ, endpts := plantholtQuotEndpts
      card_endpts := fun e _ ↦ Or.inr (by
        rcases e with ⟨e', _⟩ | _ | _ <;>
          first | rfl | (induction e' using Sym2.ind with | _ _ _ => rfl))
      endpts_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      endpts_eq_zero_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }

private def plantholtQuotColor {A : Type*} {G_A : SimpleGraph A} {k : ℕ}
    {S : Fin k → Finset A} {t : Fin k → ℕ} (cA : G_A.edgeSet → Fin k) :
    PlantholtQuotEdge G_A S t → Fin k
  | Sum.inl e => cA e
  | Sum.inr (Sum.inl p) => p.val.2
  | Sum.inr (Sum.inr q) => q.1

private lemma multiset_pair_eq_iff {α : Type*} (a b c d : α) :
    ({a, b} : Multiset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Multiset.pair_comm a b]⟩
  have ha : a ∈ ({c, d} : Multiset α) := h ▸ Multiset.mem_cons_self a {b}
  rcases Multiset.mem_cons.1 ha with rfl | ha'
  · rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_inj_right,
      Multiset.singleton_inj] at h; exact Or.inl ⟨rfl, h⟩
  · rcases Multiset.mem_singleton.1 ha' with rfl
    rw [Multiset.pair_comm c a, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.cons_inj_right, Multiset.singleton_inj] at h; exact Or.inr ⟨rfl, h⟩

private lemma plantholtQuotGraph_loopTwoMult_none {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) {k : ℕ} (S : Fin k → Finset A) (t : Fin k → ℕ) :
    (plantholtQuotGraph G_A S t).loopTwoMult none = ∑ ℓ : Fin k, t ℓ := by
  classical
  rw [LoopedMultigraph.loopTwoMult_eq_card_filter]
  have hcard : Fintype.card ((ℓ : Fin k) × Fin (t ℓ)) =
      ((plantholtQuotGraph G_A S t).edges.filter
        fun e ↦ (plantholtQuotGraph G_A S t).endpts e = {none, none}).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun q _ ↦ (Sum.inr (Sum.inr q) : PlantholtQuotEdge G_A S t))
      (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)) fun e he ↦ ?_
    have hend := (Finset.mem_filter.1 he).2
    rcases e with ⟨e', _⟩ | p | q
    · induction e' using Sym2.ind with
      | _ u v => have h := (multiset_pair_eq_iff _ _ _ _).1 hend; simp at h
    · have h := (multiset_pair_eq_iff _ _ _ _).1 hend; simp at h
    · exact ⟨q, Finset.mem_univ _, rfl⟩
  rw [← hcard, Fintype.card_sigma]; simp

private lemma plantholtQuotGraph_edgeMult_none_some {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) {k : ℕ} (S : Fin k → Finset A) (t : Fin k → ℕ) (u : A)
    [DecidablePred fun ℓ : Fin k ↦ u ∈ S ℓ] :
    (plantholtQuotGraph G_A S t).edgeMult none (some u) =
      (Finset.univ.filter fun ℓ : Fin k ↦ u ∈ S ℓ).card := by
  classical
  rw [LoopedMultigraph.edgeMult_eq_card_filter]; symm
  refine Finset.card_bij
    (fun ℓ hℓ ↦ (Sum.inr (Sum.inl ⟨⟨u, ℓ⟩, (Finset.mem_filter.1 hℓ).2⟩) :
      PlantholtQuotEdge G_A S t))
    (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg (fun x : {p : A × Fin k // p.1 ∈ S p.2} ↦ x.val.2)
      (Sum.inl.inj (Sum.inr.inj h))) fun e he ↦ ?_
  have hend := (Finset.mem_filter.1 he).2
  rcases e with ⟨e', _⟩ | ⟨⟨w, ℓ⟩, hw⟩ | q
  · induction e' using Sym2.ind with
    | _ x y => have h := (multiset_pair_eq_iff _ _ _ _).1 hend; simp at h
  · rcases (multiset_pair_eq_iff _ _ _ _).1 hend with ⟨_, h⟩ | ⟨h, _⟩
    · cases Option.some.inj h
      exact ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, rfl⟩
    · cases h
  · have h := (multiset_pair_eq_iff _ _ _ _).1 hend; simp at h

private lemma plantholtQuotGraph_edgeMult_some_some {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) {k : ℕ} (S : Fin k → Finset A) (t : Fin k → ℕ)
    {u v : A} (huv : G_A.Adj u v) :
    (plantholtQuotGraph G_A S t).edgeMult (some u) (some v) = 1 := by
  classical
  rw [LoopedMultigraph.edgeMult_eq_card_filter]
  have hfilt : ((plantholtQuotGraph G_A S t).edges.filter
      fun e ↦ (plantholtQuotGraph G_A S t).endpts e = {some u, some v}) =
      {Sum.inl ⟨s(u, v), huv⟩} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hend⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.mem_univ _, rfl⟩⟩
    rcases e with ⟨e', _⟩ | p | q
    · induction e' using Sym2.ind with
      | _ x y =>
        rcases (multiset_pair_eq_iff _ _ _ _).1 hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases Option.some.inj h1; cases Option.some.inj h2; rfl
        · cases Option.some.inj h1; cases Option.some.inj h2
          exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
    · have h := (multiset_pair_eq_iff _ _ _ _).1 hend; simp at h
    · have h := (multiset_pair_eq_iff _ _ _ _).1 hend; simp at h
  rw [hfilt, Finset.card_singleton]

private lemma plantholtQuotGraph_colorSubgraph_degree_none {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) {k : ℕ} (S : Fin k → Finset A) (t : Fin k → ℕ)
    (cA : G_A.edgeSet → Fin k) (ℓ : Fin k) :
    ((plantholtQuotGraph G_A S t).colorSubgraph (plantholtQuotColor cA) ℓ).degree none =
      (S ℓ).card + 2 * t ℓ := by
  classical
  let E := PlantholtQuotEdge G_A S t
  rw [LoopedMultigraph.colorSubgraph_degree_eq]
  change ∑ e ∈ Finset.univ.filter (fun e : E ↦ plantholtQuotColor cA e = ℓ),
      (plantholtQuotEndpts e).count none = (S ℓ).card + 2 * t ℓ
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ e : G_A.edgeSet, (if plantholtQuotColor cA (Sum.inl e : E) = ℓ then
      (plantholtQuotEndpts (Sum.inl e : E)).count none else 0) = 0 :=
    Finset.sum_eq_zero fun ⟨e', _⟩ _ ↦ by
      induction e' using Sym2.ind with | _ _ _ => simp [plantholtQuotEndpts]
  have h2 : ∑ p : {p : A × Fin k // p.1 ∈ S p.2},
      (if plantholtQuotColor cA (Sum.inr (Sum.inl p) : E) = ℓ then
        (plantholtQuotEndpts (Sum.inr (Sum.inl p) : E)).count none else 0) = (S ℓ).card := by
    have hcnt (u : A) : ({none, some u} : Multiset (Option A)).count none = 1 := by
      simp [Multiset.insert_eq_cons]
    simp_rw [plantholtQuotColor, plantholtQuotEndpts, hcnt, ← Finset.card_filter]
    exact Finset.card_bij (fun p _ ↦ p.val.1) (fun p hp ↦ (Finset.mem_filter.1 hp).2 ▸ p.property)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Subtype.ext (Prod.ext h
        ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm)))
      (fun u hu ↦ ⟨⟨⟨u, ℓ⟩, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have h3 : ∑ q : (ℓ' : Fin k) × Fin (t ℓ'),
      (if plantholtQuotColor cA (Sum.inr (Sum.inr q) : E) = ℓ then
        (plantholtQuotEndpts (Sum.inr (Sum.inr q) : E)).count none else 0) = 2 * t ℓ := by
    have hcnt : ({none, none} : Multiset (Option A)).count none = 2 := by
      simp [Multiset.insert_eq_cons]
    simp_rw [plantholtQuotColor, plantholtQuotEndpts, hcnt]
    rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ]
    · simp [mul_comm]
    · intro x _ hx; simp [hx]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3, zero_add]

private lemma plantholtQuotGraph_colorSubgraph_degree_some_le_one {A : Type*} [Fintype A]
    (G_A : SimpleGraph A) {k : ℕ} (S : Fin k → Finset A) (t : Fin k → ℕ)
    (cA : G_A.edgeSet → Fin k) (u : A) (ℓ : Fin k)
    (hprop : ∀ e₁ e₂ : G_A.edgeSet, u ∈ e₁.val → u ∈ e₂.val → cA e₁ = ℓ → cA e₂ = ℓ → e₁ = e₂)
    (hmiss : u ∈ S ℓ → ∀ e : G_A.edgeSet, u ∈ e.val → cA e ≠ ℓ) :
    ((plantholtQuotGraph G_A S t).colorSubgraph (plantholtQuotColor cA) ℓ).degree (some u) ≤
      1 := by
  classical
  let E := PlantholtQuotEdge G_A S t
  rw [LoopedMultigraph.colorSubgraph_degree_eq]
  change ∑ e ∈ Finset.univ.filter (fun e : E ↦ plantholtQuotColor cA e = ℓ),
      (plantholtQuotEndpts e).count (some u) ≤ 1
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h3 : ∑ q : (ℓ' : Fin k) × Fin (t ℓ'),
      (if plantholtQuotColor cA (Sum.inr (Sum.inr q) : E) = ℓ then
        (plantholtQuotEndpts (Sum.inr (Sum.inr q) : E)).count (some u) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [plantholtQuotEndpts]
  have h1_eq : ∑ e : G_A.edgeSet, (if plantholtQuotColor cA (Sum.inl e : E) = ℓ then
      (plantholtQuotEndpts (Sum.inl e : E)).count (some u) else 0) =
      (Finset.univ.filter fun e : G_A.edgeSet ↦ cA e = ℓ ∧ u ∈ e.val).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun ⟨e', he'⟩ _ ↦ ?_
    induction e' using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G_A.ne_of_adj he'
      have hcnt : ({some x, some y} : Multiset (Option A)).count (some u) =
          if u ∈ s(x, y) then 1 else 0 := by
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
          Option.some.injEq, Sym2.mem_iff]
        by_cases hux : u = x
        · subst hux; simp [hxy]
        · by_cases huy : u = y <;> simp [hux, huy, hxy.symm]
      simp only [plantholtQuotColor, plantholtQuotEndpts, Sym2.lift_mk, hcnt]
      split_ifs <;> simp_all
  have h2_eq : ∑ p : {p : A × Fin k // p.1 ∈ S p.2},
      (if plantholtQuotColor cA (Sum.inr (Sum.inl p) : E) = ℓ then
        (plantholtQuotEndpts (Sum.inr (Sum.inl p) : E)).count (some u) else 0) =
      if u ∈ S ℓ then 1 else 0 := by
    have hcnt (w : A) : ({none, some w} : Multiset (Option A)).count (some u) =
        if w = u then 1 else 0 := by
      by_cases hwu : w = u <;> simp [Multiset.insert_eq_cons, hwu, Ne.symm]
    simp_rw [plantholtQuotColor, plantholtQuotEndpts, hcnt]
    by_cases hu : u ∈ S ℓ
    · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single ⟨⟨u, ℓ⟩, hu⟩]
      · simp
      · intro p _ hne; split_ifs with h1 h2 <;> [exact (hne (Subtype.ext (Prod.ext h2 h1))).elim;
          rfl; rfl]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with h1 h2 <;> [exact (hu (h1 ▸ h2 ▸ p.property)).elim; rfl; rfl]
  rw [h1_eq, h2_eq, h3, add_zero]
  by_cases hu : u ∈ S ℓ
  · simp only [hu, ↓reduceIte]
    rw [Finset.filter_eq_empty_iff.2 fun e _ ⟨hc, hmem⟩ ↦ hmiss hu e hmem hc, Finset.card_empty]
  · simp only [hu, ↓reduceIte, add_zero, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    exact hprop e₁ e₂ (Finset.mem_filter.1 he₁).2.2 (Finset.mem_filter.1 he₂).2.2
      (Finset.mem_filter.1 he₁).2.1 (Finset.mem_filter.1 he₂).2.1

private lemma colorable_lineGraph_of_detachment {V W E : Type*} {G : SimpleGraph V} {k : ℕ}
    (F : LoopedMultigraph W E) (col : E → Fin k) (eWV : W ≃ V)
    (hmult : ∀ x y : W, G.Adj (eWV x) (eWV y) → F.edgeMult x y = 1)
    (hdeg : ∀ (w : W) (ℓ : Fin k), (F.colorSubgraph col ℓ).degree w ≤ 1) :
    G.lineGraph.Colorable k := by
  classical
  have hex : ∀ {u v : V}, G.Adj u v →
      ∃! e : E, e ∈ F.edges ∧ F.endpts e = {eWV.symm u, eWV.symm v} := fun {u v} huv ↦ by
    have hm : F.edgeMult (eWV.symm u) (eWV.symm v) = 1 := hmult _ _ (by simpa using huv)
    rw [LoopedMultigraph.edgeMult_eq_card_filter, Finset.card_eq_one] at hm
    obtain ⟨e, he⟩ := hm
    refine ⟨e, Finset.mem_filter.1 (he.symm ▸ Finset.mem_singleton_self e), fun e' he' ↦
      Finset.mem_singleton.1 (he ▸ Finset.mem_filter.2 he')⟩
  let cG : G.EdgeLabeling (Fin k) :=
    EdgeLabeling.mk (fun u v h ↦ col (Classical.choose (hex h))) fun u v h ↦ by
      have h1 := Classical.choose_spec (hex h); have h2 := Classical.choose_spec (hex h.symm)
      exact congrArg col (h2.2 _ ⟨h1.1.1, h1.1.2.trans (Multiset.pair_comm _ _)⟩).symm
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  refine ⟨cG, isProperEdgeColoring_iff_forall_adj.2 fun v w₁ w₂ h₁ h₂ hcol ↦ ?_⟩
  by_contra hne
  set e₁ := Classical.choose (hex h₁); set e₂ := Classical.choose (hex h₂)
  have he₁ := (Classical.choose_spec (hex h₁)).1; have he₂ := (Classical.choose_spec (hex h₂)).1
  set ℓ := col e₁
  have hc₂ : col e₂ = ℓ := (show cG ⟨s(v, w₂), h₂⟩ = col e₂ from rfl).symm.trans
    (hcol.symm.trans (show cG ⟨s(v, w₁), h₁⟩ = col e₁ from rfl))
  have he_ne : e₁ ≠ e₂ := fun heq ↦ by
    have hpair : ({eWV.symm v, eWV.symm w₁} : Multiset W) = {eWV.symm v, eWV.symm w₂} :=
      he₁.2.symm.trans ((congrArg F.endpts heq).trans he₂.2)
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_inj_right,
      Multiset.singleton_inj] at hpair
    exact hne (eWV.symm.injective hpair)
  have hsub : ({e₁, e₂} : Finset E) ⊆ (F.colorSubgraph col ℓ).edges := fun e he ↦ by
    rcases Finset.mem_insert.1 he with rfl | he'
    · exact LoopedMultigraph.mem_colorSubgraph_edges.2 ⟨he₁.1, rfl⟩
    · exact Finset.mem_singleton.1 he' ▸ LoopedMultigraph.mem_colorSubgraph_edges.2 ⟨he₂.1, hc₂⟩
  have hcnt (e : E) (w : W) (hc : col e = ℓ) (hend : F.endpts e = {eWV.symm v, w}) :
      1 ≤ ((F.colorSubgraph col ℓ).endpts e).count (eWV.symm v) := by
    rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hc, hend]
    exact Multiset.count_pos.2 (Multiset.mem_cons_self _ _)
  have hge2 : 2 ≤ (F.colorSubgraph col ℓ).degree (eWV.symm v) := by
    rw [LoopedMultigraph.degree_eq_sum_count]
    have hpair : ∑ e ∈ ({e₁, e₂} : Finset E),
        ((F.colorSubgraph col ℓ).endpts e).count (eWV.symm v) =
        ((F.colorSubgraph col ℓ).endpts e₁).count (eWV.symm v) +
          ((F.colorSubgraph col ℓ).endpts e₂).count (eWV.symm v) := Finset.sum_pair he_ne
    exact (add_le_add (hcnt e₁ _ rfl he₁.2) (hcnt e₂ _ hc₂ he₂.2)).trans
      (hpair.symm.trans_le (Finset.sum_le_sum_of_subset hsub))
  have := hdeg (eWV.symm v) ℓ; omega

/-! #### 2c. Equitable multigraph edge-coloring via Kempe-component swaps -/

private lemma exists_cross_edge_of_walk {W : Type*} {H : SimpleGraph W} {T : Finset W}
    {u v : W} (p : H.Walk u v) (hu : u ∈ T) (hv : v ∉ T) :
    ∃ a ∈ T, ∃ b ∉ T, H.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy q ih => by_cases hy : y ∈ T <;> [exact ih hy hv; exact ⟨x, hu, y, hy, hxy⟩]

private lemma card_le_card_edges_add_one_of_connectedComponent {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (K : H.ConnectedComponent)
    [DecidablePred fun v : W ↦ H.connectedComponentMk v = K]
    [DecidablePred fun e : Sym2 W ↦ ∀ v ∈ e, H.connectedComponentMk v = K] :
    (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K).card ≤
      (H.edgeFinset.filter fun e : Sym2 W ↦ ∀ v ∈ e, H.connectedComponentMk v = K).card + 1 := by
  classical
  let VK : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K
  let Eof : Finset W → Finset (Sym2 W) := fun T ↦ H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
  have hEK : (H.edgeFinset.filter fun e : Sym2 W ↦ ∀ v ∈ e, H.connectedComponentMk v = K) =
      Eof VK := by ext e; simp [Eof, VK]
  rw [hEK]
  have hstep : ∀ m : ℕ, ∀ T : Finset W, T.Nonempty → T ⊆ VK →
      T.card ≤ (Eof T).card + 1 → VK.card - T.card = m → VK.card ≤ (Eof VK).card + 1 := by
    intro m; induction m with
    | zero =>
      intro T _ hsub hle hdiff
      rwa [← Finset.eq_of_subset_of_card_le hsub (by omega : VK.card ≤ T.card)]
    | succ m ih =>
      intro T ⟨u₀, hu₀⟩ hsub hle hdiff
      obtain ⟨v, hvK, hvT⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : T.card < VK.card)
      obtain ⟨p⟩ : H.Reachable u₀ v := SimpleGraph.ConnectedComponent.exact
        ((Finset.mem_filter.1 (hsub hu₀)).2.trans (Finset.mem_filter.1 hvK).2.symm)
      obtain ⟨a, haT, b, hbT, hab⟩ := exists_cross_edge_of_walk p hu₀ hvT
      have hbK : b ∈ VK := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (SimpleGraph.ConnectedComponent.sound hab.symm.reachable).trans
          (Finset.mem_filter.1 (hsub haT)).2⟩
      let T' := insert b T
      have hEsub : insert s(a, b) (Eof T) ⊆ Eof T' := fun e he ↦ by
        rcases Finset.mem_insert.1 he with rfl | heT
        · refine Finset.mem_filter.2 ⟨(mem_edgeFinset).2 hab, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          · exact Finset.mem_insert_of_mem haT
          · exact Finset.mem_insert_self w T
        · rcases Finset.mem_filter.1 heT with ⟨heG, hwT⟩
          exact Finset.mem_filter.2 ⟨heG, fun w hw ↦ Finset.mem_insert_of_mem (hwT w hw)⟩
      have hnotE : s(a, b) ∉ Eof T := fun h ↦ hbT ((Finset.mem_filter.1 h).2 b (by simp))
      have hEcard : (Eof T).card + 1 ≤ (Eof T').card := by
        have := Finset.card_le_card hEsub; rwa [Finset.card_insert_of_notMem hnotE] at this
      have hcard' : T'.card = T.card + 1 := Finset.card_insert_of_notMem hbT
      exact ih T' ⟨b, Finset.mem_insert_self _ _⟩ (Finset.insert_subset hbK hsub)
        (by omega) (by omega)
  obtain ⟨v₀, hv₀⟩ := K.exists_rep
  exact hstep (VK.card - 1) {v₀} ⟨v₀, Finset.mem_singleton_self _⟩
    (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₀⟩))
    (by simp) (by simp)

private lemma exists_equitable_edgeColoring {α β : Type*} (G : Graph α β)
    [Fintype E(G)] {k : ℕ} (c₀ : G.EdgeColoring (Fin k)) :
    ∃ c : G.EdgeColoring (Fin k),
      ∀ i j : Fin k,
        (Finset.univ.filter fun e : E(G) ↦ c e = i).card ≤
          (Finset.univ.filter fun e : E(G) ↦ c e = j).card + 1 := by
  classical
  let cnt : G.EdgeColoring (Fin k) → Fin k → ℕ :=
    fun c ℓ ↦ (Finset.univ.filter fun e : E(G) ↦ c e = ℓ).card
  let Φ : G.EdgeColoring (Fin k) → ℕ := fun c ↦ ∑ ℓ : Fin k, (cnt c ℓ) ^ 2
  have hmain : ∀ n : ℕ, ∀ c : G.EdgeColoring (Fin k), Φ c = n →
      ∃ c' : G.EdgeColoring (Fin k), ∀ i j : Fin k, cnt c' i ≤ cnt c' j + 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hΦ
      by_cases heq : ∀ i j : Fin k, cnt c i ≤ cnt c j + 1
      · exact ⟨c, heq⟩
      push Not at heq; obtain ⟨i, j, hij_lt⟩ := heq
      have hij : i ≠ j := fun h ↦ by subst h; omega
      let S := {e : E(G) // c e = i ∨ c e = j}
      let L : SimpleGraph S := G.lineGraph.induce {e : E(G) | c e = i ∨ c e = j}
      have _ : Finite L.ConnectedComponent :=
        Finite.of_surjective L.connectedComponentMk fun K ↦ K.exists_rep
      have _ : Fintype L.ConnectedComponent := Fintype.ofFinite _
      have hLadj : ∀ x y : S,
          L.Adj x y ↔ x.val ≠ y.val ∧ ∃ v, G.Inc x.val.val v ∧ G.Inc y.val.val v :=
        fun _ _ ↦ Graph.lineGraph_adj
      have hdeg : ∀ x : S, L.degree x ≤ 2 := by
        intro x; obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet x.val.property
        let colOther : Fin k := if c x.val = i then j else i
        let Fpt (w : α) : Finset S :=
          Finset.univ.filter fun y : S ↦ G.Inc y.val.val w ∧ c y.val = colOther
        have hFle (w : α) : (Fpt w).card ≤ 1 := Finset.card_le_one.2 fun y₁ hy₁ y₂ hy₂ ↦ by
          rcases (Finset.mem_filter.1 hy₁).2 with ⟨hi₁, hc₁⟩
          rcases (Finset.mem_filter.1 hy₂).2 with ⟨hi₂, hc₂⟩
          by_contra hne
          exact c.ne_of_inc (fun h ↦ hne (Subtype.ext h)) hi₁ hi₂ (hc₁.trans hc₂.symm)
        have hsub : L.neighborFinset x ⊆ Fpt u ∪ Fpt v := fun y hy ↦ by
          rw [mem_neighborFinset, hLadj] at hy; obtain ⟨hne, w, hxw, hyw⟩ := hy
          have hcolne : c x.val ≠ c y.val := c.ne_of_inc hne hxw hyw
          have hcy : c y.val = colOther := by
            dsimp [colOther]
            rcases x.property with hx | hx <;> rcases y.property with hy' | hy' <;>
              first | exact (hcolne (hx.trans hy'.symm)).elim | simp [hx, hy', hij.symm]
          rcases hxw.eq_or_eq_of_isLink huv with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyw, hcy⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyw, hcy⟩)
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
          have := hFle u; have := hFle v; omega))
      let VK : L.ConnectedComponent → Finset S :=
        fun K ↦ Finset.univ.filter fun x : S ↦ L.connectedComponentMk x = K
      let IK : L.ConnectedComponent → Finset S := fun K ↦ (VK K).filter fun x : S ↦ c x.val = i
      let JK : L.ConnectedComponent → Finset S := fun K ↦ (VK K).filter fun x : S ↦ c x.val = j
      have hsum_col : ∀ a : Fin k, a = i ∨ a = j →
          ∑ K : L.ConnectedComponent, ((VK K).filter fun x : S ↦ c x.val = a).card = cnt c a := by
        intro a ha; simp_rw [VK, Finset.filter_filter, Finset.card_filter]; rw [Finset.sum_comm]
        have hS : ∑ x : S, (if c x.val = a then 1 else 0) = cnt c a := by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun x _ ↦ x.val)
            (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
          have hce := (Finset.mem_filter.1 he).2
          have hm : c e = i ∨ c e = j := by
            rcases ha with rfl | rfl <;> [exact Or.inl hce; exact Or.inr hce]
          exact ⟨⟨e, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hce⟩, rfl⟩
        rw [← hS]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (L.connectedComponentMk x)]
        · simp
        · intro K _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsumI := hsum_col i (Or.inl rfl); have hsumJ := hsum_col j (Or.inr rfl)
      have hexK : ∃ K : L.ConnectedComponent, (JK K).card < (IK K).card := by
        by_contra hno; push Not at hno
        have hle : (∑ K, (IK K).card) ≤ ∑ K, (JK K).card :=
          Finset.sum_le_sum fun K _ ↦ hno K
        rw [hsumI, hsumJ] at hle; omega
      obtain ⟨K, hKlt⟩ := hexK
      have hVcard : (VK K).card = (IK K).card + (JK K).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [IK, JK, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hx ↦ x.property.imp (fun hi ↦ ⟨hx, hi⟩) (fun hj ↦ ⟨hx, hj⟩),
            fun h ↦ h.elim And.left And.left⟩
        · exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
            hij ((Finset.mem_filter.1 hx₁).2.symm.trans (Finset.mem_filter.1 hx₂).2)
      let EK : Finset (Sym2 S) :=
        L.edgeFinset.filter fun e ↦ ∀ x ∈ e, L.connectedComponentMk x = K
      have hEK_le : EK.card ≤ 2 * (JK K).card := by
        have hsub : EK ⊆ (JK K).biUnion fun x ↦ (L.neighborFinset x).image fun y ↦ s(x, y) := by
          intro e he; rcases Finset.mem_filter.1 he with ⟨heL, hK⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : L.Adj x y := (mem_edgeFinset).1 heL
            have hxK : x ∈ VK K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hK x (by simp)⟩
            have hyK : y ∈ VK K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hK y (by simp)⟩
            have hcolne : c x.val ≠ c y.val := by
              obtain ⟨hne, w, hxw, hyw⟩ := (hLadj x y).1 hadj; exact c.ne_of_inc hne hxw hyw
            rcases x.property with hxi | hxj
            · have hyj : c y.val = j :=
                y.property.resolve_left (fun hyi ↦ hcolne (hxi.trans hyi.symm))
              exact Finset.mem_biUnion.2 ⟨y, Finset.mem_filter.2 ⟨hyK, hyj⟩,
                Finset.mem_image.2 ⟨x, (mem_neighborFinset L y x).2 hadj.symm, Sym2.eq_swap⟩⟩
            · exact Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨hxK, hxj⟩,
                Finset.mem_image.2 ⟨y, (mem_neighborFinset L x y).2 hadj, rfl⟩⟩
        calc
          EK.card ≤ ((JK K).biUnion fun x ↦ (L.neighborFinset x).image fun y ↦ s(x, y)).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ x ∈ JK K, ((L.neighborFinset x).image fun y ↦ s(x, y)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ x ∈ JK K, (L.neighborFinset x).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ ≤ ∑ _x ∈ JK K, 2 := Finset.sum_le_sum fun x _ ↦ by
            rw [card_neighborFinset_eq_degree]; exact hdeg x
          _ = 2 * (JK K).card := by simp [mul_comm]
      have hcomp := card_le_card_edges_add_one_of_connectedComponent L K
      have hIK_eq : (IK K).card = (JK K).card + 1 := by
        dsimp only [VK, EK] at hVcard hEK_le; omega
      let swap : Fin k → Fin k := fun ℓ ↦ if ℓ = i then j else if ℓ = j then i else ℓ
      let cFun : E(G) → Fin k := fun e ↦
        if h : c e = i ∨ c e = j then
          if L.connectedComponentMk ⟨e, h⟩ = K then swap (c e) else c e
        else c e
      let c' : G.EdgeColoring (Fin k) := Graph.EdgeColoring.mk cFun fun e f v hef hev hfv hcf ↦ by
        have hce_ne : c e ≠ c f := c.ne_of_inc hef hev hfv
        by_cases he : c e = i ∨ c e = j <;> by_cases hf : c f = i ∨ c f = j
        · have hsame : L.connectedComponentMk ⟨e, he⟩ = L.connectedComponentMk ⟨f, hf⟩ :=
            SimpleGraph.ConnectedComponent.sound
              ((hLadj ⟨e, he⟩ ⟨f, hf⟩).2 ⟨hef, v, hev, hfv⟩).reachable
          simp only [cFun, he, hf, ↓reduceDIte, hsame] at hcf; split_ifs at hcf
          · rcases he with h1 | h1 <;> rcases hf with h2 | h2 <;>
              first | exact hce_ne (h1.trans h2.symm) | simp [swap, h1, h2, hij, hij.symm] at hcf
          · exact hce_ne hcf
        · have hcfe : cFun e = i ∨ cFun e = j := by
            simp only [cFun, he, ↓reduceDIte]; split_ifs
            · rcases he with h1 | h1 <;> simp [swap, h1, hij, hij.symm]
            · exact he
          exact hf ((hcf.trans (show cFun f = c f by simp [cFun, hf])) ▸ hcfe)
        · have hcff : cFun f = i ∨ cFun f = j := by
            simp only [cFun, hf, ↓reduceDIte]; split_ifs
            · rcases hf with h1 | h1 <;> simp [swap, h1, hij, hij.symm]
            · exact hf
          exact he ((hcf.symm.trans (show cFun e = c e by simp [cFun, he])) ▸ hcff)
        · simp only [cFun, he, hf, ↓reduceDIte] at hcf; exact hce_ne hcf
      have hc'_apply (e : E(G)) : c' e = cFun e := congrFun (Graph.EdgeColoring.coe_mk _ _) e
      have hcnt_other : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → cnt c' ℓ = cnt c ℓ := fun ℓ hℓi hℓj ↦ by
        dsimp [cnt]; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc'_apply]
        by_cases he : c e = i ∨ c e = j
        · have hne_c : c e ≠ ℓ := by rcases he with h | h <;> simp [h, hℓi.symm, hℓj.symm]
          have hne_c' : cFun e ≠ ℓ := by
            simp only [cFun, he, ↓reduceDIte]; split_ifs
            · rcases he with h | h <;> simp [swap, h, hij.symm, hℓi.symm, hℓj.symm]
            · exact hne_c
          simp [hne_c, hne_c']
        · simp [cFun, he]
      have hcnt_swap : ∀ (a b : Fin k), (a = i ∧ b = j) ∨ (a = j ∧ b = i) →
          cnt c' a + ((VK K).filter fun x ↦ c x.val = a).card =
            cnt c a + ((VK K).filter fun x ↦ c x.val = b).card := fun a b hab_eq ↦ by
        have hab_ne : a ≠ b := by
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hij; exact hij.symm]
        have hswap_a : swap a = b := by
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [swap, hij.symm]
        have hswap_b : swap b = a := by
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [swap, hij.symm]
        have hmem_ab : ∀ e : E(G), (c e = a ∨ c e = b) ↔ (c e = i ∨ c e = j) := fun e ↦ by
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Iff.rfl; exact or_comm]
        have hKcard (q : Fin k) : ((VK K).filter fun x ↦ c x.val = q).card =
            ∑ e : E(G), if ∃ h : c e = i ∨ c e = j,
              L.connectedComponentMk ⟨e, h⟩ = K ∧ c e = q then 1 else 0 := by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ by
              rcases Finset.mem_filter.1 hx with ⟨hxK, hxq⟩
              exact Finset.mem_filter.2
                ⟨Finset.mem_univ _, x.property, (Finset.mem_filter.1 hxK).2, hxq⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
          obtain ⟨h, hK, hq_e⟩ := (Finset.mem_filter.1 he).2
          exact ⟨⟨e, h⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩, hq_e⟩,
            rfl⟩
        rw [hKcard a, hKcard b]
        dsimp [cnt]; simp_rw [Finset.card_filter, hc'_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases he : c e = i ∨ c e = j
        · simp only [cFun, he, ↓reduceDIte]
          by_cases hK : L.connectedComponentMk ⟨e, he⟩ = K
          · rcases (hmem_ab e).2 he with hca | hcb
            · simp [hK, hca, hswap_a, hab_ne, hab_ne.symm]
            · simp [hK, hcb, hswap_b, hab_ne.symm]
          · simp [hK]
        · simp [cFun, he]
      have hci' : cnt c' i + 1 = cnt c i := by
        have := hcnt_swap i j (Or.inl ⟨rfl, rfl⟩); dsimp only [IK, JK] at hIK_eq; omega
      have hcj' : cnt c' j = cnt c j + 1 := by
        have := hcnt_swap j i (Or.inr ⟨rfl, rfl⟩); dsimp only [IK, JK] at hIK_eq; omega
      have hΦ_lt : Φ c' < Φ c := by
        dsimp [Φ]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
          ← Finset.add_sum_erase Finset.univ (fun ℓ ↦ (cnt c ℓ) ^ 2) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun ℓ ↦ (cnt c ℓ) ^ 2)
            (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ ℓ ∈ (Finset.univ.erase i).erase j, (cnt c' ℓ) ^ 2 =
            ∑ ℓ ∈ (Finset.univ.erase i).erase j, (cnt c ℓ) ^ 2 :=
          Finset.sum_congr rfl fun ℓ hℓ ↦ by
            rw [hcnt_other ℓ (Finset.mem_erase.1 (Finset.mem_erase.1 hℓ).2).1
              (Finset.mem_erase.1 hℓ).1]
        rw [hrest]
        have : (cnt c' i) ^ 2 + (cnt c' j) ^ 2 + 2 * (cnt c' i - cnt c j) =
            (cnt c i) ^ 2 + (cnt c j) ^ 2 := by
          zify [show cnt c j ≤ cnt c' i by omega, show cnt c' i ≤ cnt c i by omega]
          nlinarith [show (cnt c' i : ℤ) + 1 = cnt c i by exact_mod_cast hci',
            show (cnt c' j : ℤ) = cnt c j + 1 by exact_mod_cast hcj']
        omega
      exact ih (Φ c') (hΦ ▸ hΦ_lt) c' rfl
  exact hmain (Φ c₀) c₀ rfl

/-! #### 2d. Exact-edge-count theorem (`|E(G)| = 2 * r^2`) and edge-padding reduction -/

private lemma nat_eq_one_of_approxEq_div_self {x n : ℕ} (hn : 0 < n)
    (h : FloorRing.ApproxEq ((x : ℤ) : ℚ) ((n : ℚ) / (n : ℕ))) : x = 1 := by
  have hdiv : ((n : ℚ) / (n : ℕ)) = ((1 : ℤ) : ℚ) := by
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [div_self hn0]
  rw [hdiv, FloorRing.intCast_approxEq_intCast_iff] at h
  exact_mod_cast h

private lemma colorable_lineGraph_of_card_edgeFinset_eq_two_mul_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V = 2 * r + 1) (hedges : #G.edgeFinset = 2 * r ^ 2) :
    G.lineGraph.Colorable (2 * r) := by
  classical
  let H : SimpleGraph V := Gᶜ
  have hdeg_add : ∀ v : V, G.degree v + H.degree v = 2 * r := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint]
    · have hunion : G.neighborFinset v ∪ H.neighborFinset v = Finset.univ.erase v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true, H, compl_adj]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ (G.ne_of_adj h1).symm) (fun h2 ↦ h2.1.symm),
          fun hne ↦ by
            by_cases hadj : G.Adj v w <;> [exact Or.inl hadj; exact Or.inr ⟨hne.symm, hadj⟩]⟩
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; omega
    · exact Finset.disjoint_left.2 fun w hw1 hw2 ↦ (mem_neighborFinset H v w).1 hw2 |>.2
        ((mem_neighborFinset G v w).1 hw1)
  have hsum_H : ∑ v : V, H.degree v = 2 * r := by
    have hsum_add : (∑ v : V, G.degree v) + (∑ v : V, H.degree v) = (2 * r + 1) * (2 * r) := by
      rw [← Finset.sum_add_distrib]; simp_rw [hdeg_add]; simp [hcard]
    rw [G.sum_degrees_eq_twice_card_edges, hedges] at hsum_add
    have : (2 * r + 1) * (2 * r) = 2 * (2 * r ^ 2) + 2 * r := by ring
    omega
  let A := {v : V // 0 < H.degree v}; let B := {v : V // H.degree v = 0}
  let a := Fintype.card A; let b := Fintype.card B
  have hab : a + b = 2 * r + 1 := by
    have hB : b = Fintype.card {v : V // ¬ (0 < H.degree v)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by omega)
    have hsum : Fintype.card A + Fintype.card {v : V // ¬ (0 < H.degree v)} = Fintype.card V := by
      rw [Fintype.card_subtype_compl]
      have : Fintype.card A = Fintype.card {v : V // 0 < H.degree v} := rfl
      have := Fintype.card_subtype_le (fun v : V ↦ 0 < H.degree v)
      omega
    dsimp only [a]; omega
  have hsum_A : ∑ u : A, H.degree u.val = 2 * r := by
    rw [← hsum_H]
    calc
      ∑ u : A, H.degree u.val =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ 0 < H.degree v), H.degree v :=
        (Finset.sum_subtype (Finset.univ.filter fun v : V ↦ 0 < H.degree v)
          (fun _ ↦ by simp) (fun v ↦ H.degree v)).symm
      _ = ∑ v : V, H.degree v := Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
        exact hv
  have ha_le : a ≤ 2 * r := calc
    a = ∑ _u : A, 1 := by simp [a]
    _ ≤ ∑ u : A, H.degree u.val := Finset.sum_le_sum fun u _ ↦ u.property
    _ = 2 * r := hsum_A
  have hb_pos : 1 ≤ b := by omega
  have ha_pos : 1 ≤ a := by
    by_contra h0; have : IsEmpty A := Fintype.card_eq_zero_iff.1 (by omega)
    rw [Fintype.sum_empty] at hsum_A; omega
  have hHdeg_le_b : ∀ u : A, H.degree u.val ≤ b := by
    intro u
    have hsum_erase : a - 1 ≤ ∑ v ∈ Finset.univ.erase u, H.degree v.val := calc
      a - 1 = (Finset.univ.erase u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ = ∑ _v ∈ Finset.univ.erase u, 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.erase u, H.degree v.val := Finset.sum_le_sum fun v _ ↦ v.property
    have hsplit : H.degree u.val + ∑ v ∈ Finset.univ.erase u, H.degree v.val = 2 * r := by
      rw [Finset.add_sum_erase Finset.univ (fun v : A ↦ H.degree v.val) (Finset.mem_univ u), hsum_A]
    omega
  let G_A : SimpleGraph A := G.induce {v : V | 0 < H.degree v}
  have hGA_deg : ∀ u : A, G_A.degree u + H.degree u.val = a - 1 := by
    intro u
    have hHA : H.degree u.val = (Finset.univ.filter fun w : A ↦ H.Adj u.val w.val).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩)
        (fun w hw ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_neighborFinset H u.val w).1 hw⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.val, (mem_neighborFinset H u.val w.val).2 (Finset.mem_filter.1 hw).2,
          Subtype.eta w _⟩)
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨u.val,
        (mem_neighborFinset H w u.val).2 ((mem_neighborFinset H u.val w).1 hw).symm⟩
    rw [← card_neighborFinset_eq_degree, hHA, ← Finset.card_union_of_disjoint]
    · have hunion : G_A.neighborFinset u ∪ (Finset.univ.filter fun w : A ↦ H.Adj u.val w.val) =
          Finset.univ.erase u := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true, G_A, induce_adj, H, compl_adj]
        refine ⟨fun h ↦ h.elim
            (fun h1 hwu ↦ G.loopless.irrefl u.val (congrArg Subtype.val hwu ▸ h1))
          (fun h2 hwu ↦ h2.1 (congrArg Subtype.val hwu.symm)), fun hwu ↦ ?_⟩
        have hne : u.val ≠ w.val := fun h ↦ hwu (Subtype.ext h.symm)
        by_cases hadj : G.Adj u.val w.val <;> [exact Or.inl hadj; exact Or.inr ⟨hne, hadj⟩]
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · exact Finset.disjoint_left.2 fun w hw1 hw2 ↦
        (Finset.mem_filter.1 hw2).2.2 ((mem_neighborFinset G_A u w).1 hw1)
  have hGA_edges : 2 * #G_A.edgeFinset + 2 * r = a * (a - 1) := by
    have hsum : (∑ u : A, G_A.degree u) + (∑ u : A, H.degree u.val) = a * (a - 1) := by
      rw [← Finset.sum_add_distrib]; simp_rw [hGA_deg]; simp [a]
    rw [G_A.sum_degrees_eq_twice_card_edges, hsum_A] at hsum; exact hsum
  let d : A → ℕ := fun u ↦ H.degree u.val
  let M := plantholtHubGraph G_A d
  have _ : M.Loopless := plantholtHubGraph_loopless G_A d
  have _ : Fintype E(M) := Fintype.ofFinite E(M)
  have hGA_col : G_A.lineGraph.Colorable (2 * r) := by
    have hcol := SimpleGraph.colorable_lineGraph_add_one_of_forall_degree_le G_A (2 * r - 1)
      fun u ↦ by have := hGA_deg u; omega
    rwa [show 2 * r - 1 + 1 = 2 * r by omega] at hcol
  obtain ⟨c₀, hc₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.1 hGA_col
  have hsub_col : Nonempty ((M.deleteVerts {none}).EdgeColoring (Fin (2 * r))) :=
    plantholtHubGraph_deleteVerts_none_edgeColoring G_A d c₀ hc₀
  have hM_hub : M.incidenceCount none ≤ 2 * r := by
    rw [plantholtHubGraph_incidenceCount_none]; exact hsum_A.le
  have hM_nb : ∀ y ∈ V(M), y ≠ none →
      M.incidenceCount y + {e | M.IsLink e none y}.ncard ≤ 2 * r := by
    intro y _ hy; cases y with
    | none => exact (hy rfl).elim
    | some u =>
      rw [plantholtHubGraph_incidenceCount_some, plantholtHubGraph_ncard_isLink_none_some]
      have := hGA_deg u; have := hHdeg_le_b u; dsimp only [d]; omega
  obtain ⟨cInit⟩ := Graph.nonempty_edgeColoring_of_hub_bound M none hsub_col hM_hub hM_nb
  obtain ⟨cEq, hcEq⟩ := exists_equitable_edgeColoring M cInit
  let mA : Fin (2 * r) → ℕ :=
    fun ℓ ↦ (Finset.univ.filter fun e : G_A.edgeSet ↦ cEq ⟨Sum.inl e, trivial⟩ = ℓ).card
  let starCol : (u : A) × Fin (d u) → Fin (2 * r) := fun p ↦ cEq ⟨Sum.inr p, trivial⟩
  have hstar_inj : Function.Injective starCol := fun p₁ p₂ h ↦ by
    by_contra hne
    exact cEq.ne_of_inc (e := ⟨Sum.inr p₁, trivial⟩) (f := ⟨Sum.inr p₂, trivial⟩)
      (fun heq ↦ hne (Sum.inr.inj (congrArg Subtype.val heq)))
      (plantholtHubGraph_inc_inr_none p₁) (plantholtHubGraph_inc_inr_none p₂) h
  have hstar_bij : Function.Bijective starCol := by
    refine (Fintype.bijective_iff_injective_and_card starCol).2 ⟨hstar_inj, ?_⟩
    rw [Fintype.card_sigma, Fintype.card_fin]; simpa [d] using hsum_A
  have hclass_eq : ∀ ℓ : Fin (2 * r),
      (Finset.univ.filter fun e : E(M) ↦ cEq e = ℓ).card = mA ℓ + 1 := by
    intro ℓ
    have hsplit : (Finset.univ.filter fun e : E(M) ↦ cEq e = ℓ).card =
        (Finset.univ.filter fun e : PlantholtHubEdge G_A d ↦ cEq ⟨e, trivial⟩ = ℓ).card :=
      Finset.card_bij (fun e _ ↦ e.val)
        (fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, trivial⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 he).2⟩, rfl⟩)
    rw [hsplit, Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter,
      ← Finset.card_filter]
    congr 1; obtain ⟨p₀, hp₀⟩ := hstar_bij.2 ℓ
    have hfilt : (Finset.univ.filter fun p : (u : A) × Fin (d u) ↦ starCol p = ℓ) = {p₀} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hstar_inj (h.trans hp₀.symm), fun h ↦ h ▸ hp₀⟩
    change (Finset.univ.filter fun p : (u : A) × Fin (d u) ↦ starCol p = ℓ).card = 1
    rw [hfilt, Finset.card_singleton]
  have hmA_eq : ∀ ℓ₁ ℓ₂ : Fin (2 * r), mA ℓ₁ ≤ mA ℓ₂ + 1 := fun ℓ₁ ℓ₂ ↦ by
    have h := hcEq ℓ₁ ℓ₂; rw [hclass_eq ℓ₁, hclass_eq ℓ₂] at h; omega
  have hsum_mA : ∑ ℓ : Fin (2 * r), mA ℓ = #G_A.edgeFinset := by
    simp_rw [mA, Finset.card_filter]; rw [Finset.sum_comm]
    have h1 (e : G_A.edgeSet) : (∑ ℓ : Fin (2 * r), if cEq ⟨Sum.inl e, trivial⟩ = ℓ then 1 else 0) =
        1 := by rw [Finset.sum_ite_eq]; simp
    simp_rw [h1]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← edgeFinset_card]
  have ha_le_mA : ∀ ℓ : Fin (2 * r), a ≤ mA ℓ + r + 1 := by
    intro ℓ₀; by_contra hlt
    have h0 : mA ℓ₀ + r + 2 ≤ a := by omega
    have hother : ∀ ℓ : Fin (2 * r), ℓ ≠ ℓ₀ → mA ℓ + r + 1 ≤ a := fun ℓ _ ↦ by
      have := hmA_eq ℓ ℓ₀; omega
    have hsum_le : (∑ ℓ : Fin (2 * r), (mA ℓ + r + 1)) + 1 ≤ ∑ _ℓ : Fin (2 * r), a := by
      rw [← Finset.add_sum_erase Finset.univ (fun ℓ ↦ mA ℓ + r + 1) (Finset.mem_univ ℓ₀),
        ← Finset.add_sum_erase Finset.univ (fun _ : Fin (2 * r) ↦ a) (Finset.mem_univ ℓ₀)]
      have hrest : ∑ ℓ ∈ Finset.univ.erase ℓ₀, (mA ℓ + r + 1) ≤
          ∑ _ℓ ∈ Finset.univ.erase ℓ₀, a :=
        Finset.sum_le_sum fun ℓ hℓ ↦ hother ℓ (Finset.mem_erase.1 hℓ).1
      omega
    have hLHS : ∑ ℓ : Fin (2 * r), (mA ℓ + r + 1) = #G_A.edgeFinset + 2 * r * (r + 1) := by
      simp_rw [add_assoc]; rw [Finset.sum_add_distrib, hsum_mA]; simp
    rw [hLHS, show (∑ _ℓ : Fin (2 * r), a) = 2 * r * a by simp] at hsum_le
    zify [ha_pos] at hGA_edges hsum_le ha_le
    nlinarith [sq_nonneg (2 * (r : ℤ) - (a : ℤ))]
  let S : Fin (2 * r) → Finset A :=
    fun ℓ ↦ Finset.univ.filter fun u : A ↦ ∀ e : PlantholtHubEdge G_A d,
      M.Inc e (some u) → cEq ⟨e, trivial⟩ ≠ ℓ
  have hS_card : ∀ ℓ : Fin (2 * r), (S ℓ).card + (2 * mA ℓ + 1) = a := by
    intro ℓ
    let C : Finset A := Finset.univ.filter fun u : A ↦ ∃ e : PlantholtHubEdge G_A d,
      M.Inc e (some u) ∧ cEq ⟨e, trivial⟩ = ℓ
    have hSC : (S ℓ).card + C.card = a := by
      simp_rw [S, C, Finset.card_filter, ← Finset.sum_add_distrib]
      trans ∑ _u : A, 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hnot : (∀ e : PlantholtHubEdge G_A d, M.Inc e (some u) → cEq ⟨e, trivial⟩ ≠ ℓ) ↔
            ¬∃ e : PlantholtHubEdge G_A d, M.Inc e (some u) ∧ cEq ⟨e, trivial⟩ = ℓ := by
          push Not; rfl
        simp only [hnot]; split_ifs <;> simp_all
      · simp [a]
    have hC_eq : C.card = 2 * mA ℓ + 1 := by
      let Eℓ := Finset.univ.filter fun e : PlantholtHubEdge G_A d ↦ cEq ⟨e, trivial⟩ = ℓ
      have hdouble : ∑ u : A, ∑ e ∈ Eℓ, (if M.Inc e (some u) then 1 else 0) = C.card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : ∃ e : PlantholtHubEdge G_A d, M.Inc e (some u) ∧ cEq ⟨e, trivial⟩ = ℓ
        · simp only [hu, ↓reduceIte]; obtain ⟨e₀, he₀_inc, he₀_col⟩ := hu
          rw [Finset.sum_eq_single e₀]
          · simp [he₀_inc]
          · intro e he hne; split_ifs with hinc
            · exact (cEq.ne_of_inc (e := ⟨e, trivial⟩) (f := ⟨e₀, trivial⟩)
                (fun h ↦ hne (congrArg Subtype.val h)) hinc he₀_inc
                ((Finset.mem_filter.1 he).2.trans he₀_col.symm)).elim
            · rfl
          · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀_col⟩)).elim
        · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun e he ↦ ?_
          split_ifs with hinc
          · exact (hu ⟨e, hinc, (Finset.mem_filter.1 he).2⟩).elim
          · rfl
      rw [← hdouble, Finset.sum_comm]; dsimp only [Eℓ]
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      have h1 : ∑ e : G_A.edgeSet, (if cEq ⟨Sum.inl e, trivial⟩ = ℓ then
          ∑ u : A, if M.Inc (Sum.inl e) (some u) then 1 else 0 else 0) = 2 * mA ℓ := by
        have hcnt (e : G_A.edgeSet) : (∑ u : A, if M.Inc (Sum.inl e) (some u) then 1 else 0) =
          2 := by
          dsimp only [M]; rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with
          | _ x y =>
            simp_rw [plantholtHubGraph_inc_inl_some, ← Finset.card_filter]
            have hfilt : (Finset.univ.filter fun u : A ↦ u ∈ s(x, y)) = {x, y} := by
              ext u; simp [Sym2.mem_iff]
            rw [hfilt, Finset.card_pair (G_A.ne_of_adj he')]
        simp_rw [hcnt]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ p : (u : A) × Fin (d u), (if cEq ⟨Sum.inr p, trivial⟩ = ℓ then
          ∑ u : A, if M.Inc (Sum.inr p) (some u) then 1 else 0 else 0) = 1 := by
        have hcnt (p : (u : A) × Fin (d u)) :
            (∑ u : A, if M.Inc (Sum.inr p) (some u) then 1 else 0) = 1 := by
          simp [M, plantholtHubGraph_inc_inr_some]
        simp_rw [hcnt]; obtain ⟨p₀, hp₀⟩ := hstar_bij.2 ℓ
        rw [Finset.sum_eq_single p₀]
        · dsimp only [starCol] at hp₀; simp [hp₀]
        · intro p _ hne
          have : cEq ⟨Sum.inr p, trivial⟩ ≠ ℓ := fun h ↦ hne (hstar_inj (h.trans hp₀.symm))
          simp [this]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      rw [h1, h2]
    omega
  let t : Fin (2 * r) → ℕ := fun ℓ ↦ mA ℓ + r + 1 - a
  have hSt_eq : ∀ ℓ : Fin (2 * r), (S ℓ).card + 2 * t ℓ = b := fun ℓ ↦ by
    have := hS_card ℓ; have := ha_le_mA ℓ; dsimp only [t]; omega
  have hS_vert : ∀ u : A, (Finset.univ.filter fun ℓ : Fin (2 * r) ↦ u ∈ S ℓ).card = b := by
    intro u
    let used : Finset (Fin (2 * r)) := Finset.univ.filter fun ℓ ↦
      ∃ e : PlantholtHubEdge G_A d, M.Inc e (some u) ∧ cEq ⟨e, trivial⟩ = ℓ
    have hpart : (Finset.univ.filter fun ℓ : Fin (2 * r) ↦ u ∈ S ℓ).card + used.card = 2 * r := by
      simp_rw [used, Finset.card_filter, ← Finset.sum_add_distrib]
      trans ∑ _ℓ : Fin (2 * r), 1
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hnot : u ∈ S ℓ ↔
            ¬∃ e : PlantholtHubEdge G_A d, M.Inc e (some u) ∧ cEq ⟨e, trivial⟩ = ℓ := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; push Not; rfl
        simp only [hnot]; split_ifs <;> simp_all
      · simp
    have hused : used.card = a - 1 := by
      have hbij : used.card = (Finset.univ.filter fun e : PlantholtHubEdge G_A d ↦
          M.Inc e (some u)).card := by
        symm; refine Finset.card_bij (fun e _ ↦ cEq ⟨e, trivial⟩)
          (fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, e, (Finset.mem_filter.1 he).2, rfl⟩)
          (fun e₁ he₁ e₂ he₂ h ↦ by
            by_contra hne
            exact cEq.ne_of_inc (e := ⟨e₁, trivial⟩) (f := ⟨e₂, trivial⟩)
              (fun heq ↦ hne (congrArg Subtype.val heq))
              (Finset.mem_filter.1 he₁).2 (Finset.mem_filter.1 he₂).2 h)
          (fun ℓ hℓ ↦ by
            obtain ⟨e, he1, he2⟩ := (Finset.mem_filter.1 hℓ).2
            exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he1⟩, he2⟩)
      rw [hbij]
      have hinc_eq : (Finset.univ.filter fun e : PlantholtHubEdge G_A d ↦
          M.Inc e (some u)).card = M.incidenceCount (some u) := by
        rw [Graph.incidenceCount_def, ← Set.ncard_coe_finset]
        congr 1; ext e; simp [Graph.mem_incidenceSet]
      rw [hinc_eq, plantholtHubGraph_incidenceCount_some]; exact hGA_deg u
    omega
  have hsum_t : ∑ ℓ : Fin (2 * r), t ℓ = Nat.choose b 2 := by
    have hsum_S : ∑ ℓ : Fin (2 * r), (S ℓ).card = a * b := by
      calc ∑ ℓ : Fin (2 * r), (S ℓ).card
          = ∑ ℓ : Fin (2 * r), ∑ u : A, if u ∈ S ℓ then 1 else 0 :=
            Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.card_filter]; simp
        _ = ∑ u : A, (Finset.univ.filter fun ℓ : Fin (2 * r) ↦ u ∈ S ℓ).card := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
        _ = a * b := by simp_rw [hS_vert]; simp [a]
    have hsum_St : (∑ ℓ : Fin (2 * r), (S ℓ).card) + 2 * (∑ ℓ : Fin (2 * r), t ℓ) = 2 * r * b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; simp_rw [hSt_eq]; simp
    rw [hsum_S] at hsum_St
    have hchoose : 2 * Nat.choose b 2 = b * (b - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
    zify [hb_pos] at hab hsum_St hchoose; nlinarith
  let L := plantholtQuotGraph G_A S t
  let cA : G_A.edgeSet → Fin (2 * r) := fun e ↦ cEq ⟨Sum.inl e, trivial⟩
  let colL := plantholtQuotColor (S := S) (t := t) cA
  obtain ⟨F, hF_det, _, hF_deg, _, hF_eu, hF_pair⟩ :=
    LoopedMultigraph.exists_detachment_approxEq L (Finset.mem_univ none) colL hb_pos
  have hF_deg_le : ∀ (w : {v : Option A // v ∈ L.verts ∧ v ≠ none} ⊕ Fin b) (ℓ : Fin (2 * r)),
      (F.colorSubgraph colL ℓ).degree w ≤ 1 := by
    intro w ℓ; cases w with
    | inl u =>
      have hdeg_inl : (F.colorSubgraph colL ℓ).degree (Sum.inl u) =
          (L.colorSubgraph colL ℓ).degree u.val :=
        (hF_det.colorSubgraph colL ℓ).degree_inl (Finset.mem_univ none) u
      rw [hdeg_inl]
      cases hval : u.val with
      | none => exact (u.property.2 hval).elim
      | some uA =>
        refine plantholtQuotGraph_colorSubgraph_degree_some_le_one G_A S t cA uA ℓ ?_ ?_
        · intro e₁ e₂ h1 h2 hc1 hc2; by_contra hne
          exact cEq.ne_of_inc (e := ⟨Sum.inl e₁, trivial⟩) (f := ⟨Sum.inl e₂, trivial⟩)
            (fun h ↦ hne (Sum.inl.inj (congrArg Subtype.val h)))
            ((plantholtHubGraph_inc_inl_some e₁ uA).2 h1)
            ((plantholtHubGraph_inc_inl_some e₂ uA).2 h2) (hc1.trans hc2.symm)
        · intro huS e he
          exact (Finset.mem_filter.1 huS).2 (Sum.inl e)
            ((plantholtHubGraph_inc_inl_some e uA).2 he)
    | inr i =>
      have happrox := hF_deg i ℓ
      rw [plantholtQuotGraph_colorSubgraph_degree_none, hSt_eq ℓ] at happrox
      exact (nat_eq_one_of_approxEq_div_self hb_pos happrox).le
  let eB : Fin b ≃ B := (Fintype.equivFinOfCardEq rfl).symm
  let eW_A : {v : Option A // v ∈ L.verts ∧ v ≠ none} ≃ A :=
    { toFun := fun u ↦ Option.get u.val (Option.isSome_iff_ne_none.2 u.property.2)
      invFun := fun u ↦ ⟨some u, Finset.mem_univ _, by simp⟩
      left_inv := fun u ↦ by
        cases h : u.val with
        | none => exact (u.property.2 h).elim
        | some _ => exact Subtype.ext (by simp [h])
      right_inv := fun _ ↦ rfl }
  let eAB : A ⊕ B ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if h : 0 < H.degree v then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, Nat.eq_zero_of_not_pos h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> (dsimp; split_ifs <;> first | rfl | omega)
      right_inv := fun v ↦ by by_cases h : 0 < H.degree v <;> simp [h] }
  let eWV : ({v : Option A // v ∈ L.verts ∧ v ≠ none} ⊕ Fin b) ≃ V :=
    (Equiv.sumCongr eW_A eB).trans eAB
  have h_eu_eq (i : Fin b) (u : {v : Option A // v ∈ L.verts ∧ v ≠ none}) :
      F.edgeMult (Sum.inr i) (Sum.inl u) = 1 := by
    have happrox := hF_eu i u
    cases hu : u.val with
    | none => exact (u.property.2 hu).elim
    | some uA =>
      have heq : L.edgeMult none u.val = b := by
        rw [hu, plantholtQuotGraph_edgeMult_none_some]; convert hS_vert uA
      rw [heq] at happrox; exact nat_eq_one_of_approxEq_div_self hb_pos happrox
  refine colorable_lineGraph_of_detachment F colL eWV ?_ hF_deg_le
  intro x y hxy; rcases x with u | i <;> rcases y with v | j
  · rw [hF_det.edgeMult_inl_inl (Finset.mem_univ none) u v]
    cases hu : u.val with
    | none => exact (u.property.2 hu).elim
    | some uA => cases hv : v.val with
      | none => exact (v.property.2 hv).elim
      | some vA =>
        exact plantholtQuotGraph_edgeMult_some_some G_A S t
          (by simpa [eWV, eW_A, eAB, hu, hv, G_A] using hxy)
  · rw [LoopedMultigraph.edgeMult_comm]; exact h_eu_eq j u
  · exact h_eu_eq i v
  · have hij : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hxy)
    have happrox := hF_pair i j hij
    rw [plantholtQuotGraph_loopTwoMult_none, hsum_t] at happrox
    have hb2 : 2 ≤ b := by
      have := i.isLt; have := j.isLt; by_contra hlt; exact hij (Fin.ext (by omega))
    exact nat_eq_one_of_approxEq_div_self (Nat.choose_pos hb2) happrox

private lemma colorable_lineGraph_of_card_edgeFinset_le_two_mul_sq {V : Type*} [Fintype V]
    {r : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card V = 2 * r + 1)
    (G : SimpleGraph V) (hedges : G.edgeSet.ncard ≤ 2 * r ^ 2) :
    G.lineGraph.Colorable (2 * r) := by
  classical
  have htop_card : #(⊤ : SimpleGraph V).edgeFinset = 2 * r ^ 2 + r := by
    have h2 : 2 * #(⊤ : SimpleGraph V).edgeFinset = (2 * r + 1) * (2 * r) := by
      rw [← (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges]
      have hdeg (v : V) : (⊤ : SimpleGraph V).degree v = 2 * r := by
        rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
          Finset.card_singleton, hcard]; omega
      simp_rw [hdeg]; simp [hcard]
    have : (2 * r + 1) * (2 * r) = 2 * (2 * r ^ 2 + r) := by ring
    omega
  have hmain : ∀ d : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.ncard ≤ 2 * r ^ 2 → 2 * r ^ 2 - G.edgeSet.ncard = d →
      G.lineGraph.Colorable (2 * r) := by
    intro d; induction d with
    | zero =>
      intro G hle hdiff
      have hnc : G.edgeSet.ncard = #G.edgeFinset := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
      exact colorable_lineGraph_of_card_edgeFinset_eq_two_mul_sq G hr hcard (by omega)
    | succ d ih =>
      intro G hle hdiff
      have hncG : G.edgeSet.ncard = #G.edgeFinset := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
      obtain ⟨e, he_top, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : #G.edgeFinset < #(⊤ : SimpleGraph V).edgeFinset)
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (mem_edgeFinset).1 he_top
        let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hedges' : G'.edgeSet = insert s(u, v) G.edgeSet := by
          ext z; simp only [Set.mem_insert_iff, G', edgeSet_sup, Set.mem_union,
            edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦ Or.inl h1, fun h ↦ ?_⟩
          rcases h with rfl | hz <;> [exact Or.inr ⟨rfl, by simp [huv]⟩; exact Or.inl hz]
        have hnotS : s(u, v) ∉ G.edgeSet := fun h ↦ he_not ((mem_edgeFinset).2 h)
        have hcard' : G'.edgeSet.ncard = G.edgeSet.ncard + 1 := by
          rw [hedges', Set.ncard_insert_of_notMem hnotS (Set.toFinite _)]
        obtain ⟨c', hc'⟩ :=
          colorable_lineGraph_iff_exists_isProperEdgeColoring.1 (ih G' (by omega) (by omega))
        exact colorable_lineGraph_iff_exists_isProperEdgeColoring.2 ⟨_, hc'.mono le_sup_left⟩
  exact hmain (2 * r ^ 2 - G.edgeSet.ncard) G hedges rfl

end PlantholtProof

/-! ### 3. Plantholt's theorem and corollaries -/

section PlantholtTheorems

/-- **Plantholt's theorem** (M. Plantholt, *The chromatic index of graphs with a spanning star*,
J. Graph Theory **5** (1981), no. 1, 45–53, Theorem 1): every finite simple graph $G$ on $k + 1$
vertices ($k > 0$ even) with maximum degree $\Delta(G) = k$ (equivalently, containing a spanning
star) and at most $k^2 / 2$ edges is properly $k$-edge-colorable. -/
theorem colorable_lineGraph_of_plantholt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hcard : Fintype.card V = k + 1)
    (hmax : G.maxDegree = k) (hedges : #G.edgeFinset ≤ k ^ 2 / 2) :
    G.lineGraph.Colorable k := by
  rcases heven with ⟨r, rfl⟩
  have h2r : r + r = 2 * r := (two_mul r).symm
  have hr : 1 ≤ r := by omega
  have hsq : (r + r) ^ 2 / 2 = 2 * r ^ 2 := by
    have : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
    omega
  rw [h2r] at hcard ⊢
  have hnc : G.edgeSet.ncard ≤ 2 * r ^ 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    omega
  exact colorable_lineGraph_of_card_edgeFinset_le_two_mul_sq hr hcard G hnc

/-- Full biconditional form of Plantholt's theorem (J. Graph Theory **5** (1981), Theorem 1):
for even $k > 0$ and any simple graph $G$ with $|V(G)| = k + 1$ and $\Delta(G) = k$, $G$ is
properly $k$-edge-colorable if and only if $|E(G)| \le k^2 / 2$. -/
theorem colorable_lineGraph_iff_card_edgeFinset_le_of_plantholt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hcard : Fintype.card V = k + 1)
    (hmax : G.maxDegree = k) :
    G.lineGraph.Colorable k ↔ #G.edgeFinset ≤ k ^ 2 / 2 :=
  ⟨card_edgeFinset_le_sq_div_two_of_colorable_lineGraph heven hcard,
   colorable_lineGraph_of_plantholt G heven hk hcard hmax⟩

/-- Maximum-degree-free form of Plantholt's theorem (combining Plantholt's theorem when
$\Delta(G) = k$ with Vizing's theorem `SimpleGraph.colorable_lineGraph_maxDegree_add_one` when
$\Delta(G) < k$): every simple graph $G$ on $k + 1$ vertices ($k > 0$ even) with at most
$k^2 / 2$ edges is properly $k$-edge-colorable. -/
theorem colorable_lineGraph_of_card_edgeFinset_le_sq_div_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hcard : Fintype.card V = k + 1)
    (hedges : #G.edgeFinset ≤ k ^ 2 / 2) :
    G.lineGraph.Colorable k := by
  have hmax_le : G.maxDegree ≤ k :=
    maxDegree_le_of_forall G fun v ↦ by
      have hlt := G.degree_lt_card_verts v
      omega
  rcases eq_or_lt_of_le hmax_le with hmax | hlt
  · exact colorable_lineGraph_of_plantholt G heven hk hcard hmax hedges
  · exact (G.colorable_lineGraph_maxDegree_add_one).mono (Nat.succ_le_of_lt hlt)

/-- Exact-edge-count corollary of Plantholt's theorem: every simple graph $G$ on $k + 1$ vertices
($k > 0$ even) with exactly $k^2 / 2$ edges has $\Delta(G) = k$ and is properly $k$-edge-colorable.
-/
theorem colorable_lineGraph_of_card_edgeFinset_eq_sq_div_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hcard : Fintype.card V = k + 1)
    (hedges : #G.edgeFinset = k ^ 2 / 2) :
    G.lineGraph.Colorable k :=
  colorable_lineGraph_of_plantholt G heven hk hcard
    (exists_degree_eq_and_maxDegree_eq_of_card_edgeFinset_eq_sq_div_two heven hcard hedges).2
    hedges.le

/-- `EdgeLabeling` interface for Plantholt's theorem: under the hypotheses of Plantholt's theorem,
there exists a proper edge-coloring `c : G.EdgeLabeling (Fin k)`. -/
theorem exists_isProperEdgeColoring_of_plantholt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hcard : Fintype.card V = k + 1)
    (hmax : G.maxDegree = k) (hedges : #G.edgeFinset ≤ k ^ 2 / 2) :
    ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c :=
  colorable_lineGraph_iff_exists_isProperEdgeColoring.1
    (colorable_lineGraph_of_plantholt G heven hk hcard hmax hedges)

end PlantholtTheorems

end SimpleGraph
