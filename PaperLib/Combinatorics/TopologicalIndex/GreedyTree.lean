/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

import Mathlib.Tactic.FinCases

/-!
# Breadth-First Greedy Trees and Finite Tree Isomorphism Helpers

Reusable theory (under standard Lean axioms) of tree isomorphism criteria, internal degree
multisets, minimum leaf-neighbor degree bounds, and canonical breadth-first greedy trees for
prescribed internal degree lists on finite simple graphs:

1. **Tree isomorphism & internal degree multisets**: `SimpleGraph.IsTree.isoOfMapAdj` (any
   adjacency-preserving bijection between equal-order finite trees is a graph isomorphism),
   `SimpleGraph.internalDegreeMultiset` (the multiset of vertex degrees `≥ 2`),
   `SimpleGraph.IsTree.exists_min_leaf_of_two_le_card`, and edge-degree count invariance.
2. **Greedy trees (`SimpleGraph.internalGreedyTree`, `SimpleGraph.IsGreedyTree`)**: canonical
   level-order realization `SimpleGraph.internalGreedyTree d` on
   `Fin (SimpleGraph.greedyTreeOrder d)` for any list `d : List ℕ` with `∀ x ∈ d, 2 ≤ x`, exact
   vertex degrees, internal degree multiset, tree property, degree antitonicity for sorted `d`, and
   the breadth-first slice characterization `SimpleGraph.isGreedyTree_of_slice_adj`.
3. **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.isGreedyTree_top_fin_two`,
   `SimpleGraph.isGreedyTree_clawGraph_three`, and `SimpleGraph.isGreedyTree_quartetTree`.

## Main declarations

- `SimpleGraph.IsTree.isoOfMapAdj`, `SimpleGraph.IsTree.nonempty_iso_top_fin_two`,
  `SimpleGraph.greedyTreeOrder`, `SimpleGraph.internalDegreeMultiset`,
  `SimpleGraph.IsTree.card_eq_greedyTreeOrder_of_internalDegreeMultiset`,
  `SimpleGraph.IsTree.exists_min_leaf_of_two_le_card`,
  `SimpleGraph.min_leafNeighborDegree_eq_of_edgeDegreeCount_eq`.
- `SimpleGraph.internalGreedyChildCount`, `SimpleGraph.internalGreedyChildStart`,
  `SimpleGraph.internalGreedyParent`, `SimpleGraph.internalGreedyTree`,
  `SimpleGraph.isTree_internalGreedyTree`, `SimpleGraph.degree_internalGreedyTree_lt`,
  `SimpleGraph.degree_internalGreedyTree_ge`,
  `SimpleGraph.internalDegreeMultiset_internalGreedyTree`,
  `SimpleGraph.internalGreedyTree_degree_antitone`, `SimpleGraph.IsGreedyTree`,
  `SimpleGraph.isGreedyTree_of_slice_adj`.
- `SimpleGraph.isGreedyTree_top_fin_two`, `SimpleGraph.isGreedyTree_clawGraph_three`,
  `SimpleGraph.isGreedyTree_quartetTree`.

## References

* Ivan Damnjanović, Marko Milošević, Dragan Stevanović, *A note on extremal Sombor indices of
  trees with a given degree sequence*, arXiv:2211.11920 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Tree Isomorphism and Internal Degree Multisets -/

section TreeHelpers

variable {V W : Type*}

private lemma count_multiset_map_filter_eq {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℕ) (k : ℕ) :
    ((Finset.univ.val.filter p).map f).count k =
      (Finset.univ.filter fun a ↦ p a ∧ f a = k).card := by
  classical
  rw [Multiset.count_map, Multiset.filter_filter]
  have hf : (Finset.univ.filter fun a ↦ p a ∧ f a = k).val =
      (Finset.univ.val.filter fun a ↦ p a ∧ k = f a) := by
    rw [Finset.filter_val]; exact Multiset.filter_congr fun a _ ↦ by simp [eq_comm]
  rw [Finset.card_def, hf]
  exact congrArg Multiset.card (Multiset.filter_congr fun a _ ↦ by tauto)

/-- Any adjacency-preserving bijection between two equal-order finite trees is a graph
isomorphism. -/
noncomputable def IsTree.isoOfMapAdj [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : V ≃ W) (hmap : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) : G ≃g H where
  toEquiv := e
  map_rel_iff' := by
    classical
    intro u v
    refine ⟨fun huv ↦ ?_, hmap u v⟩
    let f : G.edgeFinset → H.edgeFinset := fun a ↦
      ⟨Sym2.map e a.val, H.mem_edgeFinset.mpr <| by
        rcases a with ⟨a, ha⟩
        induction a using Sym2.ind with | _ x y => exact hmap x y (G.mem_edgeFinset.mp ha)⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Subtype.ext (Sym2.map.injective e.injective (congrArg Subtype.val hab))
    have hcard_eq : Fintype.card G.edgeFinset = Fintype.card H.edgeFinset := by
      simp only [Fintype.card_coe]
      have := hG.card_edgeFinset; have := hH.card_edgeFinset; have := Fintype.card_congr e; omega
    obtain ⟨⟨a, ha⟩, hfa⟩ :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩).2
        ⟨s(e u, e v), H.mem_edgeFinset.mpr huv⟩
    have ha_eq : a = s(u, v) := Sym2.map.injective e.injective (congrArg Subtype.val hfa)
    exact G.mem_edgeFinset.mp (ha_eq ▸ ha)

/-- A finite tree on `2` vertices is isomorphic to `⊤ : SimpleGraph (Fin 2)`. -/
theorem IsTree.nonempty_iso_top_fin_two [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (hcard : Fintype.card V = 2) : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have htop : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [isTree_iff_connected_and_card]; refine ⟨connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two]; decide
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  exact ⟨hG.isoOfMapAdj htop e fun u v huv ↦ e.injective.ne (G.ne_of_adj huv)⟩

/-- The order `2 + ∑ (d_i - 1)` of any tree with internal degree sequence `d : List ℕ`. -/
def greedyTreeOrder (d : List ℕ) : ℕ := 2 + (d.map (· - 1)).sum

/-- Definitional unfolding of `SimpleGraph.greedyTreeOrder`. -/
theorem greedyTreeOrder_def (d : List ℕ) : greedyTreeOrder d = 2 + (d.map (· - 1)).sum := rfl

/-- The empty internal degree list has greedy tree order `2`. -/
@[simp, grind =] theorem greedyTreeOrder_nil : greedyTreeOrder [] = 2 := rfl

/-- Every greedy tree order is at least `2`. -/
theorem two_le_greedyTreeOrder (d : List ℕ) : 2 ≤ greedyTreeOrder d := Nat.le_add_right 2 _

/-- The multiset of degrees of internal vertices (`2 ≤ G.degree v`) of a finite simple graph `G`. -/
def internalDegreeMultiset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Multiset ℕ :=
  (Finset.univ.val.filter fun v ↦ 2 ≤ G.degree v).map (fun v ↦ G.degree v)

/-- Definitional unfolding of `SimpleGraph.internalDegreeMultiset`. -/
theorem internalDegreeMultiset_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.internalDegreeMultiset =
      (Finset.univ.val.filter fun v ↦ 2 ≤ G.degree v).map (fun v ↦ G.degree v) := rfl

/-- Every entry of `G.internalDegreeMultiset` is at least `2`. -/
theorem two_le_of_mem_internalDegreeMultiset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {x : ℕ} (hx : x ∈ G.internalDegreeMultiset) : 2 ≤ x := by
  rw [internalDegreeMultiset_def, Multiset.mem_map] at hx
  rcases hx with ⟨v, hv, rfl⟩; exact (Multiset.mem_filter.mp hv).2

/-- Graph isomorphisms preserve `SimpleGraph.internalDegreeMultiset`. -/
theorem Iso.internalDegreeMultiset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.internalDegreeMultiset = H.internalDegreeMultiset := by
  classical
  have huniv : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
    ext w; exact ⟨fun _ ↦ Finset.mem_univ w,
      fun _ ↦ Finset.mem_map.mpr ⟨e.symm w, Finset.mem_univ _, e.apply_symm_apply w⟩⟩
  have hval : (Finset.univ : Finset V).val.map e = (Finset.univ : Finset W).val :=
    (Finset.map_val _ _).symm.trans (congrArg Finset.val huniv)
  rw [internalDegreeMultiset_def, internalDegreeMultiset_def, ← hval, Multiset.filter_map,
    Multiset.map_map]; simp [e.degree_eq]

/-- The edgeless graph has empty `internalDegreeMultiset`. -/
@[simp]
theorem internalDegreeMultiset_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).internalDegreeMultiset = 0 := by
  rw [internalDegreeMultiset_def, Multiset.eq_zero_iff_forall_notMem]
  rintro x hx; rcases Multiset.mem_map.mp hx with ⟨v, hv, _⟩
  have := (Multiset.mem_filter.mp hv).2; simp at this

/-- The `2`-vertex complete graph `K_2` has empty `internalDegreeMultiset`. -/
@[simp]
theorem internalDegreeMultiset_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).internalDegreeMultiset = 0 := by
  rw [internalDegreeMultiset_def, Multiset.eq_zero_iff_forall_notMem]
  rintro x hx; rcases Multiset.mem_map.mp hx with ⟨v, hv, _⟩
  have := (Multiset.mem_filter.mp hv).2; simp at this

/-- A finite tree with `2 ≤ Fintype.card V` and internal degree multiset `Multiset.ofList d` has
exact vertex count `greedyTreeOrder d`. -/
theorem IsTree.card_eq_greedyTreeOrder_of_internalDegreeMultiset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hint : G.internalDegreeMultiset = Multiset.ofList d) :
    Fintype.card V = greedyTreeOrder d := by
  classical
  have hsum_deg_sub : ∑ v : V, (G.degree v - 1) = (d.map (· - 1)).sum := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ 2 ≤ G.degree v) (f := fun v ↦ G.degree v - 1)
    have hzero : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ 2 ≤ G.degree v), (G.degree v - 1) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have := hG.one_le_degree hcard v; have := (Finset.mem_filter.mp hv).2; omega
    rw [hzero, add_zero] at hsplit; rw [← hsplit, Finset.sum_eq_multiset_sum]
    have hmult : ((Finset.univ.filter fun v ↦ 2 ≤ G.degree v).val.map fun v ↦ G.degree v - 1).sum =
        (G.internalDegreeMultiset.map (· - 1)).sum := by
      rw [internalDegreeMultiset_def, Multiset.map_map]; rfl
    rw [hmult, hint, Multiset.map_coe, Multiset.sum_coe]
  have hsum_deg : ∑ v : V, G.degree v = ∑ v : V, (G.degree v - 1) + Fintype.card V := by
    calc ∑ v : V, G.degree v
        = ∑ v : V, ((G.degree v - 1) + 1) :=
          Finset.sum_congr rfl fun v _ ↦ by have := hG.one_le_degree hcard v; omega
      _ = ∑ v : V, (G.degree v - 1) + Fintype.card V := by simp [Finset.sum_add_distrib]
  have := G.sum_degrees_eq_twice_card_edges; have := hG.card_edgeFinset
  rw [greedyTreeOrder_def]; omega

/-- Every finite tree on at least two vertices has a leaf whose unique neighbor has minimum degree
among all neighbors of leaves. -/
theorem IsTree.exists_min_leaf_of_two_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, G.degree v = 1 ∧
      ∀ (l w : V), G.degree l = 1 → G.Adj l w → ∀ u, G.Adj v u → G.degree u ≤ G.degree w := by
  classical
  have hne : G.leaves.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hG.two_le_card_leaves hcard))
  let ndeg : V → ℕ := fun l ↦ ∑ z ∈ G.neighborFinset l, G.degree z
  obtain ⟨v, hv_mem, hv_min⟩ := G.leaves.exists_min_image ndeg hne
  have hv_deg : G.degree v = 1 := mem_leaves_iff.mp hv_mem
  refine ⟨v, hv_deg, fun l w hl hw u hu ↦ ?_⟩
  have hndeg_eq : ∀ {x y : V}, G.degree x = 1 → G.Adj x y → ndeg x = G.degree y := by
    intro x y hx hxy
    obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    have hnf : G.neighborFinset x = {y} := by
      ext t; rw [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hxt ↦ (huniq t hxt).trans (huniq y hxy).symm, fun hty ↦ hty ▸ hxy⟩
    simp [ndeg, hnf]
  rw [← hndeg_eq hv_deg hu, ← hndeg_eq hl hw]
  exact hv_min l (mem_leaves_iff.mpr hl)

/-- `edgeDegreeCount` expressed as an `edgeDegreeSum` of an indicator kernel. -/
theorem edgeDegreeCount_cast_eq_edgeDegreeSum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℕ) :
    (PaperLib.SimpleGraph.edgeDegreeCount G a b : ℝ) =
      G.edgeDegreeSum (fun x y ↦ if s(x, y) = s(a, b) then (1 : ℝ) else 0)
        (fun x y ↦ by rw [Sym2.eq_swap]) := by
  classical
  rw [PaperLib.SimpleGraph.edgeDegreeCount_def, edgeDegreeSum_def, edgeWeightSum_def,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    change ((if Sym2.map (fun w ↦ G.degree w) s(u, v) = s(a, b) then 1 else 0 : ℕ) : ℝ) =
      if s(G.degree u, G.degree v) = s(a, b) then 1 else 0
    simp only [Sym2.map_mk, Sym2.eq_iff]
    split_ifs <;> simp

/-- If two finite graphs have equal `edgeDegreeSum` for all symmetric kernels, then they have
identical `edgeDegreeCount` for every pair of degrees. -/
theorem edgeDegreeCount_eq_of_forall_edgeDegreeSum_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsum : ∀ (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x),
      G.edgeDegreeSum f hf = H.edgeDegreeSum f hf)
    (a b : ℕ) :
    PaperLib.SimpleGraph.edgeDegreeCount G a b = PaperLib.SimpleGraph.edgeDegreeCount H a b := by
  exact_mod_cast (G.edgeDegreeCount_cast_eq_edgeDegreeSum a b).trans
    ((hsum _ _).trans (H.edgeDegreeCount_cast_eq_edgeDegreeSum a b).symm)

private lemma min_leafNeighborDegree_le_of_edgeDegreeCount_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcnt : ∀ k,
      PaperLib.SimpleGraph.edgeDegreeCount G 1 k = PaperLib.SimpleGraph.edgeDegreeCount H 1 k)
    {u₁ : V} (hmin₁ : ∀ l w : V, G.degree l = 1 → G.Adj l w → G.degree u₁ ≤ G.degree w)
    {v₂ u₂ : W} (hv₂ : H.degree v₂ = 1) (hu₂ : H.Adj v₂ u₂) :
    G.degree u₁ ≤ H.degree u₂ := by
  have hpos : 0 < PaperLib.SimpleGraph.edgeDegreeCount G 1 (H.degree u₂) := by
    rw [hcnt, PaperLib.SimpleGraph.edgeDegreeCount_def, Finset.card_pos]
    exact ⟨s(v₂, u₂), Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hu₂, by simp [hv₂]⟩⟩
  rw [PaperLib.SimpleGraph.edgeDegreeCount_def, Finset.card_pos] at hpos
  obtain ⟨e, he⟩ := hpos
  rcases Finset.mem_filter.mp he with ⟨heG, hdeg⟩
  induction e using Sym2.ind with | _ l w =>
  have hadj : G.Adj l w := G.mem_edgeFinset.mp heG
  simp only [Sym2.map_mk, Sym2.eq_iff] at hdeg
  rcases hdeg with ⟨hl, hw⟩ | ⟨hl, hw⟩
  · exact hw ▸ hmin₁ l w hl hadj
  · exact hl ▸ hmin₁ w l hw hadj.symm

/-- Equal `(1, k)`-edge degree counts force any two minimum leaf-neighbor degrees to agree. -/
theorem min_leafNeighborDegree_eq_of_edgeDegreeCount_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcnt : ∀ k,
      PaperLib.SimpleGraph.edgeDegreeCount G 1 k = PaperLib.SimpleGraph.edgeDegreeCount H 1 k)
    {v₁ u₁ : V} (hv₁ : G.degree v₁ = 1) (hu₁ : G.Adj v₁ u₁)
    (hmin₁ : ∀ l w : V, G.degree l = 1 → G.Adj l w → G.degree u₁ ≤ G.degree w)
    {v₂ u₂ : W} (hv₂ : H.degree v₂ = 1) (hu₂ : H.Adj v₂ u₂)
    (hmin₂ : ∀ l w : W, H.degree l = 1 → H.Adj l w → H.degree u₂ ≤ H.degree w) :
    G.degree u₁ = H.degree u₂ :=
  le_antisymm
    (min_leafNeighborDegree_le_of_edgeDegreeCount_eq hcnt hmin₁ hv₂ hu₂)
    (min_leafNeighborDegree_le_of_edgeDegreeCount_eq (fun k ↦ (hcnt k).symm) hmin₂ hv₁ hu₁)

end TreeHelpers

/-! ### 2. Greedy Trees (`internalGreedyTree` and `IsGreedyTree`) -/

section GreedyTree

/-- Child count allocated to vertex `i` in the breadth-first construction of
`internalGreedyTree d`. -/
def internalGreedyChildCount (d : List ℕ) (i : ℕ) : ℕ :=
  if h : i < d.length then if i = 0 then d[i] else d[i] - 1 else 0

/-- Definitional unfolding of `SimpleGraph.internalGreedyChildCount`. -/
theorem internalGreedyChildCount_def (d : List ℕ) (i : ℕ) :
    internalGreedyChildCount d i =
      if h : i < d.length then if i = 0 then d[i] else d[i] - 1 else 0 :=
  rfl

/-- Starting index of the children of vertex `i` in `internalGreedyTree d`. -/
def internalGreedyChildStart (d : List ℕ) (i : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range i, internalGreedyChildCount d j

/-- Definitional unfolding of `SimpleGraph.internalGreedyChildStart`. -/
theorem internalGreedyChildStart_def (d : List ℕ) (i : ℕ) :
    internalGreedyChildStart d i = 1 + ∑ j ∈ Finset.range i, internalGreedyChildCount d j := rfl

/-- The root (`0`) children begin at index `1`. -/
@[simp] theorem internalGreedyChildStart_zero (d : List ℕ) :
    internalGreedyChildStart d 0 = 1 := by
  simp [internalGreedyChildStart]

/-- Recurrence for the starting index of the children of vertex `i + 1`. -/
theorem internalGreedyChildStart_succ (d : List ℕ) (i : ℕ) :
    internalGreedyChildStart d (i + 1) =
      internalGreedyChildStart d i + internalGreedyChildCount d i := by
  simp [internalGreedyChildStart, Finset.sum_range_succ, add_assoc]

/-- The starting child index `internalGreedyChildStart d` is monotone in `i`. -/
theorem internalGreedyChildStart_mono (d : List ℕ) :
    Monotone (internalGreedyChildStart d) := fun a b hab ↦ by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [internalGreedyChildStart_succ]; exact Nat.le_add_right _ _)

/-- Every internal vertex index `i < d.length` receives at least one child when `∀ x ∈ d, 2 ≤ x`. -/
theorem one_le_internalGreedyChildCount {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) {i : ℕ}
    (hi : i < d.length) : 1 ≤ internalGreedyChildCount d i := by
  have := hd _ (List.getElem_mem hi); dsimp [internalGreedyChildCount]; split_ifs <;> omega

/-- Each internal vertex `i < d.length` spans a nonempty child interval. -/
theorem internalGreedyChildStart_lt_succ {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) {i : ℕ}
    (hi : i < d.length) : internalGreedyChildStart d i < internalGreedyChildStart d (i + 1) := by
  rw [internalGreedyChildStart_succ]; have := one_le_internalGreedyChildCount hd hi; omega

/-- Every index `i ≤ d.length` strictly precedes the start of its own child block. -/
theorem lt_internalGreedyChildStart {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) :
    ∀ {i : ℕ}, i ≤ d.length → i < internalGreedyChildStart d i := by
  intro i hi; induction i with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < d.length := Nat.lt_of_succ_le hi
    have hdj : 2 ≤ d[j] := hd _ (List.getElem_mem hj_lt)
    rcases Nat.eq_zero_or_pos j with rfl | _
    · rw [internalGreedyChildStart_succ, internalGreedyChildStart_zero]
      dsimp [internalGreedyChildCount]; split_ifs; omega
    · have := ih hj_lt.le; have := one_le_internalGreedyChildCount hd hj_lt
      rw [internalGreedyChildStart_succ]; omega

/-- Closed-form sum formula for `internalGreedyChildStart d n` (`1 ≤ n ≤ d.length`). -/
theorem internalGreedyChildStart_eq_two_add {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) :
    ∀ {n : ℕ}, 1 ≤ n → n ≤ d.length →
      internalGreedyChildStart d n = 2 + ((d.take n).map (· - 1)).sum := by
  intro n hn1 hn2; induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : 0 < d.length := hn2
      have hd0 : 2 ≤ d[0] := hd _ (List.getElem_mem h0)
      have hcnt : internalGreedyChildCount d 0 = d[0] := by simp [internalGreedyChildCount, h0]
      rw [internalGreedyChildStart_succ, internalGreedyChildStart_zero, List.take_add_one,
        List.take_zero, List.nil_append, List.getElem?_eq_getElem h0, hcnt]
      simp; omega
    · have hk_lt : k < d.length := hn2
      have hcnt : internalGreedyChildCount d k = d[k] - 1 := by
        simp [internalGreedyChildCount, hk_lt, hk_pos.ne']
      rw [internalGreedyChildStart_succ, ih hk_pos (Nat.le_of_succ_le hn2), List.take_add_one,
        List.getElem?_eq_getElem hk_lt, hcnt, List.map_append, List.sum_append]
      simp; omega

/-- At `d.length`, `internalGreedyChildStart` equals `greedyTreeOrder d`. -/
theorem internalGreedyChildStart_length {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x) :
    internalGreedyChildStart d d.length = greedyTreeOrder d := by
  rw [internalGreedyChildStart_eq_two_add hd (List.length_pos_iff.mpr hdne) le_rfl,
    List.take_length, greedyTreeOrder_def]

/-- Recursive parent index helper for `internalGreedyTree d`. -/
def internalGreedyParentAux (d : List ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if internalGreedyChildStart d i ≤ k then i else internalGreedyParentAux d k i

/-- The parent index in `internalGreedyTree d` of vertex `k` (`1 ≤ k < greedyTreeOrder d`). -/
def internalGreedyParent (d : List ℕ) (k : ℕ) : ℕ := internalGreedyParentAux d k d.length

/-- Definitional unfolding of `SimpleGraph.internalGreedyParent`. -/
theorem internalGreedyParent_def (d : List ℕ) (k : ℕ) :
    internalGreedyParent d k = internalGreedyParentAux d k d.length := rfl

private lemma internalGreedyParentAux_spec (d : List ℕ) :
    ∀ (m k : ℕ), 1 ≤ k → k < internalGreedyChildStart d m →
      let i := internalGreedyParentAux d k m
      i < m ∧ internalGreedyChildStart d i ≤ k ∧ k < internalGreedyChildStart d (i + 1)
  | 0, k, hk1, hk2 => by simp at hk2; omega
  | m + 1, k, hk1, hk2 => by
    dsimp only [internalGreedyParentAux]; split_ifs with hle
    · exact ⟨Nat.lt_succ_self m, hle, hk2⟩
    · obtain ⟨h1, h2, h3⟩ := internalGreedyParentAux_spec d m k hk1 (Nat.lt_of_not_le hle)
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

/-- Every non-root vertex `k` (`1 ≤ k < greedyTreeOrder d`) lies in the child block of
`internalGreedyParent d k`. -/
theorem internalGreedyParent_spec {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < greedyTreeOrder d) :
    internalGreedyParent d k < d.length ∧
      internalGreedyChildStart d (internalGreedyParent d k) ≤ k ∧
      k < internalGreedyChildStart d (internalGreedyParent d k + 1) := by
  rw [← internalGreedyChildStart_length hdne hd] at hk2
  exact internalGreedyParentAux_spec d d.length k hk1 hk2

/-- Every non-root vertex `k` strictly exceeds its `internalGreedyParent d k`. -/
theorem internalGreedyParent_lt_self {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < greedyTreeOrder d) : internalGreedyParent d k < k := by
  obtain ⟨h1, h2, _⟩ := internalGreedyParent_spec hdne hd hk1 hk2
  exact lt_of_lt_of_le (lt_internalGreedyChildStart hd h1.le) h2

/-- Membership in the `i`-th BFS child slice identifies `internalGreedyParent d k = i`. -/
theorem internalGreedyParent_eq_of_mem_slice {d : List ℕ} {i k : ℕ}
    (hi : i < d.length) (h1 : internalGreedyChildStart d i ≤ k)
    (h2 : k < internalGreedyChildStart d (i + 1)) :
    internalGreedyParent d k = i := by
  have hk1 : 1 ≤ k := (internalGreedyChildStart_mono d (Nat.zero_le i)).trans h1 |>.trans_eq'
    (internalGreedyChildStart_zero d).symm
  obtain ⟨hp1, hp2, hp3⟩ :=
    internalGreedyParentAux_spec d d.length k hk1 (h2.trans_le (internalGreedyChildStart_mono d hi))
  change internalGreedyParent d k < d.length at hp1
  change internalGreedyChildStart d (internalGreedyParent d k) ≤ k at hp2
  change k < internalGreedyChildStart d (internalGreedyParent d k + 1) at hp3
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := internalGreedyChildStart_mono d (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one] at this; omega
  · have := internalGreedyChildStart_mono d (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at this; omega

/-- The adjacency relation for `internalGreedyTree d`. -/
def internalGreedyAdj (d : List ℕ) (a b : Fin (greedyTreeOrder d)) : Prop :=
  if d = [] then a ≠ b
  else if ∀ x ∈ d, 2 ≤ x then
    (a.val < d.length ∧ internalGreedyChildStart d a.val ≤ b.val ∧
      b.val < internalGreedyChildStart d (a.val + 1)) ∨
    (b.val < d.length ∧ internalGreedyChildStart d b.val ≤ a.val ∧
      a.val < internalGreedyChildStart d (b.val + 1))
  else False

/-- Decidability of the greedy-tree adjacency relation. -/
instance instDecidableInternalGreedyAdj (d : List ℕ) (a b : Fin (greedyTreeOrder d)) :
    Decidable (internalGreedyAdj d a b) := by unfold internalGreedyAdj; infer_instance

/-- The canonical BFS-ordered greedy tree on `Fin (greedyTreeOrder d)` realizing internal degree
list `d`. For `d = []` this is `K_2` (`⊤` on `Fin 2`). -/
def internalGreedyTree (d : List ℕ) : SimpleGraph (Fin (greedyTreeOrder d)) where
  Adj := internalGreedyAdj d
  symm := ⟨fun a b h ↦ by unfold internalGreedyAdj at h ⊢; split_ifs at h ⊢ <;> exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    unfold internalGreedyAdj at h; split_ifs at h with hnil hge
    · exact h rfl
    · rcases h with ⟨ha, h1, _⟩ | ⟨ha, h1, _⟩ <;>
        exact (Nat.not_lt.mpr h1) (lt_internalGreedyChildStart hge ha.le)⟩

/-- Definitional unfolding of `(internalGreedyTree d).Adj`. -/
theorem internalGreedyTree_def (d : List ℕ) (a b : Fin (greedyTreeOrder d)) :
    (internalGreedyTree d).Adj a b ↔
      if d = [] then a ≠ b
      else if ∀ x ∈ d, 2 ≤ x then
        (a.val < d.length ∧ internalGreedyChildStart d a.val ≤ b.val ∧
          b.val < internalGreedyChildStart d (a.val + 1)) ∨
        (b.val < d.length ∧ internalGreedyChildStart d b.val ≤ a.val ∧
          a.val < internalGreedyChildStart d (b.val + 1))
      else False := Iff.rfl

/-- Decidability of adjacency in `internalGreedyTree d`. -/
instance instDecidableRelInternalGreedyTreeAdj (d : List ℕ) :
    DecidableRel (internalGreedyTree d).Adj :=
  fun a b ↦ instDecidableInternalGreedyAdj d a b

/-- On the empty internal degree list, `internalGreedyTree []` is `K_2`. -/
@[simp] theorem internalGreedyTree_nil_adj (a b : Fin (greedyTreeOrder [])) :
    (internalGreedyTree []).Adj a b ↔ a ≠ b := by simp [internalGreedyTree_def]

/-- Adjacency characterization for `internalGreedyTree d` when `d` is nonempty with entries
`≥ 2`. -/
theorem internalGreedyTree_adj_iff {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    (a b : Fin (greedyTreeOrder d)) :
    (internalGreedyTree d).Adj a b ↔
      (a.val < d.length ∧ internalGreedyChildStart d a.val ≤ b.val ∧
        b.val < internalGreedyChildStart d (a.val + 1)) ∨
      (b.val < d.length ∧ internalGreedyChildStart d b.val ≤ a.val ∧
        a.val < internalGreedyChildStart d (b.val + 1)) := by
  rw [internalGreedyTree_def]; split_ifs with h1
  · exact (hdne h1).elim
  · rfl

/-- Slice membership implies adjacency in `internalGreedyTree d`. -/
theorem internalGreedyTree_adj_of_slice {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    {i : ℕ} (hi : i < d.length) {k : ℕ}
    (hk1 : internalGreedyChildStart d i ≤ k) (hk2 : k < internalGreedyChildStart d (i + 1))
    (hi_lt : i < greedyTreeOrder d) (hk_lt : k < greedyTreeOrder d) :
    (internalGreedyTree d).Adj ⟨i, hi_lt⟩ ⟨k, hk_lt⟩ :=
  (internalGreedyTree_adj_iff hdne hd _ _).mpr (Or.inl ⟨hi, hk1, hk2⟩)

/-- Every non-root vertex `k` is adjacent to `internalGreedyParent d k` in
`internalGreedyTree d`. -/
theorem internalGreedyTree_adj_parent {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    {k : Fin (greedyTreeOrder d)} (hk : 0 < k.val) :
    (internalGreedyTree d).Adj ⟨internalGreedyParent d k.val,
      (internalGreedyParent_lt_self hdne hd hk k.isLt).trans k.isLt⟩ k := by
  obtain ⟨hp1, hp2, hp3⟩ := internalGreedyParent_spec hdne hd hk k.isLt
  exact (internalGreedyTree_adj_iff hdne hd _ _).mpr (Or.inl ⟨hp1, hp2, hp3⟩)

/-- Parent characterization of adjacency in `internalGreedyTree d`. -/
theorem internalGreedyTree_adj_iff_parent {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    (a b : Fin (greedyTreeOrder d)) :
    (internalGreedyTree d).Adj a b ↔
      (0 < b.val ∧ a.val = internalGreedyParent d b.val) ∨
      (0 < a.val ∧ b.val = internalGreedyParent d a.val) := by
  rw [internalGreedyTree_adj_iff hdne hd]; constructor
  · rintro (⟨ha, hb1, hb2⟩ | ⟨hb, ha1, ha2⟩)
    · have hb_pos : 0 < b.val :=
        (internalGreedyChildStart_mono d (Nat.zero_le a.val)).trans hb1 |>.trans_eq'
          (internalGreedyChildStart_zero d).symm
      exact Or.inl ⟨hb_pos, (internalGreedyParent_eq_of_mem_slice ha hb1 hb2).symm⟩
    · have ha_pos : 0 < a.val :=
        (internalGreedyChildStart_mono d (Nat.zero_le b.val)).trans ha1 |>.trans_eq'
          (internalGreedyChildStart_zero d).symm
      exact Or.inr ⟨ha_pos, (internalGreedyParent_eq_of_mem_slice hb ha1 ha2).symm⟩
  · rintro (⟨hb_pos, ha_eq⟩ | ⟨ha_pos, hb_eq⟩)
    · obtain ⟨hp1, hp2, hp3⟩ := internalGreedyParent_spec hdne hd hb_pos b.isLt
      rw [ha_eq]; exact Or.inl ⟨hp1, hp2, hp3⟩
    · obtain ⟨hp1, hp2, hp3⟩ := internalGreedyParent_spec hdne hd ha_pos a.isLt
      rw [hb_eq]; exact Or.inr ⟨hp1, hp2, hp3⟩

/-- `internalGreedyTree d` is a finite tree whenever all entries of `d` are at least `2`. -/
theorem isTree_internalGreedyTree {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) :
    (internalGreedyTree d).IsTree := by
  rw [isTree_iff_connected_and_card]
  by_cases hdne : d = []
  · subst hdne
    have heq : internalGreedyTree ([] : List ℕ) = (⊤ : SimpleGraph (Fin (greedyTreeOrder []))) := by
      ext a b; simp [internalGreedyTree_nil_adj]; rfl
    rw [heq]; have : Nonempty (Fin (greedyTreeOrder [])) := ⟨⟨0, by decide⟩⟩
    refine ⟨connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two]; decide
  · have hn_pos : 0 < greedyTreeOrder d := lt_of_lt_of_le (by omega) (two_le_greedyTreeOrder d)
    have hreach : ∀ k : ℕ, ∀ hk : k < greedyTreeOrder d,
        (internalGreedyTree d).Reachable ⟨0, hn_pos⟩ ⟨k, hk⟩ := fun k ↦ by
      induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Reachable.rfl
      · have hp_lt := internalGreedyParent_lt_self hdne hd hk_pos hk
        exact (ih _ hp_lt (hp_lt.trans hk)).trans
          (internalGreedyTree_adj_parent hdne hd (k := ⟨k, hk⟩) hk_pos).reachable
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ (hreach a.val a.isLt).symm.trans (hreach b.val b.isLt),
      ⟨⟨0, hn_pos⟩⟩⟩, ?_⟩
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
    let childSet : Finset (Fin (greedyTreeOrder d)) := Finset.univ.filter fun k ↦ 0 < k.val
    have hchild_card : childSet.card = greedyTreeOrder d - 1 := by
      have hcomp : Finset.univ \ childSet = {⟨0, hn_pos⟩} := by ext k; simp [childSet, Fin.ext_iff]
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ childSet)
      rw [hcomp, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hs
      have := two_le_greedyTreeOrder d; omega
    have hedge_eq : (internalGreedyTree d).edgeFinset.card = childSet.card := by
      refine (Finset.card_bij
        (fun k hk ↦ s(⟨internalGreedyParent d k.val,
          (internalGreedyParent_lt_self hdne hd
              (Finset.mem_filter.mp hk).2 k.isLt).trans k.isLt⟩, k))
        (fun k hk ↦ (internalGreedyTree d).mem_edgeFinset.mpr (by
          change (internalGreedyTree d).Adj _ _
          exact internalGreedyTree_adj_parent hdne hd (Finset.mem_filter.mp hk).2))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
      · have hp1 := internalGreedyParent_lt_self hdne hd (Finset.mem_filter.mp hk₁).2 k₁.isLt
        have hp2 := internalGreedyParent_lt_self hdne hd (Finset.mem_filter.mp hk₂).2 k₂.isLt
        rcases Sym2.eq_iff.mp heq with ⟨_, hk⟩ | ⟨h1, h2⟩
        · exact hk
        · have hlt1 : internalGreedyParent d k₁.val = k₂.val := congrArg Fin.val h1
          have hlt2 : k₁.val = internalGreedyParent d k₂.val := congrArg Fin.val h2
          omega
      · induction e using Sym2.ind with | _ a b =>
        have hab := (internalGreedyTree_adj_iff_parent hdne hd a b).mp
          ((internalGreedyTree d).mem_edgeFinset.mp he)
        rcases hab with ⟨hb_pos, ha_eq⟩ | ⟨ha_pos, hb_eq⟩
        · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_pos⟩, by simp [Fin.ext_iff, ha_eq]⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos⟩, by simp [Fin.ext_iff, hb_eq]⟩
    have := two_le_greedyTreeOrder d; omega

private lemma card_filter_Ico_fin {n a b : ℕ} (ha : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < b).card = b - a := by
  have _ := ha
  exact (Finset.card_bij (fun k _ ↦ k.val)
    (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2.trans_le hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)).trans
    (Nat.card_Ico a b)

/-- Every internal index `i < d.length` in `internalGreedyTree d` has exact degree `d[i]`. -/
theorem degree_internalGreedyTree_lt {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) {i : ℕ} (hi : i < d.length)
    (hi_lt : i < greedyTreeOrder d) : (internalGreedyTree d).degree ⟨i, hi_lt⟩ = d[i] := by
  have hdne : d ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
  have hdi : 2 ≤ d[i] := hd _ (List.getElem_mem hi)
  have hsucc_le : internalGreedyChildStart d (i + 1) ≤ greedyTreeOrder d := by
    rw [← internalGreedyChildStart_length hdne hd]; exact internalGreedyChildStart_mono d hi
  have hle_succ : internalGreedyChildStart d i ≤ internalGreedyChildStart d (i + 1) :=
    (internalGreedyChildStart_lt_succ hd hi).le
  rw [← (internalGreedyTree d).card_neighborFinset_eq_degree]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hnf : (internalGreedyTree d).neighborFinset ⟨0, hi_lt⟩ =
        Finset.univ.filter fun b : Fin (greedyTreeOrder d) ↦
          internalGreedyChildStart d 0 ≤ b.val ∧ b.val < internalGreedyChildStart d 1 := by
      ext b; rw [mem_neighborFinset, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
        internalGreedyTree_adj_iff hdne hd]
      constructor
      · rintro (⟨_, hb1, hb2⟩ | ⟨_, ha1, _⟩)
        · exact ⟨hb1, hb2⟩
        · have h1 := (internalGreedyChildStart_mono d (Nat.zero_le b.val)).trans ha1
          rw [internalGreedyChildStart_zero] at h1; dsimp at h1; omega
      · exact fun hb ↦ Or.inl ⟨hi, hb.1, hb.2⟩
    rw [hnf, card_filter_Ico_fin hle_succ hsucc_le, internalGreedyChildStart_succ]
    dsimp [internalGreedyChildCount]; split_ifs; omega
  · have hi_pos_fin : 0 < (⟨i, hi_lt⟩ : Fin (greedyTreeOrder d)).val := hi_pos
    obtain ⟨hp1, hp2, hp3⟩ := internalGreedyParent_spec hdne hd hi_pos_fin hi_lt
    let p : Fin (greedyTreeOrder d) :=
      ⟨internalGreedyParent d i,
        (internalGreedyParent_lt_self hdne hd hi_pos_fin hi_lt).trans hi_lt⟩
    let children := Finset.univ.filter fun b : Fin (greedyTreeOrder d) ↦
      internalGreedyChildStart d i ≤ b.val ∧ b.val < internalGreedyChildStart d (i + 1)
    have hp_notMem : p ∉ children := by
      rw [Finset.mem_filter]; rintro ⟨_, h1, _⟩
      have hp_lt := internalGreedyParent_lt_self hdne hd hi_pos_fin hi_lt
      change internalGreedyParent d i < i at hp_lt
      change internalGreedyChildStart d i ≤ internalGreedyParent d i at h1
      have := lt_internalGreedyChildStart hd hi.le; omega
    have hnf : (internalGreedyTree d).neighborFinset ⟨i, hi_lt⟩ = insert p children := by
      ext b; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_filter,
        and_iff_right (Finset.mem_univ _), internalGreedyTree_adj_iff hdne hd]
      constructor
      · rintro (⟨_, hb1, hb2⟩ | ⟨hb, ha1, ha2⟩)
        · exact Or.inr ⟨hb1, hb2⟩
        · exact Or.inl (Fin.ext (internalGreedyParent_eq_of_mem_slice hb ha1 ha2).symm)
      · rintro (rfl | ⟨hb1, hb2⟩)
        · exact Or.inr ⟨hp1, hp2, hp3⟩
        · exact Or.inl ⟨hi, hb1, hb2⟩
    have hcnt : internalGreedyChildCount d i = d[i] - 1 := by
      dsimp [internalGreedyChildCount]; split_ifs with h0
      · exact (hi_pos.ne' h0).elim
      · rfl
    rw [hnf, Finset.card_insert_of_notMem hp_notMem, card_filter_Ico_fin hle_succ hsucc_le,
      internalGreedyChildStart_succ, hcnt, Nat.add_sub_cancel_left]; omega

/-- Every vertex `k ≥ d.length` in `internalGreedyTree d` is a leaf of degree `1`. -/
theorem degree_internalGreedyTree_ge {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) {k : ℕ}
    (hk1 : d.length ≤ k) (hk2 : k < greedyTreeOrder d) :
    (internalGreedyTree d).degree ⟨k, hk2⟩ = 1 := by
  by_cases hdne : d = []
  · subst hdne
    have h0 : (internalGreedyTree []).degree ⟨0, by decide⟩ = 1 := by decide
    have h1 : (internalGreedyTree []).degree ⟨1, by decide⟩ = 1 := by decide
    have h2 : greedyTreeOrder [] = 2 := rfl
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | _
    · obtain rfl : k = 0 := by omega
      exact h0
    · exact h1
    · omega
  · have hk_pos : 0 < k := lt_of_lt_of_le (List.length_pos_iff.mpr hdne) hk1
    obtain ⟨hp1, hp2, hp3⟩ := internalGreedyParent_spec hdne hd hk_pos hk2
    let p : Fin (greedyTreeOrder d) :=
      ⟨internalGreedyParent d k, (internalGreedyParent_lt_self hdne hd hk_pos hk2).trans hk2⟩
    rw [← (internalGreedyTree d).card_neighborFinset_eq_degree]
    have hnf : (internalGreedyTree d).neighborFinset ⟨k, hk2⟩ = {p} := by
      ext b; rw [mem_neighborFinset, Finset.mem_singleton, internalGreedyTree_adj_iff hdne hd]
      constructor
      · rintro (⟨hk', _, _⟩ | ⟨hb, ha1, ha2⟩)
        · dsimp at hk'; omega
        · exact Fin.ext (internalGreedyParent_eq_of_mem_slice hb ha1 ha2).symm
      · rintro rfl; exact Or.inr ⟨hp1, hp2, hp3⟩
    rw [hnf, Finset.card_singleton]

/-- The internal degree multiset of `internalGreedyTree d` is `Multiset.ofList d`. -/
theorem internalDegreeMultiset_internalGreedyTree {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) :
    (internalGreedyTree d).internalDegreeMultiset = Multiset.ofList d := by
  by_cases hdne : d = []
  · subst hdne
    rw [internalDegreeMultiset_def, show (↑([] : List ℕ) : Multiset ℕ) = 0 from rfl,
      Multiset.eq_zero_iff_forall_notMem]
    rintro x hx; rcases Multiset.mem_map.mp hx with ⟨⟨k, hk⟩, hv, _⟩
    have hv2 := (Multiset.mem_filter.mp hv).2
    have h0 : (internalGreedyTree []).degree ⟨0, by decide⟩ = 1 := by decide
    have h1 : (internalGreedyTree []).degree ⟨1, by decide⟩ = 1 := by decide
    have hk_cases : k = 0 ∨ k = 1 := by simp [greedyTreeOrder_nil] at hk; omega
    rcases hk_cases with rfl | rfl <;> [rw [h0] at hv2; rw [h1] at hv2] <;> omega
  · have hlen_le : d.length ≤ greedyTreeOrder d := by
      rw [← internalGreedyChildStart_length hdne hd]
      exact (lt_internalGreedyChildStart hd le_rfl).le
    have hfilt :
        Finset.univ.filter (fun v : Fin (greedyTreeOrder d) ↦ 2 ≤ (internalGreedyTree d).degree v) =
          Finset.univ.filter fun v : Fin (greedyTreeOrder d) ↦ v.val < d.length := by
      ext ⟨k, hk⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : k < d.length
      · rw [degree_internalGreedyTree_lt hd hv hk]
        exact ⟨fun _ ↦ hv, fun _ ↦ hd _ (List.getElem_mem hv)⟩
      · have hdeg := degree_internalGreedyTree_ge hd (Nat.le_of_not_lt hv) hk; omega
    rw [internalDegreeMultiset_def]
    change ((Finset.univ.filter fun v ↦ 2 ≤ (internalGreedyTree d).degree v).val.map
      (fun v ↦ (internalGreedyTree d).degree v)) = Multiset.ofList d
    rw [hfilt]
    let f : Fin d.length ↪ Fin (greedyTreeOrder d) :=
      ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hlen_le⟩, fun _ _ h ↦ Fin.ext
          (by simpa using congrArg Fin.val h)⟩
    have hmap : (Finset.univ : Finset (Fin d.length)).map f =
        Finset.univ.filter fun v : Fin (greedyTreeOrder d) ↦ v.val < d.length := by
      ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
    rw [← hmap, Finset.map_val, Multiset.map_map]
    have hdeg : Multiset.map ((fun v ↦ (internalGreedyTree d).degree v) ∘ f) Finset.univ.val =
        (Finset.univ : Finset (Fin d.length)).val.map (fun i ↦ d[i.val]) :=
      Multiset.map_congr rfl fun i _ ↦ degree_internalGreedyTree_lt hd i.isLt
          (i.isLt.trans_le hlen_le)
    rw [hdeg, Fin.univ_val_map, List.ofFn_getElem]

/-- In `internalGreedyTree d`, if `d` is sorted non-increasingly then vertex degrees are antitone on
internal indices `i ≤ j < d.length`. -/
theorem internalGreedyTree_degree_antitone {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x)
    (hsort : d.Pairwise (· ≥ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < d.length)
    (hi_lt : i < greedyTreeOrder d) (hj_lt : j < greedyTreeOrder d) :
    (internalGreedyTree d).degree ⟨j, hj_lt⟩ ≤ (internalGreedyTree d).degree ⟨i, hi_lt⟩ := by
  have hi : i < d.length := hij.trans_lt hj
  rw [degree_internalGreedyTree_lt hd hi hi_lt, degree_internalGreedyTree_lt hd hj hj_lt]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt

/-- A simple graph `T` is a **greedy tree** for `d : List ℕ` if it is isomorphic to
`internalGreedyTree d`. -/
def IsGreedyTree {V : Type*} (d : List ℕ) (T : SimpleGraph V) : Prop :=
  Nonempty (T ≃g internalGreedyTree d)

/-- Definitional unfolding of `SimpleGraph.IsGreedyTree`. -/
theorem isGreedyTree_def {V : Type*} (d : List ℕ) (T : SimpleGraph V) :
    IsGreedyTree d T ↔ Nonempty (T ≃g internalGreedyTree d) := Iff.rfl

/-- `internalGreedyTree d` is itself a greedy tree for `d`. -/
theorem isGreedyTree_internalGreedyTree (d : List ℕ) : IsGreedyTree d (internalGreedyTree d) :=
  ⟨Iso.refl⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsGreedyTree`. -/
theorem Iso.isGreedyTree_iff {V W : Type*} {d : List ℕ} {T₁ : SimpleGraph V}
    {T₂ : SimpleGraph W} (e : T₁ ≃g T₂) : IsGreedyTree d T₁ ↔ IsGreedyTree d T₂ :=
  ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Every greedy tree for `d` with entries `≥ 2` is a tree. -/
theorem IsGreedyTree.isTree {V : Type*} {d : List ℕ} {T : SimpleGraph V}
    (hd : ∀ x ∈ d, 2 ≤ x) (h : IsGreedyTree d T) : T.IsTree :=
  let ⟨e⟩ := h; e.isTree_iff.mpr (isTree_internalGreedyTree hd)

/-- Every greedy tree for `d` has vertex count `greedyTreeOrder d`. -/
theorem IsGreedyTree.card_eq {V : Type*} [Fintype V] {d : List ℕ} {T : SimpleGraph V}
    (h : IsGreedyTree d T) : Fintype.card V = greedyTreeOrder d := by
  let ⟨e⟩ := h; simpa using Fintype.card_congr e.toEquiv

/-- Every greedy tree for `d` (`∀ x ∈ d, 2 ≤ x`) has internal degree multiset
`Multiset.ofList d`. -/
theorem IsGreedyTree.internalDegreeMultiset_eq {V : Type*} [Fintype V] {d : List ℕ}
    {T : SimpleGraph V} [DecidableRel T.Adj] (hd : ∀ x ∈ d, 2 ≤ x) (h : IsGreedyTree d T) :
    T.internalDegreeMultiset = Multiset.ofList d :=
  let ⟨e⟩ := h; e.internalDegreeMultiset_eq.trans (internalDegreeMultiset_internalGreedyTree hd)

/-- All greedy trees for `d` have the same `edgeDegreeSum` for any symmetric kernel `f`. -/
theorem IsGreedyTree.edgeDegreeSum_eq {V W : Type*} [Fintype V] [Fintype W] {d : List ℕ}
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h₁ : IsGreedyTree d T₁) (h₂ : IsGreedyTree d T₂)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    T₁.edgeDegreeSum f hf = T₂.edgeDegreeSum f hf :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; Iso.edgeDegreeSum_eq (e₁.trans e₂.symm : T₁ ≃g T₂) f hf

/-- All greedy trees for `d` have identical edge-degree counts. -/
theorem IsGreedyTree.edgeDegreeCount_eq {V W : Type*} [Fintype V] [Fintype W] {d : List ℕ}
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h₁ : IsGreedyTree d T₁) (h₂ : IsGreedyTree d T₂) (a b : ℕ) :
    PaperLib.SimpleGraph.edgeDegreeCount T₁ a b = PaperLib.SimpleGraph.edgeDegreeCount T₂ a b :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂
  PaperLib.SimpleGraph.Iso.edgeDegreeCount_eq (e₁.trans e₂.symm : T₁ ≃g T₂) a b

/-- **BFS-slice characterization of greedy trees**: any tree `T` equipped with a vertex
bijection `e : Fin (greedyTreeOrder d) ≃ V` that maps every parent-child edge `[childStart i,
childStart (i + 1))` of `internalGreedyTree d` to an edge of `T` satisfies `IsGreedyTree d T`. -/
theorem isGreedyTree_of_slice_adj {V : Type*} {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x)
    {T : SimpleGraph V} (hT : T.IsTree) (e : Fin (greedyTreeOrder d) ≃ V)
    (hadj : ∀ (i : ℕ), i < d.length → ∀ (k : ℕ),
      internalGreedyChildStart d i ≤ k → k < internalGreedyChildStart d (i + 1) →
      ∀ (hi_lt : i < greedyTreeOrder d) (hk_lt : k < greedyTreeOrder d),
        T.Adj (e ⟨i, hi_lt⟩) (e ⟨k, hk_lt⟩)) :
    IsGreedyTree d T := by
  let : Fintype V := Fintype.ofEquiv _ e
  refine ⟨((isTree_internalGreedyTree hd).isoOfMapAdj hT e fun a b hab ↦ ?_).symm⟩
  by_cases hdne : d = []
  · subst hdne; rw [internalGreedyTree_nil_adj] at hab
    obtain ⟨e'⟩ := hT.nonempty_iso_top_fin_two ((Fintype.card_congr e).symm.trans (by decide))
    exact e'.map_rel_iff.mp (e'.injective.ne (e.injective.ne hab))
  · rw [internalGreedyTree_adj_iff hdne hd] at hab
    rcases hab with ⟨ha, hb1, hb2⟩ | ⟨hb, ha1, ha2⟩
    · exact hadj a.val ha b.val hb1 hb2 a.isLt b.isLt
    · exact (hadj b.val hb a.val ha1 ha2 b.isLt a.isLt).symm

end GreedyTree

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The complete graph `K_2` is a greedy tree for `[]`. -/
theorem isGreedyTree_top_fin_two : IsGreedyTree [] (⊤ : SimpleGraph (Fin 2)) :=
  ⟨⟨finCongr greedyTreeOrder_nil.symm, fun {a b} ↦ by
    rw [internalGreedyTree_nil_adj]
    exact (finCongr greedyTreeOrder_nil.symm).injective.ne_iff.symm⟩⟩

/-- The 3-leaf star `clawGraph 3` is a greedy tree for `[3]`. -/
theorem isGreedyTree_clawGraph_three : IsGreedyTree [3] (clawGraph 3) := by
  let e : Fin (greedyTreeOrder [3]) ≃ Option (Fin 3) :=
    { toFun := fun ⟨i, _⟩ ↦ match i with | 0 => none | 1 => some 0 | 2 => some 1 | _ => some 2
      invFun := fun | none => ⟨0, by decide⟩ | some 0 => ⟨1, by decide⟩
                    | some 1 => ⟨2, by decide⟩ | some 2 => ⟨3, by decide⟩
      left_inv := by decide, right_inv := by decide }
  refine isGreedyTree_of_slice_adj (by simp) (isTree_clawGraph 3) e
    fun i hi k hk1 hk2 hi_lt hk_lt ↦ ?_
  have : i = 0 := by simp at hi; omega
  subst this
  have h1 : internalGreedyChildStart [3] 0 = 1 := rfl
  have h2 : internalGreedyChildStart [3] (0 + 1) = 4 := by decide
  have hk_range : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_range with rfl | rfl | rfl
  · exact (by decide : (clawGraph 3).Adj none (some 0))
  · exact (by decide : (clawGraph 3).Adj none (some 1))
  · exact (by decide : (clawGraph 3).Adj none (some 2))

/-- The 6-vertex quartet tree `quartetTree` is a greedy tree for `[3, 3]`. -/
theorem isGreedyTree_quartetTree : IsGreedyTree [3, 3] quartetTree := by
  let e : Fin (greedyTreeOrder [3, 3]) ≃ Fin 6 :=
    { toFun := fun ⟨i, _⟩ ↦ match i with
        | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
      invFun := fun i ↦ match i with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
        | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩
      left_inv := by decide, right_inv := by decide }
  refine isGreedyTree_of_slice_adj (by simp) isTree_quartetTree e
    fun i hi k hk1 hk2 hi_lt hk_lt ↦ ?_
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl
  · have h1 : internalGreedyChildStart [3, 3] 0 = 1 := rfl
    have h2 : internalGreedyChildStart [3, 3] (0 + 1) = 4 := by decide
    have hk_range : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_range with rfl | rfl | rfl
    · exact (by decide : quartetTree.Adj 0 1)
    · exact (by decide : quartetTree.Adj 0 2)
    · exact (by decide : quartetTree.Adj 0 3)
  · have h1 : internalGreedyChildStart [3, 3] 1 = 4 := by decide
    have h2 : internalGreedyChildStart [3, 3] (1 + 1) = 6 := by decide
    have hk_range : k = 4 ∨ k = 5 := by omega
    rcases hk_range with rfl | rfl
    · exact (by decide : quartetTree.Adj 1 4)
    · exact (by decide : quartetTree.Adj 1 5)

end Witnesses

end SimpleGraph
