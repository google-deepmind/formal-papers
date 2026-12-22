/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.WeightedSpectrum.Weights
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# Atom-Bond Connectivity Index

Unified (under standard Lean axioms) theory of the **atom-bond connectivity index** ($ABC$ index,
Estrada, Torres, Rodríguez, and Gutman 1998) on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Definition and bridges**: `SimpleGraph.abcIndex`,
   $$ABC(G) = \sum_{\{u, v\} \in E(G)} \sqrt{\frac{d_u + d_v - 2}{d_u d_v}},$$
   definitional expansion (`SimpleGraph.abcIndex_def`), unordered edge-finset expansion
   (`SimpleGraph.abcIndex_eq_sum_edgeFinset`), and bridge to `SimpleGraph.degreeTopologicalIndex`
   (`SimpleGraph.abcIndex_eq_degreeTopologicalIndex`).
2. **Basic bounds, invariance, and disjoint unions**: vanishing on `⊥` (`SimpleGraph.abcIndex_bot`)
   and subsingleton vertex types (`SimpleGraph.abcIndex_eq_zero_of_subsingleton`), nonnegativity
   (`SimpleGraph.abcIndex_nonneg`), strict positivity on nonempty graphs with $d_u + d_v > 2$ on
   every edge (`SimpleGraph.abcIndex_pos`), edge-count and quadratic vertex-count upper bounds
   (`SimpleGraph.abcIndex_le_card_edgeFinset`, `SimpleGraph.abcIndex_lt_card_edgeFinset`,
   `SimpleGraph.abcIndex_le_card_sq`), isomorphism invariance (`SimpleGraph.Iso.abcIndex_eq`), and
   additivity under disjoint union (`SimpleGraph.abcIndex_sum`).
3. **Regular, complete, cycle, star, and path evaluations**: closed-form formulas for `d`-regular
   graphs (`SimpleGraph.IsRegularOfDegree.abcIndex_eq`,
   `SimpleGraph.IsRegularOfDegree.abcIndex_eq_of_pos`,
   `SimpleGraph.IsRegular.abcIndex_eq_minDegree`),
   complete graphs `⊤` (`SimpleGraph.abcIndex_top`, `SimpleGraph.abcIndex_top_of_two_le`), cycle
   graphs (`SimpleGraph.abcIndex_cycleGraph`), star graphs (`SimpleGraph.abcIndex_starGraph`,
   `SimpleGraph.abcIndex_starGraph_of_two_le`), and path graphs across all cases
   (`SimpleGraph.abcIndex_pathGraph_zero`, `SimpleGraph.abcIndex_pathGraph_one`,
   `SimpleGraph.abcIndex_pathGraph_two`, `SimpleGraph.abcIndex_pathGraph`,
   `SimpleGraph.abcIndex_pathGraph_of_ne_two`), plus concrete `Fin 4` witnesses
   (`SimpleGraph.abcIndex_starGraph_fin_four`, `SimpleGraph.abcIndex_pathGraph_four`).

## References

* Waqar Ali, Mohamad Nazri Bin Husin, Muhammad Faisal Nadeem, *Extremal Values of the Atom-Bond
  Connectivity Index for Trees with Given Roman Domination Numbers*, arXiv:2411.11850 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Definition, Bridges, and Basic Properties -/

section DefAndBasic

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The **atom-bond connectivity index** ($ABC$ index, Estrada–Torres–Rodríguez–Gutman 1998)
$$ABC(G) = \sum_{\{u, v\} \in E(G)} \sqrt{\frac{d_u + d_v - 2}{d_u d_v}}.$$ -/
@[expose] noncomputable def abcIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ abcWeight x y) (fun x y ↦ abcWeight_comm x y)

/-- Definitional expansion of `SimpleGraph.abcIndex` via `SimpleGraph.edgeDegreeSum`. -/
theorem abcIndex_def :
    G.abcIndex =
      G.edgeDegreeSum (fun x y ↦ abcWeight x y) (fun x y ↦ abcWeight_comm x y) := rfl

/-- Unordered edge-finset expansion of `SimpleGraph.abcIndex`. -/
theorem abcIndex_eq_sum_edgeFinset :
    G.abcIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ abcWeight (G.degree u) (G.degree v),
          fun _ _ ↦ abcWeight_comm _ _⟩ e := rfl

/-- Bridge expressing `SimpleGraph.abcIndex` via `SimpleGraph.degreeTopologicalIndex`. -/
theorem abcIndex_eq_degreeTopologicalIndex :
    G.abcIndex = G.degreeTopologicalIndex abcWeight := by
  rw [abcIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum abcWeight abcWeight_comm]

/-- On any subsingleton vertex type, `G.abcIndex = 0`. -/
theorem abcIndex_eq_zero_of_subsingleton [Subsingleton V] : G.abcIndex = 0 := by
  rw [abcIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- The atom-bond connectivity index of any finite simple graph is nonnegative. -/
theorem abcIndex_nonneg : 0 ≤ G.abcIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ abcWeight_nonneg _ _

private lemma one_le_degree_of_adj_abc {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Every nonempty finite simple graph with $d_u + d_v > 2$ on every edge (i.e. with no isolated
$K_2$ component) has strictly positive atom-bond connectivity index. -/
theorem abcIndex_pos (hne : G.edgeFinset.Nonempty)
    (hdeg : ∀ u v, G.Adj u v → 2 < G.degree u + G.degree v) : 0 < G.abcIndex :=
  G.edgeDegreeSum_pos _ hne fun u v huv ↦ abcWeight_pos
    (by exact_mod_cast G.one_le_degree_of_adj_abc huv)
    (by exact_mod_cast G.one_le_degree_of_adj_abc huv.symm)
    (by exact_mod_cast hdeg u v huv)

private lemma abcWeight_lt_one_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    abcWeight x y < 1 := by
  rw [abcWeight_def, ← Real.sqrt_one]
  refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by positivity)) ?_
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Edge-count upper bound $ABC(G) \le |E(G)|$. -/
theorem abcIndex_le_card_edgeFinset : G.abcIndex ≤ (#G.edgeFinset : ℝ) := by
  have hle : G.abcIndex ≤ G.edgeDegreeSum (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) :=
    G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦
      (abcWeight_lt_one_of_one_le
        (by exact_mod_cast G.one_le_degree_of_adj_abc huv)
        (by exact_mod_cast G.one_le_degree_of_adj_abc huv.symm)).le
  simpa using hle

/-- Strict edge-count upper bound $ABC(G) < |E(G)|$ whenever $E(G) \neq \emptyset$. -/
theorem abcIndex_lt_card_edgeFinset (hne : G.edgeFinset.Nonempty) :
    G.abcIndex < (#G.edgeFinset : ℝ) := by
  rw [abcIndex_eq_sum_edgeFinset, ← mul_one (#G.edgeFinset : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_lt_sum_of_nonempty hne fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    exact abcWeight_lt_one_of_one_le
      (by exact_mod_cast G.one_le_degree_of_adj_abc huv)
      (by exact_mod_cast G.one_le_degree_of_adj_abc huv.symm)

/-- Unconditional quadratic vertex-count upper bound $ABC(G) \le |V|^2$. -/
theorem abcIndex_le_card_sq : G.abcIndex ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h2 : (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hcard : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast (G.card_edgeFinset_le_card_choose_two.trans h2).trans_eq (sq _).symm
  exact G.abcIndex_le_card_edgeFinset.trans hcard

end DefAndBasic

/-- The atom-bond connectivity index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =]
theorem abcIndex_bot {V : Type*} [Fintype V] : (⊥ : SimpleGraph V).abcIndex = 0 :=
  edgeDegreeSum_bot _ _

/-! ### 2. Isomorphism Invariance, Disjoint Unions, and Regular/Complete/Cycle Graphs -/

section InvarianceSumAndRegular

private lemma neighborFinset_sum_inl {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (v : V) :
    (G ⊕g H).neighborFinset (.inl v) = (G.neighborFinset v).map Function.Embedding.inl := by
  ext x; cases x <;> simp

private lemma neighborFinset_sum_inr {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    (G ⊕g H).neighborFinset (.inr w) = (H.neighborFinset w).map Function.Embedding.inr := by
  ext x; cases x <;> simp

private lemma degree_sum_inl {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (v : V) :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sum_inl, Finset.card_map,
    card_neighborFinset_eq_degree]

private lemma degree_sum_inr {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sum_inr, Finset.card_map,
    card_neighborFinset_eq_degree]

private def sym2MapInlEmb (V W : Type*) : Sym2 V ↪ Sym2 (V ⊕ W) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

private def sym2MapInrEmb (V W : Type*) : Sym2 W ↪ Sym2 (V ⊕ W) :=
  ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩

private lemma disjoint_map_edgeFinset_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Disjoint (G.edgeFinset.map (sym2MapInlEmb V W)) (H.edgeFinset.map (sym2MapInrEmb V W)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_map.mp he1 with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp he2 with ⟨b, _, hab⟩
  induction a using Sym2.ind with
  | _ u₁ u₂ =>
    induction b using Sym2.ind with
    | _ w₁ w₂ =>
      simp only [sym2MapInlEmb, sym2MapInrEmb, Function.Embedding.coeFn_mk, Sym2.map_mk,
        Sym2.eq_iff, reduceCtorEq, and_false, or_self] at hab

/-- Graph isomorphisms preserve `SimpleGraph.abcIndex`. -/
theorem Iso.abcIndex_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.abcIndex = H.abcIndex :=
  e.edgeDegreeSum_eq _ _

/-- The atom-bond connectivity index is additive under disjoint union of finite simple graphs:
$ABC(G \oplus H) = ABC(G) + ABC(H)$. -/
theorem abcIndex_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).abcIndex = G.abcIndex + H.abcIndex := by
  classical
  have hedge :
      (G ⊕g H).edgeFinset =
        G.edgeFinset.map (sym2MapInlEmb V W) ∪ H.edgeFinset.map (sym2MapInrEmb V W) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      cases x <;> cases y
      · simp only [mem_edgeFinset, mem_edgeSet, sum_adj_inl, Finset.mem_union, Finset.mem_map,
          sym2MapInlEmb, sym2MapInrEmb, Function.Embedding.coeFn_mk]
        refine ⟨fun h ↦ Or.inl ⟨s(_, _), h, rfl⟩, ?_⟩
        rintro (⟨a, ha, haeq⟩ | ⟨b, _, hbeq⟩)
        · induction a using Sym2.ind with
          | _ u₁ u₂ =>
            simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at haeq
            rcases haeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ha
            · exact ha.symm
        · induction b using Sym2.ind with
          | _ w₁ w₂ => simp at hbeq
      · simp only [mem_edgeFinset, mem_edgeSet, sum_adj, Finset.mem_union, Finset.mem_map,
          sym2MapInlEmb, sym2MapInrEmb, Function.Embedding.coeFn_mk, false_iff, not_or,
          not_exists, not_and, ne_eq]
        constructor <;> intro x _ <;> induction x using Sym2.ind <;> simp
      · simp only [mem_edgeFinset, mem_edgeSet, sum_adj, Finset.mem_union, Finset.mem_map,
          sym2MapInlEmb, sym2MapInrEmb, Function.Embedding.coeFn_mk, false_iff, not_or,
          not_exists, not_and, ne_eq]
        constructor <;> intro x _ <;> induction x using Sym2.ind <;> simp
      · simp only [mem_edgeFinset, mem_edgeSet, sum_adj_inr, Finset.mem_union, Finset.mem_map,
          sym2MapInlEmb, sym2MapInrEmb, Function.Embedding.coeFn_mk]
        refine ⟨fun h ↦ Or.inr ⟨s(_, _), h, rfl⟩, ?_⟩
        rintro (⟨a, _, haeq⟩ | ⟨b, hb, hbeq⟩)
        · induction a using Sym2.ind with
          | _ u₁ u₂ => simp at haeq
        · induction b using Sym2.ind with
          | _ w₁ w₂ =>
            simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq] at hbeq
            rcases hbeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hb
            · exact hb.symm
  rw [abcIndex_eq_sum_edgeFinset, hedge,
    Finset.sum_union (disjoint_map_edgeFinset_sum G H), Finset.sum_map, Finset.sum_map,
    abcIndex_eq_sum_edgeFinset, abcIndex_eq_sum_edgeFinset]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp [sym2MapInlEmb, degree_sum_inl]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp [sym2MapInrEmb, degree_sum_inr]

/-- On a `d`-regular finite simple graph, $ABC(G) = |E(G)|\,\phi_{ABC}(d, d)$. -/
theorem IsRegularOfDegree.abcIndex_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.abcIndex = (#G.edgeFinset : ℝ) * abcWeight d d :=
  h.edgeDegreeSum_eq _ _

/-- On a `d`-regular finite simple graph with `0 < d`,
$ABC(G) = |E(G)|\,\frac{\sqrt{2d - 2}}{d}$. -/
theorem IsRegularOfDegree.abcIndex_eq_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (h : G.IsRegularOfDegree d) :
    G.abcIndex = (#G.edgeFinset : ℝ) * (Real.sqrt (2 * (d : ℝ) - 2) / (d : ℝ)) := by
  rw [h.abcIndex_eq, abcWeight_self (Nat.cast_pos.mpr hd)]

/-- On any regular finite simple graph, $ABC(G) = |E(G)|\,\phi_{ABC}(\delta(G), \delta(G))$. -/
theorem IsRegular.abcIndex_eq_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) :
    G.abcIndex = (#G.edgeFinset : ℝ) * abcWeight G.minDegree G.minDegree :=
  h.isRegularOfDegree_minDegree.abcIndex_eq

/-- Exact atom-bond connectivity index of the complete graph `⊤` on `V`. -/
theorem abcIndex_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).abcIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        abcWeight ((Fintype.card V - 1 : ℕ) : ℝ) ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [IsRegularOfDegree.top.abcIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Closed-form atom-bond connectivity index of `⊤` when `2 ≤ Fintype.card V`. -/
theorem abcIndex_top_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).abcIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        (Real.sqrt (2 * ((Fintype.card V - 1 : ℕ) : ℝ) - 2) /
          ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [IsRegularOfDegree.top.abcIndex_eq_of_pos (by omega),
    card_edgeFinset_top_eq_card_choose_two]

private lemma isRegularOfDegree_cycleGraph_abc {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `3 ≤ m`, the atom-bond connectivity index of `cycleGraph m` is $m / \sqrt{2}$. -/
theorem abcIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).abcIndex = (m : ℝ) / Real.sqrt 2 := by
  rw [(isRegularOfDegree_cycleGraph_abc hm).abcIndex_eq_of_pos (by decide),
    card_edgeFinset_cycleGraph hm]
  norm_num [show (2 : ℝ) * 2 - 2 = 2 by norm_num]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  linarith

end InvarianceSumAndRegular

/-! ### 3. Star Graphs -/

section StarGraphs

private def starEdgeEmb {V : Type*} (r : V) : {v : V // v ≠ r} ↪ Sym2 V where
  toFun v := s(r, v.val)
  inj' u v huv := by
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨_, h⟩ | ⟨h, _⟩
    · exact Subtype.ext h
    · exact absurd h.symm v.property

private lemma edgeFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).edgeFinset = Finset.univ.map (starEdgeEmb r) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, starGraph_adj, Finset.mem_map, Finset.mem_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, h⟩
      rcases h with rfl | rfl
      · exact ⟨⟨v, hne.symm⟩, rfl⟩
      · exact ⟨⟨u, hne⟩, Sym2.eq_swap⟩
    · rintro ⟨w, hw⟩
      change s(r, w.val) = s(u, v) at hw
      rw [Sym2.eq_iff] at hw
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w.property.symm, Or.inl rfl⟩
      · exact ⟨w.property, Or.inr rfl⟩

/-- Exact atom-bond connectivity index of the star graph `starGraph r` on a finite vertex type:
$$ABC(S(r)) = (|V| - 1)\sqrt{\frac{|V| - 2}{|V| - 1}}.$$ -/
theorem abcIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).abcIndex =
      ((Fintype.card V - 1 : ℕ) : ℝ) *
        Real.sqrt (((Fintype.card V - 2 : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rcases eq_or_lt_of_le hcard1 with h1 | hgt1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [abcIndex_eq_zero_of_subsingleton, ← h1]
    simp
  · have hcard2 : 2 ≤ Fintype.card V := hgt1
    rw [abcIndex_eq_sum_edgeFinset, edgeFinset_starGraph, Finset.sum_map]
    have hterm :
        ∀ v : {v : V // v ≠ r},
          Sym2.lift ⟨fun x y ↦ abcWeight ((starGraph r).degree x) ((starGraph r).degree y),
            fun _ _ ↦ abcWeight_comm _ _⟩ (starEdgeEmb r v) =
          Real.sqrt (((Fintype.card V - 2 : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) := by
      intro v
      change abcWeight ((starGraph r).degree r) ((starGraph r).degree v.val) = _
      rw [degree_starGraph_center, degree_starGraph_of_ne_center v.property, abcWeight_def]
      congr 2
      · have hsub1 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hsub2 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
          rw [Nat.cast_sub hcard2]; norm_num
        rw [hsub1, hsub2]
        simp
      · simp
    have hcard_sub : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl (· = r)]; simp
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ,
      hcard_sub, nsmul_eq_mul]

/-- Closed-form atom-bond connectivity index of `starGraph r` when `2 ≤ Fintype.card V`:
$$ABC(S(r)) = \sqrt{|V| - 1}\sqrt{|V| - 2}.$$ -/
theorem abcIndex_starGraph_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (r : V) :
    (starGraph r).abcIndex =
      Real.sqrt ((Fintype.card V : ℝ) - 1) * Real.sqrt ((Fintype.card V : ℝ) - 2) := by
  rw [abcIndex_starGraph]
  have hsub1 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hsub2 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub hcard]; norm_num
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hsub1, hsub2, Real.sqrt_div hnonneg]
  have hne : Real.sqrt ((Fintype.card V : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [Real.sq_sqrt hpos.le, mul_comm]

end StarGraphs

/-! ### 4. Path Graphs and Concrete Witnesses on `Fin 4` -/

section PathGraphsAndWitnesses

/-- Boundary evaluation on `pathGraph 0`: $ABC(P_0) = 0$. -/
@[simp]
theorem abcIndex_pathGraph_zero : (pathGraph 0).abcIndex = 0 :=
  abcIndex_eq_zero_of_subsingleton _

/-- Boundary evaluation on `pathGraph 1`: $ABC(P_1) = 0$. -/
@[simp]
theorem abcIndex_pathGraph_one : (pathGraph 1).abcIndex = 0 :=
  abcIndex_eq_zero_of_subsingleton _

private def pathGraphTwoIsoTopAbc : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by simp [pathGraph_two_eq_top]

/-- Boundary evaluation on `pathGraph 2`: $ABC(P_2) = 0$. -/
@[simp]
theorem abcIndex_pathGraph_two : (pathGraph 2).abcIndex = 0 := by
  rw [pathGraphTwoIsoTopAbc.abcIndex_eq, abcIndex_top]
  norm_num

private lemma degree_pathGraph_endpoints_or_interior {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (pathGraph n).degree i = 1 ∨ (pathGraph n).degree i = 2 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs <;> omega

private lemma not_both_degree_one_pathGraph {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hadj : (pathGraph n).Adj u v) :
    ¬((pathGraph n).degree u = 1 ∧ (pathGraph n).degree v = 1) := by
  rw [← leftDegree_add_rightDegree, ← leftDegree_add_rightDegree,
    leftDegree_pathGraph, rightDegree_pathGraph, leftDegree_pathGraph, rightDegree_pathGraph]
  rw [pathGraph_adj] at hadj
  split_ifs <;> omega

private lemma abcWeight_one_two : abcWeight 1 2 = 1 / Real.sqrt 2 := by
  rw [abcWeight_def]
  norm_num [show ((1 : ℝ) + 2 - 2) / (1 * 2) = 1 / 2 by norm_num]

private lemma abcWeight_two_two : abcWeight 2 2 = 1 / Real.sqrt 2 := by
  rw [abcWeight_def]
  norm_num [show ((2 : ℝ) + 2 - 2) / (2 * 2) = 1 / 2 by norm_num]

/-- For `3 ≤ n`, the atom-bond connectivity index of `pathGraph n` is $(n - 1) / \sqrt{2}$. -/
theorem abcIndex_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).abcIndex = ((n - 1 : ℕ) : ℝ) / Real.sqrt 2 := by
  have hedge :
      (pathGraph n).abcIndex =
        (pathGraph n).edgeDegreeSum (fun _ _ ↦ 1 / Real.sqrt 2) (fun _ _ ↦ rfl) := by
    refine (pathGraph n).edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
    rcases degree_pathGraph_endpoints_or_interior hn u with hu | hu <;>
      rcases degree_pathGraph_endpoints_or_interior hn v with hv | hv
    · exact absurd ⟨hu, hv⟩ (not_both_degree_one_pathGraph hn huv)
    · simp only [hu, hv, Nat.cast_one, Nat.cast_ofNat, abcWeight_one_two]
    · simp only [hu, hv, Nat.cast_one, Nat.cast_ofNat, abcWeight_comm, abcWeight_one_two]
    · simp only [hu, hv, Nat.cast_ofNat, abcWeight_two_two]
  rw [hedge, edgeDegreeSum_const, card_edgeFinset_pathGraph]
  ring

/-- Unified path-graph evaluation for all `n ≠ 2`: $ABC(P_n) = (n - 1) / \sqrt{2}$. -/
theorem abcIndex_pathGraph_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    (pathGraph n).abcIndex = ((n - 1 : ℕ) : ℝ) / Real.sqrt 2 := by
  rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
  · interval_cases n <;> simp
  · exact absurd rfl hn
  · exact abcIndex_pathGraph hgt

/-- Concrete witness: $ABC(S_4) = \sqrt{6}$ on `Fin 4`. -/
theorem abcIndex_starGraph_fin_four (r : Fin 4) :
    (starGraph r).abcIndex = Real.sqrt 6 := by
  rw [abcIndex_starGraph_of_two_le (by simp)]
  have h1 : ((Fintype.card (Fin 4) : ℝ) - 1) = 3 := by norm_num
  have h2 : ((Fintype.card (Fin 4) : ℝ) - 2) = 2 := by norm_num
  rw [h1, h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Concrete witness: $ABC(P_4) = 3 / \sqrt{2}$. -/
theorem abcIndex_pathGraph_four :
    (pathGraph 4).abcIndex = 3 / Real.sqrt 2 := by
  rw [abcIndex_pathGraph (by decide)]
  norm_num

end PathGraphsAndWitnesses

end SimpleGraph
