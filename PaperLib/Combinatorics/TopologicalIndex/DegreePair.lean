/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Edge Degree-Pair Multiplicities, Incidence Identities, and Tree LP Dual Gap Decomposition

Unified (under standard Lean axioms) theory of unordered edge degree-pair multiplicities
`PaperLib.SimpleGraph.edgeDegreeCount G i j` (and its `SimpleGraph.edgeDegreePairCount` alias)
counting edges `uv ∈ E(G)` with `{d_u, d_v} = {i, j}` on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Ordered degree-pair and `edgeDegreePairCount` API**: bounds, pair characterizations, and
   isomorphism invariance for `PaperLib.SimpleGraph.edgeOrderedDegrees`, together with the
   `SimpleGraph.edgeDegreePairCount` wrapper factored onto `PaperLib.SimpleGraph.edgeDegreeCount`.
2. **Bounded-degree partition, incidence, and reciprocal identities**: for any degree upper bound
   `B` with `G.maxDegree ≤ B`, dart-fiber row-sum identity
   (`sum_edgeDegreeCount_row_eq_mul_degreeCount`), split incidence identities
   (`sum_edgeDegreeCount_incidence`, `sum_edgeDegreeCount_incidence_real`),
   reciprocal degree-pair identities (`sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount`,
   `Connected.sum_reciprocal_edgeDegreeCount_eq_card`), and `edgeDegreePairCount` corollaries.
3. **Tree LP constraints and dual gap decomposition**: for any finite tree `T` on `n ≥ 2` vertices
   with `T.maxDegree ≤ B`, `IsTree.sum_edgeDegreeCount_eq_card_sub_one` (`= n - 1`),
   `IsTree.sum_reciprocal_edgeDegreeCount_eq_card` (`= n`), and for any symmetric kernel
   `w : ℕ → ℕ → ℝ` and dual multipliers `y₁, y₂ : ℝ`, the dual gap decomposition
   `IsTree.edgeDegreeSum_eq_dual_decomp`, universal LP bound `IsTree.edgeDegreeSum_le_dual_bound`,
   and strict complementary slackness characterization `IsTree.edgeDegreeSum_eq_dual_bound_iff`.
4. **Concrete `[Nontrivial]` witnesses**: explicit evaluations and identity checks on
   `pathGraph 3`, `starGraph (none : Option (Fin 3))`, `pathGraph 4`, `⊤ : SimpleGraph (Fin 3)`,
   and `⊥ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.edgeOrderedDegrees_fst_le_snd`, `SimpleGraph.edgeOrderedDegrees_fst_eq_snd_iff`,
  `SimpleGraph.edgeOrderedDegrees_eq_pair_iff`, `SimpleGraph.edgeOrderedDegrees_eq_pair_iff_of_le`,
  `SimpleGraph.one_le_edgeOrderedDegrees_of_mem_edgeFinset`,
  `SimpleGraph.edgeOrderedDegrees_le_maxDegree`, `SimpleGraph.Iso.edgeOrderedDegrees_eq`,
  `SimpleGraph.edgeDegreeCount_le_card_edgeFinset`.
- `SimpleGraph.edgeDegreePairCount`, `SimpleGraph.edgeDegreePairCount_eq_edgeDegreeCount`,
  `SimpleGraph.edgeDegreePairCount_def`, `SimpleGraph.edgeDegreePairCount_comm`,
  `SimpleGraph.edgeDegreePairCount_bot`, `SimpleGraph.edgeDegreePairCount_zero_left`,
  `SimpleGraph.edgeDegreePairCount_zero_right`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_maxDegree_lt_left`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_maxDegree_lt_right`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_card_le_left`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_card_le_right`,
  `SimpleGraph.edgeDegreePairCount_le_card_edgeFinset`,
  `SimpleGraph.edgeDegreePairCount_pos_iff_exists_adj`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_iff`,
  `SimpleGraph.IsRegularOfDegree.edgeDegreePairCount_eq`,
  `SimpleGraph.edgeDegreePairCount_top`, `SimpleGraph.Iso.edgeDegreePairCount_eq`.
- `SimpleGraph.sum_edgeDegreeCount_row_eq_mul_degreeCount`,
  `SimpleGraph.sum_edgeDegreeCount_incidence`, `SimpleGraph.sum_edgeDegreeCount_incidence_real`,
  `SimpleGraph.sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount`,
  `SimpleGraph.Connected.sum_reciprocal_edgeDegreeCount_eq_card`,
  `SimpleGraph.sum_edgeDegreePairCount_eq_card_edgeFinset`,
  `SimpleGraph.edgeDegreeSum_eq_sum_edgeDegreePairCount`,
  `SimpleGraph.sum_edgeDegreePairCount_row_eq_mul_degreeCount`,
  `SimpleGraph.sum_edgeDegreePairCount_split_eq_mul_degreeCount`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_eq_sum_degreeCount`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`.
- `SimpleGraph.IsTree.sum_edgeDegreeCount_eq_card_sub_one`,
  `SimpleGraph.IsTree.sum_edgeDegreeCount_eq_card_sub_one_real`,
  `SimpleGraph.IsTree.sum_reciprocal_edgeDegreeCount_eq_card`,
  `SimpleGraph.IsTree.edgeDegreeSum_eq_dual_decomp`,
  `SimpleGraph.IsTree.edgeDegreeSum_le_dual_bound`,
  `SimpleGraph.IsTree.edgeDegreeSum_eq_dual_bound_iff`.
- `SimpleGraph.edgeDegreeCount_pathGraph_three`,
  `SimpleGraph.edgeDegreeCount_starGraph_three`,
  `SimpleGraph.edgeDegreeCount_pathGraph_four`,
  `SimpleGraph.edgeDegreePairCount_pathGraph_three_one_two`,
  `SimpleGraph.edgeDegreePairCount_pathGraph_three_diag`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_pathGraph_three`,
  `SimpleGraph.edgeDegreePairCount_top_fin_three`,
  `SimpleGraph.edgeDegreePairCount_bot_fin_three`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_bot_fin_three`.

## References

* Milan Bašić, *On the maximum $σ$-irregularity of trees with given order and maximum degree*,
  arXiv:2602.14241 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph
  (edgeOrderedDegrees edgeOrderedDegrees_mk edgeOrderedDegrees_eq_iff edgeDegreeCount
    edgeDegreeCount_def edgeDegreeCount_comm edgeDegreeCount_eq_zero_of_maxDegree_lt_right
    sum_Icc_edgeDegreeCount_eq_card_edgeFinset edgeDegreeSum_eq_sum_Icc_edgeDegreeCount)

/-! ### 1. Ordered Degree-Pair API and `edgeDegreePairCount` Wrapper -/

section OrderedDegreePairAPI

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The first coordinate of `edgeOrderedDegrees G e` is at most the second coordinate. -/
theorem edgeOrderedDegrees_fst_le_snd (e : Sym2 V) :
    (edgeOrderedDegrees G e).1 ≤ (edgeOrderedDegrees G e).2 := by
  induction e using Sym2.ind with | _ u v =>
    simp only [edgeOrderedDegrees_mk]
    exact min_le_max

/-- The two coordinates of `edgeOrderedDegrees G s(u, v)` are equal iff
`G.degree u = G.degree v`. -/
theorem edgeOrderedDegrees_fst_eq_snd_iff {u v : V} :
    (edgeOrderedDegrees G s(u, v)).1 = (edgeOrderedDegrees G s(u, v)).2 ↔
      G.degree u = G.degree v := by
  simp only [edgeOrderedDegrees_mk]
  omega

/-- Endpoint-degree characterization of `edgeOrderedDegrees G s(u, v) = (i, j)`. -/
theorem edgeOrderedDegrees_eq_pair_iff {u v : V} {i j : ℕ} :
    edgeOrderedDegrees G s(u, v) = (i, j) ↔
      i ≤ j ∧ ((G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i)) := by
  rw [edgeOrderedDegrees_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hmin, hmax⟩
    refine ⟨hmin ▸ hmax ▸ min_le_max, ?_⟩
    rcases le_total (G.degree u) (G.degree v) with huv | hvu
    · exact Or.inl ⟨(min_eq_left huv).symm.trans hmin, (max_eq_right huv).symm.trans hmax⟩
    · exact Or.inr ⟨(max_eq_left hvu).symm.trans hmax, (min_eq_right hvu).symm.trans hmin⟩
  · rintro ⟨hij, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> simp [hu, hv, hij]

/-- Endpoint-degree characterization of `edgeOrderedDegrees G s(u, v) = (i, j)` under `i ≤ j`. -/
theorem edgeOrderedDegrees_eq_pair_iff_of_le {u v : V} {i j : ℕ} (hij : i ≤ j) :
    edgeOrderedDegrees G s(u, v) = (i, j) ↔
      (G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i) := by
  rw [edgeOrderedDegrees_eq_pair_iff, and_iff_right hij]

/-- For an edge `e ∈ G.edgeFinset`, both coordinates of `edgeOrderedDegrees G e` are at least
`1`. -/
theorem one_le_edgeOrderedDegrees_of_mem_edgeFinset {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    1 ≤ (edgeOrderedDegrees G e).1 ∧ 1 ≤ (edgeOrderedDegrees G e).2 := by
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : 1 ≤ G.degree u :=
      Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩)
    have hv : 1 ≤ G.degree v :=
      Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩)
    simp [edgeOrderedDegrees_mk, hu, hv]

/-- Both coordinates of `edgeOrderedDegrees G e` are at most `G.maxDegree`. -/
theorem edgeOrderedDegrees_le_maxDegree (e : Sym2 V) :
    (edgeOrderedDegrees G e).1 ≤ G.maxDegree ∧ (edgeOrderedDegrees G e).2 ≤ G.maxDegree := by
  induction e using Sym2.ind with | _ u v =>
    simp [edgeOrderedDegrees_mk, G.degree_le_maxDegree u, G.degree_le_maxDegree v]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.edgeOrderedDegrees`. -/
theorem Iso.edgeOrderedDegrees_eq [Fintype W] {G₁ : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel H.Adj] (e : G₁ ≃g H) (a : Sym2 V) :
    edgeOrderedDegrees G₁ a = edgeOrderedDegrees H (a.map e) := by
  induction a using Sym2.ind with | _ u v => simp [e.degree_eq]

/-- Total number of degree-`{i, j}` edges is bounded by `#G.edgeFinset`. -/
theorem edgeDegreeCount_le_card_edgeFinset (i j : ℕ) :
    edgeDegreeCount G i j ≤ #G.edgeFinset :=
  PaperLib.SimpleGraph.edgeDegreeCount_le_card_edgeFinset G i j

end OrderedDegreePairAPI

section EdgeDegreePairCount

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The **edge degree-pair multiplicity**
$m_{i, j}(G) = |\{\{u, v\} \in E(G) : \{d_u, d_v\} = \{i, j\}\}|$,
factored directly onto `PaperLib.SimpleGraph.edgeDegreeCount`. -/
@[expose]
def edgeDegreePairCount (i j : ℕ) : ℕ :=
  edgeDegreeCount G i j

/-- `SimpleGraph.edgeDegreePairCount` coincides with `PaperLib.SimpleGraph.edgeDegreeCount`. -/
theorem edgeDegreePairCount_eq_edgeDegreeCount (i j : ℕ) :
    G.edgeDegreePairCount i j = edgeDegreeCount G i j := by
  with_unfolding_all rfl

/-- Definitional unfolding of `SimpleGraph.edgeDegreePairCount`. -/
theorem edgeDegreePairCount_def (i j : ℕ) :
    G.edgeDegreePairCount i j =
      (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)).card :=
  edgeDegreeCount_def G i j

/-- Symmetry of edge degree-pair multiplicities: `m_{i, j}(G) = m_{j, i}(G)`. -/
theorem edgeDegreePairCount_comm (i j : ℕ) :
    G.edgeDegreePairCount i j = G.edgeDegreePairCount j i :=
  edgeDegreeCount_comm G i j

/-- On the edgeless graph `⊥`, all edge degree-pair multiplicities vanish. -/
@[simp, grind =]
theorem edgeDegreePairCount_bot (i j : ℕ) :
    (⊥ : SimpleGraph V).edgeDegreePairCount i j = 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_bot i j

/-- No edge has an endpoint of degree `0`, so `G.edgeDegreePairCount 0 j = 0`. -/
@[simp, grind =]
theorem edgeDegreePairCount_zero_left (j : ℕ) : G.edgeDegreePairCount 0 j = 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_zero_left G j

/-- No edge has an endpoint of degree `0`, so `G.edgeDegreePairCount i 0 = 0`. -/
@[simp, grind =]
theorem edgeDegreePairCount_zero_right (i : ℕ) : G.edgeDegreePairCount i 0 = 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_zero_right G i

/-- Every endpoint degree is at most `G.maxDegree`, so `G.edgeDegreePairCount i j = 0` whenever
`G.maxDegree < i`. -/
theorem edgeDegreePairCount_eq_zero_of_maxDegree_lt_left {i j : ℕ} (hi : G.maxDegree < i) :
    G.edgeDegreePairCount i j = 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_eq_zero_of_maxDegree_lt_left G hi j

/-- Every endpoint degree is at most `G.maxDegree`, so `G.edgeDegreePairCount i j = 0` whenever
`G.maxDegree < j`. -/
theorem edgeDegreePairCount_eq_zero_of_maxDegree_lt_right {i j : ℕ} (hj : G.maxDegree < j) :
    G.edgeDegreePairCount i j = 0 :=
  edgeDegreeCount_eq_zero_of_maxDegree_lt_right G i hj

/-- Every vertex degree is strictly less than `Fintype.card V`, so `G.edgeDegreePairCount i j = 0`
whenever `Fintype.card V ≤ i`. -/
theorem edgeDegreePairCount_eq_zero_of_card_le_left {i j : ℕ} (hi : Fintype.card V ≤ i) :
    G.edgeDegreePairCount i j = 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_eq_zero_of_card_le_left G hi j

/-- Every vertex degree is strictly less than `Fintype.card V`, so `G.edgeDegreePairCount i j = 0`
whenever `Fintype.card V ≤ j`. -/
theorem edgeDegreePairCount_eq_zero_of_card_le_right {i j : ℕ} (hj : Fintype.card V ≤ j) :
    G.edgeDegreePairCount i j = 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_eq_zero_of_card_le_right G i hj

/-- Every edge degree-pair multiplicity is at most `#G.edgeFinset`. -/
theorem edgeDegreePairCount_le_card_edgeFinset (i j : ℕ) :
    G.edgeDegreePairCount i j ≤ #G.edgeFinset :=
  PaperLib.SimpleGraph.edgeDegreeCount_le_card_edgeFinset G i j

/-- Positivity characterization: `0 < G.edgeDegreePairCount i j` if and only if some edge joins a
vertex of degree `i` to a vertex of degree `j`. -/
theorem edgeDegreePairCount_pos_iff_exists_adj (i j : ℕ) :
    0 < G.edgeDegreePairCount i j ↔
      ∃ u v, G.Adj u v ∧ G.degree u = i ∧ G.degree v = j :=
  PaperLib.SimpleGraph.edgeDegreeCount_pos_iff_exists_adj G i j

/-- Vanishing characterization: `G.edgeDegreePairCount i j = 0` if and only if no edge joins a
vertex of degree `i` to a vertex of degree `j`. -/
theorem edgeDegreePairCount_eq_zero_iff (i j : ℕ) :
    G.edgeDegreePairCount i j = 0 ↔
      ∀ u v, G.Adj u v → ¬ (G.degree u = i ∧ G.degree v = j) :=
  PaperLib.SimpleGraph.edgeDegreeCount_eq_zero_iff G i j

end EdgeDegreePairCount

section EdgeDegreePairCountSpecial

variable {V W : Type*} [Fintype V]

/-- On a `d`-regular finite simple graph, all edges have endpoint degree pair `(d, d)`. -/
theorem IsRegularOfDegree.edgeDegreePairCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) (i j : ℕ) :
    G.edgeDegreePairCount i j = if i = d ∧ j = d then #G.edgeFinset else 0 :=
  PaperLib.SimpleGraph.IsRegularOfDegree.edgeDegreeCount_eq h i j

/-- Exact edge degree-pair multiplicities on the complete graph `⊤`. -/
theorem edgeDegreePairCount_top [DecidableEq V] (i j : ℕ) :
    (⊤ : SimpleGraph V).edgeDegreePairCount i j =
      if i = Fintype.card V - 1 ∧ j = Fintype.card V - 1 then
        (Fintype.card V).choose 2
      else 0 :=
  PaperLib.SimpleGraph.edgeDegreeCount_top i j

/-- Graph isomorphisms preserve `SimpleGraph.edgeDegreePairCount`. -/
theorem Iso.edgeDegreePairCount_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (i j : ℕ) :
    G.edgeDegreePairCount i j = H.edgeDegreePairCount i j :=
  PaperLib.SimpleGraph.Iso.edgeDegreeCount_eq e i j

end EdgeDegreePairCountSpecial

/-! ### 2. Bounded-Degree Partition, Incidence, and Reciprocal Identities -/

section IncidenceIdentities

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

private lemma dart_edge_fiber_eq_pair [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h) <;> cases h
    · rfl
    · exact Sym2.eq_swap

private lemma card_dart_filter_degree_eq (i j : ℕ) :
    #(Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i ∧ G.degree d.snd = j) =
      (if j = i then 2 else 1) * edgeDegreeCount G i j := by
  classical
  let Dij : Finset G.Dart :=
    Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i ∧ G.degree d.snd = j
  let Eij : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)
  have hmaps : ∀ d ∈ Dij, d.edge ∈ Eij := fun d hd ↦ by
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr d.edge_mem, ?_⟩
    change s(G.degree d.fst, G.degree d.snd) = s(i, j)
    rw [h1, h2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have heach : ∀ e ∈ Eij,
      #(Dij.filter fun d ↦ d.edge = e) = if j = i then 2 else 1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hedge, hmap⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp hedge
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      have hs : s(G.degree u, G.degree v) = s(i, j) := hmap
      have hsub : ∀ d : G.Dart, d.edge = s(u, v) ↔
          d = ⟨(u, v), huv⟩ ∨ d = ⟨(v, u), huv.symm⟩ := fun d ↦ by
        have hmem := Finset.ext_iff.mp (G.dart_edge_fiber_eq_pair huv) d
        simpa [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton] using hmem
      by_cases hji : j = i
      · subst hji
        have huv_deg : G.degree u = j ∧ G.degree v = j := by
          rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact ⟨hu, hv⟩
        have hfilt : Dij.filter (fun d ↦ d.edge = s(u, v)) =
            {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
          ext d
          simp only [Dij, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hsub d]
          constructor
          · exact fun ⟨_, hd⟩ ↦ hd
          · rintro (rfl | rfl)
            · exact ⟨⟨huv_deg.1, huv_deg.2⟩, Or.inl rfl⟩
            · exact ⟨⟨huv_deg.2, huv_deg.1⟩, Or.inr rfl⟩
        simp [hfilt, Finset.card_pair hne]
      · rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hfilt : Dij.filter (fun d ↦ d.edge = s(u, v)) = {⟨(u, v), huv⟩} := by
            ext d
            simp only [Dij, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hsub d]
            constructor
            · rintro ⟨⟨h1, _⟩, rfl | rfl⟩
              · rfl
              · exact absurd (hv.symm.trans h1) hji
            · rintro rfl
              exact ⟨⟨hu, hv⟩, Or.inl rfl⟩
          simp [hfilt, hji]
        · have hfilt : Dij.filter (fun d ↦ d.edge = s(u, v)) = {⟨(v, u), huv.symm⟩} := by
            ext d
            simp only [Dij, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hsub d]
            constructor
            · rintro ⟨⟨h1, _⟩, rfl | rfl⟩
              · exact absurd (hu.symm.trans h1) hji
              · rfl
            · rintro rfl
              exact ⟨⟨hv, hu⟩, Or.inr rfl⟩
          simp [hfilt, hji]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm, edgeDegreeCount_def]

/-- Row-sum incidence identity via dart counting: for any degree upper bound `B` with
`G.maxDegree ≤ B` and any `i : ℕ`,
`∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * edgeDegreeCount G i j = i * G.degreeCount i`.
-/
theorem sum_edgeDegreeCount_row_eq_mul_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * edgeDegreeCount G i j =
      i * G.degreeCount i := by
  classical
  let D : Finset G.Dart := Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i
  have hmaps_fst : ∀ d ∈ D, d.fst ∈ Finset.univ.filter fun v : V ↦ G.degree v = i :=
    fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
  have hcard_fst : #D = i * G.degreeCount i := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_fst]
    have hfib : ∀ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = i),
        #(D.filter fun d ↦ d.fst = v) = i := fun v hv ↦ by
      have hdeg : G.degree v = i := (Finset.mem_filter.mp hv).2
      have hfilt : D.filter (fun d ↦ d.fst = v) =
          Finset.univ.filter fun d : G.Dart ↦ d.fst = v := by
        ext d
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hdeg, h⟩⟩
      rw [hfilt, G.dart_fst_fiber_card_eq_degree v, hdeg]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, degreeCount_def]
  have hmaps_snd : ∀ d ∈ D, G.degree d.snd ∈ Finset.Icc 1 B := fun d _ ↦
    Finset.mem_Icc.mpr
      ⟨(G.degree_pos_iff_exists_adj d.snd).mpr ⟨d.fst, d.adj.symm⟩,
        (G.degree_le_maxDegree d.snd).trans hB⟩
  have hcard_snd :
      #D = ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * edgeDegreeCount G i j := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_snd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : (D.filter fun d ↦ G.degree d.snd = j) =
        Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i ∧ G.degree d.snd = j := by
      ext d
      simp [D, Finset.mem_filter]
    rw [hfilt, G.card_dart_filter_degree_eq i j]
  exact hcard_snd.symm.trans hcard_fst

/-- **Degree-count incidence identity**: for any `i` with `1 ≤ i` and `G.maxDegree ≤ B`,
`(∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i) + 2 * edgeDegreeCount G i i +
  (∑ j ∈ Finset.Ioc i B, edgeDegreeCount G i j) = i * G.degreeCount i`. -/
theorem sum_edgeDegreeCount_incidence {B i : ℕ} (hB : G.maxDegree ≤ B) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i) + 2 * edgeDegreeCount G i i +
        (∑ j ∈ Finset.Ioc i B, edgeDegreeCount G i j) =
      i * G.degreeCount i := by
  by_cases hiB : i ≤ B
  · rw [← G.sum_edgeDegreeCount_row_eq_mul_degreeCount hB i]
    have hIcc : Finset.Icc 1 B = Finset.Icc 1 i ∪ Finset.Ioc i B := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i B) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have h1 := (Finset.mem_Icc.mp hj1).2
        have h2 := (Finset.mem_Ioc.mp hj2).1
        omega
    have hIcc_i : Finset.Icc 1 i = insert i (Finset.Ico 1 i) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_union hdisj, hIcc_i, Finset.sum_insert (by simp)]
    have hlt : ∑ j ∈ Finset.Ico 1 i, (if j = i then 2 else 1) * edgeDegreeCount G i j =
        ∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_Ico.mp hj).2.ne
      simp [hji, edgeDegreeCount_comm]
    have hgt : ∑ j ∈ Finset.Ioc i B, (if j = i then 2 else 1) * edgeDegreeCount G i j =
        ∑ j ∈ Finset.Ioc i B, edgeDegreeCount G i j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : j ≠ i := (Finset.mem_Ioc.mp hj).1.ne'
      simp [hij]
    simp only [ite_true, hlt, hgt]
    ring
  · have hBi : B < i := by omega
    have hIoc : Finset.Ioc i B = ∅ := Finset.Ioc_eq_empty (by omega)
    have h0_diag : edgeDegreeCount G i i = 0 :=
      edgeDegreeCount_eq_zero_of_maxDegree_lt_right G i (hB.trans_lt hBi)
    have h0_left : ∑ j ∈ Finset.Ico 1 i, edgeDegreeCount G j i = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        edgeDegreeCount_eq_zero_of_maxDegree_lt_right G j (hB.trans_lt hBi)
    have h0_deg : G.degreeCount i = 0 :=
      G.degreeCount_eq_zero_of_maxDegree_lt (hB.trans_lt hBi)
    rw [h0_left, h0_diag, hIoc, Finset.sum_empty, h0_deg]
    simp

/-- Symmetric `ℝ`-valued form of `sum_edgeDegreeCount_incidence`:
`∑ j ∈ Finset.Icc 1 B, (if j < i then (edgeDegreeCount G j i : ℝ)
  else if j = i then 2 * (edgeDegreeCount G i i : ℝ) else (edgeDegreeCount G i j : ℝ)) =
    (i : ℝ) * (G.degreeCount i : ℝ)`. -/
theorem sum_edgeDegreeCount_incidence_real {B i : ℕ} (hB : G.maxDegree ≤ B) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.Icc 1 B,
        if j < i then (edgeDegreeCount G j i : ℝ)
        else if j = i then 2 * (edgeDegreeCount G i i : ℝ)
        else (edgeDegreeCount G i j : ℝ)) =
      (i : ℝ) * (G.degreeCount i : ℝ) := by
  by_cases hiB : i ≤ B
  · have hnat := congrArg (Nat.cast (R := ℝ)) (G.sum_edgeDegreeCount_incidence hB hi)
    push_cast at hnat
    have hsplit : Finset.Icc 1 B = Finset.Ico 1 i ∪ ({i} ∪ Finset.Ioc i B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hdisj1 : Disjoint (Finset.Ico 1 i) ({i} ∪ Finset.Ioc i B) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hj ⊢
      omega
    have hdisj2 : Disjoint ({i} : Finset ℕ) (Finset.Ioc i B) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      simp
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hs1 : ∑ j ∈ Finset.Ico 1 i,
        (if j < i then (edgeDegreeCount G j i : ℝ)
         else if j = i then 2 * (edgeDegreeCount G i i : ℝ)
         else (edgeDegreeCount G i j : ℝ)) =
        ∑ j ∈ Finset.Ico 1 i, (edgeDegreeCount G j i : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Ico.mp hj).2
    have hmid : (if i < i then (edgeDegreeCount G i i : ℝ)
        else if i = i then 2 * (edgeDegreeCount G i i : ℝ)
        else (edgeDegreeCount G i i : ℝ)) = 2 * (edgeDegreeCount G i i : ℝ) := by simp
    have hs2 : ∑ j ∈ Finset.Ioc i B,
        (if j < i then (edgeDegreeCount G j i : ℝ)
         else if j = i then 2 * (edgeDegreeCount G i i : ℝ)
         else (edgeDegreeCount G i j : ℝ)) =
        ∑ j ∈ Finset.Ioc i B, (edgeDegreeCount G i j : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt := (Finset.mem_Ioc.mp hj).1
        rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne']
    rw [hs1, hmid, hs2]
    linarith
  · have hBi : B < i := by omega
    have hdc0 : G.degreeCount i = 0 := G.degreeCount_eq_zero_of_maxDegree_lt (hB.trans_lt hBi)
    rw [hdc0, Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j < i := (Finset.mem_Icc.mp hj).2.trans_lt hBi
      rw [ite_eq_left hjlt,
        edgeDegreeCount_eq_zero_of_maxDegree_lt_right G j (hB.trans_lt hBi), Nat.cast_zero]

private lemma sum_Icc_Icc_swap {M : Type*} [AddCommMonoid M] (B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, f i j) =
      ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 j, f i j := by
  have h1 : (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, f i j) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B, if i ≤ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have h2 : (∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 j, f i j) =
      ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 B, if i ≤ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
    omega
  rw [h1, h2, Finset.sum_comm]

private lemma sum_Icc_add_sum_Icc_eq {B i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.Icc i B, f j) + (∑ j ∈ Finset.Icc 1 i, f j) =
      ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * f j := by
  have hunion : Finset.Icc i B ∪ Finset.Icc 1 i = Finset.Icc 1 B := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hinter : Finset.Icc i B ∩ Finset.Icc 1 i = {i} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hui := Finset.sum_union_inter (s₁ := Finset.Icc i B) (s₂ := Finset.Icc 1 i) (f := f)
  rw [hunion, hinter, Finset.sum_singleton] at hui
  rw [← hui]
  have hsplit : ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * f j =
      ∑ j ∈ Finset.Icc 1 B, (f j + if j = i then f j else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.Icc 1 B) i f]
  simp [Finset.mem_Icc.mpr ⟨hi1, hiB⟩]

/-- **Reciprocal degree-pair identity**: for any finite simple graph `G` with `G.maxDegree ≤ B`,
`∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (1/(i : ℝ) + 1/(j : ℝ)) * (edgeDegreeCount G i j)`
equals `∑ r ∈ Finset.Icc 1 B, (G.degreeCount r : ℝ)`. Every positive degree `r` contributes
`n_r(G)` regardless of isolated vertices. -/
theorem sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) =
      ∑ r ∈ Finset.Icc 1 B, (G.degreeCount r : ℝ) := by
  have hsplit :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ)) =
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ)) * (edgeDegreeCount G i j : ℝ)) +
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have hswap :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ)) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 i,
        (1 / (i : ℝ)) * (edgeDegreeCount G i j : ℝ) := by
    rw [sum_Icc_Icc_swap B (fun i j ↦ (1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [edgeDegreeCount_comm G j i]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiB⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Nat.cast_add, sum_Icc_add_sum_Icc_eq hi1 hiB (edgeDegreeCount G i),
    G.sum_edgeDegreeCount_row_eq_mul_degreeCount hB i, Nat.cast_mul]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hi0]

/-- **Connected reciprocal degree-pair identity**: for a connected nontrivial finite simple graph
`G` with `G.maxDegree ≤ B`,
`∑ i ∈ Icc 1 B, ∑ j ∈ Icc i B, (1/(i : ℝ) + 1/(j : ℝ)) * (edgeDegreeCount G i j)` equals
`(Fintype.card V : ℝ)`. -/
theorem Connected.sum_reciprocal_edgeDegreeCount_eq_card [Nontrivial V]
    (hconn : G.Connected) {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount G i j : ℝ) =
      (Fintype.card V : ℝ) := by
  rw [G.sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount hB]
  exact_mod_cast G.sum_Icc_degreeCount_eq_card hconn hB

/-- Partition of the edge set by ordered degree pairs:
`∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreePairCount i j = #G.edgeFinset` whenever
`G.maxDegree ≤ B`. -/
theorem sum_edgeDegreePairCount_eq_card_edgeFinset {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreePairCount i j = #G.edgeFinset :=
  sum_Icc_edgeDegreeCount_eq_card_edgeFinset G hB

/-- Grouped-degree formula for `SimpleGraph.edgeDegreeSum`:
`G.edgeDegreeSum w hw = ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, m_{i, j}(G) * w i j`
whenever `G.maxDegree ≤ B` and `w` is symmetric. -/
theorem edgeDegreeSum_eq_sum_edgeDegreePairCount {B : ℕ} (hB : G.maxDegree ≤ B)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (G.edgeDegreePairCount i j : ℝ) * w i j :=
  edgeDegreeSum_eq_sum_Icc_edgeDegreeCount G hB w hw

/-- Row-sum incidence identity via dart counting: for any degree upper bound `B` with
`G.maxDegree ≤ B` and any `i : ℕ`,
`∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * G.edgeDegreePairCount i j = i * G.degreeCount i`.
-/
theorem sum_edgeDegreePairCount_row_eq_mul_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * G.edgeDegreePairCount i j =
      i * G.degreeCount i :=
  G.sum_edgeDegreeCount_row_eq_mul_degreeCount hB i

/-- Split row-sum incidence identity for `1 ≤ i ≤ B`:
`(∑ j ∈ Finset.Ico 1 i, m_{j, i}) + 2 * m_{i, i} + (∑ j ∈ Finset.Ioc i B, m_{i, j}) = i * n_i`.
-/
theorem sum_edgeDegreePairCount_split_eq_mul_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B)
    {i : ℕ} (hi1 : 1 ≤ i) (_hiB : i ≤ B) :
    (∑ j ∈ Finset.Ico 1 i, G.edgeDegreePairCount j i) + 2 * G.edgeDegreePairCount i i +
        (∑ j ∈ Finset.Ioc i B, G.edgeDegreePairCount i j) =
      i * G.degreeCount i :=
  G.sum_edgeDegreeCount_incidence hB hi1

/-- Reciprocal degree-pair identity: for any `B` with `G.maxDegree ≤ B`,
`∑ i ∈ Icc 1 B, ∑ j ∈ Icc i B, (1 / i + 1 / j) * m_{i, j}(G) = ∑ i ∈ Icc 1 B, n_i(G)`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_eq_sum_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ) =
      ∑ i ∈ Finset.Icc 1 B, (G.degreeCount i : ℝ) :=
  G.sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount hB

/-- Connected nontrivial consequence of the reciprocal degree-pair identity: for a connected
finite graph on at least two vertices with `G.maxDegree ≤ B`,
`∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (1 / i + 1 / j) * m_{i, j}(G) = |V|`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_eq_card [Nontrivial V] (hconn : G.Connected)
    {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ) =
      (Fintype.card V : ℝ) :=
  Connected.sum_reciprocal_edgeDegreeCount_eq_card G hconn hB

end IncidenceIdentities

/-! ### 3. Tree LP Constraints and Dual Gap Decomposition -/

section TreeDualGap

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- In any finite tree `T` with `T.maxDegree ≤ B`, the ordered edge-degree multiplicities sum to
`Fintype.card V - 1`. -/
theorem IsTree.sum_edgeDegreeCount_eq_card_sub_one (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, edgeDegreeCount T i j = Fintype.card V - 1 := by
  rw [sum_Icc_edgeDegreeCount_eq_card_edgeFinset T hB]
  have := hT.card_edgeFinset
  omega

/-- Real-valued edge-count constraint on any tree `T` on at least `1` vertex with
`T.maxDegree ≤ B`: `∑ i ∈ Icc 1 B, ∑ j ∈ Icc i B, edgeDegreeCount T i j = |V| - 1`. -/
theorem IsTree.sum_edgeDegreeCount_eq_card_sub_one_real [Nonempty V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount T i j : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have h := congrArg (Nat.cast (R := ℝ)) (hT.sum_edgeDegreeCount_eq_card_sub_one hB)
  push_cast [Nat.cast_sub h1] at h
  exact h

/-- In any finite tree `T` on at least `2` vertices with `T.maxDegree ≤ B`, the reciprocal
edge-degree constraint equals `Fintype.card V`. -/
theorem IsTree.sum_reciprocal_edgeDegreeCount_eq_card [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount T i j : ℝ) =
      (Fintype.card V : ℝ) :=
  Connected.sum_reciprocal_edgeDegreeCount_eq_card T hT.connected hB

/-- **General dual gap decomposition**: for any finite tree `T` on at least `2`
vertices with `T.maxDegree ≤ B`, any symmetric weight `w : ℕ → ℕ → ℝ`, and any dual multipliers
`y₁ y₂ : ℝ`, letting `G i j = y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j`, we have
`T.edgeDegreeSum w hw = (y₁ + y₂) * Fintype.card V - y₁ -
  ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G i j * (edgeDegreeCount T i j : ℝ)`. -/
theorem IsTree.edgeDegreeSum_eq_dual_decomp [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) (y₁ y₂ : ℝ) :
    T.edgeDegreeSum w hw =
      (y₁ + y₂) * (Fintype.card V : ℝ) - y₁ -
        ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) := by
  have hsum_w := edgeDegreeSum_eq_sum_Icc_edgeDegreeCount T hB w hw
  have hsum_1 := hT.sum_edgeDegreeCount_eq_card_sub_one_real hB
  have hsum_r := hT.sum_reciprocal_edgeDegreeCount_eq_card hB
  have hdecomp :
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) =
        y₁ * ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount T i j : ℝ) +
          y₂ * ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
            (1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount T i j : ℝ) -
          ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount T i j : ℝ) * w i j := by
    have hsplit : ∀ i j : ℕ,
        (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) =
          (y₁ * (edgeDegreeCount T i j : ℝ) +
            y₂ * ((1 / (i : ℝ) + 1 / (j : ℝ)) * (edgeDegreeCount T i j : ℝ))) -
            (edgeDegreeCount T i j : ℝ) * w i j := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hdecomp, hsum_1, hsum_r, ← hsum_w]
  ring

/-- **Dual LP upper bound on trees**: if `y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ ≥ w i j` for all
`1 ≤ i ≤ j ≤ B`, then `T.edgeDegreeSum w hw ≤ (y₁ + y₂) * Fintype.card V - y₁`. -/
theorem IsTree.edgeDegreeSum_le_dual_bound [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) {y₁ y₂ : ℝ}
    (hgap : ∀ i j, 1 ≤ i → i ≤ j → j ≤ B → w i j ≤ y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂) :
    T.edgeDegreeSum w hw ≤ (y₁ + y₂) * (Fintype.card V : ℝ) - y₁ := by
  rw [hT.edgeDegreeSum_eq_dual_decomp hB w hw y₁ y₂]
  have hpen : 0 ≤ ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
      (y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j) * (edgeDegreeCount T i j : ℝ) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
    exact mul_nonneg (sub_nonneg.mpr (hgap i j hi1 hij hjB)) (Nat.cast_nonneg _)
  linarith

/-- **Strict complementary slackness characterization**: if non-basic pairs `(i, j) ∉ basis` have
strictly positive gap `w i j < y₁ + (1 / i + 1 / j) * y₂` while all pairs have nonnegative gap,
then `T.edgeDegreeSum w hw = (y₁ + y₂) * Fintype.card V - y₁` holds iff every edge of `T` has
ordered degree pair in `basis` (and all basic pairs have zero gap when
`edgeDegreeCount T i j > 0`). -/
theorem IsTree.edgeDegreeSum_eq_dual_bound_iff [Nontrivial V] (hT : T.IsTree) {B : ℕ}
    (hB : T.maxDegree ≤ B) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) {y₁ y₂ : ℝ}
    (basis : Set (ℕ × ℕ))
    (hbasic : ∀ p ∈ basis, 1 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ B →
      w p.1 p.2 = y₁ + (1 / (p.1 : ℝ) + 1 / (p.2 : ℝ)) * y₂)
    (hstrict : ∀ i j, 1 ≤ i → i ≤ j → j ≤ B → (i, j) ∉ basis →
      w i j < y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂) :
    T.edgeDegreeSum w hw = (y₁ + y₂) * (Fintype.card V : ℝ) - y₁ ↔
      ∀ i j, 1 ≤ i → i ≤ j → j ≤ B → (i, j) ∉ basis → edgeDegreeCount T i j = 0 := by
  have hnonneg : ∀ i j, 1 ≤ i → i ≤ j → j ≤ B →
      0 ≤ y₁ + (1 / (i : ℝ) + 1 / (j : ℝ)) * y₂ - w i j := fun i j hi hij hjB ↦ by
    by_cases hmem : (i, j) ∈ basis
    · rw [hbasic (i, j) hmem hi hij hjB, sub_self]
    · exact sub_nonneg.mpr (hstrict i j hi hij hjB hmem).le
  rw [hT.edgeDegreeSum_eq_dual_decomp hB w hw y₁ y₂, sub_eq_self]
  constructor
  · intro hzero i j hi hij hjB hmem
    have hsum0 : ∀ i₀ ∈ Finset.Icc 1 B,
        (∑ j₀ ∈ Finset.Icc i₀ B,
          (y₁ + (1 / (i₀ : ℝ) + 1 / (j₀ : ℝ)) * y₂ - w i₀ j₀) *
            (edgeDegreeCount T i₀ j₀ : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i₀ hi₀ ↦ Finset.sum_nonneg fun j₀ hj₀ ↦
        mul_nonneg (hnonneg i₀ j₀ (Finset.mem_Icc.mp hi₀).1 (Finset.mem_Icc.mp hj₀).1
          (Finset.mem_Icc.mp hj₀).2) (Nat.cast_nonneg _)).mp hzero
    have hsumj : ∀ j₀ ∈ Finset.Icc i B,
        (y₁ + (1 / (i : ℝ) + 1 / (j₀ : ℝ)) * y₂ - w i j₀) *
          (edgeDegreeCount T i j₀ : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j₀ hj₀ ↦
        mul_nonneg (hnonneg i j₀ hi (Finset.mem_Icc.mp hj₀).1 (Finset.mem_Icc.mp hj₀).2)
          (Nat.cast_nonneg _)).mp (hsum0 i (Finset.mem_Icc.mpr ⟨hi, hij.trans hjB⟩))
    have hterm := hsumj j (Finset.mem_Icc.mpr ⟨hij, hjB⟩)
    rcases mul_eq_zero.mp hterm with hgap0 | hm0
    · exact absurd hgap0 (sub_pos.mpr (hstrict i j hi hij hjB hmem)).ne'
    · exact Nat.cast_eq_zero.mp hm0
  · intro hzero
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hij := (Finset.mem_Icc.mp hj).1
    have hjB := (Finset.mem_Icc.mp hj).2
    by_cases hmem : (i, j) ∈ basis
    · rw [hbasic (i, j) hmem hi1 hij hjB, sub_self, zero_mul]
    · rw [hzero i j hi1 hij hjB hmem, Nat.cast_zero, mul_zero]

end TreeDualGap

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete edge-degree count witness on the 3-vertex path `P₃`: `m_{1,2}(P₃) = m_{2,1}(P₃) = 2`
and all other counts vanish. -/
theorem edgeDegreeCount_pathGraph_three {i j : ℕ} (hij : i ≤ j) :
    edgeDegreeCount (pathGraph 3) i j = if i = 1 ∧ j = 2 then 2 else 0 := by
  have he : (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by decide
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd2 : (pathGraph 3).degree 2 = 1 := by decide
  have hpair01 : edgeOrderedDegrees (pathGraph 3) s((0 : Fin 3), 1) = (1, 2) := by
    simp [edgeOrderedDegrees_mk, hd0, hd1]
  have hpair12 : edgeOrderedDegrees (pathGraph 3) s((1 : Fin 3), 2) = (1, 2) := by
    simp [edgeOrderedDegrees_mk, hd1, hd2]
  have hne : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  rw [edgeDegreeCount_def, he]
  have hfilt :
      ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))).filter
          (fun e ↦ e.map (fun v ↦ (pathGraph 3).degree v) = s(i, j)) =
        ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))).filter
          (fun e ↦ edgeOrderedDegrees (pathGraph 3) e = (i, j)) :=
    Finset.filter_congr fun e _ ↦ (edgeOrderedDegrees_eq_iff (pathGraph 3) hij).symm
  rw [hfilt]
  split_ifs with h12
  · rcases h12 with ⟨rfl, rfl⟩
    rw [Finset.filter_true_of_mem]
    · exact Finset.card_pair hne
    · intro e hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> [exact hpair01; exact hpair12]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e hmem heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hpair01] at heq; exact h12 ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
    · rw [hpair12] at heq; exact h12 ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩

/-- Concrete edge-degree count witness on the 3-leaf star `K_{1,3}` (`starGraph none` on
`Option (Fin 3)`): for `i ≤ j`, `m_{1,3}(K_{1,3}) = 3` and all other counts vanish. -/
theorem edgeDegreeCount_starGraph_three {i j : ℕ} (hij : i ≤ j) :
    edgeDegreeCount (starGraph (none : Option (Fin 3))) i j =
      if i = 1 ∧ j = 3 then 3 else 0 := by
  have he : (starGraph (none : Option (Fin 3))).edgeFinset =
      {s(none, some 0), s(none, some 1), s(none, some 2)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      rcases u with _ | a <;> rcases v with _ | b
      · simp
      · fin_cases b <;> simp
      · fin_cases a <;> simp
      · simp
  have hd_none : (starGraph (none : Option (Fin 3))).degree none = 3 := by
    rw [degree_starGraph_center]; simp
  have hd_some : ∀ k : Fin 3, (starGraph (none : Option (Fin 3))).degree (some k) = 1 :=
    fun k ↦ degree_starGraph_of_ne_center (Option.some_ne_none k)
  have hpair : ∀ k : Fin 3,
      edgeOrderedDegrees (starGraph (none : Option (Fin 3))) s(none, some k) = (1, 3) :=
    fun k ↦ by simp [edgeOrderedDegrees_mk, hd_none, hd_some k]
  rw [edgeDegreeCount_def, he]
  have hfilt :
      ({s(none, some (0 : Fin 3)), s(none, some 1), s(none, some 2)} :
          Finset (Sym2 (Option (Fin 3)))).filter
          (fun e ↦ e.map (fun v ↦ (starGraph (none : Option (Fin 3))).degree v) = s(i, j)) =
        ({s(none, some (0 : Fin 3)), s(none, some 1), s(none, some 2)} :
          Finset (Sym2 (Option (Fin 3)))).filter
          (fun e ↦ edgeOrderedDegrees (starGraph (none : Option (Fin 3))) e = (i, j)) :=
    Finset.filter_congr fun e _ ↦
      (edgeOrderedDegrees_eq_iff (starGraph (none : Option (Fin 3))) hij).symm
  rw [hfilt]
  split_ifs with h13
  · rcases h13 with ⟨rfl, rfl⟩
    rw [Finset.filter_true_of_mem]
    · decide
    · intro e hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact hpair _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e hmem heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> rw [hpair _] at heq <;>
      exact h13 ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩

/-- Concrete multi-pair witness on `pathGraph 4`: `m_{1,2}(P₄) = 2` and `m_{2,2}(P₄) = 1`. -/
theorem edgeDegreeCount_pathGraph_four :
    edgeDegreeCount (pathGraph 4) 1 2 = 2 ∧
      edgeDegreeCount (pathGraph 4) 2 2 = 1 := by
  rw [edgeDegreeCount_def, edgeDegreeCount_def]
  decide

/-- Concrete witnesses on `P₃`: `m_{1, 2}(P₃) = 2`, while `m_{1, 1}(P₃) = m_{2, 2}(P₃) = 0`. -/
theorem edgeDegreePairCount_pathGraph_three_one_two :
    (pathGraph 3).edgeDegreePairCount 1 2 = 2 := by
  rw [edgeDegreePairCount_eq_edgeDegreeCount, edgeDegreeCount_pathGraph_three (by decide)]
  decide

/-- Diagonal degree pairs vanish on `P₃`: `m_{1, 1}(P₃) = 0` and `m_{2, 2}(P₃) = 0`. -/
theorem edgeDegreePairCount_pathGraph_three_diag :
    (pathGraph 3).edgeDegreePairCount 1 1 = 0 ∧
      (pathGraph 3).edgeDegreePairCount 2 2 = 0 := by
  rw [edgeDegreePairCount_eq_edgeDegreeCount, edgeDegreePairCount_eq_edgeDegreeCount,
    edgeDegreeCount_pathGraph_three (le_refl 1), edgeDegreeCount_pathGraph_three (le_refl 2)]
  decide

/-- Concrete connected non-regular witness on `P₃` verifying
`sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_pathGraph_three :
    ∑ i ∈ Finset.Icc (1 : ℕ) 2, ∑ j ∈ Finset.Icc i 2,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
          ((pathGraph 3).edgeDegreePairCount i j : ℝ) = 3 := by
  have hB : (pathGraph 3).maxDegree ≤ 2 := by decide
  have hc : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  simpa using (pathGraph 3).sum_inv_add_inv_mul_edgeDegreePairCount_eq_card hc hB

/-- Concrete positive witness on `K₃`: `(⊤ : SimpleGraph (Fin 3)).edgeDegreePairCount 2 2 = 3`. -/
theorem edgeDegreePairCount_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeDegreePairCount 2 2 = 3 := by
  rw [edgeDegreePairCount_top]
  decide

/-- Negative/edgeless witness on `K̄₃`:
`(⊥ : SimpleGraph (Fin 3)).edgeDegreePairCount 1 2 = 0`, and the reciprocal degree-pair sum
is `0 ≠ 3` (showing connectedness cannot be dropped in
`sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`). -/
theorem edgeDegreePairCount_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).edgeDegreePairCount 1 2 = 0 := by
  simp

/-- Sharpness witness on `K̄₃`: without connectedness, the reciprocal degree-pair sum is `0`
rather than `|V| = 3`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_bot_fin_three (B : ℕ) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
          ((⊥ : SimpleGraph (Fin 3)).edgeDegreePairCount i j : ℝ) = 0 := by
  simp

end Witnesses

end SimpleGraph
