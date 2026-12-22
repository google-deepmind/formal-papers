/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Edge-Degree Multiplicities and the $M$-Polynomial of a Finite Simple Graph

This module defines the edge-degree counts $m_{i, j}(G)$ and the bivariate $M$-polynomial
$M_R(G; X, Y) \in R[X][Y]$ (with associated real function `PaperLib.SimpleGraph.mPolyFun`) of a
finite simple graph $G$ under standard Lean axioms, establishes graph-isomorphism invariance and
edge-count normalization, and proves grouped-degree summation formulas for symmetric degree-based
topological indices.

## Main declarations

- `PaperLib.SimpleGraph.edgeDegreeCount`, `PaperLib.SimpleGraph.edgeDegreeCount_comm`,
  `PaperLib.SimpleGraph.edgeDegreeCount_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.edgeDegreeCount_pos_iff_exists_adj`,
  `PaperLib.SimpleGraph.edgeDegreeCount_eq_zero_iff`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.edgeDegreeCount_eq`,
  `PaperLib.SimpleGraph.edgeDegreeCount_top`,
  `PaperLib.SimpleGraph.Iso.edgeDegreeCount_eq`,
  `PaperLib.SimpleGraph.sum_edgeDegreeCount_eq_card_edgeFinset`.
- `PaperLib.SimpleGraph.sum_edgeFinset_min_max_degree_eq_sum_edgeDegreeCount`,
  `PaperLib.SimpleGraph.degreeTopologicalIndex_eq_sum_edgeDegreeCount`,
  `PaperLib.SimpleGraph.degreeTopologicalIndex_eq_sum_Icc_edgeDegreeCount`.
- `PaperLib.SimpleGraph.mPolynomial`, `PaperLib.SimpleGraph.coeff_coeff_mPolynomial_of_le`,
  `PaperLib.SimpleGraph.mPolynomial_eq_sum_Icc`,
  `PaperLib.SimpleGraph.mPolynomial_eq_sum_edgeFinset`,
  `PaperLib.SimpleGraph.Iso.mPolynomial_eq`,
  `PaperLib.SimpleGraph.evalEval_mPolynomial_one_one`, `PaperLib.SimpleGraph.mPolyFun`.

## References

- B. Furtula and I. Gutman, *A forgotten topological index*, Journal of Mathematical Chemistry
  (2015), doi:10.1007/s10910-015-0480-z.
- I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
  doi:10.1007/978-3-642-70982-1.
- I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. Total pi-electron energy of
  alternant hydrocarbons*, Chemical Physics Letters (1972), doi:10.1016/0009-2614(72)85099-1.
- M. Randić, *Characterization of molecular branching*, Journal of the American Chemical Society
  (1975), doi:10.1021/ja00856a001.
- S. Wagner and H. Wang, *Introduction to Chemical Graph Theory*, Chapman and Hall/CRC, 2018,
  doi:10.1201/9780429450532.
* Siegfried Van Hille, *The symmetric function theorem via the Fa\`a di Bruno formula*,
  arXiv:2207.11241 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial.Bivariate

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section EdgeDegreeCount

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex degree of `G` is bounded above by `Fintype.card V`, hence `G.maxDegree ≤ |V|`. -/
lemma maxDegree_le_card : G.maxDegree ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  · rcases G.exists_maximal_degree_vertex with ⟨v, hv⟩
    exact hv.symm ▸ (G.degree_lt_card_verts v).le
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [_root_.SimpleGraph.maxDegree]

/-- The edge-degree multiplicity $m_{ij}(G)$ counting edges $e = uv \in E(G)$ whose endpoint
degrees satisfy $\{d_u(G), d_v(G)\} = \{i, j\}$. -/
def edgeDegreeCount (i j : ℕ) : ℕ :=
  (G.edgeFinset.filter fun e ↦ e.map (fun v ↦ G.degree v) = s(i, j)).card

lemma edgeDegreeCount_def (i j : ℕ) :
    edgeDegreeCount G i j =
      (G.edgeFinset.filter fun e ↦ e.map (fun v ↦ G.degree v) = s(i, j)).card := by
  with_unfolding_all rfl

private lemma map_degree_mk (u v : V) :
    Sym2.map (fun w ↦ G.degree w) s(u, v) = s(G.degree u, G.degree v) := rfl

/-- Symmetry $m_{ij}(G) = m_{ji}(G)$ of edge-degree counts. -/
theorem edgeDegreeCount_comm (i j : ℕ) :
    edgeDegreeCount G i j = edgeDegreeCount G j i := by
  simp only [edgeDegreeCount_def, Sym2.eq_swap]

@[simp, grind =]
theorem edgeDegreeCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (i j : ℕ) :
    edgeDegreeCount (⊥ : SimpleGraph V) i j = 0 := by
  simp [edgeDegreeCount_def]

/-- No edge of a simple graph has an endpoint of degree $0$, so $m_{0,j}(G) = 0$. -/
@[simp, grind =]
theorem edgeDegreeCount_zero_left (j : ℕ) : edgeDegreeCount G 0 j = 0 := by
  rw [edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmap
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hv : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩
    rw [map_degree_mk G, Sym2.eq_iff] at hmap
    omega

/-- No edge of a simple graph has an endpoint of degree $0$, so $m_{i,0}(G) = 0$. -/
@[simp, grind =]
theorem edgeDegreeCount_zero_right (i : ℕ) : edgeDegreeCount G i 0 = 0 := by
  rw [edgeDegreeCount_comm, edgeDegreeCount_zero_left]

/-- Every endpoint degree is at most `G.maxDegree`, so $m_{ij}(G) = 0$ when `G.maxDegree < i`. -/
theorem edgeDegreeCount_eq_zero_of_maxDegree_lt_left {i : ℕ} (hi : G.maxDegree < i) (j : ℕ) :
    edgeDegreeCount G i j = 0 := by
  rw [edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ hmap
  induction e using Sym2.ind with
  | _ u v =>
    have hu : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    have hv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    rw [map_degree_mk G, Sym2.eq_iff] at hmap
    omega

/-- Every endpoint degree is at most `G.maxDegree`, so $m_{ij}(G) = 0$ when `G.maxDegree < j`. -/
theorem edgeDegreeCount_eq_zero_of_maxDegree_lt_right (i : ℕ) {j : ℕ} (hj : G.maxDegree < j) :
    edgeDegreeCount G i j = 0 := by
  rw [edgeDegreeCount_comm]
  exact edgeDegreeCount_eq_zero_of_maxDegree_lt_left G hj i

/-- Every vertex degree is strictly less than `|V|`, so $m_{ij}(G) = 0$ when `|V| ≤ i`. -/
theorem edgeDegreeCount_eq_zero_of_card_le_left {i : ℕ} (hi : Fintype.card V ≤ i) (j : ℕ) :
    edgeDegreeCount G i j = 0 := by
  rw [edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ hmap
  induction e using Sym2.ind with
  | _ u v =>
    have hu : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    have hv : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    rw [map_degree_mk G, Sym2.eq_iff] at hmap
    omega

/-- Every vertex degree is strictly less than `|V|`, so $m_{ij}(G) = 0$ when `|V| ≤ j`. -/
theorem edgeDegreeCount_eq_zero_of_card_le_right (i : ℕ) {j : ℕ} (hj : Fintype.card V ≤ j) :
    edgeDegreeCount G i j = 0 := by
  rw [edgeDegreeCount_comm]
  exact edgeDegreeCount_eq_zero_of_card_le_left G hj i

/-- Graph isomorphisms preserve all edge-degree multiplicities $m_{ij}$. -/
theorem Iso.edgeDegreeCount_eq [Fintype W] {G₁ : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel H.Adj] (e : G₁ ≃g H) (i j : ℕ) :
    edgeDegreeCount G₁ i j = edgeDegreeCount H i j := by
  rw [edgeDegreeCount_def, edgeDegreeCount_def]
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ ?_)
  · rcases Finset.mem_filter.mp ha with ⟨hae, hdeg⟩
    refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr ?_, ?_⟩
    · induction a using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr (G₁.mem_edgeFinset.mp hae)
    · induction a using Sym2.ind with
      | _ u v =>
        change s(G₁.degree u, G₁.degree v) = s(i, j) at hdeg
        change s(H.degree (e u), H.degree (e v)) = s(i, j)
        rwa [e.degree_eq, e.degree_eq]
  · rcases Finset.mem_filter.mp hb with ⟨hbe, hdeg⟩
    refine ⟨Sym2.map e.symm b, Finset.mem_filter.mpr ⟨G₁.mem_edgeFinset.mpr ?_, ?_⟩, ?_⟩
    · induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hbe)
    · induction b using Sym2.ind with
      | _ u v =>
        change s(H.degree u, H.degree v) = s(i, j) at hdeg
        change s(G₁.degree (e.symm u), G₁.degree (e.symm v)) = s(i, j)
        rwa [← e.degree_eq (e.symm u), ← e.degree_eq (e.symm v),
          e.apply_symm_apply, e.apply_symm_apply]
    · induction b using Sym2.ind with
      | _ u v => simp

/-- Every edge-degree multiplicity is at most `G.edgeFinset.card`. -/
theorem edgeDegreeCount_le_card_edgeFinset (i j : ℕ) :
    edgeDegreeCount G i j ≤ G.edgeFinset.card := by
  rw [edgeDegreeCount_def]
  exact Finset.card_filter_le _ _

/-- Positivity characterization: `0 < edgeDegreeCount G i j` if and only if some edge joins a
vertex of degree `i` to a vertex of degree `j`. -/
theorem edgeDegreeCount_pos_iff_exists_adj (i j : ℕ) :
    0 < edgeDegreeCount G i j ↔
      ∃ u v, G.Adj u v ∧ G.degree u = i ∧ G.degree v = j := by
  rw [edgeDegreeCount_def, Finset.card_pos]
  constructor
  · rintro ⟨e, he⟩
    rcases Finset.mem_filter.mp he with ⟨hedge, hmap⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp hedge
      have hs : s(G.degree u, G.degree v) = s(i, j) := hmap
      rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, hadj, hu, hv⟩
      · exact ⟨v, u, hadj.symm, hv, hu⟩
  · rintro ⟨u, v, hadj, hu, hv⟩
    exact ⟨s(u, v), Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr hadj, by change s(G.degree u, G.degree v) = s(i, j); rw [hu, hv]⟩⟩

/-- Vanishing characterization: `edgeDegreeCount G i j = 0` if and only if no edge joins a
vertex of degree `i` to a vertex of degree `j`. -/
theorem edgeDegreeCount_eq_zero_iff (i j : ℕ) :
    edgeDegreeCount G i j = 0 ↔
      ∀ u v, G.Adj u v → ¬ (G.degree u = i ∧ G.degree v = j) := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, edgeDegreeCount_pos_iff_exists_adj]
  push Not
  rfl

end EdgeDegreeCount

section EdgeDegreeCountSpecial

variable {V : Type*} [Fintype V]

/-- On a `d`-regular finite simple graph, all edges have endpoint degree pair `(d, d)`. -/
theorem IsRegularOfDegree.edgeDegreeCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) (i j : ℕ) :
    edgeDegreeCount G i j = if i = d ∧ j = d then G.edgeFinset.card else 0 := by
  rw [edgeDegreeCount_def]
  have hcongr : (G.edgeFinset.filter fun e ↦ e.map (fun v ↦ G.degree v) = s(i, j)) =
      G.edgeFinset.filter fun _ ↦ i = d ∧ j = d := by
    refine Finset.filter_congr fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      change s(G.degree u, G.degree v) = s(i, j) ↔ i = d ∧ j = d
      rw [h u, h v, Sym2.eq_iff]
      tauto
  rw [hcongr]
  split_ifs with hij
  · simp [hij]
  · simp [hij]

/-- Exact edge-degree multiplicities on the complete graph `⊤`. -/
theorem edgeDegreeCount_top [DecidableEq V] (i j : ℕ) :
    edgeDegreeCount (⊤ : SimpleGraph V) i j =
      if i = Fintype.card V - 1 ∧ j = Fintype.card V - 1 then
        (Fintype.card V).choose 2
      else 0 := by
  rw [IsRegularOfDegree.edgeDegreeCount_eq IsRegularOfDegree.top,
    card_edgeFinset_top_eq_card_choose_two]

end EdgeDegreeCountSpecial

section EdgeDegreeCount

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Canonical ordered degree pair $(\min(d_u, d_v), \max(d_u, d_v))$ of an undirected edge. -/
def edgeOrderedDegrees (e : Sym2 V) : ℕ × ℕ :=
  Sym2.lift ⟨fun u v ↦ (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)),
    fun _ _ ↦ Prod.ext (min_comm _ _) (max_comm _ _)⟩ e

lemma edgeOrderedDegrees_def (e : Sym2 V) :
    edgeOrderedDegrees G e =
      Sym2.lift ⟨fun u v ↦ (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)),
        fun _ _ ↦ Prod.ext (min_comm _ _) (max_comm _ _)⟩ e := by
  with_unfolding_all rfl

@[simp, grind =]
lemma edgeOrderedDegrees_mk (u v : V) :
    edgeOrderedDegrees G s(u, v) =
      (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)) := by
  with_unfolding_all rfl

/-- For `i ≤ j`, `edgeOrderedDegrees G e = (i, j)` holds iff the unordered endpoint-degree pair of
`e` equals `s(i, j)`. -/
lemma edgeOrderedDegrees_eq_iff {e : Sym2 V} {i j : ℕ} (hij : i ≤ j) :
    edgeOrderedDegrees G e = (i, j) ↔ e.map (fun v ↦ G.degree v) = s(i, j) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeOrderedDegrees_mk, Prod.mk.injEq, map_degree_mk G, Sym2.eq_iff]
    omega

/-- Summing a weight `g` over ordered endpoint degrees `(min d_u d_v, max d_u d_v)` across all edges
equals summing `m_{ij}(G) • g i j` over `1 ≤ i ≤ j ≤ B` for any upper bound `B` on `G.maxDegree`. -/
theorem sum_edgeFinset_min_max_degree_eq_sum_Icc {M : Type*} [AddCommMonoid M]
    {B : ℕ} (hB : G.maxDegree ≤ B) (g : ℕ → ℕ → M) :
    (∑ e ∈ G.edgeFinset, g (edgeOrderedDegrees G e).1 (edgeOrderedDegrees G e).2) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, edgeDegreeCount G i j • g i j := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun p ↦ p.1 ≤ p.2
  have hmaps : ∀ e ∈ G.edgeFinset, edgeOrderedDegrees G e ∈ S := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have hu1 : 1 ≤ G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
      have hv1 : 1 ≤ G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩
      have huB : G.degree u ≤ B := (G.degree_le_maxDegree u).trans hB
      have hvB : G.degree v ≤ B := (G.degree_le_maxDegree v).trans hB
      simp only [S, edgeOrderedDegrees_mk, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have heach : ∀ p ∈ S,
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeOrderedDegrees G e = p),
        g (edgeOrderedDegrees G e).1 (edgeOrderedDegrees G e).2) =
      edgeDegreeCount G p.1 p.2 • g p.1 p.2 := by
    rintro ⟨i, j⟩ hp
    have hij : i ≤ j := (Finset.mem_filter.mp hp).2
    have hconst :
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeOrderedDegrees G e = (i, j)),
          g (edgeOrderedDegrees G e).1 (edgeOrderedDegrees G e).2) =
        ∑ _e ∈ G.edgeFinset.filter (fun e ↦ edgeOrderedDegrees G e = (i, j)), g i j :=
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    have hfilt :
        G.edgeFinset.filter (fun e ↦ edgeOrderedDegrees G e = (i, j)) =
          G.edgeFinset.filter (fun e ↦ e.map (fun v ↦ G.degree v) = s(i, j)) :=
      Finset.filter_congr fun e _ ↦ edgeOrderedDegrees_eq_iff G hij
    rw [hconst, Finset.sum_const, hfilt, ← edgeDegreeCount_def]
  rw [Finset.sum_congr rfl heach]
  simp only [S, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  omega

/-- Unbounded range version of `sum_edgeFinset_min_max_degree_eq_sum_Icc` over `range (|V| + 1)`. -/
theorem sum_edgeFinset_min_max_degree_eq_sum_edgeDegreeCount {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → M) :
    (∑ e ∈ G.edgeFinset, g (edgeOrderedDegrees G e).1 (edgeOrderedDegrees G e).2) =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1), edgeDegreeCount G i j • g i j := by
  rw [sum_edgeFinset_min_max_degree_eq_sum_Icc G (maxDegree_le_card G)]
  have hrange : Finset.range (Fintype.card V + 1) = insert 0 (Finset.Icc 1 (Fintype.card V)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hzero :
      (∑ j ∈ Finset.Ico 0 (Fintype.card V + 1), edgeDegreeCount G 0 j • g 0 j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- Partition of the edge set by ordered degree pairs:
$\sum_{1 \le i \le j \le B} m_{ij}(G) = |E(G)|$ whenever `G.maxDegree ≤ B`. -/
theorem sum_Icc_edgeDegreeCount_eq_card_edgeFinset {B : ℕ} (hB : G.maxDegree ≤ B) :
    (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, edgeDegreeCount G i j) = G.edgeFinset.card := by
  simpa using (sum_edgeFinset_min_max_degree_eq_sum_Icc G hB (fun _ _ ↦ (1 : ℕ))).symm

/-- Partition of the edge set over `range (|V| + 1)`:
$\sum_{i \le j \le |V|} m_{ij}(G) = |E(G)|$. -/
theorem sum_edgeDegreeCount_eq_card_edgeFinset :
    (∑ i ∈ Finset.range (Fintype.card V + 1),
      ∑ j ∈ Finset.Ico i (Fintype.card V + 1), edgeDegreeCount G i j) = G.edgeFinset.card := by
  simpa using (sum_edgeFinset_min_max_degree_eq_sum_edgeDegreeCount G (fun _ _ ↦ (1 : ℕ))).symm

/-- Grouped-degree formula $I(G) = \sum_{1 \le i \le j \le B} m_{ij}(G) f(i, j)$ for any symmetric
degree weight `f : ℝ → ℝ → ℝ` and upper bound `G.maxDegree ≤ B`. -/
theorem degreeTopologicalIndex_eq_sum_Icc_edgeDegreeCount {B : ℕ} (hB : G.maxDegree ≤ B)
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y = f y x) :
    G.degreeTopologicalIndex f =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount G i j : ℝ) * f i j := by
  rw [G.degreeTopologicalIndex_eq_sum_edgeFinset f hf]
  have hcongr :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f (G.degree u) (G.degree v),
        fun _ _ ↦ hf _ _⟩ e) =
      ∑ e ∈ G.edgeFinset,
        f (edgeOrderedDegrees G e).1 (edgeOrderedDegrees G e).2 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, edgeOrderedDegrees_mk]
      rcases le_total (G.degree u) (G.degree v) with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv]
      · rw [min_eq_right hvu, max_eq_left hvu, hf]
  rw [hcongr, sum_edgeFinset_min_max_degree_eq_sum_Icc G hB (fun i j ↦ f i j)]
  simp [nsmul_eq_mul]

/-- Grouped-degree formula $I(G) = \sum_{i \le j \le |V|} m_{ij}(G) f(i, j)$ for any symmetric
degree weight `f : ℝ → ℝ → ℝ`. -/
theorem degreeTopologicalIndex_eq_sum_edgeDegreeCount
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y = f y x) :
    G.degreeTopologicalIndex f =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1), (edgeDegreeCount G i j : ℝ) * f i j := by
  rw [G.degreeTopologicalIndex_eq_sum_edgeFinset f hf]
  have hcongr :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f (G.degree u) (G.degree v),
        fun _ _ ↦ hf _ _⟩ e) =
      ∑ e ∈ G.edgeFinset,
        f (edgeOrderedDegrees G e).1 (edgeOrderedDegrees G e).2 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, edgeOrderedDegrees_mk]
      rcases le_total (G.degree u) (G.degree v) with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv]
      · rw [min_eq_right hvu, max_eq_left hvu, hf]
  rw [hcongr, sum_edgeFinset_min_max_degree_eq_sum_edgeDegreeCount G (fun i j ↦ f i j)]
  simp [nsmul_eq_mul]

/-- Grouped-degree formula for `SimpleGraph.edgeDegreeSum` over `1 ≤ i ≤ j ≤ B`. -/
theorem edgeDegreeSum_eq_sum_Icc_edgeDegreeCount {B : ℕ} (hB : G.maxDegree ≤ B)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (edgeDegreeCount G i j : ℝ) * w i j := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ w ⌊x⌋₊ ⌊y⌋₊
  have hf_symm : ∀ x y, f x y = f y x := fun x y ↦ hw ⌊x⌋₊ ⌊y⌋₊
  have hf_nat : ∀ i j : ℕ, f i j = w i j := fun i j ↦ by simp [f]
  have hbridge : G.edgeDegreeSum w hw = G.degreeTopologicalIndex f := by
    rw [G.degreeTopologicalIndex_eq_edgeDegreeSum f hf_symm]
    exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ (hf_nat _ _).symm
  rw [hbridge, degreeTopologicalIndex_eq_sum_Icc_edgeDegreeCount G hB f hf_symm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hf_nat]

end EdgeDegreeCount

section MPolynomial

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The bivariate $M$-polynomial $M(G; x, y) = \sum_{i \le j} m_{ij}(G) x^i y^j$ in `R[X][Y]`
(where `Polynomial.Bivariate.bivarX` represents $x$ and `Y` represents $y$). -/
noncomputable def mPolynomial (R : Type*) [Semiring R] : R[X][Y] :=
  ∑ i ∈ Finset.range (Fintype.card V + 1),
    ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
      Polynomial.monomial j (Polynomial.monomial i (edgeDegreeCount G i j : R))

lemma mPolynomial_def (R : Type*) [Semiring R] :
    mPolynomial G R =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          Polynomial.monomial j (Polynomial.monomial i (edgeDegreeCount G i j : R)) := by
  with_unfolding_all rfl

/-- For `i ≤ j`, the `(i, j)`-coefficient of `mPolynomial G R` is `(edgeDegreeCount G i j : R)`. -/
@[simp, grind =]
theorem coeff_coeff_mPolynomial_of_le (R : Type*) [Semiring R] {i j : ℕ} (hij : i ≤ j) :
    ((mPolynomial G R).coeff j).coeff i = (edgeDegreeCount G i j : R) := by
  rw [mPolynomial_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < Fintype.card V + 1
  · have hi : i ∈ Finset.range (Fintype.card V + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj]
      · intro hjmem
        exact absurd (Finset.mem_Ico.mpr ⟨hij, hj⟩) hjmem
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbj : b = j
      · simp [hbj, Polynomial.coeff_monomial, hai]
      · simp [hbj]
    · intro himem
      exact absurd hi himem
  · have hzero : edgeDegreeCount G i j = 0 :=
      edgeDegreeCount_eq_zero_of_card_le_right G i (by omega)
    rw [hzero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : b ≠ j := by
      have hb' := (Finset.mem_Ico.mp hb).2
      omega
    simp [hbj]

/-- For `j < i`, the `(i, j)`-coefficient of `mPolynomial G R` vanishes because $M(G; x, y)$ sums
only over ordered pairs $i \le j$. -/
@[simp, grind =]
theorem coeff_coeff_mPolynomial_of_lt (R : Type*) [Semiring R] {i j : ℕ} (hji : j < i) :
    ((mPolynomial G R).coeff j).coeff i = 0 := by
  rw [mPolynomial_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  have hab : a ≤ b := (Finset.mem_Ico.mp hb).1
  by_cases hj : j = b
  · subst hj
    have hai : a ≠ i := by omega
    simp [Polynomial.coeff_monomial, hai]
  · simp [Ne.symm hj]

@[simp, grind =]
theorem mPolynomial_bot (R : Type*) [Semiring R] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    mPolynomial (⊥ : SimpleGraph V) R = 0 := by
  simp [mPolynomial_def]

/-- Graph isomorphisms preserve the $M$-polynomial over any semiring `R`. -/
theorem Iso.mPolynomial_eq [Fintype W] {G₁ : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel H.Adj] (e : G₁ ≃g H) (R : Type*) [Semiring R] :
    mPolynomial G₁ R = mPolynomial H R := by
  ext j i
  rcases le_or_gt i j with hij | hji
  · simp [hij, Iso.edgeDegreeCount_eq e]
  · simp [hji]

/-- Representation of `mPolynomial G R` using `bivarX` and `Y` over `1 ≤ i ≤ j ≤ B` whenever
`G.maxDegree ≤ B`. -/
theorem mPolynomial_eq_sum_Icc (R : Type*) [CommSemiring R] {B : ℕ} (hB : G.maxDegree ≤ B) :
    mPolynomial G R =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        Polynomial.CC (edgeDegreeCount G i j : R) *
          (Polynomial.Bivariate.bivarX : R[X][Y]) ^ i * (Y : R[X][Y]) ^ j := by
  have hmon : ∀ (c : R) (i j : ℕ),
      Polynomial.CC c * (Polynomial.Bivariate.bivarX : R[X][Y]) ^ i * (Y : R[X][Y]) ^ j =
        Polynomial.monomial j (Polynomial.monomial i c) := by
    intro c i j
    rw [Polynomial.Bivariate.bivarX_def, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  ext q p
  simp_rw [hmon, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rcases le_or_gt p q with hpq | hqp
  · rw [coeff_coeff_mPolynomial_of_le G R hpq]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [edgeDegreeCount_zero_left, Nat.cast_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hip : i ≠ 0 := by omega
      by_cases hjq : j = q <;> simp [hjq, Polynomial.coeff_monomial, hip]
    · by_cases hqB : q ≤ B
      · have hpB : p ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        symm
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro j _ hjq
            simp [hjq]
          · intro hqmem
            exact absurd (Finset.mem_Icc.mpr ⟨hpq, hqB⟩) hqmem
        · intro i _ hip
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjq : j = q <;> simp [hjq, Polynomial.coeff_monomial, hip]
        · intro hpmem
          exact absurd hpB hpmem
      · have hzero : edgeDegreeCount G p q = 0 :=
          edgeDegreeCount_eq_zero_of_maxDegree_lt_right G p (by omega)
        rw [hzero, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
        have hjq : j ≠ q := by omega
        simp [hjq]
  · rw [coeff_coeff_mPolynomial_of_lt G R hqp]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases hjq : j = q
    · subst hjq
      have hip : i ≠ p := by omega
      simp [Polynomial.coeff_monomial, hip]
    · simp [hjq]

/-- Edge-by-edge expansion $M(G; x, y) = \sum_{uv \in E(G)} x^{\min(d_u, d_v)} y^{\max(d_u, d_v)}$.
-/
theorem mPolynomial_eq_sum_edgeFinset (R : Type*) [CommSemiring R] :
    mPolynomial G R =
      ∑ e ∈ G.edgeFinset,
        (Polynomial.Bivariate.bivarX : R[X][Y]) ^ (edgeOrderedDegrees G e).1 *
          (Y : R[X][Y]) ^ (edgeOrderedDegrees G e).2 := by
  rw [mPolynomial_eq_sum_Icc G R (maxDegree_le_card G),
    sum_edgeFinset_min_max_degree_eq_sum_Icc G (maxDegree_le_card G)
      (fun i j ↦ (Polynomial.Bivariate.bivarX : R[X][Y]) ^ i * (Y : R[X][Y]) ^ j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  simp [Polynomial.CC]

/-- Pointwise evaluation of `mPolynomial G R` over a commutative semiring. -/
theorem evalEval_mPolynomial {R : Type*} [CommSemiring R] (x y : R) :
    (mPolynomial G R).evalEval x y =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : R) * x ^ i * y ^ j := by
  rw [mPolynomial_def, Polynomial.evalEval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.evalEval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Polynomial.evalEval, Polynomial.eval_monomial, mul_assoc]

/-- Evaluating $M(G; x, y)$ at $(1, 1)$ recovers the number of edges $|E(G)|$. -/
@[simp, grind =]
theorem evalEval_mPolynomial_one_one {R : Type*} [CommSemiring R] :
    (mPolynomial G R).evalEval 1 1 = (G.edgeFinset.card : R) := by
  rw [evalEval_mPolynomial G 1 1]
  simp only [one_pow, mul_one, ← Nat.cast_sum]
  rw [sum_edgeDegreeCount_eq_card_edgeFinset G]

/-- Evaluating $M(G; 0, y)$ yields $0$ because every edge has positive endpoint degrees. -/
@[simp, grind =]
theorem evalEval_mPolynomial_zero_left {R : Type*} [CommSemiring R] (y : R) :
    (mPolynomial G R).evalEval 0 y = 0 := by
  rw [evalEval_mPolynomial G 0 y]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [zero_pow hi]

/-- Evaluating $M(G; x, 0)$ yields $0$ because every edge has positive endpoint degrees. -/
@[simp, grind =]
theorem evalEval_mPolynomial_zero_right {R : Type*} [CommSemiring R] (x : R) :
    (mPolynomial G R).evalEval x 0 = 0 := by
  rw [evalEval_mPolynomial G x 0]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- The real two-variable function $(x, y) \mapsto M(G; x, y)$ induced by `mPolynomial G ℝ`. -/
noncomputable def mPolyFun : ℝ → ℝ → ℝ :=
  fun x y ↦ (mPolynomial G ℝ).evalEval x y

lemma mPolyFun_def : mPolyFun G = fun x y ↦ (mPolynomial G ℝ).evalEval x y := by
  with_unfolding_all rfl

@[grind =]
theorem mPolyFun_apply (x y : ℝ) : mPolyFun G x y = (mPolynomial G ℝ).evalEval x y := by
  with_unfolding_all rfl

@[simp, grind =]
theorem mPolyFun_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    mPolyFun (⊥ : SimpleGraph V) = fun _ _ ↦ 0 := by
  ext x y
  simp [mPolyFun_apply]

end MPolynomial

section Witnesses

/-- Non-vacuity witness: a nontrivial graph with nonzero $M$-polynomial (`⊤ : SimpleGraph (Fin 3)`).
-/
theorem exists_nontrivial_mPolynomial_ne_zero :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      mPolynomial G ℤ ≠ 0 := by
  refine ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance, ?_⟩
  intro h
  have hc := congrArg (fun p : ℤ[X][Y] ↦ (p.coeff 2).coeff 2) h
  rw [coeff_coeff_mPolynomial_of_le _ ℤ (le_refl 2)] at hc
  simp only [Polynomial.coeff_zero] at hc
  have hm22 : edgeDegreeCount (⊤ : SimpleGraph (Fin 3)) 2 2 = 3 := by
    rw [edgeDegreeCount_def]
    decide
  rw [hm22] at hc
  norm_num at hc

/-- Negative witness: a nontrivial graph with zero $M$-polynomial (`⊥ : SimpleGraph (Fin 3)`). -/
theorem exists_nontrivial_mPolynomial_eq_zero :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      mPolynomial G ℤ = 0 :=
  ⟨Fin 3, inferInstance, inferInstance, ⊥, inferInstance, mPolynomial_bot ℤ⟩

end Witnesses

end PaperLib.SimpleGraph
