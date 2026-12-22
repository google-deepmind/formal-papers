module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Real

/-!
# Fractional Metric Dimension and Fractional Edge Metric Dimension of Simple Graphs

This module develops vertex and edge resolving sets, resolving functions, edge resolving functions,
fractional metric dimension `SimpleGraph.fractionalMetricDim`, and fractional edge metric dimension
`SimpleGraph.fractionalEdgeMetricDim` on canonical `Mathlib` `SimpleGraph` carriers:

1. **Vertex and edge resolving sets**: `SimpleGraph.vertexResolvingSet`,
   `SimpleGraph.edgeResolvingSet`, and their finite versions `SimpleGraph.vertexResolvingFinset`
   and `SimpleGraph.edgeResolvingFinset`, defined unconditionally via `SimpleGraph.edist` and
   `SimpleGraph.edgeEDist` (preventing disconnected `dist = 0` degeneracy), with connected `dist`
   reductions, symmetry, nonemptiness (`≥ 2` elements for distinct pairs), isomorphism invariance,
   and `SimpleGraph.Connected.nontrivial_edgeSet_of_exists_three_ne`.
2. **Resolving functions and fractional dimensions**: `SimpleGraph.IsResolvingFun`,
   `SimpleGraph.IsEdgeResolvingFun`, `SimpleGraph.fractionalMetricDim`, and
   `SimpleGraph.fractionalEdgeMetricDim`, including `0`-`1` indicator bridges to integral metric and
   edge metric generators, compactness attainment (`IsCompact.exists_isMinOn`), universal bounds
   `1 ≤ dim_f ≤ |V|/2` (for nontrivial finite graphs) and `1 ≤ edim_f ≤ |V|/2` (for finite
   connected graphs on `≥ 3` vertices, or `[Nontrivial G.edgeSet]`), integral upper bounds
   `dim_f ≤ dim` and `edim_f ≤ edim`, and graph-isomorphism invariance.
3. **Twin sum bounds and LP pair-sum inequality**: exact resolving-set formulas for twins,
   `SimpleGraph.IsResolvingFun.one_le_add_of_isTwin`,
   `SimpleGraph.IsEdgeResolvingFun.one_le_add_of_common_neighbor_of_isTwin`,
   `SimpleGraph.Connected.one_le_add_of_isEdgeResolvingFun_of_isTwin` (requiring `3 ≤ |V|`), and
   the double-counting inequality `SimpleGraph.half_card_le_sum_of_forall_one_le_add`.
4. **Sharpness and benchmark witnesses**: exact evaluations on `K₂` (`dim_f = 1`,
   `edim_f = 0`, exhibiting sharpness of `3 ≤ |V|` in the edge-metric twin bound) and `K₃`
   (`dim_f = edim_f = 3/2`).

## Main declarations

* `SimpleGraph.vertexResolvingSet`, `SimpleGraph.edgeResolvingSet`,
  `SimpleGraph.vertexResolvingFinset`, `SimpleGraph.edgeResolvingFinset`.
* `SimpleGraph.Connected.nontrivial_edgeSet_of_exists_three_ne`,
  `SimpleGraph.Connected.nontrivial_edgeSet_of_three_le_natCard`,
  `SimpleGraph.Connected.nontrivial_edgeSet_of_three_le_card`.
* `SimpleGraph.IsResolvingFun`, `SimpleGraph.fractionalMetricDim`,
  `SimpleGraph.exists_isMin_sum_unitCube_of_two_le_card`,
  `SimpleGraph.exists_isResolvingFun_sum_eq_fractionalMetricDim`,
  `SimpleGraph.one_le_fractionalMetricDim_of_nontrivial`,
  `SimpleGraph.fractionalMetricDim_le_half_card`, `SimpleGraph.fractionalMetricDim_le_metricDim`,
  `SimpleGraph.Iso.fractionalMetricDim_eq`.
* `SimpleGraph.IsEdgeResolvingFun`, `SimpleGraph.fractionalEdgeMetricDim`,
  `SimpleGraph.exists_isEdgeResolvingFun_sum_eq_fractionalEdgeMetricDim`,
  `SimpleGraph.one_le_fractionalEdgeMetricDim_of_nontrivial_edgeSet`,
  `SimpleGraph.Connected.one_le_fractionalEdgeMetricDim_of_three_le_card`,
  `SimpleGraph.fractionalEdgeMetricDim_le_half_card`,
  `SimpleGraph.fractionalEdgeMetricDim_le_edgeMetricDim`,
  `SimpleGraph.Iso.fractionalEdgeMetricDim_eq`.
* `SimpleGraph.IsTwin.vertexResolvingSet_eq`, `SimpleGraph.IsResolvingFun.one_le_add_of_isTwin`,
  `SimpleGraph.IsEdgeResolvingFun.one_le_add_of_common_neighbor_of_isTwin`,
  `SimpleGraph.Connected.one_le_add_of_isEdgeResolvingFun_of_isTwin`,
  `SimpleGraph.half_card_le_sum_of_forall_one_le_add`.
* Witnesses: `SimpleGraph.fractionalMetricDim_completeGraph_fin_two`,
  `SimpleGraph.fractionalEdgeMetricDim_completeGraph_fin_two`,
  `SimpleGraph.not_one_le_add_isEdgeResolvingFun_completeGraph_fin_two`,
  `SimpleGraph.fractionalMetricDim_completeGraph_fin_three`,
  `SimpleGraph.fractionalEdgeMetricDim_completeGraph_fin_three`.

## References

* G. Chartrand, L. Eroh, M. A. Johnson, O. R. Oellermann, "Resolvability in graphs and the metric
  dimension of a graph", *Discrete Applied Mathematics* 105 (2000), 99–113.
* S. Arumugam, V. Mathew, "The fractional metric dimension of graphs", *Discrete Mathematics* 312
  (2012), 1584–1590.
* M. Feng, B. Lv, K. Wang, "On the fractional metric dimension of graphs", *Discrete Applied
  Mathematics* 170 (2014), 55–63.
* A. Kelenc, N. Tratnik, I. G. Yero, "Uniquely identifying the edges of a graph: The edge metric
  dimension", *Discrete Applied Mathematics* 251 (2018), 204–220.
* Eunjeong Yi, *On the edge dimension and fractional edge dimension of graphs*, arXiv:2103.07375
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex and Edge Resolving Sets -/

section ResolvingSets

variable {V W : Type*}

/-- The vertex resolving set `R_v{x, y}` of all vertices `z` having distinct extended distances
to `x` and `y` in `G`. -/
@[expose] def vertexResolvingSet (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | G.edist z x ≠ G.edist z y}

/-- Definitional expansion of `SimpleGraph.vertexResolvingSet`. -/
theorem vertexResolvingSet_def (G : SimpleGraph V) (x y : V) :
    G.vertexResolvingSet x y = {z : V | G.edist z x ≠ G.edist z y} := rfl

/-- Membership characterization for `SimpleGraph.vertexResolvingSet`. -/
@[simp, grind =] theorem mem_vertexResolvingSet_iff (G : SimpleGraph V) (x y z : V) :
    z ∈ G.vertexResolvingSet x y ↔ G.edist z x ≠ G.edist z y := Iff.rfl

/-- `SimpleGraph.vertexResolvingSet` is symmetric in `x` and `y`. -/
theorem vertexResolvingSet_comm (G : SimpleGraph V) (x y : V) :
    G.vertexResolvingSet x y = G.vertexResolvingSet y x := by
  ext z; simp [ne_comm]

/-- Any vertex `x ≠ y` belongs to `G.vertexResolvingSet x y`. -/
theorem self_mem_vertexResolvingSet_of_ne (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    x ∈ G.vertexResolvingSet x y := by
  simp [(edist_pos_of_ne hxy).ne]

/-- Any vertex `y ≠ x` belongs to `G.vertexResolvingSet x y`. -/
theorem right_mem_vertexResolvingSet_of_ne (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    y ∈ G.vertexResolvingSet x y := by
  rw [vertexResolvingSet_comm]; exact G.self_mem_vertexResolvingSet_of_ne hxy.symm

/-- For distinct `x ≠ y`, `G.vertexResolvingSet x y` is nonempty. -/
theorem nonempty_vertexResolvingSet_of_ne (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    (G.vertexResolvingSet x y).Nonempty :=
  ⟨x, G.self_mem_vertexResolvingSet_of_ne hxy⟩

/-- On a connected graph, membership in `G.vertexResolvingSet x y` is checked via `G.dist`. -/
theorem Connected.mem_vertexResolvingSet_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (x y z : V) : z ∈ G.vertexResolvingSet x y ↔ G.dist z x ≠ G.dist z y := by
  rw [mem_vertexResolvingSet_iff, ← (hconn z x).coe_dist_eq_edist,
    ← (hconn z y).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- Graph isomorphisms preserve membership in `vertexResolvingSet`. -/
theorem Iso.mem_vertexResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (x y z : V) :
    f z ∈ H.vertexResolvingSet (f x) (f y) ↔ z ∈ G.vertexResolvingSet x y := by
  rw [SimpleGraph.mem_vertexResolvingSet_iff, SimpleGraph.mem_vertexResolvingSet_iff,
    f.edist_eq, f.edist_eq]

/-- A set `S` is a metric generator iff it intersects `G.vertexResolvingSet x y` for every
`x ≠ y`. -/
theorem isMetricGenerator_iff_vertexResolvingSet (G : SimpleGraph V) (S : Set V) :
    G.IsMetricGenerator S ↔ ∀ ⦃x y : V⦄, x ≠ y → (S ∩ G.vertexResolvingSet x y).Nonempty := by
  simp [isMetricGenerator_def, Set.Nonempty, mem_vertexResolvingSet_iff]

/-- The edge resolving set `R_e{e₁, e₂}` of all vertices `z` having distinct extended distances
to `e₁` and `e₂` in `G`. -/
@[expose] def edgeResolvingSet (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Set V :=
  {z : V | G.edgeEDist z e₁ ≠ G.edgeEDist z e₂}

/-- Definitional expansion of `SimpleGraph.edgeResolvingSet`. -/
theorem edgeResolvingSet_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    G.edgeResolvingSet e₁ e₂ = {z : V | G.edgeEDist z e₁ ≠ G.edgeEDist z e₂} := rfl

/-- Membership characterization for `SimpleGraph.edgeResolvingSet`. -/
@[simp, grind =] theorem mem_edgeResolvingSet_iff (G : SimpleGraph V) (e₁ e₂ : Sym2 V) (z : V) :
    z ∈ G.edgeResolvingSet e₁ e₂ ↔ G.edgeEDist z e₁ ≠ G.edgeEDist z e₂ := Iff.rfl

/-- `SimpleGraph.edgeResolvingSet` is symmetric in `e₁` and `e₂`. -/
theorem edgeResolvingSet_comm (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    G.edgeResolvingSet e₁ e₂ = G.edgeResolvingSet e₂ e₁ := by
  ext z; simp [ne_comm]

/-- Any vertex incident to `e₁` and not incident to `e₂` belongs to `G.edgeResolvingSet e₁ e₂`. -/
theorem mem_edgeResolvingSet_of_mem_notMem (G : SimpleGraph V) {v : V} {e₁ e₂ : Sym2 V}
    (hv₁ : v ∈ e₁) (hv₂ : v ∉ e₂) : v ∈ G.edgeResolvingSet e₁ e₂ := by
  rw [mem_edgeResolvingSet_iff, (G.edgeEDist_eq_zero_iff).mpr hv₁]
  exact fun h ↦ hv₂ ((G.edgeEDist_eq_zero_iff).mp h.symm)

private lemma exists_mem_notMem_sym2_of_ne {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) : ∃ v : V, v ∈ e₁.val ∧ v ∉ e₂.val := by
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      by_contra hnot
      push Not at hnot
      obtain rfl | rfl := Sym2.mem_iff.mp (hnot a (by simp)) <;>
        obtain rfl | rfl := Sym2.mem_iff.mp (hnot b (by simp))
      · exact hs₁.ne rfl
      · exact hne rfl
      · exact hne (Subtype.ext Sym2.eq_swap)
      · exact hs₁.ne rfl

/-- For distinct edges `e₁ ≠ e₂`, `G.edgeResolvingSet e₁.1 e₂.1` is nonempty. -/
theorem nonempty_edgeResolvingSet_of_ne {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (he : e₁ ≠ e₂) :
    (G.edgeResolvingSet e₁.val e₂.val).Nonempty :=
  let ⟨v, hv₁, hv₂⟩ := exists_mem_notMem_sym2_of_ne he
  ⟨v, G.mem_edgeResolvingSet_of_mem_notMem hv₁ hv₂⟩

/-- On a connected graph, membership in `G.edgeResolvingSet e₁ e₂` is checked via `G.edgeDist`. -/
theorem Connected.mem_edgeResolvingSet_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (e₁ e₂ : Sym2 V) (z : V) :
    z ∈ G.edgeResolvingSet e₁ e₂ ↔ G.edgeDist z e₁ ≠ G.edgeDist z e₂ := by
  rw [mem_edgeResolvingSet_iff, ← hconn.coe_edgeDist_eq_edgeEDist z e₁,
    ← hconn.coe_edgeDist_eq_edgeEDist z e₂, Nat.cast_injective.ne_iff]

/-- Graph isomorphisms preserve membership in `edgeResolvingSet`. -/
theorem Iso.mem_edgeResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e₁ e₂ : Sym2 V) (z : V) :
    f z ∈ H.edgeResolvingSet (e₁.map f) (e₂.map f) ↔ z ∈ G.edgeResolvingSet e₁ e₂ := by
  rw [SimpleGraph.mem_edgeResolvingSet_iff, SimpleGraph.mem_edgeResolvingSet_iff,
    f.edgeEDist_map, f.edgeEDist_map]

/-- A set `S` is an edge metric generator iff it intersects `G.edgeResolvingSet e₁.1 e₂.1` for
every pair of distinct edges `e₁ ≠ e₂`. -/
theorem isEdgeMetricGenerator_iff_edgeResolvingSet (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricGenerator S ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → (S ∩ G.edgeResolvingSet e₁.val e₂.val).Nonempty := by
  simp [isEdgeMetricGenerator_def, Set.Nonempty, mem_edgeResolvingSet_iff]

/-- A connected graph containing three pairwise distinct vertices has at least two edges. -/
theorem Connected.nontrivial_edgeSet_of_exists_three_ne {G : SimpleGraph V} (hconn : G.Connected)
    (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) : Nontrivial G.edgeSet := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
  obtain ⟨p⟩ := hconn a b
  obtain ⟨y, hay, q, _⟩ : ∃ (y : V) (hay : G.Adj a y) (q : G.Walk y b), p = Walk.cons hay q := by
    cases p with
    | nil => exact (hab rfl).elim
    | cons hadj q => exact ⟨_, hadj, q, rfl⟩
  obtain ⟨w, hwa, hwy⟩ : ∃ w : V, w ≠ a ∧ w ≠ y := by
    by_cases hca : c = a
    · subst hca; exact ⟨b, hab.symm, fun h ↦ by subst h; exact hac rfl⟩
    · by_cases hcy : c = y
      · subst hcy
        exact ⟨b, hab.symm, fun h ↦ hbc (by subst h; rfl)⟩
      · exact ⟨c, hca, hcy⟩
  obtain ⟨q'⟩ := hconn a w
  obtain ⟨d, _, hd_in, hd_out⟩ := q'.exists_boundary_dart ({a, y} : Set V) (by simp)
    (by simp [hwa, hwy])
  let e₁ : G.edgeSet := ⟨s(a, y), hay⟩
  let e₂ : G.edgeSet := ⟨s(d.fst, d.snd), d.adj⟩
  refine ⟨⟨e₁, e₂, fun heq ↦ hd_out ?_⟩⟩
  have hmem : d.snd ∈ e₂.val := Sym2.mem_mk_right d.fst d.snd
  rw [← heq] at hmem
  rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp

/-- A connected graph with `3 ≤ Nat.card V` has at least two distinct edges. -/
theorem Connected.nontrivial_edgeSet_of_three_le_natCard {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) : Nontrivial G.edgeSet := by
  have hfin : Finite V := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have h0 := @Nat.card_eq_zero_of_infinite V hinf
    omega
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  exact hconn.nontrivial_edgeSet_of_exists_three_ne ⟨a, b, c, hab, hbc, hac⟩

/-- A finite connected graph with `3 ≤ Fintype.card V` has at least two distinct edges. -/
theorem Connected.nontrivial_edgeSet_of_three_le_card [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) : Nontrivial G.edgeSet :=
  hconn.nontrivial_edgeSet_of_three_le_natCard (by simpa [Nat.card_eq_fintype_card] using hcard)

end ResolvingSets

/-! ### 2. Resolving Functions and Fractional Metric / Edge Metric Dimensions -/

section FractionalMetricDimension

variable {V W : Type*} [Fintype V]

/-- Finite vertex resolving set `R_v{x, y}` as a `Finset V`. -/
@[expose] noncomputable def vertexResolvingFinset (G : SimpleGraph V) (x y : V) : Finset V :=
  (Set.toFinite (G.vertexResolvingSet x y)).toFinset

/-- Definitional expansion of `SimpleGraph.vertexResolvingFinset`. -/
theorem vertexResolvingFinset_def (G : SimpleGraph V) (x y : V) :
    G.vertexResolvingFinset x y = (Set.toFinite (G.vertexResolvingSet x y)).toFinset := rfl

/-- Membership characterization for `SimpleGraph.vertexResolvingFinset`. -/
@[simp, grind =] theorem mem_vertexResolvingFinset_iff (G : SimpleGraph V) (x y z : V) :
    z ∈ G.vertexResolvingFinset x y ↔ G.edist z x ≠ G.edist z y := by
  simp [vertexResolvingFinset]

/-- `SimpleGraph.vertexResolvingFinset` is symmetric in `x` and `y`. -/
theorem vertexResolvingFinset_comm (G : SimpleGraph V) (x y : V) :
    G.vertexResolvingFinset x y = G.vertexResolvingFinset y x := by
  ext z; simp [ne_comm]

/-- For distinct `x ≠ y`, `G.vertexResolvingFinset x y` has cardinality at least `2`. -/
theorem two_le_card_vertexResolvingFinset_of_ne (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    2 ≤ (G.vertexResolvingFinset x y).card := by
  classical
  have hsub : ({x, y} : Finset V) ⊆ G.vertexResolvingFinset x y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · simp [(G.edist_pos_of_ne hxy).ne]
    · simp [Finset.mem_singleton.mp hzy, (G.edist_pos_of_ne hxy.symm).ne.symm]
  simpa [Finset.card_pair hxy] using Finset.card_le_card hsub

/-- Finite edge resolving set `R_e{e₁, e₂}` as a `Finset V`. -/
@[expose] noncomputable def edgeResolvingFinset (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Finset V :=
  (Set.toFinite (G.edgeResolvingSet e₁ e₂)).toFinset

/-- Definitional expansion of `SimpleGraph.edgeResolvingFinset`. -/
theorem edgeResolvingFinset_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    G.edgeResolvingFinset e₁ e₂ = (Set.toFinite (G.edgeResolvingSet e₁ e₂)).toFinset := rfl

/-- Membership characterization for `SimpleGraph.edgeResolvingFinset`. -/
@[simp, grind =] theorem mem_edgeResolvingFinset_iff (G : SimpleGraph V) (e₁ e₂ : Sym2 V)
    (z : V) : z ∈ G.edgeResolvingFinset e₁ e₂ ↔ G.edgeEDist z e₁ ≠ G.edgeEDist z e₂ := by
  simp [edgeResolvingFinset]

/-- `SimpleGraph.edgeResolvingFinset` is symmetric in `e₁` and `e₂`. -/
theorem edgeResolvingFinset_comm (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    G.edgeResolvingFinset e₁ e₂ = G.edgeResolvingFinset e₂ e₁ := by
  ext z; simp [ne_comm]

/-- For distinct edges `e₁ ≠ e₂`, `G.edgeResolvingFinset e₁.1 e₂.1` has cardinality at least `2`. -/
theorem two_le_card_edgeResolvingFinset_of_ne {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (he : e₁ ≠ e₂) : 2 ≤ (G.edgeResolvingFinset e₁.val e₂.val).card := by
  classical
  obtain ⟨v₁, hv₁₁, hv₁₂⟩ := exists_mem_notMem_sym2_of_ne he
  obtain ⟨v₂, hv₂₂, hv₂₁⟩ := exists_mem_notMem_sym2_of_ne he.symm
  have hne : v₁ ≠ v₂ := fun h ↦ hv₁₂ (h ▸ hv₂₂)
  have hsub : ({v₁, v₂} : Finset V) ⊆ G.edgeResolvingFinset e₁.val e₂.val := by
    intro z hz
    rw [mem_edgeResolvingFinset_iff, ← G.mem_edgeResolvingSet_iff]
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact G.mem_edgeResolvingSet_of_mem_notMem hv₁₁ hv₁₂
    · rw [Finset.mem_singleton.mp hz2, G.edgeResolvingSet_comm]
      exact G.mem_edgeResolvingSet_of_mem_notMem hv₂₂ hv₂₁
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- A function `g : V → ℝ` is a *resolving function* of `G` if `g v ∈ [0, 1]` for every `v` and
`∑ z ∈ R_v{x, y}, g z ≥ 1` for every pair of distinct vertices `x ≠ y`. -/
@[expose] def IsResolvingFun (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧ ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ ∑ z ∈ G.vertexResolvingFinset x y, g z

/-- Definitional expansion of `SimpleGraph.IsResolvingFun`. -/
theorem isResolvingFun_def (G : SimpleGraph V) (g : V → ℝ) :
    G.IsResolvingFun g ↔
      (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ ∑ z ∈ G.vertexResolvingFinset x y, g z := Iff.rfl

/-- Unfolding characterization of `SimpleGraph.IsResolvingFun`. -/
theorem isResolvingFun_iff {G : SimpleGraph V} {g : V → ℝ} :
    G.IsResolvingFun g ↔
      (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ ∑ z ∈ G.vertexResolvingFinset x y, g z := Iff.rfl

theorem IsResolvingFun.nonneg {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsResolvingFun g) (v : V) :
    0 ≤ g v := (hg.1 v).1

theorem IsResolvingFun.le_one {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsResolvingFun g) (v : V) :
    g v ≤ 1 := (hg.1 v).2

theorem IsResolvingFun.one_le_sum {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsResolvingFun g)
    {x y : V} (hxy : x ≠ y) : 1 ≤ ∑ z ∈ G.vertexResolvingFinset x y, g z := hg.2 hxy

theorem IsResolvingFun.sum_nonneg {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsResolvingFun g) :
    0 ≤ ∑ v : V, g v := Finset.sum_nonneg fun v _ ↦ hg.nonneg v

/-- Any function `h : V → [0, 1]` pointwise above a resolving function `g` is a resolving
function. -/
theorem IsResolvingFun.mono {G : SimpleGraph V} {g h : V → ℝ} (hg : G.IsResolvingFun g)
    (hle : ∀ v : V, g v ≤ h v) (hle1 : ∀ v : V, h v ≤ 1) : G.IsResolvingFun h :=
  ⟨fun v ↦ ⟨(hg.nonneg v).trans (hle v), hle1 v⟩,
    fun _ _ hxy ↦ (hg.one_le_sum hxy).trans (Finset.sum_le_sum fun v _ ↦ hle v)⟩

/-- The constant function `1/2` is always a resolving function. -/
theorem isResolvingFun_const_half (G : SimpleGraph V) : G.IsResolvingFun (fun _ ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x y hxy ↦ by
    have hcard : (2 : ℝ) ≤ ((G.vertexResolvingFinset x y).card : ℝ) := by
      exact_mod_cast G.two_le_card_vertexResolvingFinset_of_ne hxy
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith⟩

/-- The constant function `1` is always a resolving function. -/
theorem isResolvingFun_const_one (G : SimpleGraph V) : G.IsResolvingFun (fun _ ↦ (1 : ℝ)) :=
  (isResolvingFun_const_half G).mono (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)

/-- A `0`-`1` indicator function on a finset `S` is a resolving function iff `S` is a metric
generator. -/
theorem isResolvingFun_indicator_iff (G : SimpleGraph V) (S : Finset V) :
    G.IsResolvingFun (fun v ↦ by classical exact if v ∈ S then (1 : ℝ) else 0) ↔
      G.IsMetricGenerator (S : Set V) := by
  classical
  have hbnd : ∀ v : V, 0 ≤ (if v ∈ S then (1 : ℝ) else 0) ∧
      (if v ∈ S then (1 : ℝ) else 0) ≤ 1 := fun v ↦ by split_ifs <;> norm_num
  have hsum : ∀ x y : V,
      ∑ z ∈ G.vertexResolvingFinset x y, (if z ∈ S then (1 : ℝ) else 0) =
        ((G.vertexResolvingFinset x y ∩ S).card : ℝ) := fun x y ↦ by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ⟨hbnd, fun x y hxy ↦ ?_⟩⟩
  · have hpos : (0 : ℝ) < ((G.vertexResolvingFinset x y ∩ S).card : ℝ) := by
      have h1 := h.one_le_sum hxy
      rw [hsum] at h1
      linarith
    have hcard : 0 < (G.vertexResolvingFinset x y ∩ S).card := by exact_mod_cast hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_inter, mem_vertexResolvingFinset_iff] at hv
    exact ⟨v, hv.2, hv.1⟩
  · rw [hsum]
    obtain ⟨v, hvS, hdiff⟩ := h hxy
    have hpos : 0 < (G.vertexResolvingFinset x y ∩ S).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
        ⟨(mem_vertexResolvingFinset_iff G x y v).mpr hdiff, hvS⟩⟩
    exact_mod_cast hpos

/-- On a connected finite graph, `IsResolvingFun` can be checked using `G.dist`. -/
theorem Connected.isResolvingFun_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (g : V → ℝ) :
    G.IsResolvingFun g ↔
      (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y →
          1 ≤ ∑ z ∈ (Finset.univ.filter fun w ↦ G.dist w x ≠ G.dist w y), g z := by
  classical
  have hfilt : ∀ x y : V,
      G.vertexResolvingFinset x y = Finset.univ.filter fun w ↦ G.dist w x ≠ G.dist w y := by
    intro x y; ext w
    rw [mem_vertexResolvingFinset_iff, Finset.mem_filter]
    simpa [Finset.mem_univ] using (hconn.mem_vertexResolvingSet_iff_dist x y w)
  simp only [isResolvingFun_def, hfilt]

/-- Graph isomorphisms preserve `IsResolvingFun`. -/
theorem Iso.isResolvingFun_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (g : W → ℝ) : H.IsResolvingFun g ↔ G.IsResolvingFun (g ∘ f) := by
  classical
  have himg : ∀ x y : V,
      H.vertexResolvingFinset (f x) (f y) = (G.vertexResolvingFinset x y).image f := by
    intro x y; ext w; simp only [mem_vertexResolvingFinset_iff, Finset.mem_image]
    refine ⟨fun h ↦ ⟨f.symm w, ?_, f.apply_symm_apply w⟩, ?_⟩
    · have h' := (f.mem_vertexResolvingSet_iff x y (f.symm w)).mp
        (by simpa [mem_vertexResolvingSet_iff] using h)
      simpa using h'
    · rintro ⟨z, hz, rfl⟩
      simpa [mem_vertexResolvingSet_iff] using (f.mem_vertexResolvingSet_iff x y z).mpr hz
  refine ⟨fun h ↦ ⟨fun v ↦ h.1 (f v), fun x y hxy ↦ ?_⟩,
    fun h ↦ ⟨fun w ↦ f.apply_symm_apply w ▸ h.1 (f.symm w), fun x y hxy ↦ ?_⟩⟩
  · have h1 := h.one_le_sum (f.injective.ne hxy)
    rw [himg, Finset.sum_image (fun _ _ _ _ h' ↦ f.injective h')] at h1
    exact h1
  · have h1 := h.one_le_sum (f.symm.injective.ne hxy)
    have heq := himg (f.symm x) (f.symm y)
    simp only [f.apply_symm_apply] at heq
    rw [heq, Finset.sum_image (fun _ _ _ _ h' ↦ f.injective h')]
    exact h1

/-- The *fractional metric dimension* `dim_f(G)` of a finite simple graph `G`. -/
@[expose] noncomputable def fractionalMetricDim (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ g : V → ℝ, G.IsResolvingFun g ∧ ∑ v : V, g v = w}

/-- Definitional expansion of `SimpleGraph.fractionalMetricDim`. -/
theorem fractionalMetricDim_def (G : SimpleGraph V) :
    G.fractionalMetricDim =
      sInf {w : ℝ | ∃ g : V → ℝ, G.IsResolvingFun g ∧ ∑ v : V, g v = w} := rfl

/-- General lower-bound principle for `SimpleGraph.fractionalMetricDim`. -/
theorem le_fractionalMetricDim_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ g : V → ℝ, G.IsResolvingFun g → c ≤ ∑ v : V, g v) :
    c ≤ G.fractionalMetricDim := by
  refine le_csInf ⟨∑ _ : V, (1 / 2 : ℝ), fun _ ↦ 1 / 2, isResolvingFun_const_half G, rfl⟩ ?_
  rintro w ⟨g, hg, rfl⟩; exact h g hg

/-- The fractional metric dimension of a finite graph is nonnegative. -/
theorem fractionalMetricDim_nonneg (G : SimpleGraph V) : 0 ≤ G.fractionalMetricDim :=
  le_fractionalMetricDim_of_forall fun _ hg ↦ hg.sum_nonneg

/-- Any resolving function yields an upper bound on `G.fractionalMetricDim`. -/
theorem fractionalMetricDim_le_sum {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsResolvingFun g) :
    G.fractionalMetricDim ≤ ∑ v : V, g v :=
  csInf_le ⟨0, by rintro _ ⟨g', hg', rfl⟩; exact hg'.sum_nonneg⟩ ⟨g, hg, rfl⟩

omit [Fintype V] in
private lemma continuous_finset_sum_eval (S : Finset V) :
    Continuous (fun g : V → ℝ ↦ ∑ v ∈ S, g v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_apply a).add ih

private lemma exists_optimal_in_box {P : (V → ℝ) → Prop} (hclosed : IsClosed {g : V → ℝ | P g})
    (hsub : ∀ g, P g → ∀ v, g v ∈ Set.Icc (0 : ℝ) 1) (hne : ∃ g, P g) :
    ∃ g : V → ℝ, P g ∧ (∀ g' : V → ℝ, P g' → ∑ v : V, g v ≤ ∑ v : V, g' v) := by
  have hcomp_box : IsCompact (Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub_box : {g : V → ℝ | P g} ⊆ Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1 :=
    fun g hg v _ ↦ hsub g hg v
  have hcomp : IsCompact {g : V → ℝ | P g} := hcomp_box.of_isClosed_subset hclosed hsub_box
  obtain ⟨g₀, hg₀, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuous_finset_sum_eval Finset.univ).continuousOn
  exact ⟨g₀, hg₀, fun g' hg' ↦ hmin hg'⟩

/-- General compactness attainment on `[0, 1]^V` for any family of resolving sets `R : ι → Finset V`
of cardinality at least `2`. -/
theorem exists_isMin_sum_unitCube_of_two_le_card {ι : Type*} (R : ι → Finset V)
    (hcard : ∀ i : ι, 2 ≤ (R i).card) :
    ∃ g : V → ℝ, ((∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧ ∀ i : ι, 1 ≤ ∑ z ∈ R i, g z) ∧
      (∀ g' : V → ℝ, ((∀ v : V, 0 ≤ g' v ∧ g' v ≤ 1) ∧ ∀ i : ι, 1 ≤ ∑ z ∈ R i, g' z) →
        ∑ v : V, g v ≤ ∑ v : V, g' v) := by
  have h1 : IsClosed {g : V → ℝ | ∀ v : V, 0 ≤ g v ∧ g v ≤ 1} := by
    rw [show {g : V → ℝ | ∀ v : V, 0 ≤ g v ∧ g v ≤ 1} =
        ⋂ v : V, ({g : V → ℝ | 0 ≤ g v} ∩ {g : V → ℝ | g v ≤ 1}) by ext g; simp]
    exact isClosed_iInter fun v ↦
      (isClosed_le continuous_const (continuous_apply v)).inter
        (isClosed_le (continuous_apply v) continuous_const)
  have h2 : IsClosed {g : V → ℝ | ∀ i : ι, 1 ≤ ∑ z ∈ R i, g z} := by
    rw [show {g : V → ℝ | ∀ i : ι, 1 ≤ ∑ z ∈ R i, g z} =
        ⋂ i : ι, {g : V → ℝ | 1 ≤ ∑ z ∈ R i, g z} by ext g; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_finset_sum_eval (R i))
  have hclosed :
      IsClosed {g : V → ℝ | (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧ ∀ i : ι, 1 ≤ ∑ z ∈ R i, g z} :=
    h1.inter h2
  have hhalf : (∀ v : V, 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
      ∀ i : ι, 1 ≤ ∑ _z ∈ R i, (1 / 2 : ℝ) :=
    ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun i ↦ by
      have hc : (2 : ℝ) ≤ ((R i).card : ℝ) := by exact_mod_cast hcard i
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith⟩
  exact exists_optimal_in_box hclosed (fun _ hg v ↦ hg.1 v) ⟨fun _ ↦ 1 / 2, hhalf⟩

/-- Compactness attainment: every finite simple graph admits an optimal resolving function
attaining `G.fractionalMetricDim`. -/
theorem exists_isResolvingFun_sum_eq_fractionalMetricDim (G : SimpleGraph V) :
    ∃ g : V → ℝ, G.IsResolvingFun g ∧ ∑ v : V, g v = G.fractionalMetricDim := by
  let R : {p : V × V // p.1 ≠ p.2} → Finset V :=
    fun p ↦ G.vertexResolvingFinset p.val.1 p.val.2
  obtain ⟨g, ⟨hg1, hg2⟩, hmin⟩ := exists_isMin_sum_unitCube_of_two_le_card R
    fun p ↦ G.two_le_card_vertexResolvingFinset_of_ne p.property
  have hg : G.IsResolvingFun g := ⟨hg1, fun x y hxy ↦ hg2 ⟨(x, y), hxy⟩⟩
  refine ⟨g, hg, le_antisymm (le_fractionalMetricDim_of_forall fun g' hg' ↦ ?_)
    (fractionalMetricDim_le_sum hg)⟩
  exact hmin g' ⟨hg'.1, fun p ↦ hg'.2 p.property⟩

/-- Every nontrivial finite graph has `1 ≤ G.fractionalMetricDim`. -/
theorem one_le_fractionalMetricDim_of_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.fractionalMetricDim := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  refine le_fractionalMetricDim_of_forall fun g hg ↦ (hg.one_le_sum hxy).trans ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ hg.nonneg v

/-- Every finite graph satisfies `G.fractionalMetricDim ≤ Fintype.card V / 2`. -/
theorem fractionalMetricDim_le_half_card (G : SimpleGraph V) :
    G.fractionalMetricDim ≤ (Fintype.card V : ℝ) / 2 := by
  refine (fractionalMetricDim_le_sum (isResolvingFun_const_half G)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- On any finite graph, `G.fractionalMetricDim ≤ G.metricDim`. -/
theorem fractionalMetricDim_le_metricDim (G : SimpleGraph V) :
    G.fractionalMetricDim ≤ (G.metricDim : ℝ) := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  have hg := (G.isResolvingFun_indicator_iff S).mpr hS
  refine (fractionalMetricDim_le_sum hg).trans_eq ?_
  simp [hcard]

/-- A finite graph on at most one vertex has `G.fractionalMetricDim = 0`. -/
theorem fractionalMetricDim_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.fractionalMetricDim = 0 := by
  have hz : G.IsResolvingFun (fun _ ↦ 0) :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
  exact le_antisymm ((fractionalMetricDim_le_sum hz).trans_eq (by simp))
    G.fractionalMetricDim_nonneg

/-- Graph isomorphisms preserve `SimpleGraph.fractionalMetricDim`. -/
theorem Iso.fractionalMetricDim_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.fractionalMetricDim = H.fractionalMetricDim := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hsum⟩ := H.exists_isResolvingFun_sum_eq_fractionalMetricDim
    have hg' := (f.isResolvingFun_iff g).mp hg
    refine (G.fractionalMetricDim_le_sum hg').trans_eq ?_
    rw [← hsum]
    exact Fintype.sum_equiv f.toEquiv _ g (fun _ ↦ rfl)
  · obtain ⟨g, hg, hsum⟩ := G.exists_isResolvingFun_sum_eq_fractionalMetricDim
    have hg' : H.IsResolvingFun (g ∘ f.symm) := (f.symm.isResolvingFun_iff g).mp hg
    refine (H.fractionalMetricDim_le_sum hg').trans_eq ?_
    rw [← hsum]
    exact Fintype.sum_equiv f.symm.toEquiv _ g (fun _ ↦ rfl)

/-- A function `g : V → ℝ` is an *edge resolving function* of `G` if `g v ∈ [0, 1]` for every `v`
and `∑ z ∈ R_e{e₁, e₂}, g z ≥ 1` for every pair of distinct edges `e₁ ≠ e₂`. -/
@[expose] def IsEdgeResolvingFun (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
    ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → 1 ≤ ∑ z ∈ G.edgeResolvingFinset e₁.val e₂.val, g z

/-- Definitional expansion of `SimpleGraph.IsEdgeResolvingFun`. -/
theorem isEdgeResolvingFun_def (G : SimpleGraph V) (g : V → ℝ) :
    G.IsEdgeResolvingFun g ↔
      (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
        ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → 1 ≤ ∑ z ∈ G.edgeResolvingFinset e₁.val e₂.val, g z :=
  Iff.rfl

/-- Unfolding characterization of `SimpleGraph.IsEdgeResolvingFun`. -/
theorem isEdgeResolvingFun_iff {G : SimpleGraph V} {g : V → ℝ} :
    G.IsEdgeResolvingFun g ↔
      (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
        ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → 1 ≤ ∑ z ∈ G.edgeResolvingFinset e₁.val e₂.val, g z :=
  Iff.rfl

theorem IsEdgeResolvingFun.nonneg {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsEdgeResolvingFun g) (v : V) : 0 ≤ g v := (hg.1 v).1

theorem IsEdgeResolvingFun.le_one {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsEdgeResolvingFun g) (v : V) : g v ≤ 1 := (hg.1 v).2

theorem IsEdgeResolvingFun.one_le_sum {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsEdgeResolvingFun g) {e₁ e₂ : G.edgeSet} (he : e₁ ≠ e₂) :
    1 ≤ ∑ z ∈ G.edgeResolvingFinset e₁.val e₂.val, g z := hg.2 he

theorem IsEdgeResolvingFun.sum_nonneg {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsEdgeResolvingFun g) : 0 ≤ ∑ v : V, g v :=
  Finset.sum_nonneg fun v _ ↦ hg.nonneg v

/-- Any function `h : V → [0, 1]` pointwise above an edge resolving function `g` is an edge
resolving function. -/
theorem IsEdgeResolvingFun.mono {G : SimpleGraph V} {g h : V → ℝ} (hg : G.IsEdgeResolvingFun g)
    (hle : ∀ v : V, g v ≤ h v) (hle1 : ∀ v : V, h v ≤ 1) : G.IsEdgeResolvingFun h :=
  ⟨fun v ↦ ⟨(hg.nonneg v).trans (hle v), hle1 v⟩,
    fun _ _ he ↦ (hg.one_le_sum he).trans (Finset.sum_le_sum fun v _ ↦ hle v)⟩

/-- The constant function `1/2` is always an edge resolving function. -/
theorem isEdgeResolvingFun_const_half (G : SimpleGraph V) :
    G.IsEdgeResolvingFun (fun _ ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun e₁ e₂ he ↦ by
    have hcard : (2 : ℝ) ≤ ((G.edgeResolvingFinset e₁.val e₂.val).card : ℝ) := by
      exact_mod_cast two_le_card_edgeResolvingFinset_of_ne he
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith⟩

/-- The constant function `1` is always an edge resolving function. -/
theorem isEdgeResolvingFun_const_one (G : SimpleGraph V) :
    G.IsEdgeResolvingFun (fun _ ↦ (1 : ℝ)) :=
  (isEdgeResolvingFun_const_half G).mono (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)

/-- A `0`-`1` indicator function on a finset `S` is an edge resolving function iff `S` is an edge
metric generator. -/
theorem isEdgeResolvingFun_indicator_iff (G : SimpleGraph V) (S : Finset V) :
    G.IsEdgeResolvingFun (fun v ↦ by classical exact if v ∈ S then (1 : ℝ) else 0) ↔
      G.IsEdgeMetricGenerator (S : Set V) := by
  classical
  have hbnd : ∀ v : V, 0 ≤ (if v ∈ S then (1 : ℝ) else 0) ∧
      (if v ∈ S then (1 : ℝ) else 0) ≤ 1 := fun v ↦ by split_ifs <;> norm_num
  have hsum : ∀ e₁ e₂ : Sym2 V,
      ∑ z ∈ G.edgeResolvingFinset e₁ e₂, (if z ∈ S then (1 : ℝ) else 0) =
        ((G.edgeResolvingFinset e₁ e₂ ∩ S).card : ℝ) := fun e₁ e₂ ↦ by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  refine ⟨fun h e₁ e₂ he ↦ ?_, fun h ↦ ⟨hbnd, fun e₁ e₂ he ↦ ?_⟩⟩
  · have hpos : (0 : ℝ) < ((G.edgeResolvingFinset e₁.val e₂.val ∩ S).card : ℝ) := by
      have h1 := h.one_le_sum he
      rw [hsum] at h1
      linarith
    have hcard : 0 < (G.edgeResolvingFinset e₁.val e₂.val ∩ S).card := by exact_mod_cast hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_inter, mem_edgeResolvingFinset_iff] at hv
    exact ⟨v, hv.2, hv.1⟩
  · rw [hsum]
    obtain ⟨v, hvS, hdiff⟩ := h he
    have hpos : 0 < (G.edgeResolvingFinset e₁.val e₂.val ∩ S).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
        ⟨(mem_edgeResolvingFinset_iff G e₁.val e₂.val v).mpr hdiff, hvS⟩⟩
    exact_mod_cast hpos

/-- On a connected finite graph, `IsEdgeResolvingFun` can be checked using `G.edgeDist`. -/
theorem Connected.isEdgeResolvingFun_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (g : V → ℝ) :
    G.IsEdgeResolvingFun g ↔
      (∀ v : V, 0 ≤ g v ∧ g v ≤ 1) ∧
        ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
          1 ≤ ∑ z ∈ (Finset.univ.filter fun w ↦ G.edgeDist w e₁.val ≠ G.edgeDist w e₂.val), g z :=
              by
  classical
  have hfilt : ∀ e₁ e₂ : Sym2 V, G.edgeResolvingFinset e₁ e₂ =
      Finset.univ.filter fun w ↦ G.edgeDist w e₁ ≠ G.edgeDist w e₂ := by
    intro e₁ e₂; ext w
    rw [mem_edgeResolvingFinset_iff, Finset.mem_filter]
    simpa [Finset.mem_univ] using (hconn.mem_edgeResolvingSet_iff_dist e₁ e₂ w)
  simp only [isEdgeResolvingFun_def, hfilt]

/-- Graph isomorphisms preserve `IsEdgeResolvingFun`. -/
theorem Iso.isEdgeResolvingFun_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (g : W → ℝ) : H.IsEdgeResolvingFun g ↔ G.IsEdgeResolvingFun (g ∘ f) := by
  classical
  have himg : ∀ e₁ e₂ : Sym2 V,
      H.edgeResolvingFinset (e₁.map f) (e₂.map f) = (G.edgeResolvingFinset e₁ e₂).image f := by
    intro e₁ e₂; ext w; simp only [mem_edgeResolvingFinset_iff, Finset.mem_image]
    refine ⟨fun h ↦ ⟨f.symm w, ?_, f.apply_symm_apply w⟩, ?_⟩
    · have h' := (f.mem_edgeResolvingSet_iff e₁ e₂ (f.symm w)).mp
        (by simpa [mem_edgeResolvingSet_iff] using h)
      simpa using h'
    · rintro ⟨z, hz, rfl⟩
      simpa [mem_edgeResolvingSet_iff] using (f.mem_edgeResolvingSet_iff e₁ e₂ z).mpr hz
  refine ⟨fun h ↦ ⟨fun v ↦ h.1 (f v), fun e₁ e₂ he ↦ ?_⟩,
    fun h ↦ ⟨fun w ↦ f.apply_symm_apply w ▸ h.1 (f.symm w), fun e₁ e₂ he ↦ ?_⟩⟩
  · have h1 := h.one_le_sum (f.mapEdgeSet.injective.ne he)
    change 1 ≤ ∑ z ∈ H.edgeResolvingFinset (e₁.val.map f) (e₂.val.map f), g z at h1
    rw [himg, Finset.sum_image (fun _ _ _ _ h' ↦ f.injective h')] at h1
    exact h1
  · have h1 := h.one_le_sum (f.mapEdgeSet.symm.injective.ne he)
    have heq := himg (e₁.val.map f.symm) (e₂.val.map f.symm)
    simp only [Sym2.map_map, Function.comp_def, f.apply_symm_apply, Sym2.map_id'] at heq
    have hmap : H.edgeResolvingFinset e₁.val e₂.val =
        (G.edgeResolvingFinset (e₁.val.map f.symm) (e₂.val.map f.symm)).image f := by
      simpa using heq
    rw [hmap, Finset.sum_image (fun _ _ _ _ h' ↦ f.injective h')]
    exact h1

/-- The *fractional edge metric dimension* `edim_f(G)` of a finite simple graph `G`. -/
@[expose] noncomputable def fractionalEdgeMetricDim (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ g : V → ℝ, G.IsEdgeResolvingFun g ∧ ∑ v : V, g v = w}

/-- Definitional expansion of `SimpleGraph.fractionalEdgeMetricDim`. -/
theorem fractionalEdgeMetricDim_def (G : SimpleGraph V) :
    G.fractionalEdgeMetricDim =
      sInf {w : ℝ | ∃ g : V → ℝ, G.IsEdgeResolvingFun g ∧ ∑ v : V, g v = w} := rfl

/-- General lower-bound principle for `SimpleGraph.fractionalEdgeMetricDim`. -/
theorem le_fractionalEdgeMetricDim_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ g : V → ℝ, G.IsEdgeResolvingFun g → c ≤ ∑ v : V, g v) :
    c ≤ G.fractionalEdgeMetricDim := by
  refine le_csInf ⟨∑ _ : V, (1 / 2 : ℝ), fun _ ↦ 1 / 2, isEdgeResolvingFun_const_half G, rfl⟩ ?_
  rintro w ⟨g, hg, rfl⟩; exact h g hg

/-- The fractional edge metric dimension of a finite graph is nonnegative. -/
theorem fractionalEdgeMetricDim_nonneg (G : SimpleGraph V) : 0 ≤ G.fractionalEdgeMetricDim :=
  le_fractionalEdgeMetricDim_of_forall fun _ hg ↦ hg.sum_nonneg

/-- Any edge resolving function yields an upper bound on `G.fractionalEdgeMetricDim`. -/
theorem fractionalEdgeMetricDim_le_sum {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsEdgeResolvingFun g) : G.fractionalEdgeMetricDim ≤ ∑ v : V, g v :=
  csInf_le ⟨0, by rintro _ ⟨g', hg', rfl⟩; exact hg'.sum_nonneg⟩ ⟨g, hg, rfl⟩

/-- Compactness attainment: every finite simple graph admits an optimal edge resolving function
attaining `G.fractionalEdgeMetricDim`. -/
theorem exists_isEdgeResolvingFun_sum_eq_fractionalEdgeMetricDim (G : SimpleGraph V) :
    ∃ g : V → ℝ, G.IsEdgeResolvingFun g ∧ ∑ v : V, g v = G.fractionalEdgeMetricDim := by
  let R : {p : G.edgeSet × G.edgeSet // p.1 ≠ p.2} → Finset V :=
    fun p ↦ G.edgeResolvingFinset p.val.1.val p.val.2.val
  obtain ⟨g, ⟨hg1, hg2⟩, hmin⟩ := exists_isMin_sum_unitCube_of_two_le_card R
    fun p ↦ two_le_card_edgeResolvingFinset_of_ne p.property
  have hg : G.IsEdgeResolvingFun g := ⟨hg1, fun e₁ e₂ he ↦ hg2 ⟨(e₁, e₂), he⟩⟩
  refine ⟨g, hg, le_antisymm (le_fractionalEdgeMetricDim_of_forall fun g' hg' ↦ ?_)
    (fractionalEdgeMetricDim_le_sum hg)⟩
  exact hmin g' ⟨hg'.1, fun p ↦ hg'.2 p.property⟩

/-- Every finite graph with at least two edges has `1 ≤ G.fractionalEdgeMetricDim`. -/
theorem one_le_fractionalEdgeMetricDim_of_nontrivial_edgeSet (G : SimpleGraph V)
    [Nontrivial G.edgeSet] : 1 ≤ G.fractionalEdgeMetricDim := by
  obtain ⟨e₁, e₂, he⟩ := exists_pair_ne G.edgeSet
  refine le_fractionalEdgeMetricDim_of_forall fun g hg ↦ (hg.one_le_sum he).trans ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ hg.nonneg v

/-- Every connected finite graph of order at least `3` has `1 ≤ G.fractionalEdgeMetricDim`. -/
theorem Connected.one_le_fractionalEdgeMetricDim_of_three_le_card {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) : 1 ≤ G.fractionalEdgeMetricDim :=
  let _ := hconn.nontrivial_edgeSet_of_three_le_card hcard
  one_le_fractionalEdgeMetricDim_of_nontrivial_edgeSet G

/-- Every finite graph satisfies `G.fractionalEdgeMetricDim ≤ Fintype.card V / 2`. -/
theorem fractionalEdgeMetricDim_le_half_card (G : SimpleGraph V) :
    G.fractionalEdgeMetricDim ≤ (Fintype.card V : ℝ) / 2 := by
  refine (fractionalEdgeMetricDim_le_sum (isEdgeResolvingFun_const_half G)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- On any finite graph, `G.fractionalEdgeMetricDim ≤ G.edgeMetricDim`. -/
theorem fractionalEdgeMetricDim_le_edgeMetricDim (G : SimpleGraph V) :
    G.fractionalEdgeMetricDim ≤ (G.edgeMetricDim : ℝ) := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  have hg := (G.isEdgeResolvingFun_indicator_iff S).mpr hS
  refine (fractionalEdgeMetricDim_le_sum hg).trans_eq ?_
  simp [hcard]

/-- A finite graph with at most one edge has `G.fractionalEdgeMetricDim = 0`. -/
theorem fractionalEdgeMetricDim_eq_zero_of_subsingleton_edgeSet (G : SimpleGraph V)
    [Subsingleton G.edgeSet] : G.fractionalEdgeMetricDim = 0 := by
  have hz : G.IsEdgeResolvingFun (fun _ ↦ 0) :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun e₁ e₂ he ↦ (he (Subsingleton.elim e₁ e₂)).elim⟩
  exact le_antisymm ((fractionalEdgeMetricDim_le_sum hz).trans_eq (by simp))
    G.fractionalEdgeMetricDim_nonneg

/-- Graph isomorphisms preserve `SimpleGraph.fractionalEdgeMetricDim`. -/
theorem Iso.fractionalEdgeMetricDim_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.fractionalEdgeMetricDim = H.fractionalEdgeMetricDim := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hsum⟩ := H.exists_isEdgeResolvingFun_sum_eq_fractionalEdgeMetricDim
    have hg' := (f.isEdgeResolvingFun_iff g).mp hg
    refine (G.fractionalEdgeMetricDim_le_sum hg').trans_eq ?_
    rw [← hsum]
    exact Fintype.sum_equiv f.toEquiv _ g (fun _ ↦ rfl)
  · obtain ⟨g, hg, hsum⟩ := G.exists_isEdgeResolvingFun_sum_eq_fractionalEdgeMetricDim
    have hg' : H.IsEdgeResolvingFun (g ∘ f.symm) := (f.symm.isEdgeResolvingFun_iff g).mp hg
    refine (H.fractionalEdgeMetricDim_le_sum hg').trans_eq ?_
    rw [← hsum]
    exact Fintype.sum_equiv f.symm.toEquiv _ g (fun _ ↦ rfl)

end FractionalMetricDimension

/-! ### 3. Twin Sum Bounds and Pairwise LP Inequality -/

section TwinBounds

variable {V : Type*}

/-- The vertex resolving set of two twin vertices `x, y` is precisely `{x, y}`. -/
theorem IsTwin.vertexResolvingSet_eq {G : SimpleGraph V} {x y : V} (ht : G.IsTwin x y) :
    G.vertexResolvingSet x y = {x, y} := by
  ext z
  simp only [mem_vertexResolvingSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    let ψ : G ≃g G := twinSwapIso (Or.inr ht)
    have hψz : ψ z = z := twinSwapIso_apply_of_ne (Or.inr ht) hnot.1 hnot.2
    have hψx : ψ x = y := twinSwapIso_apply_left (Or.inr ht)
    exact hne (by simpa only [hψz, hψx] using (ψ.edist_eq z x).symm)
  · rintro (rfl | rfl)
    · simp [(G.edist_pos_of_ne ht.ne).ne]
    · simp [(G.edist_pos_of_ne ht.ne.symm).ne.symm]

/-- For twin vertices `x, y`, `G.vertexResolvingFinset x y` equals `{x, y}`. -/
theorem vertexResolvingFinset_eq_pair_of_isTwin [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (ht : G.IsTwin x y) : G.vertexResolvingFinset x y = {x, y} := by
  ext z
  rw [mem_vertexResolvingFinset_iff, ← G.mem_vertexResolvingSet_iff, ht.vertexResolvingSet_eq]
  simp

/-- For any resolving function `g` and any twin pair `G.IsTwin x y`, `1 ≤ g x + g y`. -/
theorem IsResolvingFun.one_le_add_of_isTwin [Fintype V] {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsResolvingFun g) {x y : V} (ht : G.IsTwin x y) : 1 ≤ g x + g y := by
  classical
  have h1 := hg.one_le_sum ht.ne
  rwa [vertexResolvingFinset_eq_pair_of_isTwin ht, Finset.sum_pair ht.ne] at h1

/-- If `x, y` are twins with a common neighbor `z ∉ {x, y}`, then `R_e{zx, zy} = {x, y}`. -/
theorem edgeResolvingSet_eq_pair_of_isTwin_of_common_neighbor {G : SimpleGraph V} {x y z : V}
    (ht : G.IsTwin x y) (hzx : z ≠ x) (hzy : z ≠ y) (hx : G.Adj z x) (hy : G.Adj z y) :
    G.edgeResolvingSet s(z, x) s(z, y) = {x, y} := by
  ext w
  simp only [mem_edgeResolvingSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    let ψ : G ≃g G := twinSwapIso (Or.inr ht)
    have hψw : ψ w = w := twinSwapIso_apply_of_ne (Or.inr ht) hnot.1 hnot.2
    have hψz : ψ z = z := twinSwapIso_apply_of_ne (Or.inr ht) hzx hzy
    have hmap : s(z, x).map ψ = s(z, y) := by
      have hψx : ψ x = y := twinSwapIso_apply_left (Or.inr ht)
      simp [hψz, hψx]
    exact hne (by simpa [hψw, hmap] using (ψ.edgeEDist_map w s(z, x)).symm)
  · rintro (rfl | rfl)
    · exact G.mem_edgeResolvingSet_of_mem_notMem (by simp) (by simp [ht.ne, hzx.symm])
    · rw [← G.mem_edgeResolvingSet_iff, G.edgeResolvingSet_comm]
      exact G.mem_edgeResolvingSet_of_mem_notMem (by simp) (by simp [ht.ne.symm, hzy.symm])

/-- For any edge resolving function `h` and twins `x, y` sharing a common neighbor `z ∉ {x, y}`,
`1 ≤ h x + h y`. -/
theorem IsEdgeResolvingFun.one_le_add_of_common_neighbor_of_isTwin [Fintype V] {G : SimpleGraph V}
    {h : V → ℝ} (hh : G.IsEdgeResolvingFun h) {x y z : V} (ht : G.IsTwin x y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hx : G.Adj z x) (hy : G.Adj z y) : 1 ≤ h x + h y := by
  classical
  let e₁ : G.edgeSet := ⟨s(z, x), hx⟩
  let e₂ : G.edgeSet := ⟨s(z, y), hy⟩
  have he : e₁ ≠ e₂ := fun heq ↦ by
    have hx_mem : x ∈ e₂.val := by rw [← congrArg Subtype.val heq]; simp [e₁]
    rcases Sym2.mem_iff.mp (by simpa [e₂] using hx_mem) with rfl | rfl
    · exact hzx rfl
    · exact ht.ne rfl
  have h1 := hh.one_le_sum he
  have heq_set : G.edgeResolvingFinset e₁.val e₂.val = {x, y} := by
    ext w
    rw [mem_edgeResolvingFinset_iff, ← G.mem_edgeResolvingSet_iff]
    change w ∈ G.edgeResolvingSet s(z, x) s(z, y) ↔ _
    rw [edgeResolvingSet_eq_pair_of_isTwin_of_common_neighbor ht hzx hzy hx hy]
    simp
  rwa [heq_set, Finset.sum_pair ht.ne] at h1

/-- In a connected finite graph of order at least `3`, every edge resolving function `h`
satisfies `1 ≤ h x + h y` for every pair of twins `x, y`. -/
theorem Connected.one_le_add_of_isEdgeResolvingFun_of_isTwin [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {h : V → ℝ}
    (hh : G.IsEdgeResolvingFun h) {x y : V} (ht : G.IsTwin x y) : 1 ≤ h x + h y := by
  obtain ⟨z, hzx, hzy, hxz, hyz⟩ := hconn.exists_common_neighbor_of_isTwin_of_card hcard ht
  exact hh.one_le_add_of_common_neighbor_of_isTwin ht hzx hzy hxz.symm hyz.symm

/-- Pairwise LP double-counting lower bound: if a finset `S` of size at least `2` satisfies
`1 ≤ g x + g y` for all distinct `x, y ∈ S`, then `|S| / 2 ≤ ∑ x ∈ S, g x`. -/
theorem half_card_le_sum_of_forall_one_le_add {S : Finset V} {g : V → ℝ}
    (hS : 2 ≤ S.card) (hg : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ g x + g y) :
    (S.card : ℝ) / 2 ≤ ∑ x ∈ S, g x := by
  classical
  have hle : ∑ x ∈ S, ∑ y ∈ S.erase x, (1 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, (g x + g y) :=
    Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
      hg x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
  have hLHS : ∑ x ∈ S, ∑ _y ∈ S.erase x, (1 : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hcard : ∀ x ∈ S, ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := fun x hx ↦ by
      have hc : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
      have hcR : ((S.erase x).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hc
      linarith
    calc ∑ x ∈ S, ∑ _y ∈ S.erase x, (1 : ℝ)
        = ∑ x ∈ S, ((S.erase x).card : ℝ) := by simp
      _ = ∑ _x ∈ S, ((S.card : ℝ) - 1) := Finset.sum_congr rfl hcard
      _ = (S.card : ℝ) * ((S.card : ℝ) - 1) := by simp [nsmul_eq_mul]; ring
  have hRHS : ∑ x ∈ S, ∑ y ∈ S.erase x, (g x + g y) =
      2 * ((S.card : ℝ) - 1) * ∑ x ∈ S, g x := by
    have hsum1 : ∑ x ∈ S, ∑ _y ∈ S.erase x, g x = ((S.card : ℝ) - 1) * ∑ x ∈ S, g x := by
      calc ∑ x ∈ S, ∑ _y ∈ S.erase x, g x
          = ∑ x ∈ S, ((S.erase x).card : ℝ) * g x := by simp [nsmul_eq_mul]
        _ = ∑ x ∈ S, ((S.card : ℝ) - 1) * g x := Finset.sum_congr rfl fun x hx ↦ by
            have hc : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
            have hcR : ((S.erase x).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hc
            rw [show ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 by linarith]
        _ = ((S.card : ℝ) - 1) * ∑ x ∈ S, g x := by rw [← Finset.mul_sum]
    have hswap : ∑ x ∈ S, ∑ y ∈ S.erase x, g y = ∑ y ∈ S, ∑ _x ∈ S.erase y, g y := by
      have hsub : ∀ x ∈ S, ∑ y ∈ S.erase x, g y = (∑ y ∈ S, g y) - g x := fun x hx ↦ by
        have hadd := Finset.add_sum_erase S g hx; linarith
      calc ∑ x ∈ S, ∑ y ∈ S.erase x, g y
          = ∑ x ∈ S, ((∑ y ∈ S, g y) - g x) := Finset.sum_congr rfl hsub
        _ = (S.card : ℝ) * ∑ y ∈ S, g y - ∑ x ∈ S, g x := by
            simp [Finset.sum_sub_distrib, nsmul_eq_mul]
        _ = ((S.card : ℝ) - 1) * ∑ y ∈ S, g y := by ring
        _ = ∑ y ∈ S, ∑ _x ∈ S.erase y, g y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hc : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hy
            have hcR : ((S.erase y).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hc
            simp [nsmul_eq_mul, show ((S.erase y).card : ℝ) = (S.card : ℝ) - 1 by linarith]
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, (g x + g y)
        = (∑ x ∈ S, ∑ _y ∈ S.erase x, g x) + (∑ x ∈ S, ∑ y ∈ S.erase x, g y) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * ((S.card : ℝ) - 1) * ∑ x ∈ S, g x := by
            rw [hsum1, hswap]
            calc ((S.card : ℝ) - 1) * ∑ x ∈ S, g x + ∑ y ∈ S, ∑ _x ∈ S.erase y, g y
                = ((S.card : ℝ) - 1) * ∑ x ∈ S, g x + ((S.card : ℝ) - 1) * ∑ y ∈ S, g y := by
                    rw [hsum1]
              _ = 2 * ((S.card : ℝ) - 1) * ∑ x ∈ S, g x := by ring
  rw [hLHS, hRHS] at hle
  have hpos : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    linarith
  nlinarith

end TwinBounds

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive/benchmark witness: `K₂` (`completeGraph (Fin 2)`) has fractional metric dimension
`1`. -/
theorem fractionalMetricDim_completeGraph_fin_two :
    (completeGraph (Fin 2)).fractionalMetricDim = 1 := by
  apply le_antisymm
  · refine (fractionalMetricDim_le_half_card (completeGraph (Fin 2))).trans_eq ?_
    simp
  · exact one_le_fractionalMetricDim_of_nontrivial _

/-- Negative/sharpness witness: `K₂` has fractional edge metric dimension `0`. -/
theorem fractionalEdgeMetricDim_completeGraph_fin_two :
    (completeGraph (Fin 2)).fractionalEdgeMetricDim = 0 :=
  have := completeGraph_fin_two_witness
  by
    have hsub : Subsingleton (completeGraph (Fin 2)).edgeSet := by
      refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have hs : ∀ x y : Fin 2, x ≠ y → s(x, y) = s(0, 1) := fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap
          have h1 := hs a b ((by simpa using he₁ : a ≠ b))
          have h2 := hs c d ((by simpa using he₂ : c ≠ d))
          exact h1.trans h2.symm
    exact fractionalEdgeMetricDim_eq_zero_of_subsingleton_edgeSet _

/-- Sharpness witness on `K₂` showing that `3 ≤ Fintype.card V` cannot be omitted in
`Connected.one_le_add_of_isEdgeResolvingFun_of_isTwin`. -/
theorem not_one_le_add_isEdgeResolvingFun_completeGraph_fin_two :
    (completeGraph (Fin 2)).Connected ∧ (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 ∧
      (completeGraph (Fin 2)).IsEdgeResolvingFun (fun _ ↦ 0) ∧ (0 : ℝ) + 0 < 1 := by
  have hz : (completeGraph (Fin 2)).IsEdgeResolvingFun (fun _ ↦ 0) :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ↦ by
      exfalso; apply hne; apply Subtype.ext
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have hs : ∀ x y : Fin 2, x ≠ y → s(x, y) = s(0, 1) := fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap
          have h1 := hs a b ((by simpa using he₁ : a ≠ b))
          have h2 := hs c d ((by simpa using he₂ : c ≠ d))
          exact h1.trans h2.symm⟩
  exact ⟨connected_top, isTwin_completeGraph_fin_two_zero_one, hz, by norm_num⟩

private lemma isTwin_completeGraph_fin_three {x y : Fin 3} (hxy : x ≠ y) :
    (completeGraph (Fin 3)).IsTwin x y :=
  (isTwin_iff_forall_adj_of_ne (completeGraph (Fin 3)) x y).mpr
    ⟨hxy, fun w hwx hwy ↦ by simp [hwx.symm, hwy.symm]⟩

/-- Benchmark witness: `K₃` (`completeGraph (Fin 3)`) has fractional metric dimension `3/2`. -/
theorem fractionalMetricDim_completeGraph_fin_three :
    (completeGraph (Fin 3)).fractionalMetricDim = 3 / 2 := by
  apply le_antisymm
  · refine (fractionalMetricDim_le_half_card (completeGraph (Fin 3))).trans_eq ?_
    simp
  · refine le_fractionalMetricDim_of_forall fun g hg ↦ ?_
    simpa [Finset.card_univ] using
      half_card_le_sum_of_forall_one_le_add (S := Finset.univ) (by decide)
        fun x _ y _ hxy ↦ hg.one_le_add_of_isTwin (isTwin_completeGraph_fin_three hxy)

/-- Benchmark witness: `K₃` (`completeGraph (Fin 3)`) has fractional edge metric dimension
`3/2`. -/
theorem fractionalEdgeMetricDim_completeGraph_fin_three :
    (completeGraph (Fin 3)).fractionalEdgeMetricDim = 3 / 2 := by
  apply le_antisymm
  · refine (fractionalEdgeMetricDim_le_half_card (completeGraph (Fin 3))).trans_eq ?_
    simp
  · refine le_fractionalEdgeMetricDim_of_forall fun h hh ↦ ?_
    simpa [Finset.card_univ] using
      half_card_le_sum_of_forall_one_le_add (S := Finset.univ) (by decide)
        fun x _ y _ hxy ↦ connected_top.one_le_add_of_isEdgeResolvingFun_of_isTwin
          (by decide) hh (isTwin_completeGraph_fin_three hxy)

end Witnesses

end SimpleGraph
