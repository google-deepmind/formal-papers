module

public import PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.GraphMinor.GridForcing

/-!
# Grid Treewidth, Truncated-Cross Brambles, and the Polynomial Excluded Grid Theorem

This module re-exports the exact pathwidth and treewidth theory of finite rectangular grid graphs
`Combinatorics.Grid.rectGridGraph`, truncated-cross brambles, base cases under standard Lean
axioms, and hypothesis-sharpness counterexamples from
`PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic`, and derives the Robertson–Seymour /
Chekuri–Chuzhoy polynomial **Excluded Grid Theorem** and its structural consequences on canonical
`SimpleGraph` carriers from the Chuzhoy–Tan sharp $O(r^9 \mathrm{polylog}\, r)$ Excluded Grid
`megatheorem` (`PaperLib.Combinatorics.GraphMinor.GridForcing`):

1. **Exact grid pathwidth and treewidth ( re-exported from
   `PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic`)**:
   - Column-major sliding-window path decompositions establishing
     `SimpleGraph.pathwidth_rectGridGraph_le_left`,
     `SimpleGraph.pathwidth_rectGridGraph_le_min`, and
     `SimpleGraph.treewidth_rectGridGraph_le_min` (`tw(Γ_{m, n}) ≤ pw(Γ_{m, n}) ≤ min m n`).
   - The truncated-cross bramble (`rectGridCross`, `rectGridBottomRow`, `rectGridRightCol`)
     combined with Helly's subtree theorem (`SimpleGraph.IsTree.iInter_nonempty_of_preconnected`)
     establishing `SimpleGraph.le_treewidth_rectGridGraph_self`,
     `SimpleGraph.treewidth_rectGridGraph_self`, `SimpleGraph.pathwidth_rectGridGraph_self`,
     `SimpleGraph.treewidth_rectGridGraph_zero`, `SimpleGraph.treewidth_rectGridGraph_one`, and
     `SimpleGraph.le_treewidth_of_isMinor_rectGridGraph`.
2. **Base cases and hypothesis-sharpness counterexamples
   ( re-exported from
   `PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic`)**:
   - Universal $0 \times 0$ grid minor (`SimpleGraph.isMinor_rectGridGraph_zero`), empty-graph
     collapse upon excluding the $1 \times 1$ grid
     (`SimpleGraph.treewidth_eq_zero_of_not_isMinor_rectGridGraph_one`), explicit isomorphism
     `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` (`Γ_{2, 2} ≃g C₄`), and $2 \times 2$ grid
     exclusion on forests and edgeless graphs
     (`SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two`,
     `SimpleGraph.not_isMinor_rectGridGraph_two_bot`,
     `SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_le_one`).
   - Sharpness of the excluded-grid hypothesis (`SimpleGraph.lt_treewidth_rectGridGraph_add_two`)
     and necessity of finiteness (`SimpleGraph.not_hasTreewidthLe_of_infinite`,
     `SimpleGraph.not_isMinor_rectGridGraph_two_bot_nat_and_not_hasTreewidthLe`,
     `SimpleGraph.not_isMinor_rectGridGraph_two_hasse_int_and_not_hasTreewidthLe`).
3. **Excluded Grid Theorem and consequences (
 )**:
   - Polynomial Excluded Grid Theorem
     `PaperLib.SimpleGraph.exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph` on `Fin n`
     (derived as a `@[megatheorem_corollary]` of
     `PaperLib.SimpleGraph.exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph` with
     exponent $10$ by absorbing $\max(1, \log r)^d \le d^d r$).
   - Universe-polymorphic lift
     (`PaperLib.SimpleGraph.exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general`),
     contrapositive grid-forcing form
     (`PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_of_poly_lt_treewidth`), fixed-grid and
     grid-minor exclusion bounds
     (`PaperLib.SimpleGraph.exists_treewidth_bound_of_not_isMinor_rectGridGraph`,
     `PaperLib.SimpleGraph.exists_treewidth_bound_of_not_isMinor_of_isMinor_rectGridGraph`),
     bounded-width decomposition, coloring, chordal-completion, and clique-number forcing
     corollaries (`PaperLib.SimpleGraph.exists_poly_hasTreewidthLe_of_not_isMinor_rectGridGraph`,
     `PaperLib.SimpleGraph.exists_colorable_of_not_isMinor_rectGridGraph`,
     `PaperLib.SimpleGraph.exists_chordal_supergraph_of_not_isMinor_rectGridGraph`,
     `PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_of_cliqueNum_gt`).

## Main declarations

* `SimpleGraph.pathwidth_rectGridGraph_le_left`, `SimpleGraph.pathwidth_rectGridGraph_le_min`,
  `SimpleGraph.treewidth_rectGridGraph_le_min`, `SimpleGraph.rectGridCross`,
  `SimpleGraph.rectGridBottomRow`, `SimpleGraph.rectGridRightCol`,
  `SimpleGraph.connected_induce_rectGridCross`, `SimpleGraph.connected_induce_rectGridBottomRow`,
  `SimpleGraph.connected_induce_rectGridRightCol`,
  `SimpleGraph.le_ncard_of_hits_rectGridTruncatedCross`,
  `SimpleGraph.le_treewidth_rectGridGraph_self`, `SimpleGraph.treewidth_rectGridGraph_self`,
  `SimpleGraph.pathwidth_rectGridGraph_self`, `SimpleGraph.treewidth_rectGridGraph_zero`,
  `SimpleGraph.treewidth_rectGridGraph_one`, `SimpleGraph.le_treewidth_of_isMinor_rectGridGraph`
* `SimpleGraph.isMinor_rectGridGraph_zero`,
  `SimpleGraph.treewidth_eq_zero_of_not_isMinor_rectGridGraph_one`,
  `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour`,
  `SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two`,
  `SimpleGraph.not_isMinor_rectGridGraph_two_bot`,
  `SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_le_one`,
  `SimpleGraph.lt_treewidth_rectGridGraph_add_two`,
  `SimpleGraph.not_hasTreewidthLe_of_infinite`,
  `SimpleGraph.not_isMinor_rectGridGraph_two_bot_nat_and_not_hasTreewidthLe`,
  `SimpleGraph.not_isMinor_rectGridGraph_two_hasse_int_and_not_hasTreewidthLe`
* `PaperLib.SimpleGraph.exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general`,
  `PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_of_poly_lt_treewidth`,
  `PaperLib.SimpleGraph.exists_treewidth_bound_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_treewidth_bound_of_not_isMinor_of_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_poly_hasTreewidthLe_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_colorable_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_chordal_supergraph_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_of_cliqueNum_gt`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### The Polynomial Excluded Grid Theorem and consequences -/

section ExcludedGridTheorem

universe u

/-- **The Polynomial Excluded Grid Theorem** (Robertson–Seymour 1986, *J. Combin. Theory Ser. B*
41(1), 92–114, *Graph Minors V*; Chekuri–Chuzhoy 2016, *J. ACM* 63(5), Art. 40; Chuzhoy–Tan 2021):
there exist universal positive integers `c` and `d` such that every finite simple graph on `Fin n`
excluding the `r × r` grid graph `Combinatorics.Grid.rectGridGraph r r` as a minor has treewidth at
most `c * r ^ d`. -/
@[megatheorem_corollary]
theorem exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G → G.treewidth ≤ c * r ^ d := by
  obtain ⟨C, d, hC, hd, hforce⟩ :=
    exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph
  refine ⟨⌈C * (d : ℝ) ^ d⌉₊ + 1, 10, by omega, by omega,
    fun {n} {G} {r} hnot ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · exact (hnot (isMinor_rectGridGraph_zero G)).elim
  · by_contra! hgt
    have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlog := max_one_log_pow_le hr1 hd
    have hceil : C * (d : ℝ) ^ d ≤ ((⌈C * (d : ℝ) ^ d⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    refine hnot (hforce hr ?_)
    calc
      C * (r : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (r : ℝ))) ^ d
          ≤ C * (r : ℝ) ^ (9 : ℕ) * ((d : ℝ) ^ d * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C * (d : ℝ) ^ d * (r : ℝ) ^ (10 : ℕ) := by ring
      _ ≤ ((⌈C * (d : ℝ) ^ d⌉₊ + 1 : ℕ) : ℝ) * (r : ℝ) ^ (10 : ℕ) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = (((⌈C * (d : ℝ) ^ d⌉₊ + 1) * r ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (G.treewidth : ℝ) := by exact_mod_cast hgt.le

/-- Universe-polymorphic Polynomial Excluded Grid Theorem: there exist universal positive integers
`c` and `d` such that every finite simple graph `G` on any finite vertex type `V : Type u`
excluding the `r × r` grid graph as a minor has treewidth at most `c * r ^ d`. -/
@[megatheorem_corollary]
theorem exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G → G.treewidth ≤ c * r ^ d := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph
  refine ⟨c, d, hc, hd, fun {V} _ {G} {r} hnot ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  rw [iso.treewidth_eq]
  exact hbound (fun hmin ↦ hnot (iso.isMinor_congr_right.mpr hmin))

/-- Contrapositive grid-forcing form of the Polynomial Excluded Grid Theorem: there exist universal
positive integers `c` and `d` such that every finite simple graph `G` with `c * r ^ d < G.treewidth`
contains the `r × r` grid graph as a minor. -/
@[megatheorem_corollary]
theorem exists_isMinor_rectGridGraph_of_poly_lt_treewidth :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        c * r ^ d < G.treewidth → IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general
  refine ⟨c, d, hc, hd, fun {V} _ {G} {r} hlt ↦ ?_⟩
  by_contra hnot
  have hle := hbound hnot
  omega

/-- Fixed-grid Robertson–Seymour Excluded Grid bound: for every `r : ℕ`, there exists `w : ℕ` such
that every finite simple graph excluding the `r × r` grid graph as a minor has treewidth at most
`w`. -/
@[megatheorem_corollary]
theorem exists_treewidth_bound_of_not_isMinor_rectGridGraph (r : ℕ) :
    ∃ w : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G → G.treewidth ≤ w := by
  obtain ⟨c, d, -, -, hbound⟩ := exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general
  exact ⟨c * r ^ d, fun hnot ↦ hbound hnot⟩

/-- Any simple graph `H` that is a minor of some `r × r` grid graph forces bounded treewidth when
excluded: there exists `w : ℕ` such that every `H`-minor-free finite simple graph has treewidth at
most `w`. -/
@[megatheorem_corollary]
theorem exists_treewidth_bound_of_not_isMinor_of_isMinor_rectGridGraph {W : Type*}
    {H : SimpleGraph W} {r : ℕ} (hH : IsMinor H (Combinatorics.Grid.rectGridGraph r r)) :
    ∃ w : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, ¬ IsMinor H G → G.treewidth ≤ w := by
  obtain ⟨w, hw⟩ := exists_treewidth_bound_of_not_isMinor_rectGridGraph.{u} r
  exact ⟨w, fun hnot ↦ hw fun hgrid ↦ hnot (hH.trans hgrid)⟩

/-- Polynomial bounded-width tree decomposition corollary of the Excluded Grid Theorem. -/
@[megatheorem_corollary]
theorem exists_poly_hasTreewidthLe_of_not_isMinor_rectGridGraph :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G → G.HasTreewidthLe (c * r ^ d) := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general
  exact ⟨c, d, hc, hd, fun hnot ↦ treewidth_le_iff_hasTreewidthLe.mp (hbound hnot)⟩

/-- Polynomial colorability corollary of the Excluded Grid Theorem: finite simple graphs excluding
the `r × r` grid graph as a minor are `(c * r ^ d + 1)`-colorable. -/
@[megatheorem_corollary]
theorem exists_colorable_of_not_isMinor_rectGridGraph :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G → G.Colorable (c * r ^ d + 1) := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general
  exact ⟨c, d, hc, hd, fun {V} _ {G} {r} hnot ↦
    G.colorable_treewidth_add_one.mono (Nat.add_le_add_right (hbound hnot) 1)⟩

/-- Polynomial chordal-completion corollary of the Excluded Grid Theorem: every finite simple graph
excluding the `r × r` grid graph as a minor is a spanning subgraph of a chordal graph with clique
number at most `c * r ^ d + 1`. -/
@[megatheorem_corollary]
theorem exists_chordal_supergraph_of_not_isMinor_rectGridGraph :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G →
          ∃ G' : SimpleGraph V, G ≤ G' ∧ G'.IsChordal ∧ G'.cliqueNum ≤ c * r ^ d + 1 := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_poly_treewidth_bound_of_not_isMinor_rectGridGraph_general
  exact ⟨c, d, hc, hd, fun hnot ↦ treewidth_le_iff_exists_isChordal_supergraph.mp (hbound hnot)⟩

/-- Polynomial clique-number grid-forcing corollary of the Excluded Grid Theorem: every finite
simple graph with clique number strictly exceeding `c * r ^ d + 1` contains the `r × r` grid graph
as a minor. -/
@[megatheorem_corollary]
theorem exists_isMinor_rectGridGraph_of_cliqueNum_gt :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        c * r ^ d + 1 < G.cliqueNum → IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  obtain ⟨c, d, hc, hd, hforce⟩ := exists_isMinor_rectGridGraph_of_poly_lt_treewidth
  refine ⟨c, d, hc, hd, fun {V} _ {G} {r} hcl ↦ hforce ?_⟩
  have hle := G.cliqueNum_le_treewidth_add_one
  omega

end ExcludedGridTheorem

end PaperLib.SimpleGraph
