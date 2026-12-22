/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex

/-!
# Average Distance, Box-Product Wiener Index, Isometric Embeddings, and Geodesic Convexity

This module builds on `PaperLib.Combinatorics.SimpleGraph.WienerIndex`
(`SimpleGraph.wienerIndex`) to develop the metric foundations of partial-cube theory on
`SimpleGraph`:

1. **Ordered-pair Wiener index identities, extremal bounds, box products, and hypercubes**:
   ordered-pair distance sum parity and representations
   (`PaperLib.SimpleGraph.wienerIndex_eq_sum_dist_div_two`,
   `PaperLib.SimpleGraph.two_mul_wienerIndex_eq_sum_dist`), `ℚ`/`ℝ` cast identities,
   complete-graph binomial form (`PaperLib.SimpleGraph.wienerIndex_top_eq_choose_two`), connected
   lower bound `(|V|).choose 2 ≤ W(G)`, spanning-subgraph antitonicity, the Cartesian box-product
   identity `W(G □ H) = |V(H)|^2 * W(G) + |V(G)|^2 * W(H)`, and hypercube evaluations
   `(hypercubeGraph (n + 1)).wienerIndex = (n + 1) * 2 ^ (2 * n)`.
2. **Average distance (`PaperLib.SimpleGraph.averageDistance`)**: `(2 * W(G)) / (|V| * (|V| - 1))`
   over `ℚ`, with degenerate vanishing for `|V| ≤ 1`, sum and cleared-denominator identities,
   complete-graph evaluation `μ(K_n) = 1` (`n ≥ 2`), connected lower bound `1 ≤ μ(G)` (`n ≥ 2`), and
   isomorphism invariance.
3. **Isometric embeddings, isometric subgraphs, and geodesically convex subgraphs**: extended-metric
   isometric embeddings (`PaperLib.SimpleGraph.IsIsometricEmbedding`), isometric vertex subsets and
   subgraphs (`PaperLib.SimpleGraph.IsIsometricSet`, `PaperLib.SimpleGraph.Subgraph.IsIsometric`),
   and geodesically convex vertex subsets and subgraphs
   (`PaperLib.SimpleGraph.IsGeodesicallyConvexSet`,
   `PaperLib.SimpleGraph.Subgraph.IsGeodesicallyConvex`), proving geodesic convexity implies
   isometricity while the induced $3$-vertex path `{0, 1, 2}` in `cycleGraph 4` is isometric yet
   not geodesically convex.

## Main declarations

- **Wiener index identities, box products & hypercubes**:
  `PaperLib.SimpleGraph.wienerIndex_eq_sum_dist_div_two`,
  `PaperLib.SimpleGraph.two_mul_wienerIndex_eq_sum_dist`,
  `PaperLib.SimpleGraph.even_sum_dist`, `PaperLib.SimpleGraph.wienerIndex_cast_rat`,
  `PaperLib.SimpleGraph.two_mul_wienerIndex_cast_rat`,
  `PaperLib.SimpleGraph.wienerIndex_cast_real`,
  `PaperLib.SimpleGraph.two_mul_wienerIndex_cast_real`,
  `PaperLib.SimpleGraph.wienerIndex_of_card_le_one`,
  `PaperLib.SimpleGraph.wienerIndex_top_eq_choose_two`,
  `PaperLib.SimpleGraph.Connected.choose_two_le_wienerIndex`,
  `PaperLib.SimpleGraph.Connected.wienerIndex_anti`,
  `PaperLib.SimpleGraph.Reachable.dist_boxProd`,
  `PaperLib.SimpleGraph.Connected.dist_boxProd`,
  `PaperLib.SimpleGraph.Connected.wienerIndex_boxProd`,
  `PaperLib.SimpleGraph.wienerIndex_hypercubeGraph_zero`,
  `PaperLib.SimpleGraph.wienerIndex_hypercubeGraph`,
  `PaperLib.SimpleGraph.wienerIndex_hypercubeGraph_of_pos`,
  `PaperLib.SimpleGraph.wienerIndex_cycleGraph_four`.
- **Average distance**: `PaperLib.SimpleGraph.averageDistance`,
  `PaperLib.SimpleGraph.averageDistance_def`, `PaperLib.SimpleGraph.averageDistance_bot`,
  `PaperLib.SimpleGraph.averageDistance_of_card_le_one`,
  `PaperLib.SimpleGraph.averageDistance_of_subsingleton`,
  `PaperLib.SimpleGraph.averageDistance_nonneg`,
  `PaperLib.SimpleGraph.averageDistance_mul_card_mul_sub_one`,
  `PaperLib.SimpleGraph.averageDistance_eq_sum_dist_div`,
  `PaperLib.SimpleGraph.averageDistance_top`,
  `PaperLib.SimpleGraph.averageDistance_top_of_nontrivial`,
  `PaperLib.SimpleGraph.Connected.one_le_averageDistance`,
  `PaperLib.SimpleGraph.Connected.one_le_averageDistance_of_nontrivial`,
  `PaperLib.SimpleGraph.Iso.averageDistance_eq`,
  `PaperLib.SimpleGraph.averageDistance_cycleGraph_four`.
- **Isometric embeddings & subgraphs**: `PaperLib.SimpleGraph.IsIsometricEmbedding`,
  `PaperLib.SimpleGraph.isIsometricEmbedding_def`,
  `PaperLib.SimpleGraph.isIsometricEmbedding_iff`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.injective`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.adj_iff`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.toEmbedding`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.reachable_iff`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.dist_eq`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.preconnected`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.connected`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.isBipartite`,
  `PaperLib.SimpleGraph.isIsometricEmbedding_id`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.comp`,
  `PaperLib.SimpleGraph.Iso.isIsometricEmbedding`,
  `PaperLib.SimpleGraph.Preconnected.isIsometricEmbedding_iff_dist`,
  `PaperLib.SimpleGraph.IsIsometricSet`, `PaperLib.SimpleGraph.Subgraph.IsIsometric`,
  `PaperLib.SimpleGraph.Subgraph.IsIsometric.isInduced`,
  `PaperLib.SimpleGraph.Subgraph.isIsometric_iff_isInduced_and_isIsometricSet`.
- **Geodesic convexity & separation witness**: `PaperLib.SimpleGraph.IsGeodesicallyConvexSet`,
  `PaperLib.SimpleGraph.isGeodesicallyConvexSet_iff_walk_length_eq_dist`,
  `PaperLib.SimpleGraph.isGeodesicallyConvexSet_iff_reachable_dist`,
  `PaperLib.SimpleGraph.Preconnected.isGeodesicallyConvexSet_iff_dist`,
  `PaperLib.SimpleGraph.IsGeodesicallyConvexSet.preconnected_induce`,
  `PaperLib.SimpleGraph.IsGeodesicallyConvexSet.connected_induce`,
  `PaperLib.SimpleGraph.IsGeodesicallyConvexSet.isIsometricSet`,
  `PaperLib.SimpleGraph.Subgraph.IsGeodesicallyConvex`,
  `PaperLib.SimpleGraph.Subgraph.IsGeodesicallyConvex.isIsometric`,
  `PaperLib.SimpleGraph.isIsometricSet_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.not_isGeodesicallyConvexSet_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.isIsometric_induce_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.not_isGeodesicallyConvex_induce_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.exists_isIsometric_and_not_isGeodesicallyConvex_cycleGraph_four`.

## References

- D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*, J. Combin. Theory Ser. B (1973),
  doi:10.1016/0095-8956(73)90010-5.
- P. M. Winkler, *Isometric embedding in products of complete graphs*, Discrete Appl. Math.
  (1984), doi:10.1016/0166-218x(84)90069-6.
- S. Klavžar, I. Gutman, and B. Mohar, *Labeling of Benzenoid Systems which Reflects the
  Vertex-Distance Relations*, J. Chem. Inf. Comput. Sci. (1995), doi:10.1021/ci00025a030.
- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, CRC Press (2011),
  doi:10.1201/b10959.
* S. Prabhu, Sandi Klavžar, M. Anitha, M. Arulperumjothi, Paul Manuel, *Wiener and Average
  Distance of Irregular Square-Cell Configuration*, arXiv:2604.08992 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Ordered-Pair Wiener Index Identities, Box Products, and Hypercubes -/

section WienerIndex

variable {V : Type*} [Fintype V]

/-- Ordered-pair distance sum formula for `SimpleGraph.wienerIndex`:
`G.wienerIndex = (∑ u : V, ∑ v : V, G.dist u v) / 2`. -/
theorem wienerIndex_eq_sum_dist_div_two (G : SimpleGraph V) :
    G.wienerIndex = (∑ u : V, ∑ v : V, G.dist u v) / 2 := by
  simp_rw [G.wienerIndex_def, G.transmission_def]

/-- Twice the Wiener index equals the ordered-pair distance sum `∑ u, ∑ v, G.dist u v`. -/
theorem two_mul_wienerIndex_eq_sum_dist (G : SimpleGraph V) :
    2 * G.wienerIndex = ∑ u : V, ∑ v : V, G.dist u v := by
  simp_rw [G.two_mul_wienerIndex, G.transmission_def]

/-- The ordered-pair shortest-path distance sum `∑ u, ∑ v, G.dist u v` of any finite simple graph
is even. -/
theorem even_sum_dist (G : SimpleGraph V) : Even (∑ u : V, ∑ v : V, G.dist u v) := by
  rw [← two_mul_wienerIndex_eq_sum_dist G]
  exact even_two_mul _

/-- Rational cast identity `2 * (G.wienerIndex : ℚ) = ∑ u, ∑ v, (G.dist u v : ℚ)`. -/
theorem two_mul_wienerIndex_cast_rat (G : SimpleGraph V) :
    2 * (G.wienerIndex : ℚ) = ∑ u : V, ∑ v : V, (G.dist u v : ℚ) := by
  exact_mod_cast two_mul_wienerIndex_eq_sum_dist G

/-- Rational cast formula `(G.wienerIndex : ℚ) = (∑ u, ∑ v, (G.dist u v : ℚ)) / 2`. -/
theorem wienerIndex_cast_rat (G : SimpleGraph V) :
    (G.wienerIndex : ℚ) = (∑ u : V, ∑ v : V, (G.dist u v : ℚ)) / 2 := by
  rw [← two_mul_wienerIndex_cast_rat, mul_div_cancel_left₀ _ two_ne_zero]

/-- Real cast identity `2 * (G.wienerIndex : ℝ) = ∑ u, ∑ v, (G.dist u v : ℝ)`. -/
theorem two_mul_wienerIndex_cast_real (G : SimpleGraph V) :
    2 * (G.wienerIndex : ℝ) = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
  exact_mod_cast two_mul_wienerIndex_eq_sum_dist G

/-- Real cast formula `(G.wienerIndex : ℝ) = (∑ u, ∑ v, (G.dist u v : ℝ)) / 2`. -/
theorem wienerIndex_cast_real (G : SimpleGraph V) :
    (G.wienerIndex : ℝ) = (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / 2 := by
  rw [← two_mul_wienerIndex_cast_real, mul_div_cancel_left₀ _ two_ne_zero]

/-- On a finite vertex type of cardinality at most `1`, every graph has Wiener index `0`. -/
theorem wienerIndex_of_card_le_one (h : Fintype.card V ≤ 1) (G : SimpleGraph V) :
    G.wienerIndex = 0 := by
  have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
  exact G.wienerIndex_eq_zero_of_subsingleton

/-- Binomial-coefficient form of `SimpleGraph.wienerIndex_top`: the complete graph `⊤` on `V` has
Wiener index `(Fintype.card V).choose 2`. -/
theorem wienerIndex_top_eq_choose_two :
    (⊤ : SimpleGraph V).wienerIndex = (Fintype.card V).choose 2 := by
  rw [wienerIndex_top, Nat.choose_two_right]

/-- Every connected finite graph `G` satisfies the sharp lower bound
`(Fintype.card V).choose 2 ≤ G.wienerIndex` (attained by the complete graph `⊤`). -/
theorem Connected.choose_two_le_wienerIndex {G : SimpleGraph V} (hG : G.Connected) :
    (Fintype.card V).choose 2 ≤ G.wienerIndex := by
  classical
  have hle : 2 * (⊤ : SimpleGraph V).wienerIndex ≤ 2 * G.wienerIndex := by
    rw [two_mul_wienerIndex_eq_sum_dist, two_mul_wienerIndex_eq_sum_dist]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · rw [dist_top_of_ne huv]; exact hG.pos_dist_of_ne huv
  rw [wienerIndex_top_eq_choose_two] at hle
  omega

/-- Adding edges to a connected finite graph can only decrease or preserve its Wiener index. -/
theorem Connected.wienerIndex_anti {G G' : SimpleGraph V} (hG : G.Connected) (hle : G ≤ G') :
    G'.wienerIndex ≤ G.wienerIndex := by
  have h2 : 2 * G'.wienerIndex ≤ 2 * G.wienerIndex := by
    rw [two_mul_wienerIndex_eq_sum_dist, two_mul_wienerIndex_eq_sum_dist]
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ (hG u v).dist_anti hle
  omega

end WienerIndex

section BoxProductAndHypercube

/-- Coordinatewise reachable pairs in a binary Cartesian box product `G □ H` have additive
integer shortest-path distance. -/
theorem Reachable.dist_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h₁ : G.Reachable x.1 y.1) (h₂ : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hreach : (G □ H).Reachable x y := reachable_boxProd.mpr ⟨h₁, h₂⟩
  exact ENat.natCast_inj.mp <| by
    rw [hreach.coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
      h₁.coe_dist_eq_edist, h₂.coe_dist_eq_edist]

/-- On a Cartesian box product `G □ H` of connected simple graphs, shortest-path distance equals
the sum of factor shortest-path distances. -/
theorem Connected.dist_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  Reachable.dist_boxProd (hG x.1 y.1) (hH x.2 y.2)

/-- **Cartesian box-product formula for the Wiener index**: for finite connected simple graphs
`G` and `H`, `(G □ H).wienerIndex = |V(H)|^2 * G.wienerIndex + |V(G)|^2 * H.wienerIndex`. -/
theorem Connected.wienerIndex_boxProd {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).wienerIndex =
      Fintype.card W ^ 2 * G.wienerIndex + Fintype.card V ^ 2 * H.wienerIndex := by
  have hsumG : ∑ u₁ : V, ∑ _w₁ : W, ∑ u₂ : V, ∑ _w₂ : W, G.dist u₁ u₂ =
      Fintype.card W ^ 2 * (2 * G.wienerIndex) := by
    have hinner : ∀ u₁ : V, (∑ _w₁ : W, ∑ u₂ : V, ∑ _w₂ : W, G.dist u₁ u₂) =
        Fintype.card W * (Fintype.card W * ∑ u₂ : V, G.dist u₁ u₂) := fun u₁ ↦ by
      simp [Finset.sum_const, Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [← two_mul_wienerIndex_eq_sum_dist]; ring
  have hsumH : ∑ _u₁ : V, ∑ w₁ : W, ∑ _u₂ : V, ∑ w₂ : W, H.dist w₁ w₂ =
      Fintype.card V ^ 2 * (2 * H.wienerIndex) := by
    have hinner : ∀ w₁ : W, (∑ _u₂ : V, ∑ w₂ : W, H.dist w₁ w₂) =
        Fintype.card V * ∑ w₂ : W, H.dist w₁ w₂ := fun w₁ ↦ by
      simp [Finset.sum_const]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
    rw [← two_mul_wienerIndex_eq_sum_dist]; ring
  have h2 : 2 * (G □ H).wienerIndex =
      2 * (Fintype.card W ^ 2 * G.wienerIndex + Fintype.card V ^ 2 * H.wienerIndex) := by
    rw [two_mul_wienerIndex_eq_sum_dist, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Connected.dist_boxProd hG hH, Finset.sum_add_distrib]
    rw [hsumG, hsumH]; ring
  omega

@[grind =]
theorem wienerIndex_hypercubeGraph_zero : (hypercubeGraph 0).wienerIndex = 0 :=
  wienerIndex_eq_zero_of_subsingleton _

/-- **Wiener index of the $(n + 1)$-dimensional hypercube**:
`(hypercubeGraph (n + 1)).wienerIndex = (n + 1) * 2 ^ (2 * n)`. -/
theorem wienerIndex_hypercubeGraph (n : ℕ) :
    (hypercubeGraph (n + 1)).wienerIndex = (n + 1) * 2 ^ (2 * n) := by
  have h1 : (hypercubeGraph 1).wienerIndex = 1 := by
    rw [hypercubeGraph_eq_hammingGraph,
      (hammingGraphUniqueIsoTop (Fin 1) Bool).wienerIndex_eq, wienerIndex_top_eq_choose_two]
    decide
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [(hypercubeGraphAddIsoBoxProd (n + 1) 1).wienerIndex_eq,
      Connected.wienerIndex_boxProd (connected_hypercubeGraph (n + 1))
        (connected_hypercubeGraph 1),
      ih, h1]
    have hc : ∀ k : ℕ, Fintype.card (Fin k → Bool) = 2 ^ k := fun k ↦ by simp
    rw [hc 1, hc (n + 1)]; ring

/-- For `1 ≤ n`, the $n$-dimensional hypercube $Q_n$ has Wiener index `n * 2 ^ (2 * n - 2)`. -/
theorem wienerIndex_hypercubeGraph_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).wienerIndex = n * 2 ^ (2 * n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa [Nat.mul_add] using wienerIndex_hypercubeGraph k

end BoxProductAndHypercube

/-! ### 2. Average Distance -/

section AverageDistance

variable {V : Type*} [Fintype V]

/-- The *average distance* (mean distance) `μ(G)` of a finite simple graph `G`, valued in `ℚ` and
defined as `(2 * G.wienerIndex) / (|V| * (|V| - 1))` (equal to `0` when `|V| ≤ 1`). -/
@[expose] noncomputable def averageDistance (G : SimpleGraph V) : ℚ :=
  (2 * (G.wienerIndex : ℚ)) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

/-- Definitional unfolding of `PaperLib.SimpleGraph.averageDistance`. -/
theorem averageDistance_def (G : SimpleGraph V) :
    averageDistance G =
      (2 * (G.wienerIndex : ℚ)) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := rfl

@[simp, grind =]
theorem averageDistance_bot : averageDistance (⊥ : SimpleGraph V) = 0 := by
  simp [averageDistance_def]

/-- When `Fintype.card V ≤ 1`, the average distance of `G` is `0`. -/
theorem averageDistance_of_card_le_one (h : Fintype.card V ≤ 1) (G : SimpleGraph V) :
    averageDistance G = 0 := by
  rw [averageDistance_def, wienerIndex_of_card_le_one h G]; simp

/-- On a subsingleton vertex type, the average distance of `G` is `0`. -/
theorem averageDistance_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    averageDistance G = 0 :=
  averageDistance_of_card_le_one (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) G

/-- The average distance of any finite simple graph is nonnegative. -/
theorem averageDistance_nonneg (G : SimpleGraph V) : 0 ≤ averageDistance G := by
  by_cases h : Fintype.card V ≤ 1
  · rw [averageDistance_of_card_le_one h G]
  · rw [averageDistance_def]
    have hcard : (1 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    exact div_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hcard))

/-- Clearing the denominator of `PaperLib.SimpleGraph.averageDistance` yields
`2 * (G.wienerIndex : ℚ)` unconditionally (both sides vanish when `Fintype.card V ≤ 1`). -/
theorem averageDistance_mul_card_mul_sub_one (G : SimpleGraph V) :
    averageDistance G * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) =
      2 * (G.wienerIndex : ℚ) := by
  by_cases h : Fintype.card V ≤ 1
  · rw [averageDistance_of_card_le_one h G, wienerIndex_of_card_le_one h G]; simp
  · rw [averageDistance_def]
    have h2 : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
    exact div_mul_cancel₀ _ (mul_ne_zero (by linarith) (by linarith))

/-- Expression of `PaperLib.SimpleGraph.averageDistance` directly in terms of the ordered-pair
distance sum. -/
theorem averageDistance_eq_sum_dist_div (G : SimpleGraph V) :
    averageDistance G =
      (∑ u : V, ∑ v : V, (G.dist u v : ℚ)) /
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := by
  rw [averageDistance_def, two_mul_wienerIndex_cast_rat]

/-- On at least `2` vertices, the complete graph `⊤` has average distance `1`. -/
theorem averageDistance_top (h : 2 ≤ Fintype.card V) :
    averageDistance (⊤ : SimpleGraph V) = 1 := by
  have h1 : 1 ≤ Fintype.card V := by omega
  have h2W : (2 * ((⊤ : SimpleGraph V).wienerIndex : ℚ)) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
    have hnat : 2 * (⊤ : SimpleGraph V).wienerIndex = Fintype.card V * (Fintype.card V - 1) := by
      rw [two_mul_wienerIndex]; simp [transmission_top]
    have hcast : (2 * ((⊤ : SimpleGraph V).wienerIndex : ℚ)) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    rw [hcast, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have h2 : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast h
  rw [averageDistance_def, h2W, div_self (mul_ne_zero (by linarith) (by linarith))]

/-- On any nontrivial finite vertex type, the complete graph `⊤` has average distance `1`. -/
theorem averageDistance_top_of_nontrivial [Nontrivial V] :
    averageDistance (⊤ : SimpleGraph V) = 1 :=
  averageDistance_top Fintype.one_lt_card

/-- Every connected finite graph on at least `2` vertices has average distance at least `1`. -/
theorem Connected.one_le_averageDistance {G : SimpleGraph V} (hG : G.Connected)
    (h : 2 ≤ Fintype.card V) : 1 ≤ averageDistance G := by
  rw [← averageDistance_top h, averageDistance_def, averageDistance_def]
  have h2 : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast h
  have hden : 0 < (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) :=
    mul_pos (by linarith) (by linarith)
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hle : (⊤ : SimpleGraph V).wienerIndex ≤ G.wienerIndex := by
    simpa [wienerIndex_top_eq_choose_two] using Connected.choose_two_le_wienerIndex hG
  exact_mod_cast Nat.mul_le_mul_left 2 hle

/-- Every connected finite graph on a nontrivial vertex type has average distance at least `1`. -/
theorem Connected.one_le_averageDistance_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ averageDistance G :=
  Connected.one_le_averageDistance hG Fintype.one_lt_card

/-- Graph isomorphisms preserve the average distance. -/
theorem Iso.averageDistance_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : averageDistance G = averageDistance H := by
  rw [averageDistance_def, averageDistance_def, e.wienerIndex_eq, Fintype.card_congr e.toEquiv]

end AverageDistance

/-! ### 3. Isometric Graph Embeddings, Isometric Sets, and Isometric Subgraphs -/

section IsometricEmbedding

/-- A map `f : V → W` is an *isometric graph embedding* from `G` into `H` if it preserves the
extended shortest-path distance `edist` between all pairs of vertices. -/
@[expose] def IsIsometricEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) : Prop :=
  ∀ u v : V, G.edist u v = H.edist (f u) (f v)

/-- Definitional equality for `PaperLib.SimpleGraph.IsIsometricEmbedding`. -/
theorem isIsometricEmbedding_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) :
    IsIsometricEmbedding G H f = (∀ u v : V, G.edist u v = H.edist (f u) (f v)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsIsometricEmbedding`. -/
@[grind =]
theorem isIsometricEmbedding_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} :
    IsIsometricEmbedding G H f ↔ ∀ u v : V, G.edist u v = H.edist (f u) (f v) := Iff.rfl

/-- Extended-distance preservation under `PaperLib.SimpleGraph.IsIsometricEmbedding`. -/
theorem IsIsometricEmbedding.edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) (u v : V) :
    G.edist u v = H.edist (f u) (f v) := hf u v

/-- Every isometric graph embedding is injective on vertices. -/
theorem IsIsometricEmbedding.injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) : Function.Injective f := fun u v huv ↦ by
  rw [← G.edist_eq_zero_iff, hf u v, huv, H.edist_self]

/-- Every isometric graph embedding preserves and reflects adjacency
(`G.Adj u v ↔ H.Adj (f u) (f v)`). -/
theorem IsIsometricEmbedding.adj_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) {u v : V} :
    G.Adj u v ↔ H.Adj (f u) (f v) := by
  rw [← G.edist_eq_one_iff_adj, ← H.edist_eq_one_iff_adj, hf u v]

/-- Bundled induced graph embedding `G ↪g H` associated to an isometric graph embedding. -/
@[expose] def IsIsometricEmbedding.toEmbedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) : G ↪g H where
  toFun := f
  inj' := hf.injective
  map_rel_iff' := hf.adj_iff.symm

@[simp, grind =]
theorem IsIsometricEmbedding.coe_toEmbedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) : (hf.toEmbedding : V → W) = f := rfl

@[simp, grind =]
theorem IsIsometricEmbedding.toEmbedding_apply {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} (hf : IsIsometricEmbedding G H f) (u : V) :
    hf.toEmbedding u = f u := rfl

/-- An isometric graph embedding preserves and reflects vertex reachability. -/
theorem IsIsometricEmbedding.reachable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) {u v : V} :
    G.Reachable u v ↔ H.Reachable (f u) (f v) := by
  rw [← edist_ne_top_iff_reachable, ← edist_ne_top_iff_reachable, hf u v]

/-- Every isometric graph embedding preserves integer shortest-path distances `G.dist`. -/
theorem IsIsometricEmbedding.dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) (u v : V) :
    G.dist u v = H.dist (f u) (f v) := by rw [SimpleGraph.dist, SimpleGraph.dist, hf u v]

/-- Any graph admitting an isometric embedding into a preconnected graph is preconnected. -/
theorem IsIsometricEmbedding.preconnected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) (hH : H.Preconnected) :
    G.Preconnected := fun u v ↦ hf.reachable_iff.mpr (hH (f u) (f v))

/-- Any nonempty graph admitting an isometric embedding into a preconnected graph is connected. -/
theorem IsIsometricEmbedding.connected {V W : Type*} [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} (hf : IsIsometricEmbedding G H f) (hH : H.Preconnected) :
    G.Connected := ⟨hf.preconnected hH⟩

/-- Any graph admitting an isometric embedding into a bipartite graph is bipartite. -/
theorem IsIsometricEmbedding.isBipartite {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) (hH : H.IsBipartite) :
    G.IsBipartite := let ⟨c⟩ := hH; ⟨c.comp hf.toEmbedding.toHom⟩

/-- The identity map is an isometric graph embedding. -/
theorem isIsometricEmbedding_id {V : Type*} (G : SimpleGraph V) :
    IsIsometricEmbedding G G id := fun _ _ ↦ rfl

/-- Isometric graph embeddings are closed under composition. -/
theorem IsIsometricEmbedding.comp {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} {f : U → V} {g : V → W} (hg : IsIsometricEmbedding H K g)
    (hf : IsIsometricEmbedding G H f) :
    IsIsometricEmbedding G K (g ∘ f) := fun u v ↦ (hf u v).trans (hg (f u) (f v))

/-- Every graph isomorphism `e : G ≃g H` is an isometric graph embedding. -/
theorem Iso.isIsometricEmbedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsIsometricEmbedding G H e := fun u v ↦ (e.edist_eq u v).symm

/-- Between preconnected graphs, a map is an isometric graph embedding if and only if it preserves
integer shortest-path distances `dist`. -/
theorem Preconnected.isIsometricEmbedding_iff_dist {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Preconnected) (hH : H.Preconnected) {f : V → W} :
    IsIsometricEmbedding G H f ↔ ∀ u v : V, G.dist u v = H.dist (f u) (f v) := by
  refine ⟨fun hf ↦ hf.dist_eq, fun h u v ↦ ?_⟩
  rw [← (hG u v).coe_dist_eq_edist, ← (hH (f u) (f v)).coe_dist_eq_edist, h u v]

end IsometricEmbedding

section IsometricSubgraphs

/-- A subset `S : Set V` is an *isometric subset* of `G` if the induced subgraph `G.induce S`
preserves extended shortest-path distances to `G`. -/
@[expose] def IsIsometricSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val

theorem isIsometricSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsIsometricSet G S = (∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val) := rfl

@[grind =]
theorem isIsometricSet_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsIsometricSet G S ↔ ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val := Iff.rfl

/-- `S` is an isometric subset of `G` if and only if `Subtype.val : S → V` is an isometric
embedding from `G.induce S` to `G`. -/
theorem isIsometricSet_iff_isIsometricEmbedding {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsIsometricSet G S ↔ IsIsometricEmbedding (G.induce S) G Subtype.val := Iff.rfl

theorem IsIsometricSet.isIsometricEmbedding {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsIsometricSet G S) : IsIsometricEmbedding (G.induce S) G Subtype.val := hS

theorem IsIsometricSet.edist_eq {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsIsometricSet G S) (u v : S) : (G.induce S).edist u v = G.edist u.val v.val := hS u v

theorem IsIsometricSet.dist_eq {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsIsometricSet G S) (u v : S) : (G.induce S).dist u v = G.dist u.val v.val :=
  hS.isIsometricEmbedding.dist_eq u v

@[simp]
theorem isIsometricSet_empty {V : Type*} (G : SimpleGraph V) :
    IsIsometricSet G (∅ : Set V) := fun u ↦ u.property.elim

@[simp]
theorem isIsometricSet_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    IsIsometricSet G ({x} : Set V) := fun u v ↦ by
  obtain rfl : u = v := Subtype.ext (u.property.trans v.property.symm); simp

@[simp]
theorem isIsometricSet_univ {V : Type*} (G : SimpleGraph V) :
    IsIsometricSet G (Set.univ : Set V) := fun u v ↦ (G.induceUnivIso.edist_eq u v).symm

namespace Subgraph

/-- A subgraph `H : G.Subgraph` is an *isometric subgraph* of `G` if `H.coe` has the same extended
shortest-path distance as `G` on `H.verts`. -/
@[expose] def IsIsometric {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∀ u v : H.verts, H.coe.edist u v = G.edist u.val v.val

theorem isIsometric_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    IsIsometric H = (∀ u v : H.verts, H.coe.edist u v = G.edist u.val v.val) := rfl

@[grind =]
theorem isIsometric_iff {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    IsIsometric H ↔ ∀ u v : H.verts, H.coe.edist u v = G.edist u.val v.val := Iff.rfl

/-- `H : G.Subgraph` is isometric in `G` if and only if `Subtype.val : H.verts → V` is an isometric
graph embedding from `H.coe` into `G`. -/
theorem isIsometric_iff_isIsometricEmbedding {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    IsIsometric H ↔ IsIsometricEmbedding H.coe G Subtype.val := Iff.rfl

theorem IsIsometric.isIsometricEmbedding {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsIsometric H) : IsIsometricEmbedding H.coe G Subtype.val := hH

theorem IsIsometric.edist_eq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsIsometric H) (u v : H.verts) : H.coe.edist u v = G.edist u.val v.val := hH u v

theorem IsIsometric.dist_eq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsIsometric H) (u v : H.verts) : H.coe.dist u v = G.dist u.val v.val :=
  hH.isIsometricEmbedding.dist_eq u v

/-- Every isometric subgraph of `G` is necessarily an induced subgraph of `G`. -/
theorem IsIsometric.isInduced {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsIsometric H) : H.IsInduced := fun u hu v hv hadj ↦
  (H.coe_adj ⟨u, hu⟩ ⟨v, hv⟩).mp (hH.isIsometricEmbedding.adj_iff.mpr hadj)

/-- For the induced subgraph `(⊤ : G.Subgraph).induce S`, subgraph isometricity is equivalent to
`PaperLib.SimpleGraph.IsIsometricSet G S`. -/
@[simp, grind =]
theorem isIsometric_induce_top_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsIsometric ((⊤ : G.Subgraph).induce S) ↔ IsIsometricSet G S := by
  change (∀ u v : S, ((⊤ : G.Subgraph).induce S).coe.edist u v = G.edist u.val v.val) ↔ _
  rw [← G.induce_eq_coe_induce_top S]; rfl

/-- A subgraph `H : G.Subgraph` is isometric in `G` if and only if `H` is induced and `H.verts` is
an isometric subset of `G`. -/
theorem isIsometric_iff_isInduced_and_isIsometricSet {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} :
    IsIsometric H ↔ H.IsInduced ∧ IsIsometricSet G H.verts := by
  refine ⟨fun hH ↦ ?_, fun ⟨hInd, hSet⟩ ↦ ?_⟩
  · have hInd := hH.isInduced
    refine ⟨hInd, ?_⟩
    rwa [← isIsometric_induce_top_iff, hInd.induce_top_verts]
  · rwa [← hInd.induce_top_verts, isIsometric_induce_top_iff]

end Subgraph

end IsometricSubgraphs

/-! ### 4. Geodesically Convex Sets/Subgraphs and Separation Witness on $C_4$ -/

section GeodesicConvexity

/-- A subset `S : Set V` is *geodesically convex* in `G` if every vertex of every shortest walk in
`G` between two vertices of `S` (meaning a walk `w` with `(w.length : ℕ∞) = G.edist u v`) belongs
to `S`. -/
@[expose] def IsGeodesicallyConvexSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ w : G.Walk u v, (w.length : ℕ∞) = G.edist u v →
    ∀ x ∈ w.support, x ∈ S

theorem isGeodesicallyConvexSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsGeodesicallyConvexSet G S =
      (∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ w : G.Walk u v, (w.length : ℕ∞) = G.edist u v →
        ∀ x ∈ w.support, x ∈ S) := rfl

@[grind =]
theorem isGeodesicallyConvexSet_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsGeodesicallyConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ w : G.Walk u v, (w.length : ℕ∞) = G.edist u v →
        ∀ x ∈ w.support, x ∈ S := Iff.rfl

/-- Since the existence of a walk `w : G.Walk u v` already witnesses `G.Reachable u v`, the
condition `(w.length : ℕ∞) = G.edist u v` in `PaperLib.SimpleGraph.IsGeodesicallyConvexSet` is
equivalent to `w.length = G.dist u v` without any connectivity hypothesis on `G`. -/
theorem isGeodesicallyConvexSet_iff_walk_length_eq_dist {V : Type*} {G : SimpleGraph V}
    {S : Set V} :
    IsGeodesicallyConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ w : G.Walk u v, w.length = G.dist u v →
        ∀ x ∈ w.support, x ∈ S := by
  refine ⟨fun hS u v hu hv w hw ↦ hS hu hv w ?_, fun hS u v hu hv w hw ↦ hS hu hv w ?_⟩
  · rw [← w.reachable.coe_dist_eq_edist, hw]
  · exact ENat.natCast_inj.mp (hw.trans w.reachable.coe_dist_eq_edist.symm)

@[simp]
theorem isGeodesicallyConvexSet_empty {V : Type*} (G : SimpleGraph V) :
    IsGeodesicallyConvexSet G (∅ : Set V) := fun _ _ hu ↦ hu.elim

@[simp]
theorem isGeodesicallyConvexSet_singleton {V : Type*} (G : SimpleGraph V) (a : V) :
    IsGeodesicallyConvexSet G ({a} : Set V) := by
  rw [isGeodesicallyConvexSet_iff_walk_length_eq_dist]
  rintro u v rfl rfl w hw x hx
  rw [dist_self] at hw
  cases w with
  | nil => simpa using hx
  | cons _ _ => simp at hw

@[simp]
theorem isGeodesicallyConvexSet_univ {V : Type*} (G : SimpleGraph V) :
    IsGeodesicallyConvexSet G (Set.univ : Set V) := fun _ _ _ _ _ _ _ _ ↦ trivial

/-- Binary intersections of geodesically convex sets are geodesically convex. -/
theorem IsGeodesicallyConvexSet.inter {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hS : IsGeodesicallyConvexSet G S) (hT : IsGeodesicallyConvexSet G T) :
    IsGeodesicallyConvexSet G (S ∩ T) :=
  fun _ _ hu hv w hw x hx ↦ ⟨hS hu.1 hv.1 w hw x hx, hT hu.2 hv.2 w hw x hx⟩

/-- Arbitrary intersections of geodesically convex sets are geodesically convex. -/
theorem IsGeodesicallyConvexSet.sInter {V : Type*} {G : SimpleGraph V} {𝒞 : Set (Set V)}
    (h𝒞 : ∀ S ∈ 𝒞, IsGeodesicallyConvexSet G S) :
    IsGeodesicallyConvexSet G (⋂₀ 𝒞) :=
  fun _ _ hu hv w hw x hx S hS ↦ h𝒞 S hS (hu S hS) (hv S hS) w hw x hx

/-- Interval-equation characterization of `PaperLib.SimpleGraph.IsGeodesicallyConvexSet` on
arbitrary simple graphs via reachable intermediate vertices satisfying
`G.dist u v = G.dist u x + G.dist x v`. -/
theorem isGeodesicallyConvexSet_iff_reachable_dist {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsGeodesicallyConvexSet G S ↔
      ∀ ⦃u v x : V⦄, u ∈ S → v ∈ S → G.Reachable u x → G.Reachable x v →
        G.dist u v = G.dist u x + G.dist x v → x ∈ S := by
  rw [isGeodesicallyConvexSet_iff_walk_length_eq_dist]
  constructor
  · intro hS u v x hu hv hux hxv hd
    obtain ⟨p₁, hp₁⟩ := hux.exists_walk_length_eq_dist
    obtain ⟨p₂, hp₂⟩ := hxv.exists_walk_length_eq_dist
    have hlen : (p₁.append p₂).length = G.dist u v := by rw [Walk.length_append, hp₁, hp₂, hd]
    have hx : x ∈ (p₁.append p₂).support := by
      rw [Walk.support_append]; exact List.mem_append_left _ p₁.end_mem_support
    exact hS hu hv (p₁.append p₂) hlen x hx
  · intro hdist u v hu hv w hw x hx
    classical
    let p₁ := w.takeUntil x hx
    let p₂ := w.dropUntil x hx
    have hlen : p₁.length + p₂.length = G.dist u v := by
      rw [← Walk.length_append, w.take_spec hx, hw]
    have hle₁ : G.dist u x ≤ p₁.length := dist_le p₁
    have hle₂ : G.dist x v ≤ p₂.length := dist_le p₂
    have htri : G.dist u v ≤ G.dist u x + G.dist x v := p₁.reachable.dist_triangle_left v
    exact hdist hu hv p₁.reachable p₂.reachable (by omega)

/-- On a preconnected graph, `S` is geodesically convex if and only if `S` is closed under metric
betweenness `G.dist u v = G.dist u x + G.dist x v`. -/
theorem Preconnected.isGeodesicallyConvexSet_iff_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) {S : Set V} :
    IsGeodesicallyConvexSet G S ↔
      ∀ ⦃u v x : V⦄, u ∈ S → v ∈ S → G.dist u v = G.dist u x + G.dist x v → x ∈ S := by
  rw [isGeodesicallyConvexSet_iff_reachable_dist]
  exact ⟨fun h u v x hu hv hd ↦ h hu hv (hG u x) (hG x v) hd,
    fun h u v x hu hv _ _ hd ↦ h hu hv hd⟩

/-- **Every geodesically convex vertex subset is isometric**: if `S` is geodesically convex in `G`,
then `G.induce S` has the same extended shortest-path distance as `G`. -/
theorem IsGeodesicallyConvexSet.isIsometricSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsGeodesicallyConvexSet G S) : IsIsometricSet G S := fun u v ↦ by
  refine le_antisymm ?_ ((Embedding.induce S).toHom.edist_le u v)
  by_cases htop : G.edist u.val v.val = ⊤
  · simp [htop]
  · obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top htop
    let w' : (G.induce S).Walk u v := w.induce S (hS u.property v.property w hw)
    have hw'_len : w'.length = w.length := by
      have hmap := congrArg Walk.length (w.map_induce (hS u.property v.property w hw))
      rwa [Walk.length_map] at hmap
    calc
      (G.induce S).edist u v ≤ (w'.length : ℕ∞) := edist_le w'
      _ = (w.length : ℕ∞) := by rw [hw'_len]
      _ = G.edist u.val v.val := hw

/-- If `S` is geodesically convex in a preconnected graph `G`, then `G.induce S` is preconnected. -/
theorem IsGeodesicallyConvexSet.preconnected_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsGeodesicallyConvexSet G S) (hG : G.Preconnected) :
    (G.induce S).Preconnected :=
  hS.isIsometricSet.isIsometricEmbedding.preconnected hG

/-- If `S` is nonempty and geodesically convex in a preconnected graph `G`, then `G.induce S` is
connected. -/
theorem IsGeodesicallyConvexSet.connected_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsGeodesicallyConvexSet G S) (hne : S.Nonempty) (hG : G.Preconnected) :
    (G.induce S).Connected := by
  have _ : Nonempty S := hne.to_subtype
  exact hS.isIsometricSet.isIsometricEmbedding.connected hG

namespace Subgraph

/-- A subgraph `H : G.Subgraph` is *geodesically convex* in `G` if `H` is an induced subgraph of
`G` and its vertex set `H.verts` is geodesically convex in `G`. -/
@[expose] def IsGeodesicallyConvex {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  H.IsInduced ∧ IsGeodesicallyConvexSet G H.verts

theorem isGeodesicallyConvex_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    IsGeodesicallyConvex H = (H.IsInduced ∧ IsGeodesicallyConvexSet G H.verts) := rfl

@[grind =]
theorem isGeodesicallyConvex_iff {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    IsGeodesicallyConvex H ↔ H.IsInduced ∧ IsGeodesicallyConvexSet G H.verts := Iff.rfl

theorem IsGeodesicallyConvex.isInduced {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsGeodesicallyConvex H) : H.IsInduced := hH.1

theorem IsGeodesicallyConvex.isGeodesicallyConvexSet_verts {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hH : IsGeodesicallyConvex H) : IsGeodesicallyConvexSet G H.verts := hH.2

/-- For the induced subgraph `(⊤ : G.Subgraph).induce S`, subgraph geodesic convexity is
equivalent to `PaperLib.SimpleGraph.IsGeodesicallyConvexSet G S`. -/
@[simp, grind =]
theorem isGeodesicallyConvex_induce_top_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsGeodesicallyConvex ((⊤ : G.Subgraph).induce S) ↔ IsGeodesicallyConvexSet G S :=
  ⟨fun h ↦ h.2, fun hS ↦ ⟨fun _ hu _ hv hadj ↦
    ⟨hu, hv, _root_.SimpleGraph.Subgraph.top_adj.mpr hadj⟩, hS⟩⟩

/-- **Every geodesically convex subgraph is an isometric subgraph**. -/
theorem IsGeodesicallyConvex.isIsometric {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsGeodesicallyConvex H) : IsIsometric H :=
  isIsometric_iff_isInduced_and_isIsometricSet.mpr ⟨hH.1, hH.2.isIsometricSet⟩

end Subgraph

/-! ### 5. Concrete Evaluations and Separation Counterexample on `cycleGraph 4` -/

private lemma edist_cycleGraph_four_zero_two :
    (cycleGraph 4).edist (0 : Fin 4) (2 : Fin 4) = 2 :=
  edist_eq_two_iff.mpr ⟨by decide, by decide,
    ⟨1, (cycleGraph 4).mem_commonNeighbors.mpr ⟨by decide, by decide⟩⟩⟩

private lemma edist_cycleGraph_four_one_three :
    (cycleGraph 4).edist (1 : Fin 4) (3 : Fin 4) = 2 :=
  edist_eq_two_iff.mpr ⟨by decide, by decide,
    ⟨2, (cycleGraph 4).mem_commonNeighbors.mpr ⟨by decide, by decide⟩⟩⟩

private lemma dist_cycleGraph_four (u v : Fin 4) :
    (cycleGraph 4).dist u v =
      if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : (cycleGraph 4).Adj u v
    · simp only [huv, hadj, ↓reduceIte]; exact dist_eq_one_iff_adj.mpr hadj
    · simp only [huv, hadj, ↓reduceIte]
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact absurd (by decide) hadj
      · change (cycleGraph 4).dist 0 2 = 2
        rw [SimpleGraph.dist, edist_cycleGraph_four_zero_two]; rfl
      · exact absurd (by decide) hadj
      · exact absurd (by decide) hadj
      · exact absurd rfl huv
      · exact absurd (by decide) hadj
      · change (cycleGraph 4).dist 1 3 = 2
        rw [SimpleGraph.dist, edist_cycleGraph_four_one_three]; rfl
      · change (cycleGraph 4).dist 2 0 = 2
        rw [SimpleGraph.dist_comm, SimpleGraph.dist, edist_cycleGraph_four_zero_two]; rfl
      · exact absurd (by decide) hadj
      · exact absurd rfl huv
      · exact absurd (by decide) hadj
      · exact absurd (by decide) hadj
      · change (cycleGraph 4).dist 3 1 = 2
        rw [SimpleGraph.dist_comm, SimpleGraph.dist, edist_cycleGraph_four_one_three]; rfl
      · exact absurd (by decide) hadj
      · exact absurd rfl huv

/-- The $4$-cycle `cycleGraph 4` has Wiener index `8`. -/
theorem wienerIndex_cycleGraph_four : (cycleGraph 4).wienerIndex = 8 := by
  rw [wienerIndex_eq_sum_dist_div_two]; simp only [dist_cycleGraph_four]; decide

/-- The $4$-cycle `cycleGraph 4` has average distance `4 / 3`. -/
theorem averageDistance_cycleGraph_four : averageDistance (cycleGraph 4) = 4 / 3 := by
  rw [averageDistance_def, wienerIndex_cycleGraph_four]; norm_num

/-- In `cycleGraph 4`, the $3$-vertex subset `{0, 1, 2}` (inducing $P_3$) is an isometric subset. -/
theorem isIsometricSet_cycleGraph_four_zero_one_two :
    IsIsometricSet (cycleGraph 4) ({0, 1, 2} : Set (Fin 4)) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hind02 :
      ((cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4))).edist ⟨0, by simp⟩ ⟨2, by simp⟩ = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by decide, by change ¬ (cycleGraph 4).Adj 0 2; decide, ⟨⟨1, by simp⟩, ?_⟩⟩
    rw [mem_commonNeighbors]
    exact ⟨by change (cycleGraph 4).Adj 0 1; decide, by change (cycleGraph 4).Adj 2 1; decide⟩
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · simp
  · rw [edist_eq_one_iff_adj.mpr (by change (cycleGraph 4).Adj 0 1; decide),
      edist_eq_one_iff_adj.mpr (by decide)]
  · exact hind02.trans edist_cycleGraph_four_zero_two.symm
  · rw [edist_eq_one_iff_adj.mpr (by change (cycleGraph 4).Adj 1 0; decide),
      edist_eq_one_iff_adj.mpr (by decide)]
  · simp
  · rw [edist_eq_one_iff_adj.mpr (by change (cycleGraph 4).Adj 1 2; decide),
      edist_eq_one_iff_adj.mpr (by decide)]
  · rw [edist_comm, hind02, edist_comm, edist_cycleGraph_four_zero_two]
  · rw [edist_eq_one_iff_adj.mpr (by change (cycleGraph 4).Adj 2 1; decide),
      edist_eq_one_iff_adj.mpr (by decide)]
  · simp

/-- In `cycleGraph 4`, the $3$-vertex subset `{0, 1, 2}` is **not** geodesically convex because
the shortest path `(0, 3, 2)` of length `2 = edist 0 2` visits `3 ∉ {0, 1, 2}`. -/
theorem not_isGeodesicallyConvexSet_cycleGraph_four_zero_one_two :
    ¬ IsGeodesicallyConvexSet (cycleGraph 4) ({0, 1, 2} : Set (Fin 4)) := by
  intro hconv
  have h03 : (cycleGraph 4).Adj (0 : Fin 4) 3 := by decide
  have h32 : (cycleGraph 4).Adj (3 : Fin 4) 2 := by decide
  let w : (cycleGraph 4).Walk 0 2 := .cons h03 (.cons h32 .nil)
  have hlen : (w.length : ℕ∞) = (cycleGraph 4).edist 0 2 := by
    rw [edist_cycleGraph_four_zero_two]; rfl
  have hmem : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) :=
    hconv (by simp) (by simp) w hlen 3 (by simp [w])
  simp at hmem

/-- The induced $3$-vertex path subgraph on `{0, 1, 2}` in `cycleGraph 4` is an isometric
subgraph. -/
theorem isIsometric_induce_cycleGraph_four_zero_one_two :
    Subgraph.IsIsometric ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4))) :=
  Subgraph.isIsometric_induce_top_iff.mpr isIsometricSet_cycleGraph_four_zero_one_two

/-- The induced $3$-vertex path subgraph on `{0, 1, 2}` in `cycleGraph 4` is **not** geodesically
convex. -/
theorem not_isGeodesicallyConvex_induce_cycleGraph_four_zero_one_two :
    ¬ Subgraph.IsGeodesicallyConvex
      ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4))) := by
  rw [Subgraph.isGeodesicallyConvex_induce_top_iff]
  exact not_isGeodesicallyConvexSet_cycleGraph_four_zero_one_two

/-- Explicit witness that isometric subgraphs need not be geodesically convex: `cycleGraph 4`
admits an induced isometric subgraph that is not geodesically convex. -/
theorem exists_isIsometric_and_not_isGeodesicallyConvex_cycleGraph_four :
    ∃ H : (cycleGraph 4).Subgraph,
      H.IsInduced ∧ Subgraph.IsIsometric H ∧ ¬ Subgraph.IsGeodesicallyConvex H :=
  ⟨(⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4)),
    fun _ hu _ hv hadj ↦ ⟨hu, hv, _root_.SimpleGraph.Subgraph.top_adj.mpr hadj⟩,
    isIsometric_induce_cycleGraph_four_zero_one_two,
    not_isGeodesicallyConvex_induce_cycleGraph_four_zero_one_two⟩

end GeodesicConvexity

end PaperLib.SimpleGraph
