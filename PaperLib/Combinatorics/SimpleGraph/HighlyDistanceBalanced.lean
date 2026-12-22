/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Highly Distance-Balanced Graphs, Vertex Transitivity, and Abelian Cayley Graphs

This module extends `PaperLib.Combinatorics.SimpleGraph.DistanceBalanced` with the theory of
highly distance-balanced simple graphs, the transmission-regularity proof that every finite
connected nontrivial vertex-transitive graph (in particular every finite connected nontrivial Cayley
graph) is distance-balanced, general Cayley graph reductions for $\ell$-distance balance, and the
theorem that every connected Cayley graph of an abelian group is highly distance-balanced:

1. **Highly distance-balanced graphs (`SimpleGraph.IsHighlyDistanceBalanced`)**:
   a simple graph `G : SimpleGraph V` is highly distance-balanced if it is connected and
   $\ell$-distance-balanced for every integer scale $1 \le \ell \le \mathrm{ediam}(G)$,
   equivalently connected with every pair of vertices `x, y : V` distance-balanced
   (`SimpleGraph.isHighlyDistanceBalanced_iff_forall_areDistanceBalanced`), invariant under
   graph isomorphisms (`SimpleGraph.Iso.isHighlyDistanceBalanced_iff`), and verified on
   complete graphs, cycles, and paths.
2. **Transmission balance and vertex-transitive graphs**:
   along any edge `G.Adj x y` of a finite connected simple graph,
   `(∑ w : V, G.dist x w) + (G.closerSet x y).ncard =`
   `(∑ w : V, G.dist y w) + (G.closerSet y x).ncard`, so every finite connected nontrivial
   vertex-transitive simple graph (and every finite connected nontrivial Cayley graph) is
   $1$-distance-balanced (`SimpleGraph.IsVertexTransitive.isDistanceBalanced`,
   `SimpleGraph.mulCayley_isDistanceBalanced`).
3. **Cayley graph reductions, automorphisms, and abelian Cayley graphs**:
   left-translation invariance reduces pairwise balance and $\ell$-distance balance in
   `SimpleGraph.mulCayley s` to pairs `(1, y)` (`SimpleGraph.mulCayley.isLDistanceBalanced_iff`,
   `SimpleGraph.mulCayley.isHighlyDistanceBalanced_iff`), elements of order dividing $2$ and
   elements inverted by an `s`-preserving group automorphism are balanced with `1`
   (`SimpleGraph.mulCayley.areDistanceBalanced_one_of_sq_eq_one`,
   `SimpleGraph.mulCayley.areDistanceBalanced_one_of_mulAut_eq`), and every connected Cayley
   graph of an abelian group is highly distance-balanced via the swap automorphism
   `w ↦ x * y * w⁻¹` (`SimpleGraph.mulCayleyCommSwapIso`,
   `SimpleGraph.mulCayley_isHighlyDistanceBalanced_of_commGroup`).

## Main declarations

* `SimpleGraph.IsHighlyDistanceBalanced`, `SimpleGraph.isHighlyDistanceBalanced_def`,
  `SimpleGraph.isHighlyDistanceBalanced_iff`,
  `SimpleGraph.isHighlyDistanceBalanced_iff_forall_areDistanceBalanced`,
  `SimpleGraph.isHighlyDistanceBalanced_iff_diam`, `SimpleGraph.IsHighlyDistanceBalanced.connected`,
  `SimpleGraph.IsHighlyDistanceBalanced.isLDistanceBalanced`,
  `SimpleGraph.IsHighlyDistanceBalanced.isDistanceBalanced`,
  `SimpleGraph.IsHighlyDistanceBalanced.areDistanceBalanced`,
  `SimpleGraph.not_isHighlyDistanceBalanced_of_not_isLDistanceBalanced`,
  `SimpleGraph.Iso.isHighlyDistanceBalanced_iff`.
* `SimpleGraph.isHighlyDistanceBalanced_top`, `SimpleGraph.isHighlyDistanceBalanced_cycleGraph`,
  `SimpleGraph.isHighlyDistanceBalanced_pathGraph_iff`,
  `SimpleGraph.not_isHighlyDistanceBalanced_pathGraph_three`.
* `SimpleGraph.sum_dist_add_ncard_closerSet_eq`,
  `SimpleGraph.areDistanceBalanced_iff_sum_dist_eq_of_adj`,
  `SimpleGraph.isDistanceBalanced_iff_sum_dist_eq`,
  `SimpleGraph.IsVertexTransitive.isDistanceBalanced`,
  `SimpleGraph.mulCayley_isDistanceBalanced`.
* `SimpleGraph.mulCayley.areDistanceBalanced_iff_one`,
  `SimpleGraph.mulCayley.isLDistanceBalanced_iff`,
  `SimpleGraph.mulCayley.isHighlyDistanceBalanced_iff`,
  `SimpleGraph.mulCayley.areDistanceBalanced_one_of_sq_eq_one`,
  `SimpleGraph.mulCayleyAutMulLeftIso`,
  `SimpleGraph.mulCayley.areDistanceBalanced_one_of_mulAut_eq`,
  `SimpleGraph.mulCayleyMulEquivIso`, `SimpleGraph.mulCayleyCommSwapIso`,
  `SimpleGraph.mulCayley_areDistanceBalanced_of_commGroup`,
  `SimpleGraph.mulCayley_isHighlyDistanceBalanced_of_commGroup`.

## References

* Gang Ma, Jianfeng Wang, Guang Li, Sandi Klavžar, *On $\ell$-distance-balancedness of cubic
  Cayley graphs of dihedral groups*, arXiv:2412.18893 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Highly Distance-Balanced Graphs -/

section HighlyDistanceBalanced

variable {V W : Type*}

/-- A simple graph `G : SimpleGraph V` is *highly distance-balanced* if it is connected and
`G.IsLDistanceBalanced ℓ` holds for every integer `ℓ` with `1 ≤ ℓ` and `(ℓ : ℕ∞) ≤ G.ediam`. -/
def IsHighlyDistanceBalanced (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℕ∞) ≤ G.ediam → G.IsLDistanceBalanced ℓ

/-- Definitional unfolding of `SimpleGraph.IsHighlyDistanceBalanced`. -/
theorem isHighlyDistanceBalanced_def (G : SimpleGraph V) :
    G.IsHighlyDistanceBalanced ↔
      G.Connected ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℕ∞) ≤ G.ediam → G.IsLDistanceBalanced ℓ :=
  .rfl

/-- Logical equivalence for `SimpleGraph.IsHighlyDistanceBalanced`. -/
theorem isHighlyDistanceBalanced_iff (G : SimpleGraph V) :
    G.IsHighlyDistanceBalanced ↔
      G.Connected ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℕ∞) ≤ G.ediam → G.IsLDistanceBalanced ℓ :=
  .rfl

/-- Every highly distance-balanced graph is connected. -/
theorem IsHighlyDistanceBalanced.connected {G : SimpleGraph V}
    (h : G.IsHighlyDistanceBalanced) : G.Connected := h.1

/-- Extracting $\ell$-distance balance from `SimpleGraph.IsHighlyDistanceBalanced`. -/
theorem IsHighlyDistanceBalanced.isLDistanceBalanced {G : SimpleGraph V}
    (h : G.IsHighlyDistanceBalanced) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : (ℓ : ℕ∞) ≤ G.ediam) :
    G.IsLDistanceBalanced ℓ :=
  h.2 ℓ h1 hℓ

/-- Every nontrivial highly distance-balanced graph is distance-balanced (`1`-distance-balanced). -/
theorem IsHighlyDistanceBalanced.isDistanceBalanced [Nontrivial V] {G : SimpleGraph V}
    (h : G.IsHighlyDistanceBalanced) : G.IsDistanceBalanced := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hed : (1 : ℕ∞) ≤ G.ediam := by
    calc (1 : ℕ∞) ≤ G.edist u v := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (by
          rw [ne_eq, edist_eq_zero_iff]; exact huv))
      _ ≤ G.ediam := edist_le_ediam
  exact h.isLDistanceBalanced le_rfl hed

/-- In a highly distance-balanced graph, every pair of vertices `x, y : V` is distance-balanced. -/
theorem IsHighlyDistanceBalanced.areDistanceBalanced {G : SimpleGraph V}
    (h : G.IsHighlyDistanceBalanced) (x y : V) : G.AreDistanceBalanced x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact AreDistanceBalanced.refl x
  · have hne_top : G.edist x y ≠ ⊤ := by
      obtain ⟨p⟩ := h.connected x y
      exact ((edist_le p).trans_lt (ENat.natCast_lt_top _)).ne
    have hne_zero : G.edist x y ≠ 0 := by rw [ne_eq, edist_eq_zero_iff]; exact hxy
    let ℓ : ℕ := (G.edist x y).toNat
    have hcoe : (ℓ : ℕ∞) = G.edist x y := ENat.natCast_toNat hne_top
    have h1 : 1 ≤ ℓ := by
      by_contra hlt
      have h0 : ℓ = 0 := by omega
      rw [h0, Nat.cast_zero] at hcoe
      exact hne_zero hcoe.symm
    have hed : (ℓ : ℕ∞) ≤ G.ediam := hcoe.symm ▸ edist_le_ediam
    exact (h.isLDistanceBalanced h1 hed).areDistanceBalanced hcoe.symm

/-- A simple graph `G` is highly distance-balanced if and only if `G` is connected and every pair
of vertices `x, y : V` is distance-balanced in `G`. -/
theorem isHighlyDistanceBalanced_iff_forall_areDistanceBalanced (G : SimpleGraph V) :
    G.IsHighlyDistanceBalanced ↔ G.Connected ∧ ∀ x y : V, G.AreDistanceBalanced x y := by
  refine ⟨fun h ↦ ⟨h.connected, h.areDistanceBalanced⟩, fun ⟨hconn, hbal⟩ ↦ ?_⟩
  exact ⟨hconn, fun ℓ h1 hℓ ↦ ⟨hconn, h1, hℓ, fun x y _ ↦ hbal x y⟩⟩

/-- Finite characterization of `SimpleGraph.IsHighlyDistanceBalanced` in terms of `G.diam`. -/
theorem isHighlyDistanceBalanced_iff_diam [Finite V] (G : SimpleGraph V) :
    G.IsHighlyDistanceBalanced ↔
      G.Connected ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ G.diam → G.IsLDistanceBalanced ℓ := by
  refine ⟨fun h ↦ ⟨h.connected, fun ℓ h1 hℓ ↦ ?_⟩, fun ⟨hconn, h⟩ ↦ ⟨hconn, fun ℓ h1 hℓ ↦ ?_⟩⟩
  · have : Nonempty V := h.connected.nonempty
    have hed : (G.diam : ℕ∞) = G.ediam :=
      natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp h.connected)
    exact h.isLDistanceBalanced h1 ((Nat.cast_le.mpr hℓ).trans_eq hed)
  · have : Nonempty V := hconn.nonempty
    have hed : (G.diam : ℕ∞) = G.ediam :=
      natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)
    exact h ℓ h1 (Nat.cast_le.mp (hℓ.trans_eq hed.symm))

/-- Contrapositive witness for failing to be highly distance-balanced. -/
theorem not_isHighlyDistanceBalanced_of_not_isLDistanceBalanced {G : SimpleGraph V} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : (ℓ : ℕ∞) ≤ G.ediam) (hnot : ¬ G.IsLDistanceBalanced ℓ) :
    ¬ G.IsHighlyDistanceBalanced :=
  fun h ↦ hnot (h.isLDistanceBalanced h1 hℓ)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsHighlyDistanceBalanced`. -/
theorem Iso.isHighlyDistanceBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.IsHighlyDistanceBalanced ↔ G.IsHighlyDistanceBalanced := by
  rw [isHighlyDistanceBalanced_iff_forall_areDistanceBalanced,
    isHighlyDistanceBalanced_iff_forall_areDistanceBalanced, φ.connected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y ↦ φ.areDistanceBalanced_iff.mp (h (φ x) (φ y)),
    fun h x y ↦ ?_⟩
  simpa using φ.areDistanceBalanced_iff.mpr (h (φ.symm x) (φ.symm y))

/-- Every complete graph `(⊤ : SimpleGraph V)` on a `[Nonempty V]` vertex type is highly
distance-balanced. -/
theorem isHighlyDistanceBalanced_top [Nonempty V] : (⊤ : SimpleGraph V).IsHighlyDistanceBalanced :=
  (isHighlyDistanceBalanced_iff_forall_areDistanceBalanced _).mpr
    ⟨connected_top, areDistanceBalanced_top⟩

/-- For every `n ≥ 3`, the cycle graph `SimpleGraph.cycleGraph n` is highly distance-balanced. -/
theorem isHighlyDistanceBalanced_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsHighlyDistanceBalanced := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (isHighlyDistanceBalanced_iff_forall_areDistanceBalanced _).mpr
    ⟨connected_cycleGraph_add_one, areDistanceBalanced_cycleGraph⟩

/-- Complete characterization of highly distance-balanced path graphs: `pathGraph n` is highly
distance-balanced if and only if `n = 1 ∨ n = 2`. -/
theorem isHighlyDistanceBalanced_pathGraph_iff {n : ℕ} :
    (pathGraph n).IsHighlyDistanceBalanced ↔ n = 1 ∨ n = 2 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · have hconn : (pathGraph n).Connected := h.connected
    have hne : Nonempty (Fin n) := hconn.nonempty
    have hpos : 1 ≤ n := Fin.pos_iff_nonempty.mpr hne
    by_contra hnot
    have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hdb : (pathGraph n).IsDistanceBalanced := h.isDistanceBalanced
    rw [isDistanceBalanced_pathGraph_iff] at hdb
    omega
  · rcases hn with rfl | rfl
    · refine ⟨connected_pathGraph.mpr (by decide), fun ℓ h1 hℓ ↦ ?_⟩
      have hed : (pathGraph 1).ediam = 0 := ediam_eq_zero_of_subsingleton
      rw [hed] at hℓ
      have hℓ0 : ℓ = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hℓ
      omega
    · refine ⟨connected_pathGraph.mpr (by decide), fun ℓ h1 hℓ ↦ ?_⟩
      have hconn2 : (pathGraph 2).Connected := connected_pathGraph.mpr (by decide)
      have hedt : (pathGraph 2).ediam ≤ 1 := by
        refine ediam_le_of_edist_le fun u v ↦ ?_
        rw [← (hconn2 u v).coe_dist_eq_edist, ← Nat.cast_one, Nat.cast_le,
          dist_pathGraph_eq_natDist]
        fin_cases u <;> fin_cases v <;> decide
      have hℓ1 : ℓ ≤ 1 := Nat.cast_le.mp (hℓ.trans hedt)
      have rfl_ℓ : ℓ = 1 := by omega
      subst rfl_ℓ
      exact isDistanceBalanced_pathGraph_iff.mpr rfl

/-- The 3-vertex path graph `SimpleGraph.pathGraph 3` is not highly distance-balanced. -/
theorem not_isHighlyDistanceBalanced_pathGraph_three :
    ¬ (pathGraph 3).IsHighlyDistanceBalanced := by
  rw [isHighlyDistanceBalanced_pathGraph_iff]
  decide

end HighlyDistanceBalanced

/-! ### 2. Transmission Balance and Vertex-Transitive Graphs -/

section VertexTransitive

variable {V : Type*}

/-- Along any edge `G.Adj x y` of a finite connected simple graph,
`(∑ w : V, G.dist x w) + (G.closerSet x y).ncard =`
`(∑ w : V, G.dist y w) + (G.closerSet y x).ncard`. -/
theorem sum_dist_add_ncard_closerSet_eq [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} (hadj : G.Adj x y) :
    (∑ w : V, G.dist x w) + (G.closerSet x y).ncard =
      (∑ w : V, G.dist y w) + (G.closerSet y x).ncard := by
  classical
  have hxy1 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
  have hyx1 : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  have step (w : V) :
      G.dist x w + (if w ∈ G.closerSet x y then 1 else 0) =
        G.dist y w + (if w ∈ G.closerSet y x then 1 else 0) := by
    have htri1 : G.dist x w ≤ G.dist y w + 1 := by
      have h := hconn.dist_triangle (u := x) (v := y) (w := w)
      rwa [hxy1, add_comm 1 (G.dist y w)] at h
    have htri2 : G.dist y w ≤ G.dist x w + 1 := by
      have h := hconn.dist_triangle (u := y) (v := x) (w := w)
      rwa [hyx1, add_comm 1 (G.dist x w)] at h
    simp only [hconn.mem_closerSet_iff, SimpleGraph.dist_comm (u := w) (v := x),
      SimpleGraph.dist_comm (u := w) (v := y)]
    split_ifs <;> omega
  have hsum := congrArg (Finset.sum Finset.univ) (funext step)
  simp only [Finset.sum_add_distrib] at hsum
  have hcard (a b : V) :
      (∑ w : V, if w ∈ G.closerSet a b then 1 else 0) = (G.closerSet a b).ncard := by
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
    congr 1
    ext w
    simp
  rwa [hcard x y, hcard y x] at hsum

/-- Along an edge `G.Adj x y` of a finite connected graph `G`, `x` and `y` are distance-balanced
if and only if `∑ w : V, G.dist x w = ∑ w : V, G.dist y w`. -/
theorem areDistanceBalanced_iff_sum_dist_eq_of_adj [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} (hadj : G.Adj x y) :
    G.AreDistanceBalanced x y ↔ (∑ w : V, G.dist x w) = ∑ w : V, G.dist y w := by
  rw [areDistanceBalanced_iff_ncard_eq]
  have h := sum_dist_add_ncard_closerSet_eq hconn hadj
  omega

/-- A finite connected nontrivial graph is distance-balanced if and only if all vertices have the
same distance sum (`∑ w : V, G.dist u w` is constant, i.e., `G` is transmission-regular). -/
theorem isDistanceBalanced_iff_sum_dist_eq [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsDistanceBalanced ↔ ∀ u v : V, (∑ w : V, G.dist u w) = ∑ w : V, G.dist v w := by
  rw [isDistanceBalanced_iff_adj_areDistanceBalanced]
  have hdiam : 1 ≤ G.diam := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    have hpos : 1 ≤ G.dist u v := hconn.pos_dist_of_ne huv
    exact hpos.trans (dist_le_diam hne_top)
  refine ⟨fun ⟨_, _, hadj⟩ u v ↦ ?_, fun hconst ↦ ⟨hconn, hdiam, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have hab_eq : (∑ w : V, G.dist a w) = ∑ w : V, G.dist b w :=
        (areDistanceBalanced_iff_sum_dist_eq_of_adj hconn hab).mp (hadj a b hab)
      exact hab_eq.trans ih
  · exact (areDistanceBalanced_iff_sum_dist_eq_of_adj hconn hxy).mpr (hconst x y)

/-- Every finite connected nontrivial vertex-transitive simple graph is distance-balanced
(`1`-distance-balanced). -/
theorem IsVertexTransitive.isDistanceBalanced [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) : G.IsDistanceBalanced := by
  classical
  let _ := Fintype.ofFinite V
  rw [isDistanceBalanced_iff_sum_dist_eq hconn]
  intro u v
  obtain ⟨φ, huv⟩ := isVertexTransitive_iff.mp hvt u v
  rw [← huv]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun w ↦ ?_
  exact (φ.dist_eq u w).symm

/-- Every finite connected Cayley graph on a nontrivial group is distance-balanced
(`1`-distance-balanced). -/
theorem mulCayley_isDistanceBalanced {M : Type*} [Group M] [Finite M] [Nontrivial M] {s : Set M}
    (hconn : (mulCayley s).Connected) : (mulCayley s).IsDistanceBalanced :=
  (mulCayley_isVertexTransitive s).isDistanceBalanced hconn

end VertexTransitive

/-! ### 3. Cayley Graph Reductions, Automorphisms, and Abelian Cayley Graphs -/

section CayleyReductions

variable {M : Type*} [Group M]

/-- Left multiplication reduces pairwise distance balance in `SimpleGraph.mulCayley s` between
`x` and `y` to pairwise distance balance between `1` and `x⁻¹ * y`. -/
theorem mulCayley.areDistanceBalanced_iff_one (s : Set M) (x y : M) :
    (mulCayley s).AreDistanceBalanced x y ↔ (mulCayley s).AreDistanceBalanced 1 (x⁻¹ * y) := by
  have h := (mulCayleyMulLeftIso s x⁻¹).areDistanceBalanced_iff (x := x) (y := y)
  simpa using h.symm

/-- A Cayley graph `SimpleGraph.mulCayley s` is $\ell$-distance-balanced if and only if it is
connected, `1 ≤ ℓ`, `(ℓ : ℕ∞) ≤ (mulCayley s).ediam`, and `(1, y)` is distance-balanced for every
`y : M` at extended distance `ℓ` from `1`. -/
theorem mulCayley.isLDistanceBalanced_iff (s : Set M) (ℓ : ℕ) :
    (mulCayley s).IsLDistanceBalanced ℓ ↔
      (mulCayley s).Connected ∧ 1 ≤ ℓ ∧ (ℓ : ℕ∞) ≤ (mulCayley s).ediam ∧
        ∀ y : M, (mulCayley s).edist 1 y = ℓ → (mulCayley s).AreDistanceBalanced 1 y := by
  rw [isLDistanceBalanced_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h y hy ↦ h 1 y hy, fun h x y hxy ↦ ?_⟩
  rw [mulCayley.areDistanceBalanced_iff_one]
  refine h (x⁻¹ * y) ?_
  have heq := (mulCayleyMulLeftIso s x⁻¹).edist_eq x y
  simpa using heq.trans hxy

/-- A Cayley graph `SimpleGraph.mulCayley s` is highly distance-balanced if and only if `s`
generates `M` and `1` is distance-balanced with every `y ≠ 1` in `M`. -/
theorem mulCayley.isHighlyDistanceBalanced_iff (s : Set M) :
    (mulCayley s).IsHighlyDistanceBalanced ↔
      Subgroup.closure s = ⊤ ∧ ∀ y : M, y ≠ 1 → (mulCayley s).AreDistanceBalanced 1 y := by
  rw [isHighlyDistanceBalanced_iff_forall_areDistanceBalanced,
    connected_mulCayley_iff_closure_eq_top]
  refine and_congr_right fun _ ↦ ⟨fun h y _ ↦ h 1 y, fun h x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact AreDistanceBalanced.refl x
  · rw [mulCayley.areDistanceBalanced_iff_one]
    exact h (x⁻¹ * y) (fun h1 ↦ hxy (inv_mul_eq_one.mp h1))

/-- In any Cayley graph `SimpleGraph.mulCayley s`, every element `y` satisfying `y * y = 1` is
distance-balanced with `1`. -/
theorem mulCayley.areDistanceBalanced_one_of_sq_eq_one (s : Set M) {y : M} (hy : y * y = 1) :
    (mulCayley s).AreDistanceBalanced 1 y :=
  areDistanceBalanced_of_iso_swap (mulCayleyMulLeftIso s y) (by simp) (by simp [hy])

/-- Composition of an `s`-preserving group automorphism `β : MulAut M` and left translation by `a`
as a graph automorphism of `SimpleGraph.mulCayley s`. -/
@[expose]
def mulCayleyAutMulLeftIso (s : Set M) (β : MulAut M) (hβ : (β : M → M) '' s = s) (a : M) :
    mulCayley s ≃g mulCayley s where
  toFun x := a * β x
  invFun x := β.symm (a⁻¹ * x)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' {u v} := by
    have hcalc (x y : M) : (a * β x)⁻¹ * (a * β y) = β (x⁻¹ * y) := by
      simp [mul_inv_rev, mul_assoc]
    have hmem (z : M) : β z ∈ s ↔ z ∈ s := by
      constructor
      · intro hz
        rw [← hβ] at hz
        obtain ⟨w, hw, hweq⟩ := hz
        exact β.injective hweq ▸ hw
      · intro hz
        rw [← hβ]
        exact ⟨z, hz, rfl⟩
    simp only [Equiv.coe_fn_mk, mulCayley_adj, ne_eq, mul_right_inj,
      EmbeddingLike.apply_eq_iff_eq, hcalc u v, hcalc v u, hmem]

/-- Definitional unfolding of `SimpleGraph.mulCayleyAutMulLeftIso`. -/
theorem mulCayleyAutMulLeftIso_def (s : Set M) (β : MulAut M) (hβ : (β : M → M) '' s = s)
    (a : M) :
    mulCayleyAutMulLeftIso s β hβ a =
      { toFun := fun x ↦ a * β x
        invFun := fun x ↦ β.symm (a⁻¹ * x)
        left_inv := (mulCayleyAutMulLeftIso s β hβ a).left_inv
        right_inv := (mulCayleyAutMulLeftIso s β hβ a).right_inv
        map_rel_iff' := (mulCayleyAutMulLeftIso s β hβ a).map_rel_iff' } := rfl

@[simp, grind =]
theorem mulCayleyAutMulLeftIso_apply (s : Set M) (β : MulAut M) (hβ : (β : M → M) '' s = s)
    (a x : M) : mulCayleyAutMulLeftIso s β hβ a x = a * β x := rfl

@[simp, grind =]
theorem mulCayleyAutMulLeftIso_symm_apply (s : Set M) (β : MulAut M) (hβ : (β : M → M) '' s = s)
    (a x : M) : (mulCayleyAutMulLeftIso s β hβ a).symm x = β.symm (a⁻¹ * x) := rfl

/-- If an `s`-preserving group automorphism `β : MulAut M` satisfies `β y = y⁻¹`, then `1` and `y`
are distance-balanced in `SimpleGraph.mulCayley s`. -/
theorem mulCayley.areDistanceBalanced_one_of_mulAut_eq (s : Set M) (β : MulAut M)
    (hβ : (β : M → M) '' s = s) {y : M} (hy : β y = y⁻¹) :
    (mulCayley s).AreDistanceBalanced 1 y :=
  areDistanceBalanced_of_iso_swap (mulCayleyAutMulLeftIso s β hβ y)
    (by simp) (by simp [hy])

/-- Any group isomorphism `e : G ≃* H` induces a graph isomorphism
`SimpleGraph.mulCayley s ≃g SimpleGraph.mulCayley (e '' s)`. -/
@[expose]
def mulCayleyMulEquivIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (s : Set G) :
    mulCayley s ≃g mulCayley ((e : G → H) '' s) where
  toFun x := e x
  invFun y := e.symm y
  left_inv x := e.symm_apply_apply x
  right_inv y := e.apply_symm_apply y
  map_rel_iff' {u v} := by
    have hcalc (x y : G) : (e x)⁻¹ * e y = e (x⁻¹ * y) := by simp
    have hmem (z : G) : e z ∈ (e : G → H) '' s ↔ z ∈ s :=
      ⟨fun ⟨w, hw, hweq⟩ ↦ e.injective hweq ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
    simp only [Equiv.coe_fn_mk, mulCayley_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, hcalc u v,
      hcalc v u, hmem]

/-- Definitional unfolding of `SimpleGraph.mulCayleyMulEquivIso`. -/
theorem mulCayleyMulEquivIso_def {G H : Type*} [Group G] [Group H] (e : G ≃* H) (s : Set G) :
    mulCayleyMulEquivIso e s =
      { toFun := fun x ↦ e x
        invFun := fun y ↦ e.symm y
        left_inv := (mulCayleyMulEquivIso e s).left_inv
        right_inv := (mulCayleyMulEquivIso e s).right_inv
        map_rel_iff' := (mulCayleyMulEquivIso e s).map_rel_iff' } := rfl

@[simp, grind =]
theorem mulCayleyMulEquivIso_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H) (s : Set G)
    (x : G) : mulCayleyMulEquivIso e s x = e x := rfl

@[simp, grind =]
theorem mulCayleyMulEquivIso_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (s : Set G) (y : H) : (mulCayleyMulEquivIso e s).symm y = e.symm y := rfl

end CayleyReductions

section AbelianCayley

variable {A : Type*} [CommGroup A]

/-- Reflection automorphism `w ↦ x * y * w⁻¹` of `SimpleGraph.mulCayley s` on an abelian group
`A`, swapping vertices `x` and `y`. -/
@[expose]
def mulCayleyCommSwapIso (s : Set A) (x y : A) : mulCayley s ≃g mulCayley s where
  toFun w := x * y * w⁻¹
  invFun w := x * y * w⁻¹
  left_inv w := by
    dsimp only
    rw [mul_inv_rev, inv_inv, mul_left_comm (x * y) w (x * y)⁻¹, mul_inv_cancel, mul_one]
  right_inv w := by
    dsimp only
    rw [mul_inv_rev, inv_inv, mul_left_comm (x * y) w (x * y)⁻¹, mul_inv_cancel, mul_one]
  map_rel_iff' {u v} := by
    have hcalc (a b : A) : (x * y * a⁻¹)⁻¹ * (x * y * b⁻¹) = b⁻¹ * a := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (x * y)⁻¹ (x * y) b⁻¹, inv_mul_cancel,
        one_mul, mul_comm a b⁻¹]
    have hne : x * y * u⁻¹ ≠ x * y * v⁻¹ ↔ u ≠ v := by simp [inv_inj]
    simp only [Equiv.coe_fn_mk, mulCayley_adj, ne_eq, hne, hcalc u v, hcalc v u, or_comm]

/-- Definitional unfolding of `SimpleGraph.mulCayleyCommSwapIso`. -/
theorem mulCayleyCommSwapIso_def (s : Set A) (x y : A) :
    mulCayleyCommSwapIso s x y =
      { toFun := fun w ↦ x * y * w⁻¹
        invFun := fun w ↦ x * y * w⁻¹
        left_inv := (mulCayleyCommSwapIso s x y).left_inv
        right_inv := (mulCayleyCommSwapIso s x y).right_inv
        map_rel_iff' := (mulCayleyCommSwapIso s x y).map_rel_iff' } := rfl

@[simp, grind =]
theorem mulCayleyCommSwapIso_apply (s : Set A) (x y w : A) :
    mulCayleyCommSwapIso s x y w = x * y * w⁻¹ := rfl

@[simp, grind =]
theorem mulCayleyCommSwapIso_symm_apply (s : Set A) (x y w : A) :
    (mulCayleyCommSwapIso s x y).symm w = x * y * w⁻¹ := rfl

/-- Every pair of vertices in any Cayley graph of an abelian group is distance-balanced. -/
theorem mulCayley_areDistanceBalanced_of_commGroup (s : Set A) (x y : A) :
    (mulCayley s).AreDistanceBalanced x y :=
  areDistanceBalanced_of_iso_swap (mulCayleyCommSwapIso s x y)
    (by simp [mul_assoc]) (by simp [mul_assoc])

/-- Every connected Cayley graph of an abelian group is highly distance-balanced. -/
theorem mulCayley_isHighlyDistanceBalanced_of_commGroup {s : Set A}
    (hconn : (mulCayley s).Connected) : (mulCayley s).IsHighlyDistanceBalanced :=
  (isHighlyDistanceBalanced_iff_forall_areDistanceBalanced _).mpr
    ⟨hconn, mulCayley_areDistanceBalanced_of_commGroup s⟩

end AbelianCayley

end SimpleGraph
