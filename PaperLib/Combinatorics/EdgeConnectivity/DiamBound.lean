module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Diameter Bounds for Global Edge Connectivity (Chartrand and Plesník–Znám)

This module establishes the classical diameter criteria guaranteeing that the global edge
connectivity of a finite simple graph equals its minimum degree:

1. **Chartrand's theorem (1966)**: every finite nontrivial simple graph `G` with `G.ediam ≤ 2`
   (or connected with `G.diam ≤ 2`) satisfies `G.edgeConnectivity = G.minDegree`.
2. **Plesník–Znám's theorem (1989)**: every finite nontrivial bipartite simple graph `G` with
   `G.ediam ≤ 3` (or connected bipartite with `G.diam ≤ 3`) satisfies
   `G.edgeConnectivity = G.minDegree`.
3. **Concrete witnesses and sharpness counterexamples**:
   - boundary equality witnesses on `cycleGraph 5` (`ediam = 2`), `cycleGraph 4`
     (`ediam = 2`, bipartite), and `cycleGraph 6` (`ediam = 3`, bipartite);
   - `SimpleGraph.twoTrianglesBridgeGraph` on `Fin 6` (two triangles joined by a bridge),
     witnessing `ediam = 3`, `minDegree = 2`, `edgeConnectivity = 1`, and non-bipartiteness, showing
     that `ediam ≤ 2` in Chartrand's theorem and bipartiteness in Plesník–Znám's theorem are sharp;
   - `SimpleGraph.bipartiteDiamFourGraph` on `Fin 12` (two copies of `K_{3,3} - e` joined by two
     crossing edges), witnessing bipartiteness, `ediam = 4`, `minDegree = 3`, and
     `edgeConnectivity = 2`, showing that `ediam ≤ 3` in Plesník–Znám's theorem is sharp.

## Main declarations

- `SimpleGraph.edgeConnectivity_eq_minDegree_of_ediam_le_two`,
  `SimpleGraph.toNat_edgeConnectivity_eq_minDegree_of_ediam_le_two`,
  `SimpleGraph.Connected.edgeConnectivity_eq_minDegree_of_diam_le_two`,
  `SimpleGraph.Connected.toNat_edgeConnectivity_eq_minDegree_of_diam_le_two`.
- `SimpleGraph.IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three`,
  `SimpleGraph.IsBipartite.toNat_edgeConnectivity_eq_minDegree_of_ediam_le_three`,
  `SimpleGraph.Connected.edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three`,
  `SimpleGraph.Connected.toNat_edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three`.
- `SimpleGraph.edgeConnectivity_cycleGraph_five`,
  `SimpleGraph.edgeConnectivity_cycleGraph_four`,
  `SimpleGraph.edgeConnectivity_cycleGraph_six`,
  `SimpleGraph.twoTrianglesBridgeGraph`,
  `SimpleGraph.chartrand_sharpness_twoTrianglesBridgeGraph`,
  `SimpleGraph.bipartiteDiamFourGraph`,
  `SimpleGraph.plesnikZnam_sharpness_bipartiteDiamFourGraph`.

## References

* Rupali S. Jain, B. Surendranath Reddy, Wajid M. Shaikh, *Construction of Linear Codes from the
  Unit Graph $G(\mathbb{Z}_{n})$*, arXiv:2307.05169 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Vertex-Boundary Helpers for Small Edge Cuts -/

section Helpers

variable {V : Type*} [Fintype V]

private lemma card_neighborFinset_sdiff_ge_of_mem [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S) :
    G.minDegree + 1 ≤ S.card + (G.neighborFinset u \ S).card := by
  have hsub : G.neighborFinset u ∩ S ⊆ S.erase u := by
    intro w hw
    obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hwS⟩
    intro heq
    subst heq
    exact (G.notMem_neighborFinset_self _) hwN
  have hle_erase : (G.neighborFinset u ∩ S).card ≤ S.card - 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem hu).le
  have hsplit : (G.neighborFinset u ∩ S).card + (G.neighborFinset u \ S).card = G.degree u := by
    rw [Finset.card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
  have hmin := G.minDegree_le_degree u
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

private lemma minDegree_le_card_edgeBoundaryFinset_of_small [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty) (hsmall : S.card < G.minDegree) :
    G.minDegree ≤ (G.edgeBoundaryFinset S).card := by
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hpt : ∀ u ∈ S, G.minDegree + 1 - S.card ≤ (G.neighborFinset u \ S).card := by
    intro u hu
    have h := card_neighborFinset_sdiff_ge_of_mem G hu
    omega
  have hsum : S.card * (G.minDegree + 1 - S.card) ≤ (G.edgeBoundaryFinset S).card := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    calc
      S.card * (G.minDegree + 1 - S.card)
        = ∑ _u ∈ S, (G.minDegree + 1 - S.card) := (Finset.sum_const _).symm
      _ ≤ ∑ u ∈ S, (G.neighborFinset u \ S).card := Finset.sum_le_sum hpt
  have halg : G.minDegree ≤ S.card * (G.minDegree + 1 - S.card) := by
    zify [show S.card ≤ G.minDegree + 1 by omega]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (S.card : ℤ) - 1 by omega)
      (show (0 : ℤ) ≤ (G.minDegree : ℤ) - S.card by omega)]
  exact halg.trans hsum

private lemma minDegree_le_card_edgeBoundaryFinset_of_forall_not_disjoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty)
    (hall : ∀ u ∈ S, ¬ Disjoint (G.neighborFinset u) Sᶜ) :
    G.minDegree ≤ (G.edgeBoundaryFinset S).card := by
  by_cases hsmall : S.card < G.minDegree
  · exact minDegree_le_card_edgeBoundaryFinset_of_small G hS hsmall
  · have hpt : ∀ u ∈ S, 1 ≤ (G.neighborFinset u \ S).card := by
      intro u hu
      have hnd := hall u hu
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hwN, hwSc⟩ := hnd
      exact Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwN, Finset.mem_compl.mp hwSc⟩⟩
    have hcard : S.card ≤ (G.edgeBoundaryFinset S).card := by
      rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
      calc
        S.card = ∑ _u ∈ S, 1 := by simp
        _ ≤ ∑ u ∈ S, (G.neighborFinset u \ S).card := Finset.sum_le_sum hpt
    omega

private lemma exists_mem_disjoint_of_card_edgeBoundaryFinset_lt [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty)
    (hlt : (G.edgeBoundaryFinset S).card < G.minDegree) :
    (S.filter fun u ↦ Disjoint (G.neighborFinset u) Sᶜ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
  have hle := minDegree_le_card_edgeBoundaryFinset_of_forall_not_disjoint G hS hemp
  omega

private lemma natCast_le_edgeConnectivity_iff [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} :
    (k : ℕ∞) ≤ G.edgeConnectivity ↔
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ (G.edgeBoundaryFinset S).card := by
  rw [← isEdgeConnected_iff_le_edgeConnectivity, isEdgeConnected_iff_forall_card_edgeBoundaryFinset]

end Helpers

private lemma ediam_le_of_connected_diam_le {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hd : G.diam ≤ k) : G.ediam ≤ k := by
  have hne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  rw [← natCast_diam_eq_ediam_iff.mpr hne]
  exact Nat.cast_le.mpr hd

/-! ### 2. Chartrand's Theorem (1966) -/

section Chartrand

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- **Chartrand's theorem (1966)**: every finite nontrivial simple graph of extended diameter at
most `2` has global edge connectivity equal to its minimum degree. -/
theorem edgeConnectivity_eq_minDegree_of_ediam_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.ediam ≤ 2) : G.edgeConnectivity = G.minDegree := by
  classical
  refine le_antisymm G.edgeConnectivity_le_minDegree ?_
  rw [natCast_le_edgeConnectivity_iff]
  intro S hS hSc
  by_contra! hlt
  obtain ⟨u, hu⟩ := exists_mem_disjoint_of_card_edgeBoundaryFinset_lt G hS hlt
  have hltc : (G.edgeBoundaryFinset Sᶜ).card < G.minDegree := by
    simpa only [edgeBoundaryFinset_compl] using hlt
  obtain ⟨v, hv⟩ := exists_mem_disjoint_of_card_edgeBoundaryFinset_lt G hSc hltc
  rw [Finset.mem_filter] at hu hv
  rw [compl_compl] at hv
  have hne : u ≠ v := fun heq ↦ (Finset.mem_compl.mp hv.1) (heq ▸ hu.1)
  have hnadj : ¬ G.Adj u v := fun hadj ↦
    Finset.disjoint_left.mp hu.2 ((G.mem_neighborFinset u v).mpr hadj) hv.1
  have hcommon : G.commonNeighbors u v = ∅ := by
    ext w
    simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
    rintro ⟨huw, hvw⟩
    by_cases hwS : w ∈ S
    · exact Finset.disjoint_left.mp hv.2 ((G.mem_neighborFinset v w).mpr hvw) hwS
    · exact Finset.disjoint_left.mp hu.2 ((G.mem_neighborFinset u w).mpr huw)
        (Finset.mem_compl.mpr hwS)
  have h2lt : 2 < G.edist u v := two_lt_edist_iff.mpr ⟨hne, hnadj, hcommon⟩
  exact not_lt_of_ge (edist_le_ediam.trans hd) h2lt

/-- `toNat` version of Chartrand's theorem: for any finite nontrivial simple graph `G` with
`G.ediam ≤ 2`, `G.edgeConnectivity.toNat = G.minDegree`. -/
theorem toNat_edgeConnectivity_eq_minDegree_of_ediam_le_two (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : G.ediam ≤ 2) : G.edgeConnectivity.toNat = G.minDegree :=
  by simp [edgeConnectivity_eq_minDegree_of_ediam_le_two G hd]

/-- **Chartrand's theorem** (`diam` form): every finite nontrivial connected simple graph of
diameter at most `2` has global edge connectivity equal to its minimum degree. -/
theorem Connected.edgeConnectivity_eq_minDegree_of_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hd : G.diam ≤ 2) :
    G.edgeConnectivity = G.minDegree :=
  G.edgeConnectivity_eq_minDegree_of_ediam_le_two (ediam_le_of_connected_diam_le hG hd)

/-- `toNat` version of Chartrand's theorem in `diam` form: for any finite nontrivial connected
simple graph `G` with `G.diam ≤ 2`, `G.edgeConnectivity.toNat = G.minDegree`. -/
theorem Connected.toNat_edgeConnectivity_eq_minDegree_of_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hd : G.diam ≤ 2) :
    G.edgeConnectivity.toNat = G.minDegree :=
  by simp [hG.edgeConnectivity_eq_minDegree_of_diam_le_two hd]

end Chartrand

/-! ### 3. Plesník–Znám's Theorem (1989) -/

section PlesnikZnam

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- **Plesník–Znám's theorem (1989)**: every finite nontrivial bipartite simple graph of extended
diameter at most `3` has global edge connectivity equal to its minimum degree. -/
theorem IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (hd : G.ediam ≤ 3) :
    G.edgeConnectivity = G.minDegree := by
  classical
  refine le_antisymm G.edgeConnectivity_le_minDegree ?_
  rw [natCast_le_edgeConnectivity_iff]
  intro S hS hSc
  by_contra! hlt
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hbip.some
  let S₀ : Finset V := S.filter fun u ↦ Disjoint (G.neighborFinset u) Sᶜ
  let T₀ : Finset V := Sᶜ.filter fun v ↦ Disjoint (G.neighborFinset v) S
  have hS₀ : S₀.Nonempty := exists_mem_disjoint_of_card_edgeBoundaryFinset_lt G hS hlt
  have hT₀ : T₀.Nonempty := by
    have hltc : (G.edgeBoundaryFinset Sᶜ).card < G.minDegree := by
      simpa only [edgeBoundaryFinset_compl] using hlt
    simpa only [T₀, compl_compl] using exists_mem_disjoint_of_card_edgeBoundaryFinset_lt G hSc hltc
  have hcol_ne : ∀ u ∈ S₀, ∀ v ∈ T₀, c u ≠ c v := by
    intro u hu v hv heq
    rw [Finset.mem_filter] at hu hv
    have hudist : G.edist u v ≠ ⊤ :=
      ((edist_le_ediam.trans hd).trans_lt (ENat.natCast_lt_top 3)).ne
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hudist
    have heven : Even p.length := (c.even_length_iff_congr p).mpr (by rw [heq])
    have hlen0 : p.length ≠ 0 := by
      intro h0
      have huv : u = v := Walk.eq_of_length_eq_zero h0
      exact (Finset.mem_compl.mp hv.1) (huv ▸ hu.1)
    have hlen2 : p.length ≠ 2 := by
      intro h2
      let w := p.getVert 1
      have hadj1 : G.Adj u w := by
        simpa [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
      have hadj2 : G.Adj w v := by
        have hget2 : p.getVert 2 = v := by rw [← h2, Walk.getVert_length]
        simpa [hget2] using p.adj_getVert_succ (i := 1) (by omega)
      have hwS : w ∈ S := by
        by_contra hwNotS
        exact Finset.disjoint_left.mp hu.2 ((G.mem_neighborFinset u w).mpr hadj1)
          (Finset.mem_compl.mpr hwNotS)
      exact Finset.disjoint_left.mp hv.2 ((G.mem_neighborFinset v w).mpr hadj2.symm) hwS
    have h4le : 4 ≤ p.length := by
      rw [Nat.even_iff] at heven
      omega
    have h4edist : (4 : ℕ∞) ≤ G.edist u v := by
      rw [← hp]
      exact_mod_cast h4le
    have hcontra : (4 : ℕ∞) ≤ 3 := h4edist.trans (edist_le_ediam.trans hd)
    exact absurd hcontra (by decide)
  obtain ⟨u₀, hu₀⟩ := hS₀
  obtain ⟨v₀, hv₀⟩ := hT₀
  have hu₀v₀ : c u₀ ≠ c v₀ := hcol_ne u₀ hu₀ v₀ hv₀
  let W : Finset V := S.filter fun w ↦ c w = c v₀
  have hN_sub_W : G.neighborFinset u₀ ⊆ W := by
    intro w hw
    have hwS : w ∈ S := by
      by_contra hwNotS
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hu₀).2 hw
        (Finset.mem_compl.mpr hwNotS)
    have hadj : G.Adj u₀ w := (G.mem_neighborFinset u₀ w).mp hw
    have hcw_ne : c w ≠ c u₀ := (c.valid hadj).symm
    have hcw_eq : c w = c v₀ := by
      revert hu₀v₀ hcw_ne
      cases c u₀ <;> cases c v₀ <;> cases c w <;> simp
    exact Finset.mem_filter.mpr ⟨hwS, hcw_eq⟩
  have hmin_W : G.minDegree ≤ W.card := by
    calc
      G.minDegree ≤ G.degree u₀ := G.minDegree_le_degree u₀
      _ = (G.neighborFinset u₀).card := (card_neighborFinset_eq_degree G u₀).symm
      _ ≤ W.card := Finset.card_le_card hN_sub_W
  have hW_sub_S : W ⊆ S := Finset.filter_subset _ _
  have hW_cross : ∀ w ∈ W, 1 ≤ (G.neighborFinset w \ S).card := by
    intro w hw
    obtain ⟨hwS, hcw⟩ := Finset.mem_filter.mp hw
    have hw_not_S₀ : w ∉ S₀ := fun hwS₀ ↦ hcol_ne w hwS₀ v₀ hv₀ hcw
    have hnd : ¬ Disjoint (G.neighborFinset w) Sᶜ := fun hdisj ↦
      hw_not_S₀ (Finset.mem_filter.mpr ⟨hwS, hdisj⟩)
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨z, hzN, hzSc⟩ := hnd
    exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzN, Finset.mem_compl.mp hzSc⟩⟩
  have hbd_ge : G.minDegree ≤ (G.edgeBoundaryFinset S).card := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    calc
      G.minDegree ≤ W.card := hmin_W
      _ = ∑ _w ∈ W, 1 := by simp
      _ ≤ ∑ w ∈ W, (G.neighborFinset w \ S).card := Finset.sum_le_sum hW_cross
      _ ≤ ∑ w ∈ S, (G.neighborFinset w \ S).card := Finset.sum_le_sum_of_subset hW_sub_S
  omega

/-- `toNat` version of Plesník–Znám's theorem: for any finite nontrivial bipartite simple graph `G`
with `G.ediam ≤ 3`, `G.edgeConnectivity.toNat = G.minDegree`. -/
theorem IsBipartite.toNat_edgeConnectivity_eq_minDegree_of_ediam_le_three (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (hd : G.ediam ≤ 3) :
    G.edgeConnectivity.toNat = G.minDegree :=
  by simp [IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three G hbip hd]

/-- **Plesník–Znám's theorem** (`diam` form): every finite nontrivial connected bipartite simple
graph of diameter at most `3` has global edge connectivity equal to its minimum degree. -/
theorem Connected.edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite)
    (hd : G.diam ≤ 3) : G.edgeConnectivity = G.minDegree :=
  IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three G hbip
    (ediam_le_of_connected_diam_le hG hd)

/-- `toNat` version of Plesník–Znám's theorem in `diam` form: for any finite nontrivial connected
bipartite simple graph `G` with `G.diam ≤ 3`, `G.edgeConnectivity.toNat = G.minDegree`. -/
theorem Connected.toNat_edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite)
    (hd : G.diam ≤ 3) : G.edgeConnectivity.toNat = G.minDegree :=
  by simp [hG.edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three hbip hd]

end PlesnikZnam

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma edist_le_two_of_adj_adj {V : Type*} {G : SimpleGraph V} {u x v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x v) : G.edist u v ≤ 2 := by
  have hle : G.edist u v ≤ ((Walk.cons h1 (Walk.cons h2 Walk.nil)).length : ℕ∞) :=
    edist_le _
  simpa using hle

private lemma edist_le_four_of_chain {V : Type*} {G : SimpleGraph V} {u a b c v : V}
    (h1 : G.Adj u a) (h2 : G.Adj a b) (h3 : G.Adj b c) (h4 : G.Adj c v) :
    G.edist u v ≤ 4 := by
  have hle : G.edist u v ≤
      ((Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).length : ℕ∞) :=
    edist_le _
  simpa using hle

/-- Positive witness for Chartrand's theorem at the boundary `ediam = 2`: the `5`-cycle
`cycleGraph 5` has `ediam = 2`, `minDegree = 2`, and `edgeConnectivity = 2`. -/
theorem edgeConnectivity_cycleGraph_five :
    (cycleGraph 5).ediam = 2 ∧
      (cycleGraph 5).minDegree = 2 ∧
      (cycleGraph 5).edgeConnectivity = 2 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 :=
    fun _ ↦ cycleGraph_degree_three_le (n := 2)
  have hmin : (cycleGraph 5).minDegree = 2 := hreg.minDegree_eq
  have hediam_le : (cycleGraph 5).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hex : ∃ x : Fin 5, (u = v) ∨ (cycleGraph 5).Adj u v ∨
        ((cycleGraph 5).Adj u x ∧ (cycleGraph 5).Adj x v) := by
      fin_cases u <;> fin_cases v <;> decide
    rcases hex with ⟨x, rfl | hadj | ⟨h1, h2⟩⟩
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · exact edist_le_two_of_adj_adj h1 h2
  have hediam_ge : (2 : ℕ∞) ≤ (cycleGraph 5).ediam := by
    have h1 : (cycleGraph 5).edist 0 2 = 2 := by
      refine edist_eq_two_iff.mpr ⟨by decide, by decide, ?_⟩
      exact ⟨1, (mem_commonNeighbors _).mpr ⟨by decide, by decide⟩⟩
    exact h1 ▸ edist_le_ediam
  have hec := (cycleGraph 5).edgeConnectivity_eq_minDegree_of_ediam_le_two hediam_le
  rw [hmin] at hec
  exact ⟨le_antisymm hediam_le hediam_ge, hmin, hec⟩

/-- Positive witness for both theorems: the bipartite `4`-cycle `cycleGraph 4` has
`IsBipartite`, `ediam = 2`, `minDegree = 2`, and `edgeConnectivity = 2`. -/
theorem edgeConnectivity_cycleGraph_four :
    (cycleGraph 4).IsBipartite ∧
      (cycleGraph 4).ediam = 2 ∧
      (cycleGraph 4).minDegree = 2 ∧
      (cycleGraph 4).edgeConnectivity = 2 := by
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even (by decide)
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
    fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hmin : (cycleGraph 4).minDegree = 2 := hreg.minDegree_eq
  have hediam_le : (cycleGraph 4).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hex : ∃ x : Fin 4, (u = v) ∨ (cycleGraph 4).Adj u v ∨
        ((cycleGraph 4).Adj u x ∧ (cycleGraph 4).Adj x v) := by
      fin_cases u <;> fin_cases v <;> decide
    rcases hex with ⟨x, rfl | hadj | ⟨h1, h2⟩⟩
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · exact edist_le_two_of_adj_adj h1 h2
  have hediam_ge : (2 : ℕ∞) ≤ (cycleGraph 4).ediam := by
    have h1 : (cycleGraph 4).edist 0 2 = 2 := by
      refine edist_eq_two_iff.mpr ⟨by decide, by decide, ?_⟩
      exact ⟨1, (mem_commonNeighbors _).mpr ⟨by decide, by decide⟩⟩
    exact h1 ▸ edist_le_ediam
  have hec := (cycleGraph 4).edgeConnectivity_eq_minDegree_of_ediam_le_two hediam_le
  rw [hmin] at hec
  exact ⟨hbip, le_antisymm hediam_le hediam_ge, hmin, hec⟩

/-- Positive witness for Plesník–Znám's theorem at the boundary `ediam = 3` (where Chartrand's
theorem does not apply): the bipartite `6`-cycle `cycleGraph 6` satisfies `IsBipartite`,
`ediam = 3`, `minDegree = 2`, and `edgeConnectivity = 2`. -/
theorem edgeConnectivity_cycleGraph_six :
    (cycleGraph 6).IsBipartite ∧
      (cycleGraph 6).ediam = 3 ∧
      (cycleGraph 6).minDegree = 2 ∧
      (cycleGraph 6).edgeConnectivity = 2 := by
  have hbip : (cycleGraph 6).IsBipartite := IsBipartite.cycleGraph_of_even (by decide)
  have hreg : (cycleGraph 6).IsRegularOfDegree 2 :=
    fun _ ↦ cycleGraph_degree_three_le (n := 3)
  have hmin : (cycleGraph 6).minDegree = 2 := hreg.minDegree_eq
  have hediam_le : (cycleGraph 6).ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hdist : ∀ a b : Fin 6, (a.val + 1) % 6 = b.val → (cycleGraph 6).Adj a b := by
      decide
    have hstep : ∀ a : Fin 6, (cycleGraph 6).edist a (a + 1) ≤ 1 := fun a ↦
      (edist_eq_one_iff_adj.mpr (hdist a (a + 1) (by fin_cases a <;> decide))).le
    have h2 : ∀ a : Fin 6, (cycleGraph 6).edist a (a + 2) ≤ 2 := fun a ↦ by
      have ha1 : (cycleGraph 6).edist (a + 1) (a + 2) ≤ 1 := by
        simpa [add_assoc] using hstep (a + 1)
      calc
        (cycleGraph 6).edist a (a + 2)
          ≤ (cycleGraph 6).edist a (a + 1) + (cycleGraph 6).edist (a + 1) (a + 2) :=
            (cycleGraph 6).edist_triangle
        _ ≤ 1 + 1 := add_le_add (hstep a) ha1
        _ = 2 := by decide
    have htri : ∀ a : Fin 6, (cycleGraph 6).edist a (a + 3) ≤ 3 := fun a ↦ by
      have ha2 : (cycleGraph 6).edist (a + 2) (a + 3) ≤ 1 := by
        simpa [add_assoc] using hstep (a + 2)
      calc
        (cycleGraph 6).edist a (a + 3)
          ≤ (cycleGraph 6).edist a (a + 2) + (cycleGraph 6).edist (a + 2) (a + 3) :=
            (cycleGraph 6).edist_triangle
        _ ≤ 2 + 1 := add_le_add (h2 a) ha2
        _ = 3 := by decide
    have hdiff : v = u ∨ v = u + 1 ∨ v = u + 2 ∨ v = u + 3 ∨ u = v + 1 ∨ u = v + 2 := by
      fin_cases u <;> fin_cases v <;> decide
    rcases hdiff with rfl | rfl | rfl | rfl | h1 | h2'
    · simp
    · exact (hstep u).trans (by decide)
    · exact (h2 u).trans (by decide)
    · exact htri u
    · rw [h1, edist_comm]; exact (hstep v).trans (by decide)
    · rw [h2', edist_comm]; exact (h2 v).trans (by decide)
  have hediam_ge : (3 : ℕ∞) ≤ (cycleGraph 6).ediam := by
    have hcommon : (cycleGraph 6).commonNeighbors 0 3 = ∅ := by
      ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      fin_cases w <;> decide
    have h2lt : 2 < (cycleGraph 6).edist 0 3 :=
      two_lt_edist_iff.mpr ⟨by decide, by decide, hcommon⟩
    have h3le : (3 : ℕ∞) ≤ (cycleGraph 6).edist 0 3 := Order.add_one_le_of_lt h2lt
    exact h3le.trans edist_le_ediam
  have hec :=
    IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three (cycleGraph 6) hbip hediam_le
  rw [hmin] at hec
  exact ⟨hbip, le_antisymm hediam_le hediam_ge, hmin, hec⟩

/-- Two triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6` joined by the single bridge `s(2, 3)`. -/
@[expose]
def twoTrianglesBridgeGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨ s(u, v) = s(2, 3))
  symm := ⟨fun u v huv ↦ by
    rcases huv with ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | heq
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · rw [Sym2.eq_swap]; exact Or.inr (Or.inr heq)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.twoTrianglesBridgeGraph`. -/
theorem twoTrianglesBridgeGraph_def :
    twoTrianglesBridgeGraph =
      { Adj := fun u v : Fin 6 ↦
          u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨ s(u, v) = s(2, 3))
        symm := twoTrianglesBridgeGraph.symm
        loopless := twoTrianglesBridgeGraph.loopless } := rfl

/-- Decidability of adjacency in `SimpleGraph.twoTrianglesBridgeGraph`. -/
instance instDecidableRelTwoTrianglesBridgeGraphAdj :
    DecidableRel twoTrianglesBridgeGraph.Adj := by
  intro u v
  unfold twoTrianglesBridgeGraph
  infer_instance

/-- Adjacency characterization of `SimpleGraph.twoTrianglesBridgeGraph`. -/
@[simp, grind =]
theorem twoTrianglesBridgeGraph_adj (u v : Fin 6) :
    twoTrianglesBridgeGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨ s(u, v) = s(2, 3)) :=
  Iff.rfl

/-- **Sharpness counterexample for Chartrand's theorem and bipartiteness in Plesník–Znám's
theorem**: `twoTrianglesBridgeGraph` on `Fin 6` is connected, non-bipartite, has `ediam = 3`
(`diam = 3`), `minDegree = 2`, and `edgeConnectivity = 1 < 2`. -/
theorem chartrand_sharpness_twoTrianglesBridgeGraph :
    twoTrianglesBridgeGraph.Connected ∧
      twoTrianglesBridgeGraph.ediam = 3 ∧
      twoTrianglesBridgeGraph.diam = 3 ∧
      twoTrianglesBridgeGraph.minDegree = 2 ∧
      twoTrianglesBridgeGraph.edgeConnectivity = 1 ∧
      twoTrianglesBridgeGraph.edgeConnectivity < twoTrianglesBridgeGraph.minDegree ∧
      ¬ twoTrianglesBridgeGraph.IsBipartite := by
  have hediam_le : twoTrianglesBridgeGraph.ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hL : ∀ x : Fin 6, x.val < 3 → twoTrianglesBridgeGraph.edist x 2 ≤ 1 := by
      intro x hx
      by_cases hx2 : x = 2
      · simp [hx2]
      · exact (edist_eq_one_iff_adj.mpr
          (twoTrianglesBridgeGraph_adj x 2 |>.mpr ⟨hx2, Or.inl ⟨hx, by decide⟩⟩)).le
    have hR : ∀ y : Fin 6, 3 ≤ y.val → twoTrianglesBridgeGraph.edist 3 y ≤ 1 := by
      intro y hy
      by_cases hy3 : y = 3
      · simp [hy3]
      · exact (edist_eq_one_iff_adj.mpr
          ((twoTrianglesBridgeGraph_adj 3 y).mpr
            ⟨Ne.symm hy3, Or.inr (Or.inl ⟨by decide, hy⟩)⟩)).le
    have h23 : twoTrianglesBridgeGraph.edist 2 3 = 1 :=
      edist_eq_one_iff_adj.mpr (by decide)
    rcases lt_or_ge u.val 3 with hu | hu <;> rcases lt_or_ge v.val 3 with hv | hv
    · calc
        twoTrianglesBridgeGraph.edist u v
          ≤ twoTrianglesBridgeGraph.edist u 2 + twoTrianglesBridgeGraph.edist 2 v :=
            twoTrianglesBridgeGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (hL u hu) (by rw [edist_comm]; exact hL v hv)
        _ ≤ 3 := by decide
    · calc
        twoTrianglesBridgeGraph.edist u v
          ≤ twoTrianglesBridgeGraph.edist u 2 + twoTrianglesBridgeGraph.edist 2 v :=
            twoTrianglesBridgeGraph.edist_triangle
        _ ≤ twoTrianglesBridgeGraph.edist u 2 +
            (twoTrianglesBridgeGraph.edist 2 3 + twoTrianglesBridgeGraph.edist 3 v) :=
            add_le_add le_rfl twoTrianglesBridgeGraph.edist_triangle
        _ ≤ 1 + (1 + 1) := by
            rw [h23]
            exact add_le_add (hL u hu) (add_le_add le_rfl (hR v hv))
        _ = 3 := by decide
    · rw [edist_comm]
      calc
        twoTrianglesBridgeGraph.edist v u
          ≤ twoTrianglesBridgeGraph.edist v 2 + twoTrianglesBridgeGraph.edist 2 u :=
            twoTrianglesBridgeGraph.edist_triangle
        _ ≤ twoTrianglesBridgeGraph.edist v 2 +
            (twoTrianglesBridgeGraph.edist 2 3 + twoTrianglesBridgeGraph.edist 3 u) :=
            add_le_add le_rfl twoTrianglesBridgeGraph.edist_triangle
        _ ≤ 1 + (1 + 1) := by
            rw [h23]
            exact add_le_add (hL v hv) (add_le_add le_rfl (hR u hu))
        _ = 3 := by decide
    · calc
        twoTrianglesBridgeGraph.edist u v
          ≤ twoTrianglesBridgeGraph.edist u 3 + twoTrianglesBridgeGraph.edist 3 v :=
            twoTrianglesBridgeGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (by rw [edist_comm]; exact hR u hu) (hR v hv)
        _ ≤ 3 := by decide
  have hediam_ge : (3 : ℕ∞) ≤ twoTrianglesBridgeGraph.ediam := by
    have hcommon : twoTrianglesBridgeGraph.commonNeighbors 0 4 = ∅ := by
      ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      fin_cases w <;> decide
    have h2lt : 2 < twoTrianglesBridgeGraph.edist 0 4 :=
      two_lt_edist_iff.mpr ⟨by decide, by decide, hcommon⟩
    exact (Order.add_one_le_of_lt h2lt).trans edist_le_ediam
  have hediam : twoTrianglesBridgeGraph.ediam = 3 := le_antisymm hediam_le hediam_ge
  have hconn : twoTrianglesBridgeGraph.Connected :=
    connected_of_ediam_ne_top (by rw [hediam]; decide)
  have hdiam : twoTrianglesBridgeGraph.diam = 3 := by
    simp [diam, hediam]
  have hmin : twoTrianglesBridgeGraph.minDegree = 2 := by decide
  have hec_le : twoTrianglesBridgeGraph.edgeConnectivity ≤ 1 := by
    by_contra! hgt
    have h2le : (2 : ℕ∞) ≤ twoTrianglesBridgeGraph.edgeConnectivity :=
      Order.add_one_le_of_lt hgt
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
      natCast_le_edgeConnectivity_iff] at h2le
    have hcut := h2le ({0, 1, 2} : Finset (Fin 6)) (by decide) (by decide)
    have hbd : (twoTrianglesBridgeGraph.edgeBoundaryFinset ({0, 1, 2} : Finset (Fin 6))).card = 1 :=
      by decide
    omega
  have hec_ge : (1 : ℕ∞) ≤ twoTrianglesBridgeGraph.edgeConnectivity :=
    isEdgeConnected_iff_le_edgeConnectivity.mp (isEdgeConnected_one.mpr hconn.preconnected)
  have hec : twoTrianglesBridgeGraph.edgeConnectivity = 1 := le_antisymm hec_le hec_ge
  have hnot_bip : ¬ twoTrianglesBridgeGraph.IsBipartite := by
    intro hbip
    have hclq : twoTrianglesBridgeGraph.IsClique ({0, 1, 2} : Finset (Fin 6)) := by decide
    have hle := hclq.card_le_of_colorable hbip
    simp at hle
  exact ⟨hconn, hediam, hdiam, hmin, hec, by rw [hec, hmin]; decide, hnot_bip⟩

/-- Two copies of `K_{3,3} - e` on `{0, …, 5}` and `{6, …, 11}` joined by the two crossing edges
`s(0, 6)` and `s(3, 9)` on `Fin 12`. -/
@[expose]
def bipartiteDiamFourGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    (u.val < 6 ∧ v.val < 6 ∧ (u.val < 3 ↔ 3 ≤ v.val) ∧ s(u, v) ≠ s(0, 3)) ∨
    (6 ≤ u.val ∧ 6 ≤ v.val ∧ (u.val < 9 ↔ 9 ≤ v.val) ∧ s(u, v) ≠ s(6, 9)) ∨
    s(u, v) = s(0, 6) ∨ s(u, v) = s(3, 9)
  symm := ⟨fun u v huv ↦ by
    rcases huv with ⟨hu, hv, hpart, hne⟩ | ⟨hu, hv, hpart, hne⟩ | heq | heq
    · refine Or.inl ⟨hv, hu, ?_, ?_⟩
      · constructor
        · intro h; by_contra hc; have := hpart.mpr (by omega); omega
        · intro h; by_contra hc; have := hpart.mp (by omega); omega
      · rwa [Sym2.eq_swap]
    · refine Or.inr (Or.inl ⟨hv, hu, ?_, ?_⟩)
      · constructor
        · intro h; by_contra hc; have := hpart.mpr (by omega); omega
        · intro h; by_contra hc; have := hpart.mp (by omega); omega
      · rwa [Sym2.eq_swap]
    · exact Or.inr (Or.inr (Or.inl (by rwa [Sym2.eq_swap])))
    · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hpart, _⟩ | ⟨_, _, hpart, _⟩ | heq | heq
    · have : u.val < 3 := by
        by_contra hge
        have h' : 3 ≤ u.val := by omega
        exact hge (hpart.mpr h')
      have := hpart.mp this
      omega
    · have : u.val < 9 := by
        by_contra hge
        have h' : 9 ≤ u.val := by omega
        exact hge (hpart.mpr h')
      have := hpart.mp this
      omega
    · simp only [Sym2.eq_iff, Fin.ext_iff] at heq; omega
    · simp only [Sym2.eq_iff, Fin.ext_iff] at heq; omega⟩

/-- Definitional expansion of `SimpleGraph.bipartiteDiamFourGraph`. -/
theorem bipartiteDiamFourGraph_def :
    bipartiteDiamFourGraph =
      { Adj := fun u v : Fin 12 ↦
          (u.val < 6 ∧ v.val < 6 ∧ (u.val < 3 ↔ 3 ≤ v.val) ∧ s(u, v) ≠ s(0, 3)) ∨
          (6 ≤ u.val ∧ 6 ≤ v.val ∧ (u.val < 9 ↔ 9 ≤ v.val) ∧ s(u, v) ≠ s(6, 9)) ∨
          s(u, v) = s(0, 6) ∨ s(u, v) = s(3, 9)
        symm := bipartiteDiamFourGraph.symm
        loopless := bipartiteDiamFourGraph.loopless } := rfl

/-- Decidability of adjacency in `SimpleGraph.bipartiteDiamFourGraph`. -/
instance instDecidableRelBipartiteDiamFourGraphAdj :
    DecidableRel bipartiteDiamFourGraph.Adj := by
  intro u v
  unfold bipartiteDiamFourGraph
  infer_instance

/-- Adjacency characterization of `SimpleGraph.bipartiteDiamFourGraph`. -/
@[simp, grind =]
theorem bipartiteDiamFourGraph_adj (u v : Fin 12) :
    bipartiteDiamFourGraph.Adj u v ↔
      (u.val < 6 ∧ v.val < 6 ∧ (u.val < 3 ↔ 3 ≤ v.val) ∧ s(u, v) ≠ s(0, 3)) ∨
      (6 ≤ u.val ∧ 6 ≤ v.val ∧ (u.val < 9 ↔ 9 ≤ v.val) ∧ s(u, v) ≠ s(6, 9)) ∨
      s(u, v) = s(0, 6) ∨ s(u, v) = s(3, 9) :=
  Iff.rfl

private def k33MinusEdge : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ↔ 3 ≤ v.val) ∧ s(u, v) ≠ s(0, 3)
  symm := ⟨fun u v huv ↦ ⟨by
    constructor
    · intro h; by_contra hc; have := huv.1.mpr (by omega); omega
    · intro h; by_contra hc; have := huv.1.mp (by omega); omega,
    by rw [Sym2.eq_swap]; exact huv.2⟩⟩
  loopless := ⟨fun u h ↦ by
    have : u.val < 3 := by
      by_contra hge
      exact hge (h.1.mpr (by omega))
    have := h.1.mp this
    omega⟩

private instance : DecidableRel k33MinusEdge.Adj := by
  intro u v
  unfold k33MinusEdge
  infer_instance

private lemma k33MinusEdge_two_le_edgeBoundaryFinset :
    ∀ A : Finset (Fin 6), A.Nonempty → Aᶜ.Nonempty →
      2 ≤ (k33MinusEdge.edgeBoundaryFinset A).card := by
  have hbip : k33MinusEdge.IsBipartite := by
    let col : Fin 6 → Fin 2 := fun v ↦ if v.val < 3 then 0 else 1
    have hvalid : ∀ u v : Fin 6, k33MinusEdge.Adj u v → col u ≠ col v := by decide
    exact ⟨Coloring.mk col (fun {u v} h ↦ hvalid u v h)⟩
  have hd : k33MinusEdge.ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases heq : s(u, v) = s(0, 3)
    · have h03 : k33MinusEdge.edist 0 3 ≤ 3 := by
        have hw : (Walk.cons (by decide : k33MinusEdge.Adj 0 4)
            (Walk.cons (by decide : k33MinusEdge.Adj 4 1)
              (Walk.cons (by decide : k33MinusEdge.Adj 1 3) Walk.nil))).length = 3 := rfl
        simpa [hw] using
          (edist_le (Walk.cons (by decide : k33MinusEdge.Adj 0 4)
            (Walk.cons (by decide : k33MinusEdge.Adj 4 1)
              (Walk.cons (by decide : k33MinusEdge.Adj 1 3) Walk.nil))))
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h03
      · rw [edist_comm]; exact h03
    · by_cases hadj : k33MinusEdge.Adj u v
      · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · have hcomm : ∃ w : Fin 6, k33MinusEdge.Adj u w ∧ k33MinusEdge.Adj w v := by
          rcases lt_or_ge u.val 3 with hu3 | hu3 <;> rcases lt_or_ge v.val 3 with hv3 | hv3
          · refine ⟨4, ⟨by constructor <;> intro <;> omega, ?_⟩,
              ⟨by constructor <;> intro <;> omega, ?_⟩⟩
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨_, h4⟩ | ⟨_, h4⟩ <;> exact absurd h4 (by decide)
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨h4, _⟩ | ⟨h4, _⟩ <;> exact absurd h4 (by decide)
          · exact False.elim (hadj ⟨⟨fun _ ↦ hv3, fun _ ↦ hu3⟩, heq⟩)
          · exact False.elim (hadj ⟨⟨fun h ↦ absurd h (by omega),
              fun h ↦ absurd h (by omega)⟩, heq⟩)
          · refine ⟨1, ⟨by constructor <;> intro <;> omega, ?_⟩,
              ⟨by constructor <;> intro <;> omega, ?_⟩⟩
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> exact absurd h1' (by decide)
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> exact absurd h1' (by decide)
        rcases hcomm with ⟨w, h1w, h2w⟩
        exact (edist_le_two_of_adj_adj h1w h2w).trans (by decide)
  have hmin : k33MinusEdge.minDegree = 2 := by decide
  have hec := IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three k33MinusEdge hbip hd
  rw [hmin] at hec
  exact natCast_le_edgeConnectivity_iff.mp hec.ge

private lemma bipartiteDiamFourGraph_edist_zero_le {u : Fin 12} (hu : u.val < 6) (hne3 : u ≠ 3) :
    bipartiteDiamFourGraph.edist u 0 ≤ 2 := by
  rcases eq_or_ne u 0 with rfl | hne0
  · simp
  · by_cases hu3 : u.val < 3
    · refine edist_le_two_of_adj_adj ((bipartiteDiamFourGraph_adj u 4).mpr ?_) (by decide)
      refine Or.inl ⟨hu, by decide, ⟨fun _ ↦ by decide, fun _ ↦ hu3⟩, ?_⟩
      intro heq
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
    · refine (edist_eq_one_iff_adj.mpr ((bipartiteDiamFourGraph_adj u 0).mpr ?_)).le.trans
        (by decide)
      refine Or.inl ⟨hu, by decide, ⟨fun h ↦ absurd h hu3, fun _ ↦ by omega⟩, ?_⟩
      intro heq
      apply hne3
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨hu0, _⟩ | ⟨hu3', _⟩ <;> exact Fin.ext (by omega)

private lemma bipartiteDiamFourGraph_edist_three_le {u : Fin 12} (hu : u.val < 6) (hne0 : u ≠ 0) :
    bipartiteDiamFourGraph.edist u 3 ≤ 2 := by
  rcases eq_or_ne u 3 with rfl | hne3
  · simp
  · by_cases hu3 : u.val < 3
    · refine (edist_eq_one_iff_adj.mpr ((bipartiteDiamFourGraph_adj u 3).mpr ?_)).le.trans
        (by decide)
      refine Or.inl ⟨hu, by decide, ⟨fun _ ↦ by decide, fun _ ↦ hu3⟩, ?_⟩
      intro heq
      apply hne0
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨hu0, _⟩ | ⟨hu3', _⟩ <;> exact Fin.ext (by omega)
    · refine edist_le_two_of_adj_adj ((bipartiteDiamFourGraph_adj u 1).mpr ?_) (by decide)
      refine Or.inl ⟨hu, by decide, ⟨fun h ↦ absurd h hu3, fun _ ↦ by omega⟩, ?_⟩
      intro heq
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> omega

private lemma bipartiteDiamFourGraph_edist_six_le {v : Fin 12} (hv : 6 ≤ v.val) (hne9 : v ≠ 9) :
    bipartiteDiamFourGraph.edist 6 v ≤ 2 := by
  rcases eq_or_ne v 6 with rfl | hne6
  · simp
  · by_cases hv9 : v.val < 9
    · refine edist_le_two_of_adj_adj (by decide) ((bipartiteDiamFourGraph_adj 10 v).mpr ?_)
      refine Or.inr (Or.inl ⟨by decide, hv, ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩, ?_⟩)
      intro heq
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨h10, _⟩ | ⟨h10, _⟩ <;> omega
    · refine (edist_eq_one_iff_adj.mpr ((bipartiteDiamFourGraph_adj 6 v).mpr ?_)).le.trans
        (by decide)
      refine Or.inr (Or.inl ⟨by decide, hv, ⟨fun _ ↦ by omega, fun _ ↦ by decide⟩, ?_⟩)
      intro heq
      apply hne9
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨_, hv3⟩ | ⟨_, hv9'⟩ <;> exact Fin.ext (by omega)

private lemma bipartiteDiamFourGraph_edist_nine_le {v : Fin 12} (hv : 6 ≤ v.val) (hne6 : v ≠ 6) :
    bipartiteDiamFourGraph.edist 9 v ≤ 2 := by
  rcases eq_or_ne v 9 with rfl | hne9
  · simp
  · by_cases hv9 : v.val < 9
    · refine (edist_eq_one_iff_adj.mpr ((bipartiteDiamFourGraph_adj 9 v).mpr ?_)).le.trans
        (by decide)
      refine Or.inr (Or.inl ⟨by decide, hv,
        ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by omega)⟩, ?_⟩)
      intro heq
      apply hne6
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨_, hv3⟩ | ⟨_, hv9'⟩ <;> exact Fin.ext (by omega)
    · refine edist_le_two_of_adj_adj (by decide) ((bipartiteDiamFourGraph_adj 7 v).mpr ?_)
      refine Or.inr (Or.inl ⟨by decide, hv, ⟨fun _ ↦ by omega, fun _ ↦ by decide⟩, ?_⟩)
      intro heq
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨h7, _⟩ | ⟨h7, _⟩ <;> omega

private lemma bipartiteDiamFourGraph_edist_lr {u v : Fin 12} (hu : u.val < 6) (hv : 6 ≤ v.val) :
    bipartiteDiamFourGraph.edist u v ≤ 4 := by
  have h06 : bipartiteDiamFourGraph.edist 0 6 = 1 := edist_eq_one_iff_adj.mpr (by decide)
  have h39 : bipartiteDiamFourGraph.edist 3 9 = 1 := edist_eq_one_iff_adj.mpr (by decide)
  have h09 : bipartiteDiamFourGraph.edist 0 9 ≤ 4 :=
    edist_le_four_of_chain (a := 6) (b := 10) (c := 7)
      (by decide) (by decide) (by decide) (by decide)
  have h36 : bipartiteDiamFourGraph.edist 3 6 ≤ 4 :=
    edist_le_four_of_chain (a := 9) (b := 7) (c := 10)
      (by decide) (by decide) (by decide) (by decide)
  rcases eq_or_ne u 0 with rfl | hne0
  · rcases eq_or_ne v 9 with rfl | hne9
    · exact h09
    · calc
        bipartiteDiamFourGraph.edist 0 v
          ≤ bipartiteDiamFourGraph.edist 0 6 + bipartiteDiamFourGraph.edist 6 v :=
            bipartiteDiamFourGraph.edist_triangle
        _ ≤ 1 + 2 :=
            by rw [h06]; exact add_le_add le_rfl (bipartiteDiamFourGraph_edist_six_le hv hne9)
        _ ≤ 4 := by decide
  · rcases eq_or_ne v 6 with rfl | hne6
    · rcases eq_or_ne u 3 with rfl | hne3
      · exact h36
      · calc
          bipartiteDiamFourGraph.edist u 6
            ≤ bipartiteDiamFourGraph.edist u 0 + bipartiteDiamFourGraph.edist 0 6 :=
              bipartiteDiamFourGraph.edist_triangle
          _ ≤ 2 + 1 :=
              by rw [h06]; exact add_le_add (bipartiteDiamFourGraph_edist_zero_le hu hne3) le_rfl
          _ ≤ 4 := by decide
    · rcases eq_or_ne u 3 with rfl | hne3
      · calc
          bipartiteDiamFourGraph.edist 3 v
            ≤ bipartiteDiamFourGraph.edist 3 9 + bipartiteDiamFourGraph.edist 9 v :=
              bipartiteDiamFourGraph.edist_triangle
          _ ≤ 1 + 2 :=
              by rw [h39]; exact add_le_add le_rfl (bipartiteDiamFourGraph_edist_nine_le hv hne6)
          _ ≤ 4 := by decide
      · have hu_or : bipartiteDiamFourGraph.edist u 0 ≤ 1 ∨
            bipartiteDiamFourGraph.edist u 3 ≤ 1 := by
          by_cases h1u : u.val < 3
          · right
            refine (edist_eq_one_iff_adj.mpr ((bipartiteDiamFourGraph_adj u 3).mpr ?_)).le
            refine Or.inl ⟨hu, by decide, ⟨fun _ ↦ by decide, fun _ ↦ h1u⟩, ?_⟩
            intro heq
            apply hne0
            simp only [Sym2.eq_iff, Fin.ext_iff] at heq
            rcases heq with ⟨hu0, _⟩ | ⟨hu3, _⟩ <;> exact Fin.ext (by omega)
          · left
            refine (edist_eq_one_iff_adj.mpr ((bipartiteDiamFourGraph_adj u 0).mpr ?_)).le
            refine Or.inl ⟨hu, by decide, ⟨fun h ↦ absurd h h1u, fun _ ↦ by omega⟩, ?_⟩
            intro heq
            apply hne3
            simp only [Sym2.eq_iff, Fin.ext_iff] at heq
            rcases heq with ⟨hu0, _⟩ | ⟨hu3, _⟩ <;> exact Fin.ext (by omega)
        rcases hu_or with hu0 | hu3
        · rcases eq_or_ne v 9 with rfl | hne9
          · calc
              bipartiteDiamFourGraph.edist u 9
                ≤ bipartiteDiamFourGraph.edist u 3 + bipartiteDiamFourGraph.edist 3 9 :=
                  bipartiteDiamFourGraph.edist_triangle
              _ ≤ 2 + 1 := by
                  rw [h39]
                  exact add_le_add (bipartiteDiamFourGraph_edist_three_le hu hne0) le_rfl
              _ ≤ 4 := by decide
          · calc
              bipartiteDiamFourGraph.edist u v
                ≤ bipartiteDiamFourGraph.edist u 0 + bipartiteDiamFourGraph.edist 0 v :=
                  bipartiteDiamFourGraph.edist_triangle
              _ ≤ bipartiteDiamFourGraph.edist u 0 +
                  (bipartiteDiamFourGraph.edist 0 6 + bipartiteDiamFourGraph.edist 6 v) :=
                  add_le_add le_rfl bipartiteDiamFourGraph.edist_triangle
              _ ≤ 1 + (1 + 2) := by
                  rw [h06]
                  exact add_le_add hu0
                    (add_le_add le_rfl (bipartiteDiamFourGraph_edist_six_le hv hne9))
              _ = 4 := by decide
        · calc
            bipartiteDiamFourGraph.edist u v
              ≤ bipartiteDiamFourGraph.edist u 3 + bipartiteDiamFourGraph.edist 3 v :=
                bipartiteDiamFourGraph.edist_triangle
            _ ≤ bipartiteDiamFourGraph.edist u 3 +
                (bipartiteDiamFourGraph.edist 3 9 + bipartiteDiamFourGraph.edist 9 v) :=
                add_le_add le_rfl bipartiteDiamFourGraph.edist_triangle
            _ ≤ 1 + (1 + 2) := by
                rw [h39]
                exact add_le_add hu3
                  (add_le_add le_rfl (bipartiteDiamFourGraph_edist_nine_le hv hne6))
            _ = 4 := by decide

private lemma bipartiteDiamFourGraph_edist_ll {u v : Fin 12} (hu : u.val < 6) (hv : v.val < 6) :
    bipartiteDiamFourGraph.edist u v ≤ 3 := by
  by_cases heq : s(u, v) = s(0, 3)
  · have h03 : bipartiteDiamFourGraph.edist 0 3 ≤ 3 := by
      have hw : (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 0 4)
          (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 4 1)
            (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 1 3) Walk.nil))).length = 3 := rfl
      simpa [hw] using
        (edist_le (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 0 4)
          (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 4 1)
            (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 1 3) Walk.nil))))
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h03
    · rw [edist_comm]; exact h03
  · by_cases hadj : bipartiteDiamFourGraph.Adj u v
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · rw [bipartiteDiamFourGraph_adj] at hadj
      have hcomm : ∃ w : Fin 12,
          bipartiteDiamFourGraph.Adj u w ∧ bipartiteDiamFourGraph.Adj w v := by
        rcases lt_or_ge u.val 3 with hu3 | hu3 <;> rcases lt_or_ge v.val 3 with hv3 | hv3
        · refine ⟨4, (bipartiteDiamFourGraph_adj u 4).mpr ?_,
            (bipartiteDiamFourGraph_adj 4 v).mpr ?_⟩
          · refine Or.inl ⟨hu, by decide, ⟨fun _ ↦ by decide, fun _ ↦ hu3⟩, ?_⟩
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h4⟩ | ⟨_, h4⟩ <;> exact absurd h4 (by decide)
          · refine Or.inl ⟨by decide, hv, ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩, ?_⟩
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h4, _⟩ | ⟨h4, _⟩ <;> exact absurd h4 (by decide)
        · exact False.elim (hadj (Or.inl ⟨hu, hv, ⟨fun _ ↦ hv3, fun _ ↦ hu3⟩, heq⟩))
        · exact False.elim (hadj (Or.inl ⟨hu, hv, ⟨fun h ↦ by omega, fun h ↦ by omega⟩, heq⟩))
        · refine ⟨1, (bipartiteDiamFourGraph_adj u 1).mpr ?_,
            (bipartiteDiamFourGraph_adj 1 v).mpr ?_⟩
          · refine Or.inl ⟨hu, by decide, ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, ?_⟩
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> exact absurd h1' (by decide)
          · refine Or.inl ⟨by decide, hv, ⟨fun _ ↦ by omega, fun _ ↦ by decide⟩, ?_⟩
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> exact absurd h1' (by decide)
      rcases hcomm with ⟨w, h1w, h2w⟩
      exact (edist_le_two_of_adj_adj h1w h2w).trans (by decide)

private lemma bipartiteDiamFourGraph_edist_rr {u v : Fin 12} (hu : 6 ≤ u.val) (hv : 6 ≤ v.val) :
    bipartiteDiamFourGraph.edist u v ≤ 3 := by
  by_cases heq : s(u, v) = s(6, 9)
  · have h69 : bipartiteDiamFourGraph.edist 6 9 ≤ 3 := by
      have hw : (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 6 10)
          (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 10 7)
            (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 7 9) Walk.nil))).length = 3 := rfl
      simpa [hw] using
        (edist_le (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 6 10)
          (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 10 7)
            (Walk.cons (by decide : bipartiteDiamFourGraph.Adj 7 9) Walk.nil))))
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h69
    · rw [edist_comm]; exact h69
  · by_cases hadj : bipartiteDiamFourGraph.Adj u v
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · rw [bipartiteDiamFourGraph_adj] at hadj
      have hcomm : ∃ w : Fin 12,
          bipartiteDiamFourGraph.Adj u w ∧ bipartiteDiamFourGraph.Adj w v := by
        rcases lt_or_ge u.val 9 with hu9 | hu9 <;> rcases lt_or_ge v.val 9 with hv9 | hv9
        · refine ⟨10, (bipartiteDiamFourGraph_adj u 10).mpr ?_,
            (bipartiteDiamFourGraph_adj 10 v).mpr ?_⟩
          · refine Or.inr (Or.inl ⟨hu, by decide, ⟨fun _ ↦ by decide, fun _ ↦ hu9⟩, ?_⟩)
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h10⟩ | ⟨_, h10⟩ <;> exact absurd h10 (by decide)
          · refine Or.inr (Or.inl ⟨by decide, hv,
              ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩, ?_⟩)
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h10, _⟩ | ⟨h10, _⟩ <;> exact absurd h10 (by decide)
        · exact False.elim (hadj (Or.inr (Or.inl ⟨hu, hv, ⟨fun _ ↦ hv9, fun _ ↦ hu9⟩, heq⟩)))
        · exact False.elim (hadj (Or.inr (Or.inl ⟨hu, hv, ⟨fun h ↦ by omega,
            fun h ↦ by omega⟩, heq⟩)))
        · refine ⟨7, (bipartiteDiamFourGraph_adj u 7).mpr ?_,
            (bipartiteDiamFourGraph_adj 7 v).mpr ?_⟩
          · refine Or.inr (Or.inl ⟨hu, by decide, ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, ?_⟩)
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h7⟩ | ⟨_, h7⟩ <;> exact absurd h7 (by decide)
          · refine Or.inr (Or.inl ⟨by decide, hv, ⟨fun _ ↦ by omega, fun _ ↦ by decide⟩, ?_⟩)
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h7, _⟩ | ⟨h7, _⟩ <;> exact absurd h7 (by decide)
      rcases hcomm with ⟨w, h1w, h2w⟩
      exact (edist_le_two_of_adj_adj h1w h2w).trans (by decide)

private lemma bipartiteDiamFourGraph_edist_le_four_aux :
    ∀ u v : Fin 12, bipartiteDiamFourGraph.edist u v ≤ 4 := by
  intro u v
  rcases lt_or_ge u.val 6 with hu | hu <;> rcases lt_or_ge v.val 6 with hv | hv
  · exact (bipartiteDiamFourGraph_edist_ll hu hv).trans (by decide)
  · exact bipartiteDiamFourGraph_edist_lr hu hv
  · rw [edist_comm]; exact bipartiteDiamFourGraph_edist_lr hv hu
  · exact (bipartiteDiamFourGraph_edist_rr hu hv).trans (by decide)

private lemma four_le_bipartiteDiamFourGraph_ediam :
    (4 : ℕ∞) ≤ bipartiteDiamFourGraph.ediam := by
  have hnot_le : ¬ bipartiteDiamFourGraph.edist 0 9 ≤ 3 := by
    intro hle
    have hne_top : bipartiteDiamFourGraph.edist 0 9 ≠ ⊤ :=
      (hle.trans_lt (ENat.natCast_lt_top 3)).ne
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
    have hlen : p.length ≤ 3 := by
      have : (p.length : ℕ∞) ≤ 3 := hp.symm ▸ hle
      exact_mod_cast this
    have h0 : p.length ≠ 0 := fun h ↦ absurd (Walk.eq_of_length_eq_zero h) (by decide)
    have h1 : p.length ≠ 1 := fun h ↦ absurd (Walk.adj_of_length_eq_one h) (by decide)
    have h2 : p.length ≠ 2 := by
      intro h
      let w := p.getVert 1
      have hw1 : bipartiteDiamFourGraph.Adj 0 w := by
        simpa [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
      have hw2 : bipartiteDiamFourGraph.Adj w 9 := by
        have hget2 : p.getVert 2 = 9 := by rw [← h, Walk.getVert_length]
        simpa [hget2] using p.adj_getVert_succ (i := 1) (by omega)
      have hno2 : ∀ x : Fin 12,
          ¬ (bipartiteDiamFourGraph.Adj 0 x ∧ bipartiteDiamFourGraph.Adj x 9) := by decide
      exact hno2 w ⟨hw1, hw2⟩
    have h3 : p.length = 3 := by omega
    let x := p.getVert 1
    let y := p.getVert 2
    have h0x : bipartiteDiamFourGraph.Adj 0 x := by
      simpa [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
    have hxy : bipartiteDiamFourGraph.Adj x y := p.adj_getVert_succ (i := 1) (by omega)
    have hy9 : bipartiteDiamFourGraph.Adj y 9 := by
      have hget3 : p.getVert 3 = 9 := by rw [← h3, Walk.getVert_length]
      simpa [hget3] using p.adj_getVert_succ (i := 2) (by omega)
    have hno3 : ∀ a b : Fin 12,
        ¬ (bipartiteDiamFourGraph.Adj 0 a ∧ bipartiteDiamFourGraph.Adj a b ∧
          bipartiteDiamFourGraph.Adj b 9) := by decide
    exact hno3 x y ⟨h0x, hxy, hy9⟩
  have h3lt : (3 : ℕ∞) < bipartiteDiamFourGraph.edist 0 9 := lt_of_not_ge hnot_le
  exact (Order.add_one_le_of_lt h3lt).trans edist_le_ediam

private lemma two_le_card_edgeBoundaryFinset_of_embed {S : Finset (Fin 12)}
    (emb : Fin 6 ↪ Fin 12) (hmap : ∀ i j : Fin 6,
      k33MinusEdge.Adj i j → bipartiteDiamFourGraph.Adj (emb i) (emb j))
    (A : Finset (Fin 6)) (hA_def : A = Finset.univ.filter fun i ↦ emb i ∈ S)
    (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
    2 ≤ (bipartiteDiamFourGraph.edgeBoundaryFinset S).card := by
  have hcut := k33MinusEdge_two_le_edgeBoundaryFinset A hAne hAcne
  have hcard_le : (k33MinusEdge.edgeBoundaryFinset A).card ≤
      (bipartiteDiamFourGraph.edgeBoundaryFinset S).card := by
    refine Finset.card_le_card_of_injOn (Sym2.map emb) ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨hij, hcross⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
        refine sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hmap i j hij, ?_⟩
        rw [hA_def] at hcross
        rcases hcross with ⟨hi, hj⟩ | ⟨hj, hi⟩
        · left
          exact ⟨(Finset.mem_filter.mp hi).2,
            fun hmem ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
        · right
          exact ⟨(Finset.mem_filter.mp hj).2,
            fun hmem ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective emb.injective heq
  exact hcut.trans hcard_le

private lemma two_le_bipartiteDiamFourGraph_edgeConnectivity :
    (2 : ℕ∞) ≤ bipartiteDiamFourGraph.edgeConnectivity := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, natCast_le_edgeConnectivity_iff]
  intro S hS hSc
  let embL : Fin 6 ↪ Fin 12 := ⟨Fin.castAdd 6, Fin.castAdd_injective 6 6⟩
  let embR : Fin 6 ↪ Fin 12 := ⟨Fin.natAdd 6, Fin.natAdd_injective 6 6⟩
  let A₁ : Finset (Fin 6) := Finset.univ.filter fun i ↦ embL i ∈ S
  let A₂ : Finset (Fin 6) := Finset.univ.filter fun i ↦ embR i ∈ S
  have hmapL : ∀ i j : Fin 6, k33MinusEdge.Adj i j →
      bipartiteDiamFourGraph.Adj (embL i) (embL j) := by
    intro i j hij
    rw [bipartiteDiamFourGraph_adj]
    refine Or.inl ⟨by simp [embL], by simp [embL], by simpa [embL] using hij.1, fun heq ↦ ?_⟩
    apply hij.2
    simp only [embL, Function.Embedding.coeFn_mk, Sym2.eq_iff,
      Fin.ext_iff, Fin.val_castAdd] at heq ⊢
    exact heq
  have hmapR : ∀ i j : Fin 6, k33MinusEdge.Adj i j →
      bipartiteDiamFourGraph.Adj (embR i) (embR j) := by
    intro i j hij
    rw [bipartiteDiamFourGraph_adj]
    refine Or.inr (Or.inl ⟨by simp [embR], by simp [embR], ?_, fun heq ↦ ?_⟩)
    · simp only [embR, Function.Embedding.coeFn_mk, Fin.val_natAdd]
      constructor <;> intro h
      · have := hij.1.mp (by omega); omega
      · have := hij.1.mpr (by omega); omega
    · apply hij.2
      simp only [embR, Function.Embedding.coeFn_mk, Sym2.eq_iff,
        Fin.ext_iff, Fin.val_natAdd] at heq ⊢
      have h6 : ((6 : Fin 12) : ℕ) = 6 := rfl
      have h9 : ((9 : Fin 12) : ℕ) = 9 := rfl
      rw [h6, h9] at heq
      rcases heq with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · left; omega
      · right; omega
  by_cases h1 : A₁.Nonempty ∧ A₁ᶜ.Nonempty
  · exact two_le_card_edgeBoundaryFinset_of_embed embL hmapL A₁ rfl h1.1 h1.2
  · by_cases h2 : A₂.Nonempty ∧ A₂ᶜ.Nonempty
    · exact two_le_card_edgeBoundaryFinset_of_embed embR hmapR A₂ rfl h2.1 h2.2
    · have hA1_dec : A₁ = ∅ ∨ A₁ = Finset.univ := by
        by_cases hne1 : A₁.Nonempty
        · right
          have hc1 : ¬ A₁ᶜ.Nonempty := fun hc ↦ h1 ⟨hne1, hc⟩
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc1
          exact hc1
        · left; exact Finset.not_nonempty_iff_eq_empty.mp hne1
      have hA2_dec : A₂ = ∅ ∨ A₂ = Finset.univ := by
        by_cases hne2 : A₂.Nonempty
        · right
          have hc2 : ¬ A₂ᶜ.Nonempty := fun hc ↦ h2 ⟨hne2, hc⟩
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc2
          exact hc2
        · left; exact Finset.not_nonempty_iff_eq_empty.mp hne2
      have hmem_emb : ∀ v : Fin 12,
          (∃ i : Fin 6, embL i = v) ∨ (∃ i : Fin 6, embR i = v) := fun v ↦ by
        rcases lt_or_ge v.val 6 with hv | hv
        · left; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
        · right; exact ⟨⟨v.val - 6, by omega⟩, Fin.ext (by simp [embR]; omega)⟩
      have hpair_sub : ({s((0 : Fin 12), 6), s((3 : Fin 12), 9)} : Finset (Sym2 (Fin 12))) ⊆
          bipartiteDiamFourGraph.edgeBoundaryFinset S := by
        rcases hA1_dec with hA1e | hA1u <;> rcases hA2_dec with hA2e | hA2u
        · exfalso
          obtain ⟨v, hvS⟩ := hS
          rcases hmem_emb v with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · have : i ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
            simp [hA1e] at this
          · have : i ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
            simp [hA2e] at this
        · have h0nS : (0 : Fin 12) ∉ S := fun hm ↦ by
            have : (0 : Fin 6) ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [hA1e] at this
          have h3nS : (3 : Fin 12) ∉ S := fun hm ↦ by
            have : (3 : Fin 6) ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [hA1e] at this
          have h6S : (6 : Fin 12) ∈ S := by
            have : (0 : Fin 6) ∈ A₂ := by rw [hA2u]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp this).2
          have h9S : (9 : Fin 12) ∈ S := by
            have : (3 : Fin 6) ∈ A₂ := by rw [hA2u]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp this).2
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨by decide, Or.inr ⟨h6S, h0nS⟩⟩
          · exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨by decide, Or.inr ⟨h9S, h3nS⟩⟩
        · have h0S : (0 : Fin 12) ∈ S := by
            have : (0 : Fin 6) ∈ A₁ := by rw [hA1u]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp this).2
          have h3S : (3 : Fin 12) ∈ S := by
            have : (3 : Fin 6) ∈ A₁ := by rw [hA1u]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp this).2
          have h6nS : (6 : Fin 12) ∉ S := fun hm ↦ by
            have : (0 : Fin 6) ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [hA2e] at this
          have h9nS : (9 : Fin 12) ∉ S := fun hm ↦ by
            have : (3 : Fin 6) ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [hA2e] at this
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨by decide, Or.inl ⟨h0S, h6nS⟩⟩
          · exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨by decide, Or.inl ⟨h3S, h9nS⟩⟩
        · exfalso
          obtain ⟨v, hvSc⟩ := hSc
          have hvNotS : v ∉ S := Finset.mem_compl.mp hvSc
          rcases hmem_emb v with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · have : i ∈ A₁ := by rw [hA1u]; exact Finset.mem_univ _
            exact hvNotS (Finset.mem_filter.mp this).2
          · have : i ∈ A₂ := by rw [hA2u]; exact Finset.mem_univ _
            exact hvNotS (Finset.mem_filter.mp this).2
      have hcard2 :
          ({s((0 : Fin 12), 6), s((3 : Fin 12), 9)} : Finset (Sym2 (Fin 12))).card = 2 := by
        decide
      exact hcard2 ▸ Finset.card_le_card hpair_sub

/-- **Sharpness counterexample for Plesník–Znám's theorem**: `bipartiteDiamFourGraph` on `Fin 12`
is bipartite and connected with `ediam = 4` (`diam = 4`), `minDegree = 3`, and
`edgeConnectivity = 2 < 3`. -/
theorem plesnikZnam_sharpness_bipartiteDiamFourGraph :
    bipartiteDiamFourGraph.IsBipartite ∧
      bipartiteDiamFourGraph.Connected ∧
      bipartiteDiamFourGraph.ediam = 4 ∧
      bipartiteDiamFourGraph.diam = 4 ∧
      bipartiteDiamFourGraph.minDegree = 3 ∧
      bipartiteDiamFourGraph.edgeConnectivity = 2 ∧
      bipartiteDiamFourGraph.edgeConnectivity < bipartiteDiamFourGraph.minDegree := by
  have hbip : bipartiteDiamFourGraph.IsBipartite := by
    let col : Fin 12 → Fin 2 := fun v ↦
      if (v.val < 3) ∨ (6 ≤ v.val ∧ v.val < 9) then
        (if v.val < 6 then 0 else 1)
      else
        (if v.val < 6 then 1 else 0)
    have hvalid : ∀ u v : Fin 12, bipartiteDiamFourGraph.Adj u v → col u ≠ col v := by decide
    exact ⟨Coloring.mk col (fun {u v} h ↦ hvalid u v h)⟩
  have hediam : bipartiteDiamFourGraph.ediam = 4 :=
    le_antisymm (ediam_le_of_edist_le bipartiteDiamFourGraph_edist_le_four_aux)
      four_le_bipartiteDiamFourGraph_ediam
  have hconn : bipartiteDiamFourGraph.Connected :=
    connected_of_ediam_ne_top (by rw [hediam]; decide)
  have hdiam : bipartiteDiamFourGraph.diam = 4 := by simp [diam, hediam]
  have hmin : bipartiteDiamFourGraph.minDegree = 3 := by decide
  have hec_le : bipartiteDiamFourGraph.edgeConnectivity ≤ 2 := by
    by_contra! hgt
    have h3le : (3 : ℕ∞) ≤ bipartiteDiamFourGraph.edgeConnectivity :=
      Order.add_one_le_of_lt hgt
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, natCast_le_edgeConnectivity_iff] at h3le
    have hcut := h3le ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)) (by decide) (by decide)
    have hbd : (bipartiteDiamFourGraph.edgeBoundaryFinset
        ({0, 1, 2, 3, 4, 5} : Finset (Fin 12))).card = 2 := by decide
    omega
  have hec : bipartiteDiamFourGraph.edgeConnectivity = 2 :=
    le_antisymm hec_le two_le_bipartiteDiamFourGraph_edgeConnectivity
  exact ⟨hbip, hconn, hediam, hdiam, hmin, hec, by rw [hec, hmin]; decide⟩

end Witnesses

end SimpleGraph
