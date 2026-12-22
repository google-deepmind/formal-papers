/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion

/-!
# Fiedler's Algebraic Connectivity Inequality

This module establishes Fiedler's classical inequality relating the algebraic connectivity
$a(G)$ (`SimpleGraph.algebraicConnectivity`) of a finite non-complete simple graph $G$ to its
vertex connectivity $\kappa(G)$ (`SimpleGraph.vertexConnectivity`), edge connectivity $\kappa'(G)$
(`SimpleGraph.edgeConnectivity`), and minimum degree $\delta(G)$ (`SimpleGraph.minDegree`):
$$
a(G) \le \kappa(G) \le \kappa'(G) \le \delta(G).
$$
All results are proved unconditionally under standard Lean axioms:

1. **Non-completeness implies nontriviality (`PaperLib.SimpleGraph.nontrivial_of_ne_top`)** and
   the subsingleton trivial bound
   `PaperLib.SimpleGraph.algebraicConnectivity_le_vertexConnectivity_of_subsingleton`.
2. **Spectral-edge-connectivity bound**
   (`PaperLib.SimpleGraph.algebraicConnectivity_le_edgeConnectivity`): building on Fiedler's
   vertex-connectivity bound (superseded upstream by
   `SimpleGraph.algebraicConnectivity_le_vertexConnectivity` in
   `TauCeti.Combinatorics.SimpleGraph.LapMatrix.Connectivity`), for any finite simple graph
   `G ≠ ⊤`, `G.algebraicConnectivity ≤ (G.edgeConnectivity.toNat : ℝ)`.
3. **Vertex-connectivity-minimum-degree and spectral-minimum-degree bounds**:
   `PaperLib.SimpleGraph.vertexConnectivity_le_minDegree`,
   `PaperLib.SimpleGraph.vertexConnectivity_toNat_le_minDegree`,
   `PaperLib.SimpleGraph.algebraicConnectivity_le_minDegree`, and the combined chain
   `PaperLib.SimpleGraph.fiedler_inequality`.
4. **Sharpness and strict-inequality witnesses**:
   - `PaperLib.SimpleGraph.fiedler_inequality_cycleGraph_four`: $C_4 \neq K_4$ achieves equality
     throughout, $a(C_4) = \kappa(C_4) = \kappa'(C_4) = \delta(C_4) = 2$.
   - `PaperLib.SimpleGraph.fiedler_inequality_top_fin_three_sharp`: on $K_3$,
     $\kappa(K_3) = 2 < 3 = a(K_3)$, showing that the non-completeness hypothesis $G \neq \top$
     cannot be dropped.
   - `PaperLib.SimpleGraph.fiedler_inequality_pathGraph_four_strict`: on $P_4 \neq K_4$,
     $a(P_4) < 1 = \kappa(P_4) = \kappa'(P_4) = \delta(P_4)$.

## Main results

- `PaperLib.SimpleGraph.nontrivial_of_ne_top`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_vertexConnectivity_of_subsingleton`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_edgeConnectivity`
- `PaperLib.SimpleGraph.vertexConnectivity_le_minDegree`
- `PaperLib.SimpleGraph.vertexConnectivity_toNat_le_minDegree`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_minDegree`
- `PaperLib.SimpleGraph.fiedler_inequality`
- `PaperLib.SimpleGraph.fiedler_inequality_cycleGraph_four`
- `PaperLib.SimpleGraph.fiedler_inequality_top_fin_three_sharp`
- `PaperLib.SimpleGraph.fiedler_inequality_pathGraph_four_strict`

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal **23** (1973),
  no. 2, 298–305, doi:10.21136/cmj.1973.101168.
* N. M. M. de Abreu, *Old and new results on algebraic connectivity of graphs*, Linear Algebra and
  its Applications **423** (2006), no. 1, 53–73, doi:10.1016/j.laa.2006.08.017.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
* L. W. Beineke and R. J. Wilson (eds.), *Topics in Algebraic Graph Theory*, Cambridge University
  Press, 2004, doi:10.1017/cbo9780511529993.
* Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong Li, Bin Liu, et al., *Spectral Measure of
  Robustness in Complex Networks*, arXiv:0802.2564 (2008) (source licensed under CC BY 3.0).

## Tags

spectral graph theory, algebraic connectivity, Fiedler inequality, vertex connectivity,
edge connectivity, minimum degree
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section FiedlerInequality

/-- Any simple graph that is not complete (`G ≠ ⊤`) has a nontrivial vertex type. -/
theorem nontrivial_of_ne_top {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊤) : Nontrivial V := by
  refine not_subsingleton_iff_nontrivial.mp fun _ ↦ hG ?_
  ext x y
  simp [Subsingleton.elim x y]

/-- On a vertex type with at most one vertex,
`G.algebraicConnectivity ≤ G.vertexConnectivity.toNat` holds unconditionally (`0 ≤ 0`). -/
theorem algebraicConnectivity_le_vertexConnectivity_of_subsingleton
    {V : Type*} [Fintype V] [Subsingleton V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity ≤ (G.vertexConnectivity.toNat : ℝ) := by
  simp [algebraicConnectivity_of_subsingleton, vertexConnectivity_of_subsingleton]

private lemma not_isVertexConnected_card_sub_one_of_ne_top
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊤) :
    ¬ G.IsVertexConnected (Fintype.card V - 1) := by
  classical
  have : Nontrivial V := nontrivial_of_ne_top hG
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨x, y, hxy, hnotadj⟩ := ne_top_iff_exists_not_adj.mp hG
  rw [isVertexConnected_iff]
  push Not
  intro _
  let S : Finset V := ({x, y} : Finset V)ᶜ
  refine ⟨(S : Set V), ?_, ?_⟩
  · rw [Set.encard_coe_eq_coe_finsetCard]
    have hScard : S.card = Fintype.card V - 2 := by
      dsimp [S]
      rw [Finset.card_compl, Finset.card_pair hxy]
    exact_mod_cast (by omega : S.card < Fintype.card V - 1)
  · intro hpre
    have hx : x ∈ ((S : Set V)ᶜ) := by simp [S]
    have hy : y ∈ ((S : Set V)ᶜ) := by simp [S]
    obtain ⟨w⟩ := hpre ⟨x, hx⟩ ⟨y, hy⟩
    cases w with
    | nil => exact hxy rfl
    | @cons _ z _ hadj _ =>
      rcases z with ⟨z, hz⟩
      by_cases hzy : z = y
      · exact hnotadj (hzy ▸ hadj)
      · have hzx : z = x := by
          simpa [S, hzy] using hz
        exact (G.induce ((S : Set V)ᶜ)).loopless.irrefl ⟨x, hx⟩ (by subst hzx; exact hadj)

/-- Private helper for Fiedler's vertex-connectivity inequality (superseded publicly by
`SimpleGraph.algebraicConnectivity_le_vertexConnectivity` in
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Connectivity`). -/
private lemma algebraicConnectivity_le_vertexConnectivity_aux
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.vertexConnectivity.toNat : ℝ) := by
  have : Nontrivial V := nontrivial_of_ne_top hG
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  set k : ℕ := G.vertexConnectivity.toNat
  have hk_coe : (k : ℕ∞) = G.vertexConnectivity := ENat.natCast_toNat G.vertexConnectivity_ne_top
  have hk_conn : G.IsVertexConnected k :=
    (G.isVertexConnected_iff_le_vertexConnectivity k).mpr hk_coe.le
  have hnot_top : ¬ G.IsVertexConnected (Fintype.card V - 1) :=
    not_isVertexConnected_card_sub_one_of_ne_top G hG
  have hk_lt : k < Fintype.card V - 1 := by
    by_contra! hge
    exact hnot_top (hk_conn.anti (Nat.cast_le.mpr hge))
  have hk_add2 : k + 2 ≤ Fintype.card V := by omega
  have hnot_succ : ¬ G.IsVertexConnected ((k + 1 : ℕ) : ℕ∞) := by
    rw [G.isVertexConnected_iff_le_vertexConnectivity (k + 1), ← hk_coe]
    exact not_le.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  rw [isVertexConnected_iff] at hnot_succ
  have hcard_enat : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hk_add2
  push Not at hnot_succ
  obtain ⟨s, hs, hpre⟩ := hnot_succ hcard_enat
  lift s to Finset V using Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top (k + 1)))
  rw [Set.encard_coe_eq_coe_finsetCard] at hs
  have hs_nat : s.card < k + 1 := by exact_mod_cast hs
  have hU : s.card + 2 ≤ Fintype.card V := by omega
  have hdisc : ¬ (G.induce (sᶜ : Set V)).Connected := fun hconn ↦ hpre hconn.preconnected
  have hcard_s : Fintype.card ↑(sᶜ : Set V) = Fintype.card V - s.card := by
    have heq : Fintype.card ↑(sᶜ : Set V) = Fintype.card {x : V // x ∉ s} :=
      Fintype.card_congr (Equiv.refl _)
    rw [heq, Fintype.card_subtype_compl]
    simp
  have hzero : (G.induce (sᶜ : Set V)).algebraicConnectivity = 0 := by
    have hnpos : ¬ 0 < (G.induce (sᶜ : Set V)).algebraicConnectivity := by
      rwa [algebraicConnectivity_pos_iff_connected _ (by omega)]
    exact le_antisymm (not_lt.mp hnpos) (algebraicConnectivity_nonneg _)
  have hle := algebraicConnectivity_le_induce_compl_add_card G s hU
  rw [hzero, zero_add] at hle
  have hcast : (s.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : s.card ≤ k)
  exact hle.trans hcast

/-- **Fiedler's edge-connectivity inequality**: for any finite non-complete simple graph `G ≠ ⊤`,
its algebraic connectivity is at most its edge connectivity,
`G.algebraicConnectivity ≤ (G.edgeConnectivity.toNat : ℝ)`. -/
theorem algebraicConnectivity_le_edgeConnectivity
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.edgeConnectivity.toNat : ℝ) := by
  have : Nontrivial V := nontrivial_of_ne_top hG
  have hedge_ne_top : G.edgeConnectivity ≠ ⊤ :=
    edgeConnectivity_eq_top_iff.not.mpr (not_subsingleton V)
  have hle_nat : G.vertexConnectivity.toNat ≤ G.edgeConnectivity.toNat :=
    ENat.toNat_le_toNat G.vertexConnectivity_le_edgeConnectivity hedge_ne_top
  exact (algebraicConnectivity_le_vertexConnectivity_aux G hG).trans (Nat.cast_le.mpr hle_nat)

/-- **Whitney's vertex-connectivity bound**: on a finite vertex type, vertex connectivity is at
most the minimum degree, `G.vertexConnectivity ≤ G.minDegree`. -/
theorem vertexConnectivity_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.vertexConnectivity ≤ G.minDegree := by
  cases subsingleton_or_nontrivial V
  · simp [vertexConnectivity_of_subsingleton]
  · exact G.vertexConnectivity_le_edgeConnectivity.trans G.edgeConnectivity_le_minDegree

/-- Natural-number form of `PaperLib.SimpleGraph.vertexConnectivity_le_minDegree`:
`G.vertexConnectivity.toNat ≤ G.minDegree`. -/
theorem vertexConnectivity_toNat_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.vertexConnectivity.toNat ≤ G.minDegree :=
  ENat.toNat_le_of_le_natCast (vertexConnectivity_le_minDegree G)

/-- **Fiedler's minimum-degree inequality**: for any finite non-complete simple graph `G ≠ ⊤`,
its algebraic connectivity is at most its minimum degree,
`G.algebraicConnectivity ≤ (G.minDegree : ℝ)`. -/
theorem algebraicConnectivity_le_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.minDegree : ℝ) :=
  (algebraicConnectivity_le_vertexConnectivity_aux G hG).trans
    (Nat.cast_le.mpr (vertexConnectivity_toNat_le_minDegree G))

/-- **Fiedler's inequality**: for any finite non-complete simple graph `G ≠ ⊤`,
`a(G) ≤ κ(G) ≤ κ'(G) ≤ δ(G)`. -/
theorem fiedler_inequality
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.vertexConnectivity.toNat : ℝ) ∧
      (G.vertexConnectivity.toNat : ℝ) ≤ (G.edgeConnectivity.toNat : ℝ) ∧
      (G.edgeConnectivity.toNat : ℝ) ≤ (G.minDegree : ℝ) := by
  have : Nontrivial V := nontrivial_of_ne_top hG
  have hedge_ne_top : G.edgeConnectivity ≠ ⊤ :=
    edgeConnectivity_eq_top_iff.not.mpr (not_subsingleton V)
  have hkv : G.vertexConnectivity.toNat ≤ G.edgeConnectivity.toNat :=
    ENat.toNat_le_toNat G.vertexConnectivity_le_edgeConnectivity hedge_ne_top
  have hkm : G.edgeConnectivity.toNat ≤ G.minDegree :=
    ENat.toNat_le_of_le_natCast G.edgeConnectivity_le_minDegree
  exact ⟨algebraicConnectivity_le_vertexConnectivity_aux G hG, Nat.cast_le.mpr hkv,
    Nat.cast_le.mpr hkm⟩

end FiedlerInequality

section Witnesses

/-- Equality witness for Fiedler's inequality on a non-complete graph: the `4`-cycle
`cycleGraph 4` satisfies `cycleGraph 4 ≠ ⊤` and attains
`a(C₄) = κ(C₄) = κ'(C₄) = δ(C₄) = 2`. -/
theorem fiedler_inequality_cycleGraph_four :
    cycleGraph 4 ≠ ⊤ ∧
      (cycleGraph 4).algebraicConnectivity = 2 ∧
      (cycleGraph 4).vertexConnectivity = 2 ∧
      (cycleGraph 4).edgeConnectivity = 2 ∧
      (cycleGraph 4).minDegree = 2 := by
  have hne : cycleGraph 4 ≠ ⊤ := by
    rw [ne_eq, cycleGraph_eq_top_iff]
    decide
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  have hmin : (cycleGraph 4).minDegree = 2 := hreg.minDegree_eq
  have hconn2 : (cycleGraph 4).IsVertexConnected 2 := by
    rw [isVertexConnected_def]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card]; decide, fun u v ↦ ?_⟩
    let c := cycleGraph.cycle 1
    have hu : u ∈ c.toSubgraph.verts :=
      c.mem_verts_toSubgraph.mpr (cycleGraph.mem_support_cycle u)
    have hv : v ∈ c.toSubgraph.verts :=
      c.mem_verts_toSubgraph.mpr (cycleGraph.mem_support_cycle v)
    have hreach :=
      (cycleGraph.isCycle_cycle (n := 1)).isVertexConnected_two_toSubgraph.isVertexReachable
        ⟨u, hu⟩ ⟨v, hv⟩
    exact hreach.map c.toSubgraph.hom Subtype.coe_injective
  have hv_ge : (2 : ℕ∞) ≤ (cycleGraph 4).vertexConnectivity :=
    ((cycleGraph 4).isVertexConnected_iff_le_vertexConnectivity 2).mp hconn2
  have hv_le_e : (cycleGraph 4).vertexConnectivity ≤ (cycleGraph 4).edgeConnectivity :=
    (cycleGraph 4).vertexConnectivity_le_edgeConnectivity
  have he_le_min : (cycleGraph 4).edgeConnectivity ≤ 2 := by
    simpa [hmin] using (cycleGraph 4).edgeConnectivity_le_minDegree
  have hv_eq : (cycleGraph 4).vertexConnectivity = 2 :=
    le_antisymm (hv_le_e.trans he_le_min) hv_ge
  have he_eq : (cycleGraph 4).edgeConnectivity = 2 :=
    le_antisymm he_le_min (hv_ge.trans hv_le_e)
  have ha_ge : 2 ≤ (cycleGraph 4).algebraicConnectivity := by
    obtain ⟨u, hu1, hu0, heq⟩ := (isLeast_algebraicConnectivity (cycleGraph 4)).1
    rw [heq]
    have hsum_adj :
        (∑ x : Fin 4, ∑ y : Fin 4, if (cycleGraph 4).Adj x y then (u x - u y) ^ 2 else 0) =
          2 * ((u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 3) ^ 2 + (u 3 - u 0) ^ 2) := by
      simp [Fin.sum_univ_four]
      have h01 : (cycleGraph 4).Adj 0 1 := by decide
      have h02 : ¬ (cycleGraph 4).Adj 0 2 := by decide
      have h03 : (cycleGraph 4).Adj 0 3 := by decide
      have h10 : (cycleGraph 4).Adj 1 0 := by decide
      have h12 : (cycleGraph 4).Adj 1 2 := by decide
      have h13 : ¬ (cycleGraph 4).Adj 1 3 := by decide
      have h20 : ¬ (cycleGraph 4).Adj 2 0 := by decide
      have h21 : (cycleGraph 4).Adj 2 1 := by decide
      have h23 : (cycleGraph 4).Adj 2 3 := by decide
      have h30 : (cycleGraph 4).Adj 3 0 := by decide
      have h31 : ¬ (cycleGraph 4).Adj 3 1 := by decide
      have h32 : (cycleGraph 4).Adj 3 2 := by decide
      simp [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]
      ring
    rw [Fin.sum_univ_four] at hu0 hu1
    have hquad :
        (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 3) ^ 2 + (u 3 - u 0) ^ 2 =
          2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) + 2 * (u 0 + u 2) ^ 2 -
            2 * (u 0 + u 2) * (u 0 + u 1 + u 2 + u 3) := by
      ring
    rw [hsum_adj, hquad, hu1, hu0]
    nlinarith [sq_nonneg (u 0 + u 2)]
  have ha_eq : (cycleGraph 4).algebraicConnectivity = 2 :=
    le_antisymm algebraicConnectivity_cycleGraph_four_le_two ha_ge
  exact ⟨hne, ha_eq, hv_eq, he_eq, hmin⟩

/-- Sharpness witness showing that the non-completeness hypothesis `G ≠ ⊤` in Fiedler's
inequality is necessary: on `K₃` (`⊤ : SimpleGraph (Fin 3)`), `κ(K₃) = 2 < 3 = a(K₃)`. -/
theorem fiedler_inequality_top_fin_three_sharp :
    (⊤ : SimpleGraph (Fin 3)).vertexConnectivity.toNat = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 ∧
      ((⊤ : SimpleGraph (Fin 3)).vertexConnectivity.toNat : ℝ) <
        (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity := by
  have hv : (⊤ : SimpleGraph (Fin 3)).vertexConnectivity = 2 := by
    rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card]
    decide
  have hvn : (⊤ : SimpleGraph (Fin 3)).vertexConnectivity.toNat = 2 := by
    rw [hv]
    rfl
  have ha : (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 :=
    algebraicConnectivity_top_fin_three
  refine ⟨hvn, ha, ?_⟩
  rw [hvn, ha]
  norm_num

/-- Strict inequality witness on `pathGraph 4`: `P₄ ≠ K₄` satisfies
`a(P₄) < 1 = κ(P₄) = κ'(P₄) = δ(P₄)`. -/
theorem fiedler_inequality_pathGraph_four_strict :
    pathGraph 4 ≠ ⊤ ∧
      (pathGraph 4).algebraicConnectivity < 1 ∧
      (pathGraph 4).vertexConnectivity = 1 ∧
      (pathGraph 4).edgeConnectivity = 1 ∧
      (pathGraph 4).minDegree = 1 := by
  have hne : pathGraph 4 ≠ ⊤ := by
    intro h
    have hadj : (pathGraph 4).Adj 0 2 := by rw [h]; decide
    revert hadj
    decide
  have hdeg_ge : ∀ v : Fin 4, 1 ≤ (pathGraph 4).degree v := by
    intro v
    fin_cases v <;> decide
  have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
  have hmin : (pathGraph 4).minDegree = 1 :=
    le_antisymm (hdeg0 ▸ (pathGraph 4).minDegree_le_degree 0)
      ((pathGraph 4).le_minDegree_of_forall_le_degree 1 hdeg_ge)
  have hconn1 : (pathGraph 4).IsVertexConnected 1 := by
    rw [isVertexConnected_one]
    exact ⟨connected_pathGraph.mpr (by decide), inferInstance⟩
  have hv_ge : (1 : ℕ∞) ≤ (pathGraph 4).vertexConnectivity :=
    ((pathGraph 4).isVertexConnected_iff_le_vertexConnectivity 1).mp hconn1
  have hv_le_e : (pathGraph 4).vertexConnectivity ≤ (pathGraph 4).edgeConnectivity :=
    (pathGraph 4).vertexConnectivity_le_edgeConnectivity
  have he_le_min : (pathGraph 4).edgeConnectivity ≤ 1 := by
    simpa [hmin] using (pathGraph 4).edgeConnectivity_le_minDegree
  have hv_eq : (pathGraph 4).vertexConnectivity = 1 :=
    le_antisymm (hv_le_e.trans he_le_min) hv_ge
  have he_eq : (pathGraph 4).edgeConnectivity = 1 :=
    le_antisymm he_le_min (hv_ge.trans hv_le_e)
  have ha_lt : (pathGraph 4).algebraicConnectivity < 1 := by
    let u : Fin 4 → ℝ := ![2, 1, -1, -2]
    have hu0 : ∑ x : Fin 4, u x = 0 := by
      simp [u, Fin.sum_univ_four]
    have hle := algebraicConnectivity_mul_sum_sq_le (pathGraph 4) hu0
    have husq : ∑ x : Fin 4, u x ^ 2 = 10 := by
      simp [u, Fin.sum_univ_four]
      norm_num
    have hsum_adj :
        (∑ x : Fin 4, ∑ y : Fin 4,
          if (pathGraph 4).Adj x y then (u x - u y) ^ 2 else 0) = 12 := by
      simp [Fin.sum_univ_four]
      have h01 : (pathGraph 4).Adj 0 1 := by decide
      have h02 : ¬ (pathGraph 4).Adj 0 2 := by decide
      have h03 : ¬ (pathGraph 4).Adj 0 3 := by decide
      have h10 : (pathGraph 4).Adj 1 0 := by decide
      have h12 : (pathGraph 4).Adj 1 2 := by decide
      have h13 : ¬ (pathGraph 4).Adj 1 3 := by decide
      have h20 : ¬ (pathGraph 4).Adj 2 0 := by decide
      have h21 : (pathGraph 4).Adj 2 1 := by decide
      have h23 : (pathGraph 4).Adj 2 3 := by decide
      have h30 : ¬ (pathGraph 4).Adj 3 0 := by decide
      have h31 : ¬ (pathGraph 4).Adj 3 1 := by decide
      have h32 : (pathGraph 4).Adj 3 2 := by decide
      simp [u, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]
      norm_num
    rw [husq, hsum_adj] at hle
    linarith
  exact ⟨hne, ha_lt, hv_eq, he_eq, hmin⟩

end Witnesses

end PaperLib.SimpleGraph
