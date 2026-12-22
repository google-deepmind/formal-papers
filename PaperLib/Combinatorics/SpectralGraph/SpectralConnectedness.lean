/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander

import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Spectral Connectedness and Unconditional Expander Mixing for Regular Graphs

This module proves the spectral connectedness criterion for regular finite simple graphs and the
unconditional Expander Mixing Lemma without a priori connectedness or spectral-gap assumptions:

1. **Regular graph spectral basics**: on any nonempty `d`-regular finite simple graph `G`, the
   leading real adjacency eigenvalue equals `d`
   (`SimpleGraph.IsRegularOfDegree.adjEigenvalues_zero_eq_of_regular`) and every eigenvalue
   satisfies `|G.adjEigenvalues i| ≤ d` (`SimpleGraph.IsRegularOfDegree.abs_adjEigenvalues_le`).
2. **Spectral connectedness**: if a nonempty `d`-regular graph (`0 < d`) satisfies
   `|G.adjEigenvalues i| ≤ μ` for all `i > 0` with `μ < d`, then `(d : ℝ)` has multiplicity at
   most `1` in the adjacency spectrum, so the Laplacian kernel has dimension at most `1` and `G` is
   connected (`SimpleGraph.IsRegularOfDegree.connected_of_abs_adjEigenvalues_lt`) and hence a
   `(d, μ)`-spectral expander
   (`SimpleGraph.isSpectralExpander_of_regular_of_abs_adjEigenvalues_lt`).
3. **Unconditional Expander Mixing Lemma**: for every `d`-regular finite simple graph `G` (not
   necessarily connected, and allowing `d = 0`, `μ ≥ d`, or empty `V`), if `0 ≤ μ` and
   `|G.adjEigenvalues i| ≤ μ` for all `i > 0`, then `G.toDigraph.IsSpectralExpander d μ`
   (`SimpleGraph.IsRegularOfDegree.toDigraph_isSpectralExpander`), yielding both the between-set
   mixing bound `SimpleGraph.IsRegularOfDegree.abs_card_interedges_sub_div_le` and the within-set
   bound `SimpleGraph.IsRegularOfDegree.abs_two_mul_card_edgeFinset_induce_sub_le`.
4. **Concrete witnesses**: a connected `(2, 1)`-spectral expander witness on `K₃`
   (`⊤ : SimpleGraph (Fin 3)`) via spectral connectedness, and a disconnected `1`-regular witness
   `K₂ ⊔ K₂` on `Fin 4` (`SimpleGraph.twoK2FinFour`) with `μ = 1 = d`, showing sharpness of `μ < d`
   for connectedness while unconditional expander mixing continues to hold.

## Main declarations

- **Regular spectrum basics**: `SimpleGraph.IsRegularOfDegree.adjEigenvalues_zero_eq_of_regular`,
  `SimpleGraph.IsRegularOfDegree.abs_adjEigenvalues_le`.
- **Spectral connectedness**: `SimpleGraph.IsRegularOfDegree.connected_of_abs_adjEigenvalues_lt`,
  `SimpleGraph.isSpectralExpander_of_regular_of_abs_adjEigenvalues_lt`,
  `SimpleGraph.adjEigenvalues_zero_eq_of_regular_of_lt`.
- **Unconditional Expander Mixing Lemma**: `SimpleGraph.IsRegularOfDegree.toDigraph`,
  `SimpleGraph.IsRegularOfDegree.toDigraph_isSpectralExpander`,
  `SimpleGraph.IsRegularOfDegree.abs_card_interedges_sub_div_le`,
  `SimpleGraph.IsRegularOfDegree.abs_two_mul_card_edgeFinset_induce_sub_le`.
- **Concrete witnesses**: `SimpleGraph.adjEigenvalues_top_fin_three`,
  `SimpleGraph.top_fin_three_spectral_connectedness_witness`, `SimpleGraph.twoK2FinFour`,
  `SimpleGraph.twoK2FinFour_def`, `SimpleGraph.twoK2FinFour_adj`,
  `SimpleGraph.isRegularOfDegree_twoK2FinFour`, `SimpleGraph.not_connected_twoK2FinFour`,
  `SimpleGraph.adjEigenvalues_twoK2FinFour`,
  `SimpleGraph.twoK2FinFour_unconditional_mixing_witness`.

## References

* Asaf Ferber, Bryce Frederickson, Dingjia Mao, Liana Yepremyan, Yizhe Zhu, *Regular bipartite
  decompositions of pseudorandom graphs*, arXiv:2410.12981 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Regular Graph Adjacency Spectrum Basics -/

section RegularBasics

/-- On a nonempty `d`-regular finite simple graph, the leading real adjacency eigenvalue equals
`d`. -/
theorem IsRegularOfDegree.adjEigenvalues_zero_eq_of_regular {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa [Pi.one_def] using
      G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hrad : G.adjSpectralRadius = (d : ℝ) :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, hrad]

/-- Every real adjacency eigenvalue of a `d`-regular finite simple graph has absolute value at most
`d`. -/
theorem IsRegularOfDegree.abs_adjEigenvalues_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (d : ℝ) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp i.pos
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hle := (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius (e i)
  have heig : (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues (e i) =
      G.adjEigenvalues i := by
    simp [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
  rw [heig] at hle
  change |G.adjEigenvalues i| ≤ G.adjSpectralRadius at hle
  rwa [G.adjSpectralRadius_eq_adjEigenvalues_zero, hreg.adjEigenvalues_zero_eq_of_regular] at hle

end RegularBasics

/-! ### 2. Spectral Connectedness and Spectral-Expander Equivalence -/

section SpectralConnectedness

/-- **Spectral connectedness**: if `G` is a nonempty `d`-regular finite simple graph (`0 < d`) whose
nontrivial adjacency eigenvalues satisfy `|G.adjEigenvalues i| ≤ μ` (`0 < i`) for some `μ < d`,
then `G` is connected. -/
theorem IsRegularOfDegree.connected_of_abs_adjEigenvalues_lt {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hμ : μ < (d : ℝ))
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ) :
    G.Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard2 : 2 ≤ Fintype.card V := by
    have hlt := G.degree_lt_card_verts v₀
    rw [hreg.degree_eq v₀] at hlt
    omega
  have h1_lt : G.adjEigenvalues ⟨1, hcard2⟩ < (d : ℝ) :=
    lt_of_le_of_lt ((le_abs_self _).trans (heig ⟨1, hcard2⟩ Nat.one_pos)) hμ
  have hroot_count : ((G.adjMatrix ℝ).charpoly).roots.count (d : ℝ) ≤ 1 := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.count_map]
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          (d : ℝ) = G.adjEigenvalues i) ⊆ {⟨0, Fintype.card_pos⟩} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_singleton]
      ext
      by_contra hi0
      change (i : ℕ) ≠ 0 at hi0
      have h1_le : (⟨1, hcard2⟩ : Fin (Fintype.card V)) ≤ i :=
        Fin.le_def.mpr (Nat.pos_of_ne_zero hi0)
      have hle : G.adjEigenvalues i ≤ G.adjEigenvalues ⟨1, hcard2⟩ :=
        G.adjEigenvalues_antitone h1_le
      linarith [hi.2, h1_lt]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    simpa [Finset.card_def, Finset.filter_val] using hcard
  have hfin_adj : Module.finrank ℝ (G.adjEuclideanEigenspace (d : ℝ)) ≤ 1 := by
    rw [G.finrank_adjEuclideanEigenspace_eq_count_roots]
    exact hroot_count
  have hlap_mulVec : ∀ y : V → ℝ, G.lapMatrix ℝ *ᵥ y = (d : ℝ) • y - G.adjMatrix ℝ *ᵥ y := by
    intro y
    ext v
    simp [SimpleGraph.lapMatrix, Matrix.sub_mulVec, SimpleGraph.degMatrix_mulVec_apply,
      hreg.degree_eq v]
  let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  have hker_map :
      (G.adjEuclideanEigenspace (d : ℝ)).map e.toLinearMap =
        LinearMap.ker (G.lapMatrix ℝ).mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv,
      LinearMap.mem_ker, Matrix.mulVecLin_apply, hlap_mulVec, sub_eq_zero, e]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((G.mem_adjEuclideanEigenspace_iff (d : ℝ) x).mp hx).symm
    · intro hy
      refine ⟨(WithLp.linearEquiv 2 ℝ (V → ℝ)).symm y, ?_, rfl⟩
      rw [G.mem_adjEuclideanEigenspace_iff]
      exact hy.symm
  have hfin_ker :
      Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) =
        Module.finrank ℝ (G.adjEuclideanEigenspace (d : ℝ)) := by
    rw [← hker_map]
    exact e.finrank_map_eq _
  have hcc_le : Fintype.card G.ConnectedComponent ≤ 1 := by
    rw [G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix, hfin_ker]
    exact hfin_adj
  have hcc_pos : 0 < Fintype.card G.ConnectedComponent := by
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    exact Fintype.card_pos
  have hcc_one : Nat.card G.ConnectedComponent = 1 := by
    rw [Nat.card_eq_fintype_card]
    omega
  exact SimpleGraph.card_connectedComponent_eq_one_iff.mp hcc_one

/-- Every nonempty `d`-regular finite simple graph (`0 < d`) whose nontrivial adjacency eigenvalues
satisfy `|G.adjEigenvalues i| ≤ μ` with `0 ≤ μ < d` is a `(d, μ)`-spectral expander. -/
theorem isSpectralExpander_of_regular_of_abs_adjEigenvalues_lt {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hμ : μ < (d : ℝ))
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ) :
    G.IsSpectralExpander d μ := by
  rw [isSpectralExpander_iff]
  exact ⟨hμ0, hreg, hreg.connected_of_abs_adjEigenvalues_lt hd hμ heig, heig⟩

/-- Specialization of `IsRegularOfDegree.adjEigenvalues_zero_eq_of_regular` under the
spectral-gap expander hypotheses. -/
theorem adjEigenvalues_zero_eq_of_regular_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hμ : μ < (d : ℝ))
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) :=
  (isSpectralExpander_of_regular_of_abs_adjEigenvalues_lt
    hμ0 hreg hd hμ heig).adjEigenvalues_zero_eq

end SpectralConnectedness

/-! ### 3. Unconditional Expander Mixing Lemma for Regular Graphs -/

section UnconditionalEML

/-- The bidirected digraph `G.toDigraph` of a `d`-regular finite simple graph is `d`-regular as a
directed graph. -/
theorem IsRegularOfDegree.toDigraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.toDigraph.IsRegularOfDegree d := by
  classical
  intro v
  have hout : G.toDigraph.outDegree v = G.degree v := by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [G.mem_neighborFinset]
  have hin : G.toDigraph.inDegree v = G.degree v := by
    rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [G.mem_neighborFinset, G.adj_comm]
  exact ⟨hout.trans (hreg.degree_eq v), hin.trans (hreg.degree_eq v)⟩

/-- **Unconditional directed bridge for regular graphs**: for any `d`-regular finite simple graph
`G` (without requiring connectedness, `0 < d`, `μ < d`, or `Nonempty V`), if `0 ≤ μ` and
`|G.adjEigenvalues i| ≤ μ` for all `i > 0`, then `G.toDigraph.IsSpectralExpander d μ`. -/
theorem IsRegularOfDegree.toDigraph_isSpectralExpander {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hreg : G.IsRegularOfDegree d)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ) :
    G.toDigraph.IsSpectralExpander d μ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Digraph.isSpectralExpander_iff]
    refine ⟨hμ0, hreg.toDigraph, fun x y _ _ ↦ ?_⟩
    simp
  · rcases le_or_gt (d : ℝ) μ with hdμ | hμd
    · exact hreg.toDigraph.isSpectralExpander_self.mono hdμ
    · have hd : 0 < d := Nat.cast_pos.mp (hμ0.trans_lt hμd)
      exact (isSpectralExpander_of_regular_of_abs_adjEigenvalues_lt
        hμ0 hreg hd hμd heig).toDigraph_isSpectralExpander

/-- **Unconditional Expander Mixing Lemma (between-set form)**: for every `d`-regular finite simple
graph `G` with `0 ≤ μ` and `|G.adjEigenvalues i| ≤ μ` (`0 < i`), without assuming `G.Connected` or
`μ < d`, every `U W : Finset V` satisfies
`|e_G(U, W) - (d / |V|) * |U| * |W|| ≤ μ * √(|U| * |W|)`. -/
theorem IsRegularOfDegree.abs_card_interedges_sub_div_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hreg : G.IsRegularOfDegree d)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ)
    (U W : Finset V) :
    |((Rel.interedges G.Adj U W).card : ℝ) -
        (d : ℝ) / Fintype.card V * (#U : ℝ) * (#W : ℝ)| ≤
      μ * Real.sqrt ((#U : ℝ) * (#W : ℝ)) := by
  have hcard : (Rel.interedges G.Adj U W).card = #(G.toDigraph.interedges U W) := by
    congr 1
    ext ⟨u, v⟩
    simp [Rel.mem_interedges_iff, Digraph.mem_interedges_iff]
  rw [hcard]
  simpa only [mul_assoc] using
    (hreg.toDigraph_isSpectralExpander hμ0 heig).abs_card_interedges_sub_div_le_mul_sqrt_card U W

/-- **Unconditional Expander Mixing Lemma (within-set form)**: specialization of
`IsRegularOfDegree.abs_card_interedges_sub_div_le` to `U = W`. -/
theorem IsRegularOfDegree.abs_two_mul_card_edgeFinset_induce_sub_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hreg : G.IsRegularOfDegree d)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ)
    (U : Finset V) :
    |(2 : ℝ) * #(G.induce (U : Set V)).edgeFinset -
        (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2| ≤ μ * (#U : ℝ) := by
  have hmix :=
    (hreg.toDigraph_isSpectralExpander hμ0 heig).abs_card_interedges_sub_div_le_mul_sqrt_card U U
  rw [card_interedges_self_eq_two_mul_card_edgeFinset_induce] at hmix
  have hsq : Real.sqrt ((#U : ℝ) * (#U : ℝ)) = (#U : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hsq] at hmix
  simpa only [Nat.cast_mul, Nat.cast_ofNat, sq, mul_assoc] using hmix

end UnconditionalEML

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma adjEigenvalue_mem_of_poly {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (i : Fin (Fintype.card V)) {a b : ℝ}
    (hpoly : (G.adjMatrix ℝ) ^ 2 = a • G.adjMatrix ℝ + b • (1 : Matrix V V ℝ)) :
    G.adjEigenvalues i ^ 2 = a * G.adjEigenvalues i + b := by
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v : V → ℝ := ⇑(hA.eigenvectorBasis (e i))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hzero : hA.eigenvectorBasis (e i) = 0 := by
      ext u
      exact congrFun h0 u
    exact hA.eigenvectorBasis.orthonormal.ne_zero (e i) hzero
  have heig : G.adjMatrix ℝ *ᵥ v = G.adjEigenvalues i • v := by
    simpa [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e, v] using
      hA.mulVec_eigenvectorBasis (e i)
  have hsq_vec : ((G.adjMatrix ℝ) ^ 2) *ᵥ v = (G.adjEigenvalues i ^ 2) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
  have hrhs_vec : (a • G.adjMatrix ℝ + b • (1 : Matrix V V ℝ)) *ᵥ v =
      (a * G.adjEigenvalues i + b) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, heig, Matrix.one_mulVec,
      smul_smul, add_smul]
  rw [hpoly, hrhs_vec] at hsq_vec
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hv_ne
  have hpt := congrFun hsq_vec u
  simp only [Pi.smul_apply, smul_eq_mul] at hpt
  exact mul_right_cancel₀ hu hpt.symm

/-- The ordered real adjacency eigenvalue tuple of `K₃ = (⊤ : SimpleGraph (Fin 3))` is
`(2, -1, -1)`. -/
theorem adjEigenvalues_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues = ![2, -1, -1] := by
  let G : SimpleGraph (Fin 3) := ⊤
  let c := finCongr (Fintype.card_fin 3)
  let lam : Fin 3 → ℝ := fun k ↦ G.adjEigenvalues (c.symm k)
  have hreg : G.IsRegularOfDegree 2 := by simpa using IsRegularOfDegree.top (V := Fin 3)
  have h0 : lam 0 = 2 := by
    have hc0 : c.symm 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
    simpa [lam, hc0] using hreg.adjEigenvalues_zero_eq_of_regular
  have hpoly : (G.adjMatrix ℝ) ^ 2 =
      (1 : ℝ) • G.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [G, sq, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmem : ∀ k : Fin 3, lam k = 2 ∨ lam k = -1 := fun k ↦ by
    have hq := adjEigenvalue_mem_of_poly (c.symm k) hpoly
    change lam k ^ 2 = 1 * lam k + 2 at hq
    have hfac : (lam k - 2) * (lam k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h2 | h1
    · exact Or.inl (sub_eq_zero.mp h2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  have hsum : lam 0 + lam 1 + lam 2 = 0 := by
    have hs := G.sum_adjEigenvalues_eq_zero
    rw [Fintype.sum_equiv c _ lam (fun i ↦ by simp [lam]), Fin.sum_univ_three] at hs
    exact hs
  rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2
  · linarith
  · linarith
  · linarith
  · ext i
    fin_cases i
    · change lam 0 = 2; exact h0
    · change lam 1 = -1; exact h1
    · change lam 2 = -1; exact h2

/-- Positive spectral-connectedness witness on `K₃ = (⊤ : SimpleGraph (Fin 3))` with `d = 2` and
`μ = 1 < 2`: the spectral-gap criterion establishes both `(⊤ : SimpleGraph (Fin 3)).Connected` and
`(⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 1`. -/
theorem top_fin_three_spectral_connectedness_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.IsRegularOfDegree 2 ∧
      (∀ i : Fin (Fintype.card (Fin 3)), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ 1) ∧
      G.Connected ∧ G.IsSpectralExpander 2 1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hreg : G.IsRegularOfDegree 2 := by simpa using IsRegularOfDegree.top (V := Fin 3)
  have heig : ∀ i : Fin (Fintype.card (Fin 3)), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ 1 := by
    intro i hi
    have hval : G.adjEigenvalues i = -1 := by
      rw [show G.adjEigenvalues i = (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i from rfl,
        adjEigenvalues_top_fin_three]
      fin_cases i
      · simp at hi
      · rfl
      · rfl
    rw [hval]
    norm_num
  exact ⟨hreg, heig, hreg.connected_of_abs_adjEigenvalues_lt (by omega) (by norm_num) heig,
    isSpectralExpander_of_regular_of_abs_adjEigenvalues_lt
      (by norm_num) hreg (by omega) (by norm_num) heig⟩

/-- The disconnected `1`-regular graph `K₂ ⊔ K₂` on `Fin 4`, with edges `{0, 1}` and `{2, 3}`. -/
def twoK2FinFour : SimpleGraph (Fin 4) where
  Adj i j := i / 2 = j / 2 ∧ i ≠ j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `SimpleGraph.twoK2FinFour`. -/
theorem twoK2FinFour_def :
    twoK2FinFour.Adj = fun i j : Fin 4 ↦ i / 2 = j / 2 ∧ i ≠ j :=
  rfl

/-- Adjacency characterization for `SimpleGraph.twoK2FinFour`. -/
@[simp, grind =]
theorem twoK2FinFour_adj (i j : Fin 4) :
    twoK2FinFour.Adj i j ↔ i / 2 = j / 2 ∧ i ≠ j :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.twoK2FinFour`. -/
instance instDecidableRelTwoK2FinFour : DecidableRel twoK2FinFour.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i / 2 = j / 2 ∧ i ≠ j))

/-- `SimpleGraph.twoK2FinFour` (`K₂ ⊔ K₂`) is `1`-regular. -/
theorem isRegularOfDegree_twoK2FinFour : twoK2FinFour.IsRegularOfDegree 1 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `SimpleGraph.twoK2FinFour` (`K₂ ⊔ K₂`) is not connected. -/
theorem not_connected_twoK2FinFour : ¬ twoK2FinFour.Connected := by
  intro hconn
  have hwalk : ∀ {u v : Fin 4}, twoK2FinFour.Walk u v → u / 2 = v / 2 := by
    intro u v w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact hadj.1.trans ih
  obtain ⟨w⟩ := hconn 0 2
  have heq := hwalk w
  revert heq
  decide

/-- The ordered real adjacency eigenvalue tuple of `twoK2FinFour` (`K₂ ⊔ K₂`) is `(1, 1, -1, -1)`.
-/
theorem adjEigenvalues_twoK2FinFour :
    twoK2FinFour.adjEigenvalues = ![1, 1, -1, -1] := by
  let c := finCongr (Fintype.card_fin 4)
  let lam : Fin 4 → ℝ := fun k ↦ twoK2FinFour.adjEigenvalues (c.symm k)
  have h0 : lam 0 = 1 := by
    have hc0 : c.symm 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
    simpa [lam, hc0] using isRegularOfDegree_twoK2FinFour.adjEigenvalues_zero_eq_of_regular
  have hpoly : (twoK2FinFour.adjMatrix ℝ) ^ 2 =
      (0 : ℝ) • twoK2FinFour.adjMatrix ℝ + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_four, adjMatrix_apply]
  have hmem : ∀ k : Fin 4, lam k = 1 ∨ lam k = -1 := fun k ↦ by
    have hq := adjEigenvalue_mem_of_poly (c.symm k) hpoly
    change lam k ^ 2 = 0 * lam k + 1 at hq
    have hfac : (lam k - 1) * (lam k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
  have h12 : lam 2 ≤ lam 1 :=
    twoK2FinFour.adjEigenvalues_antitone (Fin.le_def.mpr (by decide))
  have h23 : lam 3 ≤ lam 2 :=
    twoK2FinFour.adjEigenvalues_antitone (Fin.le_def.mpr (by decide))
  have hsum : lam 0 + lam 1 + lam 2 + lam 3 = 0 := by
    have hs := twoK2FinFour.sum_adjEigenvalues_eq_zero
    rw [Fintype.sum_equiv c _ lam (fun i ↦ by simp [lam]), Fin.sum_univ_four] at hs
    exact hs
  rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2 <;> rcases hmem 3 with h3 | h3
  · linarith
  · linarith
  · linarith
  · ext i
    fin_cases i
    · change lam 0 = 1; exact h0
    · change lam 1 = 1; exact h1
    · change lam 2 = -1; exact h2
    · change lam 3 = -1; exact h3
  · linarith
  · linarith
  · linarith
  · linarith

/-- Sharpness and unconditional mixing witness on `twoK2FinFour` (`K₂ ⊔ K₂`, `d = 1`, `μ = 1`):
`twoK2FinFour` is `1`-regular with `|λᵢ| ≤ 1` for all `i > 0` (and `λ₁ = 1`), yet
`¬ twoK2FinFour.Connected` (showing `μ < d` is sharp for connectedness), while both
`twoK2FinFour.toDigraph.IsSpectralExpander 1 1` and the unconditional Expander Mixing Lemma still
hold for all `U, W : Finset (Fin 4)`. -/
theorem twoK2FinFour_unconditional_mixing_witness :
    twoK2FinFour.IsRegularOfDegree 1 ∧
      (∀ i : Fin (Fintype.card (Fin 4)), 0 < (i : ℕ) → |twoK2FinFour.adjEigenvalues i| ≤ 1) ∧
      twoK2FinFour.adjEigenvalues 1 = 1 ∧
      ¬ twoK2FinFour.Connected ∧
      twoK2FinFour.toDigraph.IsSpectralExpander 1 1 ∧
      (∀ U W : Finset (Fin 4),
        |((Rel.interedges twoK2FinFour.Adj U W).card : ℝ) -
            (1 : ℝ) / Fintype.card (Fin 4) * (#U : ℝ) * (#W : ℝ)| ≤
          1 * Real.sqrt ((#U : ℝ) * (#W : ℝ))) ∧
      (∀ U : Finset (Fin 4),
        |(2 : ℝ) * #(twoK2FinFour.induce (U : Set (Fin 4))).edgeFinset -
            (1 : ℝ) / Fintype.card (Fin 4) * (#U : ℝ) ^ 2| ≤ 1 * (#U : ℝ)) := by
  have heig : ∀ i : Fin (Fintype.card (Fin 4)), 0 < (i : ℕ) →
      |twoK2FinFour.adjEigenvalues i| ≤ 1 := by
    intro i _
    rw [adjEigenvalues_twoK2FinFour]
    fin_cases i
    · change |(1 : ℝ)| ≤ 1; norm_num
    · change |(1 : ℝ)| ≤ 1; norm_num
    · change |(-1 : ℝ)| ≤ 1; norm_num
    · change |(-1 : ℝ)| ≤ 1; norm_num
  have h1 : twoK2FinFour.adjEigenvalues 1 = 1 := by
    rw [adjEigenvalues_twoK2FinFour]
    rfl
  refine ⟨isRegularOfDegree_twoK2FinFour, heig, h1, not_connected_twoK2FinFour,
    isRegularOfDegree_twoK2FinFour.toDigraph_isSpectralExpander zero_le_one heig,
    fun U W ↦ by
      simpa using isRegularOfDegree_twoK2FinFour.abs_card_interedges_sub_div_le
        zero_le_one heig U W,
    fun U ↦ by
      simpa using isRegularOfDegree_twoK2FinFour.abs_two_mul_card_edgeFinset_induce_sub_le
        zero_le_one heig U⟩

end Witnesses

end SimpleGraph
