/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Integral Cubic Graphs and the Bussemaker–Cvetković Order Theorem

This module develops reusable spectral and combinatorial infrastructure for integral finite simple
graphs (`SimpleGraph.IsIntegral`) and proves the **Bussemaker–Cvetković (1976) order theorem**:
every connected `3`-regular integral finite simple graph has order belonging to the eight-element
permissible set `SimpleGraph.bussemakerCvetkovicOrders = {4, 6, 8, 10, 12, 20, 24, 30}` (and at
most `12` when non-bipartite).

## Main declarations

- **Fourth-minus-second moment congruences and disjoint sums**:
  `SimpleGraph.IsIntegral.twelve_dvd_trace_adjMatrix_pow_four_sub_sq`,
  `SimpleGraph.IsIntegral.three_dvd_two_mul_cycleCount_four_add_sum_choose_two`,
  `SimpleGraph.IsIntegral.three_dvd_cycleCount_four_of_cubic`, `SimpleGraph.isIntegral_sum_iff`,
  `SimpleGraph.IsIntegral.sum`.
- **Canonical integral graph families**: `SimpleGraph.isIntegral_bot`, `SimpleGraph.isIntegral_top`,
  `SimpleGraph.isIntegral_hypercubeGraph`, `SimpleGraph.adjMatrix_completeBipartiteGraph_cube`,
  `SimpleGraph.isIntegral_completeBipartiteGraph_of_isSquare`,
  `SimpleGraph.isIntegral_completeBipartiteGraph_same`,
  `SimpleGraph.isRegularOfDegree_completeBipartiteGraph_same`,
  `SimpleGraph.connected_completeBipartiteGraph_same_succ`.
- **Palindrome involution and even closed walks in odd-regular graphs**:
  `SimpleGraph.odd_adjMatrix_pow_two_mul_apply_self_of_odd_regular`.
- **Bussemaker–Cvetković permissible order set and order theorem (1976)**:
  `SimpleGraph.bussemakerCvetkovicOrders`, `SimpleGraph.bussemakerCvetkovicOrders_def`,
  `SimpleGraph.mem_bussemakerCvetkovicOrders`,
  `SimpleGraph.mem_bussemakerCvetkovicOrders_iff_bounds_even_dvd`,
  `SimpleGraph.card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral`,
  `SimpleGraph.card_le_twelve_of_connected_cubic_isIntegral_of_not_isBipartite`.
- **Concrete realization and hypothesis-sharpness witnesses**:
  `SimpleGraph.connected_cubic_isIntegral_top_fin_four`,
  `SimpleGraph.connected_cubic_isIntegral_completeBipartiteGraph_three`,
  `SimpleGraph.connected_cubic_isIntegral_hypercubeGraph_three`,
  `SimpleGraph.connected_four_regular_isIntegral_hypercubeGraph_four_notMem`,
  `SimpleGraph.cubic_isIntegral_not_connected_sum_hypercubeGraph_three_notMem`,
  `SimpleGraph.connected_cubic_not_isIntegral_boxProd_top_fin_two_cycleGraph_seven`.

## References

* Qianfen Liao, Weijun Liu, Peng-Li Zhang, *Some properties of generalized Cayley graphs*,
  arXiv:2310.19370 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Fourth-Minus-Second Moment Integrality Obstruction and Disjoint Sums -/

section MomentObstructionAndSum

private lemma twelve_dvd_pow_four_sub_sq (z : ℤ) : (12 : ℤ) ∣ z ^ 4 - z ^ 2 := by
  have hdiv : z = 12 * (z / 12) + z % 12 := by omega
  set r := z % 12
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hr12 : r < 12 := Int.emod_lt_of_pos z (by omega)
  have hrew : z ^ 4 - z ^ 2 =
      12 * ((z / 12) * (1728 * (z / 12) ^ 3 + 576 * (z / 12) ^ 2 * r +
        72 * (z / 12) * r ^ 2 + 4 * r ^ 3 - 12 * (z / 12) - 2 * r)) + (r ^ 4 - r ^ 2) := by
    conv_lhs => rw [hdiv]
    ring
  rw [hrew]; refine dvd_add (dvd_mul_right 12 _) ?_; interval_cases r <;> decide

private lemma intCast_adjMatrix_pow_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    (((G.adjMatrix ℤ ^ k) u v : ℤ) : ℝ) = (G.adjMatrix ℝ ^ k) u v := by
  have hmap : (RingHom.mapMatrix (Int.castRingHom ℝ)) (G.adjMatrix ℤ) = G.adjMatrix ℝ := by
    ext x y; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  have hpow : (RingHom.mapMatrix (Int.castRingHom ℝ)) (G.adjMatrix ℤ ^ k) = G.adjMatrix ℝ ^ k := by
    rw [map_pow, hmap]
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using
    congrArg (fun M : Matrix V V ℝ ↦ M u v) hpow

private lemma intCast_trace_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (((G.adjMatrix ℤ ^ k).trace : ℤ) : ℝ) = (G.adjMatrix ℝ ^ k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum, G.intCast_adjMatrix_pow_apply k]

/-- **Fourth-minus-second moment integrality obstruction**: for every integral finite simple graph
`G`, `12` divides `(G.adjMatrix ℤ ^ 4).trace - (G.adjMatrix ℤ ^ 2).trace`. -/
theorem IsIntegral.twelve_dvd_trace_adjMatrix_pow_four_sub_sq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hInt : G.IsIntegral) :
    (12 : ℤ) ∣ ((G.adjMatrix ℤ ^ 4).trace - (G.adjMatrix ℤ ^ 2).trace) := by
  choose z hz using (G.isIntegral_iff_forall_adjEigenvalues).mp hInt
  have hreal : (((G.adjMatrix ℤ ^ 4).trace - (G.adjMatrix ℤ ^ 2).trace : ℤ) : ℝ) =
      ((∑ i : Fin (Fintype.card V), (z i ^ 4 - z i ^ 2) : ℤ) : ℝ) := by
    rw [Int.cast_sub, G.intCast_trace_adjMatrix_pow 4, G.intCast_trace_adjMatrix_pow 2,
      G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow 4,
      G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow 2, ← Finset.sum_sub_distrib, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]; push_cast; ring
  rw [Int.cast_injective hreal]
  exact Finset.dvd_sum fun i _ ↦ twelve_dvd_pow_four_sub_sq (z i)

private lemma sq_eq_add_two_mul_choose_two (c : ℕ) : c ^ 2 = c + 2 * c.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd]
  rcases c with _ | c
  · rfl
  · simp only [Nat.add_sub_cancel]; ring

private lemma card_sigma_erase {α : Type*} [DecidableEq α] (S : Finset α) :
    Fintype.card (Σ x : S, (S.erase x : Finset α)) = 2 * (#S).choose 2 := by
  rw [Fintype.card_sigma, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self #S).two_dvd]
  have hterm : ∀ x : S, Fintype.card (S.erase x : Finset α) = #S - 1 := fun x ↦ by
    rw [Fintype.card_coe, Finset.card_erase_of_mem x.property]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

private lemma card_commonNeighbors_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  rw [← Set.toFinset_card]
  congr 1; ext w; simp [mem_commonNeighbors, mem_neighborFinset]

private lemma sum_offDiag_card_commonNeighbors_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) =
      2 * ∑ w : V, (G.degree w).choose 2 := by
  have h_er : ∀ u : V,
      ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) =
        ∑ v : V, ∑ w : V, if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0 := fun u ↦ by
    have hf : Finset.univ.erase u = Finset.univ.filter (fun v : V ↦ v ≠ u) := by ext v; simp
    rw [hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvu : v = u
    · simp [hvu]
    · simp only [ne_eq, hvu, not_false_eq_true, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp [adj_comm]
  simp_rw [h_er]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hdeg : ∑ u : V, ∑ v : V, (if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0) =
      ∑ u ∈ G.neighborFinset w, #((G.neighborFinset w).erase u) := by
    have hf : G.neighborFinset w = Finset.univ.filter (fun u : V ↦ G.Adj w u) := by ext u; simp
    rw [hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hwu : G.Adj w u
    · simp only [hwu, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp
    · simp [hwu]
  rw [hdeg]
  have hconst : ∀ u ∈ G.neighborFinset w, #((G.neighborFinset w).erase u) = G.degree w - 1 :=
    fun u hu ↦ by rw [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul,
    Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]

private lemma isCycle_four_walk {V : Type*} {G : SimpleGraph V} {u x v y : V}
    (hux : G.Adj u x) (hxv : G.Adj x v) (hvy : G.Adj v y) (hyu : G.Adj y u)
    (huv : u ≠ v) (hxy : x ≠ y) :
    (Walk.cons hux (Walk.cons hxv (Walk.cons hvy (Walk.cons hyu .nil)))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp [hxv.ne, hxy, hux.ne.symm, hvy.ne, huv.symm, hyu.ne]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · exact hux.ne h1
    · exact huv h1
    · exact huv h1
    · exact hxv.ne h2
    · exact hyu.ne.symm h1
    · exact hxy h2

private lemma eight_mul_cycleCount_four_eq_two_mul_sum_choose_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * G.cycleCount 4 =
      2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := by
  let S := Σ (u : V) (v : (Finset.univ.erase u : Finset V))
    (x : (G.neighborFinset u ∩ G.neighborFinset v.val : Finset V)),
    ((G.neighborFinset u ∩ G.neighborFinset v.val).erase x.val : Finset V)
  let toWalk : S → {z : Σ u : V, {w : G.Walk u u // w.length = 4} // z.snd.val.IsCycle} :=
    fun ⟨u, ⟨v, hv⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1
      have hxv : G.Adj x v := ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).2).symm
      have hvy : G.Adj v y :=
        (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
      have hyu : G.Adj y u :=
        ((G.mem_neighborFinset u y).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1).symm
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      ⟨⟨u, ⟨Walk.cons hux (Walk.cons hxv (Walk.cons hvy (Walk.cons hyu .nil))), rfl⟩⟩,
        isCycle_four_walk hux hxv hvy hyu huv hxy⟩
  have hbij : Function.Bijective toWalk := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, ⟨v₁, hv₁⟩, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨u₂, ⟨v₂, hv₂⟩, ⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
      have hu : u₁ = u₂ := congrArg (fun z ↦ z.val.fst) heq
      subst hu
      have hw := (Sigma.ext_iff.mp (Subtype.ext_iff.mp heq)).2
      simp only [toWalk, heq_eq_eq, Subtype.ext_iff, Walk.cons.injEq] at hw
      obtain ⟨rfl, hw'⟩ := hw
      simp only [heq_eq_eq, Walk.cons.injEq] at hw'
      obtain ⟨rfl, hw''⟩ := hw'
      simp only [heq_eq_eq, Walk.cons.injEq] at hw''
      obtain ⟨rfl, _⟩ := hw''
      rfl
    · rintro ⟨⟨u, ⟨w, hlen⟩⟩, hc⟩
      rcases w with _ | ⟨hux, w₁⟩; · simp at hlen
      rcases w₁ with _ | ⟨hxv, w₂⟩; · simp at hlen
      rcases w₂ with _ | ⟨hvy, w₃⟩; · simp at hlen
      rcases w₃ with _ | ⟨hyu, w₄⟩; · simp at hlen
      rcases w₄ with _ | ⟨_, _⟩
      · have hnd := hc.support_nodup
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        refine ⟨⟨u, ⟨_, Finset.mem_erase.mpr ⟨hnd.2.1.2, Finset.mem_univ _⟩⟩,
          ⟨_, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset u _).mpr hux, (G.mem_neighborFinset _ _).mpr hxv.symm⟩⟩,
          ⟨_, Finset.mem_erase.mpr ⟨Ne.symm hnd.1.2.1, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset u _).mpr hyu.symm,
              (G.mem_neighborFinset _ _).mpr hvy⟩⟩⟩⟩, rfl⟩
      · simp at hlen
  have hcard : Nat.card S = 8 * G.cycleCount 4 := by
    rw [Nat.card_congr (Equiv.ofBijective toWalk hbij), G.card_isCycle_closedWalks_eq_two_mul 4]
  rw [← hcard, Nat.card_eq_fintype_card]
  dsimp only [S]
  rw [Fintype.card_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_sigma]
  simp_rw [card_sigma_erase, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (Finset.univ.erase u)
    (fun v ↦ (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2)

private lemma trace_adjMatrix_pow_four_eq_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ ^ 4).trace =
      8 * (G.cycleCount 4 : ℝ) + 2 * (#G.edgeFinset : ℝ) +
        4 * ∑ v : V, ((G.degree v).choose 2 : ℝ) := by
  have hpow : G.adjMatrix ℝ ^ 4 = G.adjMatrix ℝ ^ 2 * G.adjMatrix ℝ ^ 2 := by rw [← pow_add]
  have htr : (G.adjMatrix ℝ ^ 4).trace =
      ((∑ u : V, ∑ v : V, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 : ℕ) : ℝ) := by
    rw [hpow, Matrix.trace, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.adjMatrix_sq_apply u v, G.adjMatrix_sq_apply v u, card_commonNeighbors_eq_card_inter,
      card_commonNeighbors_eq_card_inter, Finset.inter_comm (G.neighborFinset v)]
    push_cast; ring
  have hsum_deg_sq : ∑ u : V, G.degree u ^ 2 =
      2 * #G.edgeFinset + 2 * ∑ v : V, (G.degree v).choose 2 := by
    simp_rw [sq_eq_add_two_mul_choose_two, Finset.sum_add_distrib, ← Finset.mul_sum,
      G.sum_degrees_eq_twice_card_edges]
  have hnat : ∑ u : V, ∑ v : V, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 =
      8 * G.cycleCount 4 + 2 * #G.edgeFinset + 4 * ∑ v : V, (G.degree v).choose 2 := by
    have hsplit : ∀ u : V, ∑ v : V, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 =
        G.degree u ^ 2 +
          ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 := fun u ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), Finset.inter_self,
        G.card_neighborFinset_eq_degree]
    have h_inner : ∀ u : V,
        ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 =
          (∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v)) +
            2 * ∑ v ∈ Finset.univ.erase u,
              (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := fun u ↦ by
      simp_rw [sq_eq_add_two_mul_choose_two, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsplit, h_inner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_deg_sq, sum_offDiag_card_commonNeighbors_eq,
      ← eight_mul_cycleCount_four_eq_two_mul_sum_choose_two]
    omega
  rw [htr, hnat]; push_cast; ring

private lemma sum_adjEigenvalues_pow_four_eq_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 4 =
      8 * (G.cycleCount 4 : ℝ) + 2 * ∑ v : V, (G.degree v : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ) := by
  have hdeg : ∑ v : V, (G.degree v : ℝ) ^ 2 =
      2 * (#G.edgeFinset : ℝ) + 2 * ∑ v : V, ((G.degree v).choose 2 : ℝ) := by
    have hnat : ∑ v : V, G.degree v ^ 2 =
        2 * #G.edgeFinset + 2 * ∑ v : V, (G.degree v).choose 2 := by
      simp_rw [sq_eq_add_two_mul_choose_two, Finset.sum_add_distrib, ← Finset.mul_sum,
        G.sum_degrees_eq_twice_card_edges]
    exact_mod_cast hnat
  rw [← G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow 4, trace_adjMatrix_pow_four_eq_local]
  linarith

/-- Combinatorial form of `SimpleGraph.IsIntegral.twelve_dvd_trace_adjMatrix_pow_four_sub_sq`: for
every integral finite simple graph `G`, `3` divides
`2 * G.cycleCount 4 + ∑ v, (G.degree v).choose 2`. -/
theorem IsIntegral.three_dvd_two_mul_cycleCount_four_add_sum_choose_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hInt : G.IsIntegral) :
    3 ∣ (2 * G.cycleCount 4 + ∑ v : V, (G.degree v).choose 2) := by
  obtain ⟨q, hq⟩ := hInt.twelve_dvd_trace_adjMatrix_pow_four_sub_sq
  have hreal : (((G.adjMatrix ℤ ^ 4).trace - (G.adjMatrix ℤ ^ 2).trace : ℤ) : ℝ) =
      ((4 * (2 * G.cycleCount 4 + ∑ v : V, (G.degree v).choose 2) : ℕ) : ℝ) := by
    rw [Int.cast_sub, G.intCast_trace_adjMatrix_pow 4, G.intCast_trace_adjMatrix_pow 2,
      trace_adjMatrix_pow_four_eq_local, G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset]
    push_cast; ring
  have hint := Int.cast_injective (hreal.trans (Int.cast_natCast _).symm)
  rw [hq] at hint
  exact ⟨q.toNat, by omega⟩

/-- In every `3`-regular integral finite simple graph `G`, the `4`-cycle count `G.cycleCount 4` is
divisible by `3`. -/
theorem IsIntegral.three_dvd_cycleCount_four_of_cubic
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 3) (hInt : G.IsIntegral) :
    3 ∣ G.cycleCount 4 := by
  have hdvd := hInt.three_dvd_two_mul_cycleCount_four_add_sum_choose_two
  have hdeg : ∀ v : V, (G.degree v).choose 2 = 3 := fun v ↦ by rw [hReg.degree_eq v]; decide
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨G.cycleCount 4 + Fintype.card V - k, by omega⟩

private lemma charpoly_adjMatrix_sum_real {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G ⊕g H).adjMatrix ℝ).charpoly = (G.adjMatrix ℝ).charpoly * (H.adjMatrix ℝ).charpoly := by
  have hblk : (G ⊕g H).adjMatrix ℝ = Matrix.fromBlocks (G.adjMatrix ℝ) 0 0 (H.adjMatrix ℝ) := by
    ext (u | w) (v | z) <;> simp [adjMatrix_apply]
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂]

/-- The disjoint sum `G ⊕g H` of two finite simple graphs is integral if and only if both `G` and
`H` are integral. -/
theorem isIntegral_sum_iff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).IsIntegral ↔ G.IsIntegral ∧ H.IsIntegral := by
  rw [isIntegral_iff, isIntegral_iff, isIntegral_iff, charpoly_adjMatrix_sum_real G H,
    Polynomial.roots_mul
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]
  simp only [Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun r hr ↦ h r (Or.inl hr), fun r hr ↦ h r (Or.inr hr)⟩,
    fun ⟨hG, hH⟩ r hr ↦ hr.elim (hG r) (hH r)⟩

/-- If `G` and `H` are integral finite simple graphs, then their disjoint sum `G ⊕g H` is
integral. -/
theorem IsIntegral.sum {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsIntegral) (hH : H.IsIntegral) :
    (G ⊕g H).IsIntegral :=
  (isIntegral_sum_iff G H).mpr ⟨hG, hH⟩

private lemma isRegularOfDegree_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [(G ⊕g H).LocallyFinite] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d) :
    (G ⊕g H).IsRegularOfDegree d := by
  rintro (v | w)
  · rw [← card_neighborSet_eq_degree, ← hG v, ← card_neighborSet_eq_degree]
    let eL : (G ⊕g H).neighborSet (.inl v) ≃ G.neighborSet v :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .inl u, hx => ⟨u, by simpa using hx⟩ | .inr _, hx => False.elim (by simp at hx)
        invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, by simpa using hu⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> [rfl; exact False.elim (by simp at hx)]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact Fintype.card_congr eL
  · rw [← card_neighborSet_eq_degree, ← hH w, ← card_neighborSet_eq_degree]
    let eR : (G ⊕g H).neighborSet (.inr w) ≃ H.neighborSet w :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .inr z, hx => ⟨z, by simpa using hx⟩ | .inl _, hx => False.elim (by simp at hx)
        invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, by simpa using hz⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> [exact False.elim (by simp at hx); rfl]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact Fintype.card_congr eR

end MomentObstructionAndSum

/-! ### 2. Canonical Integral Graph Families -/

section CanonicalIntegralFamilies

/-- The edgeless graph `⊥ : SimpleGraph V` on any finite vertex set is integral. -/
theorem isIntegral_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).IsIntegral := by
  have h0 : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext u v; simp [adjMatrix_apply]
  rw [isIntegral_iff, h0, Matrix.charpoly_zero, Polynomial.roots_X_pow]
  intro r hr; rw [Multiset.mem_nsmul, Multiset.mem_singleton] at hr; exact ⟨0, by simp [hr.2]⟩

/-- The complete graph `⊤ : SimpleGraph V` on any finite vertex set is integral (with eigenvalues
`Fintype.card V - 1` and `-1`). -/
theorem isIntegral_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).IsIntegral := by
  rw [isIntegral_iff_forall_adjEigenvalues]
  intro i
  let G : SimpleGraph V := ⊤
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e i))
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2
      (G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero (e i))
  have heig : G.adjMatrix ℝ *ᵥ v = G.adjEigenvalues i • v := by
    have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
    rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, ← G.adjEigenvalues_def] at h
  let s : ℝ := ∑ u : V, v u
  have hrow : ∀ w : V, s - v w = G.adjEigenvalues i * v w := fun w ↦ by
    have hw := congrFun heig w
    dsimp only [G] at hw
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, top_adj, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at hw
    have hsum : (∑ u : V, if w ≠ u then v u else 0) + v w = s := by
      have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ w)
      have herase : ∑ u ∈ Finset.univ.erase w, v u = ∑ u : V, if w ≠ u then v u else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext u; simp [ne_comm]) fun _ _ ↦ rfl
      linarith
    linarith
  have hsum_all : ((Fintype.card V : ℝ) - 1 - G.adjEigenvalues i) * s = 0 := by
    have hs1 : ∑ w : V, (s - v w) = ∑ w : V, G.adjEigenvalues i * v w :=
      Finset.sum_congr rfl fun w _ ↦ hrow w
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hs1
    change (Fintype.card V : ℝ) * s - s = G.adjEigenvalues i * s at hs1
    linarith
  rcases mul_eq_zero.mp hsum_all with hlam | hs0
  · exact ⟨(Fintype.card V : ℤ) - 1, by push_cast; linarith⟩
  · obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hv_ne
    have hw := hrow w₀
    rw [hs0, zero_sub] at hw
    have hlam : G.adjEigenvalues i = -1 := mul_right_cancel₀ hw₀ (by linarith)
    exact ⟨-1, by rw [hlam]; norm_num⟩

/-- Every binary hypercube graph `SimpleGraph.hypercubeGraph d` (`d : ℕ`) is integral, with
spectrum `{d - 2 * i | 0 ≤ i ≤ d} ⊆ ℤ`. -/
theorem isIntegral_hypercubeGraph (d : ℕ) : (hypercubeGraph d).IsIntegral := by
  rw [isIntegral_iff]
  intro r hr
  obtain ⟨i, -, h⟩ := (mem_roots_charpoly_hypercubeGraph_iff d r).mp hr
  exact ⟨(d : ℤ) - 2 * (i : ℤ), by push_cast; linarith⟩

private lemma adjMatrix_completeBipartiteGraph_sq_apply {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Semiring R] [DecidableRel (completeBipartiteGraph α β).Adj]
    (u v : α ⊕ β) :
    ((completeBipartiteGraph α β).adjMatrix R ^ 2) u v =
      match u, v with
      | .inl _, .inl _ => (Fintype.card β : R)
      | .inr _, .inr _ => (Fintype.card α : R)
      | .inl _, .inr _ => 0
      | .inr _, .inl _ => 0 := by
  rw [sq, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂ <;>
    simp [adjMatrix_apply, completeBipartiteGraph_adj]

/-- Over any semiring `R`, the adjacency matrix `A` of `completeBipartiteGraph α β` satisfies the
cubic identity `A ^ 3 = (Fintype.card α * Fintype.card β) • A`. -/
theorem adjMatrix_completeBipartiteGraph_cube (α β R : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Semiring R] [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).adjMatrix R ^ 3 =
      (Fintype.card α * Fintype.card β) • (completeBipartiteGraph α β).adjMatrix R := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one]
  ext u v
  change (∑ w : α ⊕ β, ((completeBipartiteGraph α β).adjMatrix R ^ 2) u w *
      (completeBipartiteGraph α β).adjMatrix R w v) =
    (Fintype.card α * Fintype.card β) • (completeBipartiteGraph α β).adjMatrix R u v
  rw [Fintype.sum_sum_type]
  simp_rw [adjMatrix_completeBipartiteGraph_sq_apply]
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂ <;>
    simp [adjMatrix_apply, completeBipartiteGraph_adj, ← Nat.cast_mul,
      mul_comm (Fintype.card α), nsmul_eq_mul]

/-- Whenever `Fintype.card α * Fintype.card β` is a square in `ℕ`, the complete bipartite graph
`completeBipartiteGraph α β` is integral. -/
theorem isIntegral_completeBipartiteGraph_of_isSquare (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableRel (completeBipartiteGraph α β).Adj]
    (hsq : IsSquare (Fintype.card α * Fintype.card β)) :
    (completeBipartiteGraph α β).IsIntegral := by
  obtain ⟨m, hm⟩ := hsq
  let G := completeBipartiteGraph α β
  rw [isIntegral_iff_forall_adjEigenvalues]
  intro i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (α ⊕ β)))
  let v : α ⊕ β → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e i))
  have hv_ne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    (G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero (e i))
  set μ : ℝ := G.adjEigenvalues i
  have heig : G.adjMatrix ℝ *ᵥ v = μ • v := by
    have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
    rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, ← G.adjEigenvalues_def] at h
  have hcube_vec : (G.adjMatrix ℝ ^ 3) *ᵥ v = (μ ^ 3) • v := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul,
      smul_smul]
    exact congrArg (· • v) (by ring)
  have hcube_mat : (G.adjMatrix ℝ ^ 3) *ᵥ v = ((m : ℝ) ^ 2 * μ) • v := by
    rw [adjMatrix_completeBipartiteGraph_cube α β ℝ, hm, ← Nat.cast_smul_eq_nsmul ℝ,
      Matrix.smul_mulVec, heig, smul_smul]
    exact congrArg (· • v) (by push_cast; ring)
  have hzero : (μ * (μ - (m : ℝ)) * (μ + (m : ℝ))) • v = 0 := by
    have hsub : (μ ^ 3 - (m : ℝ) ^ 2 * μ) • v = 0 := by
      rw [sub_smul, ← hcube_vec, ← hcube_mat, sub_self]
    rwa [show μ ^ 3 - (m : ℝ) ^ 2 * μ = μ * (μ - (m : ℝ)) * (μ + (m : ℝ)) by ring] at hsub
  rcases mul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv_ne) with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, by simp [h1]⟩
    · exact ⟨(m : ℤ), by push_cast; linarith⟩
  · exact ⟨-(m : ℤ), by push_cast; linarith⟩

/-- Every balanced complete bipartite graph `completeBipartiteGraph (Fin m) (Fin m)` (`m : ℕ`) is
integral (with eigenvalues in `{0, m, -m}`). -/
theorem isIntegral_completeBipartiteGraph_same (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin m)).IsIntegral :=
  isIntegral_completeBipartiteGraph_of_isSquare (Fin m) (Fin m) ⟨m, by simp⟩

/-- Every balanced complete bipartite graph `completeBipartiteGraph (Fin m) (Fin m)` (`m : ℕ`) is
`m`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_same (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin m)).IsRegularOfDegree m := by
  rintro (a | b)
  · rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin m) (Fin m)).neighborFinset (.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y) <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin m) (Fin m)).neighborFinset (.inr b) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y) <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For every `m : ℕ`, the nonempty balanced complete bipartite graph
`completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))` is connected. -/
theorem connected_completeBipartiteGraph_same_succ (m : ℕ) :
    (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).Connected := by
  have : Nonempty (Fin (m + 1) ⊕ Fin (m + 1)) := ⟨.inl 0⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : Fin (m + 1) ⊕ Fin (m + 1),
      (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).Reachable (.inl 0) x := by
    rintro (a | b)
    · exact (Adj.reachable (by simp [completeBipartiteGraph_adj] :
          (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).Adj (.inl 0) (.inr 0))).trans
        (Adj.reachable (by simp [completeBipartiteGraph_adj]))
    · exact Adj.reachable (by simp [completeBipartiteGraph_adj])
  exact (hreach u).symm.trans (hreach v)

end CanonicalIntegralFamilies

/-! ### 3. Palindrome Involution and Parity of Even Closed Walks in Odd-Regular Graphs -/

section OddRegularEvenClosedWalks

private lemma odd_card_iff_odd_card_fixed_of_involutive {α : Type*} [DecidableEq α]
    (f : α → α) (hf : Function.Involutive f) (S : Finset α) (hS : ∀ x ∈ S, f x ∈ S) :
    Odd #S ↔ Odd #(S.filter fun x ↦ f x = x) := by
  generalize hn : #S = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst hn
    by_cases hex : ∃ x ∈ S, f x ≠ x
    · obtain ⟨x, hxS, hfx_ne⟩ := hex
      have hfxS : f x ∈ S := hS x hxS
      let T : Finset α := (S.erase (f x)).erase x
      have hx_er : x ∈ S.erase (f x) := Finset.mem_erase.mpr ⟨hfx_ne.symm, hxS⟩
      have hcard_er : #(S.erase (f x)) + 1 = #S := Finset.card_erase_add_one hfxS
      have hcard_T : #T + 1 = #(S.erase (f x)) := Finset.card_erase_add_one hx_er
      have hT_lt : #T < #S := by omega
      have hT_inv : ∀ y ∈ T, f y ∈ T := fun y hy ↦ by
        obtain ⟨hyx, hyfx, hyS⟩ : y ≠ x ∧ y ≠ f x ∧ y ∈ S := by
          simpa only [T, Finset.mem_erase] using hy
        refine Finset.mem_erase.mpr ⟨fun hfy_x ↦ hyfx (by rw [← hf y, hfy_x]),
          Finset.mem_erase.mpr ⟨fun hfy_fx ↦ hyx (hf.injective hfy_fx), hS y hyS⟩⟩
      have hfilt_eq : (T.filter fun y ↦ f y = y) = S.filter fun y ↦ f y = y := by
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨⟨_, _, hyS⟩, hfy⟩ ↦ ⟨hyS, hfy⟩, fun ⟨hyS, hfy⟩ ↦ ⟨⟨?_, ?_, hyS⟩, hfy⟩⟩
        · rintro rfl; exact hfx_ne hfy
        · rintro rfl; exact hfx_ne (hf x ▸ hfy).symm
      have hpar : Odd #S ↔ Odd #T := by
        rw [show #S = #T + 2 by omega]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
      rw [hpar, ih #T hT_lt T hT_inv rfl, hfilt_eq]
    · push Not at hex
      rw [Finset.filter_true_of_mem fun x hx ↦ hex x hx]

private lemma walk_append_single_inj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hbc : G.Adj b c) :
    ∀ {q₁ q₂ : G.Walk a b},
      q₁.append (Walk.cons hbc Walk.nil) = q₂.append (Walk.cons hbc Walk.nil) → q₁ = q₂
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, heq => by
    have hlen := congrArg Walk.length heq
    simp only [Walk.nil_append, Walk.cons_append, Walk.length_cons, Walk.length_append,
      Walk.length_nil] at hlen; omega
  | .cons _ _, .nil, heq => by
    have hlen := congrArg Walk.length heq
    simp only [Walk.nil_append, Walk.cons_append, Walk.length_cons, Walk.length_append,
      Walk.length_nil] at hlen; omega
  | .cons h₁ _, .cons _ _, heq => by
    simp only [Walk.cons_append, Walk.cons.injEq] at heq
    obtain ⟨rfl, heq'⟩ := heq; rw [heq_eq_eq] at heq'
    exact congrArg (Walk.cons h₁) (walk_append_single_inj hbc heq')

private lemma bijective_palindromeWalk {V : Type*} (G : SimpleGraph V) :
    ∀ (k : ℕ) (u : V),
      Function.Bijective
        (fun (p : Σ x : V, {p : G.Walk u x // p.length = k}) ↦
          (⟨p.2.val.append p.2.val.reverse,
            by rw [Walk.length_append, Walk.length_reverse, p.2.property]; omega,
            by rw [Walk.reverse_append, Walk.reverse_reverse]⟩ :
            {w : G.Walk u u // w.length = 2 * k ∧ w.reverse = w}))
  | 0, u => ⟨fun ⟨_, ⟨p₁, hp₁⟩⟩ ⟨_, ⟨p₂, hp₂⟩⟩ _ ↦ by
      cases p₁ <;> cases p₂ <;> first | rfl | simp at hp₁ hp₂,
      fun ⟨w, hw, _⟩ ↦ by cases w with
      | nil => exact ⟨⟨u, ⟨.nil, rfl⟩⟩, rfl⟩ | cons _ _ => simp at hw⟩
  | k + 1, u => by
    have ih := bijective_palindromeWalk G k
    refine ⟨fun ⟨x₁, ⟨p₁, hp₁⟩⟩ ⟨x₂, ⟨p₂, hp₂⟩⟩ heq ↦ ?_, fun ⟨w, hw, hrev⟩ ↦ ?_⟩
    · cases p₁ with
      | nil => simp at hp₁
      | @cons _ v₁ _ h₁ q₁ =>
        cases p₂ with
        | nil => simp at hp₂
        | @cons _ v₂ _ h₂ q₂ =>
          have hval := congrArg Subtype.val heq
          dsimp only at hval
          simp only [Walk.reverse_cons, Walk.cons_append, Walk.cons.injEq] at hval
          obtain ⟨rfl, hval'⟩ := hval
          rw [heq_eq_eq, Walk.append_assoc, Walk.append_assoc] at hval'
          have hmid := walk_append_single_inj h₁.symm hval'
          have hsigma := (ih v₁).1 (a₁ := ⟨x₁, ⟨q₁, by simpa using hp₁⟩⟩)
            (a₂ := ⟨x₂, ⟨q₂, by simpa using hp₂⟩⟩) (Subtype.ext hmid)
          obtain ⟨rfl, hsub⟩ := Sigma.ext_iff.mp hsigma
          rw [heq_eq_eq] at hsub
          obtain rfl : q₁ = q₂ := congrArg Subtype.val hsub
          rfl
    · cases w with
      | nil => simp at hw
      | @cons _ v₁ _ h₁ w₁ =>
        have hw₁_rev_len : w₁.reverse.length = 2 * k + 1 := by
          rw [Walk.length_reverse]; simpa [Nat.mul_add] using hw
        cases hrev₁ : w₁.reverse with
        | nil => simp [hrev₁] at hw₁_rev_len
        | @cons _ v₂ _ h₂ r =>
          have hw_eq : w₁ = r.reverse.append (Walk.cons h₂.symm Walk.nil) := by
            have := congrArg Walk.reverse hrev₁
            rwa [Walk.reverse_reverse, Walk.reverse_cons] at this
          set m : G.Walk v₁ v₂ := r.reverse
          have hm_len : m.length = 2 * k := by
            rw [Walk.length_reverse]; rw [hrev₁, Walk.length_cons] at hw₁_rev_len; omega
          rw [hw_eq] at hrev
          have hrev_calc :
              (Walk.cons h₁ (m.append (Walk.cons h₂.symm Walk.nil))).reverse =
                Walk.cons h₂ (m.reverse.append (Walk.cons h₁.symm Walk.nil)) := by
            rw [Walk.reverse_cons, Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil,
              Walk.nil_append, Walk.cons_append, Walk.nil_append, Walk.cons_append]
          rw [hrev_calc] at hrev; simp only [Walk.cons.injEq] at hrev
          obtain ⟨rfl, hrev'⟩ := hrev; rw [heq_eq_eq] at hrev'
          obtain ⟨⟨x, ⟨q, hq_len⟩⟩, hq_eq⟩ :=
            (ih v₂).2 ⟨m, hm_len, walk_append_single_inj h₁.symm hrev'⟩
          have hm_eq : q.append q.reverse = m := congrArg Subtype.val hq_eq
          refine ⟨⟨x, ⟨Walk.cons h₁ q, by simp [hq_len]⟩⟩, Subtype.ext ?_⟩
          dsimp only; rw [Walk.reverse_cons, Walk.cons_append, Walk.append_assoc, hm_eq, ← hw_eq]

private lemma mulVec_adjMatrix_nat_pow_const_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hReg : G.IsRegularOfDegree d) :
    ∀ (k : ℕ), (G.adjMatrix ℕ ^ k) *ᵥ Function.const V 1 = Function.const V (d ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, mulVec_adjMatrix_nat_pow_const_one hReg k]
    ext u; rw [G.adjMatrix_mulVec_const_apply_of_regular hReg, Function.const_apply, Nat.cast_id,
      pow_succ']

/-- **Palindrome closed-walk parity lemma**: in any finite `d`-regular simple graph `G` of odd
degree `d`, the diagonal entry `(G.adjMatrix ℕ ^ (2 * k)) u u` (counting closed walks of length
`2 * k` based at `u`) is odd for every vertex `u : V` and every `k : ℕ`. -/
theorem odd_adjMatrix_pow_two_mul_apply_self_of_odd_regular
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hReg : G.IsRegularOfDegree d) (hd : Odd d) (u : V) (k : ℕ) :
    Odd ((G.adjMatrix ℕ ^ (2 * k)) u u) := by
  classical
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  let W := {w : G.Walk u u | w.length = 2 * k}
  let rev : W → W := fun ⟨w, hw⟩ ↦
    ⟨w.reverse, by change w.reverse.length = 2 * k; rw [Walk.length_reverse]; exact hw⟩
  have hrev_inv : Function.Involutive rev := fun ⟨w, _⟩ ↦ Subtype.ext w.reverse_reverse
  have hpar := odd_card_iff_odd_card_fixed_of_involutive rev hrev_inv Finset.univ
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hpar; rw [hpar]
  have hcard_fix : #(Finset.univ.filter fun x : W ↦ rev x = x) =
      Fintype.card (Σ x : V, {p : G.Walk u x // p.length = k}) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    let e₀ : {x : W // rev x = x} ≃ {w : G.Walk u u // w.length = 2 * k ∧ w.reverse = w} :=
      { toFun := fun ⟨⟨w, hw⟩, hfix⟩ ↦ ⟨w, hw, congrArg Subtype.val hfix⟩
        invFun := fun ⟨w, hw, hrev⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext hrev⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact Nat.card_congr (e₀.trans (Equiv.ofBijective _ (bijective_palindromeWalk G k u)).symm)
  rw [hcard_fix, Fintype.card_sigma]
  have hwalk_card : ∀ x : V, Fintype.card {p : G.Walk u x // p.length = k} =
      (G.adjMatrix ℕ ^ k) u x := fun x ↦ by
    rw [G.adjMatrix_pow_apply_eq_card_walk k u x, Nat.cast_id]
    exact Fintype.card_congr (Equiv.refl _)
  have hsum : ∑ x : V, (G.adjMatrix ℕ ^ k) u x = d ^ k := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (mulVec_adjMatrix_nat_pow_const_one hReg k) u
  simp_rw [hwalk_card, hsum]; exact hd.pow

end OddRegularEvenClosedWalks

/-! ### 4. Bussemaker–Cvetković Order Set and Order Theorem (1976) -/

section BussemakerCvetkovic

/-- The **Bussemaker–Cvetković permissible order set** `{4, 6, 8, 10, 12, 20, 24, 30}` of possible
vertex counts of connected `3`-regular integral finite simple graphs. -/
def bussemakerCvetkovicOrders : Finset ℕ := {4, 6, 8, 10, 12, 20, 24, 30}

/-- Definitional expansion of `SimpleGraph.bussemakerCvetkovicOrders`. -/
theorem bussemakerCvetkovicOrders_def :
    bussemakerCvetkovicOrders = {4, 6, 8, 10, 12, 20, 24, 30} := by rfl

/-- Membership characterization of `SimpleGraph.bussemakerCvetkovicOrders`. -/
@[simp, grind =]
theorem mem_bussemakerCvetkovicOrders {n : ℕ} :
    n ∈ bussemakerCvetkovicOrders ↔
      n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 20 ∨ n = 24 ∨ n = 30 := by
  simp [bussemakerCvetkovicOrders_def]

/-- Arithmetic characterization of `SimpleGraph.bussemakerCvetkovicOrders`: `n` belongs to
`{4, 6, 8, 10, 12, 20, 24, 30}` if and only if `4 ≤ n ≤ 30`, `Even n`, and `n ∣ 120`. -/
theorem mem_bussemakerCvetkovicOrders_iff_bounds_even_dvd {n : ℕ} :
    n ∈ bussemakerCvetkovicOrders ↔ 4 ≤ n ∧ n ≤ 30 ∧ Even n ∧ n ∣ 120 := by
  rw [mem_bussemakerCvetkovicOrders]
  refine ⟨?_, fun ⟨h4, h30, ⟨m, hm⟩, hdvd⟩ ↦ by interval_cases n <;> omega⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma card_bounds_and_even_of_connected_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) :
    4 ≤ Fintype.card V ∧ 2 * #G.edgeFinset = 3 * Fintype.card V ∧ Even (Fintype.card V) := by
  obtain ⟨u₀⟩ := hConn.nonempty
  have hlt : 3 < Fintype.card V := hReg.degree_eq u₀ ▸ G.degree_lt_card_verts u₀
  have h2e : 2 * #G.edgeFinset = 3 * Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp_rw [hReg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum; omega
  exact ⟨by omega, h2e, ⟨#G.edgeFinset - Fintype.card V, by omega⟩⟩

private lemma adjSpectralRadius_eq_three_of_connected_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) :
    G.adjSpectralRadius = 3 := by
  obtain ⟨u₀⟩ := hConn.nonempty
  let w : V → ℝ := Function.const V 1
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨u₀, by simp [w]⟩
  have heig : G.adjMatrix ℝ *ᵥ w = (3 : ℝ) • w := by
    ext v; simpa [w] using G.adjMatrix_mulVec_const_apply_of_regular hReg (a := (1 : ℝ)) (v := v)
  exact (hConn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun _ ↦ zero_le_one) hw_ne heig).symm

private lemma adjEuclideanEigenspace_three_eq_span_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) :
    G.adjEuclideanEigenspace 3 =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))} := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · obtain ⟨u₀⟩ := hConn.nonempty
    obtain ⟨vmax, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun v : V ↦ x v) ⟨u₀, Finset.mem_univ u₀⟩
    have heig := (G.mem_adjEuclideanEigenspace_iff 3 x).mp hx
    have hstep : ∀ {u w : V}, x u = x vmax → G.Adj u w → x w = x vmax := fun {u w} hu hadj ↦ by
      have hrow : ∑ z ∈ G.neighborFinset u, x z = 3 * x u := by
        have h := congrFun heig u; rw [Matrix.mulVec, dotProduct] at h
        simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at h
        have hfilt : (Finset.univ.filter fun z ↦ G.Adj u z) = G.neighborFinset u := by
          ext z; simp [mem_neighborFinset]
        rwa [hfilt, Pi.smul_apply, smul_eq_mul] at h
      have hsum0 : ∑ z ∈ G.neighborFinset u, (x vmax - x z) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hReg.degree_eq u, nsmul_eq_mul, hrow, hu]; ring
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        sub_nonneg.mpr (hmax z (Finset.mem_univ z))).mp hsum0 w
        ((G.mem_neighborFinset u w).mpr hadj)
      linarith
    have hwalk : ∀ {a b : V} (p : G.Walk a b), x a = x vmax → x b = x vmax := fun p ↦ by
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hstep ha hadj)
    have hconst : x = x vmax • ones := by
      ext v; obtain ⟨p⟩ := hConn vmax v; simpa [ones] using hwalk p rfl
    rw [hconst]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [G.mem_adjEuclideanEigenspace_iff]; ext v
    simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular hReg (a := (1 : ℝ)) (v := v)

private lemma spectralProj_three_and_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) :
    ((G.adjMatrix ℝ).charpoly.roots.count 3 = 1) ∧
      ∀ u w : V, G.spectralProj 3 u w = 1 / (Fintype.card V : ℝ) := by
  obtain ⟨u₀⟩ := hConn.nonempty
  have : Nonempty V := ⟨u₀⟩
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    simpa [ones] using congrArg (fun x : EuclideanSpace ℝ V ↦ x u₀) h0
  have hfin : Module.finrank ℝ (G.adjEuclideanEigenspace 3) = 1 := by
    rw [adjEuclideanEigenspace_three_eq_span_one hConn hReg, finrank_span_singleton hones_ne]
  refine ⟨(G.finrank_adjEuclideanEigenspace_eq_count_roots 3).symm.trans hfin, fun u w ↦ ?_⟩
  have hv_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := Function.ne_iff.mpr ⟨u₀, one_ne_zero⟩
  have heig : G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = (3 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext v; simpa using G.adjMatrix_mulVec_const_apply_of_regular hReg (a := (1 : ℝ)) (v := v)
  rw [G.spectralProj_apply_of_finrank_eq_one hfin hv_ne heig u w]; simp [dotProduct]

private lemma count_neg_three_of_connected_cubic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) :
    (¬ G.IsBipartite →
      (G.adjMatrix ℝ).charpoly.roots.count (-3) = 0 ∧ G.spectralProj (-3) = 0) ∧
    (G.IsBipartite → (G.adjMatrix ℝ).charpoly.roots.count (-3) = 1) := by
  have : Nonempty V := hConn.nonempty
  obtain ⟨_, hproj3⟩ := spectralProj_three_and_count hConn hReg
  have hρ := adjSpectralRadius_eq_three_of_connected_cubic hConn hReg
  refine ⟨fun hnb ↦ ?_, fun hbip ↦ ?_⟩
  · have hnotMem : (-3 : ℝ) ∉ (G.adjMatrix ℝ).charpoly.roots.toFinset := by
      rw [Multiset.mem_toFinset, G.roots_charpoly_adjMatrix_real, Multiset.mem_map]
      rintro ⟨i, -, hi⟩; linarith [hConn.neg_adjSpectralRadius_lt_adjEigenvalues hnb i]
    exact ⟨Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnotMem),
      G.spectralProj_eq_zero_of_notMem hnotMem⟩
  · have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htr : (G.spectralProj (-3)).trace = 1 := by
      rw [Matrix.trace]
      have hdiag : ∀ u : V, G.spectralProj (-3) u u = 1 / (Fintype.card V : ℝ) := fun u ↦
        (hbip.spectralProj_neg_diag 3 u).trans (hproj3 u u)
      simp_rw [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hn_ne
    rw [G.trace_spectralProj_eq_count_roots (-3)] at htr; exact_mod_cast htr

private lemma three_mul_card_le_forty_five_mul_of_connected_cubic_isIntegral
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) (hInt : G.IsIntegral) :
    3 * Fintype.card V ≤ 45 * (1 + (G.adjMatrix ℝ).charpoly.roots.count (-3)) := by
  obtain ⟨_, h2e, _⟩ := card_bounds_and_even_of_connected_cubic hConn hReg
  obtain ⟨hcount3, _⟩ := spectralProj_three_and_count hConn hReg
  have hρ := adjSpectralRadius_eq_three_of_connected_cubic hConn hReg
  choose z hz using (G.isIntegral_iff_forall_adjEigenvalues).mp hInt
  have hz_bnd : ∀ i : Fin (Fintype.card V), -3 ≤ z i ∧ z i ≤ 3 := fun i ↦ by
    have habs := G.abs_adjEigenvalues_le_adjSpectralRadius i; rw [hz i, hρ, abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have h2eR : 2 * (#G.edgeFinset : ℝ) = 3 * (Fintype.card V : ℝ) := by exact_mod_cast h2e
  have hsum2 : ∑ i : Fin (Fintype.card V), z i ^ 2 = 3 * (Fintype.card V : ℤ) := by
    have hr := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    exact Int.cast_injective (α := ℝ) (by push_cast; simp_rw [← hz]; linarith)
  have hsum4 : 15 * (Fintype.card V : ℤ) ≤ ∑ i : Fin (Fintype.card V), z i ^ 4 := by
    have hr := sum_adjEigenvalues_pow_four_eq_local G
    have hdeg_sq : ∑ v : V, (G.degree v : ℝ) ^ 2 = 9 * (Fintype.card V : ℝ) := by
      simp_rw [hReg.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hc4_nn : (0 : ℝ) ≤ 8 * (G.cycleCount 4 : ℝ) := by positivity
    have hgeR : 15 * (Fintype.card V : ℝ) ≤ ((∑ i : Fin (Fintype.card V), z i ^ 4 : ℤ) : ℝ) := by
      push_cast; simp_rw [← hz]; linarith
    exact_mod_cast hgeR
  have hpt : ∀ i : Fin (Fintype.card V), z i ^ 4 - 4 * z i ^ 2 ≤
      45 * ((if G.adjEigenvalues i = 3 then (1 : ℤ) else 0) +
        (if G.adjEigenvalues i = -3 then (1 : ℤ) else 0)) := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := hz_bnd i; rw [hz i]
    have h3 : ((z i : ℝ) = 3) ↔ z i = 3 := by exact_mod_cast Iff.rfl
    have hn3 : ((z i : ℝ) = -3) ↔ z i = -3 := by exact_mod_cast Iff.rfl
    simp only [h3, hn3]; set k := z i; interval_cases k <;> decide
  have hcount_eq : ∀ θ : ℝ,
      (∑ i : Fin (Fintype.card V), if G.adjEigenvalues i = θ then (1 : ℤ) else 0) =
        ((G.adjMatrix ℝ).charpoly.roots.count θ : ℤ) := fun θ ↦ by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.count_map]
    simp only [Finset.sum_boole, Finset.card_def, Finset.filter_val]
    exact congrArg Nat.cast (congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm))
  have hcomb : 3 * (Fintype.card V : ℤ) ≤
      45 * (((G.adjMatrix ℝ).charpoly.roots.count 3 : ℤ) +
        ((G.adjMatrix ℝ).charpoly.roots.count (-3) : ℤ)) := by
    calc 3 * (Fintype.card V : ℤ)
        ≤ ∑ i : Fin (Fintype.card V), z i ^ 4 - 4 * ∑ i : Fin (Fintype.card V), z i ^ 2 := by
          linarith
      _ = ∑ i : Fin (Fintype.card V), (z i ^ 4 - 4 * z i ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin (Fintype.card V), 45 * ((if G.adjEigenvalues i = 3 then (1 : ℤ) else 0) +
            (if G.adjEigenvalues i = -3 then (1 : ℤ) else 0)) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 45 * (((G.adjMatrix ℝ).charpoly.roots.count 3 : ℤ) +
            ((G.adjMatrix ℝ).charpoly.roots.count (-3) : ℤ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hcount_eq 3, hcount_eq (-3)]
  rw [hcount3] at hcomb; exact_mod_cast hcomb

private lemma aeval_eq_eval_three_neg_three_of_connected_cubic_isIntegral
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) (hInt : G.IsIntegral)
    {p : ℝ[X]} (hp : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → p.eval (k : ℝ) = 0) :
    Polynomial.aeval (G.adjMatrix ℝ) p =
      p.eval 3 • G.spectralProj 3 + p.eval (-3) • G.spectralProj (-3) := by
  have hρ := adjSpectralRadius_eq_three_of_connected_cubic hConn hReg
  let S : Finset ℝ := (G.adjMatrix ℝ).charpoly.roots.toFinset
  let T : Finset ℝ := {3, -3}
  have hvanish_S : ∀ θ ∈ S, θ ∉ T → p.eval θ • G.spectralProj θ = 0 := fun θ hθS hθT ↦ by
    have hθ_roots : θ ∈ (G.adjMatrix ℝ).charpoly.roots := Multiset.mem_toFinset.mp hθS
    obtain ⟨z, rfl⟩ := (G.isIntegral_iff.mp hInt) θ hθ_roots
    rw [G.roots_charpoly_adjMatrix_real, Multiset.mem_map] at hθ_roots
    obtain ⟨i, -, hi⟩ := hθ_roots
    have habs := G.abs_adjEigenvalues_le_adjSpectralRadius i; rw [hi, hρ, abs_le] at habs
    have hlo : -3 ≤ z := by exact_mod_cast habs.1
    have hhi : z ≤ 3 := by exact_mod_cast habs.2
    have hz3 : z ≠ 3 := fun h ↦ hθT (by simp [T, h])
    have hzn3 : z ≠ -3 := fun h ↦ hθT (by simp [T, h])
    rw [hp z (by omega) (by omega), zero_smul]
  have hvanish_T : ∀ θ ∈ T, θ ∉ S → p.eval θ • G.spectralProj θ = 0 := fun θ _ hθS ↦ by
    rw [G.spectralProj_eq_zero_of_notMem hθS, smul_zero]
  rw [G.aeval_eq_sum_eval_smul_spectralProj p]
  have hsub1 : ∑ θ ∈ S, p.eval θ • G.spectralProj θ = ∑ θ ∈ S ∪ T, p.eval θ • G.spectralProj θ :=
    Finset.sum_subset Finset.subset_union_left fun θ hθUT hθS ↦
      hvanish_T θ ((Finset.mem_union.mp hθUT).resolve_left hθS) hθS
  have hsub2 : ∑ θ ∈ T, p.eval θ • G.spectralProj θ = ∑ θ ∈ S ∪ T, p.eval θ • G.spectralProj θ :=
    Finset.sum_subset Finset.subset_union_right fun θ hθUT hθT ↦
      hvanish_S θ ((Finset.mem_union.mp hθUT).resolve_right hθT) hθT
  rw [hsub1, ← hsub2, Finset.sum_pair (by norm_num : (3 : ℝ) ≠ -3)]

private lemma card_dvd_one_twenty_of_connected_cubic_isIntegral
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) (hInt : G.IsIntegral) :
    Fintype.card V ∣ 120 := by
  obtain ⟨u₀⟩ := hConn.nonempty
  obtain ⟨h4, _, _⟩ := card_bounds_and_even_of_connected_cubic hConn hReg
  obtain ⟨_, hproj3⟩ := spectralProj_three_and_count hConn hReg
  obtain ⟨hneg3_nb, _⟩ := count_neg_three_of_connected_cubic hConn hReg
  set n : ℕ := Fintype.card V
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Q : ℝ[X] := Polynomial.X ^ 5 - Polynomial.C 5 * Polynomial.X ^ 3 +
    Polynomial.C 4 * Polynomial.X
  have hQ_van : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → Q.eval (k : ℝ) = 0 := fun k hlo hhi ↦ by
    interval_cases k <;> simp [Q] <;> norm_num
  have hQ3 : Q.eval 3 = 120 := by simp [Q]; norm_num
  have hQn3 : Q.eval (-3) = -120 := by simp [Q]; norm_num
  have hQ_aeval := aeval_eq_eval_three_neg_three_of_connected_cubic_isIntegral hConn hReg hInt
    hQ_van
  rw [hQ3, hQn3] at hQ_aeval
  let qInt : V → V → ℤ := fun u w ↦
    (G.adjMatrix ℤ ^ 5) u w - 5 * (G.adjMatrix ℤ ^ 3) u w + 4 * (G.adjMatrix ℤ) u w
  have hqInt_eq : ∀ u w : V,
      (qInt u w : ℝ) = 120 * G.spectralProj 3 u w - 120 * G.spectralProj (-3) u w := fun u w ↦ by
    have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u w) hQ_aeval
    simp only [Q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hentry
    have h5 := G.intCast_adjMatrix_pow_apply 5 u w
    have h3 := G.intCast_adjMatrix_pow_apply 3 u w
    have h1 := G.intCast_adjMatrix_pow_apply 1 u w; simp only [pow_one] at h1
    have hcast : (qInt u w : ℝ) =
        (G.adjMatrix ℝ ^ 5) u w - 5 * (G.adjMatrix ℝ ^ 3) u w + 4 * (G.adjMatrix ℝ) u w := by
      dsimp only [qInt]; push_cast; linarith
    linarith
  by_cases hBip : G.IsBipartite
  · obtain ⟨c₀⟩ := hBip
    let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₀
    have hdeg_pos : 0 < #(G.neighborFinset u₀) := by
      rw [G.card_neighborFinset_eq_degree, hReg.degree_eq u₀]; decide
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdeg_pos
    have hcol_ne : c u₀ ≠ c w₀ := c.valid ((G.mem_neighborFinset u₀ w₀).mp hw₀)
    have hproj_neg3_edge : G.spectralProj (-3) u₀ w₀ = -(1 / (n : ℝ)) := by
      rw [c.spectralProj_neg_apply 3 u₀ w₀, hproj3 u₀ w₀]; simp [hcol_ne]
    have h240_R : ((n : ℤ) * qInt u₀ w₀ : ℝ) = 240 := by
      have hq := hqInt_eq u₀ w₀; rw [hproj3 u₀ w₀, hproj_neg3_edge] at hq
      push_cast; rw [hq]; field_simp [hnR]; ring
    have hdvd240 : n ∣ 240 :=
      Int.natCast_dvd_natCast.mp ⟨qInt u₀ w₀, (by exact_mod_cast h240_R : _ = (240 : ℤ)).symm⟩
    let P : ℝ[X] := Polynomial.X ^ 6 - Polynomial.C 5 * Polynomial.X ^ 4 +
      Polynomial.C 4 * Polynomial.X ^ 2
    have hP_van : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → P.eval (k : ℝ) = 0 := fun k hlo hhi ↦ by
      interval_cases k <;> simp [P] <;> norm_num
    have hP_aeval := aeval_eq_eval_three_neg_three_of_connected_cubic_isIntegral hConn hReg hInt
      hP_van
    rw [show P.eval 3 = 360 by simp [P]; norm_num,
      show P.eval (-3) = 360 by simp [P]; norm_num] at hP_aeval
    let pInt : ℤ :=
      (G.adjMatrix ℤ ^ 6) u₀ u₀ - 5 * (G.adjMatrix ℤ ^ 4) u₀ u₀ + 4 * (G.adjMatrix ℤ ^ 2) u₀ u₀
    have hpInt_eq :
        (pInt : ℝ) = 360 * G.spectralProj 3 u₀ u₀ + 360 * G.spectralProj (-3) u₀ u₀ := by
      have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u₀ u₀) hP_aeval
      simp only [P, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hentry
      have h6 := G.intCast_adjMatrix_pow_apply 6 u₀ u₀
      have h4' := G.intCast_adjMatrix_pow_apply 4 u₀ u₀
      have h2 := G.intCast_adjMatrix_pow_apply 2 u₀ u₀
      have hcast : (pInt : ℝ) =
          (G.adjMatrix ℝ ^ 6) u₀ u₀ - 5 * (G.adjMatrix ℝ ^ 4) u₀ u₀ +
            4 * (G.adjMatrix ℝ ^ 2) u₀ u₀ := by dsimp only [pInt]; push_cast; linarith
      linarith
    have h720_R : ((n : ℤ) * pInt : ℝ) = 720 := by
      rw [hproj3 u₀ u₀, c.spectralProj_neg_diag 3 u₀, hproj3 u₀ u₀] at hpInt_eq
      push_cast; rw [hpInt_eq]; field_simp [hnR]; ring
    have h720_Z : (n : ℤ) * pInt = 720 := by exact_mod_cast h720_R
    have hnat_int_pow : ∀ m : ℕ, (G.adjMatrix ℤ ^ m) u₀ u₀ = ((G.adjMatrix ℕ ^ m) u₀ u₀ : ℤ) :=
      fun m ↦ by
        have hmap : (RingHom.mapMatrix (Nat.castRingHom ℤ)) (G.adjMatrix ℕ) = G.adjMatrix ℤ := by
          ext x y; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, adjMatrix_apply]
          split_ifs <;> simp
        have hpow : (RingHom.mapMatrix (Nat.castRingHom ℤ)) (G.adjMatrix ℕ ^ m) =
            G.adjMatrix ℤ ^ m := by rw [map_pow, hmap]
        simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Nat.coe_castRingHom] using
          (congrArg (fun M : Matrix V V ℤ ↦ M u₀ u₀) hpow).symm
    obtain ⟨k₆, hk₆⟩ := odd_adjMatrix_pow_two_mul_apply_self_of_odd_regular hReg (by decide) u₀ 3
    obtain ⟨k₄, hk₄⟩ := odd_adjMatrix_pow_two_mul_apply_self_of_odd_regular hReg (by decide) u₀ 2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, pInt = 2 * m := by
      dsimp only [pInt]
      rw [hnat_int_pow 6, hnat_int_pow 4, show (6 : ℕ) = 2 * 3 from rfl,
        show (4 : ℕ) = 2 * 2 from rfl, hk₆, hk₄]
      exact ⟨(k₆ : ℤ) - 5 * (k₄ : ℤ) - 2 + 2 * (G.adjMatrix ℤ ^ 2) u₀ u₀, by push_cast; ring⟩
    rw [hm] at h720_Z
    have h360_Z : (n : ℤ) * m = 360 := by
      have : 2 * ((n : ℤ) * m) = 720 := by linarith
      linarith
    have hdvd360 : n ∣ 360 := Int.natCast_dvd_natCast.mp ⟨m, h360_Z.symm⟩
    simpa using Nat.dvd_gcd hdvd240 hdvd360
  · have hproj_neg3_zero : G.spectralProj (-3) = 0 := (hneg3_nb hBip).2
    have h120_R : ((n : ℤ) * qInt u₀ u₀ : ℝ) = 120 := by
      have hq := hqInt_eq u₀ u₀; rw [hproj3 u₀ u₀, hproj_neg3_zero, Matrix.zero_apply] at hq
      push_cast; rw [hq]; field_simp [hnR]; ring
    exact Int.natCast_dvd_natCast.mp ⟨qInt u₀ u₀, (by exact_mod_cast h120_R : _ = (120 : ℤ)).symm⟩

/-- **Bussemaker–Cvetković order theorem (1976)**: every connected `3`-regular integral finite
simple graph has vertex count belonging to
`SimpleGraph.bussemakerCvetkovicOrders = {4, 6, 8, 10, 12, 20, 24, 30}`. -/
theorem card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) (hInt : G.IsIntegral) :
    Fintype.card V ∈ bussemakerCvetkovicOrders := by
  obtain ⟨h4, _, heven⟩ := card_bounds_and_even_of_connected_cubic hConn hReg
  obtain ⟨hnb, hbip⟩ := count_neg_three_of_connected_cubic hConn hReg
  have hcount_le : (G.adjMatrix ℝ).charpoly.roots.count (-3) ≤ 1 := by
    by_cases hb : G.IsBipartite
    · exact (hbip hb).le
    · have := (hnb hb).1; omega
  have h3n := three_mul_card_le_forty_five_mul_of_connected_cubic_isIntegral hConn hReg hInt
  have h30 : Fintype.card V ≤ 30 := by omega
  have hdvd := card_dvd_one_twenty_of_connected_cubic_isIntegral hConn hReg hInt
  exact mem_bussemakerCvetkovicOrders_iff_bounds_even_dvd.mpr ⟨h4, h30, heven, hdvd⟩

/-- Non-bipartite refinement of the Bussemaker–Cvetković order theorem: every connected
non-bipartite `3`-regular integral finite simple graph has at most `12` vertices (so its order
belongs to `{4, 6, 8, 10, 12}`). -/
theorem card_le_twelve_of_connected_cubic_isIntegral_of_not_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 3) (hInt : G.IsIntegral)
    (hnb : ¬ G.IsBipartite) :
    Fintype.card V ≤ 12 := by
  have hmem := mem_bussemakerCvetkovicOrders.mp
    (card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral hConn hReg hInt)
  have h0 : (G.adjMatrix ℝ).charpoly.roots.count (-3) = 0 :=
    (count_neg_three_of_connected_cubic hConn hReg).1 hnb |>.1
  have h3n := three_mul_card_le_forty_five_mul_of_connected_cubic_isIntegral hConn hReg hInt
  rw [h0] at h3n
  omega

end BussemakerCvetkovic

/-! ### 5. Concrete Benchmarks and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive realization witness of order `4 ∈ bussemakerCvetkovicOrders`: the complete graph `K₄`
(`⊤ : SimpleGraph (Fin 4)`) is connected, `3`-regular, and integral of order `4`. -/
theorem connected_cubic_isIntegral_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧ (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsIntegral ∧ Fintype.card (Fin 4) ∈ bussemakerCvetkovicOrders :=
  ⟨connected_top, IsRegularOfDegree.top, isIntegral_top, by decide⟩

/-- Positive realization witness of order `6 ∈ bussemakerCvetkovicOrders`: the complete bipartite
graph `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) is connected, `3`-regular, and integral of
order `6`. -/
theorem connected_cubic_isIntegral_completeBipartiteGraph_three :
    let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
      fun u v => completeBipartiteGraph_adj (Fin 3) (Fin 3) u v ▸ inferInstance
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsIntegral ∧
      Fintype.card (Fin 3 ⊕ Fin 3) ∈ bussemakerCvetkovicOrders :=
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
    fun u v => completeBipartiteGraph_adj (Fin 3) (Fin 3) u v ▸ inferInstance
  ⟨connected_completeBipartiteGraph_same_succ 2,
    isRegularOfDegree_completeBipartiteGraph_same 3,
    isIntegral_completeBipartiteGraph_same 3, by decide⟩

/-- Positive realization witness of order `8 ∈ bussemakerCvetkovicOrders`: the `3`-cube
`hypercubeGraph 3` is connected, `3`-regular, and integral of order `8`. -/
theorem connected_cubic_isIntegral_hypercubeGraph_three :
    (hypercubeGraph 3).Connected ∧ (hypercubeGraph 3).IsRegularOfDegree 3 ∧
      (hypercubeGraph 3).IsIntegral ∧ Fintype.card (Fin 3 → Bool) ∈ bussemakerCvetkovicOrders :=
  ⟨connected_hypercubeGraph 3, isRegularOfDegree_hypercubeGraph 3,
    isIntegral_hypercubeGraph 3, by decide⟩

/-- Sharpness of `3`-regularity in
`SimpleGraph.card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral`: the `4`-cube
`hypercubeGraph 4` is connected, `4`-regular, and integral, with vertex count `16` outside
`bussemakerCvetkovicOrders`. -/
theorem connected_four_regular_isIntegral_hypercubeGraph_four_notMem :
    (hypercubeGraph 4).Connected ∧ (hypercubeGraph 4).IsRegularOfDegree 4 ∧
      (hypercubeGraph 4).IsIntegral ∧ Fintype.card (Fin 4 → Bool) = 16 ∧
      Fintype.card (Fin 4 → Bool) ∉ bussemakerCvetkovicOrders := by
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by simp
  exact ⟨connected_hypercubeGraph 4, isRegularOfDegree_hypercubeGraph 4,
    isIntegral_hypercubeGraph 4, hcard, by rw [hcard]; decide⟩

/-- Sharpness of connectedness in
`SimpleGraph.card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral`: the disjoint union
`hypercubeGraph 3 ⊕g hypercubeGraph 3` is `3`-regular and integral on `16` vertices outside
`bussemakerCvetkovicOrders`, while failing connectedness. -/
theorem cubic_isIntegral_not_connected_sum_hypercubeGraph_three_notMem :
    ¬ (hypercubeGraph 3 ⊕g hypercubeGraph 3).Connected ∧
      (hypercubeGraph 3 ⊕g hypercubeGraph 3).IsRegularOfDegree 3 ∧
      (hypercubeGraph 3 ⊕g hypercubeGraph 3).IsIntegral ∧
      Fintype.card ((Fin 3 → Bool) ⊕ (Fin 3 → Bool)) = 16 ∧
      Fintype.card ((Fin 3 → Bool) ⊕ (Fin 3 → Bool)) ∉ bussemakerCvetkovicOrders := by
  have hcard : Fintype.card ((Fin 3 → Bool) ⊕ (Fin 3 → Bool)) = 16 := by simp
  exact ⟨not_connected_sum,
    isRegularOfDegree_sum (isRegularOfDegree_hypercubeGraph 3) (isRegularOfDegree_hypercubeGraph 3),
    (isIntegral_hypercubeGraph 3).sum (isIntegral_hypercubeGraph 3),
    hcard, by rw [hcard]; decide⟩

/-- Sharpness of integrality in
`SimpleGraph.card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral`: the `7`-prism
`(⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7` is connected and `3`-regular on `14` vertices outside
`bussemakerCvetkovicOrders`, and is therefore not integral. -/
theorem connected_cubic_not_isIntegral_boxProd_top_fin_two_cycleGraph_seven :
    ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7).Connected ∧
      ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7).IsRegularOfDegree 3 ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7).IsIntegral ∧
      Fintype.card (Fin 2 × Fin 7) = 14 ∧
      Fintype.card (Fin 2 × Fin 7) ∉ bussemakerCvetkovicOrders := by
  have hConnC7 : (cycleGraph 7).Connected := by
    rw [show (7 : ℕ) = 6 + 1 from rfl]; exact connected_cycleGraph_add_one
  have hConn : ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7).Connected :=
    connected_top.boxProd hConnC7
  have hdeg_all : ∀ (x : Fin 2 × Fin 7)
      (inst : Fintype (((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7).neighborSet x)),
      @degree _ ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 7) x inst = 3 := fun x inst ↦ by
    have h1 := @degree_boxProd _ _ (⊤ : SimpleGraph (Fin 2)) (cycleGraph 7) x _ _ inst
    rwa [IsRegularOfDegree.top x.1, isRegularOfDegree_cycleGraph (by decide : 3 ≤ 7) x.2] at h1
  have hCard : Fintype.card (Fin 2 × Fin 7) = 14 := by simp
  have hNotMem : Fintype.card (Fin 2 × Fin 7) ∉ bussemakerCvetkovicOrders := by rw [hCard]; decide
  exact ⟨hConn, fun x ↦ hdeg_all x _, fun hInt ↦ hNotMem
    (card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral hConn (fun x ↦ hdeg_all x _)
      hInt), hCard, hNotMem⟩

end Witnesses

end SimpleGraph
