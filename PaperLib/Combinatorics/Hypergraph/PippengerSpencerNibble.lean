/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.RodlNibbleMeasure

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Second-Moment Concentration and Two-Sided Per-Edge Inclusion Probabilities for the Rödl Nibble

This module proves `PaperLib.Combinatorics.Hypergraph.exists_rodlNibble_edge_prob_bounds`,
establishing uniform two-sided per-edge inclusion probability bounds for the multi-round Rödl nibble
matching `rodlNibbleMatching H T ω` on `(1 ± δ) D`-nearly-regular `t`-uniform hypergraphs (`t ≥ 2`)
with distinct-vertex pair codegrees at most `δ D`.

1. **Second-moment Chebyshev concentration of surviving degrees**:
   using `codegree {x, y} ≤ δ D`, each active hyperedge blocks at most `t δ D` active hyperedges
   incident to `x`, bounding the blocker-intersection sum by `4 t^2 δ D^3` and propagating active
   degree concentration across all `T` rounds via Chebyshev's and Markov's inequalities.
2. **Edge-survival recursion and disjoint round summation**:
   tracking `nibbleExpect q_seq r (e ⊆ nibbleActiveVerts H r ω)` within `O(r ξ_step)` of
   `exp (-r t η)` and summing the disjoint single-round matching events over `0 ≤ r < T` yields
   `(rodlNibbleMeasure H T q_seq).real {ω | e ∈ rodlNibbleMatching H T ω}` in
   `[(1 - α) / D, (1 + α) / D]`.

## Main results

* `PaperLib.Combinatorics.Hypergraph.exists_rodlNibble_edge_prob_bounds`: two-sided per-edge
  inclusion probability bounds `[(1 - α) / D, (1 + α) / D]` for the multi-round Rödl nibble on
  nearly-regular `t`-uniform hypergraphs (`t ≥ 2`) with small pair codegrees.

## References

* V. Rödl, *On a packing and covering problem*, European J. Combin. **6** (1985), 69–78.
* N. Pippenger and J. Spencer, *Asymptotic behavior of the chromatic index for hypergraphs*,
  J. Combin. Theory Ser. A **51** (1989), 24–42.
* Yeow Meng Chee, *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal
  and Constant-Weight Codes*, arXiv:2610.10973 (2026) (source licensed under CC BY 4.0).

## Tags

hypergraph, Rödl nibble, second moment, Chebyshev inequality, matching probability, codegree
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped ENNReal

namespace PaperLib.Combinatorics.Hypergraph

section EdgeProbBounds

variable {t : ℕ} {V : Type*} [DecidableEq V]

private lemma sum_inter_blockerSet_le {H : UniformHypergraph t V} {D δ : ℝ}
    (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    (X : Finset V) (x : V) :
    ∑ e₁ ∈ nibbleIncAct H X x, ∑ e₂ ∈ nibbleIncAct H X x,
      (#(nibbleBlockerSet H X x e₁ ∩ nibbleBlockerSet H X x e₂) : ℝ) ≤
        4 * (t : ℝ) ^ 2 * δ * D ^ 3 := by
  let E_x := nibbleIncAct H X x
  let c (f : Finset V) : ℝ := (#(E_x.filter fun e ↦ ¬ Disjoint (e.erase x) f) : ℝ)
  have hswap : ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x,
      (#(nibbleBlockerSet H X x e₁ ∩ nibbleBlockerSet H X x e₂) : ℝ) =
      ∑ f ∈ nibbleActEdges H X, c f ^ 2 := by
    have hterm : ∀ (e₁ e₂ : Finset V),
        (#(nibbleBlockerSet H X x e₁ ∩ nibbleBlockerSet H X x e₂) : ℝ) =
        ∑ f ∈ nibbleActEdges H X, nibbleInd (¬ Disjoint (e₁.erase x) f) *
          nibbleInd (¬ Disjoint (e₂.erase x) f) := fun e₁ e₂ ↦ by
      have hfilter : nibbleBlockerSet H X x e₁ ∩ nibbleBlockerSet H X x e₂ =
          (nibbleActEdges H X).filter fun f ↦
            ¬ Disjoint (e₁.erase x) f ∧ ¬ Disjoint (e₂.erase x) f := by
        ext f
        simp [nibbleBlockerSet_def, and_assoc, and_left_comm]
      rw [hfilter, card_filter_eq_sum_nibbleInd]
      exact Finset.sum_congr rfl fun _ _ ↦ nibbleInd_and _ _
    simp_rw [hterm]
    have hinner : ∀ e₁ : Finset V, (∑ e₂ ∈ E_x, ∑ f ∈ nibbleActEdges H X,
        nibbleInd (¬ Disjoint (e₁.erase x) f) * nibbleInd (¬ Disjoint (e₂.erase x) f)) =
      ∑ f ∈ nibbleActEdges H X, ∑ e₂ ∈ E_x,
        nibbleInd (¬ Disjoint (e₁.erase x) f) * nibbleInd (¬ Disjoint (e₂.erase x) f) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq, c, card_filter_eq_sum_nibbleInd]
  have hc_max : ∀ f ∈ nibbleActEdges H X, c f ≤ (t : ℝ) * δ * D := fun f hf ↦ by
    have hfH : f ∈ H.edges := (Finset.mem_filter.mp hf).1
    have hsub : (E_x.filter fun e ↦ ¬ Disjoint (e.erase x) f) ⊆
        (f.erase x).biUnion fun y ↦ H.edges.filter ({x, y} ⊆ ·) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heEx, hnd⟩
      have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp heEx).1).1
      rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hye, hyf⟩
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hye).1, hyf⟩,
        Finset.mem_filter.mpr ⟨heH, fun z hz ↦ ?_⟩⟩
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact (Finset.mem_filter.mp heEx).2
      · exact Finset.mem_singleton.mp hzy ▸ (Finset.mem_erase.mp hye).2
    have hnat : #(E_x.filter fun e ↦ ¬ Disjoint (e.erase x) f) ≤
        ∑ y ∈ f.erase x, H.codegree {x, y} := by
      simpa only [← codegree_def] using (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hreal : c f ≤ ∑ y ∈ f.erase x, (H.codegree {x, y} : ℝ) := by
      dsimp only [c]
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hcard_er : (#(f.erase x) : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (Finset.card_erase_le (s := f) (a := x)).trans_eq (H.edge_card f hfH)
    have hsum_le := hreal.trans (Finset.sum_le_sum fun y hy ↦
      hcod x y (Finset.ne_of_mem_erase hy).symm)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    nlinarith [mul_le_mul_of_nonneg_right hcard_er (show 0 ≤ δ * D by positivity)]
  have hc_sum : ∑ f ∈ nibbleActEdges H X, c f ≤ 4 * (t : ℝ) * D ^ 2 := by
    have hswap1 : ∑ f ∈ nibbleActEdges H X, c f =
        ∑ e ∈ E_x, (#(nibbleBlockerSet H X x e) : ℝ) := by
      simp_rw [c, nibbleBlockerSet_def, card_filter_eq_sum_nibbleInd]
      exact Finset.sum_comm
    have hEx_le : (#E_x : ℝ) ≤ 2 * D := by
      have hsub : E_x ⊆ H.incEdges x := fun e he ↦ mem_incEdges_iff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
      exact (show (#E_x : ℝ) ≤ (H.degree x : ℝ) by
        rw [degree_def]; exact_mod_cast Finset.card_le_card hsub).trans
        (degree_le_two_D hD hδ1 hdeg x)
    rw [hswap1]
    have hb_sum : ∑ e ∈ E_x, (#(nibbleBlockerSet H X x e) : ℝ) ≤
        (#E_x : ℝ) * (2 * (t : ℝ) * D) := by
      refine (Finset.sum_le_sum fun e he ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hsub_b : nibbleBlockerSet H X x e ⊆ e.biUnion H.incEdges := fun f hf ↦ by
        have hfH : f ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
        rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2 with ⟨y, hye, hyf⟩
        exact Finset.mem_biUnion.mpr
          ⟨y, Finset.mem_of_mem_erase hye, mem_incEdges_iff.mpr ⟨hfH, hyf⟩⟩
      exact (show (#(nibbleBlockerSet H X x e) : ℝ) ≤ (#(e.biUnion H.incEdges) : ℝ) by
        exact_mod_cast Finset.card_le_card hsub_b).trans
        (card_biUnion_incEdges_le hD hδ1 hdeg heH)
    nlinarith [mul_le_mul_of_nonneg_right hEx_le (show 0 ≤ 2 * (t : ℝ) * D by positivity)]
  rw [hswap]
  have hsq_le : ∑ f ∈ nibbleActEdges H X, c f ^ 2 ≤
      ((t : ℝ) * δ * D) * ∑ f ∈ nibbleActEdges H X, c f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hc_max f hf) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hc_sum (show 0 ≤ (t : ℝ) * δ * D by positivity)]

private lemma roundExpect_survDeg_sub_sq {H : UniformHypergraph t V} (X : Finset V) (x : V)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    roundExpect q (fun σ ↦ (nibbleSurvDeg H X x σ - nibbleSurvMean H X x q) ^ 2) ≤
      q * ∑ e₁ ∈ nibbleIncAct H X x, ∑ e₂ ∈ nibbleIncAct H X x,
        (#(nibbleBlockerSet H X x e₁ ∩ nibbleBlockerSet H X x e₂) : ℝ) := by
  let E_x := nibbleIncAct H X x
  let B := nibbleBlockerSet H X x
  let μ := nibbleSurvMean H X x q
  have hexp_sq : roundExpect q (fun σ ↦ (nibbleSurvDeg H X x σ - μ) ^ 2) =
      roundExpect q (fun σ ↦ nibbleSurvDeg H X x σ ^ 2) - μ ^ 2 := by
    have hsplit : (fun σ ↦ (nibbleSurvDeg H X x σ - μ) ^ 2) =
        fun σ ↦ (nibbleSurvDeg H X x σ ^ 2 + (-2 * μ) * nibbleSurvDeg H X x σ) + μ ^ 2 := by
      funext _; ring
    rw [hsplit, roundExpect_add, roundExpect_add, roundExpect_const_mul, roundExpect_nibbleSurvDeg,
      roundExpect_const]
    dsimp only [μ]
    ring
  have hsecond : roundExpect q (fun σ ↦ nibbleSurvDeg H X x σ ^ 2) =
      ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x, (1 - q) ^ #(B e₁ ∪ B e₂) := by
    have hsq_sum : (fun σ ↦ nibbleSurvDeg H X x σ ^ 2) = fun σ ↦ ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x,
        nibbleInd (∀ f ∈ B e₁ ∪ B e₂, nibbleCoinAt H σ f = false) := by
      funext σ
      dsimp only [E_x, B]
      rw [nibbleSurvDeg_def, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [← nibbleInd_and]
      exact congrArg nibbleInd (propext ⟨fun ⟨h1, h2⟩ f hf ↦ (Finset.mem_union.mp hf).elim (h1 f)
        (h2 f), fun hu ↦ ⟨fun f hf ↦ hu f (Finset.mem_union_left _ hf),
          fun f hf ↦ hu f (Finset.mem_union_right _ hf)⟩⟩)
    rw [hsq_sum, roundExpect_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [roundExpect_sum]
    exact Finset.sum_congr rfl fun e₂ _ ↦ roundExpect_nibbleCoinAt_all_false H q
      (Finset.union_subset (nibbleBlockerSet_subset_edges H X x e₁)
        (nibbleBlockerSet_subset_edges H X x e₂))
  have hmean_sq : μ ^ 2 = ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x, (1 - q) ^ (#(B e₁) + #(B e₂)) := by
    dsimp only [μ, E_x, B]
    rw [nibbleSurvMean_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e₂ _ ↦ (pow_add (1 - q) _ _).symm
  rw [hexp_sq, hsecond, hmean_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e₂ _ ↦ ?_
  let a := #(B e₁ ∪ B e₂)
  let b := #(B e₁ ∩ B e₂)
  rw [(Finset.card_union_add_card_inter (B e₁) (B e₂)).symm, pow_add]
  have ha1 : (1 - q) ^ a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb_nn : 0 ≤ 1 - (1 - q) ^ b := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  calc (1 - q) ^ a - (1 - q) ^ a * (1 - q) ^ b
      ≤ 1 * (1 - (1 - q) ^ b) := by
        rw [show (1 - q) ^ a - (1 - q) ^ a * (1 - q) ^ b = (1 - q) ^ a * (1 - (1 - q) ^ b) by ring]
        exact mul_le_mul_of_nonneg_right ha1 hb_nn
    _ ≤ q * (b : ℝ) := by linarith [bernoulli_pow_ge hq1 b]

private lemma chebyshev_survDeg {H : UniformHypergraph t V} {D δ q u : ℝ}
    (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 < u)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    (X : Finset V) (x : V) :
    roundExpect q (fun σ ↦ nibbleInd (u < |nibbleSurvDeg H X x σ - nibbleSurvMean H X x q|)) ≤
      4 * (t : ℝ) ^ 2 * δ * D ^ 3 * q / u ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hu), mul_comm, ← roundExpect_const_mul]
  have h1 : roundExpect q
      (fun σ ↦ u ^ 2 * nibbleInd (u < |nibbleSurvDeg H X x σ - nibbleSurvMean H X x q|)) ≤
      roundExpect q (fun σ ↦ (nibbleSurvDeg H X x σ - nibbleSurvMean H X x q) ^ 2) :=
    roundExpect_mono hq0 hq1 fun σ ↦ by
      by_cases hlt : u < |nibbleSurvDeg H X x σ - nibbleSurvMean H X x q|
      · rw [nibbleInd_pos hlt, mul_one, ← sq_abs (nibbleSurvDeg H X x σ - nibbleSurvMean H X x q)]
        exact pow_le_pow_left₀ hu.le hlt.le 2
      · rw [nibbleInd_neg hlt, mul_zero]
        exact sq_nonneg _
  have hv := (roundExpect_survDeg_sub_sq X x hq0 hq1).trans
    (mul_le_mul_of_nonneg_left (sum_inter_blockerSet_le hD hδ0 hδ1 hdeg hcod X x) hq0)
  linarith

private lemma clean_edge_surv_bounds {H : UniformHypergraph t V} (ht : 2 ≤ t)
    {D δ η E_max D_cur ε_cur : ℝ} (_hD : 0 < D) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hηt : 10 * (t : ℝ) * η ≤ 1) (hE1 : 1 ≤ E_max) (hDcur4 : 4 ≤ D_cur) (hD_le : D ≤ E_max * D_cur)
    (_hε0 : 0 < ε_cur) (hε_qtr : ε_cur ≤ 1 / 4) (hδ_prod : (t : ℝ) ^ 2 * η * E_max * δ ≤ 1 / 4)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {X : Finset V} {x : V} {e : Finset V} (he : e ∈ nibbleIncAct H X x)
    (hclean : ∀ y ∈ e.erase x, nibbleDegGood H X D_cur ε_cur y) :
    Real.exp (-(((t - 1 : ℕ) : ℝ) * η)) *
        (1 - (((t - 1 : ℕ) : ℝ) * η * ε_cur + 2 * (η / D_cur))) ≤
      (1 - η / D_cur) ^ #(nibbleBlockerSet H X x e) ∧
    (1 - η / D_cur) ^ #(nibbleBlockerSet H X x e) ≤
      Real.exp (-(((t - 1 : ℕ) : ℝ) * η)) *
        (1 + 2 * (((t - 1 : ℕ) : ℝ) * η * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ)) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hDcur_pos : 0 < D_cur := by linarith
  let α := ((t - 1 : ℕ) : ℝ) * η
  let q := η / D_cur
  have hq0 : 0 < q := div_pos hη0 hDcur_pos
  have hq_half : q ≤ 1 / 2 := by dsimp only [q]; rw [div_le_iff₀ hDcur_pos]; nlinarith
  have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  have heX : e ⊆ X := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hcard_er : #(e.erase x) = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, H.edge_card e heH]
  let m := #(nibbleBlockerSet H X x e)
  have hm_hi : (m : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * ((1 + ε_cur) * D_cur) := by
    have hnat : m ≤ ∑ y ∈ e.erase x, #(nibbleIncAct H X y) := by
      dsimp only [m]
      rw [nibbleBlockerSet_eq_biUnion_nibbleIncAct]
      exact Finset.card_biUnion_le
    have hreal : (m : ℝ) ≤ ∑ y ∈ e.erase x, (#(nibbleIncAct H X y) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    calc (m : ℝ)
        ≤ ∑ _y ∈ e.erase x, (1 + ε_cur) * D_cur := hreal.trans <| Finset.sum_le_sum fun y hy ↦ by
          linarith [(abs_le.mp (hclean y hy (heX (Finset.mem_of_mem_erase hy)))).2]
      _ = ((t - 1 : ℕ) : ℝ) * ((1 + ε_cur) * D_cur) := by simp [hcard_er]
  have hm_lo : ((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur) - (t : ℝ) ^ 2 * δ * D ≤ (m : ℝ) := by
    have hbonf : (∑ y ∈ e.erase x, (#(nibbleIncAct H X y) : ℝ)) ≤
        (m : ℝ) + ∑ y₁ ∈ e.erase x, ∑ y₂ ∈ (e.erase x).erase y₁,
          (#(nibbleIncAct H X y₁ ∩ nibbleIncAct H X y₂) : ℝ) := by
      dsimp only [m]
      rw [nibbleBlockerSet_eq_biUnion_nibbleIncAct]
      exact_mod_cast sum_card_le_card_biUnion_add_pairs (e.erase x) (nibbleIncAct H X)
    have hsum1 : ((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur) ≤
        ∑ y ∈ e.erase x, (#(nibbleIncAct H X y) : ℝ) := by
      calc ((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur)
          = ∑ _y ∈ e.erase x, (1 - ε_cur) * D_cur := by simp [hcard_er]
        _ ≤ ∑ y ∈ e.erase x, (#(nibbleIncAct H X y) : ℝ) := Finset.sum_le_sum fun y hy ↦ by
            linarith [(abs_le.mp (hclean y hy (heX (Finset.mem_of_mem_erase hy)))).1]
    have hpairs : ∑ y₁ ∈ e.erase x, ∑ y₂ ∈ (e.erase x).erase y₁,
        (#(nibbleIncAct H X y₁ ∩ nibbleIncAct H X y₂) : ℝ) ≤ (t : ℝ) ^ 2 * δ * D := by
      have hcard_er_le : (#(e.erase x) : ℝ) ≤ (t : ℝ) := by rw [hcard_er]; exact ht1_le
      calc ∑ y₁ ∈ e.erase x, ∑ y₂ ∈ (e.erase x).erase y₁,
              (#(nibbleIncAct H X y₁ ∩ nibbleIncAct H X y₂) : ℝ)
          ≤ ∑ y₁ ∈ e.erase x, ∑ _y₂ ∈ (e.erase x).erase y₁, δ * D :=
            Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum fun y₂ hy₂ ↦ by
              have hsub : nibbleIncAct H X y₁ ∩ nibbleIncAct H X y₂ ⊆
                  H.edges.filter ({y₁, y₂} ⊆ ·) :=
                fun f hf ↦ by
                  rcases Finset.mem_inter.mp hf with ⟨hf1, hf2⟩
                  refine Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).1, fun z hz ↦ ?_⟩
                  rcases Finset.mem_insert.mp hz with rfl | hzy
                  · exact (Finset.mem_filter.mp hf1).2
                  · exact Finset.mem_singleton.mp hzy ▸ (Finset.mem_filter.mp hf2).2
              exact (show (#(nibbleIncAct H X y₁ ∩ nibbleIncAct H X y₂) : ℝ) ≤
                  (H.codegree {y₁, y₂} : ℝ) by
                rw [codegree_def]; exact_mod_cast Finset.card_le_card hsub).trans
                (hcod y₁ y₂ (Finset.ne_of_mem_erase hy₂).symm)
        _ ≤ ∑ _y₁ ∈ e.erase x, (t : ℝ) * (δ * D) := Finset.sum_le_sum fun y₁ _ ↦ by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              ((show (#((e.erase x).erase y₁) : ℝ) ≤ (#(e.erase x) : ℝ) by
                exact_mod_cast Finset.card_erase_le).trans hcard_er_le) (by positivity)
        _ ≤ (t : ℝ) ^ 2 * δ * D := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            nlinarith [mul_le_mul_of_nonneg_right hcard_er_le (show 0 ≤ (t : ℝ) * (δ * D) by
              positivity)]
    linarith
  have hs_hi : (m : ℝ) * q ≤ α + α * ε_cur := by
    calc (m : ℝ) * q ≤ (((t - 1 : ℕ) : ℝ) * ((1 + ε_cur) * D_cur)) * (η / D_cur) :=
          mul_le_mul_of_nonneg_right hm_hi hq0.le
      _ = α + α * ε_cur := by dsimp only [α]; field_simp [hDcur_pos.ne']
  have hs_lo : α - α * ε_cur - (t : ℝ) ^ 2 * η * E_max * δ ≤ (m : ℝ) * q := by
    have hDq : D * q ≤ E_max * η := (mul_le_mul_of_nonneg_right hD_le hq0.le).trans_eq
      (by dsimp only [q]; field_simp [hDcur_pos.ne'])
    have hmul := mul_le_mul_of_nonneg_right hm_lo hq0.le
    rw [sub_mul, show (((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur)) * q = α - α * ε_cur by
      dsimp only [q, α]; field_simp [hDcur_pos.ne']] at hmul
    have h2 : ((t : ℝ) ^ 2 * δ * D) * q ≤ (t : ℝ) ^ 2 * η * E_max * δ := by
      rw [show ((t : ℝ) ^ 2 * δ * D) * q = ((t : ℝ) ^ 2 * δ) * (D * q) by ring]
      exact (mul_le_mul_of_nonneg_left hDq (by positivity)).trans_eq (by ring)
    linarith
  obtain ⟨hpow_lo, hpow_hi⟩ := one_sub_pow_bounds hq_half m
  have hα_small : α ≤ 1 / 10 := by
    dsimp only [α]
    nlinarith [mul_le_mul_of_nonneg_right ht1_le hη0.le]
  have _hα0 : 0 ≤ α := by dsimp only [α]; positivity
  refine ⟨?_, ?_⟩
  · have hmq1 : (m : ℝ) * q ≤ 1 := by nlinarith
    have hq_mq : 2 * q * ((m : ℝ) * q) ≤ 2 * q := by nlinarith
    calc Real.exp (-α) * (1 - (α * ε_cur + 2 * q))
        ≤ Real.exp (-α) * Real.exp (-(α * ε_cur + 2 * q)) := mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (-(α * ε_cur + 2 * q))]) (Real.exp_nonneg _)
      _ = Real.exp (-α + (-(α * ε_cur + 2 * q))) := (Real.exp_add _ _).symm
      _ ≤ (1 - q) ^ m := (Real.exp_le_exp.mpr (by linarith)).trans hpow_lo
  · let u_hi := α * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ
    have hu0 : 0 ≤ u_hi := by dsimp only [u_hi]; positivity
    have hu_half : u_hi ≤ 1 / 2 := by dsimp only [u_hi]; nlinarith
    calc (1 - q) ^ m ≤ Real.exp (-α) * Real.exp u_hi :=
          (hpow_hi.trans (Real.exp_le_exp.mpr (by dsimp only [u_hi]; linarith))).trans_eq
            (Real.exp_add _ _)
      _ ≤ Real.exp (-α) * (1 + 2 * u_hi) :=
          mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hu0 hu_half) (Real.exp_nonneg _)

private lemma survMean_approx {H : UniformHypergraph t V} (ht : 2 ≤ t)
    {D δ η E_max D_cur D_next K₁ ε_cur θ : ℝ} (hD : 0 < D) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hηt : 10 * (t : ℝ) * η ≤ 1) (hE1 : 1 ≤ E_max) (hDcur4 : 4 ≤ D_cur)
    (hD_le_cur : D ≤ E_max * D_cur)
    (hDnext_eq : D_next = D_cur * Real.exp (-(((t - 1 : ℕ) : ℝ) * η)))
    (hK_eq : K₁ = 3 * (t : ℝ) ^ 2 * E_max) (hε0 : 0 < ε_cur) (hε_qtr : ε_cur ≤ 1 / 4) (hθ0 : 0 < θ)
    (hδ_le_θ : δ ≤ θ) (hKθ : K₁ * θ ≤ 1 / 4)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {X : Finset V} {x : V} (hx : x ∈ X) (hx_good : nibbleDegGood H X D_cur ε_cur x)
    (hbad : (∑ e ∈ nibbleIncAct H X x,
      nibbleInd (¬ ∀ y ∈ e.erase x, nibbleDegGood H X D_cur ε_cur y)) ≤
      2 * (t : ℝ) * D * θ) (hD_le_next : D ≤ E_max * D_next) :
    |nibbleSurvMean H X x (η / D_cur) - D_next| ≤
      ((1 + 3 * (t : ℝ) * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hDcur_pos : 0 < D_cur := by linarith
  have hδ_prod : (t : ℝ) ^ 2 * η * E_max * δ ≤ 1 / 4 := by
    have hle2 := mul_le_mul_of_nonneg_left hδ_le_θ (show 0 ≤ (t : ℝ) ^ 2 * E_max by positivity)
    have hle3 : 0 ≤ (t : ℝ) ^ 2 * E_max * δ := by positivity
    rw [hK_eq] at hKθ
    nlinarith
  let isCl (e : Finset V) : Prop := ∀ y ∈ e.erase x, nibbleDegGood H X D_cur ε_cur y
  let cC := ∑ e ∈ nibbleIncAct H X x, nibbleInd (isCl e)
  let cB := ∑ e ∈ nibbleIncAct H X x, nibbleInd (¬ isCl e)
  let sC := ∑ e ∈ nibbleIncAct H X x,
    nibbleInd (isCl e) * (1 - η / D_cur) ^ #(nibbleBlockerSet H X x e)
  let sB := ∑ e ∈ nibbleIncAct H X x,
    nibbleInd (¬ isCl e) * (1 - η / D_cur) ^ #(nibbleBlockerSet H X x e)
  have hc_sum : cC + cB = (#(nibbleIncAct H X x) : ℝ) := by
    dsimp only [cC, cB]
    rw [← Finset.sum_add_distrib]
    simp_rw [nibbleInd_add_not]
    simp
  have hsplit_mean : nibbleSurvMean H X x (η / D_cur) = sC + sB := by
    dsimp only [sC, sB]
    rw [nibbleSurvMean_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← add_mul, nibbleInd_add_not, one_mul]
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (hx_good hx)
  rw [hsplit_mean]
  have hq0 : 0 ≤ η / D_cur := div_nonneg hη0.le hDcur_pos.le
  have hq1 : η / D_cur ≤ 1 := by rw [div_le_one hDcur_pos]; nlinarith
  refine survMean_real_bounds (cC := cC) ht2 (by positivity)
    (mul_le_mul_of_nonneg_right ht1_le hη0.le) hη0 hηt hE1 hD hDcur4 hD_le_cur hD_le_next
    hDnext_eq hK_eq hε0 hε_qtr hδ0 hθ0 (Finset.sum_nonneg fun _ _ ↦ nibbleInd_nonneg _) hbad
    (by linarith) (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (nibbleInd_nonneg _) (pow_nonneg (by linarith) _))
    (Finset.sum_le_sum fun e _ ↦ (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by linarith) (by linarith)) (nibbleInd_nonneg _)).trans_eq (mul_one _)) ?_ ?_
  · dsimp only [cC, sC]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he ↦ ?_
    by_cases hcl : isCl e
    · rw [nibbleInd_pos hcl, one_mul, one_mul]
      exact (clean_edge_surv_bounds ht hD hδ0 hη0 hηt hE1 hDcur4 hD_le_cur hε0 hε_qtr hδ_prod
        hcod he hcl).1
    · rw [nibbleInd_neg hcl, zero_mul, zero_mul]
  · dsimp only [cC, sC]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he ↦ ?_
    by_cases hcl : isCl e
    · rw [nibbleInd_pos hcl, one_mul, one_mul]
      exact (clean_edge_surv_bounds ht hD hδ0 hη0 hηt hE1 hDcur4 hD_le_cur hε0 hε_qtr hδ_prod
        hcod he hcl).2
    · rw [nibbleInd_neg hcl, zero_mul, zero_mul]

private lemma nibble_step_good [Fintype V] (ht : 2 ≤ t)
    {H : UniformHypergraph t V} {D δ η E_max K₁ θ A B : ℝ} {r : ℕ} (hD : 0 < D) (hδ0 : 0 < δ)
    (hδ_le_θ : δ ≤ θ) (hinvD : 1 / D ≤ θ) (hη0 : 0 < η) (hηt : 10 * (t : ℝ) * η ≤ 1)
    (hE1 : 1 ≤ E_max) (hK_eq : K₁ = 3 * (t : ℝ) ^ 2 * E_max) (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / 8)
    (hKθ : K₁ * θ ≤ 1 / 4) (hA_eq : A = 1 + 1 / θ) (hB_eq : B = 4 * (t : ℝ) ^ 2 * E_max ^ 3 / θ ^ 2)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {D_seq q_seq : ℕ → ℝ} (hDr4 : 4 ≤ D_seq r) (hD_le_r : D ≤ E_max * D_seq r)
    (hDr1_4 : 4 ≤ D_seq (r + 1)) (hD_le_r1 : D ≤ E_max * D_seq (r + 1))
    (hqr_eq : q_seq r = η / D_seq r)
    (hDnext_eq : D_seq (r + 1) = D_seq r * Real.exp (-(((t - 1 : ℕ) : ℝ) * η)))
    (hq0_all : ∀ s, 0 ≤ q_seq s) (hq1_all : ∀ s, q_seq s ≤ 1) (hε_r : nibbleEpsSeq K₁ θ r ≤ 1 / 4)
    (ih_good : ∀ y : V, nibbleExpect q_seq r (fun ω ↦
      nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) (D_seq r) (nibbleEpsSeq K₁ θ r) y)) ≤
      nibbleProbSeq A B δ r)
    (x : V) : nibbleExpect q_seq (r + 1) (fun ω ↦
      nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H (r + 1) ω)
        (D_seq (r + 1)) (nibbleEpsSeq K₁ θ (r + 1)) x)) ≤
      nibbleProbSeq A B δ (r + 1) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hδ1 : δ ≤ 1 := hδ_le_θ.trans (hθ_le.trans (by norm_num))
  have hE_pos : 0 < E_max := zero_lt_one.trans_le hE1
  have hK0 : 0 ≤ K₁ := by rw [hK_eq]; positivity
  have hDr_pos : 0 < D_seq r := by linarith only [hDr4]
  have hDr1_pos : 0 < D_seq (r + 1) := by linarith only [hDr1_4]
  have hB0 : 0 ≤ B := by rw [hB_eq]; positivity
  have hpr0 : 0 ≤ nibbleProbSeq A B δ r :=
    nibbleProbSeq_nonneg (by rw [hA_eq]; positivity) hB0 hδ0.le r
  let badCnt (ω : NibbleSpace ↥H.edges r) : ℝ := ∑ e ∈ nibbleIncAct H (nibbleActiveVerts H r ω) x,
    nibbleInd (¬ ∀ y ∈ e.erase x,
      nibbleDegGood H (nibbleActiveVerts H r ω) (D_seq r) (nibbleEpsSeq K₁ θ r) y)
  have hbadCnt_exp : nibbleExpect q_seq r badCnt ≤ 2 * (t : ℝ) * D * nibbleProbSeq A B δ r := by
    have hbad_le : ∀ ω, badCnt ω ≤ ∑ e ∈ H.incEdges x, ∑ y ∈ e.erase x,
        nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω)
          (D_seq r) (nibbleEpsSeq K₁ θ r) y) := fun ω ↦ by
      have hsub : nibbleIncAct H (nibbleActiveVerts H r ω) x ⊆ H.incEdges x := fun e he ↦
        mem_incEdges_iff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
          (Finset.mem_filter.mp he).2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ nibbleInd_nonneg _)).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      by_cases hnot : ¬ ∀ y ∈ e.erase x,
          nibbleDegGood H (nibbleActiveVerts H r ω) (D_seq r) (nibbleEpsSeq K₁ θ r) y
      · rw [nibbleInd_pos hnot]
        push Not at hnot
        rcases hnot with ⟨y₀, hy₀, hny₀⟩
        rw [← nibbleInd_pos hny₀]
        exact Finset.single_le_sum
          (f := fun y ↦ nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω)
            (D_seq r) (nibbleEpsSeq K₁ θ r) y))
          (fun _ _ ↦ nibbleInd_nonneg _) hy₀
      · rw [nibbleInd_neg hnot]
        exact Finset.sum_nonneg fun _ _ ↦ nibbleInd_nonneg _
    have hstep1 : nibbleExpect q_seq r badCnt ≤
        ∑ _e ∈ H.incEdges x, (t : ℝ) * nibbleProbSeq A B δ r := by
      refine (nibbleExpect_mono hq0_all hq1_all r hbad_le).trans ?_
      rw [nibbleExpect_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [nibbleExpect_sum]
      refine (Finset.sum_le_sum fun y _ ↦ ih_good y).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hce_nat : #(e.erase x) ≤ t :=
        (Finset.card_erase_le (s := e) (a := x)).trans_eq (H.edge_card e (mem_incEdges_iff.mp he).1)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hce_nat) hpr0
    refine hstep1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← degree_def]
    exact (mul_le_mul_of_nonneg_right (degree_le_two_D hD hδ1 hdeg x) (by positivity)).trans_eq
      (by ring)
  have hmarkov_bad : nibbleExpect q_seq r (fun ω ↦ nibbleInd (2 * (t : ℝ) * D * θ < badCnt ω)) ≤
      nibbleProbSeq A B δ r / θ := by
    have hpos_thr : 0 < 2 * (t : ℝ) * D * θ := by positivity
    refine ((nibbleExpect_markov hq0_all hq1_all r
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ nibbleInd_nonneg _) hpos_thr).trans
      (div_le_div_of_nonneg_right hbadCnt_exp hpos_thr.le)).trans_eq ?_
    field_simp [show 2 * (t : ℝ) * D ≠ 0 by positivity, hθ0.ne']
  have hinner_bound : ∀ ω : NibbleSpace ↥H.edges r,
      roundExpect (q_seq r) (fun σ ↦ nibbleInd
        (¬ nibbleDegGood H (nibbleActiveVerts H (r + 1) (ω, σ))
          (D_seq (r + 1)) (nibbleEpsSeq K₁ θ (r + 1)) x)) ≤
      nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) (D_seq r) (nibbleEpsSeq K₁ θ r) x) +
        nibbleInd (2 * (t : ℝ) * D * θ < badCnt ω) + B * δ := fun ω ↦ by
    let X := nibbleActiveVerts H r ω
    have htriv : roundExpect (q_seq r) (fun σ ↦ nibbleInd
        (¬ nibbleDegGood H (nibbleActiveVerts H (r + 1) (ω, σ))
          (D_seq (r + 1)) (nibbleEpsSeq K₁ θ (r + 1)) x)) ≤ 1 :=
      (roundExpect_mono (hq0_all r) (hq1_all r) fun _ ↦ nibbleInd_le_one _).trans_eq
        (roundExpect_one (q_seq r))
    by_cases hxX : x ∈ X
    · by_cases hxg : nibbleDegGood H X (D_seq r) (nibbleEpsSeq K₁ θ r) x
      · by_cases hbc : 2 * (t : ℝ) * D * θ < badCnt ω
        · rw [nibbleInd_pos hbc]
          linarith [htriv, nibbleInd_nonneg (¬ nibbleDegGood H X (D_seq r) (nibbleEpsSeq K₁ θ r) x),
            mul_nonneg hB0 hδ0.le]
        · rw [nibbleInd_neg (not_not.mpr hxg), nibbleInd_neg hbc, zero_add, zero_add]
          push Not at hbc
          have hmean := survMean_approx ht hD hδ0 hη0 hηt hE1 hDr4 hD_le_r hDnext_eq hK_eq
            (hθ0.trans_le (nibbleEpsSeq_pos hK0 hθ0 r)) hε_r hθ0 hδ_le_θ hKθ hcod hxX hxg hbc
            hD_le_r1
          rw [← hqr_eq] at hmean
          have hmean_slack : |nibbleSurvMean H X x (q_seq r) - D_seq (r + 1)| ≤
              (nibbleEpsSeq K₁ θ (r + 1) - θ) * D_seq (r + 1) := by
            refine hmean.trans (mul_le_mul_of_nonneg_right ?_ hDr1_pos.le)
            have hε_nn : 0 ≤ nibbleEpsSeq K₁ θ r :=
              (hθ0.trans_le (nibbleEpsSeq_pos hK0 hθ0 r)).le
            rw [nibbleEpsSeq_succ]
            nlinarith
          have hind_cheb : ∀ σ : ↥H.edges → Bool,
              nibbleInd (¬ nibbleDegGood H (nibbleNextVerts H X σ)
                (D_seq (r + 1)) (nibbleEpsSeq K₁ θ (r + 1)) x) ≤
              nibbleInd
                (θ * D_seq (r + 1) < |nibbleSurvDeg H X x σ - nibbleSurvMean H X x (q_seq r)|) :=
            fun σ ↦ nibbleInd_mono fun hng ↦ by
              rw [nibbleDegGood_iff] at hng
              push Not at hng
              rcases hng with ⟨hx_next, hdev⟩
              rw [card_nibbleIncAct_eq_nibbleSurvDeg H X σ hx_next] at hdev
              have htri := abs_sub_abs_le_abs_sub
                (nibbleSurvDeg H X x σ - D_seq (r + 1))
                (nibbleSurvMean H X x (q_seq r) - D_seq (r + 1))
              rw [show (nibbleSurvDeg H X x σ - D_seq (r + 1)) -
                (nibbleSurvMean H X x (q_seq r) - D_seq (r + 1)) =
                  nibbleSurvDeg H X x σ - nibbleSurvMean H X x (q_seq r) by ring] at htri
              linarith
          calc roundExpect (q_seq r) (fun σ ↦
                nibbleInd (¬ nibbleDegGood H (nibbleNextVerts H X σ)
                  (D_seq (r + 1)) (nibbleEpsSeq K₁ θ (r + 1)) x))
              ≤ 4 * (t : ℝ) ^ 2 * δ * D ^ 3 * q_seq r / (θ * D_seq (r + 1)) ^ 2 :=
                (roundExpect_mono (hq0_all r) (hq1_all r) hind_cheb).trans
                  (chebyshev_survDeg hD hδ0 hδ1 (hq0_all r) (hq1_all r) (mul_pos hθ0 hDr1_pos)
                    hdeg hcod X x)
            _ ≤ B * δ := by
                rw [hqr_eq, hB_eq, mul_pow]
                have hDr_inv : η / D_seq r ≤ E_max / D := (div_le_div_iff₀ hDr_pos hD).mpr
                  (by nlinarith)
                have hnum : 4 * (t : ℝ) ^ 2 * δ * D ^ 3 * (η / D_seq r) ≤
                    4 * (t : ℝ) ^ 2 * E_max * δ * D ^ 2 :=
                  (mul_le_mul_of_nonneg_left hDr_inv (by positivity)).trans_eq
                    (by field_simp [hD.ne'])
                have hden : (D / E_max) ^ 2 ≤ D_seq (r + 1) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hE_pos).mpr (by linarith)) 2
                refine (div_le_div₀ (by positivity) hnum (by positivity)
                  (mul_le_mul_of_nonneg_left hden (sq_nonneg θ))).trans_eq ?_
                field_simp [hD.ne', hE_pos.ne', hθ0.ne']
      · rw [nibbleInd_pos hxg]
        linarith [htriv, nibbleInd_nonneg (2 * (t : ℝ) * D * θ < badCnt ω), mul_nonneg hB0 hδ0.le]
    · have hzero : (fun σ ↦ nibbleInd (¬ nibbleDegGood H (nibbleNextVerts H X σ) (D_seq (r + 1))
          (nibbleEpsSeq K₁ θ (r + 1)) x)) = fun _ ↦ 0 :=
        funext fun σ ↦
          nibbleInd_neg (not_not.mpr fun hx' ↦ (hxX (nibbleNextVerts_subset H X σ hx')).elim)
      change roundExpect (q_seq r) (fun σ ↦
        nibbleInd (¬ nibbleDegGood H (nibbleNextVerts H X σ)
          (D_seq (r + 1)) (nibbleEpsSeq K₁ θ (r + 1)) x)) ≤ _
      rw [hzero, roundExpect_const]
      linarith [nibbleInd_nonneg (¬ nibbleDegGood H X (D_seq r) (nibbleEpsSeq K₁ θ r) x),
        nibbleInd_nonneg (2 * (t : ℝ) * D * θ < badCnt ω), mul_nonneg hB0 hδ0.le]
  rw [nibbleExpect_succ]
  have hexp_sum := (nibbleExpect_mono hq0_all hq1_all r hinner_bound).trans_eq <| by
    rw [nibbleExpect_add, nibbleExpect_add, nibbleExpect_const]
  have h_eq : nibbleProbSeq A B δ r + nibbleProbSeq A B δ r / θ + B * δ =
      nibbleProbSeq A B δ (r + 1) := by
    rw [nibbleProbSeq_succ, hA_eq]
    field_simp [hθ0.ne']
  linarith [ih_good x, hmarkov_bad]

private lemma edge_surv_step_bounds [Fintype V] (ht : 2 ≤ t)
    {H : UniformHypergraph t V} {D δ η E_max D_cur ε_cur p_bad : ℝ} {r : ℕ}
    (_hD : 0 < D) (hδ0 : 0 < δ) (hη0 : 0 < η) (hηt : 10 * (t : ℝ) * η ≤ 1)
    (hE1 : 1 ≤ E_max) (hDcur4 : 4 ≤ D_cur) (hD_le : D ≤ E_max * D_cur)
    (hε0 : 0 ≤ ε_cur) (hε_qtr : ε_cur ≤ 1 / 4) (hδ_prod : (t : ℝ) ^ 2 * η * E_max * δ ≤ 1 / 4)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {q_seq : ℕ → ℝ} (hqr_eq : q_seq r = η / D_cur)
    (hq0_all : ∀ s, 0 ≤ q_seq s) (hq1_all : ∀ s, q_seq s ≤ 1)
    (_hp_bad0 : 0 ≤ p_bad)
    (ih_good : ∀ y : V, nibbleExpect q_seq r (fun ω ↦
      nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) D_cur ε_cur y)) ≤ p_bad)
    {e : Finset V} (he : e ∈ H.edges) :
    |nibbleExpect q_seq (r + 1) (fun ω ↦ nibbleInd (e ⊆ nibbleActiveVerts H (r + 1) ω)) -
        Real.exp (-((t : ℝ) * η)) *
          nibbleExpect q_seq r (fun ω ↦ nibbleInd (e ⊆ nibbleActiveVerts H r ω))| ≤
      2 * ((t : ℝ) * η * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ + 2 * (t : ℝ) * η ^ 2) +
        (t : ℝ) * p_bad := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hDcur_pos : 0 < D_cur := by linarith
  have hα_pos : 0 < (t : ℝ) * η := by positivity
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = η / D_cur := ⟨_, rfl⟩
  have hq0 : 0 < q := hq_eq ▸ div_pos hη0 hDcur_pos
  have hq_half : q ≤ 1 / 2 := by rw [hq_eq, div_le_iff₀ hDcur_pos]; nlinarith
  have hcard_e : #e = t := H.edge_card e he
  obtain ⟨ξ, hξ_eq⟩ : ∃ ξ : ℝ,
      ξ = (t : ℝ) * η * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ + 2 * (t : ℝ) * η ^ 2 := ⟨_, rfl⟩
  have hξ0 : 0 ≤ ξ := by rw [hξ_eq]; positivity
  have hround_exact : ∀ ω : NibbleSpace ↥H.edges r,
      roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ⊆ nibbleActiveVerts H (r + 1) (ω, σ))) =
        nibbleInd (e ⊆ nibbleActiveVerts H r ω) *
          (1 - q_seq r) ^ #(nibbleEdgeNbrAct H (nibbleActiveVerts H r ω) e) := fun ω ↦ by
    let X := nibbleActiveVerts H r ω
    by_cases heX : e ⊆ X
    · have hiff : (fun σ : ↥H.edges → Bool ↦ nibbleInd (e ⊆ nibbleNextVerts H X σ)) =
          fun σ ↦ nibbleInd (∀ f ∈ nibbleEdgeNbrAct H X e, nibbleCoinAt H σ f = false) :=
        funext fun σ ↦ congrArg nibbleInd <| propext <| by
          simp only [nibbleNextVerts_def, nibbleEdgeNbrAct_def, Finset.subset_iff,
            Finset.mem_filter, Finset.not_disjoint_iff]
          simp only [nibbleSampledEdges_def, Finset.mem_filter]
          constructor
          · intro h f ⟨hfA, y, hye, hyf⟩
            exact Bool.eq_false_iff.mpr fun ht ↦ (h hye).2 f ⟨hfA, ht⟩ hyf
          · intro h y hye
            refine ⟨heX hye, fun f ⟨hfA, ht⟩ hyf ↦ ?_⟩
            exact Bool.false_ne_true ((h f ⟨hfA, y, hye, hyf⟩).symm.trans ht)
      change roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ⊆ nibbleNextVerts H X σ)) = _
      rw [hiff, roundExpect_nibbleCoinAt_all_false H (q_seq r)
        (nibbleEdgeNbrAct_subset_edges H X e), nibbleInd_pos heX, one_mul]
    · have hzero : (fun σ : ↥H.edges → Bool ↦ nibbleInd (e ⊆ nibbleNextVerts H X σ)) = fun _ ↦ 0 :=
        funext fun σ ↦ nibbleInd_neg fun hsub ↦ heX (hsub.trans (nibbleNextVerts_subset H X σ))
      change roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ⊆ nibbleNextVerts H X σ)) = _
      rw [hzero, roundExpect_const, nibbleInd_neg heX, zero_mul]
  have hexp1 : Real.exp (-((t : ℝ) * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpt_bounds : ∀ ω : NibbleSpace ↥H.edges r,
      Real.exp (-((t : ℝ) * η)) * nibbleInd (e ⊆ nibbleActiveVerts H r ω) -
          (2 * ξ + ∑ u ∈ e, nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) D_cur ε_cur u)) ≤
        roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ⊆ nibbleActiveVerts H (r + 1) (ω, σ))) ∧
      roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ⊆ nibbleActiveVerts H (r + 1) (ω, σ))) ≤
        Real.exp (-((t : ℝ) * η)) * nibbleInd (e ⊆ nibbleActiveVerts H r ω) +
          (2 * ξ +
            ∑ u ∈ e, nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) D_cur ε_cur u)) :=
    fun ω ↦ by
      rw [hround_exact ω, hqr_eq, ← hq_eq]
      let X := nibbleActiveVerts H r ω
      by_cases heX : e ⊆ X
      · rw [nibbleInd_pos heX, one_mul, mul_one]
        by_cases hgood : ∀ u ∈ e, nibbleDegGood H X D_cur ε_cur u
        · have hbad0 : ∑ u ∈ e, nibbleInd (¬ nibbleDegGood H X D_cur ε_cur u) = 0 :=
            Finset.sum_eq_zero fun u hu ↦ nibbleInd_neg (not_not.mpr (hgood u hu))
          rw [hbad0, add_zero]
          let m := #(nibbleEdgeNbrAct H X e)
          have hm_hi : (m : ℝ) ≤ (t : ℝ) * ((1 + ε_cur) * D_cur) := by
            have hnat : m ≤ ∑ u ∈ e, #(nibbleIncAct H X u) := by
              dsimp only [m]
              rw [nibbleEdgeNbrAct_eq_biUnion_nibbleIncAct]
              exact Finset.card_biUnion_le
            have hreal : (m : ℝ) ≤ ∑ u ∈ e, (#(nibbleIncAct H X u) : ℝ) := by
              rw [← Nat.cast_sum]
              exact_mod_cast hnat
            calc (m : ℝ)
                ≤ ∑ _u ∈ e, (1 + ε_cur) * D_cur := hreal.trans <| Finset.sum_le_sum fun u hu ↦ by
                  linarith [(abs_le.mp (hgood u hu (heX hu))).2]
              _ = (t : ℝ) * ((1 + ε_cur) * D_cur) := by simp [hcard_e]
          have hm_lo : (t : ℝ) * ((1 - ε_cur) * D_cur) - (t : ℝ) ^ 2 * δ * D ≤ (m : ℝ) := by
            have hbonf : (∑ u ∈ e, (#(nibbleIncAct H X u) : ℝ)) ≤
                (m : ℝ) + ∑ u₁ ∈ e, ∑ u₂ ∈ e.erase u₁,
                  (#(nibbleIncAct H X u₁ ∩ nibbleIncAct H X u₂) : ℝ) := by
              dsimp only [m]
              rw [nibbleEdgeNbrAct_eq_biUnion_nibbleIncAct]
              exact_mod_cast sum_card_le_card_biUnion_add_pairs e (nibbleIncAct H X)
            have hsum1 : (t : ℝ) * ((1 - ε_cur) * D_cur) ≤
                ∑ u ∈ e, (#(nibbleIncAct H X u) : ℝ) := by
              calc (t : ℝ) * ((1 - ε_cur) * D_cur)
                  = ∑ _u ∈ e, (1 - ε_cur) * D_cur := by simp [hcard_e]
                _ ≤ ∑ u ∈ e, (#(nibbleIncAct H X u) : ℝ) := Finset.sum_le_sum fun u hu ↦ by
                    linarith [(abs_le.mp (hgood u hu (heX hu))).1]
            have hpairs : ∑ u₁ ∈ e, ∑ u₂ ∈ e.erase u₁,
                (#(nibbleIncAct H X u₁ ∩ nibbleIncAct H X u₂) : ℝ) ≤ (t : ℝ) ^ 2 * δ * D := by
              calc ∑ u₁ ∈ e, ∑ u₂ ∈ e.erase u₁, (#(nibbleIncAct H X u₁ ∩ nibbleIncAct H X u₂) : ℝ)
                  ≤ ∑ u₁ ∈ e, ∑ _u₂ ∈ e.erase u₁, δ * D :=
                    Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ hu₂ ↦ by
                      have hsub : nibbleIncAct H X u₁ ∩ nibbleIncAct H X u₂ ⊆
                          H.edges.filter ({u₁, u₂} ⊆ ·) :=
                        fun f hf ↦ by
                          rcases Finset.mem_inter.mp hf with ⟨hf1, hf2⟩
                          refine Finset.mem_filter.mpr
                            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).1, fun z hz ↦ ?_⟩
                          rcases Finset.mem_insert.mp hz with rfl | hzy
                          · exact (Finset.mem_filter.mp hf1).2
                          · exact Finset.mem_singleton.mp hzy ▸ (Finset.mem_filter.mp hf2).2
                      exact (show (#(nibbleIncAct H X u₁ ∩ nibbleIncAct H X u₂) : ℝ) ≤
                        (H.codegree {u₁, u₂} : ℝ) by
                          rw [codegree_def]; exact_mod_cast Finset.card_le_card hsub).trans
                        (hcod u₁ u₂ (Finset.ne_of_mem_erase hu₂).symm)
                _ ≤ ∑ _u₁ ∈ e, (t : ℝ) * (δ * D) := Finset.sum_le_sum fun u₁ _ ↦ by
                    simp only [Finset.sum_const, nsmul_eq_mul]
                    have hce : (#(e.erase u₁) : ℝ) ≤ (t : ℝ) := by
                      exact_mod_cast (Finset.card_erase_le (s := e) (a := u₁)).trans_eq hcard_e
                    exact mul_le_mul_of_nonneg_right hce (by positivity)
                _ = (t : ℝ) ^ 2 * δ * D := by simp [hcard_e]; ring
            linarith
          have hs_hi : (m : ℝ) * q ≤ (t : ℝ) * η + (t : ℝ) * η * ε_cur := by
            calc (m : ℝ) * q ≤ ((t : ℝ) * ((1 + ε_cur) * D_cur)) * (η / D_cur) :=
                  hq_eq ▸ mul_le_mul_of_nonneg_right hm_hi hq0.le
              _ = (t : ℝ) * η + (t : ℝ) * η * ε_cur := by field_simp [hDcur_pos.ne']
          have hs_lo : (t : ℝ) * η - (t : ℝ) * η * ε_cur - (t : ℝ) ^ 2 * η * E_max * δ ≤
              (m : ℝ) * q := by
            have hDq : D * q ≤ E_max * η :=
              (mul_le_mul_of_nonneg_right hD_le hq0.le).trans_eq
                (by rw [hq_eq]; field_simp [hDcur_pos.ne'])
            have hmul := mul_le_mul_of_nonneg_right hm_lo hq0.le
            rw [sub_mul, show ((t : ℝ) * ((1 - ε_cur) * D_cur)) * q =
              (t : ℝ) * η - (t : ℝ) * η * ε_cur by rw [hq_eq]; field_simp [hDcur_pos.ne']] at hmul
            have h2 : ((t : ℝ) ^ 2 * δ * D) * q ≤ (t : ℝ) ^ 2 * η * E_max * δ := by
              rw [show ((t : ℝ) ^ 2 * δ * D) * q = ((t : ℝ) ^ 2 * δ) * (D * q) by ring]
              exact (mul_le_mul_of_nonneg_left hDq (by positivity)).trans_eq (by ring)
            linarith
          obtain ⟨hpow_lo, hpow_hi⟩ := one_sub_pow_bounds hq_half m
          have h2qm : 2 * q * ((m : ℝ) * q) ≤ 2 * (t : ℝ) * η ^ 2 := by
            have h2q_le_η : 2 * q ≤ η := by
              rw [hq_eq, mul_div_assoc', div_le_iff₀ hDcur_pos]
              nlinarith
            have hmq_le : (m : ℝ) * q ≤ 2 * (t : ℝ) * η := by
              have := mul_le_mul_of_nonneg_left hε_qtr hα_pos.le
              linarith
            calc 2 * q * ((m : ℝ) * q) ≤ η * (2 * (t : ℝ) * η) :=
                  mul_le_mul h2q_le_η hmq_le (mul_nonneg (Nat.cast_nonneg m) hq0.le) hη0.le
              _ = 2 * (t : ℝ) * η ^ 2 := by ring
          refine ⟨?_, ?_⟩
          · have hlo1 : Real.exp (-((t : ℝ) * η)) * (1 - ξ) ≤ (1 - q) ^ m := by
              calc Real.exp (-((t : ℝ) * η)) * (1 - ξ)
                  ≤ Real.exp (-((t : ℝ) * η)) * Real.exp (-ξ) := mul_le_mul_of_nonneg_left
                    (by linarith [Real.add_one_le_exp (-ξ)]) (Real.exp_nonneg _)
                _ = Real.exp (-((t : ℝ) * η) + (-ξ)) := (Real.exp_add _ _).symm
                _ ≤ (1 - q) ^ m := (Real.exp_le_exp.mpr (by
                      rw [hξ_eq]
                      linarith [show 0 ≤ (t : ℝ) ^ 2 * η * E_max * δ by positivity])).trans hpow_lo
            have h1 : Real.exp (-((t : ℝ) * η)) - 2 * ξ ≤
                Real.exp (-((t : ℝ) * η)) * (1 - ξ) := by
              nlinarith [mul_le_mul_of_nonneg_right hexp1 hξ0]
            exact h1.trans hlo1
          · obtain ⟨u_hi, hu_eq⟩ : ∃ u_hi : ℝ,
                u_hi = (t : ℝ) * η * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ := ⟨_, rfl⟩
            have hu0 : 0 ≤ u_hi := by rw [hu_eq]; positivity
            have hu_half : u_hi ≤ 1 / 2 := by
              rw [hu_eq]
              have := mul_le_mul hηt hε_qtr hε0 zero_le_one
              nlinarith
            have hhi1 : (1 - q) ^ m ≤ Real.exp (-((t : ℝ) * η)) * (1 + 2 * u_hi) := by
              calc (1 - q) ^ m ≤ Real.exp (-((t : ℝ) * η)) * Real.exp u_hi :=
                    (hpow_hi.trans (Real.exp_le_exp.mpr (by rw [hu_eq]; linarith))).trans_eq
                      (Real.exp_add _ _)
                _ ≤ Real.exp (-((t : ℝ) * η)) * (1 + 2 * u_hi) :=
                    mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hu0 hu_half)
                      (Real.exp_nonneg _)
            have hu_le : u_hi ≤ ξ := by
              rw [hu_eq, hξ_eq]
              have : 0 ≤ 2 * (t : ℝ) * η ^ 2 := by positivity
              linarith
            nlinarith [mul_le_mul_of_nonneg_right hexp1 hu0]
        · push Not at hgood
          rcases hgood with ⟨u₀, hu₀, hnu₀⟩
          have hsum_ge1 : 1 ≤ ∑ u ∈ e, nibbleInd (¬ nibbleDegGood H X D_cur ε_cur u) := by
            rw [← nibbleInd_pos hnu₀]
            exact Finset.single_le_sum
              (f := fun u ↦ nibbleInd (¬ nibbleDegGood H X D_cur ε_cur u))
              (fun _ _ ↦ nibbleInd_nonneg _) hu₀
          have hp0 : 0 ≤ (1 - q) ^ #(nibbleEdgeNbrAct H X e) := pow_nonneg (by linarith) _
          have hp1 : (1 - q) ^ #(nibbleEdgeNbrAct H X e) ≤ 1 := pow_le_one₀ (by linarith)
            (by linarith)
          have hexp0 : 0 ≤ Real.exp (-((t : ℝ) * η)) := Real.exp_nonneg _
          exact ⟨by linarith, by linarith⟩
      · rw [nibbleInd_neg heX, zero_mul, mul_zero]
        have hsum0 : 0 ≤ ∑ u ∈ e, nibbleInd (¬ nibbleDegGood H X D_cur ε_cur u) :=
          Finset.sum_nonneg fun _ _ ↦ nibbleInd_nonneg _
        exact ⟨by linarith, by linarith⟩
  rw [nibbleExpect_succ]
  have hlo := nibbleExpect_mono hq0_all hq1_all r fun ω ↦ (hpt_bounds ω).1
  have hhi := nibbleExpect_mono hq0_all hq1_all r fun ω ↦ (hpt_bounds ω).2
  rw [nibbleExpect_sub, nibbleExpect_const_mul, nibbleExpect_add, nibbleExpect_const,
    nibbleExpect_sum] at hlo
  rw [nibbleExpect_add, nibbleExpect_const_mul, nibbleExpect_add, nibbleExpect_const,
    nibbleExpect_sum] at hhi
  have hbad_sum : ∑ u ∈ e,
      nibbleExpect q_seq r (fun ω ↦
        nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) D_cur ε_cur u)) ≤
      (t : ℝ) * p_bad := by
    calc ∑ u ∈ e, nibbleExpect q_seq r
            (fun ω ↦ nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H r ω) D_cur ε_cur u))
        ≤ ∑ _u ∈ e, p_bad := Finset.sum_le_sum fun u _ ↦ ih_good u
      _ = (t : ℝ) * p_bad := by simp [hcard_e]
  rw [← hξ_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma roundMatching_edge_prob_bounds [Fintype V] (ht : 1 ≤ t)
    {H : UniformHypergraph t V} {D δ : ℝ} {r : ℕ}
    (hD : 0 < D) (hδ1 : δ ≤ 1)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    {q_seq : ℕ → ℝ} (hq0_all : ∀ s, 0 ≤ q_seq s) (hq1_all : ∀ s, q_seq s ≤ 1)
    {e : Finset V} (he : e ∈ H.edges) :
    (1 - 2 * (t : ℝ) * D * q_seq r) * q_seq r *
        nibbleExpect q_seq r (fun ω ↦ nibbleInd (e ⊆ nibbleActiveVerts H r ω)) ≤
      nibbleExpect q_seq (r + 1)
        (fun ω ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω.1) ω.2)) ∧
    nibbleExpect q_seq (r + 1)
        (fun ω ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω.1) ω.2)) ≤
      q_seq r * nibbleExpect q_seq r (fun ω ↦ nibbleInd (e ⊆ nibbleActiveVerts H r ω)) := by
  have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
  have hq0 : 0 ≤ q_seq r := hq0_all r
  have hq1 : q_seq r ≤ 1 := hq1_all r
  have hpt : ∀ ω : NibbleSpace ↥H.edges r,
      roundExpect (q_seq r) (fun σ ↦
        nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ)) =
        nibbleInd (e ⊆ nibbleActiveVerts H r ω) *
          (q_seq r * (1 - q_seq r) ^ #((nibbleEdgeNbrAct H (nibbleActiveVerts H r ω) e).erase e)) :=
    fun ω ↦ by
      let X := nibbleActiveVerts H r ω
      by_cases heX : e ⊆ X
      · have heNbr : e ∈ nibbleEdgeNbrAct H X e :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he, heX⟩,
            Finset.not_disjoint_iff.mpr ⟨hne.choose, hne.choose_spec, hne.choose_spec⟩⟩
        have hiff : (fun σ : ↥H.edges → Bool ↦ nibbleInd (e ∈ nibbleRoundMatching H X σ)) =
            fun σ ↦ nibbleInd (nibbleCoinAt H σ e = true ∧
              ∀ f ∈ (nibbleEdgeNbrAct H X e).erase e, nibbleCoinAt H σ f = false) :=
          funext fun σ ↦ congrArg nibbleInd <| propext <| by
            simp only [nibbleRoundMatching_def, Finset.mem_filter]
            simp only [nibbleSampledEdges_def, nibbleEdgeNbrAct_def, nibbleActEdges_def,
              Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨⟨_, _⟩, hce⟩, hdisj⟩
              refine ⟨hce, fun f ⟨hfne, hfX, hnd⟩ ↦ ?_⟩
              by_contra hcf
              exact hnd (hdisj f ⟨hfX, Bool.eq_true_of_not_eq_false hcf⟩ hfne)
            · rintro ⟨hce, hall⟩
              refine ⟨⟨⟨he, heX⟩, hce⟩, fun f ⟨hfX, hcf⟩ hfne ↦ ?_⟩
              by_contra hnd
              exact Bool.false_ne_true ((hall f ⟨hfne, hfX, hnd⟩).symm.trans hcf)
        change roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ∈ nibbleRoundMatching H X σ)) = _
        rw [hiff,
          roundExpect_nibbleCoinAt_single_true H (q_seq r) (nibbleEdgeNbrAct_subset_edges H X e)
            heNbr,
          nibbleInd_pos heX, one_mul]
      · have hzero :
            (fun σ : ↥H.edges → Bool ↦ nibbleInd (e ∈ nibbleRoundMatching H X σ)) = fun _ ↦ 0 :=
          funext fun σ ↦ nibbleInd_neg fun hm ↦ heX (nibbleRoundMatching_subset_X hm)
        change roundExpect (q_seq r) (fun σ ↦ nibbleInd (e ∈ nibbleRoundMatching H X σ)) = _
        rw [hzero, roundExpect_const, nibbleInd_neg heX, zero_mul]
  have hpt_bounds : ∀ ω : NibbleSpace ↥H.edges r,
      ((1 - 2 * (t : ℝ) * D * q_seq r) * q_seq r) * nibbleInd (e ⊆ nibbleActiveVerts H r ω) ≤
        roundExpect (q_seq r)
          (fun σ ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ)) ∧
      roundExpect (q_seq r)
          (fun σ ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ)) ≤
        q_seq r * nibbleInd (e ⊆ nibbleActiveVerts H r ω) := fun ω ↦ by
    rw [hpt ω]
    let X := nibbleActiveVerts H r ω
    let m := #((nibbleEdgeNbrAct H X e).erase e)
    have hm_le : (m : ℝ) ≤ 2 * (t : ℝ) * D := by
      have hsub : (nibbleEdgeNbrAct H X e).erase e ⊆ e.biUnion H.incEdges := fun f hf ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hf).2 with ⟨hfX, hnd⟩
        rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hye, hyf⟩
        exact Finset.mem_biUnion.mpr
          ⟨y, hye, mem_incEdges_iff.mpr ⟨(Finset.mem_filter.mp hfX).1, hyf⟩⟩
      exact (show (m : ℝ) ≤ (#(e.biUnion H.incEdges) : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_biUnion_incEdges_le hD hδ1 hdeg he)
    have hpow_lo : 1 - 2 * (t : ℝ) * D * q_seq r ≤ (1 - q_seq r) ^ m :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hm_le hq0) 1).trans (bernoulli_pow_ge hq1 m)
    have hpow_hi : (1 - q_seq r) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hp_nn : 0 ≤ nibbleInd (e ⊆ X) * q_seq r := mul_nonneg (nibbleInd_nonneg _) hq0
    refine ⟨?_, ?_⟩
    · calc ((1 - 2 * (t : ℝ) * D * q_seq r) * q_seq r) * nibbleInd (e ⊆ X)
          = (nibbleInd (e ⊆ X) * q_seq r) * (1 - 2 * (t : ℝ) * D * q_seq r) := by ring
        _ ≤ (nibbleInd (e ⊆ X) * q_seq r) * (1 - q_seq r) ^ m :=
            mul_le_mul_of_nonneg_left hpow_lo hp_nn
        _ = nibbleInd (e ⊆ X) * (q_seq r * (1 - q_seq r) ^ m) := by ring
    · calc nibbleInd (e ⊆ X) * (q_seq r * (1 - q_seq r) ^ m)
          = (nibbleInd (e ⊆ X) * q_seq r) * (1 - q_seq r) ^ m := by ring
        _ ≤ (nibbleInd (e ⊆ X) * q_seq r) * 1 := mul_le_mul_of_nonneg_left hpow_hi hp_nn
        _ = q_seq r * nibbleInd (e ⊆ X) := by ring
  rw [nibbleExpect_succ]
  dsimp only
  have hlo := (nibbleExpect_mono hq0_all hq1_all r fun ω ↦ (hpt_bounds ω).1).trans_eq'
    (nibbleExpect_const_mul _ _ _ _)
  have hhi := (nibbleExpect_mono hq0_all hq1_all r fun ω ↦ (hpt_bounds ω).2).trans_eq
    (nibbleExpect_const_mul _ _ _ _)
  exact ⟨hlo, hhi⟩

private lemma nibbleExpect_accMatching_eq_sum [Fintype V] (ht : 1 ≤ t)
    {H : UniformHypergraph t V} (q_seq : ℕ → ℝ) {e : Finset V} (he : e ∈ H.edges) :
    ∀ T : ℕ, nibbleExpect q_seq T (fun w ↦ nibbleInd (e ∈ nibbleAccMatching H T w)) =
      ∑ r ∈ Finset.range T,
        nibbleExpect q_seq (r + 1)
          (fun w ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r w.1) w.2))
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty, nibbleExpect_zero, nibbleAccMatching_zero,
        Finset.notMem_empty, nibbleInd_neg, not_false_eq_true]
  | r + 1 => by
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
      have hpt : ∀ (ω : NibbleSpace ↥H.edges r) (σ : ↥H.edges → Bool),
          nibbleInd (e ∈ nibbleAccMatching H (r + 1) (ω, σ)) =
            nibbleInd (e ∈ nibbleAccMatching H r ω) +
              nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ) := fun ω σ ↦ by
        rw [nibbleAccMatching_succ]
        have hnot_both :
            ¬ (e ∈ nibbleAccMatching H r ω ∧
              e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ) := by
          rintro ⟨h1, h2⟩
          exact Finset.disjoint_left.mp (disjoint_nibbleAccMatching_nibbleActiveVerts H r ω)
            (Finset.mem_biUnion.mpr ⟨e, h1, hne.choose_spec⟩)
            (nibbleRoundMatching_subset_X h2 hne.choose_spec)
        by_cases h1 : e ∈ nibbleAccMatching H r ω <;>
          by_cases h2 : e ∈ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ
        · exact (hnot_both ⟨h1, h2⟩).elim
        · simp [h1, h2, nibbleInd_pos, nibbleInd_neg]
        · simp [h1, h2, nibbleInd_pos, nibbleInd_neg]
        · simp [h1, h2, nibbleInd_neg]
      have hsplit :
          nibbleExpect q_seq (r + 1) (fun w ↦ nibbleInd (e ∈ nibbleAccMatching H (r + 1) w)) =
          nibbleExpect q_seq r (fun ω ↦ nibbleInd (e ∈ nibbleAccMatching H r ω)) +
            nibbleExpect q_seq (r + 1)
              (fun w ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r w.1) w.2)) := by
        rw [nibbleExpect_succ, nibbleExpect_succ]
        dsimp only
        simp_rw [hpt, roundExpect_add, roundExpect_const]
        rw [nibbleExpect_add]
      rw [Finset.sum_range_succ, ← nibbleExpect_accMatching_eq_sum ht q_seq he r, hsplit]

/-- **Two-sided per-edge inclusion probability of the multi-round Rödl nibble**: for every
uniformity `t ≥ 2` and accuracy `α ∈ (0, 1)`, there exist `T ≥ 1`, `D₀ ≥ 4`, and `δ ∈ (0, 1)` such
that on any finite `t`-uniform hypergraph `H` and `D ≥ D₀` with vertex degrees in
`[(1 - δ) D, (1 + δ) D]` and distinct-vertex pair codegrees at most `δ D`, there exists a
round-probability schedule `q_seq : ℕ → ℝ` in `[0, 1]` under which every `e ∈ H.edges` enters
`rodlNibbleMatching H T ω` with probability in `[(1 - α) / D, (1 + α) / D]`. -/
theorem exists_rodlNibble_edge_prob_bounds (t : ℕ) (ht : 2 ≤ t) (α : ℝ) (hα0 : 0 < α)
    (_hα1 : α < 1) :
    ∃ (T : ℕ) (D₀ δ : ℝ), 1 ≤ T ∧ 4 ≤ D₀ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph t V) {D : ℝ},
        D₀ ≤ D →
        (∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D) →
        ∃ q_seq : ℕ → ℝ, (∀ r, 0 ≤ q_seq r ∧ q_seq r ≤ 1) ∧
          ∀ e ∈ H.edges,
            (1 - α) / D ≤ (rodlNibbleMeasure H T q_seq).real {ω | e ∈ rodlNibbleMatching H T ω} ∧
            (rodlNibbleMeasure H T q_seq).real {ω | e ∈ rodlNibbleMatching H T ω} ≤
              (1 + α) / D := by
  have ht1 : 1 ≤ t := by omega
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = max 1 (Real.log (4 / α)) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM_eq ▸ le_max_left _ _
  have _hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hexp_M : Real.exp (-M) ≤ α / 4 := by
    have hlog : Real.log (4 / α) ≤ M := hM_eq ▸ le_max_right _ _
    have h4a_pos : 0 < 4 / α := by positivity
    calc Real.exp (-M) ≤ Real.exp (-Real.log (4 / α)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (4 / α)))⁻¹ := Real.exp_neg _
      _ = (4 / α)⁻¹ := by rw [Real.exp_log h4a_pos]
      _ = α / 4 := inv_div 4 α
  obtain ⟨E_bound, hEb_eq⟩ : ∃ E_bound : ℝ, E_bound = Real.exp ((t : ℝ) * (M + 1)) := ⟨_, rfl⟩
  have hEb_pos : 0 < E_bound := hEb_eq ▸ Real.exp_pos _
  obtain ⟨η, hη_eq⟩ : ∃ η : ℝ, η = min (1 / (10 * (t : ℝ)))
      (min (α / 8) (α / (32 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη_eq]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_t10 : 10 * (t : ℝ) * η ≤ 1 := by
    have hle : η ≤ 1 / (10 * (t : ℝ)) := hη_eq ▸ min_le_left _ _
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [ht_pos.ne'])
  have hη_half : η ≤ 1 / 2 := by nlinarith only [ht2, hη_t10, hη0]
  have hη_a8 : η ≤ α / 8 := hη_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη_quad : 4 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2 * η ≤ α / 8 := by
    have hle : η ≤ α / (32 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2) :=
      hη_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hden_ne : (32 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2) ≠ 0 := by positivity
    calc 4 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2 * η
        ≤ 4 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2 *
            (α / (32 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = α / 8 := by field_simp [hden_ne]; ring
  obtain ⟨T, hT_eq⟩ : ∃ T : ℕ, T = max 1 ⌈M / η⌉₊ := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT_eq ▸ le_max_left _ _
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hTη_lo : M ≤ (T : ℝ) * η := by
    have hceil : M / η ≤ (⌈M / η⌉₊ : ℝ) := Nat.le_ceil _
    have hT_ge : (⌈M / η⌉₊ : ℝ) ≤ (T : ℝ) := hT_eq ▸ by exact_mod_cast le_max_right 1 ⌈M / η⌉₊
    exact (div_le_iff₀ hη0).mp (hceil.trans hT_ge)
  have hTη_hi : (T : ℝ) * η ≤ M + 1 := by
    rcases le_total ⌈M / η⌉₊ 1 with hle1 | hge1
    · have hTeq : T = 1 := hT_eq.trans (max_eq_left hle1)
      rw [hTeq, Nat.cast_one, one_mul]
      linarith
    · have hTeq : T = ⌈M / η⌉₊ := hT_eq.trans (max_eq_right hge1)
      have hlt : (T : ℝ) ≤ M / η + 1 := by
        rw [hTeq]
        exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ M / η)).le
      calc (T : ℝ) * η ≤ (M / η + 1) * η := mul_le_mul_of_nonneg_right hlt hη0.le
        _ = M + η := by rw [add_mul, div_mul_cancel₀ _ hη0.ne', one_mul]
        _ ≤ M + 1 := by linarith
  have hexp_Tη : Real.exp (-(T : ℝ) * η) ≤ α / 4 :=
    (Real.exp_le_exp.mpr (by linarith)).trans hexp_M
  obtain ⟨E_max, hEmax_eq⟩ : ∃ E_max : ℝ,
      E_max = Real.exp ((T : ℝ) * (((t - 1 : ℕ) : ℝ) * η)) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E_max := hEmax_eq ▸ Real.one_le_exp (by positivity)
  have hE_pos : 0 < E_max := zero_lt_one.trans_le hE1
  have hE_le_bound : E_max ≤ E_bound := by
    rw [hEmax_eq, hEb_eq]
    refine Real.exp_le_exp.mpr ?_
    have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
    calc (T : ℝ) * (((t - 1 : ℕ) : ℝ) * η) = ((t - 1 : ℕ) : ℝ) * ((T : ℝ) * η) := by ring
      _ ≤ (t : ℝ) * (M + 1) := mul_le_mul ht1_le hTη_hi (by positivity) (by positivity)
  obtain ⟨K₁, hK_eq⟩ : ∃ K₁ : ℝ, K₁ = 3 * (t : ℝ) ^ 2 * E_max := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₁ := by rw [hK_eq]; positivity
  obtain ⟨C_eps, hCeps_eq⟩ : ∃ C_eps : ℝ, C_eps = (2 : ℝ) ^ T * (3 * K₁ + 2) := ⟨_, rfl⟩
  have hC_eps_pos : 0 < C_eps := by rw [hCeps_eq]; positivity
  obtain ⟨θ_denom, hθd_eq⟩ : ∃ θ_denom : ℝ,
      θ_denom = 32 * (T : ℝ) ^ 2 * η * E_max * (t : ℝ) * η * C_eps + 1 := ⟨_, rfl⟩
  have hθ_denom_pos : 0 < θ_denom := by rw [hθd_eq]; positivity
  obtain ⟨θ, hθ_eq⟩ : ∃ θ : ℝ,
      θ = min (1 / 8) (min (1 / (4 * (K₁ + 1))) (min (1 / (4 * C_eps)) (α / θ_denom))) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ_eq]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hθ_le : θ ≤ 1 / 8 := hθ_eq ▸ min_le_left _ _
  have hKθ : K₁ * θ ≤ 1 / 4 := by
    have hle : θ ≤ 1 / (4 * (K₁ + 1)) := hθ_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
    calc K₁ * θ ≤ (K₁ + 1) * (1 / (4 * (K₁ + 1))) :=
          mul_le_mul (by linarith) hle hθ0.le (by positivity)
      _ = 1 / 4 := by field_simp [show K₁ + 1 ≠ 0 by positivity]
  have hC_eps_θ : C_eps * θ ≤ 1 / 4 := by
    have hle : θ ≤ 1 / (4 * C_eps) :=
      hθ_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_eps * θ ≤ C_eps * (1 / (4 * C_eps)) := mul_le_mul_of_nonneg_left hle hC_eps_pos.le
      _ = 1 / 4 := by field_simp [hC_eps_pos.ne']
  have hθ_err : (T : ℝ) ^ 2 * η * E_max * (2 * (t : ℝ) * η * (C_eps * θ)) ≤ α / 16 := by
    have hle : θ ≤ α / θ_denom :=
      hθ_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hprod_le : 32 * (T : ℝ) ^ 2 * η * E_max * (t : ℝ) * η * C_eps * θ ≤ α := by
      calc 32 * (T : ℝ) ^ 2 * η * E_max * (t : ℝ) * η * C_eps * θ
          ≤ θ_denom * (α / θ_denom) := mul_le_mul (by rw [hθd_eq]; linarith) hle hθ0.le
            hθ_denom_pos.le
        _ = α := mul_div_cancel₀ α hθ_denom_pos.ne'
    linarith
  obtain ⟨A, hA_eq⟩ : ∃ A : ℝ, A = 1 + 1 / θ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA_eq]; linarith [div_pos zero_lt_one hθ0]
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = 4 * (t : ℝ) ^ 2 * E_max ^ 3 / θ ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB_eq]; positivity
  obtain ⟨C_prob, hCp_eq⟩ : ∃ C_prob : ℝ, C_prob = (T : ℝ) * A ^ T * B := ⟨_, rfl⟩
  have hC_prob0 : 0 ≤ C_prob := by rw [hCp_eq]; positivity
  obtain ⟨δ_denom, hδd_eq⟩ : ∃ δ_denom : ℝ, δ_denom =
      16 * (T : ℝ) ^ 2 * η * E_max * (2 * (t : ℝ) ^ 2 * η * E_max + (t : ℝ) * C_prob) + 1 :=
    ⟨_, rfl⟩
  have hδ_denom_pos : 0 < δ_denom := by rw [hδd_eq]; positivity
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ,
      δ = min θ (min (1 / (4 * (t : ℝ) ^ 2 * η * E_max + 1)) (α / δ_denom)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_eq]; exact lt_min hθ0 (lt_min (by positivity) (by positivity))
  have hδ_le_θ : δ ≤ θ := hδ_eq ▸ min_le_left _ _
  have hδ_lt1 : δ < 1 := hδ_le_θ.trans_lt (hθ_le.trans_lt (by norm_num))
  have hδ_prod : (t : ℝ) ^ 2 * η * E_max * δ ≤ 1 / 4 := by
    have hle : δ ≤ 1 / (4 * (t : ℝ) ^ 2 * η * E_max + 1) :=
      hδ_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hden_pos : 0 < 4 * (t : ℝ) ^ 2 * η * E_max + 1 := by positivity
    calc (t : ℝ) ^ 2 * η * E_max * δ
        ≤ ((4 * (t : ℝ) ^ 2 * η * E_max + 1) / 4) *
            (1 / (4 * (t : ℝ) ^ 2 * η * E_max + 1)) :=
          mul_le_mul (by linarith) hle hδ0.le (by positivity)
      _ = 1 / 4 := by field_simp [hden_pos.ne']
  have hδ_err : (T : ℝ) ^ 2 * η * E_max *
      (2 * (t : ℝ) ^ 2 * η * E_max * δ + (t : ℝ) * (C_prob * δ)) ≤ α / 16 := by
    have hle : δ ≤ α / δ_denom := hδ_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hprod_le : 16 * (T : ℝ) ^ 2 * η * E_max *
        (2 * (t : ℝ) ^ 2 * η * E_max + (t : ℝ) * C_prob) * δ ≤ α := by
      calc 16 * (T : ℝ) ^ 2 * η * E_max *
              (2 * (t : ℝ) ^ 2 * η * E_max + (t : ℝ) * C_prob) * δ
          ≤ δ_denom * (α / δ_denom) := mul_le_mul (by rw [hδd_eq]; linarith) hle hδ0.le
            hδ_denom_pos.le
        _ = α := mul_div_cancel₀ α hδ_denom_pos.ne'
    linarith
  obtain ⟨D₀, hD₀_eq⟩ : ∃ D₀ : ℝ, D₀ = max (4 * E_max) (1 / θ) := ⟨_, rfl⟩
  have hD₀_4 : 4 ≤ D₀ := by
    rw [hD₀_eq]
    exact (show (4 : ℝ) ≤ 4 * E_max by linarith).trans (le_max_left _ _)
  refine ⟨T, D₀, δ, hT1, hD₀_4, hδ0, hδ_lt1, fun {V} _ _ H {D} hD_ge hdeg hcod ↦ ?_⟩
  have hD_pos : 0 < D := by linarith
  have h4E_le_D : 4 * E_max ≤ D := (hD₀_eq ▸ le_max_left _ _).trans hD_ge
  have hinvD : 1 / D ≤ θ := by
    have h1 : 1 / θ ≤ D := (hD₀_eq ▸ le_max_right _ _).trans hD_ge
    exact (div_le_iff₀ hD_pos).mpr ((div_le_iff₀ hθ0).mp h1 |>.trans_eq (mul_comm _ _))
  have hcoll_err : 2 * (t : ℝ) * (T : ℝ) * η ^ 2 * E_max ^ 2 ≤ α / 4 := by
    have _h1 : 2 * (t : ℝ) * (T : ℝ) * η ^ 2 * E_max ^ 2 =
        2 * (t : ℝ) * ((T : ℝ) * η) * E_max ^ 2 * η := by ring
    have hM1_sq : (T : ℝ) * η ≤ (M + 1) ^ 2 := by
      have hge1 : 1 ≤ M + 1 := by linarith only [hM1]
      exact hTη_hi.trans (by nlinarith only [hge1])
    have hE_sq : E_max ^ 2 ≤ E_bound ^ 2 := pow_le_pow_left₀ hE_pos.le hE_le_bound 2
    have h2 : ((T : ℝ) * η) * E_max ^ 2 ≤ (M + 1) ^ 2 * E_bound ^ 2 :=
      mul_le_mul hM1_sq hE_sq (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (t : ℝ) by positivity)) hη0.le
    linarith [hη_quad, show 0 ≤ 4 * (t : ℝ) * (M + 1) ^ 2 * E_bound ^ 2 * η by positivity]
  obtain ⟨D_seq, hDseq_eq⟩ : ∃ D_seq : ℕ → ℝ,
      D_seq = fun (r : ℕ) ↦ D * Real.exp (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η)) := ⟨_, rfl⟩
  obtain ⟨q_seq, hqseq_eq⟩ : ∃ q_seq : ℕ → ℝ,
      q_seq = fun r ↦ if r < T then η / D_seq r else 0 := ⟨_, rfl⟩
  have hDseq_apply : ∀ r : ℕ, D_seq r = D * Real.exp (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η)) :=
    fun r ↦ congrFun hDseq_eq r
  have hqseq_apply : ∀ r : ℕ, q_seq r = if r < T then η / D_seq r else 0 :=
    fun r ↦ congrFun hqseq_eq r
  have hqseq_lt : ∀ {r : ℕ}, r < T → q_seq r = η / D_seq r := fun {r} hr ↦ by
    rw [hqseq_apply]
    split_ifs
    rfl
  have hDseq_step : ∀ r : ℕ,
      D_seq (r + 1) = D_seq r * Real.exp (-(((t - 1 : ℕ) : ℝ) * η)) := fun r ↦ by
    rw [hDseq_apply, hDseq_apply]
    push_cast
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hD_le_E_Dr : ∀ {r : ℕ}, r ≤ T → D ≤ E_max * D_seq r := fun {r} hr ↦ by
    rw [hEmax_eq, hDseq_apply]
    have hr_le : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr
    have hexp_ge1 : 1 ≤ Real.exp ((T : ℝ) * (((t - 1 : ℕ) : ℝ) * η) +
        (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η))) := by
      refine Real.one_le_exp ?_
      have hsub : 0 ≤ ((T : ℝ) - (r : ℝ)) * (((t - 1 : ℕ) : ℝ) * η) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * Real.exp ((T : ℝ) * (((t - 1 : ℕ) : ℝ) * η) +
            (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η))) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hD_pos.le
      _ = Real.exp ((T : ℝ) * (((t - 1 : ℕ) : ℝ) * η)) *
            (D * Real.exp (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η))) := by
          rw [Real.exp_add]; ring
  have hDr_ge4 : ∀ {r : ℕ}, r ≤ T → 4 ≤ D_seq r := fun {r} hr ↦ by
    have h1 := hD_le_E_Dr hr
    have h2 : 4 * E_max ≤ E_max * D_seq r := h4E_le_D.trans h1
    exact le_of_mul_le_mul_left (h2.trans_eq' (mul_comm _ _)) hE_pos
  have hq0_all : ∀ r : ℕ, 0 ≤ q_seq r := fun r ↦ by
    rw [hqseq_apply]
    split_ifs with hr
    · have hDr4 := hDr_ge4 hr.le
      exact div_nonneg hη0.le (by linarith)
    · exact le_rfl
  have hq1_all : ∀ r : ℕ, q_seq r ≤ 1 := fun r ↦ by
    rw [hqseq_apply]
    split_ifs with hr
    · have hDr4 := hDr_ge4 hr.le
      rw [div_le_one (by linarith)]
      linarith
    · exact zero_le_one
  refine ⟨q_seq, fun r ↦ ⟨hq0_all r, hq1_all r⟩, fun e he ↦ ?_⟩
  have hgood_all : ∀ r : ℕ, r ≤ T → ∀ y : V,
      nibbleExpect q_seq r
        (fun ω ↦ nibbleInd
          (¬ nibbleDegGood H (nibbleActiveVerts H r ω) (D_seq r) (nibbleEpsSeq K₁ θ r) y)) ≤
        nibbleProbSeq A B δ r := by
    intro r hr
    induction r with
    | zero =>
      intro y
      have hdg : ∀ ω : NibbleSpace ↥H.edges 0,
          nibbleDegGood H (nibbleActiveVerts H 0 ω) (D_seq 0) (nibbleEpsSeq K₁ θ 0) y :=
        fun ω _ ↦ by
          have hinc_eq : nibbleIncAct H (nibbleActiveVerts H 0 ω) y = H.incEdges y := by
            ext f
            simp [nibbleActiveVerts_zero, nibbleIncAct_def, nibbleActEdges_def, mem_incEdges_iff]
          rw [hinc_eq, ← degree_def, hDseq_apply, nibbleEpsSeq_zero]
          simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, abs_le]
          obtain ⟨hlo, hhi⟩ := hdeg y
          exact ⟨by nlinarith only [hlo, hδ_le_θ, hD_pos],
            by nlinarith only [hhi, hδ_le_θ, hD_pos]⟩
      have hzero : (fun ω : NibbleSpace ↥H.edges 0 ↦
          nibbleInd (¬ nibbleDegGood H (nibbleActiveVerts H 0 ω)
            (D_seq 0) (nibbleEpsSeq K₁ θ 0) y)) = fun _ ↦ 0 :=
        funext fun ω ↦ nibbleInd_neg (not_not.mpr (hdg ω))
      rw [hzero, nibbleExpect_const, nibbleProbSeq_zero]
    | succ r ih =>
      intro y
      have hr_lt : r < T := Nat.lt_of_succ_le hr
      have hqr : q_seq r = η / D_seq r := hqseq_lt hr_lt
      have hε_le : nibbleEpsSeq K₁ θ r ≤ 1 / 4 := by
        calc nibbleEpsSeq K₁ θ r ≤ (2 : ℝ) ^ r * (3 * K₁ + 2) * θ := nibbleEpsSeq_upper hK0 hθ0.le r
          _ ≤ (2 : ℝ) ^ T * (3 * K₁ + 2) * θ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num) hr_lt.le) (by positivity)) hθ0.le
          _ = C_eps * θ := by rw [hCeps_eq]
          _ ≤ 1 / 4 := hC_eps_θ
      exact nibble_step_good ht hD_pos hδ0 hδ_le_θ hinvD hη0 hη_t10 hE1 hK_eq hθ0 hθ_le hKθ
        hA_eq hB_eq hdeg hcod (hDr_ge4 hr_lt.le) (hD_le_E_Dr hr_lt.le) (hDr_ge4 hr)
        (hD_le_E_Dr hr) hqr (hDseq_step r) hq0_all hq1_all hε_le (ih hr_lt.le) y
  obtain ⟨ξ_step, hξs_eq⟩ : ∃ ξ_step : ℝ, ξ_step =
      2 * ((t : ℝ) * η * (C_eps * θ) + (t : ℝ) ^ 2 * η * E_max * δ + 2 * (t : ℝ) * η ^ 2) +
        (t : ℝ) * (C_prob * δ) := ⟨_, rfl⟩
  have hξ_pos : 0 ≤ ξ_step := by rw [hξs_eq]; positivity
  let S_e : ℕ → ℝ := fun r ↦ nibbleExpect q_seq r (fun ω ↦ nibbleInd (e ⊆ nibbleActiveVerts H r ω))
  have hS_approx : ∀ r : ℕ, r ≤ T →
      |S_e r - Real.exp (-(r : ℝ) * ((t : ℝ) * η))| ≤ (r : ℝ) * ξ_step := by
    intro r hr
    induction r with
    | zero =>
      have hone : (fun ω : NibbleSpace ↥H.edges 0 ↦
          nibbleInd (e ⊆ nibbleActiveVerts H 0 ω)) = fun _ ↦ 1 :=
        funext fun _ ↦ nibbleInd_pos (Finset.subset_univ e)
      dsimp only [S_e]
      rw [hone, nibbleExpect_one]
      simp
    | succ r ih =>
      have hr_lt : r < T := Nat.lt_of_succ_le hr
      have hqr : q_seq r = η / D_seq r := hqseq_lt hr_lt
      have hε_bound : nibbleEpsSeq K₁ θ r ≤ C_eps * θ := by
        calc nibbleEpsSeq K₁ θ r ≤ (2 : ℝ) ^ r * (3 * K₁ + 2) * θ := nibbleEpsSeq_upper hK0 hθ0.le r
          _ ≤ C_eps * θ := by
              rw [hCeps_eq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr_lt.le)
                  (by positivity)) hθ0.le
      have hp_bound : nibbleProbSeq A B δ r ≤ C_prob * δ := by
        calc nibbleProbSeq A B δ r ≤ (r : ℝ) * A ^ r * B * δ :=
              nibbleProbSeq_upper hA1 hB0 hδ0.le r
          _ ≤ C_prob * δ := by
              rw [hCp_eq]
              have hrT : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr_lt.le
              have hArT : A ^ r ≤ A ^ T := pow_le_pow_right₀ hA1 hr_lt.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul hrT hArT (pow_nonneg (zero_le_one.trans hA1) r) hT_pos.le) hB0)
                hδ0.le
      have hstep := edge_surv_step_bounds ht hD_pos hδ0 hη0 hη_t10 hE1 (hDr_ge4 hr_lt.le)
        (hD_le_E_Dr hr_lt.le) (hθ0.le.trans (nibbleEpsSeq_pos hK0 hθ0 r))
        (hε_bound.trans hC_eps_θ) hδ_prod hcod hqr hq0_all hq1_all
        (nibbleProbSeq_nonneg (zero_le_one.trans hA1) hB0 hδ0.le r)
        (hgood_all r hr_lt.le) he
      have hstep_ξ : |S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * S_e r| ≤ ξ_step :=
        hstep.trans (by
          rw [hξs_eq]
          linarith only [mul_le_mul_of_nonneg_left hε_bound (show 0 ≤ (t : ℝ) * η by positivity),
            mul_le_mul_of_nonneg_left hp_bound ht_pos.le])
      have hexp_le1 : Real.exp (-((t : ℝ) * η)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ (t : ℝ) * η by positivity])
      have hexp_split : Real.exp (-((r + 1 : ℕ) : ℝ) * ((t : ℝ) * η)) =
          Real.exp (-((t : ℝ) * η)) * Real.exp (-(r : ℝ) * ((t : ℝ) * η)) := by
        push_cast
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split]
      have htri : |S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * Real.exp (-(r : ℝ) * ((t : ℝ) * η))| ≤
          |S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * S_e r| +
            Real.exp (-((t : ℝ) * η)) * |S_e r - Real.exp (-(r : ℝ) * ((t : ℝ) * η))| := by
        calc |S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * Real.exp (-(r : ℝ) * ((t : ℝ) * η))|
            = |(S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * S_e r) +
                Real.exp (-((t : ℝ) * η)) * (S_e r - Real.exp (-(r : ℝ) * ((t : ℝ) * η)))| := by
              congr 1; ring
          _ ≤ |S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * S_e r| +
                |Real.exp (-((t : ℝ) * η)) * (S_e r - Real.exp (-(r : ℝ) * ((t : ℝ) * η)))| :=
              abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have ih_r := ih hr_lt.le
      calc |S_e (r + 1) - Real.exp (-((t : ℝ) * η)) * Real.exp (-(r : ℝ) * ((t : ℝ) * η))|
          ≤ ξ_step + 1 * ((r : ℝ) * ξ_step) :=
            htri.trans (add_le_add hstep_ξ
              (mul_le_mul hexp_le1 ih_r (abs_nonneg _) zero_le_one))
        _ = ((r + 1 : ℕ) : ℝ) * ξ_step := by push_cast; ring
  have hmeas_eq : (rodlNibbleMeasure H T q_seq).real {ω | e ∈ rodlNibbleMatching H T ω} =
      ∑ r ∈ Finset.range T,
        nibbleExpect q_seq (r + 1)
          (fun w ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r w.1) w.2)) := by
    rw [rodlNibbleMeasure_real_eq_nibbleExpect H T hq0_all hq1_all]
    have hcongr : (fun w : NibbleSpace ↥H.edges T ↦
        nibbleInd (ofNibbleSpace T w ∈ {ω | e ∈ rodlNibbleMatching H T ω})) =
        fun w ↦ nibbleInd (e ∈ nibbleAccMatching H T w) :=
      funext fun w ↦ by simp [rodlNibbleMatching_def, toNibbleSpace_ofNibbleSpace]
    rw [hcongr, nibbleExpect_accMatching_eq_sum ht1 q_seq he T]
  rw [hmeas_eq]
  have hq_exp_cancel : ∀ {r : ℕ}, r < T →
      q_seq r * Real.exp (-(r : ℝ) * ((t : ℝ) * η)) = (1 / D) * (η * Real.exp (-(r : ℝ) * η)) := by
    intro r hr
    rw [hqseq_lt hr, hDseq_apply]
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
    have hexp : Real.exp (-(r : ℝ) * ((t : ℝ) * η)) =
        Real.exp (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η)) * Real.exp (-(r : ℝ) * η) := by
      rw [hsub, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    have hDX_ne : D * Real.exp (-(r : ℝ) * (((t - 1 : ℕ) : ℝ) * η)) ≠ 0 :=
      mul_ne_zero hD_pos.ne' (Real.exp_pos _).ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hDX_ne hD_pos.ne']
    ring
  have hq_upper : ∀ {r : ℕ}, r < T → q_seq r ≤ η * E_max / D := fun {r} hr ↦ by
    rw [hqseq_lt hr]
    have hDr_pos : 0 < D_seq r := by linarith [hDr_ge4 hr.le]
    rw [div_le_div_iff₀ hDr_pos hD_pos]
    have h1 := mul_le_mul_of_nonneg_left (hD_le_E_Dr hr.le) hη0.le
    linarith
  have hξ_total : (T : ℝ) ^ 2 * η * E_max * ξ_step ≤ α / 4 := by
    have hquad_step : (T : ℝ) ^ 2 * η * E_max * (4 * (t : ℝ) * η ^ 2) ≤ α / 8 := by
      have _h1 : (T : ℝ) ^ 2 * η * E_max * (4 * (t : ℝ) * η ^ 2) =
          4 * (t : ℝ) * ((T : ℝ) * η) ^ 2 * E_max * η := by ring
      have hE_le_sq : E_max ≤ E_bound ^ 2 :=
        (show E_max ≤ E_max ^ 2 by nlinarith only [hE1]).trans
          (pow_le_pow_left₀ hE_pos.le hE_le_bound 2)
      have h2 : ((T : ℝ) * η) ^ 2 * E_max ≤ (M + 1) ^ 2 * E_bound ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hTη_hi 2) hE_le_sq hE_pos.le (by positivity)
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (t : ℝ) by positivity)) hη0.le
      linarith
    rw [hξs_eq]
    linarith [hθ_err, hδ_err, hquad_step]
  obtain ⟨hsum_lo, hsum_hi⟩ := sum_eta_exp_neg_bounds hη0 hη_half T
  refine ⟨?_, ?_⟩
  · have hterm_lo : ∀ r ∈ Finset.range T,
        (1 / D) * (η * Real.exp (-(r : ℝ) * η) - η * E_max * (T : ℝ) * ξ_step -
            2 * (t : ℝ) * η ^ 2 * E_max ^ 2) ≤
          nibbleExpect q_seq (r + 1)
            (fun w ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r w.1) w.2)) := by
      intro r hr_mem
      have hr : r < T := Finset.mem_range.mp hr_mem
      have hrm_lo := (roundMatching_edge_prob_bounds ht1 hD_pos hδ_lt1.le hdeg hq0_all hq1_all he
        (r := r)).1
      have hSr_nn : 0 ≤ S_e r :=
        nibbleExpect_nonneg hq0_all hq1_all r fun _ ↦ nibbleInd_nonneg _
      have hSr_le1 : S_e r ≤ 1 :=
        (nibbleExpect_mono hq0_all hq1_all r fun _ ↦ nibbleInd_le_one _).trans_eq
          (nibbleExpect_one q_seq r)
      have hSr_lo : Real.exp (-(r : ℝ) * ((t : ℝ) * η)) - (T : ℝ) * ξ_step ≤ S_e r := by
        have h1 := (abs_le.mp (hS_approx r hr.le)).1
        have hrT : (r : ℝ) * ξ_step ≤ (T : ℝ) * ξ_step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hξ_pos
        linarith
      have hqSr_lo : (1 / D) * (η * Real.exp (-(r : ℝ) * η) - η * E_max * (T : ℝ) * ξ_step) ≤
          q_seq r * S_e r := by
        have h1 := mul_le_mul_of_nonneg_left hSr_lo (hq0_all r)
        rw [mul_sub, hq_exp_cancel hr] at h1
        have h2 : q_seq r * ((T : ℝ) * ξ_step) ≤ (1 / D) * (η * E_max * (T : ℝ) * ξ_step) :=
          (mul_le_mul_of_nonneg_right (hq_upper hr) (by positivity)).trans_eq (by ring)
        linarith
      have hcoll_term : 2 * (t : ℝ) * D * (q_seq r) ^ 2 * S_e r ≤
          (1 / D) * (2 * (t : ℝ) * η ^ 2 * E_max ^ 2) := by
        have hq2 : (q_seq r) ^ 2 ≤ (η * E_max / D) ^ 2 :=
          pow_le_pow_left₀ (hq0_all r) (hq_upper hr) 2
        calc 2 * (t : ℝ) * D * (q_seq r) ^ 2 * S_e r
            ≤ 2 * (t : ℝ) * D * (η * E_max / D) ^ 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq2 (by positivity)) hSr_le1 hSr_nn
                (by positivity)
          _ = (1 / D) * (2 * (t : ℝ) * η ^ 2 * E_max ^ 2) := by
              field_simp [hD_pos.ne']
      have hexpand : (1 - 2 * (t : ℝ) * D * q_seq r) * q_seq r * S_e r =
          q_seq r * S_e r - 2 * (t : ℝ) * D * (q_seq r) ^ 2 * S_e r := by ring
      dsimp only [S_e] at hexpand hqSr_lo hcoll_term
      linarith
    have hsum_term := Finset.sum_le_sum hterm_lo
    rw [← Finset.mul_sum] at hsum_term
    have hsum_inner : ∑ r ∈ Finset.range T,
        (η * Real.exp (-(r : ℝ) * η) - η * E_max * (T : ℝ) * ξ_step -
          2 * (t : ℝ) * η ^ 2 * E_max ^ 2) =
        (∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η)) -
          (T : ℝ) ^ 2 * η * E_max * ξ_step -
          2 * (t : ℝ) * (T : ℝ) * η ^ 2 * E_max ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hsum_inner] at hsum_term
    have hnum_lo : 1 - α ≤ (∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η)) -
        (T : ℝ) ^ 2 * η * E_max * ξ_step -
        2 * (t : ℝ) * (T : ℝ) * η ^ 2 * E_max ^ 2 := by
      linarith [hexp_Tη, hξ_total, hcoll_err]
    calc (1 - α) / D = (1 / D) * (1 - α) := by ring
      _ ≤ (1 / D) * ((∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η)) -
            (T : ℝ) ^ 2 * η * E_max * ξ_step -
            2 * (t : ℝ) * (T : ℝ) * η ^ 2 * E_max ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_lo (by positivity)
      _ ≤ _ := hsum_term
  · have hterm_hi : ∀ r ∈ Finset.range T,
        nibbleExpect q_seq (r + 1)
          (fun w ↦ nibbleInd (e ∈ nibbleRoundMatching H (nibbleActiveVerts H r w.1) w.2)) ≤
          (1 / D) * (η * Real.exp (-(r : ℝ) * η) + η * E_max * (T : ℝ) * ξ_step) := by
      intro r hr_mem
      have hr : r < T := Finset.mem_range.mp hr_mem
      have hrm_hi := (roundMatching_edge_prob_bounds ht1 hD_pos hδ_lt1.le hdeg hq0_all hq1_all he
        (r := r)).2
      have hSr_hi : S_e r ≤ Real.exp (-(r : ℝ) * ((t : ℝ) * η)) + (T : ℝ) * ξ_step := by
        have h1 := (abs_le.mp (hS_approx r hr.le)).2
        have hrT : (r : ℝ) * ξ_step ≤ (T : ℝ) * ξ_step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hξ_pos
        linarith
      have hqSr_hi : q_seq r * S_e r ≤
          (1 / D) * (η * Real.exp (-(r : ℝ) * η) + η * E_max * (T : ℝ) * ξ_step) := by
        have h1 := mul_le_mul_of_nonneg_left hSr_hi (hq0_all r)
        rw [mul_add, hq_exp_cancel hr] at h1
        have h2 : q_seq r * ((T : ℝ) * ξ_step) ≤ (1 / D) * (η * E_max * (T : ℝ) * ξ_step) :=
          (mul_le_mul_of_nonneg_right (hq_upper hr) (by positivity)).trans_eq (by ring)
        linarith
      dsimp only [S_e] at hqSr_hi
      exact hrm_hi.trans hqSr_hi
    have hsum_term := Finset.sum_le_sum hterm_hi
    rw [← Finset.mul_sum] at hsum_term
    have hsum_inner : ∑ r ∈ Finset.range T,
        (η * Real.exp (-(r : ℝ) * η) + η * E_max * (T : ℝ) * ξ_step) =
        (∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η)) +
          (T : ℝ) ^ 2 * η * E_max * ξ_step := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum_inner] at hsum_term
    have hnum_hi : (∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η)) +
        (T : ℝ) ^ 2 * η * E_max * ξ_step ≤ 1 + α := by
      linarith [hη_a8, hξ_total]
    calc _ ≤ (1 / D) * ((∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η)) +
            (T : ℝ) ^ 2 * η * E_max * ξ_step) := hsum_term
      _ ≤ (1 / D) * (1 + α) := mul_le_mul_of_nonneg_left hnum_hi (by positivity)
      _ = (1 + α) / D := by ring

end EdgeProbBounds

end PaperLib.Combinatorics.Hypergraph
