/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Spectral and Regular Graph Diameter Bounds

This module establishes the spectral diameter upper bound of Alon and Milman (1985), linear
diameter bounds in terms of vertex cardinality for connected regular graphs, the resulting
cube-root spectral bound for regular graphs, and factor-of-two stability of the diameter under
single-edge addition or deletion, together with concrete sharpness witnesses.

## Main declarations

- **Alon--Milman spectral diameter bound**: `SimpleGraph.Connected.ediam_le_alonMilman`,
  `SimpleGraph.Connected.diam_le_alonMilman`.
- **Connected regular-graph diameter bounds**:
  `SimpleGraph.IsRegularOfDegree.div_three_add_one_mul_le_card`,
  `SimpleGraph.IsRegularOfDegree.ceil_div_three_mul_le_card`,
  `SimpleGraph.IsRegularOfDegree.diam_le_three_mul_card_div`,
  `SimpleGraph.IsRegularOfDegree.diam_le_cubeRoot_alonMilman`.
- **Single-edge stability bounds**: `SimpleGraph.Connected.diam_le_two_mul_diam_sup_edge`,
  `SimpleGraph.Connected.half_diam_le_diam_sup_edge`,
  `SimpleGraph.Connected.diam_deleteEdges_le_two_mul_diam`.
- **Concrete sharpness and evaluation witnesses**:
  `SimpleGraph.diam_top_fin_three_alonMilman_witness`, `SimpleGraph.diam_cycleGraph_six_witness`,
  `SimpleGraph.diam_pathGraph_three_sup_edge_sharpness`.

## References

* Yueheng Zhang, *On the principal eigenvector of a graph*, arXiv:2107.14421 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section AlonMilman

private noncomputable def distSet {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (hA : A.Nonempty) (x : V) : ℕ :=
  A.inf' hA fun a ↦ G.dist a x

private lemma exists_mem_dist_eq_distSet {V : Type*} (G : SimpleGraph V) {A : Finset V}
    (hA : A.Nonempty) (x : V) :
    ∃ a ∈ A, G.dist a x = distSet G A hA x := by
  obtain ⟨a, haA, ha⟩ := Finset.exists_mem_eq_inf' hA fun a ↦ G.dist a x
  exact ⟨a, haA, ha.symm⟩

private lemma distSet_eq_zero_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A : Finset V} (hA : A.Nonempty) {x : V} :
    distSet G A hA x = 0 ↔ x ∈ A := by
  constructor
  · intro h0
    obtain ⟨a, haA, ha⟩ := exists_mem_dist_eq_distSet G hA x
    rw [h0, hG.dist_eq_zero_iff] at ha
    exact ha ▸ haA
  · intro hx
    exact Nat.le_zero.mp ((Finset.inf'_le (f := fun a ↦ G.dist a x) hx).trans_eq G.dist_self)

private lemma distSet_adj_le_add_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A : Finset V} (hA : A.Nonempty) {x y : V} (hadj : G.Adj x y) :
    distSet G A hA x ≤ distSet G A hA y + 1 := by
  obtain ⟨a, haA, ha⟩ := exists_mem_dist_eq_distSet G hA y
  have hle : distSet G A hA x ≤ G.dist a x := Finset.inf'_le (f := fun a ↦ G.dist a x) haA
  have htri : G.dist a x ≤ G.dist a y + G.dist y x := hG.dist_triangle
  have hyx : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  omega

private noncomputable def closedBallFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V)
    (m : ℕ) : Finset V :=
  Finset.univ.filter fun x ↦ G.dist u x ≤ m

private lemma mem_closedBallFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {u x : V}
    {m : ℕ} :
    x ∈ closedBallFinset G u m ↔ G.dist u x ≤ m := by
  simp [closedBallFinset]

private lemma self_mem_closedBallFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V)
    (m : ℕ) : u ∈ closedBallFinset G u m := by
  simp [mem_closedBallFinset]

private lemma closedBallFinset_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    closedBallFinset G u m₁ ⊆ closedBallFinset G u m₂ := by
  intro x hx
  rw [mem_closedBallFinset] at hx ⊢
  exact hx.trans hm

private lemma alonMilman_expansion {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : 2 * (G.maxDegree : ℝ) < G.algebraicConnectivity * ((r : ℝ) + 1) ^ 2)
    {A : Finset V} (hA : A.Nonempty)
    (hS : 2 * (Finset.univ.filter fun x ↦ distSet G A hA x ≤ r).card ≤ Fintype.card V) :
    2 * A.card < (Finset.univ.filter fun x ↦ distSet G A hA x ≤ r).card := by
  classical
  let S : Finset V := Finset.univ.filter fun x ↦ distSet G A hA x ≤ r
  change 2 * A.card < S.card
  change 2 * S.card ≤ Fintype.card V at hS
  have hA_sub : A ⊆ S := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rw [(distSet_eq_zero_iff hG hA).mpr ha]
    exact Nat.zero_le r
  let g : V → ℝ := fun x ↦ ((min (r + 1) (distSet G A hA x) : ℕ) : ℝ)
  let n : ℕ := Fintype.card V
  let μ : ℝ := (∑ y : V, g y) / (n : ℝ)
  let f : V → ℝ := fun x ↦ g x - μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_sum : ∑ x : V, f x = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    change ∑ x : V, g x - (n : ℝ) * ((∑ y : V, g y) / (n : ℝ)) = 0
    field_simp [hn_pos.ne']
    ring
  have hg_mem_A : ∀ x ∈ A, g x = 0 := fun x hx ↦ by
    have h0 : distSet G A hA x = 0 := (distSet_eq_zero_iff hG hA).mpr hx
    dsimp only [g]
    rw [h0, Nat.min_zero, Nat.cast_zero]
  have hg_notMem_S : ∀ x, x ∉ S → g x = (r : ℝ) + 1 := fun x hx ↦ by
    have hgt : r < distSet G A hA x := by simpa [S] using hx
    have hmin : min (r + 1) (distSet G A hA x) = r + 1 := min_eq_left (by omega)
    dsimp only [g]
    rw [hmin, Nat.cast_add, Nat.cast_one]
  have hg_adj_sq : ∀ x y : V, G.Adj x y → (g x - g y) ^ 2 ≤ 1 := fun x y hadj ↦ by
    have hxy := distSet_adj_le_add_one hG hA hadj
    have hyx := distSet_adj_le_add_one hG hA hadj.symm
    have hm1 : min (r + 1) (distSet G A hA x) ≤ min (r + 1) (distSet G A hA y) + 1 := by omega
    have hm2 : min (r + 1) (distSet G A hA y) ≤ min (r + 1) (distSet G A hA x) + 1 := by omega
    have hr1' : g x ≤ g y + 1 := by
      dsimp only [g]
      exact_mod_cast hm1
    have hr2' : g y ≤ g x + 1 := by
      dsimp only [g]
      exact_mod_cast hm2
    have hdiff1 : g x - g y ≤ 1 := by linarith
    have hdiff2 : -(1 : ℝ) ≤ g x - g y := by linarith
    nlinarith
  have hg_adj_ne : ∀ x y : V, G.Adj x y → g x ≠ g y → x ∈ S \ A ∨ y ∈ S \ A := by
    intro x y hadj hne
    by_contra hnone
    rw [not_or] at hnone
    rcases hnone with ⟨hx, hy⟩
    by_cases hxA : x ∈ A
    · have hyS : y ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ y, ?_⟩
        have hdy : distSet G A hA y ≤ distSet G A hA x + 1 :=
          distSet_adj_le_add_one hG hA hadj.symm
        have hdx : distSet G A hA x = 0 := (distSet_eq_zero_iff hG hA).mpr hxA
        omega
      by_cases hyA : y ∈ A
      · exact hne (by rw [hg_mem_A x hxA, hg_mem_A y hyA])
      · exact hy (Finset.mem_sdiff.mpr ⟨hyS, hyA⟩)
    · have hxnS : x ∉ S := fun hxS ↦ hx (Finset.mem_sdiff.mpr ⟨hxS, hxA⟩)
      by_cases hyA : y ∈ A
      · have hxS : x ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ x, ?_⟩
          have hdx : distSet G A hA x ≤ distSet G A hA y + 1 :=
            distSet_adj_le_add_one hG hA hadj
          have hdy : distSet G A hA y = 0 := (distSet_eq_zero_iff hG hA).mpr hyA
          omega
        exact hxnS hxS
      · have hynS : y ∉ S := fun hyS ↦ hy (Finset.mem_sdiff.mpr ⟨hyS, hyA⟩)
        exact hne (by rw [hg_notMem_S x hxnS, hg_notMem_S y hynS])
  have hpoint : ∀ x y : V,
      (if G.Adj x y then (f x - f y) ^ 2 else 0) ≤
        (if G.Adj x y ∧ x ∈ S \ A then (1 : ℝ) else 0) +
          (if G.Adj x y ∧ y ∈ S \ A then (1 : ℝ) else 0) := by
    intro x y
    have hfg : f x - f y = g x - g y := by simp [f]
    rw [hfg]
    split_ifs with hadj h1 h2 h2
    · linarith [hg_adj_sq x y hadj]
    · linarith [hg_adj_sq x y hadj]
    · linarith [hg_adj_sq x y hadj]
    · by_cases hge : g x = g y
      · simp [hge]
      · exact False.elim
          ((hg_adj_ne x y hadj hge).elim (fun hx ↦ h1 ⟨hadj, hx⟩) (fun hy ↦ h2 ⟨hadj, hy⟩))
    all_goals positivity
  have hsum_left :
      (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ S \ A then (1 : ℝ) else 0) ≤
        ((S \ A).card : ℝ) * (G.maxDegree : ℝ) := by
    have hrewrite :
        (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ S \ A then (1 : ℝ) else 0) =
          ∑ x ∈ S \ A, (G.degree x : ℝ) := by
      calc ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ S \ A then (1 : ℝ) else 0)
            = ∑ x : V,
                (if x ∈ S \ A then ∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hx : x ∈ S \ A
              · simp [hx]
              · simp [hx]
        _ = ∑ x ∈ S \ A, ∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext x; simp
        _ = ∑ x ∈ S \ A, (G.degree x : ℝ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [G.degree_eq_sum_if_adj (R := ℝ) x]
    rw [hrewrite]
    calc ∑ x ∈ S \ A, (G.degree x : ℝ)
          ≤ ∑ _x ∈ S \ A, (G.maxDegree : ℝ) :=
            Finset.sum_le_sum fun x _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree x)
      _ = ((S \ A).card : ℝ) * (G.maxDegree : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_right :
      (∑ x : V, ∑ y : V, if G.Adj x y ∧ y ∈ S \ A then (1 : ℝ) else 0) ≤
        ((S \ A).card : ℝ) * (G.maxDegree : ℝ) := by
    rw [Finset.sum_comm]
    have hsymm :
        (∑ y : V, ∑ x : V, if G.Adj x y ∧ y ∈ S \ A then (1 : ℝ) else 0) =
          ∑ y : V, ∑ x : V, if G.Adj y x ∧ y ∈ S \ A then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        simp [G.adj_comm]
    rw [hsymm]
    exact hsum_left
  have hupper :
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (if G.Adj x y then (f x - f y) ^ 2 else 0) ≤
        (G.maxDegree : ℝ) * ((S.card - A.card : ℕ) : ℝ) := by
    have hdbl :
        (∑ x : V, ∑ y : V, if G.Adj x y then (f x - f y) ^ 2 else 0) ≤
          2 * (((S \ A).card : ℝ) * (G.maxDegree : ℝ)) := by
      calc ∑ x : V, ∑ y : V, (if G.Adj x y then (f x - f y) ^ 2 else 0)
            ≤ ∑ x : V, ∑ y : V,
                ((if G.Adj x y ∧ x ∈ S \ A then (1 : ℝ) else 0) +
                  (if G.Adj x y ∧ y ∈ S \ A then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpoint x y
        _ = (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ S \ A then (1 : ℝ) else 0) +
              (∑ x : V, ∑ y : V, if G.Adj x y ∧ y ∈ S \ A then (1 : ℝ) else 0) := by
              simp_rw [Finset.sum_add_distrib]
        _ ≤ 2 * (((S \ A).card : ℝ) * (G.maxDegree : ℝ)) := by linarith
    have hcard : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hA_sub
    rw [hcard] at hdbl
    linarith
  let B : Finset V := Finset.univ \ S
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp hxB).2 (hA_sub hxA)
  have hB_card : B.card = n - S.card := by
    simpa [B, n] using Finset.card_sdiff_of_subset (Finset.subset_univ S)
  have hsum_sq :
      ((A.card : ℝ) / 2) * ((r : ℝ) + 1) ^ 2 ≤ ∑ x : V, f x ^ 2 := by
    have hsub : ∑ x ∈ A ∪ B, f x ^ 2 ≤ ∑ x : V, f x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hsplit : ∑ x ∈ A ∪ B, f x ^ 2 = ∑ x ∈ A, f x ^ 2 + ∑ x ∈ B, f x ^ 2 :=
      Finset.sum_union hdisj
    have hA_sum : ∑ x ∈ A, f x ^ 2 = (A.card : ℝ) * μ ^ 2 := by
      calc ∑ x ∈ A, f x ^ 2 = ∑ _x ∈ A, μ ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by simp [f, hg_mem_A x hx]
        _ = (A.card : ℝ) * μ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB_sum : ∑ x ∈ B, f x ^ 2 = (B.card : ℝ) * ((r : ℝ) + 1 - μ) ^ 2 := by
      calc ∑ x ∈ B, f x ^ 2 = ∑ _x ∈ B, ((r : ℝ) + 1 - μ) ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp [f, hg_notMem_S x (Finset.mem_sdiff.mp hx).2]
        _ = (B.card : ℝ) * ((r : ℝ) + 1 - μ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    let a : ℝ := (A.card : ℝ)
    let b : ℝ := (B.card : ℝ)
    let L : ℝ := (r : ℝ) + 1
    have ha_pos : 0 < a := Nat.cast_pos.mpr hA.card_pos
    have ha_le_b : a ≤ b := by
      have hA_le_S : A.card ≤ S.card := Finset.card_le_card hA_sub
      have hnat : A.card ≤ B.card := by omega
      dsimp only [a, b]
      exact_mod_cast hnat
    have hab_pos : 0 < a + b := by positivity
    have hid :
        (a + b) * (a * μ ^ 2 + b * (L - μ) ^ 2) =
          a * b * L ^ 2 + ((a + b) * μ - b * L) ^ 2 := by ring
    have hmin1 : a * b * L ^ 2 ≤ (a + b) * (a * μ ^ 2 + b * (L - μ) ^ 2) := by
      linarith [sq_nonneg ((a + b) * μ - b * L)]
    have hmin2 : (a / 2 * L ^ 2) * (a + b) ≤ a * b * L ^ 2 := by
      have h2 : a * (a + b) ≤ 2 * (a * b) := by nlinarith
      have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
      nlinarith
    have hmin3 : (a / 2 * L ^ 2) * (a + b) ≤ (a + b) * (∑ x : V, f x ^ 2) := by
      calc (a / 2 * L ^ 2) * (a + b) ≤ a * b * L ^ 2 := hmin2
        _ ≤ (a + b) * (a * μ ^ 2 + b * (L - μ) ^ 2) := hmin1
        _ = (a + b) * (∑ x ∈ A ∪ B, f x ^ 2) := by rw [hsplit, hA_sum, hB_sum]
        _ ≤ (a + b) * (∑ x : V, f x ^ 2) := mul_le_mul_of_nonneg_left hsub hab_pos.le
    rw [mul_comm (a / 2 * L ^ 2) (a + b)] at hmin3
    exact le_of_mul_le_mul_left hmin3 hab_pos
  have hray := algebraicConnectivity_mul_sum_sq_le G hf_sum
  have ha_nonneg : 0 ≤ G.algebraicConnectivity := algebraicConnectivity_nonneg G
  have hcomb :
      G.algebraicConnectivity * (((A.card : ℝ) / 2) * ((r : ℝ) + 1) ^ 2) ≤
        (G.maxDegree : ℝ) * ((S.card - A.card : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum_sq ha_nonneg).trans (hray.trans hupper)
  by_contra hle
  push Not at hle
  have hdiff : S.card - A.card ≤ A.card := by omega
  have hdiff_r : ((S.card - A.card : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hdiff
  have hmax_nonneg : (0 : ℝ) ≤ (G.maxDegree : ℝ) := by positivity
  have hcomb2 :
      (G.algebraicConnectivity * ((r : ℝ) + 1) ^ 2 / 2) * (A.card : ℝ) ≤
        (G.maxDegree : ℝ) * (A.card : ℝ) := by
    have h1 := hcomb.trans (mul_le_mul_of_nonneg_left hdiff_r hmax_nonneg)
    linarith
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcomb3 := le_of_mul_le_mul_right hcomb2 hA_pos
  linarith

private lemma ediam_le_alonMilman_aux {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    G.ediam ≤
      (2 * Nat.floor (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
        Real.logb 2 (Fintype.card V)) : ℕ) := by
  classical
  have hδ_pos : 0 < G.algebraicConnectivity :=
    (algebraicConnectivity_pos_iff_connected G Fintype.one_lt_card).mpr hG
  have hΔ_pos : 0 < G.maxDegree := by
    by_contra h0
    have h0' : G.maxDegree = 0 := by omega
    rw [maxDegree_eq_zero_iff] at h0'
    subst h0'
    exact not_connected_bot hG
  have hδ_le : G.algebraicConnectivity ≤ 2 * (G.maxDegree : ℝ) := by
    rw [G.algebraicConnectivity_of_two_le Fintype.one_lt_card]
    exact G.lapEigenvalues_le_two_mul_maxDegree _
  have hratio_ge : 1 ≤ 2 * (G.maxDegree : ℝ) / G.algebraicConnectivity := by
    rw [le_div_iff₀ hδ_pos]
    linarith
  set R : ℝ := Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity)
  have hR_ge : 1 ≤ R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hratio_ge
  set r : ℕ := Nat.floor R
  have hr1 : 1 ≤ r := Nat.le_floor (by exact_mod_cast hR_ge)
  have hr2 : 2 * (G.maxDegree : ℝ) < G.algebraicConnectivity * ((r : ℝ) + 1) ^ 2 := by
    have hR_lt : R < (r : ℝ) + 1 := Nat.lt_floor_add_one R
    have hsq : R ^ 2 < ((r : ℝ) + 1) ^ 2 := by nlinarith
    have hR2 : R ^ 2 = 2 * (G.maxDegree : ℝ) / G.algebraicConnectivity :=
      Real.sq_sqrt (by positivity)
    rw [hR2, div_lt_iff₀ hδ_pos] at hsq
    linarith
  have hn_ge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn_pos_r : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.logb 2 (Fintype.card V) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos_r]
    norm_num
    exact_mod_cast hn_ge2
  set k : ℕ := Nat.floor (Real.logb 2 (Fintype.card V))
  have hk_lt : Real.logb 2 (Fintype.card V) < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one (Real.logb 2 (Fintype.card V))
  have hn_lt_pow : Fintype.card V < 2 ^ (k + 1) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hn_pos_r] at hk_lt
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      norm_cast
    rw [hpow] at hk_lt
    exact_mod_cast hk_lt
  have hball_half : ∀ u : V, Fintype.card V < 2 * (closedBallFinset G u (k * r)).card := by
    intro u
    by_contra hle
    push Not at hle
    have hpow : ∀ j : ℕ, j ≤ k → 2 ^ j ≤ (closedBallFinset G u (j * r)).card := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [pow_zero, zero_mul]
        exact Finset.card_pos.mpr ⟨u, self_mem_closedBallFinset G u 0⟩
      | succ j ih =>
        intro hj
        have hstep : 2 ^ j ≤ (closedBallFinset G u (j * r)).card := ih (by omega)
        let A : Finset V := closedBallFinset G u (j * r)
        have hA_ne : A.Nonempty := ⟨u, self_mem_closedBallFinset G u (j * r)⟩
        let S : Finset V := Finset.univ.filter fun x ↦ distSet G A hA_ne x ≤ r
        have hS_sub : S ⊆ closedBallFinset G u ((j + 1) * r) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          obtain ⟨a, haA, ha⟩ := exists_mem_dist_eq_distSet G hA_ne x
          dsimp only [A] at haA
          rw [mem_closedBallFinset] at haA ⊢
          have htri : G.dist u x ≤ G.dist u a + G.dist a x := hG.dist_triangle
          have hmul : (j + 1) * r = j * r + r := by ring
          omega
        have hS_sub_k : S ⊆ closedBallFinset G u (k * r) :=
          hS_sub.trans (closedBallFinset_mono G u (Nat.mul_le_mul_right r hj))
        have hS_le : 2 * S.card ≤ Fintype.card V := by
          have hcard := Finset.card_le_card hS_sub_k
          omega
        have hexp := alonMilman_expansion hG hr1 hr2 hA_ne hS_le
        have hcard_next : S.card ≤ (closedBallFinset G u ((j + 1) * r)).card :=
          Finset.card_le_card hS_sub
        have hA_card : A.card = (closedBallFinset G u (j * r)).card := rfl
        have hS_lt : 2 * A.card < S.card := hexp
        rw [hA_card] at hS_lt
        rw [pow_succ']
        omega
    have hk_pow := hpow k le_rfl
    have h2 : 2 ^ (k + 1) ≤ Fintype.card V := by
      rw [pow_succ']
      omega
    omega
  have hkr_le : k * r ≤ Nat.floor (R * Real.logb 2 (Fintype.card V)) := by
    apply Nat.le_floor
    have hk_le : (k : ℝ) ≤ Real.logb 2 (Fintype.card V) := Nat.floor_le (by linarith)
    have hr_le : (r : ℝ) ≤ R := Nat.floor_le (by linarith)
    have hmul : (k : ℝ) * (r : ℝ) ≤ Real.logb 2 (Fintype.card V) * R :=
      mul_le_mul hk_le hr_le (by positivity) (by linarith)
    simpa [Nat.cast_mul, mul_comm] using hmul
  refine ediam_le_of_edist_le fun u v ↦ ?_
  have hu := hball_half u
  have hv := hball_half v
  have hnot_disj : ¬ Disjoint (closedBallFinset G u (k * r)) (closedBallFinset G v (k * r)) := by
    intro hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle_univ :
        (closedBallFinset G u (k * r) ∪ closedBallFinset G v (k * r)).card ≤ Fintype.card V := by
      simpa using
        Finset.card_le_univ (closedBallFinset G u (k * r) ∪ closedBallFinset G v (k * r))
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨w, hwu, hwv⟩ := hnot_disj
  rw [mem_closedBallFinset] at hwu hwv
  have hdist : G.dist u v ≤ 2 * Nat.floor (R * Real.logb 2 (Fintype.card V)) := by
    have htri : G.dist u v ≤ G.dist u w + G.dist w v := hG.dist_triangle
    rw [G.dist_comm (u := w) (v := v)] at htri
    omega
  rw [← (hG u v).coe_dist_eq_edist]
  exact_mod_cast hdist

/-- **Alon--Milman spectral diameter bound** (extended diameter version): for any connected finite
simple graph `G`, `G.ediam ≤ 2 * ⌊√(2 Δ(G) / a(G)) * log₂ |V|⌋`. -/
theorem Connected.ediam_le_alonMilman {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.ediam ≤
      (2 * Nat.floor (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
        Real.logb 2 (Fintype.card V)) : ℕ) := by
  by_cases hsub : Subsingleton V
  · rw [G.ediam_eq_zero_of_subsingleton]
    exact zero_le
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    exact ediam_le_alonMilman_aux hG

/-- **Alon--Milman spectral diameter bound**: for any connected finite simple graph `G`,
`G.diam ≤ 2 * ⌊√(2 Δ(G) / a(G)) * log₂ |V|⌋`. -/
theorem Connected.diam_le_alonMilman {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.diam ≤
      2 * Nat.floor (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
        Real.logb 2 (Fintype.card V)) := by
  have hed := hG.ediam_le_alonMilman
  rw [diam]
  exact ENat.toNat_le_of_le_natCast hed

end AlonMilman

section RegularBounds

private lemma Walk.dist_getVert_eq_sub {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : G.dist u (p.getVert a) ≤ a := by
    have hle := G.dist_le (p.take a)
    rw [Walk.take_length, min_eq_left (hab.trans hb)] at hle
    exact hle
  have h2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
    let hq := (p.drop a).take (b - a)
    have hdst : ((p.drop a).getVert (b - a)) = p.getVert b := by
      rw [Walk.drop_getVert, Nat.add_sub_cancel' hab]
    have hle := G.dist_le (hq.copy rfl hdst)
    dsimp only [hq] at hle
    rw [Walk.length_copy, Walk.take_length, Walk.drop_length, min_eq_left (by omega)] at hle
    exact hle
  have h3 : G.dist (p.getVert b) v ≤ p.length - b := by
    have hle := G.dist_le (p.drop b)
    rw [Walk.drop_length] at hle
    exact hle
  have htri1 : G.dist u v ≤ G.dist u (p.getVert a) + G.dist (p.getVert a) v := hG.dist_triangle
  have htri2 :
      G.dist (p.getVert a) v ≤ G.dist (p.getVert a) (p.getVert b) + G.dist (p.getVert b) v :=
    hG.dist_triangle
  omega

private lemma IsRegularOfDegree.div_three_add_one_mul_add_one_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) :
    (G.diam / 3 + 1) * (d + 1) ≤ Fintype.card V := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hp_diam : p.length = G.diam := hp.trans huv
  let m : ℕ := G.diam / 3
  let B : Fin (m + 1) → Finset V := fun i ↦
    insert (p.getVert (3 * i.val)) (G.neighborFinset (p.getVert (3 * i.val)))
  have hB_card : ∀ i : Fin (m + 1), (B i).card = d + 1 := fun i ↦ by
    dsimp [B]
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
      G.card_neighborFinset_eq_degree, hreg.degree_eq]
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    have hwi' : G.dist (p.getVert (3 * i.val)) w ≤ 1 := by
      rcases Finset.mem_insert.mp hwi with rfl | hmem
      · simp
      · rw [G.mem_neighborFinset] at hmem
        exact (dist_eq_one_iff_adj.mpr hmem).le
    have hwj' : G.dist w (p.getVert (3 * j.val)) ≤ 1 := by
      rw [G.dist_comm]
      rcases Finset.mem_insert.mp hwj with rfl | hmem
      · simp
      · rw [G.mem_neighborFinset] at hmem
        exact (dist_eq_one_iff_adj.mpr hmem).le
    have htri : G.dist (p.getVert (3 * i.val)) (p.getVert (3 * j.val)) ≤ 2 :=
      (hG.dist_triangle).trans (Nat.add_le_add hwi' hwj')
    have hi_le : 3 * i.val ≤ p.length := by
      have : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
      omega
    have hj_le : 3 * j.val ≤ p.length := by
      have : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hdist :=
        Walk.dist_getVert_eq_sub hG hp (a := 3 * i.val) (b := 3 * j.val) (by omega) hj_le
      omega
    · rw [G.dist_comm] at htri
      have hdist :=
        Walk.dist_getVert_eq_sub hG hp (a := 3 * j.val) (b := 3 * i.val) (by omega) hi_le
      omega
  have hcard_union : (Finset.univ.biUnion B).card = ∑ i : Fin (m + 1), (B i).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hB_disj hij
  have hle_univ : (Finset.univ.biUnion B).card ≤ Fintype.card V := by
    simpa using Finset.card_le_univ (Finset.univ.biUnion B)
  rw [hcard_union] at hle_univ
  have hsum : ∑ i : Fin (m + 1), (B i).card = (m + 1) * (d + 1) := by
    simp [hB_card]
  rwa [hsum] at hle_univ

/-- For any connected `d`-regular finite simple graph `G`, `(G.diam / 3 + 1) * d ≤ |V|`. -/
theorem IsRegularOfDegree.div_three_add_one_mul_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) :
    (G.diam / 3 + 1) * d ≤ Fintype.card V := by
  have h := hreg.div_three_add_one_mul_add_one_le_card hG
  exact (Nat.mul_le_mul_left _ (Nat.le_succ d)).trans h

/-- For any connected `d`-regular finite simple graph `G`, `⌈G.diam / 3⌉ * d ≤ |V|`
written in natural arithmetic as `((G.diam + 2) / 3) * d ≤ |V|`. -/
theorem IsRegularOfDegree.ceil_div_three_mul_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) :
    ((G.diam + 2) / 3) * d ≤ Fintype.card V := by
  have h1 : (G.diam + 2) / 3 ≤ G.diam / 3 + 1 := by omega
  exact (Nat.mul_le_mul_right d h1).trans (hreg.div_three_add_one_mul_le_card hG)

/-- Linear diameter bound for connected `d`-regular finite graphs: `G.diam ≤ 3 * |V| / d`. -/
theorem IsRegularOfDegree.diam_le_three_mul_card_div {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) :
    (G.diam : ℝ) ≤ 3 * (Fintype.card V : ℝ) / (d : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hsub : Subsingleton V := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := hG x y
      cases w with
      | nil => rfl
      | cons hadj _ =>
        have hpos : 0 < G.degree x := hadj.degree_pos_left
        rw [hreg.degree_eq] at hpos
        omega
    rw [diam, G.ediam_eq_zero_of_subsingleton]
    simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    rw [le_div_iff₀ hd_pos]
    have hnat1 : G.diam ≤ 3 * (G.diam / 3 + 1) := by omega
    have hnat2 : G.diam * d ≤ 3 * Fintype.card V := by
      calc G.diam * d ≤ 3 * (G.diam / 3 + 1) * d := Nat.mul_le_mul_right d hnat1
        _ = 3 * ((G.diam / 3 + 1) * d) := by ring
        _ ≤ 3 * Fintype.card V := Nat.mul_le_mul_left 3 (hreg.div_three_add_one_mul_le_card hG)
    exact_mod_cast hnat2

/-- **Cube-root Alon--Milman diameter bound** for connected `d`-regular finite graphs:
`G.diam ≤ (24 / (log 2) ^ 2 * (|V| / a(G)) * (log |V|) ^ 2) ^ (1 / 3)`. -/
theorem IsRegularOfDegree.diam_le_cubeRoot_alonMilman {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) :
    (G.diam : ℝ) ≤
      (24 / (Real.log 2) ^ 2 * ((Fintype.card V : ℝ) / G.algebraicConnectivity) *
        (Real.log (Fintype.card V : ℝ)) ^ 2) ^ ((1 : ℝ) / 3) := by
  by_cases hsub : Subsingleton V
  · rw [diam, G.ediam_eq_zero_of_subsingleton]
    simp only [ENat.toNat_zero, Nat.cast_zero]
    have hδ_nonneg : 0 ≤ G.algebraicConnectivity := algebraicConnectivity_nonneg G
    exact Real.rpow_nonneg (by positivity) _
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have : Nonempty V := hG.nonempty
    have hδ_pos : 0 < G.algebraicConnectivity :=
      (algebraicConnectivity_pos_iff_connected G Fintype.one_lt_card).mpr hG
    have hd_eq : G.maxDegree = d := hreg.maxDegree_eq
    have hd_pos_nat : 0 < d := by
      rw [← hd_eq]
      by_contra h0
      have h0' : G.maxDegree = 0 := by omega
      rw [maxDegree_eq_zero_iff] at h0'
      subst h0'
      exact not_connected_bot hG
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
    have hn_gt1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card V)
    have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) := Real.log_pos hn_gt1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have halon : (G.diam : ℝ) ≤
        2 * (Real.sqrt (2 * (d : ℝ) / G.algebraicConnectivity) *
          (Real.log (Fintype.card V : ℝ) / Real.log 2)) := by
      have h1 : (G.diam : ℝ) ≤
          ((2 * Nat.floor (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
            Real.logb 2 (Fintype.card V)) : ℕ) : ℝ) := by
        exact_mod_cast hG.diam_le_alonMilman
      have harg_nn : 0 ≤ Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
          Real.logb 2 (Fintype.card V) := by
        rw [Real.logb]
        exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hlog_pos.le hlog2_pos.le)
      have hfl := Nat.floor_le harg_nn
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hfl (by norm_num))
      rwa [hd_eq, Real.logb] at h2
    have halon_sq : (G.diam : ℝ) ^ 2 ≤
        8 / (Real.log 2) ^ 2 * ((d : ℝ) / G.algebraicConnectivity) *
          (Real.log (Fintype.card V : ℝ)) ^ 2 := by
      have hsq : (G.diam : ℝ) ^ 2 ≤
          (2 * (Real.sqrt (2 * (d : ℝ) / G.algebraicConnectivity) *
            (Real.log (Fintype.card V : ℝ) / Real.log 2))) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) G.diam]) halon
      have hsqrt : (Real.sqrt (2 * (d : ℝ) / G.algebraicConnectivity)) ^ 2 =
          2 * (d : ℝ) / G.algebraicConnectivity := Real.sq_sqrt (by positivity)
      calc (G.diam : ℝ) ^ 2
            ≤ 4 * (Real.sqrt (2 * (d : ℝ) / G.algebraicConnectivity)) ^ 2 *
                (Real.log (Fintype.card V : ℝ) / Real.log 2) ^ 2 := by linarith
        _ = 4 * (2 * (d : ℝ) / G.algebraicConnectivity) *
                ((Real.log (Fintype.card V : ℝ)) ^ 2 / (Real.log 2) ^ 2) := by
              rw [hsqrt, div_pow]
        _ = 8 / (Real.log 2) ^ 2 * ((d : ℝ) / G.algebraicConnectivity) *
                (Real.log (Fintype.card V : ℝ)) ^ 2 := by ring
    have hlin := hreg.diam_le_three_mul_card_div hG
    have hcube : (G.diam : ℝ) ^ 3 ≤
        24 / (Real.log 2) ^ 2 * ((Fintype.card V : ℝ) / G.algebraicConnectivity) *
          (Real.log (Fintype.card V : ℝ)) ^ 2 := by
      have hmul := mul_le_mul halon_sq hlin (Nat.cast_nonneg (α := ℝ) G.diam) (by positivity)
      have hcalc :
          (8 / (Real.log 2) ^ 2 * ((d : ℝ) / G.algebraicConnectivity) *
              (Real.log (Fintype.card V : ℝ)) ^ 2) *
            (3 * (Fintype.card V : ℝ) / (d : ℝ)) =
          24 / (Real.log 2) ^ 2 * ((Fintype.card V : ℝ) / G.algebraicConnectivity) *
            (Real.log (Fintype.card V : ℝ)) ^ 2 := by
        field_simp [hd_pos.ne', hδ_pos.ne', hlog2_pos.ne']
        ring
      calc (G.diam : ℝ) ^ 3 = (G.diam : ℝ) ^ 2 * (G.diam : ℝ) := by ring
        _ ≤ _ := hmul
        _ = _ := hcalc
    have hrpow := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_natCast (G.diam : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)] at hrpow
    norm_num at hrpow
    exact hrpow

end RegularBounds

section EdgeStability

private lemma walk_sup_edge_cases {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (x y : V) :
    ∀ {a b : V} (q : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b),
      G.dist a b ≤ q.length ∨
        G.dist a x + 1 + G.dist y b ≤ q.length ∨
        G.dist a y + 1 + G.dist x b ≤ q.length := by
  intro a b q
  induction q with
  | nil =>
    left
    simp
  | @cons a c b hadj q' ih =>
    simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj with hGadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · have hac : G.dist a c = 1 := dist_eq_one_iff_adj.mpr hGadj
      rcases ih with h | h | h
      · left
        have htri : G.dist a b ≤ G.dist a c + G.dist c b := hG.dist_triangle
        rw [hac] at htri
        rw [Walk.length_cons]
        omega
      · right; left
        have htri : G.dist a x ≤ G.dist a c + G.dist c x := hG.dist_triangle
        rw [hac] at htri
        rw [Walk.length_cons]
        omega
      · right; right
        have htri : G.dist a y ≤ G.dist a c + G.dist c y := hG.dist_triangle
        rw [hac] at htri
        rw [Walk.length_cons]
        omega
    · rcases ih with h | h | h
      · right; left
        rw [Walk.length_cons, G.dist_self]
        omega
      · right; left
        rw [Walk.length_cons, G.dist_self]
        omega
      · left
        rw [Walk.length_cons]
        omega
    · rcases ih with h | h | h
      · right; right
        rw [Walk.length_cons, G.dist_self]
        omega
      · left
        rw [Walk.length_cons]
        omega
      · right; right
        rw [Walk.length_cons, G.dist_self]
        omega

private lemma dist_sup_edge_cases {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (x y : V) (hed' : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).ediam ≠ ⊤) (a b : V) :
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    G.dist a b ≤ G'.diam ∨
      G.dist a x + 1 + G.dist y b ≤ G'.diam ∨
      G.dist a y + 1 + G.dist x b ≤ G'.diam := by
  intro G'
  have hG' : G'.Connected := hG.mono le_sup_left
  obtain ⟨q, hq⟩ := hG'.exists_walk_length_eq_dist a b
  have hq_le : q.length ≤ G'.diam := hq.trans_le (dist_le_diam hed')
  rcases walk_sup_edge_cases G hG x y q with h | h | h
  · exact Or.inl (h.trans hq_le)
  · exact Or.inr (Or.inl (h.trans hq_le))
  · exact Or.inr (Or.inr (h.trans hq_le))

private lemma dist_le_two_mul_diam_sup_edge_aux {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {x y u v : V}
    (hed' : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).ediam ≠ ⊤)
    (huv : G.dist u x + 1 + G.dist y v ≤ (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam) :
    G.dist u v ≤ 2 * (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam := by
  classical
  set D' := (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  set L := G.dist x y
  have hnotL : ¬ G.dist u (p.getVert L) ≤ D' := by
    rw [show p.getVert L = y from p.getVert_of_length_le hp.le]
    intro hle
    have htri : G.dist u v ≤ G.dist u y + G.dist y v := hG.dist_triangle
    omega
  have hex : ∃ k, ¬ G.dist u (p.getVert k) ≤ D' := ⟨L, hnotL⟩
  let k₁ := Nat.find hex
  have hk₁_not : ¬ G.dist u (p.getVert k₁) ≤ D' := Nat.find_spec hex
  have hk₁_le : k₁ ≤ L := Nat.find_min' hex hnotL
  have hk₁_ne0 : k₁ ≠ 0 := by
    intro h0
    have hle0 : G.dist u (p.getVert 0) ≤ D' := by
      rw [Walk.getVert_zero]
      omega
    exact hk₁_not (h0 ▸ hle0)
  let k₀ := k₁ - 1
  have hk₀_lt : k₀ < k₁ := Nat.sub_lt (Nat.pos_of_ne_zero hk₁_ne0) Nat.one_pos
  have hk₀_le : G.dist u (p.getVert k₀) ≤ D' := not_not.mp (Nat.find_min hex hk₀_lt)
  have hk₀_add : k₀ + 1 = k₁ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₁_ne0)
  have hk₀_L : k₀ ≤ L := by omega
  have hlen : p.getVert L = y := p.getVert_of_length_le hp.le
  have hdist_k₀ : G.dist (p.getVert k₀) x = k₀ ∧ G.dist y (p.getVert k₀) = L - k₀ := by
    have h1 : G.dist x (p.getVert k₀) = k₀ := by
      simpa using Walk.dist_getVert_eq_sub hG hp (Nat.zero_le k₀) (hk₀_L.trans hp.ge)
    have h2 : G.dist (p.getVert k₀) (p.getVert L) = L - k₀ := by
      simpa [hp] using Walk.dist_getVert_eq_sub hG hp hk₀_L hp.ge
    rw [hlen] at h2
    rw [G.dist_comm (u := p.getVert k₀) (v := x), G.dist_comm (u := y) (v := p.getVert k₀)]
    exact ⟨h1, h2⟩
  have hdist_k₁ : G.dist (p.getVert k₁) x = k₁ ∧ G.dist y (p.getVert k₁) = L - k₁ := by
    have h1 : G.dist x (p.getVert k₁) = k₁ := by
      simpa using Walk.dist_getVert_eq_sub hG hp (Nat.zero_le k₁) (hk₁_le.trans hp.ge)
    have h2 : G.dist (p.getVert k₁) (p.getVert L) = L - k₁ := by
      simpa [hp] using Walk.dist_getVert_eq_sub hG hp hk₁_le hp.ge
    rw [hlen] at h2
    rw [G.dist_comm (u := p.getVert k₁) (v := x), G.dist_comm (u := y) (v := p.getVert k₁)]
    exact ⟨h1, h2⟩
  have hVk₀ : G.dist y v + 1 + k₀ ≤ D' := by
    rcases dist_sup_edge_cases hG x y hed' (p.getVert k₀) v with h | h | h
    · have htri : G.dist u v ≤ G.dist u (p.getVert k₀) + G.dist (p.getVert k₀) v :=
        hG.dist_triangle
      omega
    · rw [hdist_k₀.1] at h
      omega
    · have htri2 : G.dist u v ≤ G.dist u x + G.dist x v := hG.dist_triangle
      omega
  have hUk₁ : G.dist u x + 1 + (L - k₁) ≤ D' := by
    rcases dist_sup_edge_cases hG x y hed' u (p.getVert k₁) with h | h | h
    · exact False.elim (hk₁_not h)
    · rwa [hdist_k₁.2] at h
    · have htri : G.dist u v ≤ G.dist u y + G.dist y v := hG.dist_triangle
      omega
  have htri_uv : G.dist u v ≤ G.dist u x + L + G.dist y v := by
    have h1 : G.dist u v ≤ G.dist u x + G.dist x v := hG.dist_triangle
    have h2 : G.dist x v ≤ G.dist x y + G.dist y v := hG.dist_triangle
    omega
  omega

/-- Adding a single edge can shrink the diameter of a connected simple graph by at most a
factor of `2`: `G.diam ≤ 2 * (G ⊔ fromEdgeSet {s(x, y)}).diam`. -/
theorem Connected.diam_le_two_mul_diam_sup_edge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (x y : V) :
    G.diam ≤ 2 * (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam := by
  by_cases hed : G.ediam = ⊤
  · rw [diam_eq_zero_of_ediam_eq_top hed]
    exact Nat.zero_le _
  · have hed' : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).ediam ≠ ⊤ :=
      ne_top_of_le_ne_top hed (ediam_anti le_sup_left)
    have : Nonempty V := hG.nonempty
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [← huv]
    rcases dist_sup_edge_cases hG x y hed' u v with h | h | h
    · omega
    · exact dist_le_two_mul_diam_sup_edge_aux hG hed' h
    · have heq : ({s(x, y)} : Set (Sym2 V)) = {s(y, x)} := by rw [Sym2.eq_swap]
      rw [heq]
      exact dist_le_two_mul_diam_sup_edge_aux hG (by rwa [← heq]) (by rwa [← heq])

/-- Real-valued half-diameter bound under single-edge addition:
`G.diam / 2 ≤ (G ⊔ fromEdgeSet {s(x, y)}).diam`. -/
theorem Connected.half_diam_le_diam_sup_edge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (x y : V) :
    (G.diam : ℝ) / 2 ≤ ((G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam : ℝ) := by
  have h : (G.diam : ℝ) ≤ 2 * ((G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam : ℝ) := by
    exact_mod_cast hG.diam_le_two_mul_diam_sup_edge x y
  linarith

/-- Deleting a single edge from a simple graph, when the resulting graph remains connected, at
most doubles the diameter. -/
theorem Connected.diam_deleteEdges_le_two_mul_diam {V : Type*} {G : SimpleGraph V} {x y : V}
    (hdel : (G.deleteEdges {s(x, y)}).Connected) :
    (G.deleteEdges {s(x, y)}).diam ≤ 2 * G.diam := by
  let H := G.deleteEdges {s(x, y)}
  by_cases hed : G.ediam = ⊤
  · have hedH : H.ediam = ⊤ :=
      top_le_iff.mp (hed ▸ ediam_anti (G.deleteEdges_le {s(x, y)}))
    rw [diam_eq_zero_of_ediam_eq_top hedH]
    exact Nat.zero_le _
  · have hle : G ≤ H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
      rw [sup_comm]
      exact (G.deleteEdges_le_iff {s(x, y)} H).mp le_rfl
    have hanti : (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).diam ≤ G.diam :=
      diam_anti_of_ediam_ne_top hle hed
    exact (hdel.diam_le_two_mul_diam_sup_edge x y).trans (Nat.mul_le_mul_left 2 hanti)

end EdgeStability

section Witnesses

/-- Concrete Alon--Milman witness on `K₃`: `K₃` is connected with `diam = 1`, `maxDegree = 2`,
`algebraicConnectivity = 3`, and Alon--Milman bound `2 * ⌊√(4 / 3) * log₂ 3⌋ = 2`. -/
theorem diam_top_fin_three_alonMilman_witness :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).diam = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 ∧
      2 * Nat.floor
        (Real.sqrt
          (2 * ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) /
            (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity) *
          Real.logb 2 (Fintype.card (Fin 3))) = 2 := by
  have ha : (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
    have heq : (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity =
        (cycleGraph 3).algebraicConnectivity := by
      congr! 1
      exact cycleGraph_three_eq_top.symm
    rw [heq, algebraicConnectivity_cycleGraph (by norm_num)]
    have harg : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  refine ⟨connected_top, diam_top, by simp, ha, ?_⟩
  rw [ha]
  have hmax : ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) = 2 := by simp
  rw [hmax]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hsqrt_gt1 : 1 < Real.sqrt (2 * 2 / 3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt (2 * 2 / 3) < 7 / 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog_gt1 : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hlog_lt : Real.logb 2 3 < 5 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    have hpow : (3 : ℝ) ^ (3 : ℝ) < ((2 : ℝ) ^ ((5 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have hle' := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hprod_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * 2 / 3) * Real.logb 2 3 := by nlinarith
  have hprod_lt2 : Real.sqrt (2 * 2 / 3) * Real.logb 2 3 < 2 := by nlinarith
  have hfl : Nat.floor (Real.sqrt (2 * 2 / 3) * Real.logb 2 3) = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
  rw [hfl]

private def cycleSixShiftIso (c : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x c
  right_inv x := sub_add_cancel x c
  map_rel_iff' {x y} := by
    simp [cycleGraph_adj, add_sub_add_right_eq_sub]

/-- Concrete regular-graph and spectral witness on the `6`-cycle `C₆`: `C₆` is connected,
`2`-regular, has `diam = 3`, algebraic connectivity `1`, and `(diam / 3 + 1) * 2 = 4 ≤ 6`. -/
theorem diam_cycleGraph_six_witness :
    (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsRegularOfDegree 2 ∧
      (cycleGraph 6).diam = 3 ∧
      (cycleGraph 6).algebraicConnectivity = 1 ∧
      ((cycleGraph 6).diam / 3 + 1) * 2 = 4 := by
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph 6).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 3)
  have hdiam_le : (cycleGraph 6).ediam ≤ (3 : ℕ) := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (cycleSixShiftIso (-u)).edist_eq u v]
    have h0 : ∀ w : Fin 6, (cycleGraph 6).edist 0 w ≤ (3 : ℕ) := by
      intro w
      rw [← (hconn 0 w).coe_dist_eq_edist]
      norm_cast
      fin_cases w
      · simp
      · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by norm_num)
      · let p : (cycleGraph 6).Walk 0 2 :=
          Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide) Walk.nil)
        exact (SimpleGraph.dist_le p).trans (by simp [p])
      · let p : (cycleGraph 6).Walk 0 3 :=
          Walk.cons (v := 1) (by decide)
            (Walk.cons (v := 2) (by decide) (Walk.cons (v := 3) (by decide) Walk.nil))
        exact (SimpleGraph.dist_le p).trans (by simp [p])
      · let p : (cycleGraph 6).Walk 0 4 :=
          Walk.cons (v := 5) (by decide) (Walk.cons (v := 4) (by decide) Walk.nil)
        exact (SimpleGraph.dist_le p).trans (by simp [p])
      · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by norm_num)
    simpa [cycleSixShiftIso] using h0 (v + -u)
  have h03 : (3 : ℕ∞) ≤ (cycleGraph 6).edist 0 3 := by
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | cons h1 p1 =>
      cases p1 with
      | nil => exact absurd h1 (by decide)
      | cons h2 p2 =>
        cases p2 with
        | nil =>
          have hpair : ¬ ∃ w : Fin 6, (cycleGraph 6).Adj 0 w ∧ (cycleGraph 6).Adj w 3 := by
            decide
          exact absurd ⟨_, h1, h2⟩ hpair
        | cons _ _ =>
          simp only [Walk.length_cons]
          exact_mod_cast (by omega : 3 ≤ _ + 1 + 1 + 1)
  have hdiam : (cycleGraph 6).diam = 3 := by
    have hed : (cycleGraph 6).ediam = 3 := le_antisymm hdiam_le (h03.trans edist_le_ediam)
    rw [diam, hed]
    rfl
  have ha : (cycleGraph 6).algebraicConnectivity = 1 := by
    rw [algebraicConnectivity_cycleGraph (by norm_num)]
    have harg : 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 := by norm_num; ring
    rw [harg, Real.cos_pi_div_three]
    ring
  refine ⟨hconn, hreg, hdiam, ha, ?_⟩
  rw [hdiam]

/-- Concrete sharpness witness for single-edge diameter halving: `P₃` has diameter `2`, while
adding the chord `{0, 2}` yields `K₃` of diameter `1`, attaining equality
`D(G + e) = D(G) / 2`. -/
theorem diam_pathGraph_three_sup_edge_sharpness :
    (pathGraph 3).diam = 2 ∧
      (pathGraph 3 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).diam = 1 ∧
      ((pathGraph 3 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).diam : ℝ) =
        ((pathGraph 3).diam : ℝ) / 2 := by
  have hsup_top : pathGraph 3 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [pathGraph_adj, fromEdgeSet_adj]
  have hsup_diam : (pathGraph 3 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).diam = 1 := by
    rw [hsup_top, diam_top]
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hp_le : (pathGraph 3).ediam ≤ (2 : ℕ) := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    norm_cast
    fin_cases u <;> fin_cases v
    · simp
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by norm_num)
    · let p : (pathGraph 3).Walk 0 2 :=
        Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide) Walk.nil)
      exact (SimpleGraph.dist_le p).trans (by simp [p])
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by norm_num)
    · simp
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by norm_num)
    · let p : (pathGraph 3).Walk 2 0 :=
        Walk.cons (v := 1) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil)
      exact (SimpleGraph.dist_le p).trans (by simp [p])
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by norm_num)
    · simp
  have h02 : (2 : ℕ∞) ≤ (pathGraph 3).edist 0 2 := by
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | cons h1 p1 =>
      cases p1 with
      | nil => exact absurd h1 (by decide)
      | cons _ _ =>
        simp only [Walk.length_cons]
        exact_mod_cast (by omega : 2 ≤ _ + 1 + 1)
  have hp_diam : (pathGraph 3).diam = 2 := by
    have hed : (pathGraph 3).ediam = 2 := le_antisymm hp_le (h02.trans edist_le_ediam)
    rw [diam, hed]
    rfl
  refine ⟨hp_diam, hsup_diam, ?_⟩
  rw [hp_diam, hsup_diam]
  norm_num

end Witnesses

end SimpleGraph
