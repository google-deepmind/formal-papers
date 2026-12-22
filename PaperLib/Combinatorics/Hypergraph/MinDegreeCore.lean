/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# McKinley–Spiro Minimum-Degree Core Lemma for Hypergraphs

This module formalizes the minimum-degree subhypergraph extraction lemma of McKinley and Spiro
(2023, Lemma 2.5) for finite set-based hypergraphs `Hypergraph V` with nonempty hyperedges,
together with basic `Hypergraph.induce` identities and a hypothesis-sharpness counterexample:

1. **Vertex-induced subhypergraph identities**: `Hypergraph.induce_vertexSet_self`,
   `Hypergraph.induce_empty_of_hasNonemptyEdges`, and `Hypergraph.size_induce_eq_add_degree`
   relating hyperedge loss upon single-vertex deletion to vertex degree.
2. **McKinley–Spiro minimum-degree subhypergraph lemma**: for every finite hypergraph `H` with
   nonempty vertex set and nonempty hyperedges (`H.HasNonemptyEdges`) and every `b ≥ 1`, there
   exists a nonempty induced subhypergraph `H.induce S` (`S ⊆ V(H)`) satisfying
   `2 ^ (-b) * ((H.induce S).order / H.order) ^ (1 / b) * (H.size / (H.induce S).order) ≤
   (H.induce S).minDegree` (`Hypergraph.exists_induce_minDegree_ge`), and in subhypergraph form
   (`Hypergraph.exists_isSubhypergraph_minDegree_ge`).
3. **Hypothesis sharpness**: a counterexample on `Fin 1` with `E(H) = {∅}` showing that
   `H.HasNonemptyEdges` cannot be dropped.

## Main results

* `Hypergraph.induce_vertexSet_self`: inducing a hypergraph on its own vertex set returns itself.
* `Hypergraph.induce_empty_of_hasNonemptyEdges`: inducing a hypergraph with nonempty hyperedges on
  `∅` yields `⊥`.
* `Hypergraph.size_induce_eq_add_degree`: deleting a vertex `v` from `S` reduces `(H.induce S).size`
  by `(H.induce S).degree v`.
* `Hypergraph.exists_induce_minDegree_ge`: McKinley–Spiro minimum-degree core lemma in
  vertex-induced form.
* `Hypergraph.exists_isSubhypergraph_minDegree_ge`: McKinley–Spiro minimum-degree core lemma in
  subhypergraph form.
* `Hypergraph.exists_not_hasNonemptyEdges_minDegree_sharpness`: counterexample on `Fin 1` showing
  that `H.HasNonemptyEdges` cannot be dropped.

## References

* G. McKinley and S. Spiro, *The random Turán problem for theta graphs* (2023), Lemma 2.5.
* Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, Sam Spiro, *Clique Supersaturation*,
  arXiv:2312.08265 (2023) (source licensed under CC BY 4.0).

## Tags

hypergraph, minimum degree, core extraction, induced subhypergraph, McKinley-Spiro
-/

public section

open scoped Finset

namespace Hypergraph

section InduceHelpers

variable {V : Type*}

/-- Inducing `H` on its own vertex set `V(H)` returns `H`. -/
@[simp]
theorem induce_vertexSet_self (H : Hypergraph V) : H.induce V(H) = H := by
  ext x
  · simp
  · simp only [mem_induce_edgeSet_iff, and_iff_left_iff_imp]
    exact fun hx ↦ H.subset_vertexSet_of_mem_edgeSet hx

/-- When every hyperedge of `H` is nonempty, the subhypergraph induced on `∅` is `⊥`. -/
theorem induce_empty_of_hasNonemptyEdges {H : Hypergraph V} (hem : H.HasNonemptyEdges) :
    H.induce ∅ = ⊥ := by
  ext x
  · simp
  · simp only [mem_induce_edgeSet_iff, Set.subset_empty_iff, bot_edgeSet, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hx hempty
    rw [hasNonemptyEdges_iff_empty_notMem] at hem
    exact hem (hempty ▸ hx)

/-- Deleting a single vertex `v` from `S` reduces the number of induced hyperedges by exactly the
degree of `v` in `H.induce S`. -/
theorem size_induce_eq_add_degree {H : Hypergraph V} (hV : V(H).Finite) (S : Set V) (v : V) :
    (H.induce S).size = (H.induce (S \ {v})).size + (H.induce S).degree v := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hES : E(H.induce S).Finite :=
    hE.subset (isSubhypergraph_iff.mp (H.isSubhypergraph_induce S)).2
  have hES' : E(H.induce (S \ {v})).Finite :=
    hE.subset (isSubhypergraph_iff.mp (H.isSubhypergraph_induce (S \ {v}))).2
  have hinc : ((H.induce S).incEdges v).Finite :=
    hES.subset ((H.induce S).incEdges_subset_edgeSet v)
  have hunion : E(H.induce (S \ {v})) ∪ (H.induce S).incEdges v = E(H.induce S) := by
    ext e
    simp only [Set.mem_union, mem_induce_edgeSet_iff, mem_incEdges_iff, Set.subset_sdiff,
      Set.disjoint_singleton_right]
    tauto
  have hdisj : Disjoint E(H.induce (S \ {v})) ((H.induce S).incEdges v) := by
    rw [Set.disjoint_iff]
    intro e ⟨he1, he2⟩
    rw [mem_induce_edgeSet_iff, Set.subset_sdiff, Set.disjoint_singleton_right] at he1
    rw [mem_incEdges_iff] at he2
    exact he1.2.2 he2.2
  rw [size_def, size_def, degree_def, ← hunion, Set.ncard_union_eq hdisj hES' hinc]

end InduceHelpers

section MinDegreeCore

private lemma lt_two_rpow_of_one_le {b : ℝ} (hb : 1 ≤ b) : b < (2 : ℝ) ^ b := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hlog : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log 2 := by linarith
  have hx_nonneg : 0 ≤ b * Real.log 2 := mul_nonneg hb_pos.le hlog_pos.le
  have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 3
  have hsum_eval :
      ∑ i ∈ Finset.range 3, (b * Real.log 2) ^ i / (Nat.factorial i : ℝ) =
        1 + b * Real.log 2 + (b * Real.log 2) ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum_eval] at hsum
  have hbx : b * (2 / 3 : ℝ) < b * Real.log 2 := mul_lt_mul_of_pos_left hlog hb_pos
  have hbx2 : (b * (2 / 3 : ℝ)) ^ 2 < (b * Real.log 2) ^ 2 := by
    nlinarith [mul_nonneg hb_pos.le (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hpoly : b < 1 + b * (2 / 3 : ℝ) + (b * (2 / 3 : ℝ)) ^ 2 / 2 := by
    nlinarith [sq_nonneg (4 * b - 3)]
  have hexp : Real.exp (b * Real.log 2) = (2 : ℝ) ^ b := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  linarith

private lemma natCast_rpow_sub_one_le {b : ℝ} (hb : 1 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (1 / b - 1) ≤ b * ((k : ℝ) ^ (1 / b) - ((k - 1 : ℕ) : ℝ) ^ (1 / b)) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hw1 : 0 ≤ 1 / b := by positivity
  have hw2 : 0 ≤ 1 - 1 / b := sub_nonneg.mpr (div_le_one_of_le₀ hb hb_pos.le)
  have hw : 1 / b + (1 - 1 / b) = 1 := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp1 : 0 ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) := div_nonneg hk1_nonneg hk_pos.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 zero_le_one hw
  rw [Real.one_rpow, mul_one, Real.div_rpow hk1_nonneg hk_pos.le] at hgm
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have harith :
      1 / b * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) + (1 - 1 / b) * 1 = 1 - 1 / (b * (k : ℝ)) := by
    rw [hk1_cast]
    field_simp [hb_pos.ne', hk_pos.ne']
    ring
  rw [harith] at hgm
  have hrearr :
      1 / (b * (k : ℝ)) ≤ 1 - ((k - 1 : ℕ) : ℝ) ^ (1 / b) / (k : ℝ) ^ (1 / b) := by linarith
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 / b) := Real.rpow_pos_of_pos hk_pos _
  have hmul := mul_le_mul_of_nonneg_left hrearr (mul_pos hb_pos hk_rpow_pos).le
  have hlhs :
      b * (k : ℝ) ^ (1 / b) * (1 / (b * (k : ℝ))) = (k : ℝ) ^ (1 / b - 1) := by
    have hdiv : b * (k : ℝ) ^ (1 / b) * (1 / (b * (k : ℝ))) = (k : ℝ) ^ (1 / b) * (k : ℝ)⁻¹ := by
      field_simp [hb_pos.ne', hk_pos.ne']
    rw [hdiv, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, sub_eq_add_neg]
  have hrhs :
      b * (k : ℝ) ^ (1 / b) * (1 - ((k - 1 : ℕ) : ℝ) ^ (1 / b) / (k : ℝ) ^ (1 / b)) =
        b * ((k : ℝ) ^ (1 / b) - ((k - 1 : ℕ) : ℝ) ^ (1 / b)) := by
    field_simp [hk_rpow_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma sum_Ioc_rpow_sub_one_lt {b : ℝ} (hb : 1 ≤ b) {n e : ℕ} (hn : 0 < n)
    (he : 0 < e) :
    ∑ k ∈ Finset.Ioc 0 n,
        (2 : ℝ) ^ (-b) * (n : ℝ) ^ (-1 / b) * (e : ℝ) * (k : ℝ) ^ (1 / b - 1) <
      (e : ℝ) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  let C : ℝ := (2 : ℝ) ^ (-b) * (n : ℝ) ^ (-1 / b) * (e : ℝ)
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hterm_le :
      ∀ k ∈ Finset.Ioc 0 n,
        C * (k : ℝ) ^ (1 / b - 1) ≤
          (C * b) * ((k : ℝ) ^ (1 / b) - ((k - 1 : ℕ) : ℝ) ^ (1 / b)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hmul := mul_le_mul_of_nonneg_left (natCast_rpow_sub_one_le hb hk.1) hC_nonneg
    linarith
  have hsum_le :
      ∑ k ∈ Finset.Ioc 0 n, C * (k : ℝ) ^ (1 / b - 1) ≤
        (C * b) * ∑ k ∈ Finset.Ioc 0 n,
          ((k : ℝ) ^ (1 / b) - ((k - 1 : ℕ) : ℝ) ^ (1 / b)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have htel :
      ∑ k ∈ Finset.Ioc 0 n, ((k : ℝ) ^ (1 / b) - ((k - 1 : ℕ) : ℝ) ^ (1 / b)) =
        (n : ℝ) ^ (1 / b) := by
    have hIoc :
        Finset.Ioc 0 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hk
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hIoc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ (1 / b)) n, Nat.cast_zero,
      Real.zero_rpow (by positivity), sub_zero]
  have hprod_eq : (C * b) * (n : ℝ) ^ (1 / b) = (b / (2 : ℝ) ^ b) * (e : ℝ) := by
    have hord_cancel : (n : ℝ) ^ (-1 / b) * (n : ℝ) ^ (1 / b) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    have h2b : (2 : ℝ) ^ (-b) = ((2 : ℝ) ^ b)⁻¹ := Real.rpow_neg (by norm_num) b
    calc
      (C * b) * (n : ℝ) ^ (1 / b)
        = ((2 : ℝ) ^ (-b) * b) * ((n : ℝ) ^ (-1 / b) * (n : ℝ) ^ (1 / b)) * (e : ℝ) := by
            dsimp only [C]
            ring
      _ = (b / (2 : ℝ) ^ b) * (e : ℝ) := by
            rw [hord_cancel, h2b, div_eq_mul_inv]
            ring
  have hb2_lt : b / (2 : ℝ) ^ b < 1 :=
    (div_lt_one (Real.rpow_pos_of_pos (by norm_num) b)).mpr (lt_two_rpow_of_one_le hb)
  have hfinal_lt : (b / (2 : ℝ) ^ b) * (e : ℝ) < (e : ℝ) :=
    (mul_lt_iff_lt_one_left he_pos).mpr hb2_lt
  rw [htel, hprod_eq] at hsum_le
  exact lt_of_le_of_lt hsum_le hfinal_lt

/-- **McKinley–Spiro minimum-degree core lemma (induced form).**
For any finite hypergraph `H` with nonempty vertex set `V(H)` and nonempty hyperedges
(`H.HasNonemptyEdges`), and any real `b ≥ 1`, there exists a nonempty vertex subset `S ⊆ V(H)`
whose induced subhypergraph `H.induce S` has minimum degree at least
`2 ^ (-b) * ((H.induce S).order / H.order) ^ (1 / b) * (H.size / (H.induce S).order)`. -/
theorem exists_induce_minDegree_ge {V : Type*} [Finite V] (H : Hypergraph V)
    (hne : V(H).Nonempty) (hem : H.HasNonemptyEdges) {b : ℝ} (hb : 1 ≤ b) :
    ∃ S : Set V, S ⊆ V(H) ∧ S.Nonempty ∧
      (2 : ℝ) ^ (-b) * (((H.induce S).order : ℝ) / (H.order : ℝ)) ^ (1 / b) *
        ((H.size : ℝ) / ((H.induce S).order : ℝ)) ≤ ((H.induce S).minDegree : ℝ) := by
  classical
  -- Step 1: Handle the edgeless case trivially with `S = V(H)`.
  by_cases hsz : H.size = 0
  · refine ⟨V(H), Set.Subset.rfl, hne, ?_⟩
    simp [hsz]
  have hsz_pos : 0 < H.size := Nat.pos_of_ne_zero hsz
  have hV_fin : V(H).Finite := Set.toFinite V(H)
  let V₀ : Finset V := hV_fin.toFinset
  have hV₀_coe : (V₀ : Set V) = V(H) := hV_fin.coe_toFinset
  have hV₀_card : #V₀ = H.order := by
    rw [order_def, Set.ncard_eq_toFinset_card V(H) hV_fin]
  have hord_pos : 0 < H.order := by
    rw [order_def]
    exact (Set.ncard_pos hV_fin).mpr hne
  -- Step 2: Choose a minimum-cardinality nonempty subset `S ⊆ V(H)` satisfying the peeling bound.
  let C : ℝ := (2 : ℝ) ^ (-b) * (H.order : ℝ) ^ (-1 / b) * (H.size : ℝ)
  let P : Finset V → Prop := fun T ↦
    T.Nonempty ∧ (T : Set V) ⊆ V(H) ∧
      (H.size : ℝ) - ((H.induce (T : Set V)).size : ℝ) ≤
        ∑ k ∈ Finset.Ioc #T H.order, C * (k : ℝ) ^ (1 / b - 1)
  let ℱ : Finset (Finset V) := V₀.powerset.filter P
  have hV₀_mem : V₀ ∈ ℱ := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.rfl, Finset.coe_nonempty.mp (hV₀_coe.symm ▸ hne), hV₀_coe.le, ?_⟩
    rw [hV₀_coe, H.induce_vertexSet_self, sub_self, hV₀_card, Finset.Ioc_self, Finset.sum_empty]
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image ℱ Finset.card ⟨V₀, hV₀_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS_mem
  rcases hS_mem with ⟨hSV₀, hS_ne, hSV, hS_inv⟩
  have hS_ord : (H.induce (S : Set V)).order = #S := by
    rw [order_def, induce_vertexSet, Set.inter_eq_right.mpr hSV, Set.ncard_coe_finset]
  have hS_le_ord : #S ≤ H.order := by
    rw [← hV₀_card]
    exact Finset.card_le_card hSV₀
  have hS_pos : 0 < #S := Finset.card_pos.mpr hS_ne
  have hS_real_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS_pos
  have hord_real_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast hord_pos
  have hLHS_eq :
      (2 : ℝ) ^ (-b) * (((H.induce (S : Set V)).order : ℝ) / (H.order : ℝ)) ^ (1 / b) *
        ((H.size : ℝ) / ((H.induce (S : Set V)).order : ℝ)) = C * (#S : ℝ) ^ (1 / b - 1) := by
    rw [hS_ord, Real.div_rpow hS_real_pos.le hord_real_pos.le]
    have h1 :
        ((H.order : ℝ) ^ (1 / b))⁻¹ = (H.order : ℝ) ^ (-1 / b) := by
      rw [← Real.rpow_neg hord_real_pos.le, neg_div]
    have h2 :
        (#S : ℝ) ^ (1 / b) * (#S : ℝ)⁻¹ = (#S : ℝ) ^ (1 / b - 1) := by
      rw [← Real.rpow_neg_one (#S : ℝ), ← Real.rpow_add hS_real_pos, sub_eq_add_neg]
    calc
      (2 : ℝ) ^ (-b) * ((#S : ℝ) ^ (1 / b) / (H.order : ℝ) ^ (1 / b)) *
          ((H.size : ℝ) / (#S : ℝ))
        = (2 : ℝ) ^ (-b) * ((H.order : ℝ) ^ (1 / b))⁻¹ * (H.size : ℝ) *
            ((#S : ℝ) ^ (1 / b) * (#S : ℝ)⁻¹) := by ring
      _ = C * (#S : ℝ) ^ (1 / b - 1) := by rw [h1, h2]
  -- Step 3: Suppose `H.induce S` violates the minimum-degree bound and peel a min-degree vertex.
  refine ⟨(S : Set V), hSV, Finset.coe_nonempty.mpr hS_ne, ?_⟩
  by_contra hlt
  push Not at hlt
  rw [hLHS_eq] at hlt
  let HS : Hypergraph V := H.induce (S : Set V)
  have hVS : V(HS) = (S : Set V) := by
    rw [induce_vertexSet, Set.inter_eq_right.mpr hSV]
  have himg_ne : (HS.degree '' V(HS)).Nonempty :=
    (hVS.symm ▸ Finset.coe_nonempty.mpr hS_ne).image HS.degree
  have hmin_mem : HS.minDegree ∈ HS.degree '' V(HS) := by
    rw [minDegree_def]
    exact Nat.sInf_mem himg_ne
  obtain ⟨v, hv_mem, hv_deg⟩ := hmin_mem
  have hvS : v ∈ S := by
    rwa [hVS, Finset.mem_coe] at hv_mem
  have hdeg_lt : (HS.degree v : ℝ) < C * (#S : ℝ) ^ (1 / b - 1) := by
    rwa [hv_deg]
  let S' : Finset V := S.erase v
  have hS'_coe : (S' : Set V) = (S : Set V) \ {v} := Finset.coe_erase v S
  have hdiff_le : (HS.size : ℝ) - ((H.induce (S' : Set V)).size : ℝ) ≤ (HS.degree v : ℝ) := by
    have hnat := H.size_induce_eq_add_degree hV_fin (S : Set V) v
    rw [← hS'_coe] at hnat
    have hcast : (HS.size : ℝ) = ((H.induce (S' : Set V)).size : ℝ) + (HS.degree v : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsum_step :
      (∑ k ∈ Finset.Ioc #S H.order, C * (k : ℝ) ^ (1 / b - 1)) + C * (#S : ℝ) ^ (1 / b - 1) =
        ∑ k ∈ Finset.Ioc (#S - 1) H.order, C * (k : ℝ) ^ (1 / b - 1) := by
    have hnot : #S ∉ Finset.Ioc #S H.order := by simp
    have hins : insert #S (Finset.Ioc #S H.order) = Finset.Ioc (#S - 1) H.order := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [← hins, Finset.sum_insert hnot, add_comm]
  have hstrict :
      (H.size : ℝ) - ((H.induce (S' : Set V)).size : ℝ) <
        ∑ k ∈ Finset.Ioc (#S - 1) H.order, C * (k : ℝ) ^ (1 / b - 1) := by
    linarith
  -- Step 4: Contradict the telescoping sum bound (`#S = 1`) or minimality of `#S` (`1 < #S`).
  by_cases hS1 : #S = 1
  · have hS'_card : #S' = 0 := by
      rw [Finset.card_erase_of_mem hvS, hS1]
    have hS'_empty : (S' : Set V) = ∅ := by
      rw [Finset.card_eq_zero.mp hS'_card, Finset.coe_empty]
    have hsz'_zero : (H.induce (S' : Set V)).size = 0 := by
      rw [hS'_empty, H.induce_empty_of_hasNonemptyEdges hem, bot_size]
    rw [hS1, Nat.sub_self, hsz'_zero, Nat.cast_zero, sub_zero] at hstrict
    exact absurd (hstrict.trans (sum_Ioc_rpow_sub_one_lt hb hord_pos hsz_pos)) (lt_irrefl _)
  · have hS_gt : 1 < #S := Nat.lt_of_le_of_ne hS_pos (Ne.symm hS1)
    have hS'_card : #S' = #S - 1 := Finset.card_erase_of_mem hvS
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hS'_sub : S' ⊆ V₀ := (Finset.erase_subset v S).trans hSV₀
    have hS'_subV : (S' : Set V) ⊆ V(H) := by
      rw [← hV₀_coe]
      exact Finset.coe_subset.mpr hS'_sub
    have hS'_mem : S' ∈ ℱ := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hS'_sub, hS'_ne, hS'_subV, ?_⟩
      rw [hS'_card]
      exact hstrict.le
    have hmin_le := hS_min S' hS'_mem
    omega

/-- **McKinley–Spiro minimum-degree core lemma (subhypergraph form).**
For any finite hypergraph `H` with nonempty vertex set `V(H)` and nonempty hyperedges
(`H.HasNonemptyEdges`), and any real `b ≥ 1`, there exists a subhypergraph `H'` of `H` with
`0 < H'.order` and minimum degree at least
`2 ^ (-b) * (H'.order / H.order) ^ (1 / b) * (H.size / H'.order)`. -/
theorem exists_isSubhypergraph_minDegree_ge {V : Type*} [Finite V] (H : Hypergraph V)
    (hne : V(H).Nonempty) (hem : H.HasNonemptyEdges) {b : ℝ} (hb : 1 ≤ b) :
    ∃ H' : Hypergraph V, H'.IsSubhypergraph H ∧ 0 < H'.order ∧
      (2 : ℝ) ^ (-b) * ((H'.order : ℝ) / (H.order : ℝ)) ^ (1 / b) *
        ((H.size : ℝ) / (H'.order : ℝ)) ≤ (H'.minDegree : ℝ) := by
  obtain ⟨S, hSV, hSne, hmin⟩ := H.exists_induce_minDegree_ge hne hem hb
  refine ⟨H.induce S, H.isSubhypergraph_induce S, ?_, hmin⟩
  rw [order_def, induce_vertexSet, Set.inter_eq_right.mpr hSV]
  exact (Set.ncard_pos (Set.toFinite S)).mpr hSne

end MinDegreeCore

section Sharpness

/-- Hypothesis-sharpness counterexample for `H.HasNonemptyEdges`: on `Fin 1`, the hypergraph `H`
with `V(H) = Set.univ` and `E(H) = {∅}` satisfies `V(H).Nonempty`, `H.order = 1`, `H.size = 1`,
and `¬ H.HasNonemptyEdges`, yet for every `b ≥ 1`, every nonempty subhypergraph `H'` of `H`
(and in particular every nonempty `H.induce S`) has `minDegree = 0` and strictly violates the
McKinley–Spiro lower bound. -/
theorem exists_not_hasNonemptyEdges_minDegree_sharpness :
    ∃ H : Hypergraph (Fin 1),
      V(H).Nonempty ∧ ¬ H.HasNonemptyEdges ∧ H.order = 1 ∧ H.size = 1 ∧
        ∀ {b : ℝ}, 1 ≤ b →
          (¬ ∃ S : Set (Fin 1), S ⊆ V(H) ∧ S.Nonempty ∧
            (2 : ℝ) ^ (-b) * (((H.induce S).order : ℝ) / (H.order : ℝ)) ^ (1 / b) *
              ((H.size : ℝ) / ((H.induce S).order : ℝ)) ≤ ((H.induce S).minDegree : ℝ)) ∧
          (¬ ∃ H' : Hypergraph (Fin 1), H'.IsSubhypergraph H ∧ 0 < H'.order ∧
            (2 : ℝ) ^ (-b) * ((H'.order : ℝ) / (H.order : ℝ)) ^ (1 / b) *
              ((H.size : ℝ) / (H'.order : ℝ)) ≤ (H'.minDegree : ℝ)) := by
  let H : Hypergraph (Fin 1) :=
    { vertexSet := Set.univ
      edgeSet := {∅}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hord : H.order = 1 := by
    rw [order_def, Set.ncard_univ, Nat.card_fin]
  have hsz : H.size = 1 := by
    rw [size_def]
    simp [H]
  have hnot_em : ¬ H.HasNonemptyEdges := by
    simp [H]
  have hsub_fail :
      ∀ {b : ℝ}, 1 ≤ b →
        ¬ ∃ H' : Hypergraph (Fin 1), H'.IsSubhypergraph H ∧ 0 < H'.order ∧
          (2 : ℝ) ^ (-b) * ((H'.order : ℝ) / (H.order : ℝ)) ^ (1 / b) *
            ((H.size : ℝ) / (H'.order : ℝ)) ≤ (H'.minDegree : ℝ) := by
    intro b _ ⟨H', hsub, hord', hbound⟩
    rw [isSubhypergraph_iff] at hsub
    have hV'_ne : V(H').Nonempty := (Set.ncard_pos (Set.toFinite V(H'))).mp (order_def H' ▸ hord')
    have h0_mem : (0 : Fin 1) ∈ V(H') := by
      obtain ⟨x, hx⟩ := hV'_ne
      rwa [Subsingleton.elim x 0] at hx
    have hV'_eq : V(H') = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ h0_mem
    have hord'_eq : H'.order = 1 := by
      rw [order_def, hV'_eq, Set.ncard_univ, Nat.card_fin]
    have hinc0 : H'.incEdges 0 = ∅ := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro he
      have heH : e ∈ E(H) := hsub.2 he
      have hemp : e = ∅ := Set.mem_singleton_iff.mp heH
      simp [hemp]
    have hdeg0 : H'.degree 0 = 0 := by
      rw [degree_def, hinc0, Set.ncard_empty]
    have hmin0 : H'.minDegree = 0 :=
      Nat.eq_zero_of_le_zero ((H'.minDegree_le_degree h0_mem).trans_eq hdeg0)
    rw [hord, hsz, hord'_eq, hmin0] at hbound
    simp only [Nat.cast_one, Nat.cast_zero, div_one, Real.one_rpow, mul_one] at hbound
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-b) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  refine ⟨H, ⟨0, Set.mem_univ 0⟩, hnot_em, hord, hsz, fun hb ↦ ⟨?_, hsub_fail hb⟩⟩
  rintro ⟨S, hSV, hSne, hbound⟩
  refine hsub_fail hb ⟨H.induce S, H.isSubhypergraph_induce S, ?_, hbound⟩
  rw [order_def, induce_vertexSet, Set.inter_eq_right.mpr hSV]
  exact (Set.ncard_pos (Set.toFinite S)).mpr hSne

end Sharpness

end Hypergraph
